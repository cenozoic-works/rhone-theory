/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Dynamics.HaploidSelection
public import Rhone.Statistics.QuantitativeGenetics.CanningsPrice
public import Rhone.MarkovChain.WrightFisherCannings

/-! # The Price equation for realized parental assignments -/

@[expose] public section
noncomputable section

namespace Rhone.Statistics.RealizedPrice

open _root_.Finset Rhone.Dynamics Rhone.MarkovChain

variable {ι : Type*} [Fintype ι]

def descendantWeight (credit : ι → ι → ℝ) (i : ι) : ℝ := ∑ j, credit i j

def descendantMean (credit : ι → ι → ℝ) (child : ι → ℝ) (i : ι) : ℝ :=
  (∑ j, credit i j * child j) / descendantWeight credit i

private theorem childTotal_eq {credit : ι → ι → ℝ} (hcredit : ∀ j, ∑ i, credit i j = 1)
    (child : ι → ℝ) : ∑ i, ∑ j, credit i j * child j = ∑ j, child j := by
  rw [sum_comm]
  simp only [← sum_mul, hcredit, one_mul]

/-- Source: frank2012_price, pp. 1006–1007, eq. (1)–(2). -/
theorem realized_credit_price [Nonempty ι] (credit : ι → ι → ℝ)
    (hcredit : ∀ j, ∑ i, credit i j = 1) (h0 : ∀ i j, 0 ≤ credit i j)
    (parent child : ι → ℝ) :
    popMean child - popMean parent = popCov (descendantWeight credit) parent +
      popMean (fun i => descendantWeight credit i *
        (descendantMean credit child i - parent i)) := by
  let w := descendantWeight credit
  let z := descendantMean credit child
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hw : popMean w = 1 := by
    unfold popMean
    change (∑ i, ∑ j, credit i j) / _ = _
    simpa only [mul_one, sum_const, card_univ, nsmul_eq_mul, mul_one, div_self hcard] using
      congrArg (fun a : ℝ => a / (Fintype.card ι : ℝ)) (childTotal_eq hcredit (fun _ => 1))
  have hm (i : ι) : w i * z i = ∑ j, credit i j * child j := by
    by_cases hi : w i = 0
    · have hci (j : ι) : credit i j = 0 :=
        (sum_eq_zero_iff_of_nonneg (fun j _ => h0 i j)).mp hi j (mem_univ j)
      simp [hi, hci]
    · exact mul_div_cancel₀ _ hi
  have hchild : nextMean w z = popMean child := by
    rw [nextMean, hw, div_one]
    simp only [popMean, hm, childTotal_eq hcredit]
  simpa only [hw, hchild, one_mul] using price_equation w parent z (by rw [hw]; norm_num)

def singleParentCredit [DecidableEq ι] (ancestor : ι → ι) (i j : ι) : ℝ :=
  if ancestor j = i then 1 else 0

/-- Source: frank2012_price, pp. 1006–1007, eq. (1)–(2). -/
theorem realized_single_parent_price [Nonempty ι] [DecidableEq ι]
    (ancestor : ι → ι) (parent child : ι → ℝ) :
    let credit := singleParentCredit ancestor
    popMean child - popMean parent = popCov (descendantWeight credit) parent +
      popMean (fun i => descendantWeight credit i *
        (descendantMean credit child i - parent i)) := by
  apply realized_credit_price
  · intro j
    simp [singleParentCredit, eq_comm]
  · intro i j
    unfold singleParentCredit
    split <;> norm_num

theorem descendantWeight_wfOffspring {N : ℕ} (ancestor : Fin N → Fin N) (i : Fin N) :
    descendantWeight (singleParentCredit ancestor) i = (wfOffspring N ancestor i : ℝ) := by
  simp [descendantWeight, singleParentCredit, wfOffspring, Finset.sum_boole]

theorem wf_haploid_neutral_price {N : ℕ} (hN : 0 < N)
    (ancestor : Fin N → Fin N) (parent child : Fin N → ℝ) :
    (let credit := singleParentCredit ancestor
     popMean child - popMean parent = popCov (fun i => (wfOffspring N ancestor i : ℝ)) parent +
       popMean (fun i => (wfOffspring N ancestor i : ℝ) *
         (descendantMean credit child i - parent i))) ∧
    (∑ ω : Fin N → Fin N, (wfModel N).w ω *
      popCov (fun i => (wfOffspring N ω i : ℝ)) parent) = 0 := by
  let : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  refine ⟨?_, Rhone.Coalescent.CanningsPrice.neutralCannings_expected_price_covariance_zero
    hN (wfModel N) parent⟩
  simpa only [funext (descendantWeight_wfOffspring ancestor)] using
    realized_single_parent_price ancestor parent child

def wfSelectedAssignmentWeight {N : ℕ} (fitness : Fin N → ℝ)
    (ancestor : Fin N → Fin N) : ℝ :=
  ∏ j, (fitness (ancestor j) / ∑ i, fitness i)

theorem wf_haploid_selection_price {N : ℕ} (hN : 0 < N) (fitness : Fin N → ℝ)
    (hfitness : ∀ i, 0 ≤ fitness i) (htotal : 0 < ∑ i, fitness i)
    (ancestor : Fin N → Fin N) (parent child : Fin N → ℝ) :
    (∀ ω, 0 ≤ wfSelectedAssignmentWeight fitness ω) ∧
    (∑ ω, wfSelectedAssignmentWeight fitness ω) = 1 ∧
    (let credit := singleParentCredit ancestor
     popMean child - popMean parent = popCov (fun i => (wfOffspring N ancestor i : ℝ)) parent +
       popMean (fun i => (wfOffspring N ancestor i : ℝ) *
         (descendantMean credit child i - parent i))) := by
  let : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  refine ⟨fun ω => prod_nonneg fun j _ => div_nonneg (hfitness (ω j)) htotal.le,
    ?_, ?_⟩
  · unfold wfSelectedAssignmentWeight
    rw [← Fintype.prod_sum (fun (_ : Fin N) (i : Fin N) => fitness i / ∑ k, fitness k)]
    simp only [← sum_div, div_self htotal.ne', prod_const_one]
  · simpa only [funext (descendantWeight_wfOffspring ancestor)] using
      realized_single_parent_price ancestor parent child

/-- Source: frank2012_price, pp. 1006–1007, eq. (1)–(2). -/
theorem frequency_weighted_price (p w z z' : ι → ℝ) (hw : wMean p w ≠ 0) :
    wMean p w * (wMean (haploidStep p w) z' - wMean p z) =
      wCov p w z + wMean p (fun i => w i * (z' i - z i)) := by
  have h := haploid_traitMean_change p w z' hw
  have htr : wMean p (fun i => w i * (z' i - z i)) =
      wMean p (fun i => w i * z' i) - wMean p (fun i => w i * z i) := by
    simp only [wMean, mul_sub, sum_sub_distrib]
  rw [htr]
  unfold wCov at h ⊢
  field_simp at h
  linear_combination h

theorem deterministic_neutral_price {τ : Type*} [Fintype τ]
    (p : ι → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp : ∑ i, p i = 1) (K : ι → τ → ℝ)
    (hK0 : ∀ i j, 0 ≤ K i j) (hK : ∀ i, ∑ j, K i j = 1)
    (parent : ι → ℝ) (child : τ → ℝ) :
    let q j := ∑ i, p i * K i j
    let z i := ∑ j, K i j * child j
    (∀ j, 0 ≤ q j) ∧ (∑ j, q j) = 1 ∧ wCov p (fun _ => 1) parent = 0 ∧
      wMean q child - wMean p parent = wMean p (fun i => z i - parent i) := by
  dsimp only
  refine ⟨fun j => sum_nonneg fun i _ => mul_nonneg (hp0 i) (hK0 i j), ?_, ?_, ?_⟩
  · rw [sum_comm]
    simpa only [← mul_sum, hK, mul_one] using hp
  · simp [wCov, wMean, hp]
  · simp only [wMean, sum_mul, mul_sub, sum_sub_distrib]
    congr 1
    simp only [mul_sum, mul_assoc]
    exact sum_comm

end Rhone.Statistics.RealizedPrice
