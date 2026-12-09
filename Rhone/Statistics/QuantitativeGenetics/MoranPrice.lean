/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.QuantitativeGenetics.RealizedPrice

/-! # The Price equation for one Moran birth–death event -/

@[expose] public section
noncomputable section
namespace Rhone.Statistics.RealizedPrice

open Finset Rhone.MarkovChain

def moranParent {N : ℕ} (event : Fin N × Fin N) (j : Fin N) : Fin N :=
  if j = event.2 then event.1 else j

theorem moran_credit_eq_offspring {N : ℕ} (event : Fin N × Fin N) (i : Fin N) :
    descendantWeight (singleParentCredit (moranParent event)) i =
      (moranOffspring N event i : ℝ) := by
  classical
  have hsum :
      (∑ j ∈ univ.erase event.2, singleParentCredit (moranParent event) i j) =
        if i = event.2 then 0 else 1 := by
    calc
      _ = ∑ j ∈ univ.erase event.2, if j = i then (1 : ℝ) else 0 := by
        apply sum_congr rfl
        intro j hj
        simp [singleParentCredit, moranParent, ne_of_mem_erase hj]
      _ = _ := by simp [mem_erase, eq_comm]
  unfold descendantWeight
  rw [← Finset.sum_erase_add _ _ (mem_univ event.2), hsum]
  simp [singleParentCredit, moranParent, moranOffspring, eq_comm]

/-- Source: frank2012_price, pp. 1006–1007, eq. (1)–(2); ewens2004, sec. 3.4. -/
theorem moran_neutral_price {N : ℕ} (hN : 0 < N) (event : Fin N × Fin N)
    (parent child : Fin N → ℝ) :
    (let credit := singleParentCredit (moranParent event)
     popMean child - popMean parent =
       popCov (fun i => (moranOffspring N event i : ℝ)) parent +
       popMean (fun i => (moranOffspring N event i : ℝ) *
         (descendantMean credit child i - parent i))) ∧
    (∑ ω : Fin N × Fin N, (moranModel N hN).w ω *
      popCov (fun i => (moranOffspring N ω i : ℝ)) parent) = 0 := by
  let : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  refine ⟨?_, Rhone.Coalescent.CanningsPrice.neutralCannings_expected_price_covariance_zero
    hN (moranModel N hN) parent⟩
  simpa only [funext (moran_credit_eq_offspring event)] using
    realized_single_parent_price (moranParent event) parent child

def moranSelectedEventWeight {N : ℕ} (fitness : Fin N → ℝ) (event : Fin N × Fin N) : ℝ :=
  (fitness event.1 / ∑ i, fitness i) / N

/-- Source: frank2012_price, pp. 1006–1007, eq. (1)–(2); ewens2004, sec. 3.4. -/
theorem moran_selection_price {N : ℕ} (hN : 0 < N) (fitness : Fin N → ℝ)
    (hfitness : ∀ i, 0 ≤ fitness i) (htotal : 0 < ∑ i, fitness i)
    (event : Fin N × Fin N) (parent child : Fin N → ℝ) :
    (∀ ω, 0 ≤ moranSelectedEventWeight fitness ω) ∧
    (∑ ω, moranSelectedEventWeight fitness ω) = 1 ∧
    (let credit := singleParentCredit (moranParent event)
     popMean child - popMean parent =
       popCov (fun i => (moranOffspring N event i : ℝ)) parent +
       popMean (fun i => (moranOffspring N event i : ℝ) *
         (descendantMean credit child i - parent i))) := by
  let : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  refine ⟨fun ω => div_nonneg (div_nonneg (hfitness ω.1) htotal.le) (Nat.cast_nonneg _),
    ?_, ?_⟩
  · have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    unfold moranSelectedEventWeight
    rw [Fintype.sum_prod_type]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ hNr, ← sum_div, div_self htotal.ne']
  · simpa only [funext (moran_credit_eq_offspring event)] using
      realized_single_parent_price (moranParent event) parent child

end Rhone.Statistics.RealizedPrice
