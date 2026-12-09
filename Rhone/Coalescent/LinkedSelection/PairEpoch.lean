/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.LinkedSelection.PairGenerator
public import Rhone.Coalescent.MohleSagitov.TransitionLimits

/-!
# Transition laws through a constant selected-background epoch

Source: barton_etheridge_sturm2004, Section 3. -/

@[expose] public section

namespace Rhone.MarkovChain.TwoTypeAugmented

open Finset Function MeasureTheory ProbabilityTheory Filter Topology

abbrev LinkedPairState := (Bool × Bool) ⊕ Bool

def pairAtom (s t : LinkedPairState) : ℝ := if s=t then 1 else 0

private theorem sum_pairAtom (s : LinkedPairState) : ∑ t, pairAtom s t = 1 := by simp [pairAtom]

variable {N : ℕ} (hN : 0 < N) (w : ℝ) (hw : 0 < w) (j : Fin (N+1))
  (r d : unitInterval)

noncomputable def linkedPairP : Matrix LinkedPairState LinkedPairState ℝ := fun s t =>
  match s with
  | .inl (b,c) => linkedPairExpectation hN w hw j r d b c
      (fun u v => pairAtom (.inl (u,v)) t) (fun u => pairAtom (.inr u) t)
  | .inr b => pairAtom (.inr b) t

noncomputable def linkedPairChain : FinChain LinkedPairState where
  P := linkedPairP hN w hw j r d
  nonneg s t := by
    rcases s with ⟨b,c⟩ | b
    · apply integral_nonneg
      intro z
      dsimp only [Pi.zero_apply]
      split <;> unfold pairAtom <;> split <;> norm_num
    · change 0 ≤ pairAtom _ _
      unfold pairAtom; split <;> norm_num
  row_sum s := by
    rcases s with ⟨b,c⟩ | b
    · let μ := linkedNeutralParent hN w hw j r d b
      let ν := linkedNeutralParent hN w hw j r d c
      let : IsProbabilityMeasure μ := linkedNeutralParent_probability hN w hw j r d b
      let : IsProbabilityMeasure ν := linkedNeutralParent_probability hN w hw j r d c
      let endpoint (z : ParentId j × ParentId j) : LinkedPairState :=
        if z.1=z.2 then .inr (parentBackground z.1) else .inl (parentBackground z.1,parentBackground z.2)
      have he (t : LinkedPairState) : linkedPairP hN w hw j r d (.inl (b,c)) t =
          ∫ z, pairAtom (endpoint z) t ∂(μ.prod ν) := by
        apply integral_congr_ae
        filter_upwards with z
        by_cases h : z.1=z.2 <;> simp [endpoint,h]
      simp only [he]
      rw [← integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
      simp only [sum_pairAtom]
      simp
    · exact sum_pairAtom _

noncomputable def linkedPairQ (ρ x : ℝ) : Matrix LinkedPairState LinkedPairState ℝ := fun s t =>
  match s with
  | .inl (b,c) => backgroundGenerator ρ x b c
      (fun u v => pairAtom (.inl (u,v)) t) (fun u => pairAtom (.inr u) t)
  | .inr _ => 0

noncomputable def linkedPairRate (ρ x : ℝ) (hρ : 0 ≤ ρ) (hx : 0 < x) (hx' : x < 1) :
    RateChain LinkedPairState where
  Q := linkedPairQ ρ x
  off_diag_nonneg s t h := by
    rcases s with ⟨b,c⟩ | a
    · simp only [linkedPairQ]
      by_cases hh : b=c
      · subst c
        cases b <;> simp [backgroundGenerator,oppositeShare,pairAtom,h] <;> positivity
      · simp [backgroundGenerator,pairAtom,h,hh]
        cases b <;> cases c <;> simp_all [oppositeShare] <;> positivity
    · exact le_rfl
  row_sum s := by
    rcases s with ⟨b,c⟩ | a
    · simp only [linkedPairQ]
      cases b <;> cases c <;>
        simp only [backgroundGenerator, Bool.not_false, Bool.not_true, ite_true, ite_false,
          Bool.false_eq_true, Bool.true_eq_false, div_eq_mul_inv, sum_add_distrib, ← sum_mul,
          ← mul_sum, sum_sub_distrib, sum_pairAtom, sum_const_zero] <;> ring
    · simp [linkedPairQ]

variable (size : ℕ → ℕ) (hsize : ∀ i, 0 < size i) (fitness : ℕ → ℝ) (hfit : ∀ i, 0 < fitness i)
  (counts : ∀ i, Fin (size i+1)) (hmid : ∀ i, 0 < (counts i).val)
  (hpol : ∀ i, (counts i).val < size i) (rec donor : ℕ → unitInterval)

include hmid hpol in
theorem linkedPair_epoch_semigroup {x ρ : ℝ} (hx : 0 < x) (hx' : x < 1) (hρ : 0 ≤ ρ)
    (htick : Tendsto (fun i => (size i : ℝ)⁻¹) atTop (𝓝 0))
    (hf : Tendsto (fun i => ((counts i).val : ℝ)/size i) atTop (𝓝 x))
    (hr : Tendsto (fun i => (rec i : ℝ)) atTop (𝓝 0))
    (hscale : Tendsto (fun i => (size i : ℝ)*(rec i : ℝ)) atTop (𝓝 ρ))
    (hd : Tendsto (fun i => (donor i : ℝ)) atTop (𝓝 x)) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun i => (linkedPairChain (hsize i) (fitness i) (hfit i) (counts i)
      (rec i) (donor i)).P ^ ⌊t*(size i : ℝ)⌋₊) atTop
      (𝓝 ((linkedPairRate ρ x hρ hx hx').semigroup t)) := by
  let P := fun i => (linkedPairChain (hsize i) (fitness i) (hfit i) (counts i) (rec i) (donor i)).P
  have h := Rhone.Coalescent.MohleSagitov.tendsto_pow_floor_rateChain_semigroup P
      (fun i => (size i : ℝ)⁻¹) (linkedPairRate ρ x hρ hx hx')
      (Eventually.of_forall fun i => inv_pos.mpr (by exact_mod_cast hsize i)) htick
  have hg (s z : LinkedPairState) : Tendsto
      (fun i => (P i s z - if s=z then 1 else 0)/(size i : ℝ)⁻¹)
      atTop (𝓝 ((linkedPairRate ρ x hρ hx hx').Q s z)) := by
    rcases s with ⟨b,c⟩ | a
    · have e := tendsto_linkedPairGenerator hsize fitness hfit counts hmid hpol rec donor
        hx hx' hf hr hscale hd b c (fun a b => pairAtom (.inl (a,b)) z) (fun a => pairAtom (.inr a) z)
      simpa only [P,linkedPairChain,linkedPairP,linkedPairRate,linkedPairQ,pairAtom,div_inv_eq_mul, mul_comm] using e
    · simp [P,linkedPairChain,linkedPairP,pairAtom,linkedPairRate,linkedPairQ]
  simpa only [div_inv_eq_mul] using h hg ht

theorem linkedPair_epoch_product {E : Type*} (word : List E)
    (size : ℕ → ℕ) (hsize : ∀ i, 0 < size i) (fitness : E → ℕ → ℝ) (hfit : ∀ e i, 0 < fitness e i)
    (counts : E → ∀ i, Fin (size i+1)) (hmid : ∀ e i, 0 < (counts e i).val)
    (hpol : ∀ e i, (counts e i).val < size i) (rec donor : E → ℕ → unitInterval)
    (x ρ t : E → ℝ) (hx : ∀ e, 0 < x e) (hx' : ∀ e, x e < 1)
    (hρ : ∀ e, 0 ≤ ρ e) (ht : ∀ e, 0 ≤ t e)
    (htick : Tendsto (fun i => (size i : ℝ)⁻¹) atTop (𝓝 0))
    (hf : ∀ e, Tendsto (fun i => ((counts e i).val : ℝ)/size i) atTop (𝓝 (x e)))
    (hr : ∀ e, Tendsto (fun i => (rec e i : ℝ)) atTop (𝓝 0))
    (hscale : ∀ e, Tendsto (fun i => (size i : ℝ)*(rec e i : ℝ)) atTop (𝓝 (ρ e)))
    (hd : ∀ e, Tendsto (fun i => (donor e i : ℝ)) atTop (𝓝 (x e))) :
    Tendsto (fun i => (word.map (fun e => (linkedPairChain (hsize i) (fitness e i) (hfit e i)
      (counts e i) (rec e i) (donor e i)).P ^ ⌊t e*(size i : ℝ)⌋₊)).prod) atTop
      (𝓝 ((word.map (fun e => (linkedPairRate (ρ e) (x e) (hρ e) (hx e) (hx' e)).semigroup
        (t e))).prod)) := by
  induction word with
  | nil => exact tendsto_const_nhds
  | cons e tail ih =>
    exact (linkedPair_epoch_semigroup size hsize (fitness e) (hfit e) (counts e) (hmid e)
      (hpol e) (rec e) (donor e) (hx e) (hx' e) (hρ e) htick (hf e) (hr e) (hscale e)
      (hd e) (ht e)).mul ih

end Rhone.MarkovChain.TwoTypeAugmented
