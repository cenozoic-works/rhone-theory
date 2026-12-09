/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.ExchangeablePartition.EwensOneBlock

/-! # Equal pair laws and unequal triple laws for exchangeable partitions -/

@[expose] public section

namespace Rhone.Coalescent

open MeasureTheory Rhone.Probability ExchangeablePartition
open scoped ExchangeablePartition ENNReal

private noncomputable def coinPartition : Measure EInf :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac (⊤ : EInf) + Measure.dirac (⊥ : EInf))

private theorem coinPartition_probability : IsProbabilityMeasure coinPartition := by
  constructor
  norm_num [coinPartition, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_two_add_inv_two

private theorem coinPartition_invariant (σ : Equiv.Perm ℕ) :
    coinPartition.map (permAction σ) = coinPartition := by
  have ht : permAction σ (⊤ : EInf) = ⊤ := by
    apply Setoid.ext
    intro i j
    rfl
  have hb : permAction σ (⊥ : EInf) = ⊥ := by
    apply Setoid.ext
    intro i j
    exact σ.symm.injective.eq_iff
  unfold coinPartition
  rw [Measure.map_smul _ (measurable_permAction σ).aemeasurable,
    Measure.map_add _ _ (measurable_permAction σ),
    Measure.map_dirac' (measurable_permAction σ) _,
    Measure.map_dirac' (measurable_permAction σ) _, ht, hb]

private theorem coinPartition_event {s : Set EInf} (hs : MeasurableSet s)
    (ht : (⊤ : EInf) ∈ s) (hb : (⊥ : EInf) ∉ s) :
    coinPartition s = (2 : ℝ≥0∞)⁻¹ := by
  simp [coinPartition, Measure.smul_apply, Measure.add_apply,
    Measure.dirac_apply' _ hs, ht, hb, smul_eq_mul]

/-- Source: berestycki2009, sec. 1.3.1, Thm 1.6, p. 19. -/
theorem ewens_pair_law_fails_to_identify_exchangeable_partition :
    ∃ ν : Measure EInf, IsProbabilityMeasure ν ∧
      (∀ σ : Equiv.Perm ℕ, ν.map (permAction σ) = ν) ∧
      (∀ i j : ℕ, i ≠ j →
        ν {R : EInf | R.r i j} =
          infiniteEwensLaw (θ := 1) (by norm_num) {R : EInf | R.r i j}) ∧
      ν {R : EInf | ∀ i j : Fin 3, R.r i.val j.val} = (2 : ℝ≥0∞)⁻¹ ∧
      infiniteEwensLaw (θ := 1) (by norm_num) {R : EInf | ∀ i j : Fin 3, R.r i.val j.val} =
        (3 : ℝ≥0∞)⁻¹ := by
  refine ⟨coinPartition, coinPartition_probability, coinPartition_invariant, ?_, ?_⟩
  · intro i j hij
    rw [coinPartition_event (measurable_rel i j) (by trivial) hij,
      infiniteEwensLaw_pair (θ := 1) (by norm_num) hij]
    norm_num
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  · let e : Fin 3 ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
    let s : Set EInf := {R | ∀ i j, R.r (e i) (e j)}
    have hs : MeasurableSet s := by
      change MeasurableSet {R : EInf | ∀ i : Fin 3, ∀ j : Fin 3, R.r (e i) (e j)}
      simpa only [Set.ofPred_forall] using
        MeasurableSet.iInter (fun i : Fin 3 =>
          MeasurableSet.iInter (fun j : Fin 3 => measurable_rel (e i) (e j)))
    refine ⟨coinPartition_event hs (by intro i j; trivial) (by
      intro h
      exact (by decide : (0 : ℕ) ≠ 1) (h 0 1)), ?_⟩
    change infiniteEwensLaw (θ := 1) (by norm_num) {R : EInf | ∀ i j, R.r (e i) (e j)} = _
    rw [infiniteEwensLaw_oneBlock (θ := 1) (by norm_num) (n := 2) e]
    norm_num [ascPochhammer_succ_eval, Nat.factorial]
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num

end Rhone.Coalescent
