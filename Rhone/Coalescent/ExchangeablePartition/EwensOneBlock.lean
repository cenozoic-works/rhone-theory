/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.ExchangeablePartition.EwensPartitionLaw
public import Rhone.Coalescent.ExchangeablePartition.RankedPaintboxConverse
public import Rhone.Coalescent.Xi.PaintboxCollision

/-! # One-block sampling probabilities for Ewens partitions -/

@[expose] public section

namespace Rhone.Coalescent

open MeasureTheory Rhone.Probability ExchangeablePartition
open scoped ExchangeablePartition

attribute [local instance] ewensFiniteStateMeasurableSpace ewensFiniteStateDiscreteMeasurableSpace

private noncomputable def oneBlockPartition (n : ℕ) :
    Finpartition (Finset.univ : Finset (Fin (n + 1))) :=
  Finpartition.indiscrete (Finset.univ_nonempty.ne_empty)

private theorem finitePartitionOfSetoid_eq_oneBlockPartition {n : ℕ}
    (ξ : Setoid (Fin (n + 1))) :
    finitePartitionOfSetoid ξ = oneBlockPartition n ↔ ∀ i j, ξ.r i j := by
  classical
  have hpart (i : Fin (n + 1)) : (oneBlockPartition n).part i = Finset.univ := by
    have hmem := (oneBlockPartition n).part_mem.mpr (Finset.mem_univ i)
    simpa [oneBlockPartition, Finpartition.indiscrete] using hmem
  constructor
  · intro h i j
    rw [← finitePartitionOfSetoid_mem_part, h, hpart]
    exact Finset.mem_univ j
  · intro h
    rw [← finitePartitionOfSetoid_finpartitionSetoid (oneBlockPartition n)]
    congr 1
    apply Setoid.ext
    intro i j
    change ξ.r i j ↔ (oneBlockPartition n).part i = (oneBlockPartition n).part j
    simp [h, hpart]

private theorem crpPartition_oneBlock {θ : ℝ} (hθ : 0 < θ) (n : ℕ) :
    crpPartition hθ (n + 1) (oneBlockPartition n) =
      ENNReal.ofReal (θ * n.factorial / (ascPochhammer ℝ (n + 1)).eval θ) := by
  rw [crpPartition_apply]
  simp [oneBlockPartition, Finpartition.indiscrete]

private theorem measure_oneBlock_of_sampling {θ : ℝ} (hθ : 0 < θ)
    (ν : Measure EInf) {n : ℕ} (e : Fin (n + 1) ↪ ℕ)
    (hν : ν.map (fun R => finitePartitionOfSetoid (Setoid.comap e R)) =
      (crpPartition hθ (n + 1)).toMeasure) :
    ν {R : EInf | ∀ i j, R.r (e i) (e j)} =
      ENNReal.ofReal (θ * n.factorial / (ascPochhammer ℝ (n + 1)).eval θ) := by
  let f : EInf → Finpartition (Finset.univ : Finset (Fin (n + 1))) :=
    fun R => finitePartitionOfSetoid (Setoid.comap e R)
  have hpre : f ⁻¹' {oneBlockPartition n} = {R : EInf | ∀ i j, R.r (e i) (e j)} := by
    ext R
    exact finitePartitionOfSetoid_eq_oneBlockPartition (Setoid.comap e R)
  have hf : Measurable f := by
    obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair
      (fun i : Fin (n + 1) => (i : ℕ)) e Fin.val_injective e.injective
    have heq : f = finitePartitionRestriction (n + 1) ∘ permAction σ.symm := by
      funext R
      unfold f finitePartitionRestriction
      congr 1
      apply Setoid.ext
      intro i j
      change R.r (e i) (e j) ↔ R.r (σ i) (σ j)
      rw [hσ i, hσ j]
    rw [heq]
    exact (measurable_finitePartitionRestriction _).comp (measurable_permAction _)
  rw [← hpre, ← Measure.map_apply hf (measurableSet_singleton _), hν,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), crpPartition_oneBlock hθ]

/-- Source: berestycki2009, sec. 1.3.1, Thm 1.6, p. 19. -/
theorem infiniteEwensLaw_oneBlock {θ : ℝ} (hθ : 0 < θ) {n : ℕ} (e : Fin (n + 1) ↪ ℕ) :
    infiniteEwensLaw hθ {R : EInf | ∀ i j, R.r (e i) (e j)} =
      ENNReal.ofReal (θ * n.factorial / (ascPochhammer ℝ (n + 1)).eval θ) :=
  measure_oneBlock_of_sampling hθ _ e (infiniteEwensLaw_finiteSampling hθ e)

/-- Source: berestycki2009, 1.2, p. 9, Thm 1.1, p. 10, Thm 1.6, p. 19. -/
theorem rankedPaintboxMixture_ewens_oneBlock {θ : ℝ} (hθ : 0 < θ) (ρ : Measure RankedMass)
    (hρ : ∀ (n : ℕ) (e : Fin n ↪ ℕ),
      (rankedPaintboxMixture ρ).map (fun R => finitePartitionOfSetoid (Setoid.comap e R)) =
        (crpPartition hθ n).toMeasure)
    {n : ℕ} (e : Fin (n + 1) ↪ ℕ) :
    rankedPaintboxMixture ρ {R : EInf | ∀ i j, R.r (e i) (e j)} =
      ENNReal.ofReal (θ * n.factorial / (ascPochhammer ℝ (n + 1)).eval θ) :=
  measure_oneBlock_of_sampling hθ _ e (hρ (n + 1) e)

private theorem measure_pair_of_sampling {θ : ℝ} (hθ : 0 < θ) (ν : Measure EInf)
    (hν : ∀ e : Fin 2 ↪ ℕ,
      ν.map (fun R => finitePartitionOfSetoid (Setoid.comap e R)) = (crpPartition hθ 2).toMeasure)
    {a b : ℕ} (hab : a ≠ b) :
    ν {R : EInf | R.r a b} = ENNReal.ofReal (1 / (θ + 1)) := by
  let e : Fin 2 ↪ ℕ :=
    ⟨![a, b], by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all⟩
  have hevent : {R : EInf | ∀ i j, R.r (e i) (e j)} = {R : EInf | R.r a b} := by
    ext R
    change (∀ i j, R.r (e i) (e j)) ↔ R.r a b
    constructor
    · intro h
      exact h 0 1
    · intro h i j
      fin_cases i <;> fin_cases j
      · exact R.refl _
      · exact h
      · exact R.symm h
      · exact R.refl _
  rw [← hevent, measure_oneBlock_of_sampling hθ ν e (hν e)]
  congr 1
  norm_num [ascPochhammer_succ_eval]
  field_simp [ne_of_gt hθ, ne_of_gt (show 0 < θ + 1 by positivity)]

/-- Source: berestycki2009, sec. 1.3.1, Thm 1.6, p. 19. -/
theorem infiniteEwensLaw_pair {θ : ℝ} (hθ : 0 < θ) {a b : ℕ} (hab : a ≠ b) :
    infiniteEwensLaw hθ {R : EInf | R.r a b} = ENNReal.ofReal (1 / (θ + 1)) :=
  measure_pair_of_sampling hθ _ (infiniteEwensLaw_finiteSampling hθ) hab

/-- Source: berestycki2009, sec. 1.3.1, Thm 1.6, p. 19. -/
theorem infiniteEwensLaw_pair_eq_iff {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    {a b : ℕ} (hab : a ≠ b) :
    infiniteEwensLaw hθ₁ {R : EInf | R.r a b} =
      infiniteEwensLaw hθ₂ {R : EInf | R.r a b} ↔ θ₁ = θ₂ := by
  rw [infiniteEwensLaw_pair hθ₁ hab, infiniteEwensLaw_pair hθ₂ hab]
  constructor
  · intro h
    have hp₁ : 0 < θ₁ + 1 := by positivity
    have hp₂ : 0 < θ₂ + 1 := by positivity
    have hreal : 1 / (θ₁ + 1) = 1 / (θ₂ + 1) := by
      simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 / (θ₁ + 1)),
        ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 / (θ₂ + 1))]
        using congrArg ENNReal.toReal h
    field_simp [hp₁.ne', hp₂.ne'] at hreal
    linarith
  · rintro rfl
    rfl

/-- Source: berestycki2009, 1.2, p. 9, Thm 1.1, p. 10, Thm 1.6, p. 19. -/
theorem rankedPaintboxMixture_ewens_pair {θ : ℝ} (hθ : 0 < θ) (ρ : Measure RankedMass)
    (hρ : ∀ (n : ℕ) (e : Fin n ↪ ℕ),
      (rankedPaintboxMixture ρ).map (fun R => finitePartitionOfSetoid (Setoid.comap e R)) =
        (crpPartition hθ n).toMeasure)
    {a b : ℕ} (hab : a ≠ b) :
    rankedPaintboxMixture ρ {R : EInf | R.r a b} = ENNReal.ofReal (1 / (θ + 1)) :=
  measure_pair_of_sampling hθ _ (hρ 2) hab

/-- Source: berestycki2009, 1.2, p. 9, Thm 1.1, p. 10, Thm 1.6, p. 19. -/
theorem ewens_directingLaw_collisionMass {θ : ℝ} (hθ : 0 < θ) (ρ : Measure RankedMass)
    (hρ : ∀ (n : ℕ) (e : Fin n ↪ ℕ),
      (rankedPaintboxMixture ρ).map (fun R => finitePartitionOfSetoid (Setoid.comap e R)) =
        (crpPartition hθ n).toMeasure) :
    ∫⁻ s, paintboxCollisionMass s ∂ρ = ENNReal.ofReal (1 / (θ + 1)) := by
  have h01 : (0 : ℕ) ≠ 1 := by decide
  rw [← rankedPaintboxMixture_ewens_pair hθ ρ hρ h01,
    rankedPaintboxMixture_apply _ _ (measurable_rel 0 1)]
  apply lintegral_congr
  intro s
  change paintboxCollisionMass s =
    ((iidColourMeasure s.1).map paintboxRel) {R : EInf | R.r 0 1}
  rw [Measure.map_apply
    (measurable_paintboxRel (fun i => measurable_pi_apply i)) (measurable_rel 0 1)]
  have hpre : paintboxRel ⁻¹' {R : EInf | R.r 0 1} = {z | z 0 = z 1 ∧ 1 ≤ z 0} := by
    ext z
    simp [paintboxRel_rel, h01]
  rw [hpre, iidColourMeasure_pair_collision s _ _ h01]

end Rhone.Coalescent
