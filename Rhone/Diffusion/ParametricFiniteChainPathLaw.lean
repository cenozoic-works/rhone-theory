/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/

module

public import Rhone.MarkovChain.LumpingTrajectory
public import Mathlib.MeasureTheory.Measure.GiryMonad

/-! # Finite-chain trajectory laws measurable in parameters. -/

@[expose] public section
namespace Rhone.Diffusion
open MeasureTheory ProbabilityTheory Finset

set_option linter.unusedDecidableInType false in
theorem finiteChain_pathLaw_measurable_parameters
    {A S : Type*} [MeasurableSpace A] [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (C : A → Rhone.MarkovChain.FinChain S)
    (hC : ∀ x y, Measurable (fun a => (C a).P x y))
    (z : A → S) (hz : Measurable z) :
    Measurable (fun a => (C a).pathLaw (z a)) := by
  classical
  have hPrefix (n : ℕ) (y : (i : Finset.Iic n) → S) :
      Measurable (fun a => (C a).pathLaw (z a)
        ((Finset.Iic n).restrict ⁻¹' {y})) := by
    let v : ℕ → S := fun i => y ⟨min i n, Finset.mem_Iic.2 (min_le_right i n)⟩
    have hset : (Finset.Iic n).restrict ⁻¹' ({y} : Set ((i : Finset.Iic n) → S)) =
        {ω : ℕ → S | ∀ i ≤ n, ω i = v i} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      constructor
      · rintro rfl i hi
        change ω i = ω (min i n)
        rw [min_eq_left hi]
      · intro hω
        funext i
        have hi' : (i : ℕ) ≤ n := Finset.mem_Iic.1 i.2
        change ω i = y i
        rw [hω i hi']
        exact congrArg y (Subtype.ext (min_eq_left hi'))
    have hReal : Measurable (fun a => ((C a).pathLaw (z a)).real
        ((Finset.Iic n).restrict ⁻¹' {y})) := by
      simp_rw [hset, Rhone.MarkovChain.FinChain.pathLaw_real_cylinder]
      exact (Measurable.ite (measurableSet_eq_fun hz measurable_const)
        measurable_const measurable_const).mul
        ((Finset.range n).measurable_prod fun i _ => hC (v i) (v (i + 1)))
    have heq : (fun a => ENNReal.ofReal (((C a).pathLaw (z a)).real
        ((Finset.Iic n).restrict ⁻¹' {y}))) =
        (fun a => (C a).pathLaw (z a) ((Finset.Iic n).restrict ⁻¹' {y})) := by
      funext a
      exact ofReal_measureReal (measure_ne_top _ _)
    rw [← heq]
    exact hReal.ennreal_ofReal
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (S := measurableCylinders (fun _ : ℕ => S))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
  intro b hb
  rw [measurableCylinders_nat] at hb
  simp only [Set.mem_iUnion, Set.mem_singleton_iff] at hb
  obtain ⟨n, D, hD, rfl⟩ := hb
  let f : Finset ((i : Finset.Iic n) → S) := Finset.univ.filter (fun y => y ∈ D)
  have hDset : (↑f : Set ((i : Finset.Iic n) → S)) = D := by
    ext y
    simp [f]
  have hSum (a : A) :
      (C a).pathLaw (z a) (cylinder (Finset.Iic n) D) =
        ∑ y ∈ f, (C a).pathLaw (z a) ((Finset.Iic n).restrict ⁻¹' {y}) := by
    rw [sum_measure_preimage_singleton f
      (fun y _ => (Finset.measurable_restrict _) (measurableSet_singleton y)), hDset]
    rfl
  simp_rw [hSum]
  exact f.measurable_sum fun y _ => hPrefix n y

end Rhone.Diffusion
