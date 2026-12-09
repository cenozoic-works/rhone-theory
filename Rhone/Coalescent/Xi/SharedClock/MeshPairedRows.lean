/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.SharedClock.MeshGoodWord

/-! # Independent paint rows after conditioning on finite tag words -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent.ExchangeablePartition

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

private theorem pi_smul_constant_rows {J β : Type*} [Fintype J] [MeasurableSpace β]
    (a : J → ℝ≥0∞) (ha : ∀ i, a i ≠ ∞)
    (μ : Measure β) [IsProbabilityMeasure μ] :
    Measure.pi (fun i => a i • μ) = (∏ i, a i) • Measure.pi (fun _ : J => μ) := by
  let _ (i : J) : IsFiniteMeasure (a i • μ) := ⟨by
    rw [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact lt_top_iff_ne_top.mpr (ha i)⟩
  apply Measure.pi_eq
  intro S hS
  rw [Measure.smul_apply, smul_eq_mul, Measure.pi_pi, ← prod_mul_distrib]
  simp only [Measure.smul_apply, smul_eq_mul]

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem iidPairedStream_restrict_map_rows
    {J A B : Type*} [Fintype J] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace B] (τ : Measure A) (μ : Measure B)
    [IsProbabilityMeasure τ] [IsProbabilityMeasure μ] (e : J → ℕ) (he : Function.Injective e)
    (q : J → A) :
    ((Measure.infinitePi (fun _ : ℕ => τ.prod μ)).restrict
        {z | ∀ j : J, (z (e j)).1 = q j}).map (fun z (j : J) => (z (e j)).2) =
      (∏ j : J, τ {q j}) • Measure.pi (fun _ : J => μ) := by
  let f (z : ℕ → A × B) (j : J) := z (e j)
  let g (w : J → A × B) (j : J) := (w j).2
  let C := Set.pi Set.univ (fun j : J => ({q j} : Set A) ×ˢ (Set.univ : Set B))
  have hf : Measurable f := Measurable.of_eval fun j => measurable_pi_apply _
  have hg : Measurable g := Measurable.of_eval fun j => measurable_snd.comp (measurable_pi_apply _)
  have hC : MeasurableSet C :=
    MeasurableSet.univ_pi fun _ => (measurableSet_singleton _).prod MeasurableSet.univ
  have hpre : {z : ℕ → A × B | ∀ j : J, (z (e j)).1 = q j} = f ⁻¹' C := by
    ext z
    simp [C, f]
  rw [hpre]
  change ((Measure.infinitePi (fun _ : ℕ => τ.prod μ)).restrict (f ⁻¹' C)).map (g ∘ f) = _
  rw [← Measure.map_map hg hf, ← Measure.restrict_map hf hC,
    show (Measure.infinitePi (fun _ : ℕ => τ.prod μ)).map f = _ from
      iidStream_map_injective_selection _ _ he, Measure.infinitePi_eq_pi]
  change ((Measure.pi (fun _ : J => τ.prod μ)).restrict C).map g = _
  rw [show C = Set.pi Set.univ (fun j : J => ({q j} : Set A) ×ˢ (Set.univ : Set B)) from rfl,
    Measure.restrict_pi_pi]
  have hrow (j : J) :
      (((τ.prod μ).restrict (({q j} : Set A) ×ˢ Set.univ)).map Prod.snd) =
        τ {q j} • μ := by
    rw [← Measure.restrict_prod_eq_prod_univ, Measure.map_snd_prod, Measure.restrict_apply_univ]
  let _ (j : J) : IsFiniteMeasure
      (((τ.prod μ).restrict (({q j} : Set A) ×ˢ Set.univ)).map Prod.snd) := by
    rw [hrow]
    refine ⟨?_⟩
    simpa only [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one] using
      (measure_lt_top τ ({q j} : Set A))
  unfold g
  rw [Measure.pi_map_pi (fun j => measurable_snd.aemeasurable)]
  simp_rw [hrow]
  exact pi_smul_constant_rows _ (fun j => measure_ne_top τ {q j}) μ

end Rhone.Coalescent.ExchangeablePartition
