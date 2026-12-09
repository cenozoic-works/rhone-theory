/-
Copyright (c) 2025 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
/-
Provenance:
  source: https://github.com/cameronfreer/exchangeability
  commit: e0532e59ceff23edab44dda9ab0655debbc9cc22
  path: Exchangeability/Probability/MeasureKernels.lean
  license: Apache-2.0
  authors: Cameron Freer
  bib: freer2026_exchangeability_martingale
  declarations: Rhone.Coalescent.External.measurable_measure_pi <- measurable_measure_pi, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Probability/MeasureKernels.lean]
    Rhone.Coalescent.External.rectangles_isPiSystem <- rectangles_isPiSystem, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Probability/MeasureKernels.lean]
    _private.Rhone.Coalescent.External.Exchangeability.Probability.MeasureKernels.0.Rhone.Coalescent.External.univ_pi_eq_setOf_forall <- _private.Exchangeability.Probability.MeasureKernels.0.univ_pi_eq_setOf_forall, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Probability/MeasureKernels.lean]
    Rhone.Coalescent.External.aemeasurable_measure_pi <- aemeasurable_measure_pi, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Probability/MeasureKernels.lean]
    Rhone.Coalescent.External.rectangles_generate_pi_sigma <- rectangles_generate_pi_sigma [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Probability/MeasureKernels.lean]
  changes: Ported from Lean v4.30.0 to v4.35.0-rc3; wrapped declarations in
    Rhone.Coalescent.External; updated Mathlib proof APIs without changing statements;
    converted to public modules; shortened comments.
Source: freer2026_exchangeability_martingale, “Exchangeability/Probability/MeasureKernels.lean”.
-/
module
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.PiSystem
public import Mathlib.Probability.Kernel.Basic
/-! # Imported exchangeability: Probability / MeasureKernels -/
@[expose] public section
namespace Rhone.Coalescent.External
noncomputable section
open scoped BigOperators _root_.MeasureTheory
open _root_.MeasureTheory _root_.ProbabilityTheory _root_.Set
variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/Probability/MeasureKernels.lean:
univ_pi_eq_setOf_forall”. -/
private lemma univ_pi_eq_setOf_forall {ι : Type*} {α : Type*} (B : ι → Set α) :
    Set.univ.pi B = {x | ∀ i, x i ∈ B i} := by
  ext x; simp [Set.pi]
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/Probability/MeasureKernels.lean:
rectangles_isPiSystem”. -/
lemma rectangles_isPiSystem {m : ℕ} {α : Type*} [MeasurableSpace α] :
    IsPiSystem {S : Set (Fin m → α) | ∃ (B : Fin m → Set α),
      (∀ i, MeasurableSet (B i)) ∧ S = {x | ∀ i, x i ∈ B i}} := by
  intro S₁ hS₁ S₂ hS₂ _hne
  obtain ⟨B₁, hB₁_meas, rfl⟩ := hS₁
  obtain ⟨B₂, hB₂_meas, rfl⟩ := hS₂
  use fun i => B₁ i ∩ B₂ i
  constructor
  · intro i
    exact (hB₁_meas i).inter (hB₂_meas i)
  · ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro ⟨h₁, h₂⟩ i
      exact ⟨h₁ i, h₂ i⟩
    · intro h
      exact ⟨fun i => (h i).1, fun i => (h i).2⟩
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/Probability/MeasureKernels.lean:
rectangles_generate_pi_sigma”. -/
lemma rectangles_generate_pi_sigma {m : ℕ} {α : Type*} [MeasurableSpace α] :
    (inferInstance : MeasurableSpace (Fin m → α)) =
    MeasurableSpace.generateFrom {S : Set (Fin m → α) | ∃ (B : Fin m → Set α),
      (∀ i, MeasurableSet (B i)) ∧ S = {x | ∀ i, x i ∈ B i}} := by
  have set_eq : {S : Set (Fin m → α) | ∃ (B : Fin m → Set α),
      (∀ i, MeasurableSet (B i)) ∧ S = {x | ∀ i, x i ∈ B i}} =
      Set.pi univ '' Set.pi univ fun i : Fin m => {s : Set α | MeasurableSet s} := by
    ext S
    constructor
    · intro ⟨B, hB_meas, hS⟩
      use fun i => B i
      simp only [Set.mem_pi]
      constructor
      · exact fun i _ => hB_meas i
      · rw [univ_pi_eq_setOf_forall]; exact hS.symm
    · intro ⟨B, hB_mem, hS⟩
      simp only [Set.mem_pi, Set.mem_univ, Set.mem_ofPred_eq] at hB_mem hS
      use B
      constructor
      · exact fun i => hB_mem i (Set.mem_univ i)
      · rw [← univ_pi_eq_setOf_forall]; exact hS.symm
  rw [set_eq]
  exact generateFrom_pi.symm
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/Probability/MeasureKernels.lean:
measurable_measure_pi”. -/
@[fun_prop]
lemma measurable_measure_pi {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {m : ℕ}
    (ν : Ω → Measure α) (hν_prob : ∀ ω, IsProbabilityMeasure (ν ω))
    (hν_meas : ∀ s, MeasurableSet s → Measurable (fun ω => ν ω s)) :
    Measurable fun ω => Measure.pi fun _ : Fin m => ν ω := by
  classical
  let κ : Ω → Measure (Fin m → α) := fun ω => Measure.pi fun _ : Fin m => ν ω
  let 𝒞 : Set (Set (Fin m → α)) :=
    {S | ∃ (B : Fin m → Set α), (∀ i, MeasurableSet (B i)) ∧
        S = {x | ∀ i, x i ∈ B i}}
  have h_gen : (inferInstance : MeasurableSpace (Fin m → α))
      = MeasurableSpace.generateFrom 𝒞 :=
    rectangles_generate_pi_sigma (m := m) (α := α)
  have h_pi : IsPiSystem 𝒞 := rectangles_isPiSystem (m := m) (α := α)
  have h_basic : ∀ t ∈ 𝒞, Measurable fun ω => κ ω t := by
    intro t ht
    rcases ht with ⟨B, hB, rfl⟩
    have rect : (fun ω => κ ω {x : Fin m → α | ∀ i, x i ∈ B i})
        = fun ω => ∏ i : Fin m, ν ω (B i) := by
      funext ω
      have : {x : Fin m → α | ∀ i, x i ∈ B i}
          = Set.univ.pi fun i => B i := by
        ext x; simp [Set.pi]
      simp [κ, this, Measure.pi_pi]
    have hfac : ∀ i, Measurable fun ω => ν ω (B i) := fun i => hν_meas (B i) (hB i)
    have hmeas : Measurable fun ω => ∏ i : Fin m, ν ω (B i) :=
      Finset.measurable_prod _ fun i _ => hfac i
    simpa [κ, rect]
  have hκ_prob : ∀ ω, IsProbabilityMeasure (κ ω) := fun ω => by
    let : ∀ _ : Fin m, IsProbabilityMeasure (ν ω) := fun _ => hν_prob ω
    simp only [κ]; infer_instance
  exact Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (μ := κ) (S := 𝒞) h_gen h_pi h_basic
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/Probability/MeasureKernels.lean:
aemeasurable_measure_pi”. -/
lemma aemeasurable_measure_pi {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} {m : ℕ}
    (ν : Ω → Measure α) (hν_prob : ∀ ω, IsProbabilityMeasure (ν ω))
    (hν_meas : ∀ s, MeasurableSet s → Measurable (fun ω => ν ω s)) :
    AEMeasurable (fun ω => Measure.pi fun _ : Fin m => ν ω) μ :=
  (measurable_measure_pi ν hν_prob hν_meas).aemeasurable
end
end Rhone.Coalescent.External
