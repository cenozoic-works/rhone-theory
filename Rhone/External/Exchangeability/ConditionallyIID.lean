/-
Copyright (c) 2025 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
/-
Provenance:
  source: https://github.com/cameronfreer/exchangeability
  commit: e0532e59ceff23edab44dda9ab0655debbc9cc22
  path: Exchangeability/ConditionallyIID.lean
  license: Apache-2.0
  authors: Cameron Freer
  bib: freer2026_exchangeability_martingale
  declarations: Rhone.Coalescent.External.MeasureTheory.Measure.pi_isProbabilityMeasure <- MeasureTheory.Measure.pi_isProbabilityMeasure, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/ConditionallyIID.lean]
    Rhone.Coalescent.External.MeasureTheory.Measure.pi_comp_perm <- MeasureTheory.Measure.pi_comp_perm, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/ConditionallyIID.lean]
    Rhone.Coalescent.External.Exchangeability.ConditionallyIID <- Exchangeability.ConditionallyIID, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/ConditionallyIID.lean]
    Rhone.Coalescent.External.Exchangeability.exchangeable_of_conditionallyIID <- Exchangeability.exchangeable_of_conditionallyIID, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/ConditionallyIID.lean]
    Rhone.Coalescent.External.MeasureTheory.Measure.bind_map_comm <- MeasureTheory.Measure.bind_map_comm [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/ConditionallyIID.lean]
  changes: Ported from Lean v4.30.0 to v4.35.0-rc3; wrapped declarations in
    Rhone.Coalescent.External; updated Mathlib proof APIs without changing statements;
    converted to public modules; shortened comments.
Source: freer2026_exchangeability_martingale, “Exchangeability/ConditionallyIID.lean”.
-/
module
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Constructions.Pi
public import Rhone.External.Exchangeability.Contractability
public import Rhone.External.Exchangeability.Probability.MeasureKernels
/-! # Imported exchangeability: ConditionallyIID -/
@[expose] public section
namespace Rhone.Coalescent.External
open _root_.MeasureTheory _root_.ProbabilityTheory
variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
namespace MeasureTheory.Measure
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/ConditionallyIID.lean:
pi_isProbabilityMeasure”. -/
instance pi_isProbabilityMeasure {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, SigmaFinite (μ i)] :
    IsProbabilityMeasure (Measure.pi μ) := by
  constructor
  simp [measure_univ]
/--
Source: freer2026_exchangeability_martingale, “Exchangeability/ConditionallyIID.lean: pi_comp_perm”.
-/
theorem pi_comp_perm {ι : Type*} [Fintype ι] {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [SigmaFinite ν] (σ : Equiv.Perm ι) :
    Measure.map (fun f : ι → α => f ∘ σ) (Measure.pi fun _ : ι => ν) =
      Measure.pi fun _ : ι => ν := by
  classical
  convert (MeasureTheory.measurePreserving_piCongrLeft
    (α := fun _ : ι => α) (μ := fun _ : ι => ν) (f := σ.symm)).map_eq using 2
  ext g i
  simp [Function.comp, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/ConditionallyIID.lean:
bind_map_comm”. -/
theorem bind_map_comm {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure Ω} {κ : Ω → Measure α} (hκ : Measurable κ) {f : α → β}
    (hf : Measurable f) :
    (μ.bind κ).map f = μ.bind (fun ω => (κ ω).map f) := by
  classical
  calc (μ.bind κ).map f
      = Measure.join (Measure.map (fun η => η.map f) (Measure.map κ μ)) := by
        simp only [Measure.bind, Measure.join_map_map hf]
    _ = Measure.join (Measure.map (fun ω => (κ ω).map f) μ) := by
        rw [Measure.map_map (Measure.measurable_map f hf) hκ]; rfl
    _ = μ.bind (fun ω => (κ ω).map f) := rfl
end MeasureTheory.Measure
namespace Exchangeability
def ConditionallyIID (μ : Measure Ω) (X : ℕ → Ω → α) : Prop :=
  ∃ ν : Ω → Measure α,
    (∀ ω, IsProbabilityMeasure (ν ω)) ∧
    (∀ B, MeasurableSet B → Measurable (fun ω => ν ω B)) ∧
      ∀ (m : ℕ) (k : Fin m → ℕ), StrictMono k →
        Measure.map (fun ω => fun i : Fin m => X (k i) ω) μ
          = μ.bind (fun ω => Measure.pi fun _ : Fin m => ν ω)
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/ConditionallyIID.lean:
exchangeable_of_conditionallyIID”. -/
theorem exchangeable_of_conditionallyIID {μ : Measure Ω} {X : ℕ → Ω → α}
    (hX_meas : ∀ i, Measurable (X i)) (hX : ConditionallyIID μ X) :
    Exchangeable μ X := by
  intro n σ
  obtain ⟨ν, hν_prob, hν_meas_coe, hν_eq⟩ := hX
  have h_id : Measure.map (fun ω i => X i.val ω) μ =
              μ.bind (fun ω => Measure.pi fun _ : Fin n => ν ω) :=
    hν_eq n (fun i => i.val) (fun _ _ => id)
  have hXvec_meas : Measurable (fun ω => fun i : Fin n => X i.val ω) := by
    fun_prop
  have hperm_meas : Measurable (fun f : Fin n → α => f ∘ σ) := by
    fun_prop
  calc Measure.map (fun ω i => X (σ i).val ω) μ
      = Measure.map (fun f => f ∘ σ) (Measure.map (fun ω i => X i.val ω) μ) :=
          (Measure.map_map hperm_meas hXvec_meas).symm
    _ = Measure.map (fun f => f ∘ σ) (μ.bind (fun ω => Measure.pi fun _ : Fin n => ν ω)) := by
          rw [h_id]
    _ = μ.bind (fun ω => Measure.map (fun f => f ∘ σ) (Measure.pi fun _ : Fin n => ν ω)) :=
          MeasureTheory.Measure.bind_map_comm
            (measurable_measure_pi ν hν_prob hν_meas_coe) hperm_meas
    _ = μ.bind (fun ω => Measure.pi fun _ : Fin n => ν ω) := by
          simp_rw [MeasureTheory.Measure.pi_comp_perm σ]
    _ = Measure.map (fun ω i => X i.val ω) μ := h_id.symm
end Exchangeability
end Rhone.Coalescent.External
