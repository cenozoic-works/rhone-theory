/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.PathConvergence.IntegerGridOscillation
public import Rhone.MarkovChain.JumpProcesses.RareTransitionSpacing

/-! # Bounds on local oscillation for grid observations with marked jumps -/

@[expose] public section

namespace Rhone.MarkovChain.FinChain

open Filter MeasureTheory External.RandomTrees.Skorokhod
open scoped ENNReal Topology

variable {O : Type*} [MetricSpace O] [DiscreteTopology O] [SecondCountableTopology O]
  [MeasurableSpace O] [BorelSpace O]
  {T : ℝ} [MeasurableSpace (D T O)] [BorelSpace (D T O)]

theorem pathLaw_real_map_gridObservation_oscillation_le
    {S : Type*} [Fintype S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (A : FinChain S) (x : S) (J : S → S → Prop) (v : (ℕ → S) → (ℕ → O))
    (hv : Measurable v)
    (hmark : ∀ᵐ ω ∂A.pathLaw x,
      ∀ i, v ω i ≠ v ω (i + 1) → J (ω i) (ω (i + 1)))
    (B : ℝ) (hB : 0 ≤ B) {step l u : ℝ} (hT : 0 < T) (hs : 0 < step)
    (hl : 0 ≤ l) (hlu : l ≤ u)
    (hrare : ∀ y, (A.kernel y).real {z | J y z} ≤ B * step) :
    ((A.pathLaw x).map (integerGridPath step hT ∘ v)).real (pathOscillatesOn l u) ≤
      B * (u - l + step) := by
  let P := A.pathLaw x
  let f := integerGridPath step hT ∘ v
  have hf : Measurable f := (measurable_integerGridPath step hT).comp hv
  have hsub : ∀ᵐ ω ∂P, ω ∈ f ⁻¹' pathOscillatesOn l u → ω ∈ markedGridWindow J step l u := by
    filter_upwards [hmark] with ω hm ho
    obtain ⟨i, _, hi, hj, hne⟩ :=
      integerGridPath_oscillatesOn_has_transition hT hs (v ω) ho
    exact ⟨i, hi, hj, hm i hne⟩
  change (P.map f).real (pathOscillatesOn l u) ≤ _
  rw [measureReal_def, Measure.map_apply hf (isOpen_pathOscillatesOn _ _).measurableSet,
    ← measureReal_def]
  have hm : P.real (f ⁻¹' pathOscillatesOn l u) ≤ P.real (markedGridWindow J step l u) :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
  exact hm.trans (A.pathLaw_real_markedGridWindow_clock_le x J B hB hs hl hlu hrare)

theorem eventually_gridObservation_oscillation_small_of_rare
    {S : ℕ → Type*} [∀ N, Fintype (S N)] [∀ N, MeasurableSpace (S N)]
    [∀ N, DiscreteMeasurableSpace (S N)]
    (A : ∀ N, FinChain (S N)) (x : ∀ N, S N) (step : ℕ → ℝ) (hT : 0 < T)
    (J : ∀ N, S N → S N → Prop) (v : ∀ N, (ℕ → S N) → (ℕ → O))
    (hv : ∀ N, Measurable (v N))
    (hmark : ∀ N, ∀ᵐ ω ∂(A N).pathLaw (x N),
      ∀ i, v N ω i ≠ v N ω (i + 1) → J N (ω i) (ω (i + 1)))
    (hs : Tendsto step atTop (𝓝 0)) (hspos : ∀ᶠ N in atTop, 0 < step N)
    {B : ℝ} (hB : 0 < B)
    (hrare : ∀ᶠ N in atTop, ∀ y, ((A N).kernel y).real {z | J N y z} ≤ B * step N)
    (t : ℝ) (ht : 0 < t) {ζ : ℝ≥0∞} (hζ : 0 < ζ) :
    ∃ δ > 0, ∀ᶠ N in atTop,
      (((A N).pathLaw (x N)).map (integerGridPath (step N) hT ∘ v N))
        (pathOscillatesOn (t - δ) (t + δ)) ≤ ζ := by
  obtain ⟨b, hb, hbζ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hζ
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  let δ := min (t / 2) (b / (4 * B))
  have hδ : 0 < δ := lt_min (half_pos ht) (div_pos hbr (by positivity))
  have hl : 0 ≤ t - δ := by linarith [min_le_left (t / 2) (b / (4 * B) : ℝ)]
  have hsmall : ∀ᶠ N in atTop, B * step N < b / 2 :=
    (by simpa using hs.const_mul B : Tendsto (fun N => B * step N) atTop (𝓝 0)).eventually_lt_const
      (by positivity)
  have hwidth : B * (2 * δ) ≤ b / 2 := by
    calc
      _ ≤ B * (2 * (b / (4 * B))) := by gcongr; exact min_le_right _ _
      _ = _ := by field_simp; ring
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hspos, hrare, hsmall] with N hsN hrareN hsmallN
  let P := ((A N).pathLaw (x N)).map (integerGridPath (step N) hT ∘ v N)
  let E : Set (D T O) := pathOscillatesOn (t - δ) (t + δ)
  have h : P.real E ≤ b := by
    have hp := (A N).pathLaw_real_map_gridObservation_oscillation_le (x N) (J N) (v N)
      (hv N) (hmark N) B hB.le hT hsN hl (show t - δ ≤ t + δ by linarith) hrareN
    change P.real E ≤ B * ((t + δ) - (t - δ) + step N) at hp
    linarith
  have he := ENNReal.ofReal_le_ofReal h
  have : IsFiniteMeasure P := by dsimp [P]; infer_instance
  rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at he
  exact he.trans (by simpa using hbζ.le)

end Rhone.MarkovChain.FinChain
