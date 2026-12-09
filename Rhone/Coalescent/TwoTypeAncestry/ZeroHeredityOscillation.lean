/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.TwoTypeAncestry.ZeroHereditySpacing
public import Rhone.MarkovChain.PathConvergence.IntegerGridOscillation
public import Rhone.MarkovChain.PathProduct

/-! # Negligible probability of oscillation in short windows at zero limiting heredity -/

@[expose] public section

namespace Rhone.Coalescent

open Finset Filter MeasureTheory Matrix Rhone.MarkovChain TwoTypeLineageState
  External.RandomTrees.Skorokhod
open scoped Topology ENNReal

variable {α : Type*} [Fintype α] [DecidableEq α]
local notation "Parts" => Finpartition (univ : Finset α)

variable (w ρ ε : ℕ → ℝ) (hw : ∀ N, 0 ≤ w N)
  (hρ : ∀ N, ρ N ∈ Set.Icc (0 : ℝ) 1) (hε : ∀ N, ε N ∈ Set.Icc (0 : ℝ) 1)
  (u : ∀ N, Fin (N + 1) → ℝ) (hu₀ : ∀ N i, 0 ≤ u N i)
  (hu : ∀ N, u N ᵥ* (twoTypeCountChain N (w N) (ρ N) (ε N) (hw N) (hρ N) (hε N)).P = u N)

local notation "A" => twoTypeAugmentedChain (α := α) w ρ ε hw hρ hε u hu₀ hu
local notation "c" => fun N : ℕ => (N : ℝ) * ε N

noncomputable def twoTypeQuietPartitionProbability (N : ℕ) : ProbabilityMeasure (ℕ → Parts) :=
  ProbabilityMeasure.map
    (⟨(A N).pathLaw (quiet ⊥), inferInstance⟩ : ProbabilityMeasure (ℕ → TwoTypeLineageState N α))
    (fun ω i => (ω i).partition)

section Metric

variable [MetricSpace (Finpartition (univ : Finset α))]
  [SecondCountableTopology (Finpartition (univ : Finset α))]
  [BorelSpace (Finpartition (univ : Finset α))]
  {T : ℝ} [MeasurableSpace (D T (Finpartition (univ : Finset α)))]
  [BorelSpace (D T (Finpartition (univ : Finset α)))]

noncomputable def twoTypeQuietGridProbability (hT : 0 < T) (N : ℕ) :
    ProbabilityMeasure (D T Parts) :=
  (twoTypeQuietPartitionProbability (α := α) w ρ ε hw hρ hε u hu₀ hu N).map
    (integerGridPath (c N) hT)

theorem twoTypeQuietGridProbability_apply (hT : 0 < T) (N : ℕ)
    (E : Set (D T Parts)) (hE : MeasurableSet E) :
    (twoTypeQuietGridProbability (α := α) w ρ ε hw hρ hε u hu₀ hu hT N).toMeasure E =
      (A N).pathLaw (quiet ⊥)
        ((fun ω : ℕ → TwoTypeLineageState N α =>
          integerGridPath (c N) hT (fun i => (ω i).partition)) ⁻¹' E) := by
  have hmap : Measurable (fun (ω : ℕ → TwoTypeLineageState N α) i => (ω i).partition) :=
    Measurable.of_eval fun i =>
      (Measurable.of_discrete (f := partition)).comp (measurable_pi_apply i)
  have hgrid := measurable_integerGridPath (S := Parts) (c N) hT
  unfold twoTypeQuietGridProbability twoTypeQuietPartitionProbability
  change (((A N).pathLaw (quiet ⊥)).map
    (fun (ω : ℕ → TwoTypeLineageState N α) i => (ω i).partition)).map
      (integerGridPath (c N) hT) E = _
  rw [Measure.map_apply hgrid hE, Measure.map_apply hmap (hgrid hE)]
  rfl

theorem eventually_twoTypeQuietGridProbability_oscillation_small {φ η : ℝ}
    (hT : 0 < T) (hφ : 0 < φ) (husum : ∀ N, ∑ i, u N i = 1)
    (hwlim : Tendsto (fun N : ℕ => w N / N) atTop (𝓝 φ))
    (hρlim : Tendsto (fun N : ℕ => (N : ℝ) * ρ N) atTop (𝓝 0))
    (hc : Tendsto c atTop (𝓝 0)) (hεpos : ∀ᶠ N in atTop, 0 < ε N)
    (hη : Tendsto (fun N : ℕ => 1 / ((N : ℝ) * c N)) atTop (𝓝 η))
    (t : ℝ) (ht₀ : 0 < t) (_ht₁ : t < T) (ζ : ℝ≥0∞) (hζ : 0 < ζ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N in atTop,
      (twoTypeQuietGridProbability (α := α) w ρ ε hw hρ hε u hu₀ hu hT N : Measure (D T Parts))
        (pathOscillatesOn (t - δ) (t + δ)) ≤ ζ := by
  obtain ⟨B, hB, hrare⟩ := eventually_twoType_quietVisibleChange_le_clock (α := α)
    w ρ ε hw hρ hε u hu₀ hu hc hεpos hη
  obtain ⟨b, hb₀, hbζ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hζ
  let e := (b : ℝ)
  have he : 0 < e := by exact_mod_cast hb₀
  let δ := min (t / 2) (e / (8 * B))
  have hδ : 0 < δ := lt_min (half_pos ht₀) (div_pos he (by positivity))
  have hl : 0 ≤ t - δ := by
    have h : δ ≤ t / 2 := min_le_left _ _
    linarith
  have hboundδ : B * (2 * δ) ≤ e / 4 := by
    calc
      _ ≤ B * (2 * (e / (8 * B))) := by gcongr; exact min_le_right _ _
      _ = _ := by field_simp; norm_num
  have hflags := tendsto_twoType_badSingletonWindows_zero (α := α) w ρ ε hw hρ hε u hu₀ hu
    hφ hT.le husum hwlim hρlim hc hεpos (fun _ => quiet ⊥)
  have hcpos : ∀ᶠ N in atTop, 0 < c N := by
    filter_upwards [hεpos, eventually_ge_atTop 1] with N he hN
    exact mul_pos (by exact_mod_cast (show 0 < N by omega)) he
  have hBc : Tendsto (fun N => B * c N) atTop (𝓝 0) := by simpa using hc.const_mul B
  have he4 : 0 < e / 4 := by positivity
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hcpos, hrare, hflags.eventually_lt_const he4, hBc.eventually_lt_const he4]
    with N hcN hrareN hflagsN hsmallN
  let U := twoTypeBadSingletonWindows (α := α) N ⌊T / c N⌋₊
  let V := FinChain.markedGridWindow
    (FinChain.quietVisibleChange (S := TwoTypeLineageState N α) count 0 partition)
    (c N) (t - δ) (t + δ)
  let P := (A N).pathLaw (quiet (⊥ : Parts))
  let E : Set (ℕ → TwoTypeLineageState N α) := (fun ω =>
    integerGridPath (c N) hT (fun i => (ω i).partition)) ⁻¹'
      pathOscillatesOn (t - δ) (t + δ)
  have hsub : E ∩ {ω | (ω 0).count = 0} ⊆ U ∪ V := by
    intro ω hω
    obtain ⟨hω, hstart⟩ := hω
    by_cases hflag : ω ∈ U
    · exact Or.inl hflag
    · have hgood : ∀ j < ⌊T / c N⌋₊, (fun s => ω (j + s)) ∉
          FinChain.badSingletonExcursion count 0 (clampCount N 1) partition :=
        fun _ hj h => hflag (Set.mem_iUnion.2 ⟨⟨_, hj⟩, h⟩)
      obtain ⟨i, him, hil, hiu, hi⟩ :=
        integerGridPath_oscillatesOn_has_transition hT hcN (fun k => (ω k).partition) hω
      refine Or.inr ⟨i, hil, hiu, ?_⟩
      exact FinChain.quietVisibleChange_of_no_badSingletonExcursion count 0 (clampCount N 1)
        partition ω ⌊T / c N⌋₊ hstart hgood him.le hi
  have heq : P.real E = P.real (E ∩ {ω | (ω 0).count = 0}) := by
    apply measureReal_congr
    filter_upwards [(A N).ae_eval_zero (quiet (⊥ : Parts))] with ω hω
    simp [hω]
  have hV : P.real V ≤ B * ((t + δ) - (t - δ) + c N) :=
    (A N).pathLaw_real_markedGridWindow_clock_le (quiet (⊥ : Parts))
      (FinChain.quietVisibleChange count 0 partition) B hB.le hcN hl (by linarith) hrareN
  have h : P.real E ≤ P.real U + P.real V :=
    heq.le.trans ((measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_union_le _ _))
  change P.real U < e / 4 at hflagsN
  change B * c N < e / 4 at hsmallN
  have hr : P.real E < e := by nlinarith
  rw [twoTypeQuietGridProbability_apply w ρ ε hw hρ hε u hu₀ hu hT N _
    (isOpen_pathOscillatesOn _ _).measurableSet]
  change P E ≤ ζ
  have hE' : ENNReal.ofReal (P.real E) ≤ ENNReal.ofReal e := ENNReal.ofReal_le_ofReal hr.le
  rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at hE'
  exact hE'.trans (by simpa [e] using hbζ.le)

end Metric

end Rhone.Coalescent
