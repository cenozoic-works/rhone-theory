/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.TwoTypeAncestry.TypedGridFDD
public import Rhone.MarkovChain.JumpProcesses.QuietExcursionCollapse
public import Rhone.Probability.WeakConvergence.WeakLawTruncation

/-! # Finite-dimensional convergence after collapsing high-type excursions -/

@[expose] public section

namespace Rhone.Coalescent

open Filter Finset Matrix MeasureTheory Rhone.MarkovChain TwoTypeLineageState
open Rhone.MarkovChain.External.RandomTrees.Skorokhod
open scoped Topology NNReal

variable {α : Type*} [Fintype α] [DecidableEq α]
local notation "Parts" => Finpartition (univ : Finset α)

variable (w ρ ε : ℕ → ℝ) (hw : ∀ N, 0 ≤ w N)
  (hρ : ∀ N, ρ N ∈ Set.Icc (0 : ℝ) 1) (hε : ∀ N, ε N ∈ Set.Icc (0 : ℝ) 1)
  (u : ∀ N, Fin (N + 1) → ℝ) (hu₀ : ∀ N i, 0 ≤ u N i)
  (hu : ∀ N, u N ᵥ* (twoTypeCountChain N (w N) (ρ N) (ε N) (hw N) (hρ N) (hε N)).P = u N)

local notation "A" => twoTypeAugmentedChain (α := α) w ρ ε hw hρ hε u hu₀ hu
local notation "c" => fun N : ℕ => (N : ℝ) * ε N

theorem twoTypeQuiet_pathLaw_real_nonquiet_le (husum : ∀ N, ∑ i, u N i = 1)
    {N : ℕ} (hpos : 0 < u N 0) (x : Parts) (k : ℕ) :
    ((A N).pathLaw (quiet x)).real {ω | (ω k).count ≠ 0} ≤ (1 - u N 0) / u N 0 := by
  let C := twoTypeCountChain N (w N) (ρ N) (ε N) (hw N) (hρ N) (hε N)
  let R := C.stationaryReverse (u N) (hu₀ N) (hu N)
  let F (ω : ℕ → TwoTypeLineageState N α) i := (ω i).count
  have hm : Measurable F := Measurable.of_eval fun i =>
    Measurable.of_discrete.comp (measurable_pi_apply i)
  have hL : (A N).Lumps count R :=
    TwoTypeAugmented.chainForAll_lumps_count (w N) (ρ N) (ε N) (hw N) (hρ N) (hε N) R
  have hE : MeasurableSet {ω : ℕ → Fin (N + 1) | ω k ≠ 0} :=
    ((measurableSet_singleton 0).preimage (measurable_pi_apply k)).compl
  have h := R.stationary_pathLaw_real_eval_ne_le (hu₀ N) (husum N)
    (C.stationaryReverse_stationary (hu₀ N) (hu N)) 0 hpos k
  rw [← show ((A N).pathLaw (quiet x)).map F = R.pathLaw 0 from hL.map_pathLaw (quiet x),
    map_measureReal_apply hm hE] at h
  exact h

variable [MetricSpace (Finpartition (univ : Finset α))]
  [SecondCountableTopology (Finpartition (univ : Finset α))]
  [BorelSpace (Finpartition (univ : Finset α))]
  {T : ℝ} [MeasurableSpace (D T (Finpartition (univ : Finset α)))]
  [BorelSpace (D T (Finpartition (univ : Finset α)))]

noncomputable def twoTypeQuietCollapsedGridProbability (hT : 0 < T) (N : ℕ) :
    ProbabilityMeasure (D T Parts) :=
  ProbabilityMeasure.map
    (⟨(A N).pathLaw (quiet ⊥), inferInstance⟩ :
      ProbabilityMeasure (ℕ → TwoTypeLineageState N α))
      (integerGridPath (c N) hT ∘ FinChain.collapseQuietExcursions count 0 partition)

omit [SecondCountableTopology Parts] [BorelSpace Parts] in
theorem tendsto_twoTypeQuietCollapsedGridProbability_real_cylinder
    (husum : ∀ N, ∑ i, u N i = 1) {φ r : ℝ} (hφ : 0 < φ) (hr : 0 ≤ r)
    (hwlim : Tendsto (fun N : ℕ => w N / N) atTop (𝓝 φ))
    (hρlim : Tendsto (fun N : ℕ => (N : ℝ) * ρ N) atTop (𝓝 r))
    (hc : Tendsto c atTop (𝓝 0)) (hεpos : ∀ᶠ N in atTop, 0 < ε N)
    (η : ℝ≥0) (hη : Tendsto (fun N : ℕ => 1 / ((N : ℝ) * c N)) atTop (𝓝 (η : ℝ)))
    (hT : 0 < T) {m : ℕ} (t : Fin m → Set.Icc (0 : ℝ) T) (ht : Monotone t)
    (y : Fin m → Parts) :
    Tendsto (fun N =>
      (twoTypeQuietCollapsedGridProbability w ρ ε hw hρ hε u hu₀ hu hT N).toMeasure.real
        {p | ∀ i, p (t i) = y i}) atTop
      (𝓝 (((lambdaPartitionChain α (excursionLambda η (founderCaptureLaw φ r hφ hr)))
        |>.pathProbabilityMeasure ⊥ hT).toMeasure.real {p | ∀ i, p (t i) = y i})) := by
  let E : Set (D T Parts) := {p | ∀ i, p (t i) = y i}
  have hE : MeasurableSet E := by
    have he : E = ⋂ i : Fin m, (fun p : D T Parts => p (t i)) ⁻¹' {y i} := by
      ext p
      simp [E]
    rw [he]
    exact MeasurableSet.iInter fun i =>
      measurable_skorokhod_eval_finite (t i) (measurableSet_singleton _)
  let P (N : ℕ) := twoTypeQuietCollapsedGridProbability (α := α) w ρ ε hw hρ hε u hu₀ hu hT N
  let Q (N : ℕ) := twoTypeQuietGridProbability (α := α) w ρ ε hw hρ hε u hu₀ hu hT N
  have hlim := tendsto_twoTypeCountChain_stationary_nonquiet w ρ ε hw hρ hε u hu₀ hu
    hr husum hρlim hc
  have hquiet : Tendsto (fun N => u N 0) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hlim
  have hratio : Tendsto (fun N => (m : ℝ) * ((1 - u N 0) / u N 0)) atTop (𝓝 0) := by
    simpa using (hlim.div hquiet one_ne_zero).const_mul (m : ℝ)
  have hclose : Tendsto (fun N => |(P N).toMeasure.real E - (Q N).toMeasure.real E|)
      atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hratio
    filter_upwards [eventually_ge_atTop 1, hεpos, hquiet.eventually_const_lt zero_lt_one]
      with N hN he huN
    have hclock : 0 < c N := mul_pos (by exact_mod_cast (show 0 < N by omega)) he
    let μ : ProbabilityMeasure (ℕ → TwoTypeLineageState N α) :=
      ⟨(A N).pathLaw (quiet ⊥), inferInstance⟩
    let f : (ℕ → TwoTypeLineageState N α) → D T Parts := integerGridPath (c N) hT ∘
      (FinChain.collapseQuietExcursions count 0 partition)
    let g : (ℕ → TwoTypeLineageState N α) → D T Parts := integerGridPath (c N) hT ∘
      (fun (ω : ℕ → TwoTypeLineageState N α) i => (ω i).partition)
    let B (i : Fin m) : Set (ℕ → TwoTypeLineageState N α) :=
      {ω | (ω ⌊(t i : ℝ) / c N⌋₊).count ≠ 0}
    have hf : Measurable f := (measurable_integerGridPath _ _).comp
      (FinChain.measurable_collapseQuietExcursions _ _ _ MeasurableSet.of_discrete
        Measurable.of_discrete)
    have hg : Measurable g := (measurable_integerGridPath _ _).comp
      (Measurable.of_eval fun i =>
        (Measurable.of_discrete (f := partition)).comp (measurable_pi_apply i))
    let obs (p : D T Parts) (i : Fin m) := p (t i)
    have hobs : Measurable obs := Measurable.of_eval fun i =>
      measurable_skorokhod_eval_finite (t i)
    have hy : MeasurableSet ({y} : Set (Fin m → Parts)) := measurableSet_singleton y
    have h := abs_probabilityMeasure_map_real_sub_le μ (hobs.comp hf) (hobs.comp hg)
      (B := ⋃ i, B i) (Eventually.of_forall fun ω hω => by
        funext i
        have hq : (ω ⌊(t i : ℝ) / c N⌋₊).count = 0 := by
          by_contra hn
          exact hω (Set.mem_iUnion.2 ⟨i, hn⟩)
        simpa only [obs, f, g, Function.comp_apply, integerGridPath_apply hclock hT]
          using FinChain.collapseQuietExcursions_eq_of_quiet count 0 partition ω hq) hy
    change |(μ.toMeasure.map (obs ∘ f)).real {y} -
      (μ.toMeasure.map (obs ∘ g)).real {y}| ≤ μ.toMeasure.real (⋃ i, B i) at h
    rw [map_measureReal_apply (hobs.comp hf) hy,
      map_measureReal_apply (hobs.comp hg) hy] at h
    have hEf : (obs ∘ f) ⁻¹' {y} = f ⁻¹' E := by ext ω; simp [obs, E, funext_iff]
    have hEg : (obs ∘ g) ⁻¹' {y} = g ⁻¹' E := by ext ω; simp [obs, E, funext_iff]
    rw [hEf, hEg] at h
    have hP : (P N).toMeasure.real E = μ.toMeasure.real (f ⁻¹' E) :=
      map_measureReal_apply hf hE
    have hQ : (Q N).toMeasure.real E = μ.toMeasure.real (g ⁻¹' E) := by
      simp only [measureReal_def]
      rw [twoTypeQuietGridProbability_apply _ _ _ _ _ _ _ _ _ hT N E hE]
      rfl
    rw [hP, hQ]
    refine h.trans ((measureReal_iUnion_fintype_le B).trans ?_)
    calc
      _ ≤ ∑ _ : Fin m, (1 - u N 0) / u N 0 :=
        sum_le_sum fun i _ =>
          twoTypeQuiet_pathLaw_real_nonquiet_le w ρ ε hw hρ hε u hu₀ hu husum
            huN (⊥ : Parts) ⌊(t i : ℝ) / c N⌋₊
      _ = _ := by simp [nsmul_eq_mul]
  have hsub : Tendsto (fun N => (P N).toMeasure.real E - (Q N).toMeasure.real E)
      atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.2 (by simpa [Real.dist_eq] using hclose)
  have hQ := tendsto_twoTypeQuietGridProbability_real_cylinder w ρ ε hw hρ hε u hu₀ hu
    husum hφ hr hwlim hρlim hc hεpos η hη hT t ht y
  simpa only [E, P, Q, sub_add_cancel, zero_add] using hsub.add hQ

end Rhone.Coalescent
