/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.TwoTypeAncestry.CountStationary
public import Rhone.MarkovChain.JumpProcesses.ExcursionDepartureLaw
public import Rhone.Probability.WeakConvergence.CountableLawConvergence

/-! # Total variation convergence of two-type excursion count paths -/

@[expose] public section

namespace Rhone.MarkovChain

open Filter MeasureTheory ProbabilityTheory Finset
open scoped Topology NNReal

noncomputable def twoTypeCountProcess (N : ℕ) (w ρ ε : ℝ) (hw : 0 ≤ w)
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (hε : ε ∈ Set.Icc (0 : ℝ) 1) : DiscreteProcess ℕ where
  step :=
    { toFun := fun j => binomial N ⟨highChildProb N w ρ ε (min j N),
        highChildProb_mem_Icc (min_le_right _ _) hw hρ hε⟩
      measurable' := measurable_of_countable _ }
  isMarkov := ⟨fun j => by
    change IsProbabilityMeasure (binomial N ⟨highChildProb N w ρ ε (min j N), _⟩)
    infer_instance⟩

theorem twoTypeCountProcess_step_real (N : ℕ) (w ρ ε : ℝ) (hw : 0 ≤ w)
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (hε : ε ∈ Set.Icc (0 : ℝ) 1) (j k : ℕ) :
    ((twoTypeCountProcess N w ρ ε hw hρ hε).step j).real {k} =
      binomRow N (highChildProb N w ρ ε (min j N)) k :=
  binomial_real_singleton _ _ _

private theorem twoTypeCountProcess_exit (N : ℕ) (w ρ ε : ℝ) (hw : 0 ≤ w)
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    ((twoTypeCountProcess N w ρ ε hw hρ hε).step 0).real {j | j ≠ 0} = 1 - (1 - ε) ^ N := by
  change ((twoTypeCountProcess N w ρ ε hw hρ hε).step 0).real ({0} : Set ℕ)ᶜ = _
  rw [probReal_compl_eq_one_sub (measurableSet_singleton _), twoTypeCountProcess_step_real]
  simp [highChildProb_zero, binomRow]

noncomputable def twoTypePoissonProcess (φ r : ℝ) (hφ : 0 < φ) (hr : 0 ≤ r) :
    DiscreteProcess ℕ where
  step :=
    { toFun := fun j => poissonMeasure ⟨r * (j * φ / (1 + j * φ)), by positivity⟩
      measurable' := measurable_of_countable _ }
  isMarkov := ⟨fun j => by
    let rate : ℝ≥0 := ⟨r * (j * φ / (1 + j * φ)), by positivity⟩
    change IsProbabilityMeasure (poissonMeasure rate)
    exact (hasSum_one_poissonMeasure rate).isProbabilityMeasure_sum_dirac
      (fun _ => by positivity)⟩

theorem twoTypePoissonProcess_step_real (φ r : ℝ) (hφ : 0 < φ) (hr : 0 ≤ r) (j k : ℕ) :
    ((twoTypePoissonProcess φ r hφ hr).step j).real {k} =
      Real.exp (-(r * (j * φ / (1 + j * φ)))) *
        ((r * (j * φ / (1 + j * φ))) ^ k) / k.factorial :=
  poissonMeasure_real_singleton _ _

theorem twoTypePoissonProcess_hit_zero (φ r : ℝ) (hφ : 0 < φ) (hr : 0 ≤ r) (j : ℕ) :
    Real.exp (-r) ≤ ((twoTypePoissonProcess φ r hφ hr).step j).real {0} := by
  have h0 : 0 ≤ (j : ℝ) * φ := by positivity
  have hle : (j : ℝ) * φ / (1 + j * φ) ≤ 1 :=
    (div_le_one (by positivity)).2 (by linarith)
  simp only [twoTypePoissonProcess_step_real, pow_zero, mul_one, Nat.factorial_zero,
    Nat.cast_one, div_one]
  apply Real.exp_le_exp.2
  linarith [mul_le_of_le_one_right hr hle]

variable (w ρ ε : ℕ → ℝ) (hw : ∀ N, 0 ≤ w N)
  (hρ : ∀ N, ρ N ∈ Set.Icc (0 : ℝ) 1) (hε : ∀ N, ε N ∈ Set.Icc (0 : ℝ) 1)

local notation "C" N => twoTypeCountProcess N (w N) (ρ N) (ε N) (hw N) (hρ N) (hε N)
local notation "D" N => twoTypeCountChain N (w N) (ρ N) (ε N) (hw N) (hρ N) (hε N)

private theorem eventually_twoTypeCountProcess_hit_zero {r : ℝ} (hr : 0 ≤ r)
    (hρlim : Tendsto (fun N : ℕ => (N : ℝ) * ρ N) atTop (𝓝 r))
    (hεlim : Tendsto (fun N : ℕ => (N : ℝ) * ε N) atTop (𝓝 0)) :
    ∀ᶠ N in atTop, ∀ j : ℕ, Real.exp (-(r + 1)) / 2 ≤ ((C N).step j).real {0} := by
  filter_upwards [eventually_twoTypeCountChain_hit_zero w ρ ε hw hρ hε hr hρlim hεlim] with N hN j
  let i : Fin (N + 1) := ⟨min j N, Nat.lt_succ_of_le (min_le_right _ _)⟩
  rw [twoTypeCountProcess_step_real]
  exact hN i

private theorem twoTypeCountProcess_exit_pos (N : ℕ) (hN : N ≠ 0) (hεN : 0 < ε N) :
    0 < ((C N).step 0).real {j | j ≠ 0} := by
  rw [twoTypeCountProcess_exit]
  exact sub_pos.2 (pow_lt_one₀ (sub_nonneg.2 (hε N).2) (sub_lt_self 1 hεN) hN)

theorem eventually_twoType_departureWordLaw_isProbabilityMeasure {r : ℝ} (hr : 0 ≤ r)
    (hεpos : ∀ᶠ N in atTop, 0 < ε N)
    (hρlim : Tendsto (fun N : ℕ => (N : ℝ) * ρ N) atTop (𝓝 r))
    (hεlim : Tendsto (fun N : ℕ => (N : ℝ) * ε N) atTop (𝓝 0)) :
    ∀ᶠ N in atTop, IsProbabilityMeasure (C N).departureWordLaw := by
  let q := Real.exp (-(r + 1)) / 2
  have hq₀ : 0 < q := by dsimp [q]; positivity
  have hq₁ : q ≤ 1 := by
    dsimp [q]
    have hle := Real.exp_le_one_iff.mpr (show -(r + 1) ≤ 0 by linarith)
    linarith
  filter_upwards [eventually_twoTypeCountProcess_hit_zero w ρ ε hw hρ hε hr hρlim hεlim,
    eventually_ge_atTop 1, hεpos] with N hhit hN hpos
  exact (C N).departureWordLaw_isProbabilityMeasure
    (twoTypeCountProcess_exit_pos w ρ ε hw hρ hε N (by omega) hpos).ne'
    ((C N).quietReturnTime_top_null_of_uniform_hit 0 (measurableSet_singleton _) hq₀ hq₁
      (fun j _ => hhit j))

private theorem tendsto_twoTypeCountProcess_step_real {φ r : ℝ} (hφ : 0 < φ)
    (hwlim : Tendsto (fun N : ℕ => w N / N) atTop (𝓝 φ))
    (hρlim : Tendsto (fun N : ℕ => (N : ℝ) * ρ N) atTop (𝓝 r))
    (hεlim : Tendsto (fun N : ℕ => (N : ℝ) * ε N) atTop (𝓝 0)) (j k : ℕ) (hr : 0 ≤ r) :
    Tendsto (fun N : ℕ => ((C N).step j).real {k}) atTop
      (𝓝 (((twoTypePoissonProcess φ r hφ hr).step j).real {k})) := by
  rw [twoTypePoissonProcess_step_real]
  refine (tendsto_twoTypeCountRow_poisson hφ hwlim hρlim hεlim j k).congr' ?_
  filter_upwards [eventually_ge_atTop j] with N hN
  rw [twoTypeCountProcess_step_real, min_eq_left hN]

private theorem tendsto_first_count_given_departure (hεpos : ∀ᶠ N in atTop, 0 < ε N)
    (hεlim : Tendsto (fun N : ℕ => (N : ℝ) * ε N) atTop (𝓝 0)) {j : ℕ} (hj : j ≠ 0) :
    Tendsto (fun N : ℕ => ((C N).step 0).real {j} / ((C N).step 0).real {k | k ≠ 0})
      atTop (𝓝 (if (1 : ℕ) = j then 1 else 0)) := by
  have h1 : Tendsto (fun N : ℕ => ((C N).step 0).real {1} / ((C N).step 0).real {k | k ≠ 0})
      atTop (𝓝 1) := by
    simp only [twoTypeCountProcess_step_real, min_eq_left (Nat.zero_le _),
      highChildProb_zero, twoTypeCountProcess_exit]
    exact tendsto_twoType_single_founder_given_exit (hεpos.mono fun N hN => ⟨hN, (hε N).2⟩) hεlim
  by_cases he : 1 = j
  · simpa [← he] using h1
  rw [ite_eq_right he]
  have hlim : Tendsto (fun N : ℕ => 1 - ((C N).step 0).real {1} / ((C N).step 0).real {k | k ≠ 0})
      atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ =>
      div_nonneg measureReal_nonneg measureReal_nonneg) ?_ hlim
  filter_upwards [hεpos, eventually_ge_atTop 1] with N hN hN₁
  have hp := twoTypeCountProcess_exit_pos w ρ ε hw hρ hε N (by omega) hN
  let μ := (C N).step 0
  have hdisj : Disjoint ({j} : Set ℕ) {1} := by simpa [eq_comm] using he
  have hsub : ({j} : Set ℕ) ∪ {1} ⊆ {k | k ≠ 0} := by
    intro k hk
    simp only [Set.mem_union, Set.mem_singleton_iff] at hk
    rcases hk with rfl | rfl
    · exact hj
    · decide
  have hu : μ.real {j} + μ.real {1} ≤ μ.real {k | k ≠ 0} := by
    rw [← measureReal_union hdisj (measurableSet_singleton _)]
    exact measureReal_mono hsub
  change μ.real {j} / μ.real {k | k ≠ 0} ≤ 1 - μ.real {1} / μ.real {k | k ≠ 0}
  rw [← div_self hp.ne', ← sub_div]
  exact (div_le_div_iff_of_pos_right hp).2 (by linarith)

theorem tendsto_twoType_departureWordLaw_singleton {φ r : ℝ} (hφ : 0 < φ) (hr : 0 ≤ r)
    (hwlim : Tendsto (fun N : ℕ => w N / N) atTop (𝓝 φ))
    (hρlim : Tendsto (fun N : ℕ => (N : ℝ) * ρ N) atTop (𝓝 r))
    (hεlim : Tendsto (fun N : ℕ => (N : ℝ) * ε N) atTop (𝓝 0))
    (hεpos : ∀ᶠ N in atTop, 0 < ε N) (v : ExcursionWord) :
    Tendsto (fun N : ℕ => (C N).departureWordLaw.real {v}) atTop
      (𝓝 ((ExcursionWord.law ((twoTypePoissonProcess φ r hφ hr).pathLaw 1)).real {v})) := by
  simp only [DiscreteProcess.departureWordLaw_real_singleton]
  have hfin := tendsto_finsetProd (range v.length) fun i _ =>
    tendsto_twoTypeCountProcess_step_real w ρ ε hw hρ hε hφ hwlim hρlim hεlim
      (v.trajectory i) (v.trajectory (i + 1)) hr
  have hinit := tendsto_first_count_given_departure w ρ ε hw hρ hε hεpos hεlim v.trajectory_zero_pos
  have heq : (ExcursionWord.law ((twoTypePoissonProcess φ r hφ hr).pathLaw 1)).real {v} =
      ((twoTypePoissonProcess φ r hφ hr).pathLaw 1).real v.event := by
    rw [measureReal_def, ExcursionWord.law_apply_singleton, ← measureReal_def]
  rw [heq, ExcursionWord.event, DiscreteProcess.pathLaw_real_cylinder]
  exact hinit.mul hfin

theorem twoTypePoisson_founderWordLaw_isProbabilityMeasure
    (φ r : ℝ) (hφ : 0 < φ) (hr : 0 ≤ r) :
    IsProbabilityMeasure (ExcursionWord.law ((twoTypePoissonProcess φ r hφ hr).pathLaw 1)) := by
  let P := twoTypePoissonProcess φ r hφ hr
  have hq₀ : 0 < Real.exp (-r) := Real.exp_pos _
  have hq₁ : Real.exp (-r) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.2 hr)
  have hnull : (P.pathLaw 1) {ω | ∀ n, ω n ≠ 0} = 0 :=
    P.pathLaw_avoid_forever_eq_zero 1 (Q := {0}) (measurableSet_singleton _) hq₀ hq₁
      (fun j _ => twoTypePoissonProcess_hit_zero φ r hφ hr j)
  exact P.founderWordLaw_isProbabilityMeasure hnull

theorem twoTypePoisson_founderWordLaw_zero_real_singleton
    (φ : ℝ) (hφ : 0 < φ) (v : ExcursionWord) :
    (ExcursionWord.law ((twoTypePoissonProcess φ 0 hφ le_rfl).pathLaw 1)).real {v} =
      if v.length = 1 ∧ v.trajectory 0 = 1 then 1 else 0 := by
  rw [measureReal_def, ExcursionWord.law_apply_singleton, ← measureReal_def]
  rw [ExcursionWord.event, DiscreteProcess.pathLaw_real_cylinder]
  have hlen : 0 < v.length := Nat.succ_pos _
  by_cases h : v.length = 1
  · have hv : v.trajectory 1 = 0 := by
      unfold ExcursionWord.trajectory
      rw [dite_eq_right (by omega)]
    rw [h, prod_range_one, Nat.zero_add, hv]
    by_cases hv' : v.trajectory 0 = 1
    · simp [hv', twoTypePoissonProcess_step_real]
    · have hv0 : (1 : ℕ) ≠ v.trajectory 0 := Ne.symm hv'
      simp [hv', hv0]
  have hlt : 1 < v.length := by omega
  have hv : v.trajectory 1 ≠ 0 := by
    unfold ExcursionWord.trajectory
    rw [dite_eq_left hlt]
    exact (v.2 ⟨1, hlt⟩).property
  have hzero : ((twoTypePoissonProcess φ 0 hφ le_rfl).step (v.trajectory 0)).real
      {v.trajectory (0 + 1)} = 0 := by
    simp [twoTypePoissonProcess_step_real, zero_pow hv]
  rw [prod_eq_zero (mem_range.2 hlen) hzero, mul_zero]
  simp [h]

theorem eventually_twoType_excursionLaw_uniform_event {φ r : ℝ} (hφ : 0 < φ) (hr : 0 ≤ r)
    (hwlim : Tendsto (fun N : ℕ => w N / N) atTop (𝓝 φ))
    (hρlim : Tendsto (fun N : ℕ => (N : ℝ) * ρ N) atTop (𝓝 r))
    (hεlim : Tendsto (fun N : ℕ => (N : ℝ) * ε N) atTop (𝓝 0))
    (hεpos : ∀ᶠ N in atTop, 0 < ε N) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N in atTop, ∀ A : Set ExcursionWord, |(C N).departureWordLaw.real A -
      (ExcursionWord.law ((twoTypePoissonProcess φ r hφ hr).pathLaw 1)).real A| < δ := by
  have := twoTypePoisson_founderWordLaw_isProbabilityMeasure φ r hφ hr
  exact eventually_uniform_event_of_tendsto_singleton _ _
    (eventually_twoType_departureWordLaw_isProbabilityMeasure w ρ ε hw hρ hε hr hεpos hρlim hεlim)
    (tendsto_twoType_departureWordLaw_singleton w ρ ε hw hρ hε hφ hr hwlim hρlim hεlim hεpos) hδ

theorem tendsto_twoType_excursionLaw_integral {φ r : ℝ} (hφ : 0 < φ) (hr : 0 ≤ r)
    (hwlim : Tendsto (fun N : ℕ => w N / N) atTop (𝓝 φ))
    (hρlim : Tendsto (fun N : ℕ => (N : ℝ) * ρ N) atTop (𝓝 r))
    (hεlim : Tendsto (fun N : ℕ => (N : ℝ) * ε N) atTop (𝓝 0))
    (hεpos : ∀ᶠ N in atTop, 0 < ε N)
    (f : ℕ → ExcursionWord → ℝ) (g : ExcursionWord → ℝ)
    (hf : ∀ N v, f N v ∈ Set.Icc 0 1) (hg : ∀ v, g v ∈ Set.Icc 0 1)
    (hfg : ∀ v, 0 < (ExcursionWord.law ((twoTypePoissonProcess φ r hφ hr).pathLaw 1)).real {v} →
      Tendsto (fun N => f N v) atTop (𝓝 (g v))) :
    Tendsto (fun N : ℕ => ∫ v, f N v ∂((C N).departureWordLaw)) atTop
      (𝓝 (∫ v, g v ∂(ExcursionWord.law ((twoTypePoissonProcess φ r hφ hr).pathLaw 1)))) := by
  have := twoTypePoisson_founderWordLaw_isProbabilityMeasure φ r hφ hr
  exact tendsto_integral_of_tendsto_singleton _ _
    (eventually_twoType_departureWordLaw_isProbabilityMeasure w ρ ε hw hρ hε hr hεpos hρlim hεlim)
    (tendsto_twoType_departureWordLaw_singleton w ρ ε hw hρ hε hφ hr hwlim hρlim hεlim hεpos)
    f g hf hg hfg

end Rhone.MarkovChain
