/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! # Uniform event convergence from pointwise convergence on a countable space -/

@[expose] public section

namespace Rhone.MarkovChain

open Filter MeasureTheory Finset Function
open scoped Topology ENNReal

variable {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]

private theorem measure_finset_eq_sum (μ : Measure S) (F : Finset S) :
    μ (F : Set S) = ∑ x ∈ F, μ {x} := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert x F hx ih =>
    rw [coe_insert, Set.insert_eq, measure_union (Set.disjoint_singleton_left.2 hx)
      (F.finite_toSet.countable.measurableSet), sum_insert hx, ih]

private theorem measureReal_finset_eq_sum (μ : Measure S) [IsFiniteMeasure μ] (F : Finset S) :
    μ.real (F : Set S) = ∑ x ∈ F, μ.real {x} := by
  rw [measureReal_def, measure_finset_eq_sum, ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
  rfl

private theorem exists_finset_measureReal_compl_lt [Countable S] (μ : Measure S)
    [IsProbabilityMeasure μ]
    {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) : ∃ F : Finset S, μ.real (F : Set S)ᶜ < δ := by
  have hcover : (⋃ x : S, ({x} : Set S)) = Set.univ := by ext x; simp
  have hdisj : Pairwise (Disjoint on fun x : S => ({x} : Set S)) := by
    intro x y hxy
    simpa using hxy
  have hmass : (∑' x : S, μ {x}) = 1 := by
    rw [← measure_iUnion hdisj (fun _ => measurableSet_singleton _), hcover, measure_univ]
  obtain ⟨F, hF⟩ : ∃ F : Finset S, ENNReal.ofReal (1 - δ) < ∑ x ∈ F, μ {x} := by
    apply lt_iSup_iff.1
    rw [← ENNReal.tsum_eq_iSup_sum, hmass]
    exact (ENNReal.ofReal_lt_iff_lt_toReal (sub_nonneg.2 hδ₁) (by simp)).2 (by simpa using hδ)
  refine ⟨F, ?_⟩
  rw [← measure_finset_eq_sum] at hF
  have hFreal : 1 - δ < μ.real (F : Set S) :=
    (ENNReal.ofReal_lt_iff_lt_toReal (sub_nonneg.2 hδ₁) (measure_ne_top _ _)).1 hF
  rw [probReal_compl_eq_one_sub (F.finite_toSet.countable.measurableSet)]
  linarith

private theorem abs_measureReal_sub_le_finset (μ ν : Measure S)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (F : Finset S) (A : Set S) :
    |μ.real A - ν.real A| ≤
      (∑ x ∈ F, |μ.real {x} - ν.real {x}|) + μ.real (F : Set S)ᶜ + ν.real (F : Set S)ᶜ := by
  classical
  let D := F.filter (fun x => x ∈ A)
  have hD : (D : Set S) = A ∩ (F : Set S) := by ext x; simp [D, and_comm]
  have hDiff : |μ.real (A ∩ (F : Set S)) - ν.real (A ∩ (F : Set S))| ≤
      ∑ x ∈ F, |μ.real {x} - ν.real {x}| := by
    rw [← hD, measureReal_finset_eq_sum, measureReal_finset_eq_sum, ← sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _)
  have hμ := measureReal_inter_add_sdiff (μ := μ) (s := A) (F.finite_toSet.countable.measurableSet)
  have hν := measureReal_inter_add_sdiff (μ := ν) (s := A) (F.finite_toSet.countable.measurableSet)
  have hμrem : μ.real (A \ (F : Set S)) ≤ μ.real (F : Set S)ᶜ :=
    measureReal_mono fun _ hx => hx.2
  have hνrem : ν.real (A \ (F : Set S)) ≤ ν.real (F : Set S)ᶜ :=
    measureReal_mono fun _ hx => hx.2
  have hμ₀ : 0 ≤ μ.real (A \ (F : Set S)) := measureReal_nonneg
  have hν₀ : 0 ≤ ν.real (A \ (F : Set S)) := measureReal_nonneg
  obtain ⟨hl, hu⟩ := abs_le.mp hDiff
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem tendsto_compl_finset (μ : ℕ → Measure S) (ν : Measure S)
    [IsProbabilityMeasure ν] (hprob : ∀ᶠ n in atTop, IsProbabilityMeasure (μ n))
    (h : ∀ x : S, Tendsto (fun n => (μ n).real {x}) atTop (𝓝 (ν.real {x})))
    (F : Finset S) : Tendsto (fun n => (μ n).real (F : Set S)ᶜ) atTop
      (𝓝 (ν.real (F : Set S)ᶜ)) := by
  let hFmeas : MeasurableSet (F : Set S) := F.finite_toSet.countable.measurableSet
  rw [probReal_compl_eq_one_sub hFmeas, measureReal_finset_eq_sum]
  refine ((tendsto_finsetSum F fun x _ => h x).const_sub 1).congr' ?_
  filter_upwards [hprob] with n hn
  have : IsProbabilityMeasure (μ n) := hn
  rw [probReal_compl_eq_one_sub hFmeas, measureReal_finset_eq_sum]

theorem eventually_uniform_event_of_tendsto_singleton [Countable S] (μ : ℕ → Measure S)
    (ν : Measure S) [IsProbabilityMeasure ν] (hprob : ∀ᶠ n in atTop, IsProbabilityMeasure (μ n))
    (h : ∀ x : S, Tendsto (fun n => (μ n).real {x}) atTop (𝓝 (ν.real {x})))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ A : Set S, |(μ n).real A - ν.real A| < ε := by
  let δ : ℝ := min (ε / 4) 1
  have hδ : 0 < δ := lt_min (by positivity) zero_lt_one
  have hδ₄ : δ ≤ ε / 4 := min_le_left _ _
  obtain ⟨F, hF⟩ := exists_finset_measureReal_compl_lt ν hδ (min_le_right _ _)
  have hF := hF.trans_le hδ₄
  have htF := tendsto_compl_finset μ ν hprob h F
  have hsum : Tendsto (fun n => ∑ x ∈ F, |(μ n).real {x} - ν.real {x}|) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum F (fun x _ => ((h x).sub_const (ν.real {x})).abs)
  filter_upwards [hsum.eventually (Iio_mem_nhds (show 0 < ε / 4 by positivity)),
    htF.eventually (Iio_mem_nhds hF), hprob] with n hs hfn hpn A
  have : IsProbabilityMeasure (μ n) := hpn
  have hle := abs_measureReal_sub_le_finset (μ n) ν F A
  change (∑ x ∈ F, |(μ n).real {x} - ν.real {x}|) < ε / 4 at hs
  change (μ n).real (F : Set S)ᶜ < ε / 4 at hfn
  linarith

private theorem integrable_of_unitInterval [Countable S] (μ : Measure S)
    [IsProbabilityMeasure μ] {f : S → ℝ} (hf : ∀ x, f x ∈ Set.Icc 0 1) : Integrable f μ := by
  apply Integrable.of_bound (measurable_of_countable f).aestronglyMeasurable 1
  exact Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hf x).1]
    exact (hf x).2

private theorem integral_tail_bounds [Countable S] (μ : Measure S)
    [IsProbabilityMeasure μ] {f : S → ℝ} (hf : ∀ x, f x ∈ Set.Icc 0 1)
    {A : Set S} (hA : MeasurableSet A) :
    0 ≤ (∫ x in A, f x ∂μ) ∧ (∫ x in A, f x ∂μ) ≤ μ.real A := by
  have hi := integrable_of_unitInterval μ hf
  refine ⟨setIntegral_nonneg hA (fun x _ => (hf x).1), ?_⟩
  calc
    _ ≤ ∫ _ in A, (1 : ℝ) ∂μ :=
      setIntegral_mono_on hi.integrableOn (integrable_const _).integrableOn hA
        (fun x _ => (hf x).2)
    _ = _ := by rw [setIntegral_const, smul_eq_mul, mul_one]

theorem tendsto_integral_of_tendsto_singleton [Countable S] (μ : ℕ → Measure S) (ν : Measure S)
    [IsProbabilityMeasure ν] (hprob : ∀ᶠ n in atTop, IsProbabilityMeasure (μ n))
    (h : ∀ x : S, Tendsto (fun n => (μ n).real {x}) atTop (𝓝 (ν.real {x})))
    (f : ℕ → S → ℝ) (g : S → ℝ)
    (hf : ∀ n x, f n x ∈ Set.Icc 0 1) (hg : ∀ x, g x ∈ Set.Icc 0 1)
    (hfg : ∀ x, 0 < ν.real {x} → Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n => ∫ x, f n x ∂(μ n)) atTop (𝓝 (∫ x, g x ∂ν)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ : ℝ := min (ε / 4) 1
  have hδ : 0 < δ := lt_min (by positivity) zero_lt_one
  obtain ⟨F, hF⟩ := exists_finset_measureReal_compl_lt ν hδ (min_le_right _ _)
  have hF' : ν.real (F : Set S)ᶜ < ε / 4 := hF.trans_le (min_le_left _ _)
  let hFmeas : MeasurableSet (F : Set S) := F.finite_toSet.countable.measurableSet
  have htF := tendsto_compl_finset μ ν hprob h F
  have ht : Tendsto (fun n => ∫ x in (F : Set S), f n x ∂(μ n)) atTop
      (𝓝 (∫ x in (F : Set S), g x ∂ν)) := by
    rw [setIntegral_finset F (integrable_of_unitInterval ν hg).integrableOn]
    have ha (x : S) : Tendsto (fun n => (μ n).real {x} • f n x)
        atTop (𝓝 (ν.real {x} • g x)) := by
      by_cases hx : 0 < ν.real {x}
      · exact (h x).smul (hfg x hx)
      have hz : ν.real {x} = 0 := le_antisymm (le_of_not_gt hx) measureReal_nonneg
      rw [hz, zero_smul]
      have hzero := h x
      rw [hz] at hzero
      simp only [smul_eq_mul]
      refine squeeze_zero' (Filter.Eventually.of_forall fun n => ?_)
        (Filter.Eventually.of_forall fun n => ?_) hzero
      · exact mul_nonneg measureReal_nonneg (hf n x).1
      · exact mul_le_of_le_one_right measureReal_nonneg (hf n x).2
    refine (tendsto_finsetSum F fun x _ => ha x).congr' ?_
    filter_upwards [hprob] with n hn
    have : IsProbabilityMeasure (μ n) := hn
    exact (setIntegral_finset F (integrable_of_unitInterval (μ n) (hf n)).integrableOn).symm
  filter_upwards [Metric.tendsto_nhds.mp ht (ε / 4) (by positivity),
    htF.eventually (Iio_mem_nhds hF'), hprob] with n hmain htail hn
  have : IsProbabilityMeasure (μ n) := hn
  have heμ := integral_add_compl hFmeas (integrable_of_unitInterval (μ n) (hf n))
  have heν := integral_add_compl hFmeas (integrable_of_unitInterval ν hg)
  obtain ⟨hμ₀, hμ₁⟩ := integral_tail_bounds (μ n) (hf n) hFmeas.compl
  obtain ⟨hν₀, hν₁⟩ := integral_tail_bounds ν hg hFmeas.compl
  rw [Real.dist_eq] at hmain ⊢
  change (μ n).real (F : Set S)ᶜ < ε / 4 at htail
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hmain
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

end Rhone.MarkovChain
