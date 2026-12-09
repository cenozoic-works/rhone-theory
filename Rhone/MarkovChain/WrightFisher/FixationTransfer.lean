/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.PoissonBranchingExtinction
public import Rhone.MarkovChain.WrightFisher.Establishment
public import Rhone.Probability.PoissonExtinctionRoot

/-! # Wright–Fisher fixation from a fixed founder count -/

@[expose] public section
namespace Rhone.MarkovChain.ClassicalBranching
open Filter MeasureTheory ProbabilityTheory Finset
open scoped Topology

private theorem natPrefix_measurable (N t : ℕ) :
    Measurable (fun (ω : ℕ → Fin (N + 1)) (i : Fin (t + 1)) => (ω i.val).val) :=
  measurable_pi_iff.mpr fun i => Measurable.of_discrete.comp (measurable_pi_apply i.val)

private theorem selectedCountPrefix_isProbability (N : ℕ) (s : ℝ) (x t : ℕ) :
    IsProbabilityMeasure (selectedCountPrefix N s x t) :=
  (Measure.isProbabilityMeasure_map_iff (natPrefix_measurable N t).aemeasurable).mpr inferInstance

theorem tendsto_selected_expectN_pow (s : ℝ) (x t : ℕ) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun N => (wfSelectedChain N s).expectN t (fun i => z^i.val) (clampCount N x))
      atTop (𝓝 (∫ ω, z^(ω t) ∂(poissonBranching s).pathLaw x)) := by
  let g (w : Fin (t + 1) → ℕ) := z ^ w (Fin.last t)
  have hg (w) : g w ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨pow_nonneg hz.1 _, pow_le_one₀ hz.1 hz.2⟩
  have hsingle (w : Fin (t + 1) → ℕ) :
      Tendsto (fun N => (selectedCountPrefix N s x t).real {w}) atTop
        (𝓝 ((prefixLaw (poissonBranching s) x t).real {w})) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [selected_wright_fisher_branching_approximation s x t hε] with N hN
    exact hN {w}
  have h := tendsto_integral_of_tendsto_singleton _ _
    (Eventually.of_forall fun N => selectedCountPrefix_isProbability N s x t) hsingle
    (fun _ => g) g (fun _ => hg) hg (fun _ _ => tendsto_const_nhds)
  have hm : Measurable g := measurable_of_countable _
  have hμ (N : ℕ) : (∫ w, g w ∂selectedCountPrefix N s x t) =
      (wfSelectedChain N s).expectN t (fun i => z^i.val) (clampCount N x) := by
    rw [selectedCountPrefix, integral_map (natPrefix_measurable N t).aemeasurable
      hm.aestronglyMeasurable]
    simpa only [g, Fin.val_last] using
      (wfSelectedChain N s).integral_eval t (fun i => z^i.val) (clampCount N x)
  have he : (∫ w, g w ∂prefixLaw (poissonBranching s) x t) =
      (∫ ω, z^(ω t) ∂(poissonBranching s).pathLaw x) := by
    have hp : Measurable (fun (ω : ℕ → ℕ) (i : Fin (t + 1)) => ω i.val) :=
      measurable_pi_iff.mpr fun i => measurable_pi_apply i.val
    rw [prefixLaw, integral_map hp.aemeasurable hm.aestronglyMeasurable]
    rfl
  simpa only [hμ, he] using h

noncomputable def selectedFixation (N : ℕ) (s : ℝ) (x : ℕ) : ℝ :=
  ((wfSelectedChain N s).pathLaw (clampCount N x)).real {ω | ∃ n, ω n = Fin.last N}

private theorem selectedFixation_eq (N : ℕ) (hN : 0 < N) (s : ℝ) (x : ℕ) :
    selectedFixation N s x = (wfSelectedChain N s).absorbProb (Fin.last N) (clampCount N x) := by
  apply FinChain.pathLaw_hit_eq_absorbProb
  exact (wfSelectedChain_boundary hN s).1 _ (by simp [fixationBoundary])

private theorem extinction_sandwich {N : ℕ} (hN : 0 < N) (s : ℝ) (x t : ℕ) (z : ℝ)
    (hbound : ∀ i : Fin (N + 1),
      1 - (wfSelectedChain N s).absorbProb (Fin.last N) i ≤ z^i.val) :
    (wfSelectedChain N s).expectN t (fun i => (0 : ℝ)^i.val) (clampCount N x) ≤
      1 - selectedFixation N s x ∧
    1 - selectedFixation N s x ≤
      (wfSelectedChain N s).expectN t (fun i => z^i.val) (clampCount N x) := by
  let C := wfSelectedChain N s
  let e : Fin (N + 1) → ℝ := fun i => 1 - C.absorbProb (Fin.last N) i
  have ha := (wfSelectedChain_boundary hN s).1
  have hc (i : Fin (N + 1)) : C.expectN t e i = e i := by
    change C.expectN t ((fun _ => 1) - C.absorbProb (Fin.last N)) i = _
    have hh := FinChain.absorbProb_isHarmonic
      (ha _ (by simp [fixationBoundary] : Fin.last N ∈ _))
    rw [C.expectN_sub_fun, C.expectN_const, hh.expectN_eq]
    rfl
  have hzero (i : Fin (N + 1)) : (0 : ℝ)^i.val ≤ e i := by
    by_cases hi : i = 0
    · subst i
      have hn : (0 : Fin (N + 1)) ≠ Fin.last N := by
        intro hh
        have := congrArg Fin.val hh
        simp at this
        omega
      simp [e, FinChain.absorbProb_of_isAbsorbing (C := C)
        (ha _ (by simp [fixationBoundary] : (0 : Fin (N + 1)) ∈ _)), hn]
    · have hv : i.val ≠ 0 := fun h => hi (Fin.ext h)
      simpa [e, hv] using C.absorbProb_le_one (Fin.last N) i
  have hl := C.expectN_mono t hzero (clampCount N x)
  have hu := C.expectN_mono t (f := e) hbound (clampCount N x)
  rw [hc] at hl hu
  rw [selectedFixation_eq N hN]
  exact ⟨hl, hu⟩

private theorem tendsto_selected_extinction_of_bound (s : ℝ) (hs : 0 < s) (x : ℕ)
    (hbound : ∀ (N : ℕ), 0 < N → ∀ i : Fin (N + 1),
      1 - (wfSelectedChain N s).absorbProb (Fin.last N) i ≤ (Real.exp (-s))^i.val) :
    Tendsto (fun N => 1 - selectedFixation N s x) atTop
      (𝓝 (Rhone.Probability.PoissonExtinctionRoot.extinctionRoot (Real.exp s) ^ x)) := by
  let z := Real.exp (-s)
  have hz : z ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩
  have hz0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hfin (t : ℕ) (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
      Tendsto (fun N => (wfSelectedChain N s).expectN t (fun i => u^i.val) (clampCount N x))
        atTop (𝓝 (((offspringPGF s)^[t] u)^x)) := by
    rw [← poissonBranching_path_integral_pow s x t hu]
    exact tendsto_selected_expectN_pow s x t hu
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hpow := (finiteExtinctionProb_tendsto s (by simpa using Real.exp_lt_exp.mpr hs)).pow x
    have he := hpow.eventually (Ioi_mem_nhds ha)
    obtain ⟨t, ht⟩ := he.exists
    have hg := (hfin t 0 hz0).eventually (Ioi_mem_nhds ht)
    filter_upwards [hg, eventually_gt_atTop 0] with N hN hpos
    exact lt_of_lt_of_le hN (extinction_sandwich hpos s x t z (hbound N hpos)).1
  · intro b hb
    have he := ((offspringPGF_iterate_exp_neg_tendsto s hs).pow x).eventually (Iio_mem_nhds hb)
    obtain ⟨t, ht⟩ := he.exists
    have hg := (hfin t z hz).eventually (Iio_mem_nhds ht)
    filter_upwards [hg, eventually_gt_atTop 0] with N hN hpos
    exact lt_of_le_of_lt (extinction_sandwich hpos s x t z (hbound N hpos)).2 hN

theorem selected_fixation_tendsto_poisson_survival (s : ℝ) (hs : 0 < s) (x : ℕ) :
    Tendsto (fun N => selectedFixation N s x) atTop
      (𝓝 (1 - Rhone.Probability.PoissonExtinctionRoot.extinctionRoot (Real.exp s) ^ x)) := by
  have hb (N : ℕ) (hN : 0 < N) (i : Fin (N + 1)) :
      1 - (wfSelectedChain N s).absorbProb (Fin.last N) i ≤ (Real.exp (-s))^i.val := by
    have he := wfSelectedChain_eventualFixation_from_count hN hs i i.val le_rfl
    rw [FinChain.pathLaw_hit_eq_absorbProb ((wfSelectedChain_boundary hN s).1 _
      (by simp [fixationBoundary] : Fin.last N ∈ _))] at he
    rw [← Real.exp_nat_mul]
    have : (i.val : ℝ) * (-s) = -(s * i.val) := by ring
    rw [this]
    linarith
  simpa using (tendsto_selected_extinction_of_bound s hs x hb).const_sub 1

theorem selected_singleton_haldane :
    Tendsto (fun r : ℝ =>
      (limUnder atTop (fun N => selectedFixation N (Real.log r) 1)) / (2 * (r-1)))
      (𝓝[>] 1) (𝓝 1) := by
  apply Rhone.Probability.PoissonExtinctionRoot.tendsto_one_sub_extinctionRoot_div.congr'
  filter_upwards [self_mem_nhdsWithin] with r (hr : 1 < r)
  have hl := (selected_fixation_tendsto_poisson_survival (Real.log r)
    (Real.log_pos hr) 1).limUnder_eq
  rw [hl, Real.exp_log (by linarith : 0 < r), pow_one]

end Rhone.MarkovChain.ClassicalBranching
