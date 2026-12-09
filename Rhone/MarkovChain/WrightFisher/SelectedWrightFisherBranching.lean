/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.WrightFisher.Information
public import Rhone.MarkovChain.TwoTypeAncestry.CountWordReversal
public import Rhone.MarkovChain.SamplingLaws.BinomialPoissonFilterLimit

/-! # Fixed-horizon branching approximation for selected Wright–Fisher counts -/

@[expose] public section

namespace Rhone.MarkovChain.ClassicalBranching

open Filter MeasureTheory ProbabilityTheory Finset
open scoped Topology NNReal

noncomputable def poissonBranching (s : ℝ) : DiscreteProcess ℕ where
  step :=
    { toFun := fun j => poissonMeasure ⟨Real.exp s * j, by positivity⟩
      measurable' := measurable_of_countable _ }
  isMarkov := ⟨fun j => by
    let rate : ℝ≥0 := ⟨Real.exp s * j, by positivity⟩
    change IsProbabilityMeasure (poissonMeasure rate)
    exact (hasSum_one_poissonMeasure rate).isProbabilityMeasure_sum_dirac
      (fun _ => by positivity)⟩

theorem tendsto_selected_intensity (s : ℝ) (i : ℕ) :
    Tendsto (fun N : ℕ => (N : ℝ) * wfSelectedFrequency s ((i : ℝ) / N))
      atTop (𝓝 (Real.exp s * i)) := by
  have hx : Tendsto (fun N : ℕ => (i : ℝ) / N) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, one_div] using tendsto_one_div_atTop_nhds_zero_nat.const_mul (i : ℝ)
  have hd : Tendsto (fun N : ℕ => wfSelectionNormalizer s ((i : ℝ) / N)) atTop (𝓝 1) := by
    simpa [wfSelectionNormalizer] using (hx.const_sub 1).add (hx.const_mul (Real.exp s))
  have hq := (tendsto_const_nhds (x := Real.exp s * (i : ℝ))).div hd one_ne_zero
  rw [div_one] at hq
  apply hq.congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  change Real.exp s * (i : ℝ) / _ = _
  unfold wfSelectedFrequency
  rw [← mul_div_assoc]
  congr 1
  field_simp

theorem tendsto_selected_step (s : ℝ) (i j : ℕ) :
    Tendsto (fun N => ((finiteCountProcess (wfSelectedChain N s)).step i).real {j}) atTop
      (𝓝 (((poissonBranching s).step i).real {j})) := by
  have hpm : ((poissonBranching s).step i).real {j} =
      poissonCountWeight (Real.exp s * i) j :=
    poissonMeasure_real_singleton ⟨Real.exp s * i, by positivity⟩ j
  rw [hpm]
  apply (tendsto_binomRow_of_intensity id _ j tendsto_id (tendsto_selected_intensity s i)).congr'
  filter_upwards [eventually_ge_atTop i, eventually_ge_atTop j] with N hi hj
  rw [finiteCountProcess_step_real, dite_eq_left hj]
  simp [wfSelectedChain, wfSelectedRow, clampCount, min_eq_left hi]

noncomputable def prefixLaw (P : DiscreteProcess ℕ) (x t : ℕ) : Measure (Fin (t+1) → ℕ) :=
  (P.pathLaw x).map (fun ω (i : Fin (t+1)) => ω i.val)

private theorem prefix_measurable (t : ℕ) :
    Measurable (fun (ω : ℕ → ℕ) (i : Fin (t+1)) => ω i.val) :=
  measurable_pi_iff.mpr fun i => measurable_pi_apply i.val

instance (P : DiscreteProcess ℕ) (x t : ℕ) : IsProbabilityMeasure (prefixLaw P x t) :=
  (Measure.isProbabilityMeasure_map_iff (prefix_measurable t).aemeasurable).mpr inferInstance

private theorem prefix_singleton (P : DiscreteProcess ℕ) (x t : ℕ) (w : Fin (t + 1) → ℕ) :
    (prefixLaw P x t).real {w} =
      (P.pathLaw x).real {ω | ∀ i ≤ t, ω i = w (clampCount t i)} := by
  rw [prefixLaw, map_measureReal_apply (prefix_measurable t) (measurableSet_singleton w)]
  congr 1
  ext ω
  change (fun (i : Fin (t+1)) => ω i.val) = w ↔ _
  constructor
  · intro h i hi
    simpa [clampCount, min_eq_left hi] using congrFun h (clampCount t i)
  · intro h
    funext i
    exact (h i.val (Nat.lt_succ_iff.mp i.isLt)).trans (congrArg w (clampCount_finVal i))

theorem selected_prefix_total_variation (s : ℝ) (x t : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ A : Set (Fin (t+1) → ℕ),
      |(prefixLaw (finiteCountProcess (wfSelectedChain N s)) x t).real A -
       (prefixLaw (poissonBranching s) x t).real A| < ε := by
  apply eventually_uniform_event_of_tendsto_singleton _ _
    (Eventually.of_forall fun _ => inferInstance) _ hε
  intro w
  simp only [prefix_singleton, DiscreteProcess.pathLaw_real_cylinder]
  apply Tendsto.const_mul
  exact tendsto_finsetProd (range t) fun i _ => tendsto_selected_step s _ _

noncomputable def selectedCountPrefix (N : ℕ) (s : ℝ) (x t : ℕ) :
    Measure (Fin (t+1) → ℕ) :=
  ((wfSelectedChain N s).pathLaw (clampCount N x)).map
    (fun ω (i : Fin (t+1)) => (ω i.val).val)

private theorem selectedCountPrefix_eq (N : ℕ) (s : ℝ) (x t : ℕ) (hx : x ≤ N) :
    selectedCountPrefix N s x t = prefixLaw (finiteCountProcess (wfSelectedChain N s)) x t := by
  have hval : (clampCount N x).val = x := min_eq_left hx
  have hm : Measurable (fun (ω : ℕ → Fin (N+1)) (i : ℕ) => (ω i).val) :=
    measurable_pi_iff.mpr fun i => Measurable.of_discrete.comp (measurable_pi_apply i)
  unfold prefixLaw
  nth_rw 2 [← hval]
  rw [← map_pathLaw_finiteCountProcess, Measure.map_map (prefix_measurable t) hm]
  rfl

theorem selected_wright_fisher_branching_approximation (s : ℝ) (x t : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ A : Set (Fin (t+1) → ℕ),
      |(selectedCountPrefix N s x t).real A - (prefixLaw (poissonBranching s) x t).real A| < ε := by
  filter_upwards [eventually_ge_atTop x, selected_prefix_total_variation s x t hε] with N hx hN
  rwa [selectedCountPrefix_eq N s x t hx]

end Rhone.MarkovChain.ClassicalBranching
