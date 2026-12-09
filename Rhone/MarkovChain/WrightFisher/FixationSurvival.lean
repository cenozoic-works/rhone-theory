/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.WrightFisher.FixationTransfer

/-! # Eventual Wright–Fisher fixation and the actual branching survival event -/

@[expose] public section

namespace Rhone.MarkovChain.ClassicalBranching

open Filter MeasureTheory ProbabilityTheory Set Rhone.Probability
open scoped Topology NNReal

private theorem poissonBranching_zero_step_nonzero (s : ℝ) :
    ((poissonBranching s).step 0).real ({0}ᶜ : Set ℕ) = 0 := by
  have h0 : ((poissonBranching s).step 0).real {0} = 1 := by
    let rate : ℝ≥0 := ⟨Real.exp s * (0 : ℕ), by positivity⟩
    change (poissonMeasure rate).real {0} = 1
    rw [poissonMeasure_real_singleton]
    simp [rate]
    rfl
  rw [probReal_compl_eq_one_sub (measurableSet_singleton _), h0, sub_self]

theorem poissonBranching_ae_zero_stays (s : ℝ) (x : ℕ) :
    ∀ᵐ ω ∂(poissonBranching s).pathLaw x, ∀ n, ω n = 0 → ω (n + 1) = 0 := by
  rw [ae_all_iff]
  intro n
  rw [ae_iff]
  let B : Set (ℕ → ℕ) := (fun ω => ω n) ⁻¹' {0}
  let C : Set ℕ := {0}ᶜ
  have hB : MeasurableSet[Filtration.piLE (X := fun _ : ℕ => ℕ) n] B :=
    DiscreteProcess.measurable_eval_piLE n (measurableSet_singleton _)
  have hC : MeasurableSet C := (measurableSet_singleton _).compl
  have h : ((poissonBranching s).pathLaw x).real (B ∩ (fun ω => ω (n+1)) ⁻¹' C) = 0 := by
    rw [DiscreteProcess.pathLaw_real_inter_eval_succ_of_state _ x n hB 0
      (fun ω hω => hω) hC, poissonBranching_zero_step_nonzero, mul_zero]
  have hzero := (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h
  convert hzero using 2
  ext ω
  simp [B, C, not_imp]

private theorem stays_zero_of_le {ω : ℕ → ℕ}
    (h : ∀ n, ω n = 0 → ω (n+1) = 0) {m n : ℕ}
    (hmn : m ≤ n) (hm : ω m = 0) : ω n = 0 := by
  induction n, hmn using Nat.le_induction with
  | base => exact hm
  | succ n _ ih => exact h n ih

theorem poissonBranching_path_eventual_extinction (s : ℝ) (hs : 0 < s) (x : ℕ) :
    ((poissonBranching s).pathLaw x).real {ω | ∃ t, ω t = 0} =
      PoissonExtinctionRoot.extinctionRoot (Real.exp s) ^ x := by
  let μ := (poissonBranching s).pathLaw x
  let hit (n : ℕ) : Set (ℕ → ℕ) := {ω | ∃ m ≤ n, ω m = 0}
  have hmono : Monotone hit := fun i j hij ω ⟨m, hm, h⟩ => ⟨m, hm.trans hij, h⟩
  have hU : (⋃ n, hit n) = {ω | ∃ n, ω n = 0} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, hit]
    exact ⟨fun ⟨_, m, _, h⟩ => ⟨m, h⟩, fun ⟨m, h⟩ => ⟨m, m, le_rfl, h⟩⟩
  have hhit (n : ℕ) : μ (hit n) = μ {ω | ω n = 0} := by
    apply measure_congr
    filter_upwards [poissonBranching_ae_zero_stays s x] with ω hω
    exact propext ⟨fun ⟨m, hm, h⟩ => stays_zero_of_le hω hm h, fun h => ⟨n, le_rfl, h⟩⟩
  have hlim : Tendsto (fun n => μ.real (hit n)) atTop (𝓝 (μ.real (⋃ n, hit n))) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop hmono)
  have hroot : Tendsto (fun n => μ.real (hit n)) atTop
      (𝓝 (PoissonExtinctionRoot.extinctionRoot (Real.exp s) ^ x)) := by
    refine (poissonBranching_path_zero_tendsto s x
      (by simpa using Real.exp_lt_exp.mpr hs)).congr fun n => ?_
    simp only [Measure.real, hhit, μ]
  rw [← hU]
  exact tendsto_nhds_unique hlim hroot

theorem poissonBranching_path_survival (s : ℝ) (hs : 0 < s) (x : ℕ) :
    ((poissonBranching s).pathLaw x).real {ω | ∀ t, ω t ≠ 0} =
      1 - PoissonExtinctionRoot.extinctionRoot (Real.exp s) ^ x := by
  let B : Set (ℕ → ℕ) := {ω | ∃ t, ω t = 0}
  have hB : MeasurableSet B := by
    have h : B = ⋃ t : ℕ, (fun ω : ℕ → ℕ => ω t) ⁻¹' {0} := by
      ext ω
      simp [B]
    rw [h]
    exact MeasurableSet.iUnion fun t => (measurableSet_singleton _).preimage (measurable_pi_apply t)
  have hcompl : {ω : ℕ → ℕ | ∀ t, ω t ≠ 0} = Bᶜ := by
    ext ω
    simp [B]
  rw [hcompl, probReal_compl_eq_one_sub hB]
  rw [poissonBranching_path_eventual_extinction s hs x]

theorem selected_fixation_tendsto_path_survival (s : ℝ) (hs : 0 < s) (x : ℕ) :
    Tendsto (fun N => selectedFixation N s x) atTop
      (𝓝 (((poissonBranching s).pathLaw x).real {ω | ∀ t, ω t ≠ 0})) := by
  rw [poissonBranching_path_survival s hs x]
  exact selected_fixation_tendsto_poisson_survival s hs x

end Rhone.MarkovChain.ClassicalBranching
