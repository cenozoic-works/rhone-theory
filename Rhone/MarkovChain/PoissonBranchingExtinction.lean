/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.WrightFisher.SelectedWrightFisherBranching
public import Rhone.MarkovChain.JumpProcesses.ExcursionRestart
public import Rhone.Probability.PoissonExtinctionRoot

/-! # Extinction probability and cutoff bounds for Poisson branching processes -/

@[expose] public section

namespace Rhone.MarkovChain.ClassicalBranching

open Filter MeasureTheory ProbabilityTheory Set Rhone.Probability
open scoped Topology NNReal

noncomputable def offspringPGF (s r : ℝ) : ℝ :=
  Real.exp (Real.exp s * (r - 1))

theorem offspringPGF_mem_unit (s : ℝ) {r : ℝ} (hr : r ≤ 1) :
    offspringPGF s r ∈ Icc (0 : ℝ) 1 := by
  refine ⟨(Real.exp_pos _).le, ?_⟩
  exact Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr hr))

theorem poissonBranching_step_integral_pow (s r : ℝ) (x : ℕ) :
    ∫ y, r ^ y ∂(poissonBranching s).step x = offspringPGF s r ^ x := by
  let rate : ℝ≥0 := ⟨Real.exp s * x, by positivity⟩
  change (∫ y, r ^ y ∂poissonMeasure rate) = _
  rw [poisson_integral_pow, offspringPGF, ← Real.exp_nat_mul]
  congr 1
  change -(Real.exp s * (x : ℝ) * (1 - r)) = (x : ℝ) * (Real.exp s * (r - 1))
  ring

theorem poissonBranching_path_integral_pow (s : ℝ) (x t : ℕ) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) :
    ∫ ω, r ^ ω t ∂(poissonBranching s).pathLaw x = ((offspringPGF s)^[t] r) ^ x := by
  induction t generalizing r with
  | zero =>
      have hm := integral_map (μ := (poissonBranching s).pathLaw x)
        (φ := fun ω : ℕ → ℕ => ω 0) (f := fun k : ℕ => r ^ k)
        (measurable_pi_apply 0).aemeasurable
        (Measurable.of_discrete (f := fun k : ℕ => r ^ k)).aestronglyMeasurable
      rw [(poissonBranching s).map_eval_zero, integral_dirac] at hm
      simpa using hm.symm
  | succ t ih =>
      have hBound (y : ℕ) : |r ^ y| ≤ 1 := by
        rw [abs_of_nonneg (pow_nonneg hr.1 y)]
        exact pow_le_one₀ hr.1 hr.2
      have heq := (poissonBranching s).setIntegral_eval_succ x t
        (g := fun y => r ^ y) Measurable.of_discrete hBound (B := univ) MeasurableSet.univ
      rw [setIntegral_univ, setIntegral_univ] at heq
      rw [heq]
      simp only [poissonBranching_step_integral_pow]
      rw [ih (offspringPGF_mem_unit s hr.2), Function.iterate_succ_apply]

noncomputable def finiteExtinctionProb (s : ℝ) (t : ℕ) : ℝ :=
  (offspringPGF s)^[t] 0

@[simp] theorem finiteExtinctionProb_zero (s : ℝ) : finiteExtinctionProb s 0 = 0 := rfl

theorem finiteExtinctionProb_succ (s : ℝ) (t : ℕ) :
    finiteExtinctionProb s (t + 1) = offspringPGF s (finiteExtinctionProb s t) :=
  Function.iterate_succ_apply' _ _ _

theorem poissonBranching_path_zero (s : ℝ) (x t : ℕ) :
    ((poissonBranching s).pathLaw x).real {ω | ω t = 0} = finiteExtinctionProb s t ^ x := by
  have hm : MeasurableSet {ω : ℕ → ℕ | ω t = 0} :=
    (measurableSet_singleton 0).preimage (measurable_pi_apply t)
  have he : (fun ω : ℕ → ℕ => (0 : ℝ) ^ ω t) =
      ({ω : ℕ → ℕ | ω t = 0} : Set (ℕ → ℕ)).indicator (1 : (ℕ → ℕ) → ℝ) := by
    funext ω
    by_cases h : ω t = 0 <;> simp [h, zero_pow]
  have h := poissonBranching_path_integral_pow s x t (r := 0) (by simp)
  rw [he, integral_indicator_one hm] at h
  exact h

theorem finiteExtinctionProb_tendsto (s : ℝ) (hs : 1 < Real.exp s) :
    Tendsto (finiteExtinctionProb s) atTop
      (𝓝 (PoissonExtinctionRoot.extinctionRoot (Real.exp s))) :=
  PoissonExtinctionRoot.tendsto_iterate_extinctionRoot hs

theorem poissonBranching_path_zero_tendsto (s : ℝ) (x : ℕ) (hs : 1 < Real.exp s) :
    Tendsto (fun t => ((poissonBranching s).pathLaw x).real {ω | ω t = 0}) atTop
      (𝓝 (PoissonExtinctionRoot.extinctionRoot (Real.exp s) ^ x)) := by
  simpa only [poissonBranching_path_zero] using (finiteExtinctionProb_tendsto s hs).pow x

theorem offspringPGF_iterate_exp_neg_tendsto (s : ℝ) (hs : 0 < s) :
    Tendsto (fun t => (offspringPGF s)^[t] (Real.exp (-s))) atTop
      (𝓝 (PoissonExtinctionRoot.extinctionRoot (Real.exp s))) := by
  set f := offspringPGF s with hf
  set z := Real.exp (-s) with hz
  have hsuper : 1 < Real.exp s := by simpa using Real.exp_lt_exp.mpr hs
  have hη := PoissonExtinctionRoot.isExtinctionRoot_extinctionRoot hsuper
  have hmono : Monotone f := fun a b hab => Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (sub_le_sub_right hab 1) (Real.exp_pos s).le)
  have hfz : f z ≤ z := by
    rw [hf, hz, offspringPGF, Real.exp_le_exp, mul_sub, ← Real.exp_add]
    simpa using (show 1 - Real.exp s ≤ -s by linarith [Real.add_one_le_exp s])
  have hz1 : z < 1 := by rw [hz, Real.exp_lt_one_iff]; linarith
  have hbdd : BddBelow (range fun n : ℕ => f^[n] z) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    cases n with
    | zero => exact (Real.exp_pos _).le
    | succ n =>
        change 0 ≤ f^[n + 1] z
        rw [Function.iterate_succ_apply', hf]
        exact (Real.exp_pos _).le
  have hlim := tendsto_atTop_ciInf (hmono.antitone_iterate_of_map_le hfz) hbdd
  set L := ⨅ n : ℕ, f^[n] z with hL
  have hcont : Continuous f := by
    change Continuous (fun r => Real.exp (Real.exp s * (r - 1)))
    fun_prop
  have hfix : f L = L := isFixedPt_of_tendsto_iterate hlim hcont.continuousAt
  have hL1 : L < 1 := (ciInf_le hbdd 0).trans_lt (by simpa using hz1)
  rcases hη.eq_or_eq_one (Real.exp_pos s) hfix.symm with he | he
  · rwa [← he]
  · exact (hL1.ne he).elim

theorem poissonBranching_path_exp_neg_tendsto (s : ℝ) (x : ℕ) (hs : 0 < s) :
    Tendsto (fun t => ∫ ω, Real.exp (-s * (ω t : ℝ)) ∂(poissonBranching s).pathLaw x) atTop
      (𝓝 (PoissonExtinctionRoot.extinctionRoot (Real.exp s) ^ x)) := by
  have hz : Real.exp (-s) ∈ Icc (0 : ℝ) 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩
  refine ((offspringPGF_iterate_exp_neg_tendsto s hs).pow x).congr fun t => ?_
  rw [← poissonBranching_path_integral_pow s x t hz]
  apply integral_congr_ae
  filter_upwards with ω
  rw [← Real.exp_nat_mul, mul_comm]

def cutoffStop (K : ℕ) : Set ℕ := {j | j = 0 ∨ K ≤ j}

private theorem uniform_cutoff_stop (s : ℝ) (K j : ℕ) (hj : j ∉ cutoffStop K) :
    Real.exp (-(Real.exp s * K)) ≤ ((poissonBranching s).step j).real (cutoffStop K) := by
  have hjK : j ≤ K := by
    change ¬ (j = 0 ∨ K ≤ j) at hj
    omega
  calc
    _ ≤ Real.exp (-(Real.exp s * j)) := Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hjK) (Real.exp_pos _).le))
    _ = ((poissonBranching s).step j).real {0} := by
      let rate : ℝ≥0 := ⟨Real.exp s * j, by positivity⟩
      change _ = (poissonMeasure rate).real {0}
      rw [poissonMeasure_real_singleton]
      simp [rate]
      rfl
    _ ≤ _ := measureReal_mono (by simp [cutoffStop])

theorem poissonBranching_cutoff_geometric (s : ℝ) (x K t : ℕ) :
    ((poissonBranching s).pathLaw x).real {ω | ∀ i ≤ t, ω i ∉ cutoffStop K} ≤
      (1 - Real.exp (-(Real.exp s * K))) ^ t := by
  apply (poissonBranching s).pathLaw_real_avoid_le_geometric _ MeasurableSet.of_discrete
  · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  · exact uniform_cutoff_stop s K

theorem poissonBranching_cutoff_avoid_forever_zero (s : ℝ) (x K : ℕ) :
    (poissonBranching s).pathLaw x {ω | ∀ i, ω i ∉ cutoffStop K} = 0 := by
  apply (poissonBranching s).pathLaw_avoid_forever_eq_zero _ MeasurableSet.of_discrete
    (Real.exp_pos (-(Real.exp s * K)))
  · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  · exact uniform_cutoff_stop s K

end Rhone.MarkovChain.ClassicalBranching
