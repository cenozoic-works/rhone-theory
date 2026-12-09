/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.JumpProcesses.FiniteReverseExcursion
public import Rhone.MarkovChain.JumpProcesses.QuietSetDuration
public import Rhone.MarkovChain.Trajectory

/-! # Stationary occupation bounds for gaps between visits to a state -/

@[expose] public section

namespace Rhone.MarkovChain.FinChain

open Filter MeasureTheory ProbabilityTheory Finset Matrix Function
open scoped ENNReal

variable {S : Type*} [Fintype S] (C : FinChain S) {π : S → ℝ}

theorem stationaryReverse_stationary (hπ₀ : ∀ x, 0 ≤ π x) (hπ : π ᵥ* C.P = π) :
    π ᵥ* (C.stationaryReverse π hπ₀ hπ).P = π := by
  funext y
  simp only [vecMul, dotProduct, C.mul_stationaryReverse hπ₀ hπ, ← mul_sum, C.row_sum, mul_one]

section Path

private theorem stationary_stepN [DecidableEq S] (hπ : π ᵥ* C.P = π) (n : ℕ) :
    π ᵥ* C.stepN n = π := by
  induction n with
  | zero => rw [stepN_zero, vecMul_one]
  | succ n ih => rw [stepN_succ', ← vecMul_vecMul, ih, hπ]

variable [MeasurableSpace S] [DiscreteMeasurableSpace S]

theorem stationary_pathLaw_real_eval_ne_le
    (hπ₀ : ∀ x, 0 ≤ π x) (hπsum : ∑ x, π x = 1)
    (hπ : π ᵥ* C.P = π) (z : S) (hz : 0 < π z) (n : ℕ) :
    (C.pathLaw z).real {ω | ω n ≠ z} ≤ (1 - π z) / π z := by
  classical
  have hset : MeasurableSet {ω : ℕ → S | ω n = z} :=
    (measurableSet_singleton z).preimage (measurable_pi_apply n)
  rw [show {ω : ℕ → S | ω n ≠ z} = {ω : ℕ → S | ω n = z}ᶜ from rfl,
    probReal_compl_eq_one_sub hset, C.pathLaw_real_eval, le_div_iff₀ hz]
  have hout : π z - π z * C.stepN n z z ≤ ∑ x ∈ Finset.univ.erase z, π x := by
    have heq : (∑ x ∈ Finset.univ.erase z, π x * C.stepN n x z) =
        π z - π z * C.stepN n z z := by
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ z)]
      exact congrArg (fun r : ℝ => r - π z * C.stepN n z z)
        (congrFun (C.stationary_stepN hπ n) z)
    rw [← heq]
    exact Finset.sum_le_sum fun x _ =>
      mul_le_of_le_one_right (hπ₀ x) (C.stepN_le_one n x z)
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ z), hπsum] at hout
  linarith

theorem stationary_quietTail_prefix_bound (hπ₀ : ∀ x, 0 ≤ π x) (hπsum : ∑ x, π x = 1)
    (hπ : π ᵥ* C.P = π) (z : S) (n : ℕ) :
    π z * (∑ j ∈ range n, C.toProcess.quietAvoidProb {z} z (j + 1)) ≤ 1 - π z := by
  classical
  let E (i : Fin n) : Set (ℕ → S) :=
    {ω | ω (i : ℕ) = z} ∩
      (fun (ω : ℕ → S) j => ω ((i : ℕ) + j)) ⁻¹'
        DiscreteProcess.quietAvoidFirst {z} (n - i)
  have hE (i : Fin n) : MeasurableSet (E i) :=
    (measurable_pi_apply _ (measurableSet_singleton _)).inter
      ((DiscreteProcess.measurableSet_quietAvoidFirst (measurableSet_singleton _)
        _).preimage (measurable_pi_iff.2 fun _ => measurable_pi_apply _))
  have hordered (i j : Fin n) (hlt : i < j) : Disjoint (E i) (E j) := by
    refine Set.disjoint_left.2 fun ω hi hj => ?_
    have hji : (i : ℕ) < j := hlt
    have hjn : (j : ℕ) < n := j.isLt
    let t := (j : ℕ) - i - 1
    have ht : t < n - i := by dsimp [t]; omega
    have hsum : (i : ℕ) + (t + 1) = j := by dsimp [t]; omega
    have hf : ω ((i : ℕ) + (t + 1)) ∉ ({z} : Set S) := hi.2 t ht
    rw [hsum] at hf
    exact hf hj.1
  have hdisj : Pairwise (Disjoint on E) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hordered i j hlt
    · exact (hordered j i hgt).symm
  have hinclude : (⋃ i, E i) ⊆ {ω : ℕ → S | ω n ≠ z} := by
    intro ω hω
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hω
    have hl : (i : ℕ) < n := i.isLt
    have ht : n - i - 1 < n - i := by omega
    have hsum : (i : ℕ) + (n - i - 1 + 1) = n := by omega
    have hf : ω ((i : ℕ) + (n - i - 1 + 1)) ∉ ({z} : Set S) := hi.2 _ ht
    rw [hsum] at hf
    exact hf
  have hmass (i : Fin n) (x : S) :
      (C.pathLaw x).real (E i) =
        C.stepN i x z * C.toProcess.quietAvoidProb {z} z (n - i) := by
    have h := C.toProcess.pathLaw_real_inter_shift_of_state x z i
      (DiscreteProcess.measurableSet_quietAvoidFirst (measurableSet_singleton z) (n - i))
    change (C.pathLaw x).real (E i) = (C.pathLaw x).real {ω | ω i = z} * _ at h
    rw [C.pathLaw_real_eval] at h
    exact h
  have hpiMass (k : ℕ) : (∑ x, π x * C.stepN k x z) = π z := by
    exact congrFun (C.stationary_stepN hπ k) z
  have h1 (x : S) :
      (∑ i : Fin n, (C.pathLaw x).real (E i)) ≤ 1 - C.stepN n x z := by
    rw [← measureReal_iUnion_fintype hdisj hE]
    refine (measureReal_mono hinclude).trans_eq ?_
    have heq : {ω : ℕ → S | ω n ≠ z} = {ω : ℕ → S | ω n = z}ᶜ := rfl
    have hEval : Measurable (fun ω : ℕ → S => ω n) := measurable_pi_apply n
    have hset : MeasurableSet {ω : ℕ → S | ω n = z} :=
      (measurableSet_singleton z).preimage hEval
    rw [heq, probReal_compl_eq_one_sub hset, C.pathLaw_real_eval]
  have hsum : (∑ i : Fin n, C.toProcess.quietAvoidProb {z} z (n - i)) =
      ∑ j ∈ range n, C.toProcess.quietAvoidProb {z} z (j + 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun j => C.toProcess.quietAvoidProb {z} z (n - j))]
    rw [← sum_range_reflect (fun j => C.toProcess.quietAvoidProb {z} z (j + 1))]
    apply sum_congr rfl
    intro j hj
    rw [show n - 1 - j + 1 = n - j by have := mem_range.mp hj; omega]
  calc
    _ = ∑ i : Fin n, π z * C.toProcess.quietAvoidProb {z} z (n - i) := by rw [← mul_sum, hsum]
    _ = ∑ i : Fin n, ∑ x, π x * (C.pathLaw x).real (E i) := by
      refine sum_congr rfl fun i _ => ?_
      simp_rw [hmass, ← mul_assoc]
      rw [← sum_mul, hpiMass]
    _ = ∑ x, π x * ∑ i : Fin n, (C.pathLaw x).real (E i) := by rw [sum_comm]; simp_rw [mul_sum]
    _ ≤ ∑ x, π x * (1 - C.stepN n x z) := sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (h1 x) (hπ₀ x)
    _ = _ := by simp_rw [mul_sub, mul_one, sum_sub_distrib, hπsum, hpiMass]

theorem stationary_quietDuration_le (hπ₀ : ∀ x, 0 ≤ π x) (hπsum : ∑ x, π x = 1)
    (hπ : π ᵥ* C.P = π) (z : S) (hz : 0 < π z) :
    (∫⁻ ω, DiscreteProcess.quietExcursionDuration {z} ω ∂(C.pathLaw z)) ≤
      ENNReal.ofReal ((1 - π z) / π z) := by
  change (∫⁻ ω, DiscreteProcess.quietExcursionDuration {z} ω ∂(C.toProcess.pathLaw z)) ≤ _
  rw [C.toProcess.pathLaw_lintegral_quietExcursionDuration (measurableSet_singleton z),
    ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun n => ?_
  have hprefix : (∑ j ∈ range n, C.toProcess.quietAvoidProb {z} z (j + 1)) ≤
      (1 - π z) / π z := by
    apply (le_div_iff₀ hz).2
    rw [mul_comm]
    exact C.stationary_quietTail_prefix_bound hπ₀ hπsum hπ z n
  have hreal := ENNReal.ofReal_le_ofReal hprefix
  unfold DiscreteProcess.quietAvoidProb at hreal
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => measureReal_nonneg)] at hreal
  simpa only [measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)] using hreal

end Path

end Rhone.MarkovChain.FinChain
