/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.JumpProcesses.QuietSetTrace
public import Rhone.MarkovChain.JumpProcesses.QuietSetOccupation
public import Mathlib.Probability.ConditionalProbability

/-! # Expected duration of excursions from a quiet set -/

@[expose] public section

namespace Rhone.MarkovChain.DiscreteProcess

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

variable {S : Type*} [MeasurableSpace S] (P : DiscreteProcess S)

omit [MeasurableSpace S] in
theorem mem_quietAvoidFirst_iff_lt_quietReturnTime (Q : Set S) (n : ℕ) (ω : ℕ → S) :
    ω ∈ quietAvoidFirst Q n ↔ (n : WithTop ℕ) < quietReturnTime Q ω := by
  have hhit : quietReturnTime Q ω ≤ (n : WithTop ℕ) ↔
      ∃ j ∈ Set.Icc (1 : ℕ) n, ω j ∈ Q :=
    hittingAfter_le_iff (u := fun (j : ℕ) (v : ℕ → S) => v j) (s := Q)
      (n := (1 : ℕ)) (ω := ω) (i := n)
  rw [lt_iff_not_ge, hhit]
  constructor
  · intro h ⟨j, hj, hmem⟩
    obtain ⟨hj₁, hj₂⟩ := Set.mem_Icc.mp hj
    have hnot := h (j - 1) (by omega : j - 1 < n)
    rw [Nat.sub_add_cancel hj₁] at hnot
    exact hnot hmem
  · intro h j hj hmem
    exact h ⟨j + 1, Set.mem_Icc.mpr ⟨by omega, by omega⟩, hmem⟩

noncomputable def quietExcursionDuration (Q : Set S) (ω : ℕ → S) : ℝ≥0∞ :=
  ∑' j : ℕ, (quietAvoidFirst Q (j + 1)).indicator (fun _ => (1 : ℝ≥0∞)) ω

theorem measurable_quietExcursionDuration {Q : Set S} (hQ : MeasurableSet Q) :
    Measurable (quietExcursionDuration Q) :=
  Measurable.tsum fun j => measurable_const.indicator (measurableSet_quietAvoidFirst hQ (j + 1))

omit [MeasurableSpace S] in
theorem quietExcursionDuration_eq_sub_one {Q : Set S} {ω : ℕ → S} {n : ℕ}
    (h : quietReturnTime Q ω = n) : quietExcursionDuration Q ω = (n - 1 : ℕ) := by
  classical
  unfold quietExcursionDuration
  rw [tsum_eq_sum (s := range (n - 1))]
  · calc
      _ = ∑ _ ∈ range (n - 1), (1 : ℝ≥0∞) := by
        apply sum_congr rfl
        intro j hj
        rw [Set.indicator_of_mem]
        rw [mem_quietAvoidFirst_iff_lt_quietReturnTime, h]
        exact_mod_cast (by have := Finset.mem_range.1 hj; omega : j + 1 < n)
      _ = _ := by simp
  · intro j hj
    apply Set.indicator_of_notMem
    rw [mem_quietAvoidFirst_iff_lt_quietReturnTime, h]
    intro hlt
    have hlt' : j + 1 < n := by exact_mod_cast hlt
    apply hj
    exact Finset.mem_range.2 (by omega)

omit [MeasurableSpace S] in
theorem quietExcursionDuration_eq_top {Q : Set S} {ω : ℕ → S}
    (h : quietReturnTime Q ω = ⊤) : quietExcursionDuration Q ω = ⊤ := by
  classical
  unfold quietExcursionDuration
  calc
    _ = ∑' _ : ℕ, (1 : ℝ≥0∞) := by
      apply tsum_congr
      intro j
      rw [Set.indicator_of_mem]
      exact (mem_quietAvoidFirst_iff_lt_quietReturnTime Q (j + 1) ω).2 (by simp [h])
    _ = ⊤ := ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero

theorem pathLaw_lintegral_quietExcursionDuration {Q : Set S} (hQ : MeasurableSet Q) (x : S) :
    ∫⁻ ω, quietExcursionDuration Q ω ∂(P.pathLaw x) =
      ∑' j : ℕ, (P.pathLaw x) (quietAvoidFirst Q (j + 1)) := by
  unfold quietExcursionDuration
  rw [lintegral_tsum]
  · exact tsum_congr fun j => lintegral_indicator_one (measurableSet_quietAvoidFirst hQ (j + 1))
  · intro j
    exact (measurable_const.indicator (measurableSet_quietAvoidFirst hQ (j + 1))).aemeasurable

theorem pathLaw_lintegral_quietExcursionDuration_eq_exit_mul_cond {Q : Set S}
    (hQ : MeasurableSet Q) (x : S) :
    ∫⁻ ω, quietExcursionDuration Q ω ∂(P.pathLaw x) =
      (P.pathLaw x) {ω | ω 1 ∉ Q} *
        ∫⁻ ω, quietExcursionDuration Q ω ∂(ProbabilityTheory.cond (P.pathLaw x) {ω | ω 1 ∉ Q}) := by
  let E : Set (ℕ → S) := {ω | ω 1 ∉ Q}
  let μ := P.pathLaw x
  have hE : MeasurableSet E := hQ.compl.preimage (measurable_pi_apply 1)
  have hInd : E.indicator (quietExcursionDuration Q) = quietExcursionDuration Q := by
    ext ω
    by_cases hω : ω ∈ E
    · exact Set.indicator_of_mem hω _
    rw [Set.indicator_of_notMem hω]
    symm
    unfold quietExcursionDuration
    have hz (j : ℕ) : (quietAvoidFirst Q (j + 1)).indicator (fun _ => (1 : ℝ≥0∞)) ω = 0 := by
      apply Set.indicator_of_notMem
      intro h
      apply hω
      exact h 0 (Nat.zero_lt_succ j)
    simp [hz]
  change ∫⁻ ω, quietExcursionDuration Q ω ∂μ =
    μ E * ∫⁻ ω, quietExcursionDuration Q ω ∂(ProbabilityTheory.cond μ E)
  have hrestrict : ∫⁻ ω, quietExcursionDuration Q ω ∂μ =
      ∫⁻ ω, quietExcursionDuration Q ω ∂(μ.restrict E) := by
    rw [← lintegral_indicator hE, hInd]
  rw [hrestrict, ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul, ← mul_assoc]
  by_cases hzero : μ E = 0
  · rw [Measure.restrict_eq_zero.2 hzero, lintegral_zero_measure, hzero, zero_mul, zero_mul]
  · rw [ENNReal.mul_inv_cancel hzero (measure_ne_top _ _), one_mul]

theorem sum_quietAvoidProb_le_lintegral_quietExcursionDuration {Q : Set S}
    (hQ : MeasurableSet Q) (x : S) (n : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (hdur : (∫⁻ ω, quietExcursionDuration Q ω ∂(P.pathLaw x)) ≤ ENNReal.ofReal M) :
    (∑ j ∈ range n, P.quietAvoidProb Q x (j + 1)) ≤ M := by
  have hs : (∑ j ∈ range n, (P.pathLaw x) (quietAvoidFirst Q (j + 1))) ≤ ENNReal.ofReal M := by
    apply le_trans (ENNReal.sum_le_tsum _)
    rwa [← P.pathLaw_lintegral_quietExcursionDuration hQ x]
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hs
  rw [ENNReal.toReal_ofReal hM, ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)] at ht
  exact ht

end Rhone.MarkovChain.DiscreteProcess
