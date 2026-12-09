/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.JumpProcesses.CountableExcursionWord
public import Rhone.MarkovChain.JumpProcesses.QuietSetTrace
public import Mathlib.Probability.ConditionalProbability

/-! # Conditioning the excursion word on departure from zero -/

@[expose] public section

namespace Rhone.MarkovChain

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace ExcursionWord

theorem trajectory_zero_pos (v : ExcursionWord) : v.trajectory 0 ≠ 0 := by
  have hv : 0 < v.length := Nat.succ_pos _
  unfold trajectory
  rw [dite_eq_left hv]
  exact (v.2 ⟨0, hv⟩).property

end ExcursionWord

namespace DiscreteProcess

variable (P : DiscreteProcess ℕ)

def departure : Set (ℕ → ℕ) := {ω | ω 1 ≠ 0}
def shiftOne (ω : ℕ → ℕ) (j : ℕ) : ℕ := ω (j + 1)

private theorem measurable_shiftOne : Measurable shiftOne :=
  measurable_pi_iff.2 fun _ => measurable_pi_apply _

private theorem measurableSet_departure : MeasurableSet departure :=
  (measurableSet_singleton (0 : ℕ)).compl.preimage (measurable_pi_apply 1)

noncomputable def departureWordLaw : Measure ExcursionWord :=
  ExcursionWord.law ((ProbabilityTheory.cond (P.pathLaw 0) departure).map shiftOne)

set_option maxHeartbeats 700000 in
theorem departureWordLaw_real_singleton (v : ExcursionWord) :
    P.departureWordLaw.real {v} =
      ((P.step 0).real {v.trajectory 0} / (P.step 0).real {j | j ≠ 0}) *
      ∏ i ∈ range v.length, (P.step (v.trajectory i)).real {v.trajectory (i + 1)} := by
  let B := shiftOne ⁻¹' v.event
  have hB : MeasurableSet B := v.measurableSet_event.preimage measurable_shiftOne
  have hsub : B ⊆ departure := by
    intro ω hω
    have h0 : ω 1 = v.trajectory 0 := hω 0 (Nat.zero_le _)
    exact fun hz => v.trajectory_zero_pos (h0.symm.trans hz)
  have hstart : (P.pathLaw 0) ({ω : ℕ → ℕ | ω 0 = 0}ᶜ) = 0 := by
    have heq : {ω : ℕ → ℕ | ω 0 = 0}ᶜ = (fun ω => ω 0) ⁻¹' ({0} : Set ℕ)ᶜ := rfl
    rw [heq, ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton _).compl,
      P.map_eval_zero, Measure.dirac_apply' _ (measurableSet_singleton _).compl]
    simp
  let z : ℕ → ℕ := fun n => Nat.casesOn n 0 v.trajectory
  have hCyl : {ω : ℕ → ℕ | ω 0 = 0} ∩ B = {ω | ∀ i ≤ v.length + 1, ω i = z i} := by
    ext ω
    constructor
    · rintro ⟨h0, h⟩ i hi
      cases i with
      | zero => exact h0
      | succ i => exact h i (by omega)
    · intro h
      exact ⟨h 0 (Nat.zero_le _), fun i hi => h (i + 1) (by omega)⟩
  have hprob : (P.pathLaw 0).real B = (P.step 0).real {v.trajectory 0} *
      ∏ i ∈ range v.length, (P.step (v.trajectory i)).real {v.trajectory (i + 1)} := by
    have he := congrArg ENNReal.toReal (measure_inter_conull (s := B) hstart)
    change (P.pathLaw 0).real (B ∩ {ω : ℕ → ℕ | ω 0 = 0}) = (P.pathLaw 0).real B at he
    rw [Set.inter_comm, hCyl, pathLaw_real_cylinder] at he
    rw [← he, prod_range_succ']
    simp [z, mul_comm]
  unfold Measure.real departureWordLaw
  rw [ExcursionWord.law_apply_singleton,
    Measure.map_apply measurable_shiftOne v.measurableSet_event,
    cond_apply' hB, Set.inter_eq_right.2 hsub, ENNReal.toReal_mul, ENNReal.toReal_inv]
  change ((P.pathLaw 0).real departure)⁻¹ * (P.pathLaw 0).real B = _
  have hdep : (P.pathLaw 0).real departure = (P.step 0).real {j | j ≠ 0} :=
    P.pathLaw_real_eval_one_preimage 0 (measurableSet_singleton (0 : ℕ)).compl
  rw [hprob, hdep]
  rw [← mul_assoc, mul_comm ((P.step 0).real {j | j ≠ 0})⁻¹, ← div_eq_mul_inv]
  rfl

theorem departureWordLaw_isProbabilityMeasure
    (hpos : (P.step 0).real {j | j ≠ 0} ≠ 0)
    (hreturn : (P.pathLaw 0) {ω | quietReturnTime {0} ω = ⊤} = 0) :
    IsProbabilityMeasure P.departureWordLaw := by
  let A : Set (ℕ → ℕ) := {ω | ω 0 ≠ 0 ∧ ∃ n : ℕ, ω n = 0}
  have hA : MeasurableSet A := by
    change MeasurableSet {ω : ℕ → ℕ | ω 0 ≠ 0 ∧ ∃ n : ℕ, ω n = 0}
    rw [← ExcursionWord.iUnion_event]
    exact MeasurableSet.iUnion ExcursionWord.measurableSet_event
  have hmass : (P.pathLaw 0) departure ≠ 0 := by
    intro hz
    apply hpos
    change (P.step 0).real ({0} : Set ℕ)ᶜ = 0
    rw [← P.pathLaw_real_eval_one_preimage 0 (measurableSet_singleton (0 : ℕ)).compl]
    change ((P.pathLaw 0) departure).toReal = 0
    rw [hz, ENNReal.toReal_zero]
  have heq : departure ∩ shiftOne ⁻¹' A =
      departure ∩ {ω | quietReturnTime {0} ω ≠ ⊤} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, A]
    refine and_congr_right fun hω => ?_
    change ω 1 ≠ 0 at hω
    change (ω 1 ≠ 0 ∧ (∃ n : ℕ, ω (n + 1) = 0)) ↔ quietReturnTime {0} ω ≠ ⊤
    rw [eq_true hω, true_and]
    have hhit : quietReturnTime ({0} : Set ℕ) ω = ⊤ ↔ ∀ n : ℕ, 1 ≤ n → ω n ≠ 0 :=
      hittingAfter_eq_top_iff (u := fun (j : ℕ) (v : ℕ → ℕ) => v j)
        (s := ({0} : Set ℕ)) (n := (1 : ℕ)) (ω := ω)
    rw [ne_eq, hhit]
    simp only [not_forall, not_not]
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨n + 1, Nat.succ_le_succ (Nat.zero_le _), hn⟩
    · rintro ⟨n, hn, hzero⟩
      exact ⟨n - 1, by rwa [Nat.sub_add_cancel hn]⟩
  have hnull : (P.pathLaw 0) {ω | quietReturnTime {0} ω ≠ ⊤}ᶜ = 0 := by
    have he : {ω | quietReturnTime ({0} : Set ℕ) ω ≠ ⊤}ᶜ =
        {ω | quietReturnTime ({0} : Set ℕ) ω = ⊤} := by
      ext ω
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_ne_iff]
    rwa [he]
  constructor
  rw [departureWordLaw, ExcursionWord.law_apply_univ,
    Measure.map_apply measurable_shiftOne hA, cond_apply' (hA.preimage measurable_shiftOne), heq,
    measure_inter_conull hnull, ENNReal.inv_mul_cancel hmass (measure_ne_top _ _)]

theorem founderWordLaw_isProbabilityMeasure (habsorb : (P.pathLaw 1) {ω | ∀ n, ω n ≠ 0} = 0) :
    IsProbabilityMeasure (ExcursionWord.law (P.pathLaw 1)) := by
  have hstart : (P.pathLaw 1) ({ω : ℕ → ℕ | ω 0 ≠ 0}ᶜ) = 0 := by
    have heq : {ω : ℕ → ℕ | ω 0 ≠ 0}ᶜ = (fun ω => ω 0) ⁻¹' ({0} : Set ℕ) := by
      ext ω
      simp
    rw [heq, ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton _),
      P.map_eval_zero, Measure.dirac_apply' _ (measurableSet_singleton _)]
    simp
  have heq : {ω : ℕ → ℕ | ω 0 ≠ 0 ∧ ∃ n : ℕ, ω n = 0} =
      {ω | ω 0 ≠ 0} ∩ {ω | ∀ n, ω n ≠ 0}ᶜ := by
    ext ω
    simp
  constructor
  rw [ExcursionWord.law_apply_univ, heq, measure_inter_conull (by simpa using habsorb)]
  simpa using measure_inter_conull (s := Set.univ) hstart

end DiscreteProcess

end Rhone.MarkovChain
