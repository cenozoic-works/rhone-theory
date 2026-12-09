/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.JumpProcesses.ExcursionRestart
public import Mathlib.MeasureTheory.Measure.Sum

/-! # The law of the finite positive word before absorption at zero -/

@[expose] public section

namespace Rhone.MarkovChain

open MeasureTheory ProbabilityTheory Finset Function
open scoped ENNReal

def ExcursionWord := Σ n : ℕ, Fin (n + 1) → {k : ℕ // k ≠ 0}

namespace ExcursionWord

instance : Countable ExcursionWord := inferInstanceAs (Countable
  (Σ n : ℕ, Fin (n + 1) → {k : ℕ // k ≠ 0}))

instance : MeasurableSpace ExcursionWord := ⊤

instance : DiscreteMeasurableSpace ExcursionWord := ⟨fun _ => trivial⟩

def length (v : ExcursionWord) : ℕ := v.1 + 1

def trajectory (v : ExcursionWord) (i : ℕ) : ℕ :=
  if hi : i < v.length then (v.2 ⟨i, hi⟩).val else 0

def event (v : ExcursionWord) : Set (ℕ → ℕ) := {ω | ∀ i ≤ v.length, ω i = v.trajectory i}

theorem measurableSet_event (v : ExcursionWord) : MeasurableSet v.event := by
  have heq : v.event = ⋂ i : ℕ, ⋂ (_ : i ≤ v.length), (fun ω => ω i) ⁻¹' {v.trajectory i} := by
    ext ω
    simp [event]
  rw [heq]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    measurable_pi_apply i (measurableSet_singleton _)

theorem pairwise_disjoint_event : Pairwise (Disjoint on event) := by
  intro v w hne
  refine Set.disjoint_left.2 fun ω hv hw => hne ?_
  change ∀ i ≤ v.length, ω i = v.trajectory i at hv
  change ∀ i ≤ w.length, ω i = w.trajectory i at hw
  have eq_len : v.length = w.length := by
    apply le_antisymm
    · by_contra! h
      have hv' := hv w.length h.le
      have hw' := hw w.length le_rfl
      rw [trajectory, dite_eq_left h] at hv'
      rw [trajectory, dite_eq_right (lt_irrefl _)] at hw'
      exact (v.2 ⟨w.length, h⟩).property (hv'.symm.trans hw')
    · by_contra! h
      have hv' := hv v.length le_rfl
      have hw' := hw v.length h.le
      rw [trajectory, dite_eq_right (lt_irrefl _)] at hv'
      rw [trajectory, dite_eq_left h] at hw'
      exact (w.2 ⟨v.length, h⟩).property (hw'.symm.trans hv')
  obtain ⟨m, v⟩ := v
  obtain ⟨n, w⟩ := w
  have hmn : m = n := by simpa [length] using eq_len
  subst n
  congr 1
  funext i
  apply Subtype.ext
  have hv' := hv i i.isLt.le
  have hw' := hw i i.isLt.le
  change ω i = trajectory (⟨m, v⟩ : ExcursionWord) i at hv'
  change ω i = trajectory (⟨m, w⟩ : ExcursionWord) i at hw'
  simpa [trajectory, length, i.isLt] using hv'.symm.trans hw'

theorem iUnion_event :
    (⋃ v : ExcursionWord, v.event) = {ω | ω 0 ≠ 0 ∧ ∃ n : ℕ, ω n = 0} := by
  ext ω
  constructor
  · intro h
    obtain ⟨v, hv⟩ := Set.mem_iUnion.mp h
    have hpos : 0 < v.length := Nat.succ_pos _
    have h0 := hv 0 hpos.le
    have hend := hv v.length le_rfl
    rw [trajectory, dite_eq_left hpos] at h0
    rw [trajectory, dite_eq_right (lt_irrefl _)] at hend
    exact ⟨fun hz => (v.2 ⟨0, hpos⟩).property (h0.symm.trans hz), v.length, hend⟩
  · rintro ⟨h0, hhit⟩
    let k := Nat.find hhit
    have hk : ω k = 0 := Nat.find_spec hhit
    have hpos : 0 < k := by
      by_contra! h
      exact h0 (by rwa [Nat.eq_zero_of_le_zero h] at hk)
    let v : ExcursionWord := ⟨k - 1, fun i =>
      ⟨ω i, fun hz => Nat.find_min hhit (lt_of_lt_of_le i.isLt (by omega)) hz⟩⟩
    have hlen : v.length = k := by simp [length, v]; omega
    refine Set.mem_iUnion.mpr ⟨v, fun i hi => ?_⟩
    rw [trajectory]
    split_ifs with h
    · rfl
    have he : i = k := by omega
    simpa [he] using hk

noncomputable def law (μ : Measure (ℕ → ℕ)) : Measure ExcursionWord :=
  Measure.sum fun v : ExcursionWord => μ v.event • Measure.dirac v

theorem law_apply_singleton (μ : Measure (ℕ → ℕ)) (v : ExcursionWord) :
    law μ {v} = μ v.event := by
  classical
  rw [law, Measure.sum_apply _ (measurableSet_singleton _)]
  rw [tsum_eq_single v]
  · simp [Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton v), smul_eq_mul]
  · intro i hi
    simp [Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton v), smul_eq_mul, hi]

theorem law_apply_univ (μ : Measure (ℕ → ℕ)) :
    law μ Set.univ = μ {ω | ω 0 ≠ 0 ∧ ∃ n : ℕ, ω n = 0} := by
  rw [law, Measure.sum_apply _ MeasurableSet.univ, ← iUnion_event,
    measure_iUnion pairwise_disjoint_event measurableSet_event]
  simp [Measure.smul_apply, smul_eq_mul]

end ExcursionWord

namespace DiscreteProcess

private theorem cylinder_piLE_measurable {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] (v : ℕ → S) (n : ℕ) :
    MeasurableSet[Filtration.piLE (X := fun _ : ℕ => S) n] {ω | ∀ i ≤ n, ω i = v i} := by
  have heq : {ω : ℕ → S | ∀ i ≤ n, ω i = v i} =
      ⋂ i : ℕ, ⋂ (_ : i ≤ n), (fun ω => ω i) ⁻¹' {v i} := by ext ω; simp
  rw [heq]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun hi =>
    (Filtration.piLE (X := fun _ : ℕ => S)).mono hi _
      ((measurable_eval_piLE i) (measurableSet_singleton _))

theorem pathLaw_real_cylinder {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
    [DecidableEq S] (P : DiscreteProcess S) (x : S) (v : ℕ → S) (n : ℕ) :
    (P.pathLaw x).real {ω | ∀ i ≤ n, ω i = v i} =
      (if x = v 0 then 1 else 0) * ∏ i ∈ range n, (P.step (v i)).real {v (i + 1)} := by
  induction n with
  | zero =>
    have heq : {ω : ℕ → S | ∀ i ≤ 0, ω i = v i} = (fun ω => ω 0) ⁻¹' {v 0} := by
      ext ω
      simp
    unfold Measure.real
    rw [heq, ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton _),
      P.map_eval_zero, Measure.dirac_apply' _ (measurableSet_singleton _)]
    by_cases hx : x = v 0 <;> simp [hx]
  | succ n ih =>
    have heq : {ω : ℕ → S | ∀ i ≤ n + 1, ω i = v i} =
        {ω | ∀ i ≤ n, ω i = v i} ∩ (fun ω => ω (n + 1)) ⁻¹' {v (n + 1)} := by
      ext ω
      constructor
      · intro h
        exact ⟨fun i hi => h i (Nat.le_succ_of_le hi), h (n + 1) le_rfl⟩
      · rintro ⟨h, h'⟩ i hi
        rcases Nat.le_or_eq_of_le_succ hi with hi | rfl
        · exact h i hi
        · exact h'
    rw [heq, P.pathLaw_real_inter_eval_succ_of_state x n (cylinder_piLE_measurable v n)
      (v n) (fun ω hω => hω n le_rfl) (measurableSet_singleton _), ih, prod_range_succ, mul_assoc]

end DiscreteProcess

end Rhone.MarkovChain
