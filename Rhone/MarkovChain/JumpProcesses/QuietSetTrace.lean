/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.JumpProcesses.ExcursionRestart
public import Mathlib.Probability.Process.HittingTime

/-! # The positive-return kernel of a discrete Markov chain -/

@[expose] public section

namespace Rhone.MarkovChain.DiscreteProcess

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {S : Type*} [MeasurableSpace S] (P : DiscreteProcess S)

noncomputable section

def quietReturnTime (Q : Set S) : (ℕ → S) → WithTop ℕ :=
  hittingAfter (fun n (ω : ℕ → S) => ω n) Q 1

theorem quietReturnTime_isStoppingTime {Q : Set S} (hQ : MeasurableSet Q) :
    IsStoppingTime (Filtration.piLE (X := fun _ : ℕ => S)) (quietReturnTime Q) :=
  Adapted.isStoppingTime_hittingAfter (fun n => measurable_eval_piLE n) hQ

omit [MeasurableSpace S] in
theorem quietReturnTime_eq_one {Q : Set S} {ω : ℕ → S} (h : ω 1 ∈ Q) :
    quietReturnTime Q ω = (1 : ℕ) :=
  le_antisymm (hittingAfter_le_of_mem le_rfl h) (le_hittingAfter ω)

omit [MeasurableSpace S] in
theorem mem_quiet_of_quietReturnTime_eq {Q : Set S} {ω : ℕ → S} {n : ℕ}
    (h : quietReturnTime Q ω = n) : ω n ∈ Q := by
  have htop : quietReturnTime Q ω ≠ ⊤ := by simp [h]
  have hmem := hittingAfter_mem_set_of_ne_top htop
  change ω (quietReturnTime Q ω).untopA ∈ Q at hmem
  rw [h] at hmem
  exact hmem

def quietReturnEvent (Q : Set S) (y : S) : Set (ℕ → S) :=
  {ω | ∃ n : ℕ, quietReturnTime Q ω = n ∧ ω n = y}

theorem measurableSet_quietReturnEvent [MeasurableSingletonClass S]
    {Q : Set S} (hQ : MeasurableSet Q) (y : S) :
    MeasurableSet (quietReturnEvent Q y) := by
  have hset : quietReturnEvent Q y =
      ⋃ n : ℕ, {ω | quietReturnTime Q ω = n} ∩ (fun ω => ω n) ⁻¹' {y} := by
    ext ω
    simp [quietReturnEvent]
  rw [hset]
  exact MeasurableSet.iUnion fun n =>
    ((Filtration.piLE.le n) _ ((quietReturnTime_isStoppingTime hQ).measurableSet_eq n)).inter
      ((measurableSet_singleton y).preimage (measurable_pi_apply n))

omit [MeasurableSpace S] in
theorem quietReturnEvent_disjoint {Q : Set S} {y z : S} (h : y ≠ z) :
    Disjoint (quietReturnEvent Q y) (quietReturnEvent Q z) := by
  rw [Set.disjoint_left]
  rintro ω ⟨n, hn, hy⟩ ⟨m, hm, hz⟩
  have : n = m := WithTop.coe_injective (hn.symm.trans hm)
  subst m
  exact h (hy.symm.trans hz)

omit [MeasurableSpace S] in
theorem iUnion_quietReturnEvent (Q : Set S) :
    (⋃ y : Q, quietReturnEvent Q y) = {ω | quietReturnTime Q ω ≠ ⊤} := by
  ext ω
  constructor
  · intro h
    obtain ⟨y, n, hn, _⟩ := Set.mem_iUnion.mp h
    simp [hn]
  · intro h
    rcases ht : quietReturnTime Q ω with _ | n
    · exact (h ht).elim
    · exact Set.mem_iUnion.mpr ⟨⟨ω n, mem_quiet_of_quietReturnTime_eq ht⟩, n, ht, rfl⟩

def quietReturnProb (Q : Set S) (x y : S) : ℝ :=
  (P.pathLaw x).real (quietReturnEvent Q y)

def quietExcursionReturnMass (Q : Set S) (x y : S) : ℝ :=
  (P.pathLaw x).real ({ω | ω 1 ∉ Q} ∩ quietReturnEvent Q y)

theorem pathLaw_real_eval_one_preimage (x : S) {A : Set S} (hA : MeasurableSet A) :
    (P.pathLaw x).real ((fun ω => ω 1) ⁻¹' A) = (P.step x).real A := by
  unfold Measure.real
  rw [← Measure.map_apply (measurable_pi_apply 1) hA, show (1 : ℕ) = 0 + 1 by rfl,
    P.map_eval_succ, P.map_eval_zero, Measure.dirac_bind (Kernel.measurable _)]

theorem quietReturnProb_eq_step_add_excursion [MeasurableSingletonClass S]
    (x : S) {Q : Set S} (hQ : MeasurableSet Q) {y : S} (hy : y ∈ Q) :
    P.quietReturnProb Q x y = (P.step x).real {y} + P.quietExcursionReturnMass Q x y := by
  have hsplit : quietReturnEvent Q y =
      (fun ω => ω 1) ⁻¹' {y} ∪ ({ω | ω 1 ∉ Q} ∩ quietReturnEvent Q y) := by
    ext ω
    constructor
    · rintro ⟨n, hn, hω⟩
      by_cases h : ω 1 ∈ Q
      · have htime := (quietReturnTime_eq_one h).symm.trans hn
        have heq : n = 1 := WithTop.coe_injective htime.symm
        exact Or.inl (by simpa [heq] using hω)
      · exact Or.inr ⟨h, n, hn, hω⟩
    · rintro (h | ⟨_, hω⟩)
      · have h1 : ω 1 = y := h
        exact ⟨1, quietReturnTime_eq_one (h1 ▸ hy), h1⟩
      · exact hω
  have hd : Disjoint ((fun (ω : ℕ → S) => ω 1) ⁻¹' {y})
      ({ω | ω 1 ∉ Q} ∩ quietReturnEvent Q y) := by
    rw [Set.disjoint_left]
    intro ω hω hE
    have h1 : ω 1 = y := hω
    exact hE.1 (h1 ▸ hy)
  have hm : MeasurableSet ({ω : ℕ → S | ω 1 ∉ Q} ∩ quietReturnEvent Q y) :=
    (hQ.compl.preimage (measurable_pi_apply 1)).inter (measurableSet_quietReturnEvent hQ y)
  rw [quietReturnProb, hsplit, measureReal_union hd hm,
    P.pathLaw_real_eval_one_preimage x (measurableSet_singleton _), quietExcursionReturnMass]

theorem quietReturnProb_sum [MeasurableSingletonClass S] (Q : Set S) [Fintype Q]
    (hQ : MeasurableSet Q) (x : S)
    (hreturn : (P.pathLaw x) {ω | quietReturnTime Q ω = ⊤} = 0) :
    ∑ y : Q, P.quietReturnProb Q x y = 1 := by
  have hd : Pairwise (fun y z : Q => Disjoint (quietReturnEvent Q y) (quietReturnEvent Q z)) :=
    fun _ _ h => quietReturnEvent_disjoint (fun hval => h (Subtype.ext hval))
  have hm (y : Q) : MeasurableSet (quietReturnEvent Q y) := measurableSet_quietReturnEvent hQ y
  have hu : MeasurableSet {ω | quietReturnTime Q ω ≠ ⊤} := by
    rw [← iUnion_quietReturnEvent Q]
    exact MeasurableSet.iUnion hm
  have heq : {ω | quietReturnTime Q ω = ⊤} = {ω | quietReturnTime Q ω ≠ ⊤}ᶜ := by
    ext ω
    simp
  have htop : MeasurableSet {ω | quietReturnTime Q ω = ⊤} := heq ▸ hu.compl
  simp only [quietReturnProb]
  rw [← measureReal_iUnion_fintype hd hm, iUnion_quietReturnEvent]
  change (P.pathLaw x).real {ω | quietReturnTime Q ω = ⊤}ᶜ = 1
  rw [probReal_compl_eq_one_sub htop]
  simp [measureReal_def, hreturn]

theorem quietReturnTime_top_null_of_uniform_hit [MeasurableSingletonClass S] [Countable S]
    (x : S) {Q : Set S} (hQ : MeasurableSet Q) {q : ℝ} (hq₀ : 0 < q) (hq₁ : q ≤ 1)
    (hstep : ∀ y ∉ Q, q ≤ (P.step y).real Q) :
    (P.pathLaw x) {ω | quietReturnTime Q ω = ⊤} = 0 := by
  let D : Set (ℕ → S) := {ω | ∀ i, ω i ∉ Q}
  let A : Set (ℕ → S) := (fun ω i => ω (1 + i)) ⁻¹' D
  let B (y : S) : Set (ℕ → S) := (fun ω => ω 1) ⁻¹' {y}
  have hD : MeasurableSet D := by
    have heq : D = ⋂ i, (fun ω => ω i) ⁻¹' Qᶜ := by
      ext ω
      simp [D]
    rw [heq]
    exact MeasurableSet.iInter fun i => hQ.compl.preimage (measurable_pi_apply i)
  have hEq : {ω | quietReturnTime Q ω = ⊤} = A := by
    ext ω
    change (quietReturnTime Q ω = ⊤) ↔ ∀ i, ω (1 + i) ∉ Q
    rw [quietReturnTime, hittingAfter_eq_top_iff]
    constructor
    · exact fun h i => h (1 + i) (by omega)
    · intro h i hi
      have heq : 1 + (i - 1) = i := by omega
      simpa only [heq] using h (i - 1)
  have hcover : A = ⋃ y : S, B y ∩ A := by
    ext ω
    constructor
    · intro hω
      exact Set.mem_iUnion.mpr ⟨ω 1, rfl, hω⟩
    · intro hω
      obtain ⟨y, hy⟩ := Set.mem_iUnion.mp hω
      exact hy.2
  rw [hEq, hcover]
  apply measure_iUnion_null_iff.mpr
  intro y
  have hB : MeasurableSet[Filtration.piLE (X := fun _ : ℕ => S) 1] (B y) :=
    measurable_eval_piLE 1 (measurableSet_singleton _)
  have hh := congrArg (fun μ : Measure (ℕ → S) => μ D)
    (P.pathLaw_map_shift_restrict_of_state x y 1 hB (fun _ hω => hω))
  rw [Measure.map_apply (measurable_shift 1) hD,
    Measure.restrict_apply (hD.preimage (measurable_shift 1)), Set.inter_comm,
    Measure.smul_apply, smul_eq_mul] at hh
  change (P.pathLaw x) (B y ∩ A) = _ at hh
  rw [hh, P.pathLaw_avoid_forever_eq_zero y hQ hq₀ hq₁ hstep, mul_zero]

def quietTrace [MeasurableSingletonClass S] (Q : Set S) [Fintype Q] (hQ : MeasurableSet Q)
    (hreturn : ∀ x : Q, (P.pathLaw x) {ω | quietReturnTime Q ω = ⊤} = 0) : FinChain Q where
  P x y := P.quietReturnProb Q x y
  nonneg _ _ := measureReal_nonneg
  row_sum x := P.quietReturnProb_sum Q hQ x (hreturn x)

theorem quietTrace_apply [MeasurableSingletonClass S] (Q : Set S) [Fintype Q]
    (hQ : MeasurableSet Q)
    (hreturn : ∀ x : Q, (P.pathLaw x) {ω | quietReturnTime Q ω = ⊤} = 0) (x y : Q) :
    (P.quietTrace Q hQ hreturn).P x y = (P.step x).real {y.val} +
      P.quietExcursionReturnMass Q x y :=
  P.quietReturnProb_eq_step_add_excursion x hQ y.property

theorem quietExcursionReturnMass_sum [MeasurableSingletonClass S] (Q : Set S) [Fintype Q]
    (hQ : MeasurableSet Q) (x : S)
    (hreturn : (P.pathLaw x) {ω | quietReturnTime Q ω = ⊤} = 0) :
    ∑ y : Q, P.quietExcursionReturnMass Q x y = (P.step x).real Qᶜ := by
  have hdirect : (∑ y : Q, (P.step x).real {y.val}) = (P.step x).real Q := by
    have hd : Pairwise (fun y z : Q => Disjoint ({y.val} : Set S) {z.val}) := by
      intro y z h
      exact Set.disjoint_singleton.mpr (fun heq => h (Subtype.ext heq))
    have hm (y : Q) : MeasurableSet ({y.val} : Set S) := measurableSet_singleton _
    have hu : (⋃ y : Q, ({y.val} : Set S)) = Q := by
      ext y
      constructor
      · intro h
        obtain ⟨z, hz⟩ := Set.mem_iUnion.mp h
        exact (Set.mem_singleton_iff.mp hz).symm ▸ z.property
      · intro h
        exact Set.mem_iUnion.mpr ⟨⟨y, h⟩, Set.mem_singleton _⟩
    rw [← measureReal_iUnion_fintype hd hm, hu]
  have hsum : (∑ y : Q, P.quietReturnProb Q x y) =
      (∑ y : Q, (P.step x).real {y.val}) + ∑ y : Q, P.quietExcursionReturnMass Q x y := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => P.quietReturnProb_eq_step_add_excursion x hQ y.property
  rw [P.quietReturnProb_sum Q hQ x hreturn, hdirect] at hsum
  rw [probReal_compl_eq_one_sub hQ]
  linarith

def quietExcursionProb (Q : Set S) [DecidableEq Q] (x y : Q) : ℝ :=
  if (P.step x).real Qᶜ = 0 then (if x = y then 1 else 0)
  else P.quietExcursionReturnMass Q x y / (P.step x).real Qᶜ

def quietExcursionChain [MeasurableSingletonClass S] (Q : Set S) [Fintype Q] [DecidableEq Q]
    (hQ : MeasurableSet Q)
    (hreturn : ∀ x : Q, (P.pathLaw x) {ω | quietReturnTime Q ω = ⊤} = 0) : FinChain Q where
  P := P.quietExcursionProb Q
  nonneg x y := by
    unfold quietExcursionProb
    split_ifs
    · norm_num
    · norm_num
    · exact div_nonneg measureReal_nonneg measureReal_nonneg
  row_sum x := by
    by_cases h : (P.step x).real Qᶜ = 0
    · simp [quietExcursionProb, h, Finset.sum_ite_eq]
    · simp only [quietExcursionProb, h, ite_false, ← Finset.sum_div]
      rw [P.quietExcursionReturnMass_sum Q hQ x (hreturn x), div_self h]

theorem quietTrace_eq_direct_add_exit_mul [MeasurableSingletonClass S]
    (Q : Set S) [Fintype Q] [DecidableEq Q] (hQ : MeasurableSet Q)
    (hreturn : ∀ x : Q, (P.pathLaw x) {ω | quietReturnTime Q ω = ⊤} = 0) (x y : Q) :
    (P.quietTrace Q hQ hreturn).P x y = (P.step x).real {y.val} +
      (P.step x).real Qᶜ * (P.quietExcursionChain Q hQ hreturn).P x y := by
  rw [P.quietTrace_apply Q hQ hreturn x y]
  change _ = _ + (P.step x).real Qᶜ * P.quietExcursionProb Q x y
  by_cases h : (P.step x).real Qᶜ = 0
  · have hmass : P.quietExcursionReturnMass Q x y = 0 := by
      have hle : P.quietExcursionReturnMass Q x y ≤ (P.step x).real Qᶜ := by
        rw [← P.pathLaw_real_eval_one_preimage x hQ.compl, quietExcursionReturnMass]
        exact measureReal_mono Set.inter_subset_left
      rw [h] at hle
      exact le_antisymm hle measureReal_nonneg
    simp [h, hmass]
  · rw [quietExcursionProb, ite_eq_right h, mul_div_cancel₀ _ h]

theorem pathLaw_quietReturn_after_stoppingTime [MeasurableSingletonClass S] [Countable S]
    (x s y : S) {Q : Set S} (hQ : MeasurableSet Q) {τ : (ℕ → S) → WithTop ℕ}
    (hτ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ => S)) τ)
    {B : Set (ℕ → S)} (hB : MeasurableSet[hτ.measurableSpace] B) :
    (P.pathLaw x).real
      {ω | ω ∈ B ∧ ∃ n : ℕ, τ ω = n ∧ ω n = s ∧
        (fun k => ω (n + k)) ∈ quietReturnEvent Q y} =
      (P.pathLaw x).real {ω | ω ∈ B ∧ ∃ n : ℕ, τ ω = n ∧ ω n = s} *
        P.quietReturnProb Q s y := by
  have heq := P.pathLaw_restart_at_stoppingTime x s hτ hB (measurableSet_quietReturnEvent hQ y)
  unfold quietReturnProb Measure.real
  rw [heq, ENNReal.toReal_mul]

end

end Rhone.MarkovChain.DiscreteProcess
