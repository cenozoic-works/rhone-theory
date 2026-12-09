/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.JumpProcesses.ExcursionRestart

/-! # Occupation bounds for excursions away from a quiet set -/

@[expose] public section

namespace Rhone.MarkovChain.DiscreteProcess

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

variable {S : Type*} [MeasurableSpace S] (P : DiscreteProcess S)

noncomputable section

def quietAvoidFirst (Q : Set S) (n : ℕ) : Set (ℕ → S) :=
  {ω | ∀ j < n, ω (j + 1) ∉ Q}

theorem measurableSet_quietAvoidFirst {Q : Set S} (hQ : MeasurableSet Q) (n : ℕ) :
    MeasurableSet (quietAvoidFirst Q n) := by
  have heq : quietAvoidFirst Q n = ⋂ j : ℕ, ⋂ (_ : j < n), (fun ω => ω (j + 1)) ⁻¹' Qᶜ := by
    ext ω
    simp [quietAvoidFirst]
  rw [heq]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    hQ.compl.preimage (measurable_pi_apply (j + 1))

def quietAvoidProb (Q : Set S) (x : S) (n : ℕ) : ℝ :=
  (P.pathLaw x).real (quietAvoidFirst Q n)

variable [MeasurableSingletonClass S] [Countable S]

theorem pathLaw_real_inter_shift_of_state (x s : S) (i : ℕ)
    {A : Set (ℕ → S)} (hA : MeasurableSet A) :
    (P.pathLaw x).real (((fun ω => ω i) ⁻¹' {s}) ∩ (fun ω j => ω (i + j)) ⁻¹' A) =
      (P.pathLaw x).real ((fun ω => ω i) ⁻¹' {s}) * (P.pathLaw s).real A := by
  have hB := measurable_eval_piLE (S := S) i (measurableSet_singleton s)
  have heq := congrArg (fun μ : Measure (ℕ → S) => μ A)
    (P.pathLaw_map_shift_restrict_of_state x s i hB (fun _ hω => hω))
  rw [Measure.map_apply (measurable_shift i) hA,
    Measure.restrict_apply (hA.preimage (measurable_shift i)), Set.inter_comm,
    Measure.smul_apply, smul_eq_mul] at heq
  unfold Measure.real
  rw [heq, ENNReal.toReal_mul]

theorem pathLaw_real_notMem_quiet_le_weighted_tails {Q : Set S} [Fintype Q]
    (hQ : MeasurableSet Q) {x : S} (hx : x ∈ Q) (k : ℕ) :
    (P.pathLaw x).real {ω | ω k ∉ Q} ≤
      ∑ i : Fin k, ∑ y : Q,
        (P.pathLaw x).real ((fun ω => ω (i : ℕ)) ⁻¹' {y.val}) *
          P.quietAvoidProb Q y (k - i) := by
  classical
  let A : Set (ℕ → S) := {ω | ω k ∉ Q}
  let D : Set (ℕ → S) := {ω | ω 0 ∈ Q}
  let E (i : Fin k) (y : Q) : Set (ℕ → S) :=
    ((fun ω => ω (i : ℕ)) ⁻¹' {y.val}) ∩
      (fun ω j => ω ((i : ℕ) + j)) ⁻¹' quietAvoidFirst Q (k - i)
  have hD : (P.pathLaw x) Dᶜ = 0 := by
    change (P.pathLaw x) ((fun ω => ω 0) ⁻¹' Qᶜ) = 0
    rw [← Measure.map_apply (measurable_pi_apply 0) hQ.compl,
      P.map_eval_zero, Measure.dirac_apply' _ hQ.compl]
    simp [hx]
  have hcover : A ∩ D ⊆ ⋃ i : Fin k, ⋃ y : Q, E i y := by
    intro ω hω
    change ω k ∉ Q ∧ ω 0 ∈ Q at hω
    have hk : 0 < k := by
      by_contra! hk
      have hz : k = 0 := by omega
      exact hω.1 (by simpa [hz] using hω.2)
    let T := (range k).filter fun i => ω i ∈ Q
    have hT : T.Nonempty := ⟨0, mem_filter.mpr ⟨mem_range.mpr hk, hω.2⟩⟩
    let i := T.max' hT
    have hi : i ∈ T := max'_mem _ _
    have himem := mem_filter.mp hi
    have hik : i < k := mem_range.mp himem.1
    refine Set.mem_iUnion.mpr ⟨⟨i, hik⟩, Set.mem_iUnion.mpr ⟨⟨ω i, himem.2⟩, ?_⟩⟩
    refine ⟨rfl, ?_⟩
    change ∀ j < k - i, ω (i + (j + 1)) ∉ Q
    intro j hj
    by_cases hlt : i + (j + 1) < k
    · intro hmem
      have hm : i + (j + 1) ∈ T := mem_filter.mpr ⟨mem_range.mpr hlt, hmem⟩
      have hle := le_max' T _ hm
      change i + (j + 1) ≤ i at hle
      omega
    · have heq : i + (j + 1) = k := by omega
      simpa only [heq] using hω.1
  change (P.pathLaw x).real A ≤ _
  calc
    _ = (P.pathLaw x).real (A ∩ D) :=
      congrArg ENNReal.toReal (measure_inter_conull hD).symm
    _ ≤ (P.pathLaw x).real (⋃ i : Fin k, ⋃ y : Q, E i y) := measureReal_mono hcover
    _ ≤ ∑ i : Fin k, ∑ y : Q, (P.pathLaw x).real (E i y) :=
      (measureReal_iUnion_fintype_le _).trans
        (sum_le_sum fun _ _ => measureReal_iUnion_fintype_le _)
    _ = _ := by
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro y _
      exact P.pathLaw_real_inter_shift_of_state x y i (measurableSet_quietAvoidFirst hQ _)

theorem pathLaw_real_notMem_quiet_le_sum_tails {Q : Set S} [Fintype Q]
    (hQ : MeasurableSet Q) {x : S} (hx : x ∈ Q) (k : ℕ) :
    (P.pathLaw x).real {ω | ω k ∉ Q} ≤
      ∑ y : Q, ∑ j ∈ range k, P.quietAvoidProb Q y (j + 1) := by
  classical
  apply (P.pathLaw_real_notMem_quiet_le_weighted_tails hQ hx k).trans
  calc
    _ ≤ ∑ i : Fin k, ∑ y : Q, P.quietAvoidProb Q y (k - i) := by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro y _
      exact mul_le_of_le_one_left measureReal_nonneg measureReal_le_one
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro y _
      calc
        (∑ i : Fin k, P.quietAvoidProb Q y (k - i)) =
            ∑ j ∈ range k, P.quietAvoidProb Q y (k - j) :=
          Fin.sum_univ_eq_sum_range (fun j => P.quietAvoidProb Q y (k - j)) k
        _ = _ := by
          rw [← sum_range_reflect (fun j => P.quietAvoidProb Q y (j + 1))]
          apply sum_congr rfl
          intro j hj
          rw [show k - 1 - j + 1 = k - j by have := mem_range.mp hj; omega]

private theorem sum_excursion_triangle (f : ℕ → ℕ → ℝ) (t : ℕ) :
    (∑ k ∈ range t, ∑ i ∈ range (k + 1), f i (k + 1 - i)) =
      ∑ i ∈ range t, ∑ j ∈ range (t - i), f i (j + 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ (fun k => ∑ i ∈ range (k + 1), f i (k + 1 - i)), ih]
    symm
    calc
      _ = (∑ i ∈ range t, ∑ j ∈ range (t + 1 - i), f i (j + 1)) + f t 1 := by
        rw [sum_range_succ]
        simp
      _ = (∑ i ∈ range t,
            ((∑ j ∈ range (t - i), f i (j + 1)) + f i (t + 1 - i))) + f t 1 := by
        congr 1
        apply sum_congr rfl
        intro i hi
        have h : t + 1 - i = (t - i) + 1 := by have := mem_range.mp hi; omega
        rw [h, sum_range_succ]
      _ = _ := by
        rw [sum_add_distrib, sum_range_succ (fun i => f i (t + 1 - i)),
          show t + 1 - t = 1 by omega]
        ring

theorem sum_pathLaw_real_notMem_quiet_le {Q : Set S} [Finite Q]
    (hQ : MeasurableSet Q) {x : S} (hx : x ∈ Q) (t : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (htail : ∀ (y : Q) (n : ℕ), (∑ j ∈ range n, P.quietAvoidProb Q y (j + 1)) ≤ M) :
    (∑ k ∈ range t, (P.pathLaw x).real {ω | ω (k + 1) ∉ Q}) ≤ (t : ℝ) * M := by
  classical
  let : Fintype Q := Fintype.ofFinite Q
  let a (i : ℕ) (y : Q) : ℝ := (P.pathLaw x).real ((fun ω => ω i) ⁻¹' {y.val})
  have ha (i : ℕ) : ∑ y : Q, a i y ≤ 1 := by
    let A (y : Q) : Set (ℕ → S) := (fun ω => ω i) ⁻¹' {y.val}
    have hd : Pairwise (fun y z : Q => Disjoint (A y) (A z)) := by
      intro y z h
      rw [Set.disjoint_left]
      intro ω hω hω'
      have hy : ω i = y := hω
      have hz : ω i = z := hω'
      exact h (Subtype.ext (hy.symm.trans hz))
    have hm (y : Q) : MeasurableSet (A y) := measurable_pi_apply _ (measurableSet_singleton _)
    change (∑ y : Q, (P.pathLaw x).real (A y)) ≤ 1
    rw [← measureReal_iUnion_fintype hd hm]
    exact measureReal_le_one
  let b (y : Q) (j : ℕ) : ℝ := P.quietAvoidProb Q y j
  calc
    _ ≤ ∑ k ∈ range t, ∑ i ∈ range (k + 1), ∑ y : Q, a i y * b y (k + 1 - i) := by
      apply sum_le_sum
      intro k _
      exact (P.pathLaw_real_notMem_quiet_le_weighted_tails hQ hx (k + 1)).trans_eq
        (Fin.sum_univ_eq_sum_range (fun i => ∑ y : Q, a i y * b y (k + 1 - i)) (k + 1))
    _ = ∑ i ∈ range t, ∑ y : Q, a i y * ∑ j ∈ range (t - i), b y (j + 1) := by
      rw [sum_excursion_triangle (fun i j => ∑ y : Q, a i y * b y j)]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      simp only [mul_sum]
    _ ≤ ∑ i ∈ range t, M := by
      apply sum_le_sum
      intro i _
      calc
        _ ≤ ∑ y : Q, a i y * M :=
          sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (htail y (t - i)) measureReal_nonneg
        _ = (∑ y : Q, a i y) * M := (sum_mul _ _ _).symm
        _ ≤ M := mul_le_of_le_one_left hM (ha i)
    _ = (t : ℝ) * M := by simp

theorem integral_quietLostTime_le {Q : Set S} [Finite Q]
    (hQ : MeasurableSet Q) {x : S} (hx : x ∈ Q) (t : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (htail : ∀ (y : Q) (n : ℕ), (∑ j ∈ range n, P.quietAvoidProb Q y (j + 1)) ≤ M) :
    (∫ ω, ∑ k ∈ range t, {w : ℕ → S | w (k + 1) ∉ Q}.indicator (fun _ => (1 : ℝ)) ω
      ∂P.pathLaw x) ≤ (t : ℝ) * M := by
  have hm (k : ℕ) : MeasurableSet {ω : ℕ → S | ω (k + 1) ∉ Q} :=
    hQ.compl.preimage (measurable_pi_apply _)
  rw [integral_finsetSum]
  · refine (le_of_eq ?_).trans (P.sum_pathLaw_real_notMem_quiet_le hQ hx t hM htail)
    apply sum_congr rfl
    intro k _
    exact integral_indicator_one (hm k)
  · intro k _
    exact (integrable_const (1 : ℝ)).indicator (hm k)

end

end Rhone.MarkovChain.DiscreteProcess
