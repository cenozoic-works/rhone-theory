/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.JumpProcesses.ExcursionRestart
public import Rhone.MarkovChain.Trajectory

/-! # Exact conditioned path probabilities for a factored count transition -/

@[expose] public section

namespace Rhone.MarkovChain.FinChain

open MeasureTheory ProbabilityTheory Finset Function

variable {S T : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
  [DiscreteMeasurableSpace S]

def countPrefix (f : S → T) (z : ℕ → T) (n : ℕ) (y : S) : Set (ℕ → S) :=
  {ω | (∀ i ≤ n, f (ω i) = z i) ∧ ω n = y}

omit [Fintype S] [DecidableEq S] in
private theorem countPrefix_measurable (f : S → T) (z : ℕ → T) (n : ℕ) (y : S) :
    MeasurableSet[Filtration.piLE (X := fun _ : ℕ => S) n] (countPrefix f z n y) := by
  have he : countPrefix f z n y =
      (⋂ i : ℕ, ⋂ (_ : i ≤ n), (fun ω => ω i) ⁻¹' {s | f s = z i}) ∩
        (fun ω => ω n) ⁻¹' {y} := by ext ω; simp [countPrefix]
  rw [he]
  refine MeasurableSet.inter ?_ (DiscreteProcess.measurable_eval_piLE n (measurableSet_singleton _))
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun hi =>
    (Filtration.piLE (X := fun _ : ℕ => S)).mono hi _
      (DiscreteProcess.measurable_eval_piLE i MeasurableSet.of_discrete)

noncomputable def countPrefixMass (Q : T → S → S → ℝ) (z : ℕ → T) (x : S) : ℕ → S → ℝ
  | 0 => fun y => if x = y then 1 else 0
  | n + 1 => fun y => ∑ s : S, countPrefixMass Q z x n s * Q (z (n + 1)) s y

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
private theorem countPrefixMass_zero_off {Q : T → S → S → ℝ} {f : S → T}
    (hsupport : ∀ k x y, f y ≠ k → Q k x y = 0) (z : ℕ → T) (x : S) (hx : f x = z 0)
    (n : ℕ) (y : S) (hy : f y ≠ z n) : countPrefixMass Q z x n y = 0 := by
  cases n with
  | zero =>
    have hxy : x ≠ y := fun he => hy (he ▸ hx)
    simp [countPrefixMass, hxy]
  | succ n =>
    simp only [countPrefixMass, hsupport _ _ _ hy, mul_zero, sum_const_zero]

theorem pathLaw_real_countPrefix_factor (C : FinChain S) (f : S → T)
    (R : T → T → ℝ) (Q : T → S → S → ℝ)
    (hfactor : ∀ x y, C.P x y = R (f x) (f y) * Q (f y) x y)
    (hsupport : ∀ k x y, f y ≠ k → Q k x y = 0)
    (z : ℕ → T) (x : S) (hx : f x = z 0) (n : ℕ) (y : S) :
    (C.pathLaw x).real (countPrefix f z n y) =
      (∏ i ∈ range n, R (z i) (z (i + 1))) * countPrefixMass Q z x n y := by
  induction n generalizing y with
  | zero =>
    by_cases hy : f y = z 0
    · have he : countPrefix f z 0 y = {ω | ω 0 = y} := by
        ext ω
        simp only [countPrefix, Set.mem_ofPred_eq, Nat.le_zero, forall_eq]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ hy, h⟩⟩
      rw [he, C.pathLaw_real_eval, C.stepN_zero, Matrix.one_apply]
      simp [countPrefixMass]
    · have he : countPrefix f z 0 y = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.2
        intro ω hω
        exact hy ((congrArg f hω.2).symm.trans (hω.1 0 le_rfl))
      rw [he, measureReal_empty, countPrefixMass_zero_off hsupport z x hx 0 y hy, mul_zero]
  | succ n ih =>
    by_cases hy : f y = z (n + 1)
    · let B (s : S) : Set (ℕ → S) :=
        countPrefix f z n s ∩ (fun ω => ω (n + 1)) ⁻¹' {y}
      have he : countPrefix f z (n + 1) y = ⋃ s, B s := by
        ext ω
        constructor
        · intro hω
          exact Set.mem_iUnion.2 ⟨ω n, ⟨fun i hi => hω.1 i (Nat.le_succ_of_le hi), rfl⟩, hω.2⟩
        · intro hω
          obtain ⟨s, hs, hlast⟩ := Set.mem_iUnion.1 hω
          refine ⟨fun i hi => ?_, hlast⟩
          rcases Nat.le_or_eq_of_le_succ hi with hi | rfl
          · exact hs.1 i hi
          · exact (congrArg f (show ω (n + 1) = y from hlast)).trans hy
      have hB (s : S) : MeasurableSet (B s) :=
        ((Filtration.piLE (X := fun _ : ℕ => S)).le n _
          (countPrefix_measurable f z n s)).inter
          (measurable_pi_apply _ (measurableSet_singleton _))
      have hd : Pairwise (Disjoint on B) := by
        intro s t hst
        exact Set.disjoint_left.2 fun ω hs ht => hst (hs.1.2.symm.trans ht.1.2)
      have hmass (s : S) :
          (C.pathLaw x).real (B s) = (C.pathLaw x).real (countPrefix f z n s) * C.P s y := by
        have hcond := C.toProcess.pathLaw_real_inter_eval_succ_of_state x n
          (countPrefix_measurable f z n s) s (fun ω hω => hω.2) (measurableSet_singleton y)
        change (C.pathLaw x).real (B s) =
          (C.pathLaw x).real (countPrefix f z n s) * (C.kernel s).real {y} at hcond
        rwa [C.kernel_real_singleton] at hcond
      rw [he, measureReal_iUnion_fintype hd hB, countPrefixMass, prod_range_succ, mul_sum]
      refine sum_congr rfl fun s _ => ?_
      rw [hmass, ih, hfactor s y, hy]
      by_cases hsi : f s = z n
      · rw [hsi]
        ring
      · rw [countPrefixMass_zero_off hsupport z x hx n s hsi]
        simp
    · have he : countPrefix f z (n + 1) y = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.2
        intro ω hω
        exact hy ((congrArg f hω.2).symm.trans (hω.1 (n + 1) le_rfl))
      rw [he, measureReal_empty, countPrefixMass_zero_off hsupport z x hx _ _ hy, mul_zero]

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
theorem countPrefixMass_sum {Q : T → S → S → ℝ}
    (hrow : ∀ k x, ∑ y, Q k x y = 1) (z : ℕ → T) (x : S) (n : ℕ) :
    ∑ y, countPrefixMass Q z x n y = 1 := by
  induction n with
  | zero => simp [countPrefixMass]
  | succ n ih =>
    simp only [countPrefixMass]
    rw [sum_comm]
    simp_rw [← mul_sum, hrow, mul_one]
    exact ih

omit [DecidableEq S] in
theorem pathLaw_real_countPrefix_projection (C : FinChain S) (f : S → T)
    (R : T → T → ℝ) (Q : T → S → S → ℝ)
    (hfactor : ∀ x y, C.P x y = R (f x) (f y) * Q (f y) x y)
    (hsupport : ∀ k x y, f y ≠ k → Q k x y = 0)
    (hrow : ∀ k x, ∑ y, Q k x y = 1)
    (z : ℕ → T) (x : S) (hx : f x = z 0) (n : ℕ) :
    (C.pathLaw x).real {ω | ∀ i ≤ n, f (ω i) = z i} =
      ∏ i ∈ range n, R (z i) (z (i + 1)) := by
  classical
  have he : {ω : ℕ → S | ∀ i ≤ n, f (ω i) = z i} = ⋃ y : S, countPrefix f z n y := by
    ext ω
    constructor
    · intro hω
      exact Set.mem_iUnion.2 ⟨ω n, hω, rfl⟩
    · intro hω
      obtain ⟨y, hy⟩ := Set.mem_iUnion.1 hω
      exact hy.1
  have hd : Pairwise (Disjoint on countPrefix f z n) := by
    intro y y' hne
    exact Set.disjoint_left.2 fun ω hy hy' => hne (hy.2.symm.trans hy'.2)
  have hm (y : S) : MeasurableSet (countPrefix f z n y) :=
    (Filtration.piLE (X := fun _ : ℕ => S)).le n _ (countPrefix_measurable f z n y)
  rw [he, measureReal_iUnion_fintype hd hm]
  simp_rw [C.pathLaw_real_countPrefix_factor f R Q hfactor hsupport z x hx, ← mul_sum,
    countPrefixMass_sum hrow z x n, mul_one]

end Rhone.MarkovChain.FinChain
