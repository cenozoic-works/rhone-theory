/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.Shift
public import Rhone.MarkovChain.PathProduct
public import Rhone.MarkovChain.FiniteDimLaw

/-! # Finite-dimensional marginals of the path law of a finite chain -/

@[expose] public section

namespace Rhone.MarkovChain.FinChain

open MeasureTheory Finset

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
  (C : FinChain S)

omit [Fintype S] [DecidableEq S] in
private theorem measurableSet_fdd_event {k : ℕ} (m : Fin k → ℕ) (y : Fin k → S) :
    MeasurableSet {ω : ℕ → S | ∀ i, ω (m i) = y i} := by
  have : {ω : ℕ → S | ∀ i, ω (m i) = y i} = ⋂ i, (fun ω : ℕ → S => ω (m i)) ⁻¹' {y i} := by
    ext ω
    simp
  rw [this]
  exact MeasurableSet.iInter fun i => measurable_pi_apply (m i) (measurableSet_singleton _)

omit [Fintype S] [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S] in
private theorem cons_shift_increment {k : ℕ} (n : Fin (k + 1) → ℕ) (hn : Monotone n) (i : Fin k) :
    (n i.succ - n 0) - (Fin.cons 0 (fun j : Fin k => n j.succ - n 0) : Fin (k + 1) → ℕ)
        i.castSucc = n i.succ - (Fin.cons 0 n : Fin (k + 2) → ℕ) i.succ.castSucc := by
  cases k with
  | zero => exact i.elim0
  | succ k =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.castSucc_zero, Fin.cons_zero, ← Fin.succ_castSucc, Fin.cons_succ,
        Nat.sub_zero]
    · have h1 : n 0 ≤ n j.castSucc.succ := hn (Fin.zero_le _)
      have h2 : n j.castSucc.succ ≤ n j.succ.succ := hn (by simp [Fin.le_def])
      simp only [← Fin.succ_castSucc, Fin.cons_succ]
      omega

theorem pathLaw_real_fdd {k : ℕ} (n : Fin k → ℕ) (hn : Monotone n) (x : S) (y : Fin k → S) :
    (C.pathLaw x).real {ω | ∀ i, ω (n i) = y i} =
      chainProd (fun i => C.stepN (n i - (Fin.cons 0 n : Fin (k + 1) → ℕ) i.castSucc)) x y := by
  induction k generalizing x with
  | zero =>
    simp [chainProd]
  | succ k ih =>
    set n0 := n 0 with hn0
    set m : Fin k → ℕ := fun i => n i.succ - n0 with hm
    have hmono : Monotone m := fun i j hij =>
      Nat.sub_le_sub_right (hn (Fin.succ_le_succ_iff.2 hij)) _
    have hle : ∀ i : Fin k, n0 ≤ n i.succ := fun i => hn (Fin.zero_le _)
    have hadd : ∀ i : Fin k, n0 + m i = n i.succ := fun i => by
      simp only [hm]
      exact Nat.add_sub_of_le (hle i)
    set A : Set (ℕ → S) := {ω | ∀ i : Fin k, ω (m i) = y i.succ} with hA
    set B : Set (ℕ → S) := {ω | ω 0 = y 0 ∧ ∀ i : Fin k, ω (m i) = y i.succ} with hB
    have hAm : MeasurableSet A := measurableSet_fdd_event m _
    have hBm : MeasurableSet B := by
      have : B = (fun ω : ℕ → S => ω 0) ⁻¹' {y 0} ∩ A := by
        ext ω
        simp [hB, hA]
      rw [this]
      exact (measurable_pi_apply 0 (measurableSet_singleton _)).inter hAm
    have hset : {ω : ℕ → S | ∀ i, ω (n i) = y i} = {ω | (fun j => ω (n0 + j)) ∈ B} := by
      ext ω
      simp only [Set.mem_ofPred_eq, hB]
      constructor
      · intro h
        refine ⟨by simpa using h 0, fun i => ?_⟩
        rw [hadd i]
        exact h i.succ
      · rintro ⟨h0, h⟩ i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa using h0
        · have := h j
          rwa [hadd j] at this
    rw [hset, pathLaw_real_shift C x n0 hBm]
    have hz : ∀ z : S, (C.pathLaw z).real B =
        if z = y 0 then (C.pathLaw (y 0)).real A else 0 := by
      intro z
      have h0 := C.ae_eval_zero z
      by_cases hzy : z = y 0
      · subst hzy
        simp only [ite_true]
        refine measureReal_congr ?_
        filter_upwards [h0] with ω hω
        simp only [hB, hA, Set.mem_ofPred_eq, hω, true_and]
      · simp only [hzy, ite_false]
        have hnull : (C.pathLaw z) B = 0 := by
          refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 h0)
          intro h
          exact hzy (h.symm.trans hω.1)
        rw [measureReal_def, hnull]
        simp
    simp_rw [hz]
    simp only [mul_ite, mul_zero]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hih : (C.pathLaw (y 0)).real A = chainProd
        (fun i => C.stepN (m i - (Fin.cons 0 m : Fin (k + 1) → ℕ) i.castSucc)) (y 0)
        (Fin.tail y) := ih m hmono (y 0) (Fin.tail y)
    have hfun : (fun i : Fin k => C.stepN (m i - (Fin.cons 0 m : Fin (k + 1) → ℕ) i.castSucc)) =
        fun i => C.stepN (n i.succ - (Fin.cons 0 n : Fin (k + 2) → ℕ) i.succ.castSucc) := by
      funext i
      exact congrArg C.stepN (cons_shift_increment n hn i)
    rw [chainProd_succ, hih, hfun]
    have h0 : (Fin.cons 0 n : Fin (k + 2) → ℕ) (0 : Fin (k + 1)).castSucc = 0 := by simp
    simp [hn0]

theorem pathLaw_map_fdd_singleton {k : ℕ} (n : Fin k → ℕ) (hn : Monotone n) (x : S)
    (y : Fin k → S) :
    ((C.pathLaw x).map fun (ω : ℕ → S) (i : Fin k) => ω (n i)) {y} =
      ENNReal.ofReal
        (chainProd (fun i => C.stepN (n i - (Fin.cons 0 n : Fin (k + 1) → ℕ) i.castSucc)) x y) := by
  have hmeas : Measurable fun (ω : ℕ → S) (i : Fin k) => ω (n i) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply (n i)
  rw [Measure.map_apply hmeas (measurableSet_singleton y)]
  have hset : (fun (ω : ℕ → S) (i : Fin k) => ω (n i)) ⁻¹' {y} = {ω | ∀ i, ω (n i) = y i} := by
    ext ω
    simp [funext_iff]
  rw [hset, ← C.pathLaw_real_fdd n hn x y, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

end Rhone.MarkovChain.FinChain
