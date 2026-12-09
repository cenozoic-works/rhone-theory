/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.JumpProcesses.JumpClockMarginals
public import Rhone.MarkovChain.JumpProcesses.MarkedJumpClockLaw

/-! # Holding-time cylinder masses of the discrete jump clock -/

@[expose] public section

namespace Rhone.MarkovChain

open MeasureTheory ProbabilityTheory

namespace FinChain

private theorem stayProb_le_one {S : Type*} [Fintype S] (C : FinChain S) (y : S) :
    C.P y y ≤ 1 := by
  calc
    C.P y y ≤ ∑ z, C.P y z :=
      Finset.single_le_sum (fun z _ => C.nonneg y z) (Finset.mem_univ y)
    _ = 1 := C.row_sum y

private theorem exit_mul_jumpChain_P {S : Type*} [Fintype S] [DecidableEq S]
    (C : FinChain S) {y z : S} (hyz : y ≠ z) :
    (1 - C.P y y) * C.discreteGenerator.jumpChain.P y z = C.P y z := by
  by_cases hp : 1 - C.P y y = 0
  · have hsum : ∑ w ∈ Finset.univ.erase y, C.P y w = 0 := by
      have h := C.discreteGenerator.rate_eq_sum y
      rw [C.discreteGenerator_rate, hp] at h
      simp only [discreteGenerator] at h
      have heq (w) (hw : w ∈ Finset.univ.erase y) : C.P y w - (if y = w then 1 else 0) =
          C.P y w := by simp [Ne.symm (Finset.ne_of_mem_erase hw)]
      simpa only [Finset.sum_congr rfl heq] using h.symm
    have hle : C.P y z ≤ 0 := by
      rw [← hsum]
      exact Finset.single_le_sum (fun w _ => C.nonneg y w)
        (Finset.mem_erase.2 ⟨Ne.symm hyz, Finset.mem_univ z⟩)
    rw [hp, zero_mul, le_antisymm hle (C.nonneg y z)]
  · rw [C.discreteGenerator_jumpChain_P, ite_eq_right hp, ite_eq_right hyz]
    field_simp

/-- Source: mohle_sagitov1999_preprint, Thm. 2.1, p. 5. -/
theorem jumpClockMeasure_discrete_marked_word {n : ℕ} (C : FinChain (Fin (n + 1)))
    (x : Fin (n + 1)) {c : ℝ} (hc : 0 < c) (z : ℕ → Fin (n + 1))
    (k : ℕ) (h : ℕ → ℕ) (hz : ∀ i < k, z i ≠ z (i + 1)) :
    jumpClockMeasure.real {w |
      (∀ i ≤ k, C.discreteGenerator.jumpChain.categoricalPath w.1 x i = z i) ∧
      (∀ i < k, C.scaledJumpHold c w.1 w.2 x i =
        (↑(((h i + 1 : ℕ) : ℝ) * c) : WithTop ℝ)) ∧
      (↑((h k : ℝ) * c) : WithTop ℝ) < C.scaledJumpHold c w.1 w.2 x k} =
      (if x = z 0 then 1 else 0) *
        (∏ i ∈ Finset.range k, C.P (z i) (z i) ^ h i * C.P (z i) (z (i + 1))) *
        C.P (z k) (z k) ^ h k := by
  let D := C.discreteGenerator.jumpChain
  let H (y : Fin (n + 1)) := scaledGeometricHold c (1 - C.P y y)
  let A (i : ℕ) : Set (WithTop ℝ) :=
    if i = k then Set.Ioi (↑((h k : ℝ) * c) : WithTop ℝ)
    else {(↑(((h i + 1 : ℕ) : ℝ) * c) : WithTop ℝ)}
  have hH (y : Fin (n + 1)) : Measurable (fun e => H y e) :=
    measurable_scaledGeometricHold c (1 - C.P y y)
  have hA (i : ℕ) (_ : i < k + 1) : MeasurableSet (A i) := by
    unfold A
    split_ifs
    · exact measurableSet_Ioi
    · exact measurableSet_singleton _
  have hm := D.jumpClockMeasure_marked_rectangle x z k (k + 1) le_rfl H hH A hA
  have heq : {w : (ℕ → ℝ) × (ℕ → ℝ) | (∀ i ≤ k, D.categoricalPath w.1 x i = z i) ∧
      (∀ i < k, C.scaledJumpHold c w.1 w.2 x i =
        (↑(((h i + 1 : ℕ) : ℝ) * c) : WithTop ℝ)) ∧
      (↑((h k : ℝ) * c) : WithTop ℝ) < C.scaledJumpHold c w.1 w.2 x k} =
      {w | (∀ i ≤ k, D.categoricalPath w.1 x i = z i) ∧
        ∀ i < k + 1, H (D.categoricalPath w.1 x i) (w.2 i) ∈ A i} := by
    ext w
    change (_ ∧ _ ∧ _) ↔ _ ∧ _
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨hsmall, hlast⟩ i hi
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hs | heq
      · exact (show C.scaledJumpHold c w.1 w.2 x i ∈ A i by
          simpa only [A, ite_eq_right hs.ne, Set.mem_singleton_iff] using hsmall i hs)
      · subst i
        exact (show C.scaledJumpHold c w.1 w.2 x k ∈ A k by
          simpa only [A, ite_true, Set.mem_Ioi] using hlast)
    · intro ht
      refine ⟨fun i hi => ?_, ?_⟩
      · simpa only [A, H, D, FinChain.scaledJumpHold, ite_eq_right hi.ne,
          Set.mem_singleton_iff] using
          ht i (hi.trans (Nat.lt_succ_self k))
      · simpa only [A, H, D, FinChain.scaledJumpHold, ite_true, Set.mem_Ioi] using
          ht k (Nat.lt_succ_self k)
  change jumpClockMeasure.real _ = _
  rw [heq, measureReal_def, hm, ENNReal.toReal_mul, ← measureReal_def,
    D.pathLaw_real_cylinder, Finset.prod_range_succ, ENNReal.toReal_mul, ENNReal.toReal_prod]
  have hsurvive : expMeasure 1 (H (z k) ⁻¹' A k) =
      ENNReal.ofReal (C.P (z k) (z k) ^ h k) := by
    have hs := expMeasure_scaledGeometricHold_survival hc
      (sub_nonneg.mpr (C.stayProb_le_one (z k)))
      (sub_le_self 1 (C.nonneg _ _)) (h k)
    simpa only [H, A, ite_true, Set.preimage, Set.mem_Ioi, sub_sub_cancel] using hs
  rw [hsurvive, ENNReal.toReal_ofReal (pow_nonneg (C.nonneg _ _) _)]
  rw [← mul_assoc]
  apply congrArg (fun a : ℝ => a * C.P (z k) (z k) ^ h k)
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  apply congrArg (fun a : ℝ => (if x = z 0 then 1 else 0) * a)
  apply Finset.prod_congr rfl
  intro i hi
  have hik := Finset.mem_range.mp hi
  have hp := sub_nonneg.mpr (C.stayProb_le_one (z i))
  have hm := expMeasure_scaledGeometricHold_mass hc hp
    (sub_le_self 1 (C.nonneg (z i) (z i))) (h i)
  have hmass : expMeasure 1 (H (z i) ⁻¹' A i) =
      ENNReal.ofReal (C.P (z i) (z i) ^ h i * (1 - C.P (z i) (z i))) := by
    simpa only [H, A, ite_eq_right hik.ne, Set.preimage, Set.mem_singleton_iff, sub_sub_cancel]
      using hm
  rw [hmass, ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg (C.nonneg _ _) _) hp)]
  calc
    _ = C.P (z i) (z i) ^ h i * ((1 - C.P (z i) (z i)) * D.P (z i) (z (i + 1))) := by ring
    _ = _ := by rw [C.exit_mul_jumpChain_P (hz i hik)]

end FinChain

end Rhone.MarkovChain
