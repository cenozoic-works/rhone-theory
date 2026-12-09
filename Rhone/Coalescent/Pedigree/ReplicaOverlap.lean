/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Pedigree.ReplicaStep

/-! # Finite-time overlap of shared-pedigree Mendelian replicas -/

@[expose] public section

namespace Rhone.Coalescent.PedigreeConditioning

open MeasureTheory Rhone.MarkovChain Finset

variable {I A B : Type*} [Fintype I] [DecidableEq I] [Nonempty I] [MeasurableSpace I]
  [DiscreteMeasurableSpace I] [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

theorem mendelReplicaChain_expectN_crossSlot_succ
    (s : MendelReplicaState I A B) (a : A) (b : B) (n : ℕ) :
    (mendelReplicaChain I A B).expectN (n + 1) (mendelCrossSlot a b) s =
      (1 / 2) * (mendelReplicaChain I A B).expectN n (mendelCrossSlot a b) s +
        (1 / (2 * (Fintype.card I : ℝ))) *
          (1 - (mendelReplicaChain I A B).expectN n (mendelCrossSlot a b) s) := by
  let C := mendelReplicaChain I A B
  let f : MendelReplicaState I A B → ℝ := mendelCrossSlot a b
  let p : ℝ := 1 / (2 * (Fintype.card I : ℝ))
  have h : C.expect f = (1 / 2 : ℝ) • f + p • ((fun _ => 1) - f) :=
    mendelReplicaChain_expect_crossSlot a b
  change C.expectN (n + 1) f s = _
  rw [C.expectN_succ', h, C.expectN_add_fun, C.expectN_smul, C.expectN_smul,
    C.expectN_sub_fun, C.expectN_const]
  rfl

theorem mendelReplicaChain_sum_expectN_crossSlot_le
    (s : MendelReplicaState I A B) (a : A) (b : B) (T : ℕ) :
    (∑ t ∈ range T, (mendelReplicaChain I A B).expectN t (mendelCrossSlot a b) s) ≤
      2 * mendelCrossSlot a b s + (T : ℝ) / (Fintype.card I : ℝ) := by
  let p : ℝ := 1 / (2 * (Fintype.card I : ℝ))
  let C := mendelReplicaChain I A B
  let z (t : ℕ) := C.expectN t (mendelCrossSlot a b) s
  have hz (t : ℕ) : 0 ≤ z t := C.expectN_nonneg t (fun r => by
    simp only [mendelCrossSlot]
    split_ifs <;> norm_num) s
  have hstep (t : ℕ) : z (t + 1) ≤ (1 / 2) * z t + p := by
    have he := mendelReplicaChain_expectN_crossSlot_succ s a b t
    change z (t + 1) = (1 / 2) * z t + p * (1 - z t) at he
    rw [he]
    have hp : 0 ≤ p := by positivity
    exact add_le_add le_rfl (mul_le_of_le_one_right hp (by linarith [hz t]))
  have hSum (t : ℕ) : (∑ j ∈ range t, z j) ≤ 2 * (z 0 - z t) + 2 * (t : ℝ) * p := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [sum_range_succ, Nat.cast_succ]
      linarith [hstep t]
  calc
    _ ≤ 2 * (z 0 - z T) + 2 * (T : ℝ) * p := hSum T
    _ ≤ 2 * z 0 + 2 * (T : ℝ) * p := by linarith [hz T]
    _ = _ := by
      have hM : (Fintype.card I : ℝ) ≠ 0 := by positivity
      dsimp [z, C, p]
      rw [FinChain.expectN_zero]
      field_simp

open scoped Classical in
def mendelAnyCrossSlot (s : MendelReplicaState I A B) : ℝ :=
  if ∃ a b, s.1 a = s.2 b then 1 else 0

def mendelCrossSlotCount (s : MendelReplicaState I A B) : ℝ :=
  ∑ ab : A × B, mendelCrossSlot ab.1 ab.2 s

omit [Fintype I] [Nonempty I] [MeasurableSpace I] [DiscreteMeasurableSpace I]
  [DecidableEq A] [DecidableEq B] in
private theorem mendelAnyCrossSlot_le_count (s : MendelReplicaState I A B) :
    mendelAnyCrossSlot s ≤ mendelCrossSlotCount s := by
  classical
  have hnonneg (ab : A × B) (_ : ab ∈ (univ : Finset (A × B))) :
      0 ≤ mendelCrossSlot ab.1 ab.2 s := by
    simp only [mendelCrossSlot]
    split_ifs <;> norm_num
  unfold mendelAnyCrossSlot mendelCrossSlotCount
  split_ifs with h
  · obtain ⟨a, b, hab⟩ := h
    simpa [mendelCrossSlot, hab] using
      (single_le_sum hnonneg (mem_univ (a, b)) :
        mendelCrossSlot a b s ≤ ∑ ab : A × B, mendelCrossSlot ab.1 ab.2 s)
  · exact sum_nonneg hnonneg

theorem mendelReplicaChain_sum_expectN_anyCrossSlot_le (s : MendelReplicaState I A B) (T : ℕ) :
    (∑ t ∈ range T, (mendelReplicaChain I A B).expectN t mendelAnyCrossSlot s) ≤
      2 * mendelCrossSlotCount s +
        (T : ℝ) * ((Fintype.card A : ℝ) * (Fintype.card B : ℝ)) / (Fintype.card I : ℝ) := by
  let C := mendelReplicaChain I A B
  have hEval (t : ℕ) :
      C.expectN t mendelCrossSlotCount s =
        ∑ ab : A × B, C.expectN t (mendelCrossSlot ab.1 ab.2) s := by
    simp only [FinChain.expectN_apply, mendelCrossSlotCount, mul_sum]
    exact sum_comm
  calc
    _ ≤ ∑ t ∈ range T, C.expectN t mendelCrossSlotCount s :=
      sum_le_sum fun t _ => C.expectN_mono t mendelAnyCrossSlot_le_count s
    _ = ∑ ab : A × B, ∑ t ∈ range T, C.expectN t (mendelCrossSlot ab.1 ab.2) s := by
      simp_rw [hEval]
      exact sum_comm
    _ ≤ ∑ ab : A × B, (2 * mendelCrossSlot ab.1 ab.2 s + (T : ℝ) / (Fintype.card I : ℝ)) :=
      sum_le_sum fun ab _ => mendelReplicaChain_sum_expectN_crossSlot_le s ab.1 ab.2 T
    _ = _ := by
      simp only [sum_add_distrib, ← mul_sum, sum_const, Finset.card_univ, nsmul_eq_mul,
        Fintype.card_prod, Nat.cast_mul, mendelCrossSlotCount]
      ring

theorem integral_mendelReplicaChain_overlap_generations_le
    (s : MendelReplicaState I A B) (T : ℕ) :
    (∫ w, ∑ t ∈ range T, mendelAnyCrossSlot (w t) ∂(mendelReplicaChain I A B).pathLaw s) ≤
      2 * mendelCrossSlotCount s +
        (T : ℝ) * ((Fintype.card A : ℝ) * (Fintype.card B : ℝ)) / (Fintype.card I : ℝ) := by
  let C := mendelReplicaChain I A B
  rw [integral_finsetSum _ (fun t _ => C.integrable_eval mendelAnyCrossSlot t s)]
  simp_rw [C.integral_eval]
  exact mendelReplicaChain_sum_expectN_anyCrossSlot_le s T

omit [Fintype I] [Nonempty I] [MeasurableSpace I] [DiscreteMeasurableSpace I]
  [DecidableEq A] in
theorem mendelCrossSlotCount_self (x : A → GeneSlot I) (hx : Function.Injective x) :
    mendelCrossSlotCount (x, x) = (Fintype.card A : ℝ) := by
  classical
  rw [mendelCrossSlotCount, Fintype.sum_prod_type]
  simp [mendelCrossSlot, hx.eq_iff]

theorem integral_mendelReplicaChain_overlap_generations_self_le
    (x : A → GeneSlot I) (hx : Function.Injective x) (T : ℕ) :
    (∫ w, ∑ t ∈ range T, mendelAnyCrossSlot (w t) ∂(mendelReplicaChain I A A).pathLaw (x, x)) ≤
      2 * (Fintype.card A : ℝ) +
        (T : ℝ) * (Fintype.card A : ℝ) ^ 2 / (Fintype.card I : ℝ) := by
  simpa only [mendelCrossSlotCount_self x hx, pow_two] using
    integral_mendelReplicaChain_overlap_generations_le (x, x) T

end Rhone.Coalescent.PedigreeConditioning
