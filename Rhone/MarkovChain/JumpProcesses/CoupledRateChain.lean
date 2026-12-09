/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.RateLumping
public import Rhone.MarkovChain.JumpProcesses.GeneratorLimits

/-! # A coupled rate chain with shared jumps at equal states -/

@[expose] public section

namespace Rhone.MarkovChain.RateChain

open Finset Rhone.Coalescent.MohleSagitov

variable {S : Type*} [Fintype S] [DecidableEq S]

noncomputable def coupledSharedRate (A B : RateChain S) (a b y : S) : ℝ :=
  if a = b then min (A.Q a y) (B.Q b y) else 0

private theorem coupledSharedRate_nonneg (A B : RateChain S) {a b y : S} (ha : a ≠ y) :
    0 ≤ coupledSharedRate A B a b y := by
  by_cases hab : a = b
  · subst b
    simp only [coupledSharedRate, ite_true, le_min_iff]
    exact ⟨A.off_diag_nonneg a y ha, B.off_diag_nonneg a y ha⟩
  · simp [coupledSharedRate, hab]

private theorem coupledSharedRate_le_left (A B : RateChain S) {a b y : S} (ha : a ≠ y) :
    coupledSharedRate A B a b y ≤ A.Q a y := by
  by_cases hab : a = b
  · simp [coupledSharedRate, hab]
  · simpa only [coupledSharedRate, ite_eq_right hab] using A.off_diag_nonneg a y ha

private theorem coupledSharedRate_le_right (A B : RateChain S) {a b y : S} (hb : b ≠ y) :
    coupledSharedRate A B a b y ≤ B.Q b y := by
  by_cases hab : a = b
  · simp [coupledSharedRate, hab]
  · simpa only [coupledSharedRate, ite_eq_right hab] using B.off_diag_nonneg b y hb

noncomputable def coupledOffDiag (A B : RateChain S) (a b x y : S) : ℝ :=
  (if x = y ∧ x ≠ a then coupledSharedRate A B a b x else 0) +
    (if y = b ∧ x ≠ a then A.Q a x - coupledSharedRate A B a b x else 0) +
      (if x = a ∧ y ≠ b then B.Q b y - coupledSharedRate A B a b y else 0)

theorem coupledOffDiag_nonneg (A B : RateChain S) (a b x y : S) :
    0 ≤ coupledOffDiag A B a b x y := by
  unfold coupledOffDiag
  refine add_nonneg (add_nonneg ?_ ?_) ?_
  · split
    · exact coupledSharedRate_nonneg A B ‹x = y ∧ x ≠ a›.2.symm
    · exact le_rfl
  · split
    · exact sub_nonneg.mpr (coupledSharedRate_le_left A B ‹y = b ∧ x ≠ a›.2.symm)
    · exact le_rfl
  · split
    · exact sub_nonneg.mpr (coupledSharedRate_le_right A B ‹x = a ∧ y ≠ b›.2.symm)
    · exact le_rfl

noncomputable def coupled (A B : RateChain S) : RateChain (S × S) :=
  rateChainOfOffDiagonal (fun i j => coupledOffDiag A B i.1 i.2 j.1 j.2)
    (fun i j _ => coupledOffDiag_nonneg A B i.1 i.2 j.1 j.2)

theorem coupled_Q_offdiag (A B : RateChain S) {p q : S × S} (h : p ≠ q) :
    (A.coupled B).Q p q = coupledOffDiag A B p.1 p.2 q.1 q.2 :=
  ite_eq_right h

private theorem sum_fst_fiber {S T U : Type*} [Fintype S] [Fintype T] [DecidableEq S]
    [AddCommMonoid U] (x : S) (f : S × T → U) :
    (∑ q with q.1 = x, f q) = ∑ y, f (x, y) := by
  classical
  rw [sum_filter, Fintype.sum_prod_type, sum_comm]
  simp only [sum_ite_eq', mem_univ, ite_true]

private theorem sum_snd_fiber {S T U : Type*} [Fintype S] [Fintype T] [DecidableEq T]
    [AddCommMonoid U] (y : T) (f : S × T → U) :
    (∑ q with q.2 = y, f q) = ∑ x, f (x, y) := by
  classical
  rw [sum_filter, Fintype.sum_prod_type]
  simp only [sum_ite_eq', mem_univ, ite_true]

private theorem lumps_of_ne {S T : Type*} [Fintype S] [Fintype T] [DecidableEq T]
    (A : RateChain S) (B : RateChain T) (f : S → T)
    (h : ∀ a t, t ≠ f a → (∑ q with f q = t, A.Q a q) = B.Q (f a) t) :
    A.Lumps f B := by
  classical
  intro a t
  by_cases ht : t = f a
  · subst t
    have hA : (∑ t, ∑ q with f q = t, A.Q a q) = 0 := by
      rw [sum_fiberwise univ f, A.row_sum]
    have hB := B.row_sum (f a)
    rw [← add_sum_erase univ _ (mem_univ (f a))] at hA hB
    have hoff :
        (∑ t ∈ univ.erase (f a), ∑ q with f q = t, A.Q a q) =
          ∑ t ∈ univ.erase (f a), B.Q (f a) t :=
      sum_congr rfl fun t ht => h a t (ne_of_mem_erase ht)
    linarith
  · exact h a t ht

theorem coupled_lumps_fst (A B : RateChain S) :
    (A.coupled B).Lumps Prod.fst A := by
  apply lumps_of_ne
  rintro ⟨a, b⟩ x hx
  change x ≠ a at hx
  rw [sum_fst_fiber]
  have hQ (y : S) :
      (A.coupled B).Q (a, b) (x, y) = coupledOffDiag A B a b x y :=
    coupled_Q_offdiag A B (fun h => hx (congrArg Prod.fst h).symm)
  have h (y : S) :
      coupledOffDiag A B a b x y =
        (if x = y then coupledSharedRate A B a b x else 0) +
          (if y = b then A.Q a x - coupledSharedRate A B a b x else 0) := by
    simp [coupledOffDiag, hx]
  simp only [hQ, h, sum_add_distrib, sum_ite_eq, sum_ite_eq', mem_univ, ite_true]
  ring

theorem coupled_lumps_snd (A B : RateChain S) :
    (A.coupled B).Lumps Prod.snd B := by
  apply lumps_of_ne
  rintro ⟨a, b⟩ y hy
  change y ≠ b at hy
  rw [sum_snd_fiber]
  have hQ (x : S) :
      (A.coupled B).Q (a, b) (x, y) = coupledOffDiag A B a b x y :=
    coupled_Q_offdiag A B (fun h => hy (congrArg Prod.snd h).symm)
  by_cases hab : a = b
  · subst b
    have h (x : S) :
        coupledOffDiag A B a a x y =
          (if x = y then coupledSharedRate A B a a y else 0) +
            (if x = a then B.Q a y - coupledSharedRate A B a a y else 0) := by
      by_cases hxy : x = y
      · subst x
        simp [coupledOffDiag, hy]
      · simp [coupledOffDiag, hy, hxy]
    simp only [hQ, h, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
    ring
  · simp [hQ, coupledOffDiag, hy, coupledSharedRate, hab]

end Rhone.MarkovChain.RateChain
