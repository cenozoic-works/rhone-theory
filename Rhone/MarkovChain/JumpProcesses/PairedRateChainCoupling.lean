/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.JumpProcesses.PairedResidualRates

/-! # A finite generator coupling that pairs residual moves -/

@[expose] public section

namespace Rhone.MarkovChain.RateChain

open Finset Rhone.Coalescent.MohleSagitov

variable {S : Type*} [Fintype S] [DecidableEq S]

noncomputable def pairedOffDiag (A B : RateChain S) (a b x y : S) : ℝ :=
  if a = b then
    (if x = y ∧ x ≠ a then min (A.Q a x) (B.Q a x) else 0) +
      residualJointRate A B a x y
  else coupledOffDiag A B a b x y

theorem pairedOffDiag_nonneg (A B : RateChain S) (a b x y : S) :
    0 ≤ pairedOffDiag A B a b x y := by
  by_cases hab : a = b
  · rw [pairedOffDiag, ite_eq_left hab]
    refine add_nonneg ?_ (residualJointRate_nonneg A B a x y)
    split
    · exact le_min (A.off_diag_nonneg _ _ ‹x = y ∧ x ≠ a›.2.symm)
        (B.off_diag_nonneg _ _ ‹x = y ∧ x ≠ a›.2.symm)
    · exact le_rfl
  · rw [pairedOffDiag, ite_eq_right hab]
    exact coupledOffDiag_nonneg A B a b x y

noncomputable def pairedCoupled (A B : RateChain S) : RateChain (S × S) :=
  rateChainOfOffDiagonal (fun i j => pairedOffDiag A B i.1 i.2 j.1 j.2)
    (fun i j _ => pairedOffDiag_nonneg A B i.1 i.2 j.1 j.2)

theorem pairedCoupled_Q_offdiag (A B : RateChain S) {p q : S × S} (h : p ≠ q) :
    (A.pairedCoupled B).Q p q = pairedOffDiag A B p.1 p.2 q.1 q.2 :=
  ite_eq_right h

private theorem lumps_of_offdiag_fibers {S T : Type*} [Fintype S] [Fintype T] [DecidableEq T]
    (A : RateChain S) (B : RateChain T) (f : S → T)
    (h : ∀ a t, t ≠ f a → (∑ q with f q = t, A.Q a q) = B.Q (f a) t) : A.Lumps f B := by
  classical
  intro a t
  by_cases ht : t = f a
  · subst t
    have hA : (∑ t, ∑ q with f q = t, A.Q a q) = 0 := by
      rw [sum_fiberwise univ f, A.row_sum]
    have hB := B.row_sum (f a)
    rw [← add_sum_erase univ _ (mem_univ (f a))] at hA hB
    have he :
        (∑ t ∈ univ.erase (f a), ∑ q with f q = t, A.Q a q) =
          ∑ t ∈ univ.erase (f a), B.Q (f a) t :=
      sum_congr rfl fun t ht => h a t (ne_of_mem_erase ht)
    linarith
  · exact h a t ht

private theorem sum_fst_fiber (x : S) (f : S × S → ℝ) :
    (∑ q with q.1 = x, f q) = ∑ y, f (x, y) := by
  classical
  rw [sum_filter, Fintype.sum_prod_type, sum_comm]
  simp only [sum_ite_eq', mem_univ, ite_true]

private theorem sum_snd_fiber (y : S) (f : S × S → ℝ) :
    (∑ q with q.2 = y, f q) = ∑ x, f (x, y) := by
  classical
  rw [sum_filter, Fintype.sum_prod_type]
  simp only [sum_ite_eq', mem_univ, ite_true]

theorem pairedCoupled_lumps_fst (A B : RateChain S) :
    (A.pairedCoupled B).Lumps Prod.fst A := by
  apply lumps_of_offdiag_fibers
  rintro ⟨a, b⟩ x hx
  change x ≠ a at hx
  rw [sum_fst_fiber]
  have hQ (y : S) :
      (A.pairedCoupled B).Q (a, b) (x, y) = pairedOffDiag A B a b x y :=
    pairedCoupled_Q_offdiag A B (fun e => hx (congrArg Prod.fst e).symm)
  by_cases hab : a = b
  · subst b
    have he (y : S) : (if x = y ∧ x ≠ a then min (A.Q a x) (B.Q a x) else 0) =
        if x = y then min (A.Q a x) (B.Q a x) else 0 := by simp [hx]
    simp only [hQ, pairedOffDiag, ite_true, he, sum_add_distrib, sum_ite_eq,
      mem_univ, sum_residualJointRate_left]
    rw [paddedResidualRate, ite_eq_right hx, leftResidualRate, ite_eq_right hx]
    ring
  · have h := A.coupled_lumps_fst B (a, b) x
    change (∑ q with q.1 = x, (A.coupled B).Q (a, b) q) = A.Q a x at h
    rw [sum_fst_fiber] at h
    have hc (y : S) :
        (A.coupled B).Q (a, b) (x, y) = coupledOffDiag A B a b x y :=
      coupled_Q_offdiag A B (fun e => hx (congrArg Prod.fst e).symm)
    simpa only [hQ, pairedOffDiag, ite_eq_right hab, hc] using h

theorem pairedCoupled_lumps_snd (A B : RateChain S) :
    (A.pairedCoupled B).Lumps Prod.snd B := by
  apply lumps_of_offdiag_fibers
  rintro ⟨a, b⟩ y hy
  change y ≠ b at hy
  rw [sum_snd_fiber]
  have hQ (x : S) :
      (A.pairedCoupled B).Q (a, b) (x, y) = pairedOffDiag A B a b x y :=
    pairedCoupled_Q_offdiag A B (fun e => hy (congrArg Prod.snd e).symm)
  by_cases hab : a = b
  · subst b
    have he (x : S) : (if x = y ∧ x ≠ a then min (A.Q a x) (B.Q a x) else 0) =
        if x = y then min (A.Q a y) (B.Q a y) else 0 := by
      by_cases hxy : x = y
      · subst x
        simp [hy]
      · simp [hxy]
    simp only [hQ, pairedOffDiag, ite_true, he, sum_add_distrib, sum_ite_eq', mem_univ,
      sum_residualJointRate_right, paddedResidualRate, ite_eq_right hy, leftResidualRate, ite_true]
    rw [min_comm (B.Q a y)]
    ring
  · have h := A.coupled_lumps_snd B (a, b) y
    change (∑ q with q.2 = y, (A.coupled B).Q (a, b) q) = B.Q b y at h
    rw [sum_snd_fiber] at h
    have hc (x : S) :
        (A.coupled B).Q (a, b) (x, y) = coupledOffDiag A B a b x y :=
      coupled_Q_offdiag A B (fun e => hy (congrArg Prod.snd e).symm)
    simpa only [hQ, pairedOffDiag, ite_eq_right hab, hc] using h

theorem pairedCoupled_disagreement_rate (A B : RateChain S) (a : S) :
    (∑ q with q.1 ≠ q.2, (A.pairedCoupled B).Q (a, a) q) = pairedResidualRate A B a := by
  classical
  have h (x y : S) :
      (if x ≠ y then (A.pairedCoupled B).Q (a, a) (x, y) else 0) =
        residualJointRate A B a x y := by
    by_cases hxy : x = y
    · subst y
      simp only [ne_eq, not_true_eq_false, ite_false, residualJointRate_diag]
    · have hp : (a, a) ≠ (x, y) := fun he =>
        hxy ((congrArg Prod.fst he).symm.trans (congrArg Prod.snd he))
      rw [ite_eq_left hxy, pairedCoupled_Q_offdiag A B hp]
      simp [pairedOffDiag, hxy]
  rw [sum_filter, Fintype.sum_prod_type]
  simp only [h, sum_residualJointRate_left, sum_paddedResidualRate]

end Rhone.MarkovChain.RateChain
