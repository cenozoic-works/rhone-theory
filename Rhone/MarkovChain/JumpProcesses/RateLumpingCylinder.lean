/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.FiniteDimLaw
public import Rhone.MarkovChain.JumpProcesses.JumpHoldLabelLaw

/-! # Lumping the finite-horizon cylinder laws -/

@[expose] public section

namespace Rhone.MarkovChain.RateChain

open MeasureTheory Finset

variable {S T : Type*} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]

theorem fddMass_eq_initial_mul_lags (R : RateChain S) (x : S) {m : ℕ}
    (v : Fin (m + 1) → ℝ) (y : Fin (m + 1) → S) :
    R.fddMass x v y =
      R.semigroup (v 0) x (y 0) *
        ∏ j : Fin m, R.semigroup (v j.succ - v j.castSucc) (y j.castSucc) (y j.succ) := by
  rw [fddMass, Fin.prod_univ_succ, Fin.castSucc_zero, Fin.cons_zero, Fin.cons_zero, sub_zero]
  congr 1

variable {R : RateChain S} {f : S → T} {Q : RateChain T}

open Classical in
theorem Lumps.sum_semigroup_cylinder_subtype (hL : R.Lumps f Q) (x : S) {m : ℕ}
    (v : Fin (m + 1) → ℝ) (z : Fin (m + 1) → T) :
    (∑ y : {y : Fin (m + 1) → S // ∀ i, f (y i) = z i},
      R.semigroup (v 0) x (y.val 0) *
        ∏ j : Fin m, R.semigroup (v j.succ - v j.castSucc) (y.val j.castSucc) (y.val j.succ)) =
      Q.semigroup (v 0) (f x) (z 0) *
        ∏ j : Fin m, Q.semigroup (v j.succ - v j.castSucc) (z j.castSucc) (z j.succ) := by
  simp_rw [← fddMass_eq_initial_mul_lags]
  rw [← Finset.sum_subtype (univ.filter fun y : Fin (m + 1) → S => ∀ i, f (y i) = z i)
    (by intro y; simp) (R.fddMass x v)]
  have he : (univ.filter fun y : Fin (m + 1) → S => ∀ i, f (y i) = z i) =
      univ.filter (fun y : Fin (m + 1) → S => (fun i => f (y i)) = z) := by
    ext y
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨funext, fun h i => congrFun h i⟩
  rw [he]
  exact hL.sum_fddMass_fibre x v z

variable [MeasurableSpace S] [DiscreteMeasurableSpace S] [TopologicalSpace T]

theorem Lumps.jumpHoldLaw_real_finiteJumpHoldPath_cylinder_fddMass (hL : R.Lumps f Q)
    {B : Type*} [PartialOrder B] (rank : S → B)
    (hR : ∀ a b, a ≠ b → R.Q a b ≠ 0 → rank a < rank b)
    (x : S) {H : ℝ} (hH : 0 < H) {k : ℕ} (hk : Fintype.card S ≤ k + 1)
    {m : ℕ} (v : Fin (m + 1) → Set.Icc (0 : ℝ) H) (hv : Monotone v) (z : Fin (m + 1) → T) :
    (R.jumpHoldLaw x).real {p | ∀ i, R.finiteJumpHoldPath (k := k) hH f p (v i) = z i} =
      Q.fddMass (f x) (fun i => (v i : ℝ)) z := by
  refine (R.jumpHoldLaw_real_finiteJumpHoldPath_label_cylinder rank hR x hH hk f v hv z).trans ?_
  have h := (hL.sum_semigroup_cylinder_subtype x (fun i => (v i : ℝ)) z).trans
    (Q.fddMass_eq_initial_mul_lags (f x) (fun i => (v i : ℝ)) z).symm
  convert! h using 1
  exact sum_congr (by ext c; simp) (fun _ _ => rfl)

variable [MeasurableSpace T] [DiscreteMeasurableSpace T]

theorem Lumps.jumpHoldLaw_real_finiteJumpHoldPath_cylinder_lumps (hL : R.Lumps f Q)
    {B B' : Type*} [PartialOrder B] [PartialOrder B'] (rank : S → B) (rank' : T → B')
    (hR : ∀ a b, a ≠ b → R.Q a b ≠ 0 → rank a < rank b)
    (hQ : ∀ a b, a ≠ b → Q.Q a b ≠ 0 → rank' a < rank' b)
    (x : S) {H : ℝ} (hH : 0 < H) {k l : ℕ}
    (hk : Fintype.card S ≤ k + 1) (hl : Fintype.card T ≤ l + 1)
    {m : ℕ} (v : Fin (m + 1) → Set.Icc (0 : ℝ) H) (hv : Monotone v) (z : Fin (m + 1) → T) :
    (R.jumpHoldLaw x).real {p | ∀ i, R.finiteJumpHoldPath (k := k) hH f p (v i) = z i} =
      (Q.jumpHoldLaw (f x)).real {p | ∀ i, Q.finiteJumpHoldPath (k := l) hH id p (v i) = z i} := by
  have hId : Q.Lumps id Q := by
    intro x y
    simp [Finset.sum_filter]
  exact (hL.jumpHoldLaw_real_finiteJumpHoldPath_cylinder_fddMass rank hR x hH hk v hv z).trans
    (hId.jumpHoldLaw_real_finiteJumpHoldPath_cylinder_fddMass rank' hQ (f x) hH hl v hv z).symm

end Rhone.MarkovChain.RateChain
