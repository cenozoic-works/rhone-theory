/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.PathProduct

/-! # Occupation-weighted comparison of finite-chain cylinder products -/

@[expose] public section

namespace Rhone.MarkovChain.FinChain

open Finset

variable {S : Type*} [Fintype S] [DecidableEq S] (C D : FinChain S)

omit [DecidableEq S] in
theorem pathProduct_mem_Icc (N : ℕ) (f : Fin N → S → ℝ)
    (hf : ∀ i x, f i x ∈ Set.Icc 0 1) (x : S) :
    C.pathProduct N f x ∈ Set.Icc 0 1 := by
  classical
  induction N generalizing x with
  | zero => simp [pathProduct]
  | succ N ih =>
    change f 0 x * C.expect (C.pathProduct N (fun i => f i.succ)) x ∈ Set.Icc 0 1
    have h₀ : 0 ≤ C.expect (C.pathProduct N (fun i => f i.succ)) x := by
      rw [← C.expectN_one]
      exact C.expectN_nonneg 1 (fun y => (ih _ (fun i => hf i.succ) y).1) x
    have h₁ : C.expect (C.pathProduct N (fun i => f i.succ)) x ≤ 1 := by
      have h := C.expectN_mono 1 (g := fun _ => 1)
        (fun y => (ih _ (fun i => hf i.succ) y).2) x
      rwa [C.expectN_const, C.expectN_one] at h
    exact ⟨mul_nonneg (hf 0 x).1 h₀, by
      simpa using mul_le_mul (hf 0 x).2 h₁ h₀ zero_le_one⟩

omit [DecidableEq S] in
theorem abs_expect_sub_le_expect (f g e : S → ℝ) (h : ∀ x, |f x - g x| ≤ e x) (x : S) :
    |C.expect f x - C.expect g x| ≤ C.expect e x := by
  change |(C.expect f - C.expect g) x| ≤ _
  rw [← C.expect_sub_fun]
  simp only [expect_apply, Pi.sub_apply]
  calc
    _ ≤ ∑ y, |C.P x y * (f y - g y)| := abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      simp only [abs_mul, abs_of_nonneg (C.nonneg x _)]
      exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h y) (C.nonneg x y)

theorem expect_occupation_succ (e : S → ℝ) (N : ℕ) (x : S) :
    e x + C.expect (fun y => ∑ t ∈ range N, C.expectN t e y) x =
      ∑ t ∈ range (N + 1), C.expectN t e x := by
  rw [sum_range_succ', C.expectN_zero]
  simp only [expect_apply, mul_sum]
  rw [sum_comm]
  simp_rw [← expect_apply, ← C.expectN_succ, add_comm]

theorem abs_pathProduct_sub_le_occupation
    (admissible : (S → ℝ) → Prop)
    (hone : admissible (fun _ => 1))
    (hmul : ∀ ⦃f g⦄, admissible f → admissible g → admissible (f * g))
    (hD : ∀ ⦃f⦄, admissible f → admissible (D.expect f))
    (e : S → ℝ)
    (hLocal : ∀ ⦃f⦄, admissible f → (∀ x, f x ∈ Set.Icc 0 1) →
      ∀ x, |C.expect f x - D.expect f x| ≤ e x)
    (N : ℕ) (f : Fin N → S → ℝ) (hf : ∀ i, admissible (f i))
    (hb : ∀ i x, f i x ∈ Set.Icc 0 1) (x : S) :
    |C.pathProduct N f x - D.pathProduct N f x| ≤
      ∑ t ∈ range N, C.expectN t e x := by
  have hPath (n : ℕ) (g : Fin n → S → ℝ) (hg : ∀ i, admissible (g i)) :
      admissible (D.pathProduct n g) := by
    induction n with
    | zero => exact hone
    | succ n ih => exact hmul (hg 0) (hD (ih _ (fun i => hg i.succ)))
  induction N generalizing x with
  | zero => simp [pathProduct]
  | succ N ih =>
    let F := C.pathProduct N (fun i => f i.succ)
    let G := D.pathProduct N (fun i => f i.succ)
    let E (y : S) := ∑ t ∈ range N, C.expectN t e y
    change |f 0 x * C.expect F x - f 0 x * D.expect G x| ≤ _
    rw [← mul_sub, abs_mul, abs_of_nonneg (hb 0 x).1]
    calc
      _ ≤ |C.expect F x - D.expect G x| :=
        mul_le_of_le_one_left (abs_nonneg _) (hb 0 x).2
      _ ≤ |C.expect F x - C.expect G x| + |C.expect G x - D.expect G x| :=
        abs_sub_le _ _ _
      _ ≤ C.expect E x + e x := by
        exact add_le_add
          (C.abs_expect_sub_le_expect F G E (fun y => ih _ (fun i => hf i.succ)
            (fun i => hb i.succ) y) x)
          (hLocal (hPath N _ (fun i => hf i.succ))
            (D.pathProduct_mem_Icc N _ (fun i => hb i.succ)) x)
      _ = _ := by rw [add_comm, C.expect_occupation_succ]

end Rhone.MarkovChain.FinChain
