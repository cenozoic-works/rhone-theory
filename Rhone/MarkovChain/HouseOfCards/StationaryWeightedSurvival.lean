/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.ClosedSet
public import Rhone.MarkovChain.JumpProcesses.FiniteReverseExcursion

/-! # Stationary reversal for survival dominated by weighted transitions -/

@[expose] public section

noncomputable section

namespace Rhone.MarkovChain.FinChain

open Finset Matrix

variable {S : Type*} [Fintype S] [DecidableEq S]

def weightedTransition (C : FinChain S) (g : S → S → ℝ) : Matrix S S ℝ :=
  fun x y => C.P x y * g x y

private theorem weightedTransition_pow_nonneg (C : FinChain S) {g : S → S → ℝ}
    (hg : ∀ x y, 0 ≤ g x y) (n : ℕ) (x y : S) : 0 ≤ (C.weightedTransition g ^ n) x y :=
  Matrix.pow_apply_nonneg (fun a b => mul_nonneg (C.nonneg a b) (hg a b)) n x y

theorem mul_weightedTransition_stationaryReverse_pow (C : FinChain S)
    {π : S → ℝ} (hπ₀ : ∀ x, 0 ≤ π x) (hπ : π ᵥ* C.P = π) (g : S → S → ℝ)
    (n : ℕ) (x y : S) :
    π x * ((C.stationaryReverse π hπ₀ hπ).weightedTransition (fun a b => g b a) ^ n) x y =
      π y * (C.weightedTransition g ^ n) y x := by
  let U := (C.stationaryReverse π hπ₀ hπ).weightedTransition (fun a b => g b a)
  let V := C.weightedTransition g
  change π x * (U ^ n) x y = π y * (V ^ n) y x
  have hstep (x y : S) : π x * U x y = π y * V y x := by
    unfold U V weightedTransition
    rw [← mul_assoc, C.mul_stationaryReverse hπ₀ hπ, mul_assoc]
  induction n generalizing x y with
  | zero =>
    by_cases h : x = y <;> simp [h, Ne.symm]
  | succ n ih =>
    rw [pow_succ', pow_succ, Matrix.mul_apply, Matrix.mul_apply, mul_sum, mul_sum]
    apply sum_congr rfl
    intro s _
    calc
      π x * (U x s * (U ^ n) s y) = (π x * U x s) * (U ^ n) s y := by ring
      _ = (π s * (U ^ n) s y) * V s x := by rw [hstep]; ring
      _ = π y * ((V ^ n) y s * V s x) := by rw [ih]; ring

private theorem weightedTransition_mulVec_mono (C : FinChain S) {g : S → S → ℝ}
    (hg : ∀ x y, 0 ≤ g x y) (n : ℕ) {f h : S → ℝ} (hle : ∀ x, f x ≤ h x) (x : S) :
    ((C.weightedTransition g ^ n) *ᵥ f) x ≤ ((C.weightedTransition g ^ n) *ᵥ h) x :=
  sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hle y)
    (C.weightedTransition_pow_nonneg hg n x y)

private theorem weightedTransition_pow_one_le_one (C : FinChain S)
    {g : S → S → ℝ} (hg : ∀ x y, g x y ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) (x : S) :
    ((C.weightedTransition g ^ n) *ᵥ (fun _ => 1)) x ≤ 1 := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← mulVec_mulVec, mulVec, dotProduct]
    conv_rhs => rw [← C.row_sum x]
    apply sum_le_sum
    intro y _
    change C.P x y * g x y * _ ≤ C.P x y
    exact (mul_le_of_le_one_right (mul_nonneg (C.nonneg x y) (hg x y).1) (ih y)).trans
      (mul_le_of_le_one_right (C.nonneg x y) (hg x y).2)

private theorem weightedTransition_pow_one_le_pow (C : FinChain S)
    {g : S → S → ℝ} (hg : ∀ x y, g x y ∈ Set.Icc (0 : ℝ) 1) {r : ℝ}
    (hr : 0 ≤ r) {k : ℕ}
    (hstep : ∀ x, ((C.weightedTransition g ^ k) *ᵥ (fun _ => 1)) x ≤ r)
    (m : ℕ) (x : S) :
    ((C.weightedTransition g ^ m) *ᵥ (fun _ => 1)) x ≤ r ^ (m / k) := by
  let M := C.weightedTransition g
  have hb (j : ℕ) (x : S) : ((M ^ (k * j)) *ᵥ (fun _ => 1)) x ≤ r ^ j := by
    induction j generalizing x with
    | zero => simp
    | succ j ih =>
      rw [Nat.mul_succ, add_comm, pow_add, ← mulVec_mulVec, pow_succ']
      refine (C.weightedTransition_mulVec_mono (fun a b => (hg a b).1) k ih x).trans ?_
      change (M ^ k *ᵥ (fun _ => r ^ j)) x ≤ _
      rw [show (fun _ : S => r ^ j) = r ^ j • (fun _ => 1) by ext; simp]
      rw [mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_comm r]
      exact mul_le_mul_of_nonneg_left (hstep x) (pow_nonneg hr _)
  have hm : m = k * (m / k) + m % k := (Nat.div_add_mod m k).symm
  conv_lhs => rw [hm, pow_add, ← mulVec_mulVec]
  exact (C.weightedTransition_mulVec_mono (fun a b => (hg a b).1) _ (fun y =>
    C.weightedTransition_pow_one_le_one hg (m % k) y) x).trans (hb _ x)

theorem weightedTransition_three_step_le (C : FinChain S) (u v : S) {p b : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hword : ∀ x, b ≤ C.P x v * C.P v u * C.P u v) (x : S) :
    ((C.weightedTransition (fun a d => if a = u ∧ d = v then 1 - p else 1) ^ 3)
        *ᵥ (fun _ => 1)) x ≤ 1 - p * b := by
  let g (a d : S) : ℝ := if a = u ∧ d = v then 1 - p else 1
  let M := C.weightedTransition g
  have hi (a d : S) : g a d ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp [g]
    split <;> constructor <;> linarith [hp.1, hp.2]
  have hM (a d : S) : M a d ≤ C.P a d :=
    mul_le_of_le_one_right (C.nonneg a d) (hi a d).2
  have hMn (a d : S) : 0 ≤ M a d := mul_nonneg (C.nonneg a d) (hi a d).1
  have h₁ (a : S) : (M *ᵥ (fun _ => 1)) a =
      1 - if a = u then p * C.P u v else 0 := by
    have hterm (d : S) : M a d = C.P a d - if a = u ∧ d = v then p * C.P a d else 0 := by
      change C.P a d * (if a = u ∧ d = v then 1 - p else 1) = _
      by_cases h : a = u ∧ d = v
      · rw [ite_eq_left h, ite_eq_left h]; ring
      · rw [ite_eq_right h, ite_eq_right h, mul_one, sub_zero]
    simp only [mulVec, dotProduct, mul_one, hterm, sum_sub_distrib, C.row_sum]
    by_cases h : a = u <;> simp [h]
  have hp₁ (a : S) : 0 ≤ (M *ᵥ (fun _ => 1)) a := by
    exact sum_nonneg fun d _ => mul_nonneg (hMn a d) zero_le_one
  have he (a : S) : (C.P *ᵥ (M *ᵥ (fun _ => 1))) a = 1 - C.P a u * (p * C.P u v) := by
    change (∑ d, C.P a d * (M *ᵥ (fun _ => 1)) d) = _
    simp only [h₁, mul_sub, mul_one, sum_sub_distrib, C.row_sum,
      mul_ite, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
  have hpe (a : S) : 0 ≤ (C.P *ᵥ (M *ᵥ (fun _ => 1))) a :=
    sum_nonneg fun d _ => mul_nonneg (C.nonneg a d) (hp₁ d)
  calc
    ((M ^ 3) *ᵥ (fun _ => 1)) x ≤ (C.P *ᵥ (C.P *ᵥ (M *ᵥ (fun _ => 1)))) x := by
      rw [show M ^ 3 = M * (M * M) by simp [pow_succ'], ← mulVec_mulVec, ← mulVec_mulVec]
      apply (sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left
        (sum_le_sum (fun d _ => mul_le_mul_of_nonneg_right (hM a d) (hp₁ d)))
        (hMn x a))).trans
      exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hM x a) (hpe a)
    _ = 1 - ∑ a, C.P x a * (C.P a u * (p * C.P u v)) := by
      change (∑ a, C.P x a * (C.P *ᵥ (M *ᵥ (fun _ => 1))) a) = _
      simp only [he, mul_sub, mul_one, sum_sub_distrib, C.row_sum]
    _ ≤ 1 - p * b := by
      apply sub_le_sub_left
      calc
        p * b ≤ C.P x v * (C.P v u * (p * C.P u v)) := by
          have h := mul_le_mul_of_nonneg_left (hword x) hp.1
          linarith only [h]
        _ ≤ ∑ a, C.P x a * (C.P a u * (p * C.P u v)) :=
          single_le_sum (f := fun a => C.P x a * (C.P a u * (p * C.P u v)))
            (fun a _ => mul_nonneg (C.nonneg x a)
              (mul_nonneg (C.nonneg a u) (mul_nonneg hp.1 (C.nonneg u v)))) (mem_univ v)

theorem stationary_survival_le_weightedTransition {A : Type*} [Fintype A] [DecidableEq A]
    (D : FinChain A) (dead : Finset A) (hd : D.IsClosedSet dead)
    (C : FinChain S) (f : A → S) {π : S → ℝ} (hπ₀ : ∀ x, 0 ≤ π x)
    (hπ : π ᵥ* C.P = π) (g : S → S → ℝ)
    (hg : ∀ x y, 0 ≤ g x y) (μ : A → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (hμf : ∀ s, ∑ x with f x = s, μ x = π s)
    (hstep : ∀ x, x ∉ dead → ∀ j,
      (∑ y ∈ deadᶜ with f y = j, D.P x y) ≤
        (C.stationaryReverse π hπ₀ hπ).P (f x) j * g j (f x))
    (m : ℕ) :
    (∑ x, μ x * D.survival dead m x) ≤
      ∑ s, π s * ((C.weightedTransition g ^ m) *ᵥ (fun _ => 1)) s := by
  let R := (C.stationaryReverse π hπ₀ hπ)
  let M := R.weightedTransition (fun a b => g b a)
  have hn (n : ℕ) (s : S) : 0 ≤ ((M ^ n) *ᵥ (fun _ => 1)) s :=
    sum_nonneg fun j _ => mul_nonneg (R.weightedTransition_pow_nonneg (fun _ _ => hg _ _) n s j)
      zero_le_one
  have hdom (n : ℕ) (x : A) :
      D.survival dead n x ≤ ((M ^ n) *ᵥ (fun _ => 1)) (f x) := by
    induction n generalizing x with
    | zero => simpa using D.survival_le_one dead 0 x
    | succ n ih =>
      by_cases hx : x ∈ dead
      · rw [hd.survival_of_mem hx]
        exact hn _ _
      · rw [show n + 1 = 1 + n by omega, hd.survival_add, stepN_one,
          add_comm, pow_succ', ← mulVec_mulVec]
        refine (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih y) (D.nonneg x y)).trans ?_
        rw [← sum_fiberwise deadᶜ f]
        apply sum_le_sum
        intro s _
        change (∑ y ∈ deadᶜ with f y = s, D.P x y *
          ((M ^ n) *ᵥ (fun _ => 1)) (f y)) ≤ M (f x) s * ((M ^ n) *ᵥ (fun _ => 1)) s
        have he (y : A) (hy : y ∈ deadᶜ.filter (fun y => f y = s)) : f y = s :=
          (mem_filter.mp hy).2
        rw [sum_congr rfl (fun y hy => by rw [he y hy]), ← sum_mul]
        exact mul_le_mul_of_nonneg_right (hstep x hx s) (hn _ _)
  refine (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hdom m x) (hμ x)).trans_eq ?_
  rw [← sum_fiberwise univ f]
  have hcollapse (s : S) : (∑ x with f x = s, μ x * ((M ^ m) *ᵥ (fun _ => 1)) (f x)) =
      π s * ((M ^ m) *ᵥ (fun _ => 1)) s := by
    rw [sum_congr rfl (fun x hx => by rw [(mem_filter.mp hx).2]), ← sum_mul, hμf]
  calc
    _ = ∑ s, π s * ((M ^ m) *ᵥ (fun _ => 1)) s := sum_congr rfl fun s _ => hcollapse s
    _ = ∑ s, π s * ((C.weightedTransition g ^ m) *ᵥ (fun _ => 1)) s := by
      simp only [mulVec, dotProduct, mul_one, mul_sum]
      have he (a b : S) : π a * (M ^ m) a b = π b * (C.weightedTransition g ^ m) b a :=
        C.mul_weightedTransition_stationaryReverse_pow hπ₀ hπ g m a b
      simp_rw [he]
      exact sum_comm

theorem stationary_survival_le_three_step_pow {A : Type*} [Fintype A] [DecidableEq A]
    (D : FinChain A) (dead : Finset A) (hd : D.IsClosedSet dead) (C : FinChain S) (f : A → S)
    {π : S → ℝ} (hπ₀ : ∀ x, 0 ≤ π x) (hπ : π ᵥ* C.P = π) (hπsum : ∑ s, π s = 1)
    (u v : S) {p b : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hword : ∀ x, b ≤ C.P x v * C.P v u * C.P u v)
    (μ : A → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hμf : ∀ s, ∑ x with f x = s, μ x = π s)
    (hstep : ∀ x, x ∉ dead → ∀ j,
      (∑ y ∈ deadᶜ with f y = j, D.P x y) ≤ (C.stationaryReverse π hπ₀ hπ).P (f x) j *
        (if j = u ∧ f x = v then 1 - p else 1)) (m : ℕ) :
    (∑ x, μ x * D.survival dead m x) ≤ (1 - p * b) ^ (m / 3) := by
  let g (a d : S) : ℝ := if a = u ∧ d = v then 1 - p else 1
  have hg (a d : S) : g a d ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp [g]
    split <;> constructor <;> linarith [hp.1, hp.2]
  have hr : 0 ≤ 1 - p * b := sub_nonneg.mpr
    ((mul_le_of_le_one_right hp.1 hb.2).trans hp.2)
  refine (D.stationary_survival_le_weightedTransition dead hd C f hπ₀ hπ g
    (fun a d => (hg a d).1) μ hμ hμf hstep m).trans ?_
  calc
    _ ≤ ∑ s, π s * (1 - p * b) ^ (m / 3) := by
      exact sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
        (C.weightedTransition_pow_one_le_pow hg hr
          (C.weightedTransition_three_step_le u v hp hword) m s) (hπ₀ s)
    _ = _ := by rw [← sum_mul, hπsum, one_mul]

end Rhone.MarkovChain.FinChain
