/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.Selection.Mutation
public import Rhone.Diffusion.WrightFisherUniqueness
public import Rhone.MarkovChain.Semigroup
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Polynomial duality for selection and mutation

Source: durrett2008, sec. 7.2, eq. (7.3), p. 254. -/

@[expose] public section

namespace Rhone.Diffusion

open Polynomial

theorem wfSelectionMutationGenerator_monomial
    (s theta1 theta2 : ℝ) (n : ℕ) (y : ℝ) :
    wfSelectionMutationGenerator s theta1 theta2
        (fun z => (X ^ n : ℝ[X]).eval z) y =
      (wfMomentRate n + (n : ℝ) * theta1 / 2) *
          (y ^ (n - 1) - y ^ n) +
        (-s) * (n : ℝ) * (y ^ (n + 1) - y ^ n) -
        (n : ℝ) * theta2 / 2 * y ^ n := by
  rw [wfSelectionMutationGenerator, wfGenerator_monomial, Polynomial.deriv]
  cases n with
  | zero => simp [wfMomentRate]
  | succ n =>
    simp only [derivative_X_pow, eval_mul, eval_C, eval_pow, eval_X,
      Nat.succ_sub_one, Nat.cast_add, Nat.cast_one]
    rw [pow_succ, pow_succ]
    ring

theorem wfSelectionMutationGenerator_reflect
    (s theta1 theta2 : ℝ) (p : ℝ[X]) (y : ℝ) :
    wfSelectionMutationGenerator s theta1 theta2
        (fun z => p.eval (1 - z)) y =
      wfSelectionMutationGenerator (-s) theta2 theta1
        (fun z => p.eval z) (1 - y) := by
  have hcomp : (fun z => p.eval (1 - z)) =
      fun z => (p.comp (1 - X)).eval z := by
    funext z
    simp
  rw [hcomp, wfSelectionMutationGenerator, wfSelectionMutationGenerator,
    wfGenerator_eval, wfGenerator_eval, Polynomial.deriv, Polynomial.deriv]
  simp only [derivative_comp_one_sub_X, derivative_neg, neg_neg, eval_neg,
    eval_comp, eval_sub, eval_one, eval_X]
  ring

theorem wfSelectionMutationGenerator_reflected_monomial
    (s theta1 theta2 : ℝ) (n : ℕ) (y : ℝ) :
    wfSelectionMutationGenerator s theta1 theta2
        (fun z => (X ^ n : ℝ[X]).eval (1 - z)) y =
      (wfMomentRate n + (n : ℝ) * theta2 / 2) *
          ((1 - y) ^ (n - 1) - (1 - y) ^ n) +
        s * (n : ℝ) * ((1 - y) ^ (n + 1) - (1 - y) ^ n) -
        (n : ℝ) * theta1 / 2 * (1 - y) ^ n := by
  rw [wfSelectionMutationGenerator_reflect, wfSelectionMutationGenerator_monomial]
  simp

theorem rateChain_semigroup_weight_le
    {S : Type*} [Fintype S] [DecidableEq S]
    (R : Rhone.MarkovChain.RateChain S) (V : S → ℝ) (c : ℝ)
    (hV : ∀ j, 0 ≤ V j)
    (hgen : ∀ i, ∑ j, R.Q i j * V j ≤ c * V i)
    {t : ℝ} (ht : 0 ≤ t) (i : S) :
    ∑ j, R.semigroup t i j * V j ≤ Real.exp (c * t) * V i := by
  let F : ℝ → ℝ := fun u => ∑ j, R.semigroup u i j * V j
  let F' : ℝ → ℝ := fun u => ∑ j, (R.semigroup u * R.Q) i j * V j
  have hF (u : ℝ) : HasDerivAt F (F' u) u :=
    HasDerivAt.fun_sum fun j _ => (R.hasDerivAt_semigroup u i j).mul_const (V j)
  have hFbound (u : ℝ) (hu : 0 ≤ u) : F' u ≤ c * F u := by
    have hrew : F' u = ∑ k, R.semigroup u i k * (∑ j, R.Q k j * V j) := by
      simp only [F', Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => by ring
    rw [hrew]
    calc
      _ ≤ ∑ k, R.semigroup u i k * (c * V k) :=
        Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (hgen k) (R.semigroup_nonneg hu i k)
      _ = c * F u := by simp only [F, Finset.mul_sum]; congr 1; funext k; ring
  let G : ℝ → ℝ := fun u => Real.exp (-c * u) * F u
  have hG (u : ℝ) : HasDerivAt G
      (Real.exp (-c * u) * (F' u - c * F u)) u := by
    convert (((hasDerivAt_id u).const_mul (-c)).exp).mul (hF u) using 1
    · funext z
      simp only [G, Pi.mul_apply, id_eq, neg_mul]
    · simp only [id_eq, neg_mul]
      ring
  have hGbound (u : ℝ) (hu : 0 ≤ u) :
      Real.exp (-c * u) * (F' u - c * F u) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (hFbound u hu))
  have hanti : AntitoneOn G (Set.Ici (0 : ℝ)) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      ((continuous_iff_continuousAt.mpr fun u => (hG u).continuousAt).continuousOn)
      (fun u _ => (hG u).differentiableAt.differentiableWithinAt)
      (fun u hu => by rw [(hG u).deriv]; exact hGbound u (interior_subset hu))
  have hstart : G 0 ≤ V i := by
    calc
      G 0 = V i := by simp [G, F, R.semigroup_zero, Matrix.one_apply]
      _ ≤ |V i| := le_abs_self _
      _ = V i := abs_of_nonneg (hV i)
  have hbound : G t ≤ V i :=
    (hanti (by simp) ht ht).trans hstart
  have hcancel : Real.exp (c * t) * G t = F t := by
    dsimp only [G]
    rw [← mul_assoc, ← Real.exp_add]
    simp
  calc
    F t = Real.exp (c * t) * G t := hcancel.symm
    _ ≤ Real.exp (c * t) * V i :=
      mul_le_mul_of_nonneg_left hbound (Real.exp_pos _).le

theorem rateChain_semigroup_entry_le_of_weight
    {S : Type*} [Fintype S] [DecidableEq S]
    (R : Rhone.MarkovChain.RateChain S) (V : S → ℝ) (c : ℝ)
    (hV : ∀ j, 0 ≤ V j)
    (hgen : ∀ i, ∑ j, R.Q i j * V j ≤ c * V i)
    {t : ℝ} (ht : 0 ≤ t) (i j : S) (hj : 0 < V j) :
    R.semigroup t i j ≤ Real.exp (c * t) * V i / V j := by
  apply (le_div_iff₀ hj).mpr
  calc
    R.semigroup t i j * V j ≤ ∑ k, R.semigroup t i k * V k :=
      Finset.single_le_sum
        (fun k _ => mul_nonneg (R.semigroup_nonneg ht i k) (hV k)) (Finset.mem_univ j)
    _ ≤ Real.exp (c * t) * V i := rateChain_semigroup_weight_le R V c hV hgen ht i

abbrev wfTruncatedDualState (K : ℕ) := Option (Fin (K + 1))

def wfTruncatedDualDown {K : ℕ} (n : Fin (K + 1)) :
    wfTruncatedDualState K :=
  some ⟨n.val - 1, (Nat.sub_le n.val 1).trans_lt n.isLt⟩

def wfTruncatedDualUp {K : ℕ} (n : Fin (K + 1)) :
    wfTruncatedDualState K :=
  if h : n.val < K then some ⟨n.val + 1, Nat.succ_lt_succ h⟩ else none

noncomputable def wfTruncatedDualMatrix (b a d : ℝ) (K : ℕ) :
    Matrix (wfTruncatedDualState K) (wfTruncatedDualState K) ℝ :=
  fun i j => match i with
  | none => 0
  | some n =>
    (wfMomentRate n.val + (n.val : ℝ) * a / 2) *
        ((if j = wfTruncatedDualDown n then 1 else 0) -
          (if j = some n then 1 else 0)) +
      b * (n.val : ℝ) *
        ((if j = wfTruncatedDualUp n then 1 else 0) -
          (if j = some n then 1 else 0)) +
      (n.val : ℝ) * d / 2 *
        ((if j = none then 1 else 0) -
          (if j = some n then 1 else 0))

def wfTruncatedDualWeight {K : ℕ} : wfTruncatedDualState K → ℝ
  | none => 0
  | some n => 2 ^ n.val

theorem wfTruncatedDualMatrix_apply
    (b a d : ℝ) (K : ℕ) (f : wfTruncatedDualState K → ℝ)
    (n : Fin (K + 1)) :
    ∑ j, wfTruncatedDualMatrix b a d K (some n) j * f j =
      (wfMomentRate n.val + (n.val : ℝ) * a / 2) *
          (f (wfTruncatedDualDown n) - f (some n)) +
        b * (n.val : ℝ) *
          (f (wfTruncatedDualUp n) - f (some n)) +
        (n.val : ℝ) * d / 2 * (f none - f (some n)) := by
  simp [wfTruncatedDualMatrix, add_mul, mul_sub, sub_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_ite, ite_mul]

theorem wfTruncatedDualMatrix_row_sum (b a d : ℝ) (K : ℕ)
    (i : wfTruncatedDualState K) :
    ∑ j, wfTruncatedDualMatrix b a d K i j = 0 := by
  cases i with
  | none => simp [wfTruncatedDualMatrix]
  | some n =>
    simpa using wfTruncatedDualMatrix_apply b a d K (fun _ => 1) n

theorem wfTruncatedDualMatrix_off_diag_nonneg
    {b a d : ℝ} (hb : 0 ≤ b) (ha : 0 ≤ a) (hd : 0 ≤ d)
    (K : ℕ) (i j : wfTruncatedDualState K) (hij : i ≠ j) :
    0 ≤ wfTruncatedDualMatrix b a d K i j := by
  cases i with
  | none => simp [wfTruncatedDualMatrix]
  | some n =>
    have hcoal : 0 ≤ wfMomentRate n.val := by
      by_cases hn : n.val = 0
      · simp [wfMomentRate, hn]
      · have hn1 : (1 : ℝ) ≤ n.val := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
        exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hn1)) (by norm_num)
    have hj : j ≠ some n := Ne.symm hij
    simp only [wfTruncatedDualMatrix, ite_eq_right hj, sub_zero]
    split_ifs <;> positivity

theorem wfTruncatedDualWeight_nonneg (K : ℕ)
    (i : wfTruncatedDualState K) : 0 ≤ wfTruncatedDualWeight i := by
  cases i <;> simp [wfTruncatedDualWeight]

theorem wfTruncatedDualMatrix_weight_le
    {b a d : ℝ} (hb : 0 ≤ b) (ha : 0 ≤ a) (hd : 0 ≤ d)
    (K : ℕ) (i : wfTruncatedDualState K) :
    ∑ j, wfTruncatedDualMatrix b a d K i j * wfTruncatedDualWeight j ≤
      (b + 1 / 4) ^ 2 * wfTruncatedDualWeight i := by
  cases i with
  | none => simp [wfTruncatedDualMatrix, wfTruncatedDualWeight]
  | some n =>
    rw [wfTruncatedDualMatrix_apply]
    by_cases hn : n.val = 0
    · simpa [wfMomentRate, hn, wfTruncatedDualWeight] using (sq_nonneg (b + 1 / 4))
    have hn0 : (0 : ℝ) ≤ n.val := Nat.cast_nonneg _
    have hv0 : (0 : ℝ) ≤ 2 ^ n.val := by positivity
    have hdown : wfTruncatedDualWeight (wfTruncatedDualDown n) = (2 : ℝ) ^ n.val / 2 := by
      change (2 : ℝ) ^ (n.val - 1) = (2 : ℝ) ^ n.val / 2
      apply (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).mpr
      rw [← pow_succ]
      congr 1
      omega
    have hup : wfTruncatedDualWeight (wfTruncatedDualUp n) ≤ 2 * (2 : ℝ) ^ n.val := by
      unfold wfTruncatedDualUp
      split_ifs with h
      · simp [wfTruncatedDualWeight, pow_succ, mul_comm]
      · simp only [wfTruncatedDualWeight]
        positivity
    have hnegative : (2 : ℝ) ^ n.val / 2 - (2 : ℝ) ^ n.val ≤ 0 := by linarith
    have hmut : 0 ≤ (n.val : ℝ) * a / 2 := by positivity
    have hdownle : (wfMomentRate n.val + (n.val : ℝ) * a / 2) *
          ((2 : ℝ) ^ n.val / 2 - (2 : ℝ) ^ n.val) ≤
        wfMomentRate n.val * ((2 : ℝ) ^ n.val / 2 - (2 : ℝ) ^ n.val) :=
      mul_le_mul_of_nonpos_right (le_add_of_nonneg_right hmut) hnegative
    have hbirth : b * (n.val : ℝ) *
          (wfTruncatedDualWeight (wfTruncatedDualUp n) - (2 : ℝ) ^ n.val) ≤
        b * (n.val : ℝ) * (2 * (2 : ℝ) ^ n.val - (2 : ℝ) ^ n.val) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right hup _) (mul_nonneg hb hn0)
    have hkill : (n.val : ℝ) * d / 2 * (0 - (2 : ℝ) ^ n.val) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    have hscalar : b * (n.val : ℝ) - wfMomentRate n.val / 2 ≤ (b + 1 / 4) ^ 2 := by
      unfold wfMomentRate
      nlinarith [sq_nonneg ((n.val : ℝ) / 2 - (b + 1 / 4))]
    rw [hdown]
    change _ ≤ (b + 1 / 4) ^ 2 * (2 : ℝ) ^ n.val
    calc
      _ ≤ wfMomentRate n.val * ((2 : ℝ) ^ n.val / 2 - (2 : ℝ) ^ n.val) +
          b * (n.val : ℝ) * (2 * (2 : ℝ) ^ n.val - (2 : ℝ) ^ n.val) + 0 :=
        add_le_add (add_le_add hdownle hbirth) hkill
      _ = (b * (n.val : ℝ) - wfMomentRate n.val / 2) * (2 : ℝ) ^ n.val := by ring
      _ ≤ (b + 1 / 4) ^ 2 * (2 : ℝ) ^ n.val := mul_le_mul_of_nonneg_right hscalar hv0

noncomputable def wfTruncatedDualChain (b a d : ℝ)
    (hb : 0 ≤ b) (ha : 0 ≤ a) (hd : 0 ≤ d) (K : ℕ) :
    Rhone.MarkovChain.RateChain (wfTruncatedDualState K) where
  Q := wfTruncatedDualMatrix b a d K
  off_diag_nonneg := wfTruncatedDualMatrix_off_diag_nonneg hb ha hd K
  row_sum := wfTruncatedDualMatrix_row_sum b a d K

theorem wfTruncatedDualChain_top_entry_le (b a d : ℝ)
    (hb : 0 ≤ b) (ha : 0 ≤ a) (hd : 0 ≤ d) (K : ℕ)
    (n : Fin (K + 1)) {t : ℝ} (ht : 0 ≤ t) :
    (wfTruncatedDualChain b a d hb ha hd K).semigroup t
        (some n) (some ⟨K, Nat.lt_succ_self K⟩) ≤
      Real.exp ((b + 1 / 4) ^ 2 * t) * (2 : ℝ) ^ n.val / (2 : ℝ) ^ K := by
  have h := rateChain_semigroup_entry_le_of_weight
    (wfTruncatedDualChain b a d hb ha hd K) wfTruncatedDualWeight
    ((b + 1 / 4) ^ 2) (wfTruncatedDualWeight_nonneg K)
    (wfTruncatedDualMatrix_weight_le hb ha hd K) ht
    (some n) (some ⟨K, Nat.lt_succ_self K⟩)
    (by simp [wfTruncatedDualWeight])
  simpa only [wfTruncatedDualWeight] using h

def wfTruncatedDualMonomial (K : ℕ) (y : ℝ) :
    wfTruncatedDualState K → ℝ
  | none => 0
  | some n => y ^ n.val

theorem wfTruncatedDualMatrix_monomial (s theta1 theta2 : ℝ)
    (K : ℕ) (n : Fin (K + 1)) (y : ℝ) :
    ∑ j, wfTruncatedDualMatrix (-s) theta1 theta2 K (some n) j *
        wfTruncatedDualMonomial K y j =
      wfSelectionMutationGenerator s theta1 theta2
          (fun z => (X ^ n.val : ℝ[X]).eval z) y -
        if n.val = K then (-s) * (K : ℝ) * y ^ (K + 1) else 0 := by
  rw [wfTruncatedDualMatrix_apply, wfSelectionMutationGenerator_monomial]
  by_cases hn : n.val < K
  · have hnK : n.val ≠ K := ne_of_lt hn
    simp [wfTruncatedDualMonomial, wfTruncatedDualDown, wfTruncatedDualUp, hn, hnK, sub_eq_add_neg]
  · have hval : n.val = K := by omega
    simp [wfTruncatedDualMonomial, wfTruncatedDualDown, wfTruncatedDualUp, hval]
    ring

end Rhone.Diffusion
