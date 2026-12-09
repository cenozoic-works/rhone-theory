/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Diffusion.GeneratorLimit
public import Rhone.Diffusion.TwoLocus.DurrettFourGameteClock
public import Rhone.MarkovChain.WrightFisherGeneratorLimitMoments
public import Rhone.LinearAlgebra.Spectral.ExpNorm
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Interacting island and two-locus haploid Wright–Fisher scaling limits

Source: ewens2004, chs. 4–5; durrett2008, ch. 8; ethier_kurtz1986, chs. 4, 10; nagylaki1992, ch. 6.
-/

@[expose] public section

namespace Rhone.Diffusion

open Finset Filter Topology MvPolynomial Matrix
open scoped Matrix.Norms.Operator Nat

section MvPolyTaylor

/-- Source: ethier_kurtz1986, ch. 4. -/
def unitCube (ι : Type*) : Set (ι → ℝ) :=
  {x | ∀ i, 0 ≤ x i ∧ x i ≤ 1}

/-- Source: ethier_kurtz1986, ch. 4. -/
def mvPolyFunctions (ι : Type*) : Set ((ι → ℝ) → ℝ) :=
  Set.range (fun f : MvPolynomial ι ℝ => fun x => eval x f)

/-- Source: ethier_kurtz1986, ch. 4. -/
theorem mvPoly_eval_injective {ι : Type*} :
    Function.Injective (fun (f : MvPolynomial ι ℝ) (x : ι → ℝ) => eval x f) := by
  intro p q h
  exact MvPolynomial.funext (fun x => congrFun h x)

/-- Source: ethier_kurtz1986, ch. 4. -/
noncomputable def mvPolyCoeffNorm {ι : Type*} (f : MvPolynomial ι ℝ) : ℝ :=
  ∑ m ∈ f.support, |f.coeff m|

/-- Source: ethier_kurtz1986, ch. 4. -/
theorem mvPolyCoeffNorm_nonneg {ι : Type*} (f : MvPolynomial ι ℝ) : 0 ≤ mvPolyCoeffNorm f :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private theorem finset_prod_le_one {α : Type*} {s : Finset α} {f : α → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have ha0 := h0 a (mem_insert_self a s)
      have ha1 := h1 a (mem_insert_self a s)
      have hs0 : 0 ≤ ∏ i ∈ s, f i :=
        Finset.prod_nonneg fun i hi => h0 i (mem_insert_of_mem hi)
      have hs1 : ∏ i ∈ s, f i ≤ 1 :=
        ih (fun i hi => h0 i (mem_insert_of_mem hi)) (fun i hi => h1 i (mem_insert_of_mem hi))
      nlinarith

private theorem mul_le_one_of_Icc {a b : ℝ} (_ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) : a * b ≤ 1 := by
  exact (mul_le_mul ha1 hb1 hb0 zero_le_one).trans_eq (one_mul 1)

private theorem hasDerivAt_one_sub (s : ℝ) : HasDerivAt (fun u : ℝ => 1 - u) (-1) s := by
  simpa only [zero_sub] using (hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id' s)

private theorem pderiv_comm {ι : Type*} (f : MvPolynomial ι ℝ) (g h : ι) :
    pderiv g (pderiv h f) = pderiv h (pderiv g f) := by
  classical
  ext m
  simp only [MvPolynomial.coeff_pderiv, Finsupp.add_apply, Finsupp.single_apply]
  by_cases hgh : g = h
  · subst hgh; rfl
  · rw [ite_eq_right (Ne.symm hgh), ite_eq_right hgh, add_zero, add_zero, add_right_comm]
    ring

/-- Source: ethier_kurtz1986, ch. 4. -/
theorem abs_eval_le_mvPolyCoeffNorm {ι : Type*} [Finite ι] (f : MvPolynomial ι ℝ) {x : ι → ℝ}
    (hx : x ∈ unitCube ι) :
    |eval x f| ≤ mvPolyCoeffNorm f := by
  let := Fintype.ofFinite ι
  rw [eval_eq']
  calc |∑ m ∈ f.support, f.coeff m * ∏ i : ι, x i ^ m i|
      ≤ ∑ m ∈ f.support, |f.coeff m * ∏ i : ι, x i ^ m i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ f.support, |f.coeff m| := by
        refine Finset.sum_le_sum fun m _ => ?_
        rw [abs_mul]
        have hprod0 : 0 ≤ ∏ i : ι, x i ^ m i :=
          Finset.prod_nonneg fun i _ => pow_nonneg (hx i).1 _
        have hprod1 : ∏ i : ι, x i ^ m i ≤ 1 :=
          finset_prod_le_one (fun i _ => pow_nonneg (hx i).1 _)
            (fun i _ => pow_le_one₀ (hx i).1 (hx i).2)
        rw [abs_of_nonneg hprod0]
        exact mul_le_of_le_one_right (abs_nonneg _) hprod1

/-- Source: ethier_kurtz1986, ch. 4. -/
theorem mvPoly_hasDerivAt_line {ι : Type*} [Fintype ι] (f : MvPolynomial ι ℝ)
    (p h : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s => eval (fun i => p i + s * h i) f)
      (∑ i, h i * eval (fun j => p j + t * h j) (pderiv i f)) t := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a =>
      simp only [eval_C, pderiv_C, map_zero, mul_zero, sum_const_zero]
      exact hasDerivAt_const t a
  | add f₁ f₂ ih₁ ih₂ =>
      have hsum := ih₁.fun_add ih₂
      have heq : (fun s => eval (fun i => p i + s * h i) (f₁ + f₂)) =
          (fun s => eval (fun i => p i + s * h i) f₁ + eval (fun i => p i + s * h i) f₂) := by
        funext s; rw [map_add]
      rw [heq]
      convert hsum using 1
      simp only [map_add, mul_add, sum_add_distrib]
  | mul_X f k ih =>
      have hX : HasDerivAt (fun s => p k + s * h k) (h k) t := by
        have h1 : HasDerivAt (fun s : ℝ => s * h k) (1 * h k) t :=
          (hasDerivAt_id t).mul_const (h k)
        have h2 := (hasDerivAt_const t (p k)).fun_add h1
        simpa only [zero_add, one_mul] using h2
      have hmul := ih.fun_mul hX
      have heq : (fun s => eval (fun i => p i + s * h i) (f * X k)) =
          (fun s => eval (fun i => p i + s * h i) f * (p k + s * h k)) := by
        funext s; simp
      rw [heq]
      convert hmul using 1
      have hder : ∀ i : ι, eval (fun j => p j + t * h j) (pderiv i (f * X k)) =
          (if k = i then eval (fun j => p j + t * h j) f else 0) +
          (p k + t * h k) * eval (fun j => p j + t * h j) (pderiv i f) := by
        intro i
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, eval_X]
        by_cases hki : k = i
        · subst hki
          rw [ite_eq_left rfl, pderiv_X_self, map_one]
          ring
        · rw [ite_eq_right hki, pderiv_X_of_ne hki, map_zero]
          ring
      simp_rw [hder, mul_add, sum_add_distrib]
      have h1 : ∑ i : ι, h i * (if k = i then eval (fun j => p j + t * h j) f else 0) =
          eval (fun j => p j + t * h j) f * h k := by
        rw [Finset.sum_eq_single k]
        · simp [mul_comm]
        · intro i _ hik
          simp [hik.symm]
        · simp
      have h2 : ∑ i : ι, h i * ((p k + t * h k) *
          eval (fun j => p j + t * h j) (pderiv i f)) =
          (∑ i : ι, h i * eval (fun j => p j + t * h j) (pderiv i f)) * (p k + t * h k) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [h1, h2]
      ring

private theorem unitCube_convex {ι : Type*} {p y : ι → ℝ} (hp : p ∈ unitCube ι)
    (hy : y ∈ unitCube ι) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (fun i => p i + t * (y i - p i)) ∈ unitCube ι := by
  intro i
  dsimp only
  have h1 : p i + t * (y i - p i) = (1 - t) * p i + t * y i := by ring
  rw [h1]
  constructor
  · exact add_nonneg (mul_nonneg (by linarith) (hp i).1) (mul_nonneg ht0 (hy i).1)
  · nlinarith [(hp i).2, (hy i).2]

private theorem abs_mul_four_le (a b c d : ℝ) :
    |a * b * c * d| ≤ (a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4) / 4 := by
  have h1 : 2 * |a| * |b| ≤ a ^ 2 + b ^ 2 := by
    have : 0 ≤ (|a| - |b|) ^ 2 := sq_nonneg _
    nlinarith [sq_abs a, sq_abs b]
  have h2 : 2 * |c| * |d| ≤ c ^ 2 + d ^ 2 := by
    have : 0 ≤ (|c| - |d|) ^ 2 := sq_nonneg _
    nlinarith [sq_abs c, sq_abs d]
  have h3 : 4 * |a * b * c * d| ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
    have hcd : 0 ≤ 2 * |c| * |d| := by positivity
    have heq : 4 * |a * b * c * d| = (2 * |a| * |b|) * (2 * |c| * |d|) := by
      simp only [abs_mul]; ring
    rw [heq]
    exact mul_le_mul h1 h2 hcd (by positivity)
  have h4 : (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) ≤ a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4 := by
    nlinarith [sq_nonneg (a ^ 2 - c ^ 2), sq_nonneg (b ^ 2 - d ^ 2),
      sq_nonneg (a ^ 2 - d ^ 2), sq_nonneg (b ^ 2 - c ^ 2)]
  linarith

private theorem abs_mul_two_le (a b : ℝ) : |a * b| ≤ (a ^ 2 + b ^ 2) / 2 := by
  have : 0 ≤ (|a| - |b|) ^ 2 := sq_nonneg _
  rw [abs_mul]
  nlinarith [sq_abs a, sq_abs b]

/-- Source: ethier_kurtz1986, ch. 4. -/
theorem mvPoly_lipschitz_unitCube {ι : Type*} [Fintype ι] (f : MvPolynomial ι ℝ) :
    ∃ L ≥ 0, ∀ x ∈ unitCube ι, ∀ y ∈ unitCube ι,
      |eval y f - eval x f| ≤ L * ∑ i, |y i - x i| := by
  classical
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = ∑ i : ι, mvPolyCoeffNorm (pderiv i f) := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := hLdef ▸ Finset.sum_nonneg fun i _ => mvPolyCoeffNorm_nonneg _
  refine ⟨L, hL0, fun x hx y hy => ?_⟩
  let h : ι → ℝ := fun i => y i - x i
  let g : ℝ → ℝ := fun s => eval (fun i => x i + s * h i) f
  let g' : ℝ → ℝ := fun s => ∑ i, h i * eval (fun j => x j + s * h j) (pderiv i f)
  have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' s) s :=
    fun s _ => mvPoly_hasDerivAt_line f x h s
  have hcont : ContinuousOn g (Set.Icc 0 1) :=
    fun s hs => (hderiv s hs).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' zero_lt_one hcont
    (fun s hs => hderiv s ⟨hs.1.le, hs.2.le⟩)
  have hg1 : g 1 = eval y f := by simp only [g, h, one_mul, add_sub_cancel]
  have hg0 : g 0 = eval x f := by simp only [g, zero_mul, add_zero]
  rw [sub_zero, div_one, hg1, hg0] at hslope
  rw [← hslope]
  have hc_mem : (fun j => x j + c * h j) ∈ unitCube ι :=
    unitCube_convex hx hy hc.1.le hc.2.le
  calc |g' c| ≤ ∑ i, |h i * eval (fun j => x j + c * h j) (pderiv i f)| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, mvPolyCoeffNorm (pderiv i f) * |h i| := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (abs_eval_le_mvPolyCoeffNorm _ hc_mem) (abs_nonneg _)
    _ ≤ ∑ i, L * |h i| := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        rw [hLdef]
        exact Finset.single_le_sum (f := fun j => mvPolyCoeffNorm (pderiv j f))
          (fun j _ => mvPolyCoeffNorm_nonneg _) (mem_univ i)
    _ = L * ∑ i, |y i - x i| := by rw [← mul_sum]

/-- Source: ethier_kurtz1986, ch. 4. -/
theorem mvPoly_taylor1_unitCube {ι : Type*} [Fintype ι] (f : MvPolynomial ι ℝ) :
    ∃ C ≥ 0, ∀ p ∈ unitCube ι, ∀ y ∈ unitCube ι,
      |eval y f - eval p f - ∑ i, (y i - p i) * eval p (pderiv i f)| ≤
        C * ∑ i, (y i - p i) ^ 2 := by
  classical
  let w2 : ι → ι → ℝ := fun i j => mvPolyCoeffNorm (pderiv j (pderiv i f))
  have hw2 : ∀ i j, 0 ≤ w2 i j := fun i j => mvPolyCoeffNorm_nonneg _
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = ∑ i : ι, ∑ j : ι, w2 i j := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := hBdef ▸ Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hw2 i j
  have hBge : ∀ i j, w2 i j ≤ B := by
    intro i j
    rw [hBdef]
    exact (Finset.single_le_sum (f := fun j' => w2 i j') (fun j' _ => hw2 i j') (mem_univ j)).trans
      (Finset.single_le_sum (f := fun i' => ∑ j', w2 i' j')
        (fun i' _ => Finset.sum_nonneg fun j' _ => hw2 i' j') (mem_univ i))
  refine ⟨B * (Fintype.card ι : ℝ), by positivity, fun p hp y hy => ?_⟩
  let h : ι → ℝ := fun i => y i - p i
  let z : ℝ → ι → ℝ := fun s i => p i + s * h i
  let g : ℝ → ℝ := fun s => eval (z s) f
  let g1 : ℝ → ℝ := fun s => ∑ i, h i * eval (z s) (pderiv i f)
  let g2 : ℝ → ℝ := fun s => ∑ i, ∑ j, h i * h j * eval (z s) (pderiv j (pderiv i f))
  have hg1 : ∀ s, HasDerivAt g (g1 s) s := fun s => mvPoly_hasDerivAt_line f p h s
  have hg2 : ∀ s, HasDerivAt g1 (g2 s) s := by
    intro s
    have hsum : HasDerivAt (fun u => ∑ i, h i * eval (z u) (pderiv i f))
        (∑ i, h i * ∑ j, h j * eval (z s) (pderiv j (pderiv i f))) s :=
      HasDerivAt.fun_sum fun i _ =>
        (mvPoly_hasDerivAt_line (pderiv i f) p h s).const_mul (h i)
    convert hsum using 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  let F : ℝ → ℝ := fun s => g s + (1 - s) * g1 s
  have hF : ∀ s, HasDerivAt F ((1 - s) * g2 s) s := by
    intro s
    have h1 := (hasDerivAt_one_sub s).fun_mul (hg2 s)
    convert (hg1 s).fun_add h1 using 1
    ring
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F (fun s => (1 - s) * g2 s) zero_lt_one
    (fun s _ => (hF s).continuousAt.continuousWithinAt) (fun s _ => hF s)
  have hF1 : F 1 = eval y f := by
    simp only [F, g, z, h, sub_self, zero_mul, add_zero, one_mul, add_sub_cancel]
  have hF0 : F 0 = eval p f + ∑ i, h i * eval p (pderiv i f) := by
    simp only [F, g, g1, z, sub_zero, one_mul, zero_mul, add_zero]
  rw [sub_zero, div_one, hF1, hF0] at hslope
  have hrem : eval y f - eval p f - ∑ i, h i * eval p (pderiv i f) = (1 - c) * g2 c := by
    linarith
  rw [hrem, abs_mul, abs_of_nonneg (by linarith [hc.2])]
  have hc_mem : z c ∈ unitCube ι := unitCube_convex hp hy hc.1.le hc.2.le
  have hg2_le : |g2 c| ≤ B * (Fintype.card ι : ℝ) * ∑ i, h i ^ 2 := by
    calc |g2 c| ≤ ∑ i, |∑ j, h i * h j * eval (z c) (pderiv j (pderiv i f))| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, |h i * h j * eval (z c) (pderiv j (pderiv i f))| :=
          Finset.sum_le_sum fun i _ => abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, B * ((h i ^ 2 + h j ^ 2) / 2) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]
          have hbe : |eval (z c) (pderiv j (pderiv i f))| ≤ B :=
            (abs_eval_le_mvPolyCoeffNorm _ hc_mem).trans (hBge i j)
          calc |h i * h j| * |eval (z c) (pderiv j (pderiv i f))|
              ≤ ((h i ^ 2 + h j ^ 2) / 2) * B :=
                mul_le_mul (abs_mul_two_le (h i) (h j)) hbe (abs_nonneg _) (by positivity)
            _ = B * ((h i ^ 2 + h j ^ 2) / 2) := mul_comm _ _
      _ = B * (Fintype.card ι : ℝ) * ∑ i, h i ^ 2 := by
          simp only [← mul_sum]
          have hsym : ∑ i : ι, ∑ j : ι, (h i ^ 2 + h j ^ 2) / 2 =
              (Fintype.card ι : ℝ) * ∑ i, h i ^ 2 := by
            simp only [add_div, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum,
              ← sum_div]
            ring
          rw [hsym]
          ring
  calc (1 - c) * |g2 c| ≤ 1 * |g2 c| :=
        mul_le_mul_of_nonneg_right (by linarith [hc.1]) (abs_nonneg _)
    _ = |g2 c| := one_mul _
    _ ≤ B * (Fintype.card ι : ℝ) * ∑ i, h i ^ 2 := hg2_le

/-- Source: ethier_kurtz1986, ch. 4. -/
theorem mvPoly_taylor3_unitCube {ι : Type*} [Fintype ι] (f : MvPolynomial ι ℝ) :
    ∃ C ≥ 0, ∀ p ∈ unitCube ι, ∀ y ∈ unitCube ι,
      |eval y f - eval p f -
        ∑ i, (y i - p i) * eval p (pderiv i f) -
        (1 / 2) * ∑ i, ∑ j, (y i - p i) * (y j - p j) * eval p (pderiv j (pderiv i f)) -
        (1 / 6) * ∑ i, ∑ j, ∑ k, (y i - p i) * (y j - p j) * (y k - p k) *
          eval p (pderiv k (pderiv j (pderiv i f)))| ≤
        C * ∑ i, (y i - p i) ^ 4 := by
  classical
  let w4 : ι → ι → ι → ι → ℝ := fun i j k l =>
    mvPolyCoeffNorm (pderiv l (pderiv k (pderiv j (pderiv i f))))
  have hw4 : ∀ i j k l, 0 ≤ w4 i j k l := fun _ _ _ _ => mvPolyCoeffNorm_nonneg _
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, w4 i j k l := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := hBdef ▸
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => hw4 i j k l
  have hBge : ∀ i j k l, w4 i j k l ≤ B := by
    intro i j k l
    rw [hBdef]
    refine (Finset.single_le_sum (f := fun l' => w4 i j k l')
      (fun l' _ => hw4 i j k l') (mem_univ l)).trans ?_
    refine (Finset.single_le_sum (f := fun k' => ∑ l', w4 i j k' l')
      (fun k' _ => Finset.sum_nonneg fun l' _ => hw4 i j k' l') (mem_univ k)).trans ?_
    refine (Finset.single_le_sum (f := fun j' => ∑ k', ∑ l', w4 i j' k' l')
      (fun j' _ => Finset.sum_nonneg fun k' _ => Finset.sum_nonneg fun l' _ => hw4 i j' k' l')
      (mem_univ j)).trans ?_
    exact Finset.single_le_sum (f := fun i' => ∑ j', ∑ k', ∑ l', w4 i' j' k' l')
      (fun i' _ => Finset.sum_nonneg fun j' _ => Finset.sum_nonneg fun k' _ =>
        Finset.sum_nonneg fun l' _ => hw4 i' j' k' l') (mem_univ i)
  refine ⟨B * (Fintype.card ι : ℝ) ^ 3, by positivity, fun p hp y hy => ?_⟩
  let h : ι → ℝ := fun i => y i - p i
  let z : ℝ → ι → ℝ := fun s i => p i + s * h i
  let g : ℝ → ℝ := fun s => eval (z s) f
  let g1 : ℝ → ℝ := fun s => ∑ i, h i * eval (z s) (pderiv i f)
  let g2 : ℝ → ℝ := fun s => ∑ i, ∑ j, h i * h j * eval (z s) (pderiv j (pderiv i f))
  let g3 : ℝ → ℝ := fun s => ∑ i, ∑ j, ∑ k,
    h i * h j * h k * eval (z s) (pderiv k (pderiv j (pderiv i f)))
  let g4 : ℝ → ℝ := fun s => ∑ i, ∑ j, ∑ k, ∑ l,
    h i * h j * h k * h l * eval (z s) (pderiv l (pderiv k (pderiv j (pderiv i f))))
  have hg1 : ∀ s, HasDerivAt g (g1 s) s := fun s => mvPoly_hasDerivAt_line f p h s
  have hg2 : ∀ s, HasDerivAt g1 (g2 s) s := by
    intro s
    have hs : HasDerivAt (fun u => ∑ i, h i * eval (z u) (pderiv i f))
        (∑ i, h i * ∑ j, h j * eval (z s) (pderiv j (pderiv i f))) s :=
      HasDerivAt.fun_sum fun i _ =>
        (mvPoly_hasDerivAt_line (pderiv i f) p h s).const_mul (h i)
    convert hs using 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hg3 : ∀ s, HasDerivAt g2 (g3 s) s := by
    intro s
    have hs : HasDerivAt (fun u => ∑ i, ∑ j, h i * h j * eval (z u) (pderiv j (pderiv i f)))
        (∑ i, ∑ j, h i * h j *
          ∑ k, h k * eval (z s) (pderiv k (pderiv j (pderiv i f)))) s :=
      HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
        (mvPoly_hasDerivAt_line (pderiv j (pderiv i f)) p h s).const_mul (h i * h j)
    convert hs using 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hg4 : ∀ s, HasDerivAt g3 (g4 s) s := by
    intro s
    have hs : HasDerivAt
        (fun u => ∑ i, ∑ j, ∑ k,
          h i * h j * h k * eval (z u) (pderiv k (pderiv j (pderiv i f))))
        (∑ i, ∑ j, ∑ k, h i * h j * h k *
          ∑ l, h l * eval (z s) (pderiv l (pderiv k (pderiv j (pderiv i f))))) s :=
      HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => HasDerivAt.fun_sum fun k _ =>
        (mvPoly_hasDerivAt_line (pderiv k (pderiv j (pderiv i f))) p h s).const_mul
          (h i * h j * h k)
    convert hs using 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    rw [mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  let F : ℝ → ℝ := fun s =>
    g s + (1 - s) * g1 s + (1 - s) ^ 2 / 2 * g2 s + (1 - s) ^ 3 / 6 * g3 s
  have hF : ∀ s, HasDerivAt F ((1 - s) ^ 3 / 6 * g4 s) s := by
    intro s
    have hlin := hasDerivAt_one_sub s
    have ht1 : HasDerivAt (fun u => (1 - u) * g1 u) ((-1) * g1 s + (1 - s) * g2 s) s :=
      hlin.fun_mul (hg2 s)
    have hsq : HasDerivAt (fun u : ℝ => (1 - u) ^ 2 / 2) (-(1 - s)) s := by
      have := (hlin.fun_pow 2).div_const (2 : ℝ)
      convert this using 1; ring
    have ht2 : HasDerivAt (fun u => (1 - u) ^ 2 / 2 * g2 u)
        (-(1 - s) * g2 s + (1 - s) ^ 2 / 2 * g3 s) s := hsq.fun_mul (hg3 s)
    have hcu : HasDerivAt (fun u : ℝ => (1 - u) ^ 3 / 6) (-((1 - s) ^ 2 / 2)) s := by
      have := (hlin.fun_pow 3).div_const (6 : ℝ)
      convert this using 1; ring
    have ht3 : HasDerivAt (fun u => (1 - u) ^ 3 / 6 * g3 u)
        (-((1 - s) ^ 2 / 2) * g3 s + (1 - s) ^ 3 / 6 * g4 s) s := hcu.fun_mul (hg4 s)
    convert (((hg1 s).fun_add ht1).fun_add ht2).fun_add ht3 using 1
    ring
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F (fun s => (1 - s) ^ 3 / 6 * g4 s)
    zero_lt_one (fun s _ => (hF s).continuousAt.continuousWithinAt) (fun s _ => hF s)
  have hF1 : F 1 = eval y f := by
    simp only [F, g, z, h, sub_self, zero_mul, add_zero, one_mul, add_sub_cancel]
    norm_num
  have hF0 : F 0 = eval p f + g1 0 + (1 / 2) * g2 0 + (1 / 6) * g3 0 := by
    simp only [F, g, z, sub_zero, zero_mul, add_zero]
    ring
  rw [sub_zero, div_one, hF1, hF0] at hslope
  have hrem : eval y f - eval p f -
      ∑ i, h i * eval p (pderiv i f) -
      (1 / 2) * ∑ i, ∑ j, h i * h j * eval p (pderiv j (pderiv i f)) -
      (1 / 6) * ∑ i, ∑ j, ∑ k, h i * h j * h k *
        eval p (pderiv k (pderiv j (pderiv i f))) =
      (1 - c) ^ 3 / 6 * g4 c := by
    have hg10 : g1 0 = ∑ i, h i * eval p (pderiv i f) := by
      simp only [g1, z, zero_mul, add_zero]
    have hg20 : g2 0 = ∑ i, ∑ j, h i * h j * eval p (pderiv j (pderiv i f)) := by
      simp only [g2, z, zero_mul, add_zero]
    have hg30 : g3 0 = ∑ i, ∑ j, ∑ k, h i * h j * h k *
        eval p (pderiv k (pderiv j (pderiv i f))) := by
      simp only [g3, z, zero_mul, add_zero]
    linarith
  rw [hrem, abs_mul]
  have hc0 : 0 ≤ 1 - c := by linarith [hc.2]
  have hc1 : 1 - c ≤ 1 := by linarith [hc.1]
  have hfac : |(1 - c) ^ 3 / 6| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    have hpow : (1 - c) ^ 3 ≤ 1 := pow_le_one₀ hc0 hc1
    linarith
  have hc_mem : z c ∈ unitCube ι := unitCube_convex hp hy hc.1.le hc.2.le
  have hg4_le : |g4 c| ≤ B * (Fintype.card ι : ℝ) ^ 3 * ∑ i, h i ^ 4 := by
    calc |g4 c|
        ≤ ∑ i, ∑ j, ∑ k, ∑ l,
            |h i * h j * h k * h l *
              eval (z c) (pderiv l (pderiv k (pderiv j (pderiv i f))))| := by
          refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          exact (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ =>
            abs_sum_le_sum_abs _ _)
      _ ≤ ∑ i, ∑ j, ∑ k, ∑ l,
            B * ((h i ^ 4 + h j ^ 4 + h k ^ 4 + h l ^ 4) / 4) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_
          rw [abs_mul]
          have hbe : |eval (z c) (pderiv l (pderiv k (pderiv j (pderiv i f))))| ≤ B :=
            (abs_eval_le_mvPolyCoeffNorm _ hc_mem).trans (hBge i j k l)
          calc |h i * h j * h k * h l| *
                |eval (z c) (pderiv l (pderiv k (pderiv j (pderiv i f))))|
              ≤ ((h i ^ 4 + h j ^ 4 + h k ^ 4 + h l ^ 4) / 4) * B :=
                mul_le_mul (abs_mul_four_le (h i) (h j) (h k) (h l)) hbe
                  (abs_nonneg _) (by positivity)
            _ = B * ((h i ^ 4 + h j ^ 4 + h k ^ 4 + h l ^ 4) / 4) := mul_comm _ _
      _ = B * (Fintype.card ι : ℝ) ^ 3 * ∑ i, h i ^ 4 := by
          simp only [← mul_sum]
          have hsym : ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
              (h i ^ 4 + h j ^ 4 + h k ^ 4 + h l ^ 4) / 4 =
              (Fintype.card ι : ℝ) ^ 3 * ∑ i, h i ^ 4 := by
            let S : ℝ := ∑ i : ι, h i ^ 4
            let n : ℝ := (Fintype.card ι : ℝ)
            have hs1 : ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, h i ^ 4 = n ^ 3 * S := by
              simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum, n, S]; ring
            have hs2 : ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, h j ^ 4 = n ^ 3 * S := by
              simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum, n, S]; ring
            have hs3 : ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, h k ^ 4 = n ^ 3 * S := by
              simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum, n, S]; ring
            have hs4 : ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, h l ^ 4 = n ^ 3 * S := by
              simp only [sum_const, card_univ, nsmul_eq_mul, n, S]; ring
            simp only [add_div, sum_add_distrib, ← sum_div, hs1, hs2, hs3, hs4]
            ring
          rw [hsym]
          ring
  calc |(1 - c) ^ 3 / 6| * |g4 c| ≤ 1 * |g4 c| :=
        mul_le_mul_of_nonneg_right hfac (abs_nonneg _)
    _ = |g4 c| := one_mul _
    _ ≤ B * (Fintype.card ι : ℝ) ^ 3 * ∑ i, h i ^ 4 := hg4_le

end MvPolyTaylor

section MartingaleTelescoping

private theorem finChain_expect_sum {S α : Type*} [Fintype S] (C : MarkovChain.FinChain S)
    (s : Finset α) (F : α → S → ℝ) (k : S) :
    C.expect (fun k' => ∑ a ∈ s, F a k') k = ∑ a ∈ s, C.expect (F a) k := by
  simp only [MarkovChain.FinChain.expect_apply, Finset.mul_sum]
  exact Finset.sum_comm

private theorem finChain_expect_const_mul {S : Type*} [Fintype S] (C : MarkovChain.FinChain S)
    (c : ℝ) (f : S → ℝ) (k : S) :
    C.expect (fun k' => c * f k') k = c * C.expect f k := by
  simp only [MarkovChain.FinChain.expect_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k' _ => by ring

/-- Source: ethier_kurtz1986, ch. 4. -/
theorem finChain_expectN_telescope {S : Type*} [Fintype S] [DecidableEq S]
    (C : MarkovChain.FinChain S) (m : ℕ) (g : S → ℝ) (k : S) :
    C.expectN m g k - g k = ∑ r ∈ Finset.range m, C.expectN r (C.expect g - g) k := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, ← ih]
      have h1 : C.expectN (m + 1) g k - C.expectN m g k =
          C.expectN m (C.expect g - g) k := by
        rw [C.expectN_succ', C.expectN_sub_fun, Pi.sub_apply]
      linarith

/-- Source: ethier_kurtz1986, ch. 4. -/
theorem finChain_martingale_problem_error_le {S T : Type*} [Fintype S] [DecidableEq S]
    (C : MarkovChain.FinChain S) {τ : ℝ} (hτ : 0 < τ) (σ : S → T)
    (f Lf : T → ℝ) {ε : ℝ}
    (herr : ∀ x : S, |τ * (C.expect (f ∘ σ) x - f (σ x)) - Lf (σ x)| ≤ ε)
    (m : ℕ) (k : S) :
    |C.expectN m (f ∘ σ) k - f (σ k) -
      (1 / τ) * ∑ r ∈ Finset.range m, C.expectN r (Lf ∘ σ) k| ≤
      (m : ℝ) / τ * ε := by
  have hτ0 : τ ≠ 0 := hτ.ne'
  let err : S → ℝ := fun x => τ * (C.expect (f ∘ σ) x - f (σ x)) - Lf (σ x)
  have hdiff : ∀ r, C.expectN r (C.expect (f ∘ σ) - f ∘ σ) k -
      (1 / τ) * C.expectN r (Lf ∘ σ) k = (1 / τ) * C.expectN r err k := by
    intro r
    have hfun : (C.expect (f ∘ σ) - f ∘ σ) - (1 / τ) • (Lf ∘ σ) = (1 / τ) • err := by
      funext x
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, err]
      field_simp
    have hlin := congrFun (congrArg (C.expectN r) hfun) k
    rw [C.expectN_sub_fun, C.expectN_smul, C.expectN_smul] at hlin
    simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using hlin
  have htel : C.expectN m (f ∘ σ) k - f (σ k) -
      (1 / τ) * ∑ r ∈ Finset.range m, C.expectN r (Lf ∘ σ) k =
      (1 / τ) * ∑ r ∈ Finset.range m, C.expectN r err k := by
    have hfk : f (σ k) = (f ∘ σ) k := rfl
    rw [hfk, finChain_expectN_telescope C m (f ∘ σ) k, mul_sum, mul_sum, ← sum_sub_distrib]
    exact Finset.sum_congr rfl fun r _ => hdiff r
  rw [htel, abs_mul, abs_of_nonneg (by positivity)]
  calc (1 / τ) * |∑ r ∈ Finset.range m, C.expectN r err k|
      ≤ (1 / τ) * ∑ r ∈ Finset.range m, |C.expectN r err k| :=
        mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (1 / τ) * ∑ _r ∈ Finset.range m, ε :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun r _ => C.abs_expectN_le r herr k) (by positivity)
    _ = (m : ℝ) / τ * ε := by
        simp only [sum_const, card_range, nsmul_eq_mul]
        ring

end MartingaleTelescoping

section InteractingIsland

/-- Source: nagylaki1992, ch. 6; ewens2004, ch. 5. -/
abbrev IslandState (d : ℕ) (ν : Fin d → ℕ) (N : ℕ) :=
  ∀ i : Fin d, Fin (ν i * N + 1)

/-- Source: nagylaki1992, ch. 6; ewens2004, ch. 5. -/
noncomputable def islandGrid {d : ℕ} {ν : Fin d → ℕ} {N : ℕ}
    (k : IslandState d ν N) : Fin d → ℝ :=
  fun i => ((k i : ℕ) : ℝ) / ((ν i * N : ℕ) : ℝ)

/-- Source: nagylaki1992, ch. 6. -/
theorem islandGrid_mem_unitCube {d : ℕ} {ν : Fin d → ℕ} (hν : ∀ i, 0 < ν i)
    {N : ℕ} (hN : 1 ≤ N) (k : IslandState d ν N) :
    islandGrid k ∈ unitCube (Fin d) := by
  intro i
  have hpos : 1 ≤ ν i * N := Nat.mul_le_mul (hν i) hN
  exact MarkovChain.freq_mem_Icc hpos (k i)

/-- Source: nagylaki1992, ch. 6. -/
noncomputable def demeMean {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  (∑ j : Fin d, x j) / (d : ℝ)

/-- Source: nagylaki1992, ch. 6. -/
theorem demeMean_mem_Icc {d : ℕ} (hd : 0 < d) {x : Fin d → ℝ} (hx : x ∈ unitCube (Fin d)) :
    0 ≤ demeMean x ∧ demeMean x ≤ 1 := by
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun j _ => (hx j).1) hdpos.le
  · rw [demeMean, div_le_one hdpos]
    calc ∑ j : Fin d, x j ≤ ∑ _j : Fin d, (1 : ℝ) := Finset.sum_le_sum fun j _ => (hx j).2
      _ = d := by simp

/-- Source: nagylaki1992, ch. 6; ewens2004, ch. 5. -/
noncomputable def islandDrift {d : ℕ} (M θ₁ θ₂ : ℝ) (x : Fin d → ℝ) (i : Fin d) : ℝ :=
  M * (demeMean x - x i) + (θ₁ / 2) * (1 - x i) - (θ₂ / 2) * x i

/-- Source: nagylaki1992, ch. 6; ewens2004, ch. 5. -/
noncomputable def islandRawProb {d : ℕ} (M θ₁ θ₂ : ℝ) (N : ℕ)
    (x : Fin d → ℝ) (i : Fin d) : ℝ :=
  (1 - M / (N : ℝ)) *
      ((1 - θ₂ / (2 * (N : ℝ))) * x i + (θ₁ / (2 * (N : ℝ))) * (1 - x i)) +
    (M / (N : ℝ)) *
      ((1 - θ₂ / (2 * (N : ℝ))) * demeMean x + (θ₁ / (2 * (N : ℝ))) * (1 - demeMean x))

/-- Source: nagylaki1992, ch. 6; ewens2004, ch. 5. -/
noncomputable def islandProb {d : ℕ} (M θ₁ θ₂ : ℝ) (N : ℕ)
    (x : Fin d → ℝ) (i : Fin d) : ℝ :=
  min 1 (max 0 (islandRawProb M θ₁ θ₂ N x i))

/-- Source: nagylaki1992, ch. 6. -/
theorem islandProb_mem_Icc {d : ℕ} (M θ₁ θ₂ : ℝ) (N : ℕ) (x : Fin d → ℝ) (i : Fin d) :
    0 ≤ islandProb M θ₁ θ₂ N x i ∧ islandProb M θ₁ θ₂ N x i ≤ 1 := by
  exact ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

/-- Source: nagylaki1992, ch. 6. -/
theorem islandRawProb_mem_Icc {d : ℕ} (hd : 0 < d) {M θ₁ θ₂ : ℝ}
    (hM : 0 ≤ M) (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 ≤ θ₂) {N : ℕ}
    (hN1 : 1 ≤ N) (hNM : M ≤ (N : ℝ)) (hN1' : θ₁ ≤ 2 * (N : ℝ)) (hN2' : θ₂ ≤ 2 * (N : ℝ))
    {x : Fin d → ℝ} (hx : x ∈ unitCube (Fin d)) (i : Fin d) :
    0 ≤ islandRawProb M θ₁ θ₂ N x i ∧ islandRawProb M θ₁ θ₂ N x i ≤ 1 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hm0 : 0 ≤ M / (N : ℝ) := div_nonneg hM hNpos.le
  have hm1 : M / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr hNM
  have hu10 : 0 ≤ θ₁ / (2 * (N : ℝ)) := div_nonneg hθ₁ (by positivity)
  have hu11 : θ₁ / (2 * (N : ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr hN1'
  have hu20 : 0 ≤ θ₂ / (2 * (N : ℝ)) := div_nonneg hθ₂ (by positivity)
  have hu21 : θ₂ / (2 * (N : ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr hN2'
  have hmut : ∀ y : ℝ, 0 ≤ y → y ≤ 1 →
      0 ≤ (1 - θ₂ / (2 * (N : ℝ))) * y + (θ₁ / (2 * (N : ℝ))) * (1 - y) ∧
      (1 - θ₂ / (2 * (N : ℝ))) * y + (θ₁ / (2 * (N : ℝ))) * (1 - y) ≤ 1 := by
    intro y hy0 hy1
    constructor
    · exact add_nonneg (mul_nonneg (by linarith) hy0) (mul_nonneg hu10 (by linarith))
    · nlinarith
  have hxi := hmut (x i) (hx i).1 (hx i).2
  have hxb := demeMean_mem_Icc hd hx
  have hxm := hmut (demeMean x) hxb.1 hxb.2
  dsimp only [islandRawProb]
  constructor
  · exact add_nonneg (mul_nonneg (by linarith) hxi.1) (mul_nonneg hm0 hxm.1)
  · nlinarith

/-- Source: nagylaki1992, ch. 6. -/
theorem islandProb_eq_raw {d : ℕ} (hd : 0 < d) {M θ₁ θ₂ : ℝ}
    (hM : 0 ≤ M) (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 ≤ θ₂) {N : ℕ}
    (hN1 : 1 ≤ N) (hNM : M ≤ (N : ℝ)) (hN1' : θ₁ ≤ 2 * (N : ℝ)) (hN2' : θ₂ ≤ 2 * (N : ℝ))
    {x : Fin d → ℝ} (hx : x ∈ unitCube (Fin d)) (i : Fin d) :
    islandProb M θ₁ θ₂ N x i = islandRawProb M θ₁ θ₂ N x i := by
  have h := islandRawProb_mem_Icc hd hM hθ₁ hθ₂ hN1 hNM hN1' hN2' hx i
  simp [islandProb, max_eq_right h.1, min_eq_right h.2]

/-- Source: nagylaki1992, ch. 6. -/
theorem islandRawProb_sub_eq {d : ℕ} (M θ₁ θ₂ : ℝ) {N : ℕ} (hN : 1 ≤ N)
    (x : Fin d → ℝ) (i : Fin d) :
    islandRawProb M θ₁ θ₂ N x i - x i =
      islandDrift M θ₁ θ₂ x i / (N : ℝ) -
        (M * (θ₁ + θ₂) * (demeMean x - x i)) / (2 * (N : ℝ) ^ 2) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only [islandRawProb, islandDrift]
  field_simp
  ring

/-- Source: nagylaki1992, ch. 6; ewens2004, ch. 5. -/
noncomputable def islandWFTrans {d : ℕ} (M θ₁ θ₂ : ℝ) (ν : Fin d → ℕ) (N : ℕ)
    (k k' : IslandState d ν N) : ℝ :=
  ∏ i : Fin d, MarkovChain.binomRow (ν i * N) (islandProb M θ₁ θ₂ N (islandGrid k) i) (k' i)

/-- Source: nagylaki1992, ch. 6; ewens2004, ch. 5. -/
theorem islandWFTrans_nonneg {d : ℕ} (M θ₁ θ₂ : ℝ) (ν : Fin d → ℕ) (N : ℕ)
    (k k' : IslandState d ν N) :
    0 ≤ islandWFTrans M θ₁ θ₂ ν N k k' :=
  Finset.prod_nonneg fun i _ =>
    MarkovChain.binomRow_nonneg (islandProb_mem_Icc M θ₁ θ₂ N _ i).1
      (islandProb_mem_Icc M θ₁ θ₂ N _ i).2 (k' i)

/-- Source: nagylaki1992, ch. 6; ewens2004, ch. 5. -/
theorem islandWFTrans_row_sum {d : ℕ} (M θ₁ θ₂ : ℝ) (ν : Fin d → ℕ) (N : ℕ)
    (k : IslandState d ν N) :
    ∑ k' : IslandState d ν N, islandWFTrans M θ₁ θ₂ ν N k k' = 1 := by
  dsimp only [islandWFTrans]
  have hps := (Fintype.prod_sum (fun (i : Fin d) (j : Fin (ν i * N + 1)) =>
    MarkovChain.binomRow (ν i * N) (islandProb M θ₁ θ₂ N (islandGrid k) i) j)).symm
  rw [hps]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [Fin.sum_univ_eq_sum_range (fun j =>
    MarkovChain.binomRow (ν i * N) (islandProb M θ₁ θ₂ N (islandGrid k) i) j)]
  exact MarkovChain.sum_binomRow _ _

/-- Source: nagylaki1992, ch. 6; ewens2004, ch. 5. -/
noncomputable def islandWFChain {d : ℕ} (M θ₁ θ₂ : ℝ) (ν : Fin d → ℕ) (N : ℕ) :
    MarkovChain.FinChain (IslandState d ν N) where
  P := islandWFTrans M θ₁ θ₂ ν N
  nonneg := islandWFTrans_nonneg M θ₁ θ₂ ν N
  row_sum := islandWFTrans_row_sum M θ₁ θ₂ ν N

private theorem islandWF_expect_prod {d : ℕ} (M θ₁ θ₂ : ℝ) (ν : Fin d → ℕ) (N : ℕ)
    (k : IslandState d ν N) (g : ∀ i : Fin d, Fin (ν i * N + 1) → ℝ) :
    (islandWFChain M θ₁ θ₂ ν N).expect (fun k' => ∏ i : Fin d, g i (k' i)) k =
      ∏ i : Fin d, ∑ j : Fin (ν i * N + 1),
        MarkovChain.binomRow (ν i * N) (islandProb M θ₁ θ₂ N (islandGrid k) i) j * g i j := by
  simp only [MarkovChain.FinChain.expect_apply, islandWFChain, islandWFTrans,
    ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun (i : Fin d) (j : Fin (ν i * N + 1)) =>
    MarkovChain.binomRow (ν i * N) (islandProb M θ₁ θ₂ N (islandGrid k) i) j * g i j)).symm

private theorem binomRow_freq_sum_zero {n : ℕ} (hn : 1 ≤ n) (p : ℝ) :
    ∑ j : Fin (n + 1), MarkovChain.binomRow n p j * (((j : ℕ) : ℝ) / (n : ℝ) - p) = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => MarkovChain.binomRow n p j * ((j : ℝ) / n - p))]
  have h := MarkovChain.sum_binomRow_freq_sub_pow hn p 1
  simpa only [pow_one, MarkovChain.sum_binomRow_central, zero_div] using h

private theorem binomRow_freq_sum_sq {n : ℕ} (hn : 1 ≤ n) (p : ℝ) :
    ∑ j : Fin (n + 1), MarkovChain.binomRow n p j * (((j : ℕ) : ℝ) / (n : ℝ) - p) ^ 2 =
      p * (1 - p) / (n : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Fin.sum_univ_eq_sum_range (fun j => MarkovChain.binomRow n p j * ((j : ℝ) / n - p) ^ 2)]
  rw [MarkovChain.sum_binomRow_freq_sub_pow hn, MarkovChain.sum_binomRow_central_sq]
  field_simp

private theorem binomRow_freq_sum_cube {n : ℕ} (hn : 1 ≤ n) (p : ℝ) :
    ∑ j : Fin (n + 1), MarkovChain.binomRow n p j * (((j : ℕ) : ℝ) / (n : ℝ) - p) ^ 3 =
      p * (1 - p) * (1 - 2 * p) / (n : ℝ) ^ 2 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Fin.sum_univ_eq_sum_range (fun j => MarkovChain.binomRow n p j * ((j : ℝ) / n - p) ^ 3)]
  rw [MarkovChain.sum_binomRow_freq_sub_pow hn, MarkovChain.sum_binomRow_central_cube]
  field_simp

private theorem binomRow_freq_sum_pow_four_le {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ j : Fin (n + 1), MarkovChain.binomRow n p j * (((j : ℕ) : ℝ) / (n : ℝ) - p) ^ 4 ≤
      3 / (16 * (n : ℝ) ^ 2) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => MarkovChain.binomRow n p j * ((j : ℝ) / n - p) ^ 4)]
  exact MarkovChain.sum_binomRow_freq_sub_pow_four_le hn hp0 hp1

private theorem islandWF_expect_single {d : ℕ} (M θ₁ θ₂ : ℝ) {ν : Fin d → ℕ}
    (N : ℕ) (k : IslandState d ν N) (i₀ : Fin d) (psi : Fin (ν i₀ * N + 1) → ℝ) :
    (islandWFChain M θ₁ θ₂ ν N).expect (fun k' => psi (k' i₀)) k =
      ∑ j : Fin (ν i₀ * N + 1),
        MarkovChain.binomRow (ν i₀ * N) (islandProb M θ₁ θ₂ N (islandGrid k) i₀) j * psi j := by
  let g : ∀ i : Fin d, Fin (ν i * N + 1) → ℝ := fun i j =>
    if h : i = i₀ then psi (cast (congrArg (fun r => Fin (ν r * N + 1)) h) j) else 1
  have hprod : ∀ k' : IslandState d ν N, (∏ i : Fin d, g i (k' i)) = psi (k' i₀) := by
    intro k'
    rw [Finset.prod_eq_single i₀]
    · simp [g]
    · intro i _ hi; simp [g, hi]
    · simp
  have heq : (fun k' : IslandState d ν N => psi (k' i₀)) =
      (fun k' : IslandState d ν N => ∏ i : Fin d, g i (k' i)) :=
    funext fun k' => (hprod k').symm
  rw [heq, islandWF_expect_prod, Finset.prod_eq_single i₀]
  · simp [g]
  · intro i _ hi
    simp only [g, dite_eq_right hi, mul_one]
    rw [Fin.sum_univ_eq_sum_range (fun j =>
      MarkovChain.binomRow (ν i * N) (islandProb M θ₁ θ₂ N (islandGrid k) i) j)]
    exact MarkovChain.sum_binomRow _ _
  · simp

private theorem islandWF_expect_prod_zero_of_unique {d : ℕ} (M θ₁ θ₂ : ℝ) {ν : Fin d → ℕ}
    (hν : ∀ i, 0 < ν i) {N : ℕ} (hN : 1 ≤ N) (k : IslandState d ν N)
    (i₀ : Fin d) (g : ∀ i : Fin d, Fin (ν i * N + 1) → ℝ)
    (hg0 : ∀ j, g i₀ j = ((j : ℕ) : ℝ) / ((ν i₀ * N : ℕ) : ℝ) -
      islandProb M θ₁ θ₂ N (islandGrid k) i₀) :
    (islandWFChain M θ₁ θ₂ ν N).expect (fun k' => ∏ i : Fin d, g i (k' i)) k = 0 := by
  rw [islandWF_expect_prod]
  refine Finset.prod_eq_zero (mem_univ i₀) ?_
  have hpos : 1 ≤ ν i₀ * N := Nat.mul_le_mul (hν i₀) hN
  simp_rw [hg0]
  exact binomRow_freq_sum_zero hpos _

/-- Source: nagylaki1992, ch. 6. -/
theorem islandWF_expect_centered_one {d : ℕ} (M θ₁ θ₂ : ℝ) {ν : Fin d → ℕ}
    (hν : ∀ i, 0 < ν i) {N : ℕ} (hN : 1 ≤ N) (k : IslandState d ν N) (i : Fin d) :
    (islandWFChain M θ₁ θ₂ ν N).expect
      (fun k' => islandGrid k' i - islandProb M θ₁ θ₂ N (islandGrid k) i) k = 0 := by
  dsimp only [islandGrid]
  rw [islandWF_expect_single M θ₁ θ₂ N k i (fun j =>
    ((j : ℕ) : ℝ) / ((ν i * N : ℕ) : ℝ) - islandProb M θ₁ θ₂ N (islandGrid k) i)]
  exact binomRow_freq_sum_zero (Nat.mul_le_mul (hν i) hN) _

/-- Source: nagylaki1992, ch. 6. -/
theorem islandWF_expect_centered_two {d : ℕ} (M θ₁ θ₂ : ℝ) {ν : Fin d → ℕ}
    (hν : ∀ i, 0 < ν i) {N : ℕ} (hN : 1 ≤ N) (k : IslandState d ν N) (i j : Fin d) :
    (islandWFChain M θ₁ θ₂ ν N).expect
      (fun k' => (islandGrid k' i - islandProb M θ₁ θ₂ N (islandGrid k) i) *
        (islandGrid k' j - islandProb M θ₁ θ₂ N (islandGrid k) j)) k =
      if i = j then
        islandProb M θ₁ θ₂ N (islandGrid k) i *
          (1 - islandProb M θ₁ θ₂ N (islandGrid k) i) / ((ν i * N : ℕ) : ℝ)
      else 0 := by
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl]
    have hsq : (fun k' : IslandState d ν N =>
        (islandGrid k' i - islandProb M θ₁ θ₂ N (islandGrid k) i) *
          (islandGrid k' i - islandProb M θ₁ θ₂ N (islandGrid k) i)) =
        (fun k' => (islandGrid k' i - islandProb M θ₁ θ₂ N (islandGrid k) i) ^ 2) :=
      funext fun k' => (sq _).symm
    rw [hsq]
    dsimp only [islandGrid]
    rw [islandWF_expect_single M θ₁ θ₂ N k i (fun m =>
      (((m : ℕ) : ℝ) / ((ν i * N : ℕ) : ℝ) - islandProb M θ₁ θ₂ N (islandGrid k) i) ^ 2)]
    exact binomRow_freq_sum_sq (Nat.mul_le_mul (hν i) hN) _
  · rw [ite_eq_right hij]
    let p := islandProb M θ₁ θ₂ N (islandGrid k)
    let g : ∀ l : Fin d, Fin (ν l * N + 1) → ℝ := fun l m =>
      if l = i ∨ l = j then ((m : ℕ) : ℝ) / ((ν l * N : ℕ) : ℝ) - p l else 1
    have hfun : (fun k' : IslandState d ν N =>
        (islandGrid k' i - p i) * (islandGrid k' j - p j)) =
        (fun k' => ∏ l : Fin d, g l (k' l)) := by
      funext k'
      rw [← Finset.mul_prod_erase univ (fun l => g l (k' l)) (mem_univ i)]
      have hjmem : j ∈ univ.erase i := mem_erase.mpr ⟨Ne.symm hij, mem_univ j⟩
      rw [← Finset.mul_prod_erase (univ.erase i) (fun l => g l (k' l)) hjmem]
      have hrest : ∏ l ∈ (univ.erase i).erase j, g l (k' l) = 1 := by
        refine Finset.prod_eq_one fun l hl => ?_
        have hlj : l ≠ j := (mem_erase.mp hl).1
        have hli : l ≠ i := (mem_erase.mp (mem_erase.mp hl).2).1
        simp [g, hli, hlj]
      rw [hrest, mul_one]
      simp [g, islandGrid]
    rw [hfun]
    exact islandWF_expect_prod_zero_of_unique M θ₁ θ₂ hν hN k i g (fun m => by simp [g, p])

/-- Source: nagylaki1992, ch. 6. -/
theorem islandWF_expect_centered_three_abs_le {d : ℕ} (M θ₁ θ₂ : ℝ) {ν : Fin d → ℕ}
    (hν : ∀ i, 0 < ν i) {N : ℕ} (hN : 1 ≤ N) (k : IslandState d ν N) (i j l : Fin d) :
    |(islandWFChain M θ₁ θ₂ ν N).expect
      (fun k' => (islandGrid k' i - islandProb M θ₁ θ₂ N (islandGrid k) i) *
        (islandGrid k' j - islandProb M θ₁ θ₂ N (islandGrid k) j) *
        (islandGrid k' l - islandProb M θ₁ θ₂ N (islandGrid k) l)) k| ≤
      1 / (4 * (N : ℝ) ^ 2) := by
  let p := islandProb M θ₁ θ₂ N (islandGrid k)
  by_cases h1 : i = j ∧ j = l
  · rcases h1 with ⟨rfl, rfl⟩
    have hcu : (fun k' : IslandState d ν N =>
        (islandGrid k' i - p i) * (islandGrid k' i - p i) * (islandGrid k' i - p i)) =
        (fun k' => (islandGrid k' i - p i) ^ 3) := funext fun k' => by ring
    rw [hcu]
    dsimp only [islandGrid]
    rw [islandWF_expect_single M θ₁ θ₂ N k i (fun m =>
      (((m : ℕ) : ℝ) / ((ν i * N : ℕ) : ℝ) - p i) ^ 3)]
    rw [binomRow_freq_sum_cube (Nat.mul_le_mul (hν i) hN)]
    have hp := islandProb_mem_Icc M θ₁ θ₂ N (islandGrid k) i
    have hprod : p i * (1 - p i) ≤ 1 / 4 := by nlinarith [sq_nonneg (p i - 1 / 2)]
    have hprod0 : 0 ≤ p i * (1 - p i) := mul_nonneg hp.1 (by linarith)
    have h12 : |1 - 2 * p i| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hν1 : (1 : ℝ) ≤ (ν i : ℝ) := by exact_mod_cast hν i
    have hden : (N : ℝ) ^ 2 ≤ ((ν i * N : ℕ) : ℝ) ^ 2 := by
      push_cast
      exact pow_le_pow_left₀ hNpos.le (by nlinarith) 2
    rw [abs_div, abs_mul, abs_of_nonneg hprod0,
      abs_of_nonneg (sq_nonneg (((ν i * N : ℕ) : ℝ)))]
    calc p i * (1 - p i) * |1 - 2 * p i| / ((ν i * N : ℕ) : ℝ) ^ 2
        ≤ (1 / 4 * 1) / (N : ℝ) ^ 2 := by
          exact div_le_div₀ (by positivity) (mul_le_mul hprod h12 (abs_nonneg _) (by positivity))
            (by positivity) hden
      _ = 1 / (4 * (N : ℝ) ^ 2) := by ring
  · have hzero : (islandWFChain M θ₁ θ₂ ν N).expect
        (fun k' => (islandGrid k' i - p i) * (islandGrid k' j - p j) *
          (islandGrid k' l - p l)) k = 0 := by
      have hex : ∃ a : Fin d, (a = i ∧ a ≠ j ∧ a ≠ l) ∨ (a = j ∧ a ≠ i ∧ a ≠ l) ∨
          (a = l ∧ a ≠ i ∧ a ≠ j) := by
        by_cases hij : i = j
        · refine ⟨l, Or.inr (Or.inr ⟨rfl, ?_, ?_⟩)⟩
          · intro hli; exact h1 ⟨hij, hij ▸ hli.symm⟩
          · intro hlj; exact h1 ⟨hij, hlj.symm⟩
        · by_cases hil : i = l
          · refine ⟨j, Or.inr (Or.inl ⟨rfl, Ne.symm hij, ?_⟩)⟩
            intro hjl; exact hij (hil.trans hjl.symm)
          · exact ⟨i, Or.inl ⟨rfl, hij, hil⟩⟩
      obtain ⟨a, ha⟩ := hex
      let deg : Fin d → ℕ := fun r =>
        (if r = i then 1 else 0) + (if r = j then 1 else 0) + (if r = l then 1 else 0)
      let g : ∀ r : Fin d, Fin (ν r * N + 1) → ℝ := fun r m =>
        (((m : ℕ) : ℝ) / ((ν r * N : ℕ) : ℝ) - p r) ^ deg r
      have hfun : (fun k' : IslandState d ν N =>
          (islandGrid k' i - p i) * (islandGrid k' j - p j) * (islandGrid k' l - p l)) =
          (fun k' => ∏ r : Fin d, g r (k' r)) := by
        funext k'
        have hpow : ∀ r : Fin d, g r (k' r) =
            (if r = i then islandGrid k' r - p r else 1) *
            (if r = j then islandGrid k' r - p r else 1) *
            (if r = l then islandGrid k' r - p r else 1) := by
          intro r
          dsimp only [g, deg, islandGrid]
          rw [pow_add, pow_add]
          split_ifs <;> simp
        simp_rw [hpow, Finset.prod_mul_distrib]
        simp only [Finset.prod_ite_eq', mem_univ, ite_true]
      rw [hfun]
      refine islandWF_expect_prod_zero_of_unique M θ₁ θ₂ hν hN k a g fun m => ?_
      have hdega : deg a = 1 := by
        rcases ha with ⟨rfl, hne1, hne2⟩ | ⟨rfl, hne1, hne2⟩ | ⟨rfl, hne1, hne2⟩ <;>
          simp [deg, hne1, hne2]
      simp [g, p, hdega]
    rw [hzero, abs_zero]
    positivity

/-- Source: nagylaki1992, ch. 6. -/
theorem islandWF_expect_centered_four_le {d : ℕ} (M θ₁ θ₂ : ℝ) {ν : Fin d → ℕ}
    (hν : ∀ i, 0 < ν i) {N : ℕ} (hN : 1 ≤ N) (k : IslandState d ν N) (i : Fin d) :
    (islandWFChain M θ₁ θ₂ ν N).expect
      (fun k' => (islandGrid k' i - islandProb M θ₁ θ₂ N (islandGrid k) i) ^ 4) k ≤
      3 / (16 * (N : ℝ) ^ 2) := by
  dsimp only [islandGrid]
  rw [islandWF_expect_single M θ₁ θ₂ N k i (fun m =>
    (((m : ℕ) : ℝ) / ((ν i * N : ℕ) : ℝ) - islandProb M θ₁ θ₂ N (islandGrid k) i) ^ 4)]
  have hp := islandProb_mem_Icc M θ₁ θ₂ N (islandGrid k) i
  have hle := binomRow_freq_sum_pow_four_le (Nat.mul_le_mul (hν i) hN) hp.1 hp.2
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hν1 : (1 : ℝ) ≤ (ν i : ℝ) := by exact_mod_cast hν i
  have hden : 16 * (N : ℝ) ^ 2 ≤ 16 * ((ν i * N : ℕ) : ℝ) ^ 2 := by
    push_cast
    have hsq : (N : ℝ) ^ 2 ≤ ((ν i : ℝ) * (N : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hNpos.le (by nlinarith) 2
    linarith
  exact hle.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) hden)

/-- Source: nagylaki1992, ch. 6; ewens2004, ch. 5. -/
noncomputable def islandDriftPoly {d : ℕ} (M θ₁ θ₂ : ℝ) (i : Fin d) :
    MvPolynomial (Fin d) ℝ :=
  C M * ((∑ j : Fin d, X j) * C (1 / (d : ℝ)) - X i) +
    C (θ₁ / 2) * (1 - X i) - C (θ₂ / 2) * X i

/-- Source: nagylaki1992, ch. 6; ewens2004, ch. 5. -/
theorem eval_islandDriftPoly {d : ℕ} (M θ₁ θ₂ : ℝ) (x : Fin d → ℝ) (i : Fin d) :
    eval x (islandDriftPoly M θ₁ θ₂ i) = islandDrift M θ₁ θ₂ x i := by
  simp only [islandDriftPoly, islandDrift, demeMean, map_sub, map_add, map_mul, map_sum,
    map_one, eval_C, eval_X]
  ring

/-- Source: nagylaki1992, ch. 6; ewens2004, ch. 5. -/
noncomputable def islandDiffusionGenPoly {d : ℕ} (M θ₁ θ₂ : ℝ) (ν : Fin d → ℕ)
    (f : MvPolynomial (Fin d) ℝ) : MvPolynomial (Fin d) ℝ :=
  (∑ i : Fin d, islandDriftPoly M θ₁ θ₂ i * pderiv i f) +
    ∑ i : Fin d,
      C (1 / (2 * (ν i : ℝ))) * (X i * (1 - X i)) * pderiv i (pderiv i f)

/-- Source: nagylaki1992, ch. 6; ewens2004, ch. 5. -/
noncomputable def islandDiffusionGen {d : ℕ} (M θ₁ θ₂ : ℝ) (ν : Fin d → ℕ)
    (f : MvPolynomial (Fin d) ℝ) (x : Fin d → ℝ) : ℝ :=
  (∑ i : Fin d, islandDrift M θ₁ θ₂ x i * eval x (pderiv i f)) +
    ∑ i : Fin d, (x i * (1 - x i) / (2 * (ν i : ℝ))) * eval x (pderiv i (pderiv i f))

/-- Source: nagylaki1992, ch. 6; ewens2004, ch. 5. -/
theorem eval_islandDiffusionGenPoly {d : ℕ} (M θ₁ θ₂ : ℝ) (ν : Fin d → ℕ)
    (f : MvPolynomial (Fin d) ℝ) (x : Fin d → ℝ) :
    eval x (islandDiffusionGenPoly M θ₁ θ₂ ν f) = islandDiffusionGen M θ₁ θ₂ ν f x := by
  simp only [islandDiffusionGenPoly, islandDiffusionGen, map_add, map_sum, map_mul, map_sub,
    map_one, eval_C, eval_X, eval_islandDriftPoly]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Source: nagylaki1992, ch. 6; ethier_kurtz1986, ch. 4. -/
noncomputable def islandDiffusionGenFn {d : ℕ} (M θ₁ θ₂ : ℝ) (ν : Fin d → ℕ)
    (g : (Fin d → ℝ) → ℝ) : (Fin d → ℝ) → ℝ :=
  open scoped Classical in
  if h : g ∈ mvPolyFunctions (Fin d) then
    islandDiffusionGen M θ₁ θ₂ ν (Classical.choose h)
  else 0

/-- Source: nagylaki1992, ch. 6; ethier_kurtz1986, ch. 4. -/
theorem islandDiffusionGenFn_eval {d : ℕ} (M θ₁ θ₂ : ℝ) (ν : Fin d → ℕ)
    (f : MvPolynomial (Fin d) ℝ) :
    islandDiffusionGenFn M θ₁ θ₂ ν (fun x => eval x f) = islandDiffusionGen M θ₁ θ₂ ν f := by
  classical
  have hmem : (fun x => eval x f) ∈ mvPolyFunctions (Fin d) := ⟨f, rfl⟩
  simp only [islandDiffusionGenFn, dite_eq_left hmem]
  have heq : Classical.choose hmem = f :=
    mvPoly_eval_injective (Classical.choose_spec hmem)
  rw [heq]

/-- Source: nagylaki1992, ch. 6; ewens2004, ch. 5; ethier_kurtz1986, ch. 4. -/
theorem islandWF_generatorError_le {d : ℕ} (hd : 0 < d) {M θ₁ θ₂ : ℝ}
    (hM : 0 ≤ M) (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 ≤ θ₂)
    {ν : Fin d → ℕ} (hν : ∀ i, 0 < ν i) (f : MvPolynomial (Fin d) ℝ) :
    ∃ C ≥ 0, ∀ᶠ N in atTop, ∀ k : IslandState d ν N,
      |(N : ℝ) * ((islandWFChain M θ₁ θ₂ ν N).expect (fun k' => eval (islandGrid k') f) k -
        eval (islandGrid k) f) - islandDiffusionGen M θ₁ θ₂ ν f (islandGrid k)| ≤
        C / (N : ℝ) := by
  obtain ⟨C1, hC1, ht1⟩ := mvPoly_taylor1_unitCube f
  obtain ⟨C3, hC3, ht3⟩ := mvPoly_taylor3_unitCube f
  have hLip2 : ∀ i : Fin d, ∃ L ≥ 0, ∀ x ∈ unitCube (Fin d), ∀ y ∈ unitCube (Fin d),
      |eval y (pderiv i (pderiv i f)) - eval x (pderiv i (pderiv i f))| ≤
        L * ∑ j, |y j - x j| := fun i => mvPoly_lipschitz_unitCube (pderiv i (pderiv i f))
  choose L2 hL20 hL2 using hLip2
  obtain ⟨B1, hB1def⟩ : ∃ B1 : ℝ, B1 = ∑ i : Fin d, mvPolyCoeffNorm (pderiv i f) := ⟨_, rfl⟩
  obtain ⟨B2, hB2def⟩ : ∃ B2 : ℝ, B2 = ∑ i : Fin d, mvPolyCoeffNorm (pderiv i (pderiv i f)) :=
    ⟨_, rfl⟩
  obtain ⟨B3, hB3def⟩ : ∃ B3 : ℝ, B3 = ∑ i : Fin d, ∑ j : Fin d, ∑ l : Fin d,
      mvPolyCoeffNorm (pderiv l (pderiv j (pderiv i f))) := ⟨_, rfl⟩
  obtain ⟨L2max, hL2maxdef⟩ : ∃ L2max : ℝ, L2max = ∑ i : Fin d, L2 i := ⟨_, rfl⟩
  obtain ⟨Dmax, hDmaxdef⟩ : ∃ Dmax : ℝ, Dmax = M + θ₁ / 2 + θ₂ / 2 := ⟨_, rfl⟩
  obtain ⟨Kdrift, hKdriftdef⟩ : ∃ Kdrift : ℝ, Kdrift = M * (θ₁ + θ₂) / 2 := ⟨_, rfl⟩
  obtain ⟨Kstep, hKstepdef⟩ : ∃ Kstep : ℝ, Kstep = Dmax + Kdrift := ⟨_, rfl⟩
  have hB1 : 0 ≤ B1 := hB1def ▸ Finset.sum_nonneg fun _ _ => mvPolyCoeffNorm_nonneg _
  have hB2 : 0 ≤ B2 := hB2def ▸ Finset.sum_nonneg fun _ _ => mvPolyCoeffNorm_nonneg _
  have hB3 : 0 ≤ B3 := hB3def ▸ Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => mvPolyCoeffNorm_nonneg _
  have hL2max : 0 ≤ L2max := hL2maxdef ▸ Finset.sum_nonneg fun i _ => hL20 i
  have hDmax : 0 ≤ Dmax := by rw [hDmaxdef]; positivity
  have hKdrift : 0 ≤ Kdrift := by rw [hKdriftdef]; positivity
  have hKstep : 0 ≤ Kstep := by rw [hKstepdef]; positivity
  let C : ℝ :=
    (3 / 16) * (d : ℝ) * C3 +
    (1 / 24) * B3 +
    (1 / 2) * (B2 * Kstep + (1 / 4) * L2max * (d : ℝ) * Kstep) +
    C1 * (d : ℝ) * Kstep ^ 2 +
    B1 * Kdrift
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  let N₀ : ℕ := max 1 (max ⌈M⌉₊ (max ⌈θ₁ / 2⌉₊ ⌈θ₂ / 2⌉₊))
  filter_upwards [eventually_ge_atTop N₀] with N hN k
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
  have hNM : M ≤ (N : ℝ) := (Nat.le_ceil M).trans (by
    exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN)
  have hNθ₁ : θ₁ ≤ 2 * (N : ℝ) := by
    have h1 : θ₁ / 2 ≤ (N : ℝ) := (Nat.le_ceil (θ₁ / 2)).trans (by
      exact_mod_cast le_trans
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hN)
    linarith
  have hNθ₂ : θ₂ ≤ 2 * (N : ℝ) := by
    have h2 : θ₂ / 2 ≤ (N : ℝ) := (Nat.le_ceil (θ₂ / 2)).trans (by
      exact_mod_cast le_trans
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hN)
    linarith
  let x : Fin d → ℝ := islandGrid k
  let p : Fin d → ℝ := islandProb M θ₁ θ₂ N x
  have hx : x ∈ unitCube (Fin d) := islandGrid_mem_unitCube hν hN1 k
  have hp : p ∈ unitCube (Fin d) := fun i => islandProb_mem_Icc M θ₁ θ₂ N x i
  have hp_raw : ∀ i, p i = islandRawProb M θ₁ θ₂ N x i :=
    fun i => islandProb_eq_raw hd hM hθ₁ hθ₂ hN1 hNM hNθ₁ hNθ₂ hx i
  have hxm_diff : ∀ i, |demeMean x - x i| ≤ 1 := by
    intro i
    have hxb := demeMean_mem_Icc hd hx
    exact abs_le.mpr ⟨by linarith [(hx i).2], by linarith [(hx i).1]⟩
  have hdrift_le : ∀ i, |islandDrift M θ₁ θ₂ x i| ≤ Dmax := by
    intro i
    rw [hDmaxdef]
    dsimp only [islandDrift]
    have h1 : |M * (demeMean x - x i)| ≤ M := by
      rw [abs_mul, abs_of_nonneg hM]
      exact mul_le_of_le_one_right hM (hxm_diff i)
    have h2 : |(θ₁ / 2) * (1 - x i)| ≤ θ₁ / 2 := by
      rw [abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by linarith [(hx i).2])]
      exact mul_le_of_le_one_right (by positivity) (by linarith [(hx i).1])
    have h3 : |(θ₂ / 2) * x i| ≤ θ₂ / 2 := by
      rw [abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (hx i).1]
      exact mul_le_of_le_one_right (by positivity) (hx i).2
    calc |M * (demeMean x - x i) + θ₁ / 2 * (1 - x i) - θ₂ / 2 * x i|
        ≤ |M * (demeMean x - x i) + θ₁ / 2 * (1 - x i)| + |θ₂ / 2 * x i| := abs_sub _ _
      _ ≤ |M * (demeMean x - x i)| + |θ₁ / 2 * (1 - x i)| + |θ₂ / 2 * x i| := by
          linarith [abs_add_le (M * (demeMean x - x i)) (θ₁ / 2 * (1 - x i))]
      _ ≤ M + θ₁ / 2 + θ₂ / 2 := by linarith
  have hpx_err : ∀ i, |(N : ℝ) * (p i - x i) - islandDrift M θ₁ θ₂ x i| ≤ Kdrift / (N : ℝ) := by
    intro i
    rw [hp_raw i, islandRawProb_sub_eq M θ₁ θ₂ hN1 x i]
    have hid : (N : ℝ) * (islandDrift M θ₁ θ₂ x i / (N : ℝ) -
        M * (θ₁ + θ₂) * (demeMean x - x i) / (2 * (N : ℝ) ^ 2)) -
        islandDrift M θ₁ θ₂ x i =
        -(Kdrift * (demeMean x - x i) / (N : ℝ)) := by
      rw [hKdriftdef]; field_simp; ring
    rw [hid, abs_neg, abs_div, abs_of_nonneg hNpos.le, abs_mul, abs_of_nonneg hKdrift]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hKdrift (hxm_diff i)) hNpos.le
  have hpx_le : ∀ i, |p i - x i| ≤ Kstep / (N : ℝ) := by
    intro i
    have hN1r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    have h1 := hpx_err i
    have h2 : |(N : ℝ) * (p i - x i)| ≤ Dmax + Kdrift / (N : ℝ) := by
      have htri := abs_sub_abs_le_abs_sub ((N : ℝ) * (p i - x i)) (islandDrift M θ₁ θ₂ x i)
      linarith [hdrift_le i]
    have h3 : Kdrift / (N : ℝ) ≤ Kdrift := div_le_self hKdrift hN1r
    rw [abs_mul, abs_of_nonneg hNpos.le] at h2
    exact (le_div_iff₀' hNpos).mpr (by rw [hKstepdef]; linarith)
  let ch := islandWFChain M θ₁ θ₂ ν N
  let R3 : IslandState d ν N → ℝ := fun k' =>
    eval (islandGrid k') f - eval p f -
      ∑ i, (islandGrid k' i - p i) * eval p (pderiv i f) -
      (1 / 2) * ∑ i, ∑ j, (islandGrid k' i - p i) * (islandGrid k' j - p j) *
        eval p (pderiv j (pderiv i f)) -
      (1 / 6) * ∑ i, ∑ j, ∑ l, (islandGrid k' i - p i) * (islandGrid k' j - p j) *
        (islandGrid k' l - p l) * eval p (pderiv l (pderiv j (pderiv i f)))
  have hER3 : |ch.expect R3 k| ≤ (3 / 16) * (d : ℝ) * C3 / (N : ℝ) ^ 2 := by
    have hpt : ∀ k', |R3 k'| ≤ C3 * ∑ i : Fin d, (islandGrid k' i - p i) ^ 4 := fun k' =>
      ht3 p hp (islandGrid k') (islandGrid_mem_unitCube hν hN1 k')
    calc |ch.expect R3 k|
        ≤ ∑ k', ch.P k k' * |R3 k'| := by
          rw [ch.expect_apply]
          refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k' _ => ?_)
          rw [abs_mul, abs_of_nonneg (ch.nonneg k k')]
      _ ≤ ∑ k', ch.P k k' * (C3 * ∑ i : Fin d, (islandGrid k' i - p i) ^ 4) :=
          Finset.sum_le_sum fun k' _ => mul_le_mul_of_nonneg_left (hpt k') (ch.nonneg k k')
      _ = C3 * ∑ i : Fin d, ch.expect (fun k' => (islandGrid k' i - p i) ^ 4) k := by
          simp only [ch.expect_apply, mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k' _ => by ring
      _ ≤ C3 * ∑ _i : Fin d, (3 / (16 * (N : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ => islandWF_expect_centered_four_le M θ₁ θ₂ hν hN1 k i) hC3
      _ = (3 / 16) * (d : ℝ) * C3 / (N : ℝ) ^ 2 := by
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hE_decomp : ch.expect (fun k' => eval (islandGrid k') f) k - eval p f =
      (1 / 2) * ∑ i : Fin d,
          (p i * (1 - p i) / ((ν i * N : ℕ) : ℝ)) * eval p (pderiv i (pderiv i f)) +
        (1 / 6) * ∑ i : Fin d, ∑ j : Fin d, ∑ l : Fin d,
          ch.expect (fun k' => (islandGrid k' i - p i) * (islandGrid k' j - p j) *
            (islandGrid k' l - p l)) k * eval p (pderiv l (pderiv j (pderiv i f))) +
        ch.expect R3 k := by
    have hE1 : ∑ i : Fin d,
        ch.expect (fun k' => (islandGrid k' i - p i) * eval p (pderiv i f)) k = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hs : ch.expect (fun k' => (islandGrid k' i - p i) * eval p (pderiv i f)) k =
          ch.expect (fun k' => islandGrid k' i - p i) k * eval p (pderiv i f) := by
        simp only [ch.expect_apply, sum_mul]
        exact Finset.sum_congr rfl fun k' _ => by ring
      rw [hs, islandWF_expect_centered_one M θ₁ θ₂ hν hN1 k i, zero_mul]
    have hE2 : ∑ i : Fin d, ∑ j : Fin d,
        ch.expect (fun k' => (islandGrid k' i - p i) * (islandGrid k' j - p j) *
          eval p (pderiv j (pderiv i f))) k =
        ∑ i : Fin d,
          (p i * (1 - p i) / ((ν i * N : ℕ) : ℝ)) * eval p (pderiv i (pderiv i f)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hterm : ∀ j, ch.expect (fun k' => (islandGrid k' i - p i) * (islandGrid k' j - p j) *
          eval p (pderiv j (pderiv i f))) k =
          (if i = j then p i * (1 - p i) / ((ν i * N : ℕ) : ℝ) else 0) *
            eval p (pderiv j (pderiv i f)) := by
        intro j
        have hs : ch.expect (fun k' => (islandGrid k' i - p i) * (islandGrid k' j - p j) *
            eval p (pderiv j (pderiv i f))) k =
            ch.expect (fun k' => (islandGrid k' i - p i) * (islandGrid k' j - p j)) k *
              eval p (pderiv j (pderiv i f)) := by
          simp only [ch.expect_apply, sum_mul]
          exact Finset.sum_congr rfl fun k' _ => by ring
        rw [hs, islandWF_expect_centered_two M θ₁ θ₂ hν hN1 k i j]
      simp_rw [hterm]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Ne.symm hji]
      · simp
    have hE3 : ∀ i j l, ch.expect (fun k' => (islandGrid k' i - p i) *
        (islandGrid k' j - p j) * (islandGrid k' l - p l) *
        eval p (pderiv l (pderiv j (pderiv i f)))) k =
        ch.expect (fun k' => (islandGrid k' i - p i) * (islandGrid k' j - p j) *
          (islandGrid k' l - p l)) k * eval p (pderiv l (pderiv j (pderiv i f))) := by
      intro i j l
      simp only [ch.expect_apply, sum_mul]
      exact Finset.sum_congr rfl fun k' _ => by ring
    have hR3_eq : ch.expect R3 k =
        ch.expect (fun k' => eval (islandGrid k') f) k - eval p f -
          (∑ i : Fin d, ch.expect (fun k' => (islandGrid k' i - p i) * eval p (pderiv i f)) k) -
          (1 / 2) * (∑ i : Fin d, ∑ j : Fin d,
            ch.expect (fun k' => (islandGrid k' i - p i) * (islandGrid k' j - p j) *
              eval p (pderiv j (pderiv i f))) k) -
          (1 / 6) * (∑ i : Fin d, ∑ j : Fin d, ∑ l : Fin d,
            ch.expect (fun k' => (islandGrid k' i - p i) * (islandGrid k' j - p j) *
              (islandGrid k' l - p l) * eval p (pderiv l (pderiv j (pderiv i f)))) k) := by
      have hsub4 : ∀ a b : IslandState d ν N → ℝ,
          ch.expect (fun k' => a k' - b k') k = ch.expect a k - ch.expect b k := fun a b =>
        congrFun (ch.expect_sub_fun a b) k
      dsimp only [R3]
      rw [hsub4, hsub4, hsub4, hsub4, congrFun (ch.expect_const (eval p f)) k,
        finChain_expect_sum ch univ,
        finChain_expect_const_mul ch (1 / 2), finChain_expect_sum ch univ,
        finChain_expect_const_mul ch (1 / 6), finChain_expect_sum ch univ]
      simp_rw [finChain_expect_sum ch univ]
    rw [hE1, hE2] at hR3_eq
    simp_rw [hE3] at hR3_eq
    linarith
  have hT3 : |(N : ℝ) * ((1 / 6) * ∑ i : Fin d, ∑ j : Fin d, ∑ l : Fin d,
      ch.expect (fun k' => (islandGrid k' i - p i) * (islandGrid k' j - p j) *
        (islandGrid k' l - p l)) k * eval p (pderiv l (pderiv j (pderiv i f))))| ≤
      (1 / 24) * B3 / (N : ℝ) := by
    rw [abs_mul, abs_of_nonneg hNpos.le, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 6)]
    have hsum : |∑ i : Fin d, ∑ j : Fin d, ∑ l : Fin d,
        ch.expect (fun k' => (islandGrid k' i - p i) * (islandGrid k' j - p j) *
          (islandGrid k' l - p l)) k * eval p (pderiv l (pderiv j (pderiv i f)))| ≤
        (1 / (4 * (N : ℝ) ^ 2)) * B3 := by
      calc _ ≤ ∑ i, ∑ j, ∑ l,
            |ch.expect (fun k' => (islandGrid k' i - p i) * (islandGrid k' j - p j) *
              (islandGrid k' l - p l)) k * eval p (pderiv l (pderiv j (pderiv i f)))| := by
            refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
            exact (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ =>
              abs_sum_le_sum_abs _ _)
        _ ≤ ∑ i, ∑ j, ∑ l,
            (1 / (4 * (N : ℝ) ^ 2)) *
              mvPolyCoeffNorm (pderiv l (pderiv j (pderiv i f))) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
              Finset.sum_le_sum fun l _ => ?_
            rw [abs_mul]
            exact mul_le_mul (islandWF_expect_centered_three_abs_le M θ₁ θ₂ hν hN1 k i j l)
              (abs_eval_le_mvPolyCoeffNorm _ hp) (abs_nonneg _) (by positivity)
        _ = (1 / (4 * (N : ℝ) ^ 2)) * B3 := by simp only [← mul_sum, hB3def]
    calc (N : ℝ) * ((1 / 6) * |∑ i : Fin d, ∑ j : Fin d, ∑ l : Fin d,
          ch.expect (fun k' => (islandGrid k' i - p i) * (islandGrid k' j - p j) *
            (islandGrid k' l - p l)) k * eval p (pderiv l (pderiv j (pderiv i f)))|)
        ≤ (N : ℝ) * ((1 / 6) * ((1 / (4 * (N : ℝ) ^ 2)) * B3)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (by positivity)) hNpos.le
      _ = (1 / 24) * B3 / (N : ℝ) := by field_simp; ring
  have hT2 : |(N : ℝ) * ((1 / 2) * ∑ i : Fin d,
      (p i * (1 - p i) / ((ν i * N : ℕ) : ℝ)) * eval p (pderiv i (pderiv i f))) -
      ∑ i : Fin d, (x i * (1 - x i) / (2 * (ν i : ℝ))) * eval x (pderiv i (pderiv i f))| ≤
      (1 / 2) * (B2 * Kstep + (1 / 4) * L2max * (d : ℝ) * Kstep) / (N : ℝ) := by
    have heq : (N : ℝ) * ((1 / 2) * ∑ i : Fin d,
        (p i * (1 - p i) / ((ν i * N : ℕ) : ℝ)) * eval p (pderiv i (pderiv i f))) -
        ∑ i : Fin d, (x i * (1 - x i) / (2 * (ν i : ℝ))) * eval x (pderiv i (pderiv i f)) =
        (1 / 2) * ∑ i : Fin d, (1 / (ν i : ℝ)) *
          ((p i * (1 - p i) - x i * (1 - x i)) * eval p (pderiv i (pderiv i f)) +
            x i * (1 - x i) *
              (eval p (pderiv i (pderiv i f)) - eval x (pderiv i (pderiv i f)))) := by
      rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hν0 : (ν i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hν i).ne'
      push_cast
      field_simp
      ring
    rw [heq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hsum_le : |∑ i : Fin d, (1 / (ν i : ℝ)) *
        ((p i * (1 - p i) - x i * (1 - x i)) * eval p (pderiv i (pderiv i f)) +
          x i * (1 - x i) *
            (eval p (pderiv i (pderiv i f)) - eval x (pderiv i (pderiv i f))))| ≤
        (B2 * Kstep + (1 / 4) * L2max * (d : ℝ) * Kstep) / (N : ℝ) := by
      calc _ ≤ ∑ i : Fin d, |(1 / (ν i : ℝ)) *
            ((p i * (1 - p i) - x i * (1 - x i)) * eval p (pderiv i (pderiv i f)) +
              x i * (1 - x i) *
                (eval p (pderiv i (pderiv i f)) - eval x (pderiv i (pderiv i f))))| :=
            abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin d,
            (mvPolyCoeffNorm (pderiv i (pderiv i f)) * (Kstep / (N : ℝ)) +
              (1 / 4) * L2 i * ((d : ℝ) * (Kstep / (N : ℝ)))) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hν1 : 1 / (ν i : ℝ) ≤ 1 :=
              div_le_one_of_le₀ (by exact_mod_cast hν i) (by positivity)
            rw [abs_mul, abs_of_nonneg (by positivity)]
            refine (mul_le_of_le_one_left (abs_nonneg _) hν1).trans ?_
            refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [abs_mul]
              have hqdiff : |p i * (1 - p i) - x i * (1 - x i)| ≤ |p i - x i| := by
                have hf : p i * (1 - p i) - x i * (1 - x i) =
                    (1 - p i - x i) * (p i - x i) := by ring
                rw [hf, abs_mul]
                have hb : |1 - p i - x i| ≤ 1 :=
                  abs_le.mpr ⟨by linarith [(hp i).2, (hx i).2], by linarith [(hp i).1, (hx i).1]⟩
                exact mul_le_of_le_one_left (abs_nonneg _) hb
              calc |p i * (1 - p i) - x i * (1 - x i)| * |eval p (pderiv i (pderiv i f))|
                  ≤ (Kstep / (N : ℝ)) * mvPolyCoeffNorm (pderiv i (pderiv i f)) :=
                    mul_le_mul (hqdiff.trans (hpx_le i)) (abs_eval_le_mvPolyCoeffNorm _ hp)
                      (abs_nonneg _) (by positivity)
                _ = mvPolyCoeffNorm (pderiv i (pderiv i f)) * (Kstep / (N : ℝ)) := mul_comm _ _
            · rw [abs_mul]
              have hxprod0 : 0 ≤ x i * (1 - x i) := mul_nonneg (hx i).1 (by linarith [(hx i).2])
              have hxprod4 : x i * (1 - x i) ≤ 1 / 4 := by nlinarith [sq_nonneg (x i - 1 / 2)]
              rw [abs_of_nonneg hxprod0]
              have hsumpx : ∑ j : Fin d, |p j - x j| ≤ (d : ℝ) * (Kstep / (N : ℝ)) := by
                calc ∑ j : Fin d, |p j - x j| ≤ ∑ _j : Fin d, (Kstep / (N : ℝ)) :=
                      Finset.sum_le_sum fun j _ => hpx_le j
                  _ = (d : ℝ) * (Kstep / (N : ℝ)) := by simp
              have hlip : |eval p (pderiv i (pderiv i f)) - eval x (pderiv i (pderiv i f))| ≤
                  L2 i * ((d : ℝ) * (Kstep / (N : ℝ))) :=
                (hL2 i x hx p hp).trans (mul_le_mul_of_nonneg_left hsumpx (hL20 i))
              calc x i * (1 - x i) *
                    |eval p (pderiv i (pderiv i f)) - eval x (pderiv i (pderiv i f))|
                  ≤ (1 / 4) * (L2 i * ((d : ℝ) * (Kstep / (N : ℝ)))) :=
                    mul_le_mul hxprod4 hlip (abs_nonneg _) (by positivity)
                _ = (1 / 4) * L2 i * ((d : ℝ) * (Kstep / (N : ℝ))) := by ring
        _ = (B2 * Kstep + (1 / 4) * L2max * (d : ℝ) * Kstep) / (N : ℝ) := by
            simp only [sum_add_distrib, ← sum_mul, ← mul_sum, hB2def, hL2maxdef]
            ring
    calc (1 / 2) * |∑ i : Fin d, (1 / (ν i : ℝ)) *
          ((p i * (1 - p i) - x i * (1 - x i)) * eval p (pderiv i (pderiv i f)) +
            x i * (1 - x i) *
              (eval p (pderiv i (pderiv i f)) - eval x (pderiv i (pderiv i f))))|
        ≤ (1 / 2) * ((B2 * Kstep + (1 / 4) * L2max * (d : ℝ) * Kstep) / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (1 / 2) * (B2 * Kstep + (1 / 4) * L2max * (d : ℝ) * Kstep) / (N : ℝ) := by ring
  have hT1 : |(N : ℝ) * (eval p f - eval x f) -
      ∑ i : Fin d, islandDrift M θ₁ θ₂ x i * eval x (pderiv i f)| ≤
      (C1 * (d : ℝ) * Kstep ^ 2 + B1 * Kdrift) / (N : ℝ) := by
    have hsplit : (N : ℝ) * (eval p f - eval x f) -
        ∑ i : Fin d, islandDrift M θ₁ θ₂ x i * eval x (pderiv i f) =
        (N : ℝ) * (eval p f - eval x f - ∑ i : Fin d, (p i - x i) * eval x (pderiv i f)) +
          ∑ i : Fin d, ((N : ℝ) * (p i - x i) - islandDrift M θ₁ θ₂ x i) *
            eval x (pderiv i f) := by
      have hsum_eq : ∑ i : Fin d, ((N : ℝ) * (p i - x i) - islandDrift M θ₁ θ₂ x i) *
            eval x (pderiv i f) =
          (N : ℝ) * (∑ i : Fin d, (p i - x i) * eval x (pderiv i f)) -
            ∑ i : Fin d, islandDrift M θ₁ θ₂ x i * eval x (pderiv i f) := by
        rw [mul_sum, ← sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hsum_eq]
      ring
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    have ha : |(N : ℝ) * (eval p f - eval x f -
        ∑ i : Fin d, (p i - x i) * eval x (pderiv i f))| ≤
        C1 * (d : ℝ) * Kstep ^ 2 / (N : ℝ) := by
      rw [abs_mul, abs_of_nonneg hNpos.le]
      have hsqsum : ∑ i : Fin d, (p i - x i) ^ 2 ≤ (d : ℝ) * (Kstep / (N : ℝ)) ^ 2 := by
        calc ∑ i : Fin d, (p i - x i) ^ 2
            ≤ ∑ _i : Fin d, (Kstep / (N : ℝ)) ^ 2 := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hpx_le i) 2
          _ = (d : ℝ) * (Kstep / (N : ℝ)) ^ 2 := by simp
      calc (N : ℝ) * |eval p f - eval x f - ∑ i : Fin d, (p i - x i) * eval x (pderiv i f)|
          ≤ (N : ℝ) * (C1 * ∑ i : Fin d, (p i - x i) ^ 2) :=
            mul_le_mul_of_nonneg_left (ht1 x hx p hp) hNpos.le
        _ ≤ (N : ℝ) * (C1 * ((d : ℝ) * (Kstep / (N : ℝ)) ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqsum hC1) hNpos.le
        _ = C1 * (d : ℝ) * Kstep ^ 2 / (N : ℝ) := by field_simp
    have hb : |∑ i : Fin d, ((N : ℝ) * (p i - x i) - islandDrift M θ₁ θ₂ x i) *
        eval x (pderiv i f)| ≤ B1 * Kdrift / (N : ℝ) := by
      calc _ ≤ ∑ i : Fin d, |((N : ℝ) * (p i - x i) - islandDrift M θ₁ θ₂ x i) *
            eval x (pderiv i f)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin d, (Kdrift / (N : ℝ)) * mvPolyCoeffNorm (pderiv i f) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [abs_mul]
            exact mul_le_mul (hpx_err i) (abs_eval_le_mvPolyCoeffNorm _ hx)
              (abs_nonneg _) (by positivity)
        _ = B1 * Kdrift / (N : ℝ) := by rw [← mul_sum, ← hB1def]; ring
    calc _ ≤ C1 * (d : ℝ) * Kstep ^ 2 / (N : ℝ) + B1 * Kdrift / (N : ℝ) := add_le_add ha hb
      _ = (C1 * (d : ℝ) * Kstep ^ 2 + B1 * Kdrift) / (N : ℝ) := by ring
  have htotal : (N : ℝ) * (ch.expect (fun k' => eval (islandGrid k') f) k - eval x f) -
      islandDiffusionGen M θ₁ θ₂ ν f x =
      ((N : ℝ) * (eval p f - eval x f) -
        ∑ i : Fin d, islandDrift M θ₁ θ₂ x i * eval x (pderiv i f)) +
      ((N : ℝ) * ((1 / 2) * ∑ i : Fin d,
        (p i * (1 - p i) / ((ν i * N : ℕ) : ℝ)) * eval p (pderiv i (pderiv i f))) -
        ∑ i : Fin d, (x i * (1 - x i) / (2 * (ν i : ℝ))) * eval x (pderiv i (pderiv i f))) +
      (N : ℝ) * ((1 / 6) * ∑ i : Fin d, ∑ j : Fin d, ∑ l : Fin d,
        ch.expect (fun k' => (islandGrid k' i - p i) * (islandGrid k' j - p j) *
          (islandGrid k' l - p l)) k * eval p (pderiv l (pderiv j (pderiv i f)))) +
      (N : ℝ) * ch.expect R3 k := by
    have h1 : ch.expect (fun k' => eval (islandGrid k') f) k - eval x f =
        (ch.expect (fun k' => eval (islandGrid k') f) k - eval p f) + (eval p f - eval x f) := by
      ring
    rw [h1, hE_decomp]
    dsimp only [islandDiffusionGen]
    ring
  have hTR3 : |(N : ℝ) * ch.expect R3 k| ≤ (3 / 16) * (d : ℝ) * C3 / (N : ℝ) := by
    rw [abs_mul, abs_of_nonneg hNpos.le]
    calc (N : ℝ) * |ch.expect R3 k|
        ≤ (N : ℝ) * ((3 / 16) * (d : ℝ) * C3 / (N : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hER3 hNpos.le
      _ = (3 / 16) * (d : ℝ) * C3 / (N : ℝ) := by field_simp
  change |(N : ℝ) * (ch.expect (fun k' => eval (islandGrid k') f) k - eval x f) -
      islandDiffusionGen M θ₁ θ₂ ν f x| ≤ C / (N : ℝ)
  rw [htotal]
  have htri1 := abs_add_le
    (((N : ℝ) * (eval p f - eval x f) -
      ∑ i : Fin d, islandDrift M θ₁ θ₂ x i * eval x (pderiv i f)) +
    ((N : ℝ) * ((1 / 2) * ∑ i : Fin d,
      (p i * (1 - p i) / ((ν i * N : ℕ) : ℝ)) * eval p (pderiv i (pderiv i f))) -
      ∑ i : Fin d, (x i * (1 - x i) / (2 * (ν i : ℝ))) * eval x (pderiv i (pderiv i f))) +
    (N : ℝ) * ((1 / 6) * ∑ i : Fin d, ∑ j : Fin d, ∑ l : Fin d,
      ch.expect (fun k' => (islandGrid k' i - p i) * (islandGrid k' j - p j) *
        (islandGrid k' l - p l)) k * eval p (pderiv l (pderiv j (pderiv i f)))))
    ((N : ℝ) * ch.expect R3 k)
  have htri2 := abs_add_le
    (((N : ℝ) * (eval p f - eval x f) -
      ∑ i : Fin d, islandDrift M θ₁ θ₂ x i * eval x (pderiv i f)) +
    ((N : ℝ) * ((1 / 2) * ∑ i : Fin d,
      (p i * (1 - p i) / ((ν i * N : ℕ) : ℝ)) * eval p (pderiv i (pderiv i f))) -
      ∑ i : Fin d, (x i * (1 - x i) / (2 * (ν i : ℝ))) * eval x (pderiv i (pderiv i f))))
    ((N : ℝ) * ((1 / 6) * ∑ i : Fin d, ∑ j : Fin d, ∑ l : Fin d,
      ch.expect (fun k' => (islandGrid k' i - p i) * (islandGrid k' j - p j) *
        (islandGrid k' l - p l)) k * eval p (pderiv l (pderiv j (pderiv i f)))))
  have htri3 := abs_add_le
    ((N : ℝ) * (eval p f - eval x f) -
      ∑ i : Fin d, islandDrift M θ₁ θ₂ x i * eval x (pderiv i f))
    ((N : ℝ) * ((1 / 2) * ∑ i : Fin d,
      (p i * (1 - p i) / ((ν i * N : ℕ) : ℝ)) * eval p (pderiv i (pderiv i f))) -
      ∑ i : Fin d, (x i * (1 - x i) / (2 * (ν i : ℝ))) * eval x (pderiv i (pderiv i f)))
  have hCeq : C / (N : ℝ) =
      (C1 * (d : ℝ) * Kstep ^ 2 + B1 * Kdrift) / (N : ℝ) +
      (1 / 2) * (B2 * Kstep + (1 / 4) * L2max * (d : ℝ) * Kstep) / (N : ℝ) +
      (1 / 24) * B3 / (N : ℝ) +
      (3 / 16) * (d : ℝ) * C3 / (N : ℝ) := by
    dsimp only [C]; ring
  linarith

/-- Source: nagylaki1992, ch. 6; ewens2004, ch. 5; ethier_kurtz1986, ch. 4. -/
theorem islandWF_generatorLimit {d : ℕ} (hd : 0 < d) {M θ₁ θ₂ : ℝ}
    (hM : 0 ≤ M) (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 ≤ θ₂)
    {ν : Fin d → ℕ} (hν : ∀ i, 0 < ν i) :
    GeneratorLimit (islandWFChain M θ₁ θ₂ ν) (fun N => (N : ℝ)) (fun _ => islandGrid)
      (islandDiffusionGenFn M θ₁ θ₂ ν) (mvPolyFunctions (Fin d)) := by
  refine GeneratorLimit.of_bound fun g hg => ?_
  rcases hg with ⟨f, rfl⟩
  obtain ⟨C, _, hbound⟩ := islandWF_generatorError_le hd hM hθ₁ hθ₂ hν f
  refine ⟨fun N => C / (N : ℝ), tendsto_const_div_atTop_nhds_zero_nat C, ?_⟩
  filter_upwards [hbound] with N hN k
  simpa only [generatorError, Function.comp_def, islandDiffusionGenFn_eval] using hN k

/-- Source: nagylaki1992, ch. 6. -/
theorem islandDrift_coupling_update {d : ℕ} (hd : 0 < d) (M θ₁ θ₂ : ℝ)
    (x : Fin d → ℝ) {i j : Fin d} (hij : j ≠ i) (y : ℝ) :
    islandDrift M θ₁ θ₂ (Function.update x j y) i - islandDrift M θ₁ θ₂ x i =
      (M / (d : ℝ)) * (y - x j) := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hxi : Function.update x j y i = x i := Function.update_of_ne (Ne.symm hij) _ _
  have hsum : ∑ l : Fin d, Function.update x j y l - ∑ l : Fin d, x l = y - x j := by
    rw [← sum_sub_distrib, Finset.sum_eq_single j]
    · simp
    · intro l _ hlj; simp [Function.update_of_ne hlj]
    · simp
  dsimp only [islandDrift, demeMean]
  rw [hxi]
  have hmean : (∑ l : Fin d, Function.update x j y l) / (d : ℝ) -
      (∑ l : Fin d, x l) / (d : ℝ) = (y - x j) / (d : ℝ) := by
    rw [← sub_div, hsum]
  calc M * ((∑ l : Fin d, Function.update x j y l) / (d : ℝ) - x i) +
        θ₁ / 2 * (1 - x i) - θ₂ / 2 * x i -
        (M * ((∑ l : Fin d, x l) / (d : ℝ) - x i) + θ₁ / 2 * (1 - x i) - θ₂ / 2 * x i)
      = M * ((∑ l : Fin d, Function.update x j y l) / (d : ℝ) -
          (∑ l : Fin d, x l) / (d : ℝ)) := by ring
    _ = M * ((y - x j) / (d : ℝ)) := by rw [hmean]
    _ = (M / (d : ℝ)) * (y - x j) := by ring

/-- Source: nagylaki1992, ch. 6. -/
theorem islandDrift_uncoupled_of_zero {d : ℕ} (hd : 0 < d) (θ₁ θ₂ : ℝ)
    (x : Fin d → ℝ) {i j : Fin d} (hij : j ≠ i) (y : ℝ) :
    islandDrift 0 θ₁ θ₂ (Function.update x j y) i = islandDrift 0 θ₁ θ₂ x i := by
  have h := islandDrift_coupling_update hd 0 θ₁ θ₂ x hij y
  simp only [zero_div, zero_mul, sub_eq_zero] at h
  exact h

/-- Source: nagylaki1992, ch. 6. -/
theorem islandDrift_nondegenerate_of_pos {d : ℕ} {M : ℝ} (hM : 0 < M)
    (θ₁ θ₂ : ℝ) (ν : Fin d → ℕ) {x : Fin d → ℝ} (hnc : ∃ i j : Fin d, x i ≠ x j) :
    (∃ i : Fin d, M * (demeMean x - x i) ≠ 0) ∧
    (∃ i : Fin d, islandDiffusionGen M θ₁ θ₂ ν (X i) x ≠
      islandDiffusionGen 0 θ₁ θ₂ ν (X i) x) := by
  obtain ⟨i, j, hij⟩ := hnc
  have hex : ∃ l : Fin d, demeMean x - x l ≠ 0 := by
    by_contra hall
    push Not at hall
    have hi : x i = demeMean x := by linarith [hall i]
    have hj : x j = demeMean x := by linarith [hall j]
    exact hij (hi.trans hj.symm)
  obtain ⟨l, hl⟩ := hex
  refine ⟨⟨l, mul_ne_zero hM.ne' hl⟩, ⟨l, ?_⟩⟩
  have hgen : ∀ m : ℝ, islandDiffusionGen m θ₁ θ₂ ν (X l) x = islandDrift m θ₁ θ₂ x l := by
    intro m
    dsimp only [islandDiffusionGen]
    have h2 : ∑ r : Fin d, (x r * (1 - x r) / (2 * (ν r : ℝ))) *
        eval x (pderiv r (pderiv r (X l))) = 0 := by
      refine Finset.sum_eq_zero fun r _ => ?_
      by_cases hrl : r = l
      · subst hrl; simp
      · rw [pderiv_X_of_ne (Ne.symm hrl), map_zero, map_zero, mul_zero]
    rw [h2, add_zero, Finset.sum_eq_single l]
    · simp
    · intro r _ hrl
      rw [pderiv_X_of_ne (Ne.symm hrl), map_zero, mul_zero]
    · simp
  rw [hgen M, hgen 0]
  intro heq
  have hdiff : M * (demeMean x - x l) = 0 := by
    dsimp only [islandDrift] at heq
    linarith
  exact mul_ne_zero hM.ne' hl hdiff

/-- Source: ethier_kurtz1986, ch. 4; nagylaki1992, ch. 6. -/
theorem islandWF_martingale_problem_error_le {d : ℕ} (hd : 0 < d) {M θ₁ θ₂ : ℝ}
    (hM : 0 ≤ M) (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 ≤ θ₂)
    {ν : Fin d → ℕ} (hν : ∀ i, 0 < ν i) (f : MvPolynomial (Fin d) ℝ) :
    ∃ C ≥ 0, ∀ᶠ N in atTop, ∀ (m : ℕ) (k : IslandState d ν N),
      |(islandWFChain M θ₁ θ₂ ν N).expectN m (fun k' => eval (islandGrid k') f) k -
        eval (islandGrid k) f -
        (1 / (N : ℝ)) * ∑ r ∈ Finset.range m,
          (islandWFChain M θ₁ θ₂ ν N).expectN r
            (fun k' => islandDiffusionGen M θ₁ θ₂ ν f (islandGrid k')) k| ≤
        (m : ℝ) / (N : ℝ) ^ 2 * C := by
  obtain ⟨C, hC, hbound⟩ := islandWF_generatorError_le hd hM hθ₁ hθ₂ hν f
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound, eventually_ge_atTop 1] with N hN hN1 m k
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hmp := finChain_martingale_problem_error_le (islandWFChain M θ₁ θ₂ ν N) hNpos
    islandGrid (fun x => eval x f) (islandDiffusionGen M θ₁ θ₂ ν f) hN m k
  have hrhs : (m : ℝ) / (N : ℝ) * (C / (N : ℝ)) = (m : ℝ) / (N : ℝ) ^ 2 * C := by
    field_simp
  rwa [hrhs] at hmp

/-- Source: ethier_kurtz1986, ch. 4; nagylaki1992, ch. 6. -/
theorem islandWF_martingale_problem_tendsto {d : ℕ} (hd : 0 < d) {M θ₁ θ₂ : ℝ}
    (hM : 0 ≤ M) (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 ≤ θ₂)
    {ν : Fin d → ℕ} (hν : ∀ i, 0 < ν i) (f : MvPolynomial (Fin d) ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun N : ℕ => ⨆ k : IslandState d ν N,
      |(islandWFChain M θ₁ θ₂ ν N).expectN ⌊t * (N : ℝ)⌋₊
          (fun k' => eval (islandGrid k') f) k -
        eval (islandGrid k) f -
        (1 / (N : ℝ)) * ∑ r ∈ Finset.range ⌊t * (N : ℝ)⌋₊,
          (islandWFChain M θ₁ θ₂ ν N).expectN r
            (fun k' => islandDiffusionGen M θ₁ θ₂ ν f (islandGrid k')) k|)
      atTop (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ := islandWF_martingale_problem_error_le hd hM hθ₁ hθ₂ hν f
  refine squeeze_zero' (Eventually.of_forall fun N => Real.iSup_nonneg fun _ => abs_nonneg _)
    ?_ (tendsto_const_div_atTop_nhds_zero_nat (t * C))
  filter_upwards [hbound, eventually_ge_atTop 1] with N hN hN1
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  refine Real.iSup_le (fun k => (hN ⌊t * (N : ℝ)⌋₊ k).trans ?_) (by positivity)
  have hfl : (⌊t * (N : ℝ)⌋₊ : ℝ) ≤ t * (N : ℝ) := Nat.floor_le (by positivity)
  calc (⌊t * (N : ℝ)⌋₊ : ℝ) / (N : ℝ) ^ 2 * C
      ≤ (t * (N : ℝ)) / (N : ℝ) ^ 2 * C := by gcongr
    _ = t * C / (N : ℝ) := by field_simp

/-- Source: ethier_kurtz1986, ch. 4; nagylaki1992, ch. 6. -/
abbrev MultiIdx (d D : ℕ) :=
  {α : Fin d → Fin (D + 1) // ∑ i : Fin d, (α i : ℕ) ≤ D}

/-- Source: ethier_kurtz1986, ch. 4. -/
noncomputable def multiIdxFinsupp {d D : ℕ} (α : MultiIdx d D) : Fin d →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (α.1 i : ℕ))

/-- Source: ethier_kurtz1986, ch. 4. -/
noncomputable def multiMonom {d D : ℕ} (α : MultiIdx d D) : MvPolynomial (Fin d) ℝ :=
  MvPolynomial.monomial (multiIdxFinsupp α) (1 : ℝ)

/-- Source: ethier_kurtz1986, ch. 4. -/
theorem eval_multiMonom {d D : ℕ} (α : MultiIdx d D) (x : Fin d → ℝ) :
    eval x (multiMonom α) = ∏ i : Fin d, x i ^ (α.1 i : ℕ) := by
  rw [multiMonom, eval_monomial, one_mul, Finsupp.prod_fintype]
  · rfl
  · intro i; simp

/-- Source: ethier_kurtz1986, ch. 4. -/
theorem abs_eval_multiMonom_le_one {d D : ℕ} (α : MultiIdx d D) {x : Fin d → ℝ}
    (hx : x ∈ unitCube (Fin d)) :
    |eval x (multiMonom α)| ≤ 1 := by
  rw [eval_multiMonom]
  have h0 : 0 ≤ ∏ i : Fin d, x i ^ (α.1 i : ℕ) :=
    Finset.prod_nonneg fun i _ => pow_nonneg (hx i).1 _
  have h1 : ∏ i : Fin d, x i ^ (α.1 i : ℕ) ≤ 1 :=
    finset_prod_le_one (fun i _ => pow_nonneg (hx i).1 _)
      (fun i _ => pow_le_one₀ (hx i).1 (hx i).2)
  rwa [abs_of_nonneg h0]

/-- Source: ethier_kurtz1986, ch. 4. -/
noncomputable def polyCoords {d D : ℕ} (f : MvPolynomial (Fin d) ℝ) : MultiIdx d D → ℝ :=
  fun α => f.coeff (multiIdxFinsupp α)

/-- Source: ethier_kurtz1986, ch. 4. -/
theorem poly_eq_sum_multiMonom {d D : ℕ} {f : MvPolynomial (Fin d) ℝ}
    (hf : f.totalDegree ≤ D) :
    f = ∑ α : MultiIdx d D, C (polyCoords f α) * multiMonom α := by
  ext m
  rw [MvPolynomial.coeff_sum]
  simp only [multiMonom, polyCoords, MvPolynomial.C_mul_monomial, mul_one,
    MvPolynomial.coeff_monomial]
  by_cases hm : m.sum (fun _ n => n) ≤ D
  · have hbound : ∀ i : Fin d, m i < D + 1 := by
      intro i
      have hle : m i ≤ m.sum (fun _ n => n) := by
        rw [Finsupp.sum_fintype _ _ (by simp)]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
      omega
    let α₀ : MultiIdx d D :=
      ⟨fun i => ⟨m i, hbound i⟩, by
        have hs : ∑ i : Fin d, m i = m.sum (fun _ n => n) :=
          (Finsupp.sum_fintype m (fun _ n => n) (by simp)).symm
        simpa [hs] using hm⟩
    have hα₀ : multiIdxFinsupp α₀ = m := by
      ext i; rfl
    rw [Finset.sum_eq_single α₀]
    · simp [hα₀]
    · intro α _ hne
      rw [ite_eq_right]
      intro heq
      apply hne
      apply Subtype.ext
      funext i
      apply Fin.ext
      have hi := congrFun
        (congrArg (fun u : Fin d →₀ ℕ => (u : Fin d → ℕ)) (heq.trans hα₀.symm)) i
      exact hi
    · simp
  · have hzero : f.coeff m = 0 := by
      by_contra hne
      have hmem : m ∈ f.support := MvPolynomial.mem_support_iff.mpr hne
      exact hm ((MvPolynomial.le_totalDegree hmem).trans hf)
    rw [hzero]
    symm
    refine Finset.sum_eq_zero fun α _ => ?_
    rw [ite_eq_right]
    intro heq
    apply hm
    rw [← heq, Finsupp.sum_fintype _ _ (by simp)]
    exact α.2

private theorem totalDegree_pderiv_le {d : ℕ} (i : Fin d) (f : MvPolynomial (Fin d) ℝ) :
    (pderiv i f).totalDegree ≤ f.totalDegree - 1 := by
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun m hm => ?_
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
  have hne : f.coeff (m + Finsupp.single i 1) ≠ 0 := by
    intro h0; simp [h0] at hm
  have hmem : m + Finsupp.single i 1 ∈ f.support := MvPolynomial.mem_support_iff.mpr hne
  have hdeg := MvPolynomial.le_totalDegree hmem
  have hsum : (m + Finsupp.single i 1).sum (fun _ n => n) = m.sum (fun _ n => n) + 1 := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl]
  omega

private theorem totalDegree_mul_pderiv_le {d D : ℕ} {g f : MvPolynomial (Fin d) ℝ}
    (hg : g.totalDegree ≤ 1) (hf : f.totalDegree ≤ D) (i : Fin d) :
    (g * pderiv i f).totalDegree ≤ D := by
  by_cases h0 : f.totalDegree = 0
  · have hp : pderiv i f = 0 := by
      ext m
      rw [MvPolynomial.coeff_pderiv]
      by_cases hne : f.coeff (m + Finsupp.single i 1) = 0
      · simp [hne]
      · exfalso
        have hmem : m + Finsupp.single i 1 ∈ f.support := MvPolynomial.mem_support_iff.mpr hne
        have hdeg := MvPolynomial.le_totalDegree hmem
        have hsum : (m + Finsupp.single i 1).sum (fun _ n => n) = m.sum (fun _ n => n) + 1 := by
          rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
            Finsupp.sum_single_index rfl]
        omega
    simp [hp]
  · calc (g * pderiv i f).totalDegree
        ≤ g.totalDegree + (pderiv i f).totalDegree := MvPolynomial.totalDegree_mul _ _
      _ ≤ 1 + (f.totalDegree - 1) := Nat.add_le_add hg (totalDegree_pderiv_le i f)
      _ ≤ D := by omega

private theorem totalDegree_mul_pderiv2_le {d D : ℕ} {g f : MvPolynomial (Fin d) ℝ}
    (hg : g.totalDegree ≤ 2) (hf : f.totalDegree ≤ D) (i : Fin d) :
    (g * pderiv i (pderiv i f)).totalDegree ≤ D := by
  by_cases h1 : f.totalDegree ≤ 1
  · have hp : pderiv i (pderiv i f) = 0 := by
      ext m
      rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv]
      by_cases hne : f.coeff (m + Finsupp.single i 1 + Finsupp.single i 1) = 0
      · simp [hne]
      · exfalso
        have hmem : m + Finsupp.single i 1 + Finsupp.single i 1 ∈ f.support :=
          MvPolynomial.mem_support_iff.mpr hne
        have hdeg := MvPolynomial.le_totalDegree hmem
        have hsum : (m + Finsupp.single i 1 + Finsupp.single i 1).sum (fun _ n => n) =
            m.sum (fun _ n => n) + 2 := by
          rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
            Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
            Finsupp.sum_single_index rfl]
        omega
    simp [hp]
  · calc (g * pderiv i (pderiv i f)).totalDegree
        ≤ g.totalDegree + (pderiv i (pderiv i f)).totalDegree := MvPolynomial.totalDegree_mul _ _
      _ ≤ 2 + ((pderiv i f).totalDegree - 1) :=
          Nat.add_le_add hg (totalDegree_pderiv_le i (pderiv i f))
      _ ≤ 2 + (f.totalDegree - 1 - 1) :=
          Nat.add_le_add_left (Nat.sub_le_sub_right (totalDegree_pderiv_le i f) 1) 2
      _ ≤ D := by omega

private theorem totalDegree_islandDriftPoly_le {d : ℕ} (M θ₁ θ₂ : ℝ) (i : Fin d) :
    (islandDriftPoly M θ₁ θ₂ i).totalDegree ≤ 1 := by
  dsimp only [islandDriftPoly]
  have hX : ∀ j : Fin d, (X j : MvPolynomial (Fin d) ℝ).totalDegree ≤ 1 := fun j =>
    (MvPolynomial.totalDegree_X j).le
  have hsumX : (∑ j : Fin d, (X j : MvPolynomial (Fin d) ℝ)).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => hX j)
  have h1 : ((∑ j : Fin d, (X j : MvPolynomial (Fin d) ℝ)) * C (1 / (d : ℝ))).totalDegree ≤ 1 := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, add_zero]
    exact hsumX
  have h2 : ((∑ j : Fin d, (X j : MvPolynomial (Fin d) ℝ)) * C (1 / (d : ℝ)) - X i).totalDegree ≤
      1 := (MvPolynomial.totalDegree_sub _ _).trans (max_le h1 (hX i))
  have h3 : (C M * ((∑ j : Fin d, X j) * C (1 / (d : ℝ)) - X i)).totalDegree ≤ 1 := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact h2
  have h4 : (C (θ₁ / 2) * (1 - X i : MvPolynomial (Fin d) ℝ)).totalDegree ≤ 1 := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact (MvPolynomial.totalDegree_sub _ _).trans
      (max_le (by simp [MvPolynomial.totalDegree_one]) (hX i))
  have h5 : (C (θ₂ / 2) * (X i : MvPolynomial (Fin d) ℝ)).totalDegree ≤ 1 := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact hX i
  exact (MvPolynomial.totalDegree_sub _ _).trans
    (max_le ((MvPolynomial.totalDegree_add _ _).trans (max_le h3 h4)) h5)

/-- Source: ethier_kurtz1986, ch. 4; nagylaki1992, ch. 6. -/
theorem islandDiffusionGenPoly_totalDegree_le {d D : ℕ} (M θ₁ θ₂ : ℝ) (ν : Fin d → ℕ)
    {f : MvPolynomial (Fin d) ℝ} (hf : f.totalDegree ≤ D) :
    (islandDiffusionGenPoly M θ₁ θ₂ ν f).totalDegree ≤ D := by
  dsimp only [islandDiffusionGenPoly]
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
    exact totalDegree_mul_pderiv_le (totalDegree_islandDriftPoly_le M θ₁ θ₂ i) hf i
  · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
    have hq : (C (1 / (2 * (ν i : ℝ))) *
        (X i * (1 - X i) : MvPolynomial (Fin d) ℝ)).totalDegree ≤ 2 := by
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have h1 : (X i : MvPolynomial (Fin d) ℝ).totalDegree ≤ 1 := (MvPolynomial.totalDegree_X i).le
      have h2 : (1 - X i : MvPolynomial (Fin d) ℝ).totalDegree ≤ 1 :=
        (MvPolynomial.totalDegree_sub _ _).trans
          (max_le (by simp [MvPolynomial.totalDegree_one]) h1)
      omega
    exact totalDegree_mul_pderiv2_le hq hf i

/-- Source: ethier_kurtz1986, ch. 4; nagylaki1992, ch. 6. -/
noncomputable def islandMomentMatrix {d : ℕ} (M θ₁ θ₂ : ℝ) (ν : Fin d → ℕ) (D : ℕ) :
    Matrix (MultiIdx d D) (MultiIdx d D) ℝ :=
  fun α β => polyCoords (islandDiffusionGenPoly M θ₁ θ₂ ν (multiMonom α)) β

/-- Source: ethier_kurtz1986, ch. 4; nagylaki1992, ch. 6. -/
theorem islandDiffusionGen_multiMonom_eq_mulVec {d D : ℕ} (M θ₁ θ₂ : ℝ) (ν : Fin d → ℕ)
    (α : MultiIdx d D) (x : Fin d → ℝ) :
    islandDiffusionGen M θ₁ θ₂ ν (multiMonom α) x =
      (islandMomentMatrix M θ₁ θ₂ ν D *ᵥ (fun β => eval x (multiMonom β))) α := by
  have hdeg_m : (multiMonom α).totalDegree ≤ D := by
    rw [multiMonom, MvPolynomial.totalDegree_monomial _ one_ne_zero,
      Finsupp.sum_fintype _ _ (by simp)]
    exact α.2
  have hdeg := islandDiffusionGenPoly_totalDegree_le M θ₁ θ₂ ν hdeg_m
  rw [← eval_islandDiffusionGenPoly, poly_eq_sum_multiMonom hdeg]
  simp only [map_sum, map_mul, eval_C, Matrix.mulVec, dotProduct, islandMomentMatrix]

/-- Source: ethier_kurtz1986, ch. 4; nagylaki1992, ch. 6. -/
noncomputable def islandMomentSemigroup {d : ℕ} (M θ₁ θ₂ : ℝ) (ν : Fin d → ℕ) (D : ℕ)
    (t : ℝ) (f : MvPolynomial (Fin d) ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ α : MultiIdx d D, polyCoords f α *
    (NormedSpace.exp (t • islandMomentMatrix M θ₁ θ₂ ν D) *ᵥ
      (fun β => eval x (multiMonom β))) α

private theorem multiIdx_nonempty (d D : ℕ) : Nonempty (MultiIdx d D) :=
  ⟨⟨fun _ => ⟨0, Nat.zero_lt_succ D⟩, by simp⟩⟩

private theorem norm_exp_sub_one_le {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (X : Matrix n n ℝ) :
    ‖NormedSpace.exp X - 1‖ ≤ ‖X‖ * Real.exp ‖X‖ := by
  have hsum : Summable fun k : ℕ => ((k ! : ℝ)⁻¹ : ℝ) • X ^ k :=
    (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) X).of_norm
  have htsum : NormedSpace.exp X = ∑' k : ℕ, ((k ! : ℝ)⁻¹ : ℝ) • X ^ k :=
    congrFun (NormedSpace.exp_eq_tsum ℝ) X
  rw [htsum, hsum.tsum_eq_zero_add]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul, add_sub_cancel_left]
  have hsum1 : Summable fun k : ℕ => ‖(((k + 1)! : ℝ)⁻¹ : ℝ) • X ^ (k + 1)‖ :=
    (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) X).comp_injective Nat.succ_injective
  have hsumR : Summable fun k : ℕ => ‖X‖ * (((k ! : ℝ)⁻¹ : ℝ) * ‖X‖ ^ k) :=
    ((NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) ‖X‖).of_norm).mul_left ‖X‖
  have hR : ‖X‖ * Real.exp ‖X‖ = ∑' k : ℕ, ‖X‖ * (((k ! : ℝ)⁻¹ : ℝ) * ‖X‖ ^ k) := by
    rw [Real.exp_eq_exp_ℝ, congrFun (NormedSpace.exp_eq_tsum ℝ) ‖X‖, tsum_mul_left]
    rfl
  rw [hR]
  refine (norm_tsum_le_tsum_norm hsum1).trans (hsum1.tsum_le_tsum (fun k => ?_) hsumR)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hpow : ‖X ^ (k + 1)‖ ≤ ‖X‖ ^ (k + 1) := norm_pow_le' X (Nat.succ_pos k)
  have hfac : ((k + 1)! : ℝ)⁻¹ ≤ (k ! : ℝ)⁻¹ :=
    inv_anti₀ (by positivity) (by exact_mod_cast Nat.factorial_le (Nat.le_succ k))
  calc (((k + 1)! : ℝ)⁻¹) * ‖X ^ (k + 1)‖
      ≤ (k ! : ℝ)⁻¹ * ‖X‖ ^ (k + 1) := mul_le_mul hfac hpow (norm_nonneg _) (by positivity)
    _ = ‖X‖ * ((k ! : ℝ)⁻¹ * ‖X‖ ^ k) := by rw [pow_succ]; ring

private theorem norm_exp_sub_one_sub_le {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (X : Matrix n n ℝ) :
    ‖NormedSpace.exp X - 1 - X‖ ≤ ‖X‖ ^ 2 * Real.exp ‖X‖ := by
  have hsum : Summable fun k : ℕ => ((k ! : ℝ)⁻¹ : ℝ) • X ^ k :=
    (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) X).of_norm
  have hsum1 : Summable fun k : ℕ => (((k + 1)! : ℝ)⁻¹ : ℝ) • X ^ (k + 1) :=
    hsum.comp_injective Nat.succ_injective
  have htsum : NormedSpace.exp X = ∑' k : ℕ, ((k ! : ℝ)⁻¹ : ℝ) • X ^ k :=
    congrFun (NormedSpace.exp_eq_tsum ℝ) X
  rw [htsum, hsum.tsum_eq_zero_add, hsum1.tsum_eq_zero_add]
  simp only [Nat.factorial_zero, zero_add, Nat.factorial_one, Nat.cast_one, inv_one, pow_zero,
    pow_one, one_smul, add_sub_cancel_left]
  have hsum2 : Summable fun k : ℕ => ‖(((k + 1 + 1)! : ℝ)⁻¹ : ℝ) • X ^ (k + 1 + 1)‖ :=
    (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) X).comp_injective
      (fun _ _ h => Nat.succ_injective (Nat.succ_injective h))
  have hsumR : Summable fun k : ℕ => ‖X‖ ^ 2 * (((k ! : ℝ)⁻¹ : ℝ) * ‖X‖ ^ k) :=
    ((NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) ‖X‖).of_norm).mul_left (‖X‖ ^ 2)
  have hR : ‖X‖ ^ 2 * Real.exp ‖X‖ = ∑' k : ℕ, ‖X‖ ^ 2 * (((k ! : ℝ)⁻¹ : ℝ) * ‖X‖ ^ k) := by
    rw [Real.exp_eq_exp_ℝ, congrFun (NormedSpace.exp_eq_tsum ℝ) ‖X‖, tsum_mul_left]
    rfl
  rw [hR]
  refine (norm_tsum_le_tsum_norm hsum2).trans (hsum2.tsum_le_tsum (fun k => ?_) hsumR)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hpow : ‖X ^ (k + 1 + 1)‖ ≤ ‖X‖ ^ (k + 1 + 1) := norm_pow_le' X (Nat.succ_pos _)
  have hfac : ((k + 1 + 1)! : ℝ)⁻¹ ≤ (k ! : ℝ)⁻¹ :=
    inv_anti₀ (by positivity) (by exact_mod_cast Nat.factorial_le (by omega))
  calc (((k + 1 + 1)! : ℝ)⁻¹) * ‖X ^ (k + 1 + 1)‖
      ≤ (k ! : ℝ)⁻¹ * ‖X‖ ^ (k + 1 + 1) := mul_le_mul hfac hpow (norm_nonneg _) (by positivity)
    _ = ‖X‖ ^ 2 * ((k ! : ℝ)⁻¹ * ‖X‖ ^ k) := by rw [pow_succ, pow_succ]; ring

private theorem abs_mulVec_le_norm {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (A : Matrix n n ℝ) (v : n → ℝ) {B : ℝ} (hv : ∀ j, |v j| ≤ B) (i : n) :
    |(A *ᵥ v) i| ≤ ‖A‖ * B := by
  have hB : 0 ≤ B := (abs_nonneg (v (Classical.arbitrary n))).trans (hv _)
  have hrow : ∑ j, |A i j| ≤ ‖A‖ := by
    rw [Matrix.linfty_opNorm_def]
    have hle := Finset.le_sup (f := fun r => ∑ j, ‖A r j‖₊) (mem_univ i)
    have hcoe : ((∑ j, ‖A i j‖₊ : NNReal) : ℝ) ≤
        ((Finset.univ.sup fun r => ∑ j, ‖A r j‖₊ : NNReal) : ℝ) :=
      NNReal.coe_le_coe.mpr hle
    simpa [NNReal.coe_sum, Real.norm_eq_abs] using hcoe
  calc |(A *ᵥ v) i| = |∑ j, A i j * v j| := rfl
    _ ≤ ∑ j, |A i j * v j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |A i j| * B := Finset.sum_le_sum fun j _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _)
    _ = (∑ j, |A i j|) * B := (Finset.sum_mul _ _ _).symm
    _ ≤ ‖A‖ * B := mul_le_mul_of_nonneg_right hrow hB

private theorem exp_smul_pow {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (h : ℝ) (m : ℕ) :
    (NormedSpace.exp (h • A)) ^ m = NormedSpace.exp (((m : ℝ) * h) • A) := by
  rw [mul_smul, Nat.cast_smul_eq_nsmul, Matrix.exp_nsmul]

/-- Source: ethier_kurtz1986, ch. 4; nagylaki1992, ch. 6. -/
theorem islandWF_momentSemigroup_error_le {d D : ℕ} (hd : 0 < d) {M θ₁ θ₂ : ℝ}
    (hM : 0 ≤ M) (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 ≤ θ₂)
    {ν : Fin d → ℕ} (hν : ∀ i, 0 < ν i)
    {f : MvPolynomial (Fin d) ℝ} (hf : f.totalDegree ≤ D) {t : ℝ} (ht : 0 ≤ t) :
    ∃ K ≥ 0, ∀ᶠ N in atTop, ∀ k : IslandState d ν N,
      |(islandWFChain M θ₁ θ₂ ν N).expectN ⌊t * (N : ℝ)⌋₊
          (fun k' => eval (islandGrid k') f) k -
        islandMomentSemigroup M θ₁ θ₂ ν D t f (islandGrid k)| ≤
        K / (N : ℝ) := by
  let : Nonempty (MultiIdx d D) := multiIdx_nonempty d D
  let A : Matrix (MultiIdx d D) (MultiIdx d D) ℝ := islandMomentMatrix M θ₁ θ₂ ν D
  have hgen : ∀ α : MultiIdx d D, ∃ C ≥ 0, ∀ᶠ N in atTop, ∀ k : IslandState d ν N,
      |(N : ℝ) * ((islandWFChain M θ₁ θ₂ ν N).expect
          (fun k' => eval (islandGrid k') (multiMonom α)) k -
          eval (islandGrid k) (multiMonom α)) -
        islandDiffusionGen M θ₁ θ₂ ν (multiMonom α) (islandGrid k)| ≤ C / (N : ℝ) :=
    fun α => islandWF_generatorError_le hd hM hθ₁ hθ₂ hν (multiMonom α)
  choose Cα hCα0 hCα using hgen
  let Cmax : ℝ := ∑ α : MultiIdx d D, Cα α
  have hCmax0 : 0 ≤ Cmax := Finset.sum_nonneg fun α _ => hCα0 α
  have hCα_all : ∀ᶠ N in atTop, ∀ (α : MultiIdx d D) (k : IslandState d ν N),
      |(N : ℝ) * ((islandWFChain M θ₁ θ₂ ν N).expect
          (fun k' => eval (islandGrid k') (multiMonom α)) k -
          eval (islandGrid k) (multiMonom α)) -
        (A *ᵥ (fun β => eval (islandGrid k) (multiMonom β))) α| ≤ Cmax / (N : ℝ) := by
    have hfin : ∀ᶠ N in atTop, ∀ α : MultiIdx d D, ∀ k : IslandState d ν N,
        |(N : ℝ) * ((islandWFChain M θ₁ θ₂ ν N).expect
            (fun k' => eval (islandGrid k') (multiMonom α)) k -
            eval (islandGrid k) (multiMonom α)) -
          islandDiffusionGen M θ₁ θ₂ ν (multiMonom α) (islandGrid k)| ≤ Cα α / (N : ℝ) :=
      Filter.eventually_all.mpr hCα
    filter_upwards [hfin, eventually_ge_atTop 1] with N hN hN1 α k
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    rw [← islandDiffusionGen_multiMonom_eq_mulVec]
    exact (hN α k).trans (div_le_div_of_nonneg_right
      (Finset.single_le_sum (fun β _ => hCα0 β) (mem_univ α)) hNpos.le)
  let csum : ℝ := ∑ α : MultiIdx d D, |polyCoords f α|
  have hcsum0 : 0 ≤ csum := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let Cstep : ℝ := Cmax + ‖A‖ ^ 2 * Real.exp ‖A‖
  have hCstep0 : 0 ≤ Cstep := by dsimp [Cstep]; positivity
  let K : ℝ := csum * (t * Real.exp (t * ‖A‖) * Cstep +
    Real.exp (t * ‖A‖) * (‖A‖ * Real.exp ‖A‖))
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  filter_upwards [hCα_all, eventually_ge_atTop 1] with N hN hN1 k
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN1r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  let ch := islandWFChain M θ₁ θ₂ ν N
  let m : ℕ := ⌊t * (N : ℝ)⌋₊
  let h : ℝ := 1 / (N : ℝ)
  let E : Matrix (MultiIdx d D) (MultiIdx d D) ℝ := NormedSpace.exp (h • A)
  let Φ : IslandState d ν N → MultiIdx d D → ℝ := fun k' α => eval (islandGrid k') (multiMonom α)
  let δ : IslandState d ν N → MultiIdx d D → ℝ := fun k' α =>
    ch.expect (fun k'' => Φ k'' α) k' - (E *ᵥ Φ k') α
  have hΦ1 : ∀ k' α, |Φ k' α| ≤ 1 := fun k' α =>
    abs_eval_multiMonom_le_one α (islandGrid_mem_unitCube hν hN1 k')
  have hδ_le : ∀ k' α, |δ k' α| ≤ Cstep / (N : ℝ) ^ 2 := by
    intro k' α
    have hsplit : δ k' α =
        h * ((N : ℝ) * (ch.expect (fun k'' => Φ k'' α) k' - Φ k' α) - (A *ᵥ Φ k') α) -
          ((E - 1 - h • A) *ᵥ Φ k') α := by
      have h1 : (E *ᵥ Φ k') α = ((E - 1 - h • A) *ᵥ Φ k') α + Φ k' α + h * (A *ᵥ Φ k') α := by
        simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul]
        ring
      have hhN : h * (N : ℝ) = 1 := by dsimp [h]; field_simp
      dsimp only [δ]
      rw [h1]
      linear_combination (-(ch.expect (fun k'' => Φ k'' α) k' - Φ k' α)) * hhN
    rw [hsplit]
    refine (abs_sub _ _).trans ?_
    have ha : |h * ((N : ℝ) * (ch.expect (fun k'' => Φ k'' α) k' - Φ k' α) - (A *ᵥ Φ k') α)| ≤
        Cmax / (N : ℝ) ^ 2 := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ h)]
      calc h * |(N : ℝ) * (ch.expect (fun k'' => Φ k'' α) k' - Φ k' α) - (A *ᵥ Φ k') α|
          ≤ h * (Cmax / (N : ℝ)) := mul_le_mul_of_nonneg_left (hN α k') (by positivity)
        _ = Cmax / (N : ℝ) ^ 2 := by dsimp [h]; ring
    have hb : |((E - 1 - h • A) *ᵥ Φ k') α| ≤ ‖A‖ ^ 2 * Real.exp ‖A‖ / (N : ℝ) ^ 2 := by
      have hnorm : ‖h • A‖ = h * ‖A‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hh1 : h ≤ 1 := div_le_one_of_le₀ hN1r hNpos.le
      have hleA : ‖h • A‖ ≤ ‖A‖ := by
        rw [hnorm]
        exact mul_le_of_le_one_left (norm_nonneg _) hh1
      calc |((E - 1 - h • A) *ᵥ Φ k') α|
          ≤ ‖E - 1 - h • A‖ * 1 := abs_mulVec_le_norm (E - 1 - h • A) (Φ k') (hΦ1 k') α
        _ = ‖E - 1 - h • A‖ := mul_one _
        _ ≤ ‖h • A‖ ^ 2 * Real.exp ‖h • A‖ := norm_exp_sub_one_sub_le (h • A)
        _ ≤ (h * ‖A‖) ^ 2 * Real.exp ‖A‖ := by
            rw [hnorm]
            exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by rwa [hnorm] at hleA))
              (sq_nonneg _)
        _ = ‖A‖ ^ 2 * Real.exp ‖A‖ / (N : ℝ) ^ 2 := by dsimp [h]; ring
    have hsum_eq : Cmax / (N : ℝ) ^ 2 + ‖A‖ ^ 2 * Real.exp ‖A‖ / (N : ℝ) ^ 2 =
        Cstep / (N : ℝ) ^ 2 := by dsimp [Cstep]; ring
    linarith
  let u : ℕ → MultiIdx d D → ℝ := fun r α => ch.expectN r (fun k' => Φ k' α) k
  have htel : ∀ α, u m α - (E ^ m *ᵥ Φ k) α =
      ∑ r ∈ Finset.range m,
        (E ^ (m - 1 - r) *ᵥ (fun β => ch.expectN r (fun k' => δ k' β) k)) α := by
    have hstep : ∀ r : ℕ, r < m →
        (E ^ (m - (r + 1)) *ᵥ u (r + 1)) - (E ^ (m - r) *ᵥ u r) =
        E ^ (m - 1 - r) *ᵥ (fun β => ch.expectN r (fun k' => δ k' β) k) := by
      intro r hr
      have hpow : E ^ (m - r) = E ^ (m - 1 - r) * E := by
        have hsub : m - r = (m - 1 - r) + 1 := by omega
        rw [hsub, pow_succ]
      have hsub2 : m - (r + 1) = m - 1 - r := by omega
      rw [hpow, hsub2, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_sub]
      congr 1
      funext β
      simp only [Pi.sub_apply, u, ch.expectN_succ', δ]
      have hlin : ch.expectN r (fun k' => ch.expect (fun k'' => Φ k'' β) k' - (E *ᵥ Φ k') β) k =
          ch.expectN r (fun k' => ch.expect (fun k'' => Φ k'' β) k') k -
            (E *ᵥ (fun γ => ch.expectN r (fun k' => Φ k' γ) k)) β := by
        simp only [ch.expectN_apply, mul_sub, sum_sub_distrib, Matrix.mulVec, dotProduct]
        congr 1
        simp_rw [mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun k' _ => by ring
      exact hlin.symm
    have hvec : u m - E ^ m *ᵥ Φ k =
        ∑ r ∈ Finset.range m,
          E ^ (m - 1 - r) *ᵥ (fun β => ch.expectN r (fun k' => δ k' β) k) := by
      have hsum_tel : ∑ r ∈ Finset.range m,
          ((E ^ (m - (r + 1)) *ᵥ u (r + 1)) - (E ^ (m - r) *ᵥ u r)) =
          (E ^ (m - m) *ᵥ u m) - (E ^ (m - 0) *ᵥ u 0) :=
        Finset.sum_range_sub (fun r => E ^ (m - r) *ᵥ u r) m
      rw [Finset.sum_congr rfl fun r hr => (hstep r (mem_range.mp hr)).symm, hsum_tel]
      have hu0 : u 0 = Φ k := by funext β; simp [u]
      simp [hu0]
    intro α
    have := congrFun hvec α
    simpa only [Pi.sub_apply, Finset.sum_apply] using this
  have hmN : (m : ℝ) * h ≤ t := by
    dsimp only [m, h]
    have hfl : (⌊t * (N : ℝ)⌋₊ : ℝ) ≤ t * (N : ℝ) := Nat.floor_le (by positivity)
    calc (⌊t * (N : ℝ)⌋₊ : ℝ) * (1 / (N : ℝ)) ≤ (t * (N : ℝ)) * (1 / (N : ℝ)) := by gcongr
      _ = t := by field_simp
  have hEpow_norm : ∀ r : ℕ, r < m → ‖E ^ (m - 1 - r)‖ ≤ Real.exp (t * ‖A‖) := by
    intro r hr
    rw [exp_smul_pow]
    have h1 : ‖(((m - 1 - r : ℕ) : ℝ) * h) • A‖ ≤ t * ‖A‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hle : ((m - 1 - r : ℕ) : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast (Nat.sub_le (m - 1) r).trans (Nat.sub_le m 1)
      have hprod : ((m - 1 - r : ℕ) : ℝ) * h ≤ t :=
        (mul_le_mul_of_nonneg_right hle (by positivity)).trans hmN
      exact mul_le_mul_of_nonneg_right hprod (norm_nonneg _)
    exact (LinearAlgebra.Spectral.norm_exp_le _).trans (Real.exp_le_exp.mpr h1)
  have hEm_diff : ∀ α, |u m α - (E ^ m *ᵥ Φ k) α| ≤
      t * Real.exp (t * ‖A‖) * Cstep / (N : ℝ) := by
    intro α
    rw [htel α]
    calc |∑ r ∈ Finset.range m,
          (E ^ (m - 1 - r) *ᵥ (fun β => ch.expectN r (fun k' => δ k' β) k)) α|
        ≤ ∑ r ∈ Finset.range m,
            |(E ^ (m - 1 - r) *ᵥ (fun β => ch.expectN r (fun k' => δ k' β) k)) α| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r ∈ Finset.range m, (Real.exp (t * ‖A‖) * (Cstep / (N : ℝ) ^ 2)) := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hβ : ∀ β, |ch.expectN r (fun k' => δ k' β) k| ≤ Cstep / (N : ℝ) ^ 2 := fun β =>
            ch.abs_expectN_le r (fun k' => hδ_le k' β) k
          exact (abs_mulVec_le_norm _ _ hβ α).trans
            (mul_le_mul_of_nonneg_right (hEpow_norm r (mem_range.mp hr)) (by positivity))
      _ = ((m : ℝ) * h) * Real.exp (t * ‖A‖) * Cstep / (N : ℝ) := by
          simp only [sum_const, card_range, nsmul_eq_mul, h]
          ring
      _ ≤ t * Real.exp (t * ‖A‖) * Cstep / (N : ℝ) := by gcongr
  have htime_diff : ∀ α, |(E ^ m *ᵥ Φ k) α -
      (NormedSpace.exp (t • A) *ᵥ Φ k) α| ≤
      Real.exp (t * ‖A‖) * (‖A‖ * Real.exp ‖A‖) / (N : ℝ) := by
    intro α
    rw [exp_smul_pow]
    have hdt0 : 0 ≤ t - (m : ℝ) * h := by linarith
    have hdt1 : t - (m : ℝ) * h ≤ h := by
      dsimp only [m, h]
      have hlt : t * (N : ℝ) < (⌊t * (N : ℝ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      have hdiv : (t * (N : ℝ)) / (N : ℝ) < ((⌊t * (N : ℝ)⌋₊ : ℝ) + 1) / (N : ℝ) :=
        div_lt_div_of_pos_right hlt hNpos
      have hsimp : t * (N : ℝ) / (N : ℝ) = t := by field_simp
      rw [hsimp] at hdiv
      have hrhs : ((⌊t * (N : ℝ)⌋₊ : ℝ) + 1) / (N : ℝ) =
          (⌊t * (N : ℝ)⌋₊ : ℝ) * (1 / (N : ℝ)) + 1 / (N : ℝ) := by ring
      linarith
    have hsplit : NormedSpace.exp (t • A) - NormedSpace.exp (((m : ℝ) * h) • A) =
        NormedSpace.exp (((m : ℝ) * h) • A) * (NormedSpace.exp ((t - (m : ℝ) * h) • A) - 1) := by
      have hadd : t • A = ((m : ℝ) * h) • A + (t - (m : ℝ) * h) • A := by
        rw [← add_smul]; congr 1; ring
      have hcomm : Commute (((m : ℝ) * h) • A) ((t - (m : ℝ) * h) • A) :=
        ((Commute.refl A).smul_left _).smul_right _
      rw [hadd, Matrix.exp_add_of_commute _ _ hcomm, mul_sub, mul_one]
    have hvec : (E ^ m *ᵥ Φ k) α - (NormedSpace.exp (t • A) *ᵥ Φ k) α =
        -((NormedSpace.exp (t • A) - NormedSpace.exp (((m : ℝ) * h) • A)) *ᵥ Φ k) α := by
      rw [exp_smul_pow, Matrix.sub_mulVec, Pi.sub_apply]; ring
    rw [← exp_smul_pow, hvec, abs_neg, hsplit]
    have hn1 : ‖NormedSpace.exp (((m : ℝ) * h) • A)‖ ≤ Real.exp (t * ‖A‖) := by
      refine (LinearAlgebra.Spectral.norm_exp_le _).trans (Real.exp_le_exp.mpr ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right hmN (norm_nonneg _)
    have hdt_le1 : t - (m : ℝ) * h ≤ 1 := hdt1.trans (div_le_one_of_le₀ hN1r hNpos.le)
    have hn2 : ‖NormedSpace.exp ((t - (m : ℝ) * h) • A) - 1‖ ≤
        (‖A‖ * Real.exp ‖A‖) / (N : ℝ) := by
      have hn : ‖(t - (m : ℝ) * h) • A‖ = (t - (m : ℝ) * h) * ‖A‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hdt0]
      calc ‖NormedSpace.exp ((t - (m : ℝ) * h) • A) - 1‖
          ≤ ‖(t - (m : ℝ) * h) • A‖ * Real.exp ‖(t - (m : ℝ) * h) • A‖ :=
            norm_exp_sub_one_le _
        _ ≤ (h * ‖A‖) * Real.exp ‖A‖ := by
            rw [hn]
            exact mul_le_mul (mul_le_mul_of_nonneg_right hdt1 (norm_nonneg _))
              (Real.exp_le_exp.mpr (mul_le_of_le_one_left (norm_nonneg _) hdt_le1))
              (Real.exp_nonneg _) (by positivity)
        _ = (‖A‖ * Real.exp ‖A‖) / (N : ℝ) := by dsimp [h]; ring
    calc |((NormedSpace.exp (((m : ℝ) * h) • A) *
          (NormedSpace.exp ((t - (m : ℝ) * h) • A) - 1)) *ᵥ Φ k) α|
        ≤ ‖NormedSpace.exp (((m : ℝ) * h) • A) *
            (NormedSpace.exp ((t - (m : ℝ) * h) • A) - 1)‖ * 1 :=
          abs_mulVec_le_norm _ (Φ k) (hΦ1 k) α
      _ ≤ ‖NormedSpace.exp (((m : ℝ) * h) • A)‖ *
            ‖NormedSpace.exp ((t - (m : ℝ) * h) • A) - 1‖ := by
          rw [mul_one]; exact norm_mul_le _ _
      _ ≤ Real.exp (t * ‖A‖) * ((‖A‖ * Real.exp ‖A‖) / (N : ℝ)) :=
          mul_le_mul hn1 hn2 (norm_nonneg _) (Real.exp_nonneg _)
      _ = Real.exp (t * ‖A‖) * (‖A‖ * Real.exp ‖A‖) / (N : ℝ) := by ring
  have hα_total : ∀ α, |u m α - (NormedSpace.exp (t • A) *ᵥ Φ k) α| ≤
      (t * Real.exp (t * ‖A‖) * Cstep + Real.exp (t * ‖A‖) * (‖A‖ * Real.exp ‖A‖)) / (N : ℝ) := by
    intro α
    have htri := abs_add_le (u m α - (E ^ m *ᵥ Φ k) α)
      ((E ^ m *ᵥ Φ k) α - (NormedSpace.exp (t • A) *ᵥ Φ k) α)
    have hsub : u m α - (E ^ m *ᵥ Φ k) α +
        ((E ^ m *ᵥ Φ k) α - (NormedSpace.exp (t • A) *ᵥ Φ k) α) =
        u m α - (NormedSpace.exp (t • A) *ᵥ Φ k) α := by ring
    rw [hsub] at htri
    calc |u m α - (NormedSpace.exp (t • A) *ᵥ Φ k) α|
        ≤ t * Real.exp (t * ‖A‖) * Cstep / (N : ℝ) +
            Real.exp (t * ‖A‖) * (‖A‖ * Real.exp ‖A‖) / (N : ℝ) :=
          htri.trans (add_le_add (hEm_diff α) (htime_diff α))
      _ = (t * Real.exp (t * ‖A‖) * Cstep +
            Real.exp (t * ‖A‖) * (‖A‖ * Real.exp ‖A‖)) / (N : ℝ) := by ring
  have hf_exp : ch.expectN m (fun k' => eval (islandGrid k') f) k =
      ∑ α : MultiIdx d D, polyCoords f α * u m α := by
    have hfeval : ∀ k', eval (islandGrid k') f = ∑ α : MultiIdx d D, polyCoords f α * Φ k' α := by
      intro k'
      conv_lhs => rw [poly_eq_sum_multiMonom hf]
      simp only [map_sum, map_mul, eval_C, Φ]
    simp_rw [ch.expectN_apply, hfeval, mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [u, ch.expectN_apply, mul_sum]
    exact Finset.sum_congr rfl fun k' _ => by ring
  change |ch.expectN m (fun k' => eval (islandGrid k') f) k -
    islandMomentSemigroup M θ₁ θ₂ ν D t f (islandGrid k)| ≤ K / (N : ℝ)
  rw [hf_exp]
  dsimp only [islandMomentSemigroup]
  rw [← sum_sub_distrib]
  calc |∑ α : MultiIdx d D,
        (polyCoords f α * u m α - polyCoords f α * (NormedSpace.exp (t • A) *ᵥ Φ k) α)|
      ≤ ∑ α : MultiIdx d D,
          |polyCoords f α * (u m α - (NormedSpace.exp (t • A) *ᵥ Φ k) α)| := by
        refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ => ?_)
        rw [mul_sub]
    _ ≤ ∑ α : MultiIdx d D, |polyCoords f α| *
          ((t * Real.exp (t * ‖A‖) * Cstep +
            Real.exp (t * ‖A‖) * (‖A‖ * Real.exp ‖A‖)) / (N : ℝ)) := by
        refine Finset.sum_le_sum fun α _ => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hα_total α) (abs_nonneg _)
    _ = K / (N : ℝ) := by
        rw [← sum_mul]
        dsimp only [K, csum]
        ring

/-- Source: ethier_kurtz1986, ch. 4; nagylaki1992, ch. 6. -/
theorem islandWF_momentSemigroup_tendsto {d D : ℕ} (hd : 0 < d) {M θ₁ θ₂ : ℝ}
    (hM : 0 ≤ M) (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 ≤ θ₂)
    {ν : Fin d → ℕ} (hν : ∀ i, 0 < ν i)
    {f : MvPolynomial (Fin d) ℝ} (hf : f.totalDegree ≤ D) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun N : ℕ => ⨆ k : IslandState d ν N,
      |(islandWFChain M θ₁ θ₂ ν N).expectN ⌊t * (N : ℝ)⌋₊
          (fun k' => eval (islandGrid k') f) k -
        islandMomentSemigroup M θ₁ θ₂ ν D t f (islandGrid k)|)
      atTop (𝓝 0) := by
  obtain ⟨K, hK, hbound⟩ := islandWF_momentSemigroup_error_le hd hM hθ₁ hθ₂ hν hf ht
  refine squeeze_zero' (Eventually.of_forall fun N => Real.iSup_nonneg fun _ => abs_nonneg _)
    ?_ (tendsto_const_div_atTop_nhds_zero_nat K)
  filter_upwards [hbound, eventually_ge_atTop 1] with N hN hN1
  exact Real.iSup_le (fun k => hN k) (by positivity)

end InteractingIsland

section HaploidTwoLocus

/-- Source: durrett2008, ch. 8; ewens2004, ch. 5. -/
abbrev Gamete := Fin 2 × Fin 2

/-- Source: durrett2008, ch. 8; ewens2004, ch. 5. -/
abbrev Simplex4 (N : ℕ) :=
  ↥(Finset.piAntidiag (Finset.univ : Finset Gamete) N)

/-- Source: durrett2008, ch. 8. -/
theorem Simplex4.sum {N : ℕ} (k : Simplex4 N) : ∑ g : Gamete, k.val g = N :=
  (Finset.mem_piAntidiag.mp k.property).1

/-- Source: durrett2008, ch. 8. -/
theorem Simplex4.sum_real {N : ℕ} (k : Simplex4 N) :
    ∑ g : Gamete, (k.val g : ℝ) = (N : ℝ) := by
  exact_mod_cast k.sum

/-- Source: durrett2008, ch. 8; ewens2004, ch. 5. -/
noncomputable def gameteGrid {N : ℕ} (k : Simplex4 N) : Gamete → ℝ :=
  fun g => (k.val g : ℝ) / (N : ℝ)

/-- Source: durrett2008, ch. 8. -/
theorem gameteGrid_mem_simplex {N : ℕ} (hN : 1 ≤ N) (k : Simplex4 N) :
    gameteGrid k ∈ gameteSimplex 2 2 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨fun g => by dsimp [gameteGrid]; positivity, ?_⟩
  dsimp only [gameteGrid]
  rw [← Finset.sum_div, k.sum_real, div_self hN0]

/-- Source: durrett2008, ch. 8. -/
theorem gameteGrid_mem_unitCube {N : ℕ} (hN : 1 ≤ N) (k : Simplex4 N) :
    gameteGrid k ∈ unitCube Gamete := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  intro g
  refine ⟨by dsimp [gameteGrid]; positivity, ?_⟩
  dsimp only [gameteGrid]
  rw [div_le_one hNpos]
  have hle : k.val g ≤ N :=
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ g)).trans_eq k.sum
  exact_mod_cast hle

/-- Source: durrett2008, Thm 8.6, pp. 322–323. -/
def recombSign (g : Gamete) : ℝ :=
  durrettRecombinationSign g

/-- Source: durrett2008, Thm 8.6, pp. 322–323. -/
def gameteLD (x : Gamete → ℝ) : ℝ :=
  durrettFourGameteLD x

/-- Source: durrett2008, ch. 8. -/
def gameteMargA (x : Gamete → ℝ) (a : Fin 2) : ℝ :=
  ∑ b : Fin 2, x (a, b)

/-- Source: durrett2008, ch. 8. -/
def gameteMargB (x : Gamete → ℝ) (b : Fin 2) : ℝ :=
  ∑ a : Fin 2, x (a, b)

/-- Source: durrett2008, ch. 8; ewens2004, ch. 5. -/
def twoLocusMutStep (uA uB : ℝ) (πA πB : Fin 2 → ℝ) (x : Gamete → ℝ) (g : Gamete) : ℝ :=
  (1 - uA) * (1 - uB) * x g +
    uA * (1 - uB) * πA g.1 * gameteMargB x g.2 +
    (1 - uA) * uB * πB g.2 * gameteMargA x g.1 +
    uA * uB * πA g.1 * πB g.2

/-- Source: durrett2008, ch. 8; ewens2004, ch. 5. -/
def twoLocusRecombStep (r : ℝ) (x : Gamete → ℝ) (g : Gamete) : ℝ :=
  (1 - r) * x g + r * gameteMargA x g.1 * gameteMargB x g.2

/-- Source: durrett2008, Thm 8.6, pp. 322–323. -/
theorem twoLocusRecombStep_eq_sub_ld (r : ℝ) {x : Gamete → ℝ} (hx : ∑ g, x g = 1) (g : Gamete) :
    twoLocusRecombStep r x g = x g - r * recombSign g * gameteLD x := by
  have hx11 : x (1, 1) = 1 - x (0, 0) - x (0, 1) - x (1, 0) := by
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two] at hx
    linarith
  obtain ⟨a, b⟩ := g
  fin_cases a <;> fin_cases b <;>
    norm_num [twoLocusRecombStep, recombSign, durrettRecombinationSign, gameteLD,
      durrettFourGameteLD, gameteMargA, gameteMargB, Fin.sum_univ_two, hx11] <;> ring

private theorem gameteMargA_sum {x : Gamete → ℝ} (hx : ∑ g, x g = 1) :
    ∑ a : Fin 2, gameteMargA x a = 1 := by
  simpa only [gameteMargA, ← Fintype.sum_prod_type] using hx

private theorem gameteMargB_sum {x : Gamete → ℝ} (hx : ∑ g, x g = 1) :
    ∑ b : Fin 2, gameteMargB x b = 1 := by
  simp only [gameteMargB]
  rw [Finset.sum_comm, ← Fintype.sum_prod_type]
  exact hx

private theorem gameteMargA_nonneg {x : Gamete → ℝ} (hx : ∀ g, 0 ≤ x g) (a : Fin 2) :
    0 ≤ gameteMargA x a :=
  Finset.sum_nonneg fun b _ => hx (a, b)

private theorem gameteMargB_nonneg {x : Gamete → ℝ} (hx : ∀ g, 0 ≤ x g) (b : Fin 2) :
    0 ≤ gameteMargB x b :=
  Finset.sum_nonneg fun a _ => hx (a, b)

/-- Source: durrett2008, ch. 8. -/
theorem twoLocusMutStep_mem_simplex {uA uB : ℝ} (huA0 : 0 ≤ uA) (huA1 : uA ≤ 1)
    (huB0 : 0 ≤ uB) (huB1 : uB ≤ 1) {πA πB : Fin 2 → ℝ}
    (hπA0 : ∀ a, 0 ≤ πA a) (hπA1 : ∑ a, πA a = 1)
    (hπB0 : ∀ b, 0 ≤ πB b) (hπB1 : ∑ b, πB b = 1)
    {x : Gamete → ℝ} (hx : x ∈ gameteSimplex 2 2) :
    twoLocusMutStep uA uB πA πB x ∈ gameteSimplex 2 2 := by
  refine ⟨fun g => ?_, ?_⟩
  · dsimp only [twoLocusMutStep]
    have h1 : 0 ≤ (1 - uA) * (1 - uB) * x g :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (hx.1 g)
    have h2 : 0 ≤ uA * (1 - uB) * πA g.1 * gameteMargB x g.2 :=
      mul_nonneg (mul_nonneg (mul_nonneg huA0 (by linarith)) (hπA0 g.1))
        (gameteMargB_nonneg hx.1 g.2)
    have h3 : 0 ≤ (1 - uA) * uB * πB g.2 * gameteMargA x g.1 :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith) huB0) (hπB0 g.2))
        (gameteMargA_nonneg hx.1 g.1)
    have h4 : 0 ≤ uA * uB * πA g.1 * πB g.2 :=
      mul_nonneg (mul_nonneg (mul_nonneg huA0 huB0) (hπA0 g.1)) (hπB0 g.2)
    linarith
  · dsimp only [twoLocusMutStep]
    simp only [sum_add_distrib, ← mul_sum]
    have hs1 : ∑ g : Gamete, x g = 1 := hx.2
    have hs2 : ∑ g : Gamete, uA * (1 - uB) * πA g.1 * gameteMargB x g.2 = uA * (1 - uB) := by
      rw [Fintype.sum_prod_type]
      simp_rw [← mul_sum, gameteMargB_sum hx.2, mul_one, mul_assoc, ← mul_sum, hπA1, mul_one]
    have hs3 : ∑ g : Gamete, (1 - uA) * uB * πB g.2 * gameteMargA x g.1 = (1 - uA) * uB := by
      rw [Fintype.sum_prod_type]
      have hre : ∀ a : Fin 2, ∑ b : Fin 2, (1 - uA) * uB * πB b * gameteMargA x a =
          (1 - uA) * uB * gameteMargA x a * ∑ b : Fin 2, πB b := by
        intro a; rw [mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
      simp_rw [hre, hπB1, mul_one, ← mul_sum, gameteMargA_sum hx.2, mul_one]
    have hs4 : ∑ g : Gamete, uA * uB * πA g.1 * πB g.2 = uA * uB := by
      rw [Fintype.sum_prod_type]
      simp_rw [← mul_sum, hπB1, mul_one, mul_assoc, ← mul_sum, hπA1, mul_one]
    rw [hs1, hs2, hs3, hs4]
    ring

/-- Source: durrett2008, ch. 8. -/
theorem twoLocusRecombStep_mem_simplex {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {x : Gamete → ℝ} (hx : x ∈ gameteSimplex 2 2) :
    twoLocusRecombStep r x ∈ gameteSimplex 2 2 := by
  refine ⟨fun g => ?_, ?_⟩
  · dsimp only [twoLocusRecombStep]
    exact add_nonneg (mul_nonneg (by linarith) (hx.1 g))
      (mul_nonneg (mul_nonneg hr0 (gameteMargA_nonneg hx.1 g.1)) (gameteMargB_nonneg hx.1 g.2))
  · dsimp only [twoLocusRecombStep]
    rw [sum_add_distrib, ← mul_sum, hx.2, mul_one, Fintype.sum_prod_type]
    have hs : ∑ a : Fin 2, ∑ b : Fin 2, r * gameteMargA x a * gameteMargB x b = r := by
      simp_rw [← mul_sum, gameteMargB_sum hx.2, mul_one, ← mul_sum, gameteMargA_sum hx.2, mul_one]
    rw [hs]
    ring

/-- Source: durrett2008, ch. 8; ewens2004, ch. 5. -/
noncomputable def twoLocusStepProb (θA θB ρ : ℝ) (πA πB : Fin 2 → ℝ) (N : ℕ)
    (x : Gamete → ℝ) : Gamete → ℝ :=
  twoLocusRecombStep (min 1 (max 0 (ρ / (N : ℝ))))
    (twoLocusMutStep (min 1 (max 0 (θA / (N : ℝ))))
      (min 1 (max 0 (θB / (N : ℝ)))) πA πB x)

/-- Source: durrett2008, ch. 8. -/
theorem twoLocusStepProb_mem_simplex (θA θB ρ : ℝ) {πA πB : Fin 2 → ℝ}
    (hπA0 : ∀ a, 0 ≤ πA a) (hπA1 : ∑ a, πA a = 1)
    (hπB0 : ∀ b, 0 ≤ πB b) (hπB1 : ∑ b, πB b = 1)
    (N : ℕ) {x : Gamete → ℝ} (hx : x ∈ gameteSimplex 2 2) :
    twoLocusStepProb θA θB ρ πA πB N x ∈ gameteSimplex 2 2 :=
  twoLocusRecombStep_mem_simplex
    (le_min zero_le_one (le_max_left _ _)) (min_le_left _ _)
    (twoLocusMutStep_mem_simplex
      (le_min zero_le_one (le_max_left _ _)) (min_le_left _ _)
      (le_min zero_le_one (le_max_left _ _)) (min_le_left _ _)
      hπA0 hπA1 hπB0 hπB1 hx)

/-- Source: durrett2008, ch. 8; ewens2004, ch. 5. -/
noncomputable def multinomProb (N : ℕ) (p : Gamete → ℝ) (k : Simplex4 N) : ℝ :=
  (Nat.multinomial (Finset.univ : Finset Gamete) k.val : ℝ) * ∏ g : Gamete, p g ^ k.val g

/-- Source: durrett2008, ch. 8. -/
theorem multinomProb_nonneg {N : ℕ} {p : Gamete → ℝ} (hp : N = 0 ∨ ∀ g, 0 ≤ p g)
    (k : Simplex4 N) :
    0 ≤ multinomProb N p k := by
  rcases hp with rfl | hp
  · have hk0 : ∀ g, k.val g = 0 := fun g =>
      Nat.eq_zero_of_le_zero
        ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ g)).trans_eq k.sum)
    simp [multinomProb, hk0]
  · unfold multinomProb
    exact mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun g _ => pow_nonneg (hp g) _)

/-- Source: durrett2008, ch. 8. -/
theorem multinomProb_sum {N : ℕ} {p : Gamete → ℝ} (hp : N = 0 ∨ ∑ g, p g = 1) :
    ∑ k : Simplex4 N, multinomProb N p k = 1 := by
  have h := Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset Gamete) p N
  rw [← Finset.sum_coe_sort (Finset.piAntidiag (Finset.univ : Finset Gamete) N)] at h
  have h' : (∑ k : Simplex4 N, multinomProb N p k) = (∑ g : Gamete, p g) ^ N := by
    simpa [multinomProb] using h.symm
  rw [h']
  rcases hp with rfl | hp
  · simp
  · rw [hp, one_pow]

/-- Source: durrett2008, ch. 8; ewens2004, ch. 5. -/
noncomputable def haploidTwoLocusWFChain (θA θB ρ : ℝ) (πA πB : Fin 2 → ℝ)
    (hπA0 : ∀ a, 0 ≤ πA a) (hπA1 : ∑ a, πA a = 1)
    (hπB0 : ∀ b, 0 ≤ πB b) (hπB1 : ∑ b, πB b = 1) (N : ℕ) :
    MarkovChain.FinChain (Simplex4 N) where
  P k k' := multinomProb N (twoLocusStepProb θA θB ρ πA πB N (gameteGrid k)) k'
  nonneg k k' := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · exact multinomProb_nonneg (Or.inl rfl) k'
    · exact multinomProb_nonneg (Or.inr
        (twoLocusStepProb_mem_simplex θA θB ρ hπA0 hπA1 hπB0 hπB1 N
          (gameteGrid_mem_simplex hN k)).1) k'
  row_sum k := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · exact multinomProb_sum (Or.inl rfl)
    · exact multinomProb_sum (Or.inr
        (twoLocusStepProb_mem_simplex θA θB ρ hπA0 hπA1 hπB0 hπB1 N
          (gameteGrid_mem_simplex hN k)).2)

private noncomputable def gameteAllocCounts (N : ℕ) (ω : Fin N → Gamete) : Simplex4 N := by
  refine ⟨fun g => (Finset.univ.filter fun t : Fin N => ω t = g).card,
    Finset.mem_piAntidiag.mpr ⟨?_, by simp⟩⟩
  simpa using Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ : Finset (Fin N)) (Finset.univ : Finset Gamete) ω

private theorem sum_single_eq_gameteAllocCounts (N : ℕ) (ω : Fin N → Gamete) :
    (∑ t : Fin N, Finsupp.single (ω t) 1) =
      Finsupp.equivFunOnFinite.symm (gameteAllocCounts N ω).val := by
  ext g
  simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finsupp.coe_equivFunOnFinite_symm,
    gameteAllocCounts, Finset.card_eq_sum_ones, Finset.sum_filter]

private theorem sum_gameteAlloc_prod_eq_multinom (N : ℕ) (p : Gamete → ℝ) (k : Simplex4 N) :
    (∑ ω : Fin N → Gamete,
      if gameteAllocCounts N ω = k then ∏ t, p (ω t) else 0) =
      multinomProb N p k := by
  classical
  let d : Gamete →₀ ℕ := Finsupp.equivFunOnFinite.symm k.val
  have hd : d.sum (fun _ m => m) = N := by
    rw [d.sum_fintype (fun _ m => m) (by simp)]
    exact k.sum
  have heq (ω : Fin N → Gamete) :
      (∑ t : Fin N, Finsupp.single (ω t) 1) = d ↔ gameteAllocCounts N ω = k := by
    rw [sum_single_eq_gameteAllocCounts]
    constructor
    · intro h
      apply Subtype.ext
      exact congrArg (fun x : Gamete →₀ ℕ => (x : Gamete → ℕ)) h
    · intro h
      rw [h]
  have hterm (ω : Fin N → Gamete) :
      (∏ t : Fin N, p (ω t) • (X (ω t) : MvPolynomial Gamete ℝ)).coeff d =
        if gameteAllocCounts N ω = k then ∏ t, p (ω t) else 0 := by
    have hm := monomial_sum_prod (R := ℝ) Finset.univ
      (fun t : Fin N => Finsupp.single (ω t) 1) (fun t => p (ω t))
    have hp : (∏ t : Fin N, p (ω t) • (X (ω t) : MvPolynomial Gamete ℝ)) =
        monomial (∑ t : Fin N, Finsupp.single (ω t) 1) (∏ t, p (ω t)) := by
      simpa [X, smul_monomial, smul_eq_mul] using hm.symm
    simp only [hp, MvPolynomial.coeff_monomial, heq]
  have hc : ((∑ g : Gamete, p g • (X g : MvPolynomial Gamete ℝ)) ^ N).coeff d =
      multinomProb N p k := by
    rw [coeff_linearCombination_X_pow_of_fintype, ite_eq_left hd,
      Finsupp.multinomial_eq_of_support_subset (Finset.subset_univ d.support),
      d.prod_fintype (fun g m => p g ^ m) (by simp)]
    rfl
  have hexp := Fintype.sum_pow (fun g : Gamete => p g • (X g : MvPolynomial Gamete ℝ)) N
  have he := congrArg (fun q : MvPolynomial Gamete ℝ => q.coeff d) hexp
  rw [MvPolynomial.coeff_sum] at he
  calc _ = ∑ ω : Fin N → Gamete,
        (∏ t : Fin N, p (ω t) • (X (ω t) : MvPolynomial Gamete ℝ)).coeff d :=
        Finset.sum_congr rfl fun ω _ => (hterm ω).symm
    _ = multinomProb N p k := he.symm.trans hc

private theorem multinom_expect_eq_alloc (N : ℕ) (p : Gamete → ℝ) (psi : Simplex4 N → ℝ) :
    ∑ k : Simplex4 N, multinomProb N p k * psi k =
      ∑ ω : Fin N → Gamete, (∏ t : Fin N, p (ω t)) * psi (gameteAllocCounts N ω) := by
  simp_rw [← sum_gameteAlloc_prod_eq_multinom N p, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.sum_eq_single (gameteAllocCounts N ω)]
  · simp
  · intro k _ hk; simp [Ne.symm hk]
  · simp

private theorem alloc_expect_prod (N : ℕ) (p : Gamete → ℝ) (f : Fin N → Gamete → ℝ) :
    ∑ ω : Fin N → Gamete, (∏ t : Fin N, p (ω t)) * (∏ t : Fin N, f t (ω t)) =
      ∏ t : Fin N, ∑ g : Gamete, p g * f t g := by
  simp only [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun (t : Fin N) (g : Gamete) => p g * f t g)).symm

private def centeredInd (p : Gamete → ℝ) (a g : Gamete) : ℝ :=
  (if g = a then 1 else 0) - p a

private theorem centeredInd_sum_zero {p : Gamete → ℝ} (hp1 : ∑ g, p g = 1) (a : Gamete) :
    ∑ g : Gamete, p g * centeredInd p a g = 0 := by
  simp only [centeredInd, mul_sub, sum_sub_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', mem_univ, ite_true, ← sum_mul, hp1, one_mul, sub_self]

private theorem centeredInd_sum_two {p : Gamete → ℝ} (hp1 : ∑ g, p g = 1) (a b : Gamete) :
    ∑ g : Gamete, p g * (centeredInd p a g * centeredInd p b g) =
      p a * ((if a = b then 1 else 0) - p b) := by
  have hexp : ∀ g : Gamete, p g * (centeredInd p a g * centeredInd p b g) =
      (if g = a then if g = b then p g else 0 else 0) -
        p b * (if g = a then p g else 0) -
        p a * (if g = b then p g else 0) +
        p a * p b * p g := by
    intro g
    dsimp only [centeredInd]
    split_ifs <;> ring
  simp_rw [hexp, sum_add_distrib, sum_sub_distrib, ← mul_sum, hp1, mul_one]
  have h1 : ∑ g : Gamete, (if g = a then if g = b then p g else 0 else 0) =
      if a = b then p a else 0 := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro g _ hga; simp [hga]
    · simp
  have h2 : ∑ g : Gamete, (if g = a then p g else 0) = p a := by
    simp [Finset.sum_ite_eq']
  have h3 : ∑ g : Gamete, (if g = b then p g else 0) = p b := by
    simp [Finset.sum_ite_eq']
  rw [h1, h2, h3]
  split_ifs <;> ring

private theorem abs_centeredInd_le_one {p : Gamete → ℝ} (hp : p ∈ gameteSimplex 2 2)
    (a g : Gamete) :
    |centeredInd p a g| ≤ 1 := by
  have hpa0 : 0 ≤ p a := hp.1 a
  have hpa1 : p a ≤ 1 :=
    (Finset.single_le_sum (fun g' _ => hp.1 g') (mem_univ a)).trans_eq hp.2
  dsimp only [centeredInd]
  split_ifs <;> exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem gameteAlloc_sub_eq_sum (N : ℕ) (p : Gamete → ℝ) (ω : Fin N → Gamete) (a : Gamete) :
    ((gameteAllocCounts N ω).val a : ℝ) - (N : ℝ) * p a =
      ∑ t : Fin N, centeredInd p a (ω t) := by
  have hcard : ((gameteAllocCounts N ω).val a : ℝ) =
      ∑ t : Fin N, (if ω t = a then (1 : ℝ) else 0) := by
    have hn : (gameteAllocCounts N ω).val a = ∑ t : Fin N, if ω t = a then 1 else 0 := by
      dsimp only [gameteAllocCounts]
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    exact_mod_cast hn
  rw [hcard]
  simp only [centeredInd, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Source: durrett2008, ch. 8; ewens2004, sec. 3.5. -/
theorem multinom_expect_freq {N : ℕ} (hN : 1 ≤ N) {p : Gamete → ℝ}
    (hp1 : ∑ g, p g = 1) (a : Gamete) :
    ∑ k : Simplex4 N, multinomProb N p k * (gameteGrid k a - p a) = 0 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [multinom_expect_eq_alloc]
  have hdiff : ∀ ω : Fin N → Gamete,
      gameteGrid (gameteAllocCounts N ω) a - p a =
        (∑ t : Fin N, centeredInd p a (ω t)) / (N : ℝ) := by
    intro ω
    rw [← gameteAlloc_sub_eq_sum N p ω a]
    dsimp only [gameteGrid]
    field_simp
  simp_rw [hdiff, ← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hzero : ∀ t : Fin N,
      ∑ ω : Fin N → Gamete, (∏ s : Fin N, p (ω s)) * centeredInd p a (ω t) = 0 := by
    intro t
    let f : Fin N → Gamete → ℝ := fun s g => if s = t then centeredInd p a g else 1
    have hprod : ∀ ω : Fin N → Gamete, (∏ s : Fin N, f s (ω s)) = centeredInd p a (ω t) := by
      intro ω
      rw [Finset.prod_eq_single t]
      · simp [f]
      · intro s _ hs; simp [f, hs]
      · simp
    simp_rw [← hprod]
    rw [alloc_expect_prod]
    refine Finset.prod_eq_zero (mem_univ t) ?_
    simp [f, centeredInd_sum_zero hp1 a]
  simp [hzero]

/-- Source: durrett2008, ch. 8; ewens2004, sec. 3.5. -/
theorem multinom_expect_freq_eq {N : ℕ} (hN : 1 ≤ N) {p : Gamete → ℝ}
    (hp1 : ∑ g, p g = 1) (a : Gamete) :
    ∑ k : Simplex4 N, multinomProb N p k * gameteGrid k a = p a := by
  have h0 := multinom_expect_freq hN hp1 a
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, multinomProb_sum (Or.inr hp1), one_mul] at h0
  linarith

/-- Source: durrett2008, ch. 8; ewens2004, sec. 3.5. -/
theorem multinom_cov_freq {N : ℕ} (hN : 1 ≤ N) {p : Gamete → ℝ}
    (hp1 : ∑ g, p g = 1) (a b : Gamete) :
    ∑ k : Simplex4 N, multinomProb N p k *
      ((gameteGrid k a - p a) * (gameteGrid k b - p b)) =
      p a * ((if a = b then 1 else 0) - p b) / (N : ℝ) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [multinom_expect_eq_alloc]
  have hdiff : ∀ ω : Fin N → Gamete,
      (gameteGrid (gameteAllocCounts N ω) a - p a) *
        (gameteGrid (gameteAllocCounts N ω) b - p b) =
        (∑ t₁ : Fin N, ∑ t₂ : Fin N, centeredInd p a (ω t₁) * centeredInd p b (ω t₂)) /
          (N : ℝ) ^ 2 := by
    intro ω
    have ha : gameteGrid (gameteAllocCounts N ω) a - p a =
        (∑ t : Fin N, centeredInd p a (ω t)) / (N : ℝ) := by
      rw [← gameteAlloc_sub_eq_sum N p ω a]; dsimp [gameteGrid]; field_simp
    have hb : gameteGrid (gameteAllocCounts N ω) b - p b =
        (∑ t : Fin N, centeredInd p b (ω t)) / (N : ℝ) := by
      rw [← gameteAlloc_sub_eq_sum N p ω b]; dsimp [gameteGrid]; field_simp
    rw [ha, hb, div_mul_div_comm, ← sq, Finset.sum_mul_sum]
  simp_rw [hdiff, ← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hpair : ∀ t₁ t₂ : Fin N,
      ∑ ω : Fin N → Gamete,
        (∏ s : Fin N, p (ω s)) * (centeredInd p a (ω t₁) * centeredInd p b (ω t₂)) =
        if t₁ = t₂ then p a * ((if a = b then 1 else 0) - p b) else 0 := by
    intro t₁ t₂
    by_cases ht : t₁ = t₂
    · subst ht
      rw [ite_eq_left rfl]
      let f : Fin N → Gamete → ℝ := fun s g =>
        if s = t₁ then centeredInd p a g * centeredInd p b g else 1
      have hprod : ∀ ω : Fin N → Gamete,
          (∏ s : Fin N, f s (ω s)) = centeredInd p a (ω t₁) * centeredInd p b (ω t₁) := by
        intro ω
        rw [Finset.prod_eq_single t₁]
        · simp [f]
        · intro s _ hs; simp [f, hs]
        · simp
      simp_rw [← hprod]
      rw [alloc_expect_prod, Finset.prod_eq_single t₁]
      · simp [f, centeredInd_sum_two hp1 a b]
      · intro s _ hs; simp [f, hs, hp1]
      · simp
    · rw [ite_eq_right ht]
      let f : Fin N → Gamete → ℝ := fun s g =>
        if s = t₁ then centeredInd p a g else if s = t₂ then centeredInd p b g else 1
      have hprod : ∀ ω : Fin N → Gamete,
          (∏ s : Fin N, f s (ω s)) = centeredInd p a (ω t₁) * centeredInd p b (ω t₂) := by
        intro ω
        rw [← Finset.mul_prod_erase univ (fun s => f s (ω s)) (mem_univ t₁)]
        have ht2 : t₂ ∈ univ.erase t₁ := mem_erase.mpr ⟨Ne.symm ht, mem_univ t₂⟩
        rw [← Finset.mul_prod_erase (univ.erase t₁) (fun s => f s (ω s)) ht2]
        have hrest : ∏ s ∈ (univ.erase t₁).erase t₂, f s (ω s) = 1 := by
          refine Finset.prod_eq_one fun s hs => ?_
          have hs2 : s ≠ t₂ := (mem_erase.mp hs).1
          have hs1 : s ≠ t₁ := (mem_erase.mp (mem_erase.mp hs).2).1
          simp [f, hs1, hs2]
        rw [hrest, mul_one]
        simp [f, Ne.symm ht]
      simp_rw [← hprod]
      rw [alloc_expect_prod]
      refine Finset.prod_eq_zero (mem_univ t₁) ?_
      simp [f, centeredInd_sum_zero hp1 a]
  have hsum : (∑ t₁ : Fin N, ∑ ω : Fin N → Gamete,
      ∑ t₂ : Fin N, (∏ s : Fin N, p (ω s)) *
        (centeredInd p a (ω t₁) * centeredInd p b (ω t₂))) =
      (N : ℝ) * (p a * ((if a = b then 1 else 0) - p b)) := by
    have hinner : ∀ t₁ : Fin N,
        (∑ ω : Fin N → Gamete, ∑ t₂ : Fin N,
          (∏ s : Fin N, p (ω s)) * (centeredInd p a (ω t₁) * centeredInd p b (ω t₂))) =
        p a * ((if a = b then 1 else 0) - p b) := by
      intro t₁
      rw [Finset.sum_comm]
      simp_rw [hpair t₁]
      simp [Finset.sum_ite_eq]
    simp [hinner]
  rw [hsum]
  field_simp

/-- Source: durrett2008, ch. 8; ewens2004, sec. 3.5. -/
theorem multinom_third_central_abs_le {N : ℕ} (hN : 1 ≤ N) {p : Gamete → ℝ}
    (hp : p ∈ gameteSimplex 2 2) (a b c : Gamete) :
    |∑ k : Simplex4 N, multinomProb N p k *
      ((gameteGrid k a - p a) * (gameteGrid k b - p b) * (gameteGrid k c - p c))| ≤
      1 / (N : ℝ) ^ 2 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
  rw [multinom_expect_eq_alloc]
  have hdiff : ∀ ω : Fin N → Gamete,
      (gameteGrid (gameteAllocCounts N ω) a - p a) *
        (gameteGrid (gameteAllocCounts N ω) b - p b) *
        (gameteGrid (gameteAllocCounts N ω) c - p c) =
        (∑ t₁ : Fin N, ∑ t₂ : Fin N, ∑ t₃ : Fin N,
          centeredInd p a (ω t₁) * centeredInd p b (ω t₂) * centeredInd p c (ω t₃)) /
          (N : ℝ) ^ 3 := by
    intro ω
    have ha : gameteGrid (gameteAllocCounts N ω) a - p a =
        (∑ t : Fin N, centeredInd p a (ω t)) / (N : ℝ) := by
      rw [← gameteAlloc_sub_eq_sum N p ω a]; dsimp [gameteGrid]; field_simp
    have hb : gameteGrid (gameteAllocCounts N ω) b - p b =
        (∑ t : Fin N, centeredInd p b (ω t)) / (N : ℝ) := by
      rw [← gameteAlloc_sub_eq_sum N p ω b]; dsimp [gameteGrid]; field_simp
    have hc : gameteGrid (gameteAllocCounts N ω) c - p c =
        (∑ t : Fin N, centeredInd p c (ω t)) / (N : ℝ) := by
      rw [← gameteAlloc_sub_eq_sum N p ω c]; dsimp [gameteGrid]; field_simp
    rw [ha, hb, hc]
    have hnum : (∑ t : Fin N, centeredInd p a (ω t)) *
        (∑ t : Fin N, centeredInd p b (ω t)) * (∑ t : Fin N, centeredInd p c (ω t)) =
        ∑ t₁ : Fin N, ∑ t₂ : Fin N, ∑ t₃ : Fin N,
          centeredInd p a (ω t₁) * centeredInd p b (ω t₂) * centeredInd p c (ω t₃) := by
      rw [Finset.sum_mul_sum]
      simp_rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun t₁ _ => Finset.sum_congr rfl fun t₂ _ => ?_
      rw [Finset.mul_sum]
    rw [div_mul_div_comm, div_mul_div_comm, hnum]
    congr 1
    ring
  simp_rw [hdiff, ← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
  rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ 3)]
  have htriple : ∀ t₁ t₂ t₃ : Fin N,
      |∑ ω : Fin N → Gamete, (∏ s : Fin N, p (ω s)) *
        (centeredInd p a (ω t₁) * centeredInd p b (ω t₂) * centeredInd p c (ω t₃))| ≤
        if t₁ = t₂ ∧ t₂ = t₃ then 1 else 0 := by
    intro t₁ t₂ t₃
    by_cases h123 : t₁ = t₂ ∧ t₂ = t₃
    · rcases h123 with ⟨rfl, rfl⟩
      rw [ite_eq_left ⟨rfl, rfl⟩]
      have hsum1 : ∑ ω : Fin N → Gamete, ∏ s : Fin N, p (ω s) = 1 := by
        rw [← Fintype.prod_sum]
        simp [hp.2]
      calc |∑ ω : Fin N → Gamete, (∏ s : Fin N, p (ω s)) *
            (centeredInd p a (ω t₁) * centeredInd p b (ω t₁) * centeredInd p c (ω t₁))|
          ≤ ∑ ω : Fin N → Gamete, |(∏ s : Fin N, p (ω s)) *
            (centeredInd p a (ω t₁) * centeredInd p b (ω t₁) * centeredInd p c (ω t₁))| :=
            abs_sum_le_sum_abs _ _
        _ ≤ ∑ ω : Fin N → Gamete, ∏ s : Fin N, p (ω s) := by
            refine Finset.sum_le_sum fun ω _ => ?_
            have hp0 : 0 ≤ ∏ s : Fin N, p (ω s) := Finset.prod_nonneg fun s _ => hp.1 (ω s)
            rw [abs_mul, abs_of_nonneg hp0, abs_mul, abs_mul]
            have hle1 : |centeredInd p a (ω t₁)| * |centeredInd p b (ω t₁)| *
                |centeredInd p c (ω t₁)| ≤ 1 := by
              have h1 := abs_centeredInd_le_one hp a (ω t₁)
              have h2 := abs_centeredInd_le_one hp b (ω t₁)
              have h3 := abs_centeredInd_le_one hp c (ω t₁)
              exact mul_le_one_of_Icc (by positivity)
                (mul_le_one_of_Icc (abs_nonneg _) h1 (abs_nonneg _) h2) (abs_nonneg _) h3
            exact mul_le_of_le_one_right hp0 hle1
        _ = 1 := hsum1
    · rw [ite_eq_right h123]
      have hzero : ∑ ω : Fin N → Gamete, (∏ s : Fin N, p (ω s)) *
          (centeredInd p a (ω t₁) * centeredInd p b (ω t₂) * centeredInd p c (ω t₃)) = 0 := by
        let f : Fin N → Gamete → ℝ := fun s g =>
          (if s = t₁ then centeredInd p a g else 1) *
          (if s = t₂ then centeredInd p b g else 1) *
          (if s = t₃ then centeredInd p c g else 1)
        have hprod : ∀ ω : Fin N → Gamete,
            (∏ s : Fin N, f s (ω s)) =
              centeredInd p a (ω t₁) * centeredInd p b (ω t₂) * centeredInd p c (ω t₃) := by
          intro ω
          simp only [f, Finset.prod_mul_distrib, Finset.prod_ite_eq', mem_univ, ite_true]
        simp_rw [← hprod]
        rw [alloc_expect_prod]
        by_cases h12 : t₁ = t₂
        · refine Finset.prod_eq_zero (mem_univ t₃) ?_
          have h31 : t₃ ≠ t₁ := fun h => h123 ⟨h12, h12 ▸ h.symm⟩
          have h32 : t₃ ≠ t₂ := fun h => h123 ⟨h12, h.symm⟩
          simp [f, h31, h32, centeredInd_sum_zero hp.2 c]
        · by_cases h13 : t₁ = t₃
          · refine Finset.prod_eq_zero (mem_univ t₂) ?_
            have h21 : t₂ ≠ t₁ := Ne.symm h12
            have h23 : t₂ ≠ t₃ := fun h => h12 (h13.trans h.symm)
            simp [f, h21, h23, centeredInd_sum_zero hp.2 b]
          · refine Finset.prod_eq_zero (mem_univ t₁) ?_
            simp [f, h12, h13, centeredInd_sum_zero hp.2 a]
      rw [hzero, abs_zero]
  have hswap : (∑ ω : Fin N → Gamete, ∑ t₁ : Fin N, ∑ t₂ : Fin N, ∑ t₃ : Fin N,
      (∏ s : Fin N, p (ω s)) *
        (centeredInd p a (ω t₁) * centeredInd p b (ω t₂) * centeredInd p c (ω t₃))) =
      ∑ t₁ : Fin N, ∑ t₂ : Fin N, ∑ t₃ : Fin N, ∑ ω : Fin N → Gamete,
        (∏ s : Fin N, p (ω s)) *
          (centeredInd p a (ω t₁) * centeredInd p b (ω t₂) * centeredInd p c (ω t₃)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t₂ _ => Finset.sum_comm
  have hnum_le : |∑ ω : Fin N → Gamete, ∑ t₁ : Fin N, ∑ t₂ : Fin N, ∑ t₃ : Fin N,
      (∏ s : Fin N, p (ω s)) *
        (centeredInd p a (ω t₁) * centeredInd p b (ω t₂) * centeredInd p c (ω t₃))| ≤ (N : ℝ) := by
    rw [hswap]
    calc _ ≤ ∑ t₁ : Fin N, ∑ t₂ : Fin N, ∑ t₃ : Fin N,
          |∑ ω : Fin N → Gamete, (∏ s : Fin N, p (ω s)) *
            (centeredInd p a (ω t₁) * centeredInd p b (ω t₂) * centeredInd p c (ω t₃))| := by
          refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t₁ _ => ?_)
          exact (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t₂ _ =>
            abs_sum_le_sum_abs _ _)
      _ ≤ ∑ t₁ : Fin N, ∑ t₂ : Fin N, ∑ t₃ : Fin N, (if t₁ = t₂ ∧ t₂ = t₃ then (1 : ℝ) else 0) :=
          Finset.sum_le_sum fun t₁ _ => Finset.sum_le_sum fun t₂ _ =>
            Finset.sum_le_sum fun t₃ _ => htriple t₁ t₂ t₃
      _ = (N : ℝ) := by
          have h1 : ∀ t₁ : Fin N, ∑ t₂ : Fin N, ∑ t₃ : Fin N,
              (if t₁ = t₂ ∧ t₂ = t₃ then (1 : ℝ) else 0) = 1 := by
            intro t₁
            rw [Finset.sum_eq_single t₁]
            · simp [Finset.sum_ite_eq]
            · intro t₂ _ ht2; simp [Ne.symm ht2]
            · simp
          simp_rw [h1]
          simp
  calc |∑ ω : Fin N → Gamete, ∑ t₁ : Fin N, ∑ t₂ : Fin N, ∑ t₃ : Fin N,
        (∏ s : Fin N, p (ω s)) *
          (centeredInd p a (ω t₁) * centeredInd p b (ω t₂) * centeredInd p c (ω t₃))| /
        (N : ℝ) ^ 3
      ≤ (N : ℝ) / (N : ℝ) ^ 3 := div_le_div_of_nonneg_right hnum_le (by positivity)
    _ = 1 / (N : ℝ) ^ 2 := by field_simp

/-- Source: durrett2008, ch. 8; ewens2004, sec. 3.5. -/
theorem multinom_fourth_central_le {N : ℕ} (hN : 1 ≤ N) {p : Gamete → ℝ}
    (hp : p ∈ gameteSimplex 2 2) (a : Gamete) :
    ∑ k : Simplex4 N, multinomProb N p k * (gameteGrid k a - p a) ^ 4 ≤ 3 / (N : ℝ) ^ 2 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
  rw [multinom_expect_eq_alloc]
  have hdiff : ∀ ω : Fin N → Gamete,
      (gameteGrid (gameteAllocCounts N ω) a - p a) ^ 4 =
        (∑ t₁ : Fin N, ∑ t₂ : Fin N, ∑ t₃ : Fin N, ∑ t₄ : Fin N,
          centeredInd p a (ω t₁) * centeredInd p a (ω t₂) *
          centeredInd p a (ω t₃) * centeredInd p a (ω t₄)) / (N : ℝ) ^ 4 := by
    intro ω
    have ha : gameteGrid (gameteAllocCounts N ω) a - p a =
        (∑ t : Fin N, centeredInd p a (ω t)) / (N : ℝ) := by
      rw [← gameteAlloc_sub_eq_sum N p ω a]; dsimp [gameteGrid]; field_simp
    rw [ha, div_pow]
    congr 1
    have h4 : (∑ t : Fin N, centeredInd p a (ω t)) ^ 4 =
        (∑ t : Fin N, centeredInd p a (ω t)) * (∑ t : Fin N, centeredInd p a (ω t)) *
        (∑ t : Fin N, centeredInd p a (ω t)) * (∑ t : Fin N, centeredInd p a (ω t)) := by ring
    rw [h4, Finset.sum_mul_sum]
    simp_rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun t₁ _ => Finset.sum_congr rfl fun t₂ _ => ?_
    rw [mul_assoc (centeredInd p a (ω t₁) * centeredInd p a (ω t₂)), Finset.sum_mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun t₃ _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t₄ _ => by ring
  simp_rw [hdiff, ← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
  have hquad : ∀ t₁ t₂ t₃ t₄ : Fin N,
      ∑ ω : Fin N → Gamete, (∏ s : Fin N, p (ω s)) *
        (centeredInd p a (ω t₁) * centeredInd p a (ω t₂) *
          centeredInd p a (ω t₃) * centeredInd p a (ω t₄)) ≤
        (if t₁ = t₂ ∧ t₃ = t₄ then (1 : ℝ) else 0) +
        (if t₁ = t₃ ∧ t₂ = t₄ then (1 : ℝ) else 0) +
        (if t₁ = t₄ ∧ t₂ = t₃ then (1 : ℝ) else 0) := by
    intro t₁ t₂ t₃ t₄
    by_cases hpair : (t₁ = t₂ ∧ t₃ = t₄) ∨ (t₁ = t₃ ∧ t₂ = t₄) ∨ (t₁ = t₄ ∧ t₂ = t₃)
    · have hrhs : (1 : ℝ) ≤
          (if t₁ = t₂ ∧ t₃ = t₄ then (1 : ℝ) else 0) +
          (if t₁ = t₃ ∧ t₂ = t₄ then (1 : ℝ) else 0) +
          (if t₁ = t₄ ∧ t₂ = t₃ then (1 : ℝ) else 0) := by
        rcases hpair with h | h | h
        · rw [ite_eq_left h]
          have : 0 ≤ (if t₁ = t₃ ∧ t₂ = t₄ then (1 : ℝ) else 0) := by split_ifs <;> norm_num
          have : 0 ≤ (if t₁ = t₄ ∧ t₂ = t₃ then (1 : ℝ) else 0) := by split_ifs <;> norm_num
          linarith
        · rw [ite_eq_left h]
          have : 0 ≤ (if t₁ = t₂ ∧ t₃ = t₄ then (1 : ℝ) else 0) := by split_ifs <;> norm_num
          have : 0 ≤ (if t₁ = t₄ ∧ t₂ = t₃ then (1 : ℝ) else 0) := by split_ifs <;> norm_num
          linarith
        · rw [ite_eq_left h]
          have : 0 ≤ (if t₁ = t₂ ∧ t₃ = t₄ then (1 : ℝ) else 0) := by split_ifs <;> norm_num
          have : 0 ≤ (if t₁ = t₃ ∧ t₂ = t₄ then (1 : ℝ) else 0) := by split_ifs <;> norm_num
          linarith
      have hsum1 : ∑ ω : Fin N → Gamete, ∏ s : Fin N, p (ω s) = 1 := by
        rw [← Fintype.prod_sum]; simp [hp.2]
      have hle1 : ∑ ω : Fin N → Gamete, (∏ s : Fin N, p (ω s)) *
          (centeredInd p a (ω t₁) * centeredInd p a (ω t₂) *
            centeredInd p a (ω t₃) * centeredInd p a (ω t₄)) ≤ 1 := by
        calc _ ≤ ∑ ω : Fin N → Gamete, ∏ s : Fin N, p (ω s) := by
              refine Finset.sum_le_sum fun ω _ => ?_
              have hp0 : 0 ≤ ∏ s : Fin N, p (ω s) := Finset.prod_nonneg fun s _ => hp.1 (ω s)
              have hc : centeredInd p a (ω t₁) * centeredInd p a (ω t₂) *
                  centeredInd p a (ω t₃) * centeredInd p a (ω t₄) ≤ 1 := by
                have h1 := abs_centeredInd_le_one hp a (ω t₁)
                have h2 := abs_centeredInd_le_one hp a (ω t₂)
                have h3 := abs_centeredInd_le_one hp a (ω t₃)
                have h4 := abs_centeredInd_le_one hp a (ω t₄)
                have habs : |centeredInd p a (ω t₁) * centeredInd p a (ω t₂) *
                    centeredInd p a (ω t₃) * centeredInd p a (ω t₄)| ≤ 1 := by
                  simp only [abs_mul]
                  have h12 : |centeredInd p a (ω t₁)| * |centeredInd p a (ω t₂)| ≤ 1 :=
                    mul_le_one_of_Icc (abs_nonneg _) h1 (abs_nonneg _) h2
                  have h34 : |centeredInd p a (ω t₃)| * |centeredInd p a (ω t₄)| ≤ 1 :=
                    mul_le_one_of_Icc (abs_nonneg _) h3 (abs_nonneg _) h4
                  have := mul_le_one_of_Icc (by positivity) h12 (by positivity) h34
                  linarith [mul_assoc (|centeredInd p a (ω t₁)| * |centeredInd p a (ω t₂)|)
                    (|centeredInd p a (ω t₃)|) (|centeredInd p a (ω t₄)|)]
                exact (le_abs_self _).trans habs
              exact mul_le_of_le_one_right hp0 hc
          _ = 1 := hsum1
      exact hle1.trans hrhs
    · have hzero : ∑ ω : Fin N → Gamete, (∏ s : Fin N, p (ω s)) *
          (centeredInd p a (ω t₁) * centeredInd p a (ω t₂) *
            centeredInd p a (ω t₃) * centeredInd p a (ω t₄)) = 0 := by
        let f : Fin N → Gamete → ℝ := fun s g =>
          (if s = t₁ then centeredInd p a g else 1) *
          (if s = t₂ then centeredInd p a g else 1) *
          (if s = t₃ then centeredInd p a g else 1) *
          (if s = t₄ then centeredInd p a g else 1)
        have hprod : ∀ ω : Fin N → Gamete, (∏ s : Fin N, f s (ω s)) =
            centeredInd p a (ω t₁) * centeredInd p a (ω t₂) *
              centeredInd p a (ω t₃) * centeredInd p a (ω t₄) := by
          intro ω
          simp only [f, Finset.prod_mul_distrib, Finset.prod_ite_eq', mem_univ, ite_true]
        simp_rw [← hprod]
        rw [alloc_expect_prod]
        have hex : ∃ u : Fin N,
            (u = t₁ ∧ u ≠ t₂ ∧ u ≠ t₃ ∧ u ≠ t₄) ∨
            (u = t₂ ∧ u ≠ t₁ ∧ u ≠ t₃ ∧ u ≠ t₄) ∨
            (u = t₃ ∧ u ≠ t₁ ∧ u ≠ t₂ ∧ u ≠ t₄) ∨
            (u = t₄ ∧ u ≠ t₁ ∧ u ≠ t₂ ∧ u ≠ t₃) := by
          by_contra hall
          push Not at hall
          apply hpair
          by_cases h12 : t₁ = t₂
          · left
            refine ⟨h12, ?_⟩
            by_contra h34
            have h3 := hall t₃
            have h4 := hall t₄
            have h3eq : t₃ = t₁ := by
              by_cases h31 : t₃ = t₁
              · exact h31
              · have h32 : t₃ = t₂ := by
                  by_contra h32
                  exact h34 (h3.2.2.1 rfl h31 h32)
                exact h32.trans h12.symm
            have h4eq : t₄ = t₁ := by
              by_cases h41 : t₄ = t₁
              · exact h41
              · have h42 : t₄ = t₂ := by
                  by_contra h42
                  exact h34 (h4.2.2.2 rfl h41 h42).symm
                exact h42.trans h12.symm
            exact h34 (h3eq.trans h4eq.symm)
          · by_cases h13 : t₁ = t₃
            · right; left
              refine ⟨h13, ?_⟩
              by_contra h24
              have h2 := hall t₂
              have h4 := hall t₄
              have h2eq : t₂ = t₁ := by
                have h23 : t₂ = t₃ := by
                  by_contra h23
                  exact h24 (h2.2.1 rfl (Ne.symm h12) h23)
                exact h23.trans h13.symm
              exact h12 h2eq.symm
            · by_cases h14 : t₁ = t₄
              · right; right
                refine ⟨h14, ?_⟩
                by_contra h23
                have h2 := hall t₂
                have h24 : t₂ = t₄ := by
                  by_contra h24
                  exact h24 (h2.2.1 rfl (Ne.symm h12) h23)
                exact h12 (h14.trans h24.symm)
              · exact False.elim (h14 ((hall t₁).1 rfl h12 h13))
        obtain ⟨u, hu⟩ := hex
        refine Finset.prod_eq_zero (mem_univ u) ?_
        rcases hu with ⟨rfl, h1, h2, h3⟩ | ⟨rfl, h1, h2, h3⟩ |
            ⟨rfl, h1, h2, h3⟩ | ⟨rfl, h1, h2, h3⟩ <;>
          simp [f, h1, h2, h3, centeredInd_sum_zero hp.2 a]
      rw [hzero]
      have : 0 ≤ (if t₁ = t₂ ∧ t₃ = t₄ then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      have : 0 ≤ (if t₁ = t₃ ∧ t₂ = t₄ then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      have : 0 ≤ (if t₁ = t₄ ∧ t₂ = t₃ then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      linarith
  have hswap : (∑ ω : Fin N → Gamete, ∑ t₁ : Fin N, ∑ t₂ : Fin N, ∑ t₃ : Fin N, ∑ t₄ : Fin N,
      (∏ s : Fin N, p (ω s)) * (centeredInd p a (ω t₁) * centeredInd p a (ω t₂) *
        centeredInd p a (ω t₃) * centeredInd p a (ω t₄))) =
      ∑ t₁ : Fin N, ∑ t₂ : Fin N, ∑ t₃ : Fin N, ∑ t₄ : Fin N, ∑ ω : Fin N → Gamete,
        (∏ s : Fin N, p (ω s)) * (centeredInd p a (ω t₁) * centeredInd p a (ω t₂) *
          centeredInd p a (ω t₃) * centeredInd p a (ω t₄)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t₂ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t₃ _ => Finset.sum_comm
  have hnum_le : (∑ ω : Fin N → Gamete, ∑ t₁ : Fin N, ∑ t₂ : Fin N, ∑ t₃ : Fin N, ∑ t₄ : Fin N,
      (∏ s : Fin N, p (ω s)) * (centeredInd p a (ω t₁) * centeredInd p a (ω t₂) *
        centeredInd p a (ω t₃) * centeredInd p a (ω t₄))) ≤ 3 * (N : ℝ) ^ 2 := by
    rw [hswap]
    have hle := Finset.sum_le_sum fun t₁ (_ : t₁ ∈ univ) =>
      Finset.sum_le_sum fun t₂ (_ : t₂ ∈ univ) =>
        Finset.sum_le_sum fun t₃ (_ : t₃ ∈ univ) =>
          Finset.sum_le_sum fun t₄ (_ : t₄ ∈ univ) => hquad t₁ t₂ t₃ t₄
    have hs1 : ∑ t₁ : Fin N, ∑ t₂ : Fin N, ∑ t₃ : Fin N, ∑ t₄ : Fin N,
        (if t₁ = t₂ ∧ t₃ = t₄ then (1 : ℝ) else 0) = (N : ℝ) ^ 2 := by
      have hi : ∀ t₁ : Fin N, ∑ t₂ : Fin N, ∑ t₃ : Fin N, ∑ t₄ : Fin N,
          (if t₁ = t₂ ∧ t₃ = t₄ then (1 : ℝ) else 0) = (N : ℝ) := by
        intro t₁
        rw [Finset.sum_eq_single t₁]
        · simp [Finset.sum_ite_eq]
        · intro t₂ _ ht2; simp [Ne.symm ht2]
        · simp
      simp_rw [hi]
      simp [sq]
    have hs2 : ∑ t₁ : Fin N, ∑ t₂ : Fin N, ∑ t₃ : Fin N, ∑ t₄ : Fin N,
        (if t₁ = t₃ ∧ t₂ = t₄ then (1 : ℝ) else 0) = (N : ℝ) ^ 2 := by
      have hi : ∀ t₁ t₂ : Fin N, ∑ t₃ : Fin N, ∑ t₄ : Fin N,
          (if t₁ = t₃ ∧ t₂ = t₄ then (1 : ℝ) else 0) = 1 := by
        intro t₁ t₂
        rw [Finset.sum_eq_single t₁]
        · simp [Finset.sum_ite_eq]
        · intro t₃ _ ht3; simp [Ne.symm ht3]
        · simp
      simp_rw [hi]
      simp [sq]
    have hs3 : ∑ t₁ : Fin N, ∑ t₂ : Fin N, ∑ t₃ : Fin N, ∑ t₄ : Fin N,
        (if t₁ = t₄ ∧ t₂ = t₃ then (1 : ℝ) else 0) = (N : ℝ) ^ 2 := by
      have hi : ∀ t₁ t₂ : Fin N, ∑ t₃ : Fin N, ∑ t₄ : Fin N,
          (if t₁ = t₄ ∧ t₂ = t₃ then (1 : ℝ) else 0) = 1 := by
        intro t₁ t₂
        rw [Finset.sum_eq_single t₂]
        · simp [Finset.sum_ite_eq]
        · intro t₃ _ ht3; simp [Ne.symm ht3]
        · simp
      simp_rw [hi]
      simp [sq]
    have hsum_eq : ∑ t₁ : Fin N, ∑ t₂ : Fin N, ∑ t₃ : Fin N, ∑ t₄ : Fin N,
        ((if t₁ = t₂ ∧ t₃ = t₄ then (1 : ℝ) else 0) +
          (if t₁ = t₃ ∧ t₂ = t₄ then (1 : ℝ) else 0) +
          (if t₁ = t₄ ∧ t₂ = t₃ then (1 : ℝ) else 0)) = 3 * (N : ℝ) ^ 2 := by
      simp only [sum_add_distrib, hs1, hs2, hs3]
      ring
    exact hle.trans_eq hsum_eq
  calc _ ≤ (3 * (N : ℝ) ^ 2) / (N : ℝ) ^ 4 := div_le_div_of_nonneg_right hnum_le (by positivity)
    _ = 3 / (N : ℝ) ^ 2 := by field_simp

/-- Source: durrett2008, Thm 8.6, pp. 322–323; ewens2004, ch. 5. -/
def twoLocusMutDrift (θA θB : ℝ) (πA πB : Fin 2 → ℝ) (g : Gamete) (x : Gamete → ℝ) : ℝ :=
  θA * (πA g.1 * gameteMargB x g.2 - x g) + θB * (πB g.2 * gameteMargA x g.1 - x g)

/-- Source: durrett2008, Thm 8.6, pp. 322–323; ewens2004, ch. 5. -/
noncomputable def haploidTwoLocusGen (θA θB ρ : ℝ) (πA πB : Fin 2 → ℝ)
    (f : MvPolynomial Gamete ℝ) (x : Gamete → ℝ) : ℝ :=
  (∑ g : Gamete, (-ρ * recombSign g * gameteLD x + twoLocusMutDrift θA θB πA πB g x) *
      eval x (pderiv g f)) +
    (1 / 2) * ∑ g : Gamete, ∑ h : Gamete,
      x g * ((if g = h then 1 else 0) - x h) * eval x (pderiv g (pderiv h f))

/-- Source: durrett2008, Thm 8.6, pp. 322–323. -/
theorem haploidTwoLocusGen_eq_half_twoLocusGenerator (θA θB ρ : ℝ) (πA πB : Fin 2 → ℝ)
    (f : MvPolynomial Gamete ℝ) {x : Gamete → ℝ} (hx : ∑ g, x g = 1) :
    haploidTwoLocusGen θA θB ρ πA πB f x =
      (1 / 2) * eval x (twoLocusGenerator (2 * θA) (2 * θB) (2 * ρ) πA πB 0 0 f) := by
  have h1 : ∀ g : Gamete, eval x (neutralDrift (2 * θA) (2 * θB) (2 * ρ) πA πB g) =
      2 * (-ρ * recombSign g * gameteLD x + twoLocusMutDrift θA θB πA πB g x) := by
    intro g
    have hrec := twoLocusRecombStep_eq_sub_ld 1 hx g
    dsimp only [twoLocusRecombStep] at hrec
    have hld : gameteMargA x g.1 * gameteMargB x g.2 - x g = -recombSign g * gameteLD x := by
      linarith
    have hmA : eval x (margA (KB := 2) g.1) = gameteMargA x g.1 := by
      simp [margA, gameteMargA]
    have hmB : eval x (margB (KA := 2) g.2) = gameteMargB x g.2 := by
      simp [margB, gameteMargB]
    rw [eval_neutralDrift, hmA, hmB, twoLocusMutDrift]
    linear_combination (2 * ρ) * hld
  dsimp only [haploidTwoLocusGen]
  rw [twoLocusGenerator, map_add, map_mul, eval_C, zero_mul, add_zero, neutralGenerator,
    map_add, mul_add]
  simp only [map_sum, map_mul, map_sub, eval_X, eval_C]
  rw [add_comm]
  congr 1
  rw [mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [h1 g]
  ring

/-- Source: durrett2008, Thm 8.6, pp. 322–323; ethier_kurtz1986, ch. 4. -/
noncomputable def haploidTwoLocusGenFn (θA θB ρ : ℝ) (πA πB : Fin 2 → ℝ)
    (q : (Gamete → ℝ) → ℝ) : (Gamete → ℝ) → ℝ :=
  open scoped Classical in
  if h : q ∈ mvPolyFunctions Gamete then
    haploidTwoLocusGen θA θB ρ πA πB (Classical.choose h)
  else 0

/-- Source: durrett2008, Thm 8.6, pp. 322–323; ethier_kurtz1986, ch. 4. -/
theorem haploidTwoLocusGenFn_eval (θA θB ρ : ℝ) (πA πB : Fin 2 → ℝ)
    (f : MvPolynomial Gamete ℝ) :
    haploidTwoLocusGenFn θA θB ρ πA πB (fun x => eval x f) =
      haploidTwoLocusGen θA θB ρ πA πB f := by
  classical
  have hmem : (fun x => eval x f) ∈ mvPolyFunctions Gamete := ⟨f, rfl⟩
  simp only [haploidTwoLocusGenFn, dite_eq_left hmem]
  have heq : Classical.choose hmem = f :=
    mvPoly_eval_injective (Classical.choose_spec hmem)
  rw [heq]

private theorem twoLocusStepProb_drift_error {θA θB ρ : ℝ}
    (hθA : 0 ≤ θA) (hθB : 0 ≤ θB) (hρ : 0 ≤ ρ)
    {πA πB : Fin 2 → ℝ} (hπA0 : ∀ a, 0 ≤ πA a) (hπA1 : ∑ a, πA a = 1)
    (hπB0 : ∀ b, 0 ≤ πB b) (hπB1 : ∑ b, πB b = 1)
    {N : ℕ} (hN1 : 1 ≤ N) (hNθA : θA ≤ (N : ℝ)) (hNθB : θB ≤ (N : ℝ)) (hNρ : ρ ≤ (N : ℝ))
    {x : Gamete → ℝ} (hx : x ∈ gameteSimplex 2 2) (g : Gamete) :
    let p := twoLocusStepProb θA θB ρ πA πB N x
    let b := -ρ * recombSign g * gameteLD x + twoLocusMutDrift θA θB πA πB g x
    |(N : ℝ) * (p g - x g) - b| ≤
      (4 * θA * θB + 4 * ρ * (2 * θA + 2 * θB + 4 * θA * θB)) / (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
  have hN1r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have huA_clamp : min 1 (max 0 (θA / (N : ℝ))) = θA / (N : ℝ) := by
    rw [max_eq_right (div_nonneg hθA hNpos.le), min_eq_right ((div_le_one hNpos).mpr hNθA)]
  have huB_clamp : min 1 (max 0 (θB / (N : ℝ))) = θB / (N : ℝ) := by
    rw [max_eq_right (div_nonneg hθB hNpos.le), min_eq_right ((div_le_one hNpos).mpr hNθB)]
  have hr_clamp : min 1 (max 0 (ρ / (N : ℝ))) = ρ / (N : ℝ) := by
    rw [max_eq_right (div_nonneg hρ hNpos.le), min_eq_right ((div_le_one hNpos).mpr hNρ)]
  let uA : ℝ := θA / (N : ℝ)
  let uB : ℝ := θB / (N : ℝ)
  let r : ℝ := ρ / (N : ℝ)
  let xm : Gamete → ℝ := twoLocusMutStep uA uB πA πB x
  have hxm_mem : xm ∈ gameteSimplex 2 2 :=
    twoLocusMutStep_mem_simplex (div_nonneg hθA hNpos.le) ((div_le_one hNpos).mpr hNθA)
      (div_nonneg hθB hNpos.le) ((div_le_one hNpos).mpr hNθB) hπA0 hπA1 hπB0 hπB1 hx
  have hpeq : twoLocusStepProb θA θB ρ πA πB N x g =
      xm g - r * recombSign g * gameteLD xm := by
    dsimp only [twoLocusStepProb]
    rw [huA_clamp, huB_clamp, hr_clamp]
    exact twoLocusRecombStep_eq_sub_ld r hxm_mem.2 g
  have hx1 : ∀ g', x g' ≤ 1 := fun g' =>
    (Finset.single_le_sum (f := x) (fun g'' _ => hx.1 g'') (mem_univ g')).trans_eq hx.2
  have hxm1 : ∀ g', xm g' ≤ 1 := fun g' =>
    (Finset.single_le_sum (f := xm) (fun g'' _ => hxm_mem.1 g'') (mem_univ g')).trans_eq hxm_mem.2
  have hπA_le1 : ∀ a, πA a ≤ 1 := fun a =>
    (Finset.single_le_sum (f := πA) (fun a' _ => hπA0 a') (mem_univ a)).trans_eq hπA1
  have hπB_le1 : ∀ b, πB b ≤ 1 := fun b =>
    (Finset.single_le_sum (f := πB) (fun b' _ => hπB0 b') (mem_univ b)).trans_eq hπB1
  have hmA_le1 : ∀ a, gameteMargA x a ≤ 1 := fun a =>
    (Finset.single_le_sum (f := gameteMargA x)
      (fun a' _ => gameteMargA_nonneg hx.1 a') (mem_univ a)).trans_eq (gameteMargA_sum hx.2)
  have hmB_le1 : ∀ b, gameteMargB x b ≤ 1 := fun b =>
    (Finset.single_le_sum (f := gameteMargB x)
      (fun b' _ => gameteMargB_nonneg hx.1 b') (mem_univ b)).trans_eq (gameteMargB_sum hx.2)
  have hmut_err : ∀ g', |(N : ℝ) * (xm g' - x g') - twoLocusMutDrift θA θB πA πB g' x| ≤
      4 * θA * θB / (N : ℝ) := by
    intro g'
    have hrem : (N : ℝ) * (xm g' - x g') - twoLocusMutDrift θA θB πA πB g' x =
        (θA * θB / (N : ℝ)) * (πA g'.1 * πB g'.2 - πA g'.1 * gameteMargB x g'.2 -
          πB g'.2 * gameteMargA x g'.1 + x g') := by
      dsimp only [xm, twoLocusMutStep, twoLocusMutDrift, uA, uB]
      field_simp
      ring
    rw [hrem, abs_mul, abs_of_nonneg (by positivity : 0 ≤ θA * θB / (N : ℝ))]
    have h4 : |πA g'.1 * πB g'.2 - πA g'.1 * gameteMargB x g'.2 -
        πB g'.2 * gameteMargA x g'.1 + x g'| ≤ 4 := by
      have ha1 : 0 ≤ πA g'.1 * πB g'.2 := mul_nonneg (hπA0 _) (hπB0 _)
      have ha2 : πA g'.1 * πB g'.2 ≤ 1 :=
        mul_le_one_of_Icc (hπA0 _) (hπA_le1 _) (hπB0 _) (hπB_le1 _)
      have hb1 : 0 ≤ πA g'.1 * gameteMargB x g'.2 :=
        mul_nonneg (hπA0 _) (gameteMargB_nonneg hx.1 _)
      have hb2 : πA g'.1 * gameteMargB x g'.2 ≤ 1 :=
        mul_le_one_of_Icc (hπA0 _) (hπA_le1 _) (gameteMargB_nonneg hx.1 _) (hmB_le1 _)
      have hc1 : 0 ≤ πB g'.2 * gameteMargA x g'.1 :=
        mul_nonneg (hπB0 _) (gameteMargA_nonneg hx.1 _)
      have hc2 : πB g'.2 * gameteMargA x g'.1 ≤ 1 :=
        mul_le_one_of_Icc (hπB0 _) (hπB_le1 _) (gameteMargA_nonneg hx.1 _) (hmA_le1 _)
      have hd1 := hx.1 g'
      have hd2 := hx1 g'
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    calc (θA * θB / (N : ℝ)) * |πA g'.1 * πB g'.2 - πA g'.1 * gameteMargB x g'.2 -
          πB g'.2 * gameteMargA x g'.1 + x g'|
        ≤ (θA * θB / (N : ℝ)) * 4 := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = 4 * θA * θB / (N : ℝ) := by ring
  have hxm_diff : ∀ g', |xm g' - x g'| ≤ (2 * θA + 2 * θB + 4 * θA * θB) / (N : ℝ) := by
    intro g'
    have hmd : |twoLocusMutDrift θA θB πA πB g' x| ≤ 2 * θA + 2 * θB := by
      dsimp only [twoLocusMutDrift]
      have h1 : |πA g'.1 * gameteMargB x g'.2 - x g'| ≤ 2 := by
        have hp1 : 0 ≤ πA g'.1 * gameteMargB x g'.2 :=
          mul_nonneg (hπA0 _) (gameteMargB_nonneg hx.1 _)
        have hp2 : πA g'.1 * gameteMargB x g'.2 ≤ 1 :=
          mul_le_one_of_Icc (hπA0 _) (hπA_le1 _) (gameteMargB_nonneg hx.1 _) (hmB_le1 _)
        exact abs_le.mpr ⟨by linarith [hx1 g'], by linarith [hx.1 g']⟩
      have h2 : |πB g'.2 * gameteMargA x g'.1 - x g'| ≤ 2 := by
        have hp1 : 0 ≤ πB g'.2 * gameteMargA x g'.1 :=
          mul_nonneg (hπB0 _) (gameteMargA_nonneg hx.1 _)
        have hp2 : πB g'.2 * gameteMargA x g'.1 ≤ 1 :=
          mul_le_one_of_Icc (hπB0 _) (hπB_le1 _) (gameteMargA_nonneg hx.1 _) (hmA_le1 _)
        exact abs_le.mpr ⟨by linarith [hx1 g'], by linarith [hx.1 g']⟩
      calc |θA * (πA g'.1 * gameteMargB x g'.2 - x g') +
            θB * (πB g'.2 * gameteMargA x g'.1 - x g')|
          ≤ |θA * (πA g'.1 * gameteMargB x g'.2 - x g')| +
            |θB * (πB g'.2 * gameteMargA x g'.1 - x g')| := abs_add_le _ _
        _ ≤ θA * 2 + θB * 2 := by
            rw [abs_mul, abs_of_nonneg hθA, abs_mul, abs_of_nonneg hθB]
            exact add_le_add (mul_le_mul_of_nonneg_left h1 hθA) (mul_le_mul_of_nonneg_left h2 hθB)
        _ = 2 * θA + 2 * θB := by ring
    have htri := abs_sub_abs_le_abs_sub ((N : ℝ) * (xm g' - x g'))
      (twoLocusMutDrift θA θB πA πB g' x)
    have h4le : 4 * θA * θB / (N : ℝ) ≤ 4 * θA * θB :=
      div_le_self (by positivity) hN1r
    have hmul : (N : ℝ) * |xm g' - x g'| ≤ 2 * θA + 2 * θB + 4 * θA * θB := by
      rw [abs_mul, abs_of_nonneg hNpos.le] at htri
      linarith [hmut_err g']
    exact (le_div_iff₀' hNpos).mpr hmul
  have hld_diff : |gameteLD xm - gameteLD x| ≤
      4 * (2 * θA + 2 * θB + 4 * θA * θB) / (N : ℝ) := by
    have hprod_diff : ∀ a b : Gamete,
        |xm a * xm b - x a * x b| ≤ |xm a - x a| + |xm b - x b| := by
      intro a b
      have heq : xm a * xm b - x a * x b = (xm a - x a) * xm b + x a * (xm b - x b) := by ring
      rw [heq]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg (hxm_mem.1 b)]
        exact mul_le_of_le_one_right (abs_nonneg _) (hxm1 b)
      · rw [abs_mul, abs_of_nonneg (hx.1 a)]
        exact mul_le_of_le_one_left (abs_nonneg _) (hx1 a)
    dsimp only [gameteLD, durrettFourGameteLD]
    have hre : xm (0, 0) * xm (1, 1) - xm (0, 1) * xm (1, 0) -
        (x (0, 0) * x (1, 1) - x (0, 1) * x (1, 0)) =
        (xm (0, 0) * xm (1, 1) - x (0, 0) * x (1, 1)) -
        (xm (0, 1) * xm (1, 0) - x (0, 1) * x (1, 0)) := by ring
    rw [hre]
    have h1 := (abs_sub _ _).trans (add_le_add (hprod_diff (0, 0) (1, 1))
      (hprod_diff (0, 1) (1, 0)))
    have h4eq : 4 * (2 * θA + 2 * θB + 4 * θA * θB) / (N : ℝ) =
        (2 * θA + 2 * θB + 4 * θA * θB) / (N : ℝ) + (2 * θA + 2 * θB + 4 * θA * θB) / (N : ℝ) +
        (2 * θA + 2 * θB + 4 * θA * θB) / (N : ℝ) + (2 * θA + 2 * θB + 4 * θA * θB) / (N : ℝ) := by
      ring
    linarith [hxm_diff (0, 0), hxm_diff (1, 1), hxm_diff (0, 1), hxm_diff (1, 0), h4eq]
  dsimp only
  rw [hpeq]
  have hsplit : (N : ℝ) * (xm g - r * recombSign g * gameteLD xm - x g) -
      (-ρ * recombSign g * gameteLD x + twoLocusMutDrift θA θB πA πB g x) =
      ((N : ℝ) * (xm g - x g) - twoLocusMutDrift θA θB πA πB g x) -
        ρ * recombSign g * (gameteLD xm - gameteLD x) := by
    dsimp only [r]; field_simp; ring
  rw [hsplit]
  have hsign : |recombSign g| = 1 := by
    dsimp only [recombSign, durrettRecombinationSign]
    split_ifs <;> norm_num
  have hrec_err : |ρ * recombSign g * (gameteLD xm - gameteLD x)| ≤
      4 * ρ * (2 * θA + 2 * θB + 4 * θA * θB) / (N : ℝ) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hρ, hsign, mul_one]
    calc ρ * |gameteLD xm - gameteLD x|
        ≤ ρ * (4 * (2 * θA + 2 * θB + 4 * θA * θB) / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hld_diff hρ
      _ = 4 * ρ * (2 * θA + 2 * θB + 4 * θA * θB) / (N : ℝ) := by ring
  calc _ ≤ |(N : ℝ) * (xm g - x g) - twoLocusMutDrift θA θB πA πB g x| +
        |ρ * recombSign g * (gameteLD xm - gameteLD x)| := abs_sub _ _
    _ ≤ 4 * θA * θB / (N : ℝ) +
        4 * ρ * (2 * θA + 2 * θB + 4 * θA * θB) / (N : ℝ) :=
        add_le_add (hmut_err g) hrec_err
    _ = (4 * θA * θB + 4 * ρ * (2 * θA + 2 * θB + 4 * θA * θB)) / (N : ℝ) := by ring

/-- Source: durrett2008, Thm 8.6, pp. 322–323; ewens2004, ch. 5; ethier_kurtz1986, ch. 4. -/
theorem haploidTwoLocusWF_generatorError_le {θA θB ρ : ℝ}
    (hθA : 0 ≤ θA) (hθB : 0 ≤ θB) (hρ : 0 ≤ ρ)
    {πA πB : Fin 2 → ℝ} (hπA0 : ∀ a, 0 ≤ πA a) (hπA1 : ∑ a, πA a = 1)
    (hπB0 : ∀ b, 0 ≤ πB b) (hπB1 : ∑ b, πB b = 1) (f : MvPolynomial Gamete ℝ) :
    ∃ C ≥ 0, ∀ᶠ N in atTop, ∀ k : Simplex4 N,
      |(N : ℝ) * ((haploidTwoLocusWFChain θA θB ρ πA πB hπA0 hπA1 hπB0 hπB1 N).expect
          (fun k' => eval (gameteGrid k') f) k - eval (gameteGrid k) f) -
        haploidTwoLocusGen θA θB ρ πA πB f (gameteGrid k)| ≤ C / (N : ℝ) := by
  obtain ⟨C1, hC1, ht1⟩ := mvPoly_taylor1_unitCube f
  obtain ⟨C3, hC3, ht3⟩ := mvPoly_taylor3_unitCube f
  have hLip2 : ∀ g h : Gamete, ∃ L ≥ 0, ∀ x ∈ unitCube Gamete, ∀ y ∈ unitCube Gamete,
      |eval y (pderiv h (pderiv g f)) - eval x (pderiv h (pderiv g f))| ≤
        L * ∑ a, |y a - x a| := fun g h => mvPoly_lipschitz_unitCube (pderiv h (pderiv g f))
  choose L2 hL20 hL2 using hLip2
  obtain ⟨B1, hB1def⟩ : ∃ B1 : ℝ, B1 = ∑ g : Gamete, mvPolyCoeffNorm (pderiv g f) := ⟨_, rfl⟩
  obtain ⟨B2, hB2def⟩ : ∃ B2 : ℝ, B2 = ∑ g : Gamete, ∑ h : Gamete,
      mvPolyCoeffNorm (pderiv h (pderiv g f)) := ⟨_, rfl⟩
  obtain ⟨B3, hB3def⟩ : ∃ B3 : ℝ, B3 = ∑ g : Gamete, ∑ h : Gamete, ∑ l : Gamete,
      mvPolyCoeffNorm (pderiv l (pderiv h (pderiv g f))) := ⟨_, rfl⟩
  obtain ⟨L2max, hL2maxdef⟩ : ∃ L2max : ℝ, L2max = ∑ g : Gamete, ∑ h : Gamete, L2 g h := ⟨_, rfl⟩
  obtain ⟨Dmax, hDmaxdef⟩ : ∃ Dmax : ℝ, Dmax = ρ + 2 * θA + 2 * θB := ⟨_, rfl⟩
  obtain ⟨Kdrift, hKdriftdef⟩ : ∃ Kdrift : ℝ,
      Kdrift = 4 * θA * θB + 4 * ρ * (2 * θA + 2 * θB + 4 * θA * θB) := ⟨_, rfl⟩
  obtain ⟨Kstep, hKstepdef⟩ : ∃ Kstep : ℝ, Kstep = Dmax + Kdrift := ⟨_, rfl⟩
  have hB1 : 0 ≤ B1 := hB1def ▸ Finset.sum_nonneg fun _ _ => mvPolyCoeffNorm_nonneg _
  have hB2 : 0 ≤ B2 := hB2def ▸ Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mvPolyCoeffNorm_nonneg _
  have hB3 : 0 ≤ B3 := hB3def ▸ Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => mvPolyCoeffNorm_nonneg _
  have hL2max : 0 ≤ L2max := hL2maxdef ▸ Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    hL20 _ _
  have hDmax : 0 ≤ Dmax := by rw [hDmaxdef]; positivity
  have hKdrift : 0 ≤ Kdrift := by rw [hKdriftdef]; positivity
  have hKstep : 0 ≤ Kstep := by rw [hKstepdef]; positivity
  let C : ℝ :=
    12 * C3 +
    (1 / 6) * B3 +
    (1 / 2) * (3 * B2 * Kstep + 4 * L2max * Kstep) +
    4 * C1 * Kstep ^ 2 +
    B1 * Kdrift
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  let N₀ : ℕ := max 1 (max ⌈θA⌉₊ (max ⌈θB⌉₊ ⌈ρ⌉₊))
  filter_upwards [eventually_ge_atTop N₀] with N hN k
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN1r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hNθA : θA ≤ (N : ℝ) := (Nat.le_ceil θA).trans (by
    exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN)
  have hNθB : θB ≤ (N : ℝ) := (Nat.le_ceil θB).trans (by
    exact_mod_cast le_trans
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hN)
  have hNρ : ρ ≤ (N : ℝ) := (Nat.le_ceil ρ).trans (by
    exact_mod_cast le_trans
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hN)
  let ch := haploidTwoLocusWFChain θA θB ρ πA πB hπA0 hπA1 hπB0 hπB1 N
  let x : Gamete → ℝ := gameteGrid k
  let p : Gamete → ℝ := twoLocusStepProb θA θB ρ πA πB N x
  have hx_simp : x ∈ gameteSimplex 2 2 := gameteGrid_mem_simplex hN1 k
  have hx : x ∈ unitCube Gamete := gameteGrid_mem_unitCube hN1 k
  have hp_simp : p ∈ gameteSimplex 2 2 :=
    twoLocusStepProb_mem_simplex θA θB ρ hπA0 hπA1 hπB0 hπB1 N hx_simp
  have hp : p ∈ unitCube Gamete := fun g =>
    ⟨hp_simp.1 g,
      (Finset.single_le_sum (f := p) (fun g' _ => hp_simp.1 g') (mem_univ g)).trans_eq hp_simp.2⟩
  let drift : Gamete → ℝ := fun g =>
    -ρ * recombSign g * gameteLD x + twoLocusMutDrift θA θB πA πB g x
  have hdrift_le : ∀ g, |drift g| ≤ Dmax := by
    intro g
    rw [hDmaxdef]
    have hsign : |recombSign g| = 1 := by
      dsimp only [recombSign, durrettRecombinationSign]; split_ifs <;> norm_num
    have hld1 : |gameteLD x| ≤ 1 := by
      dsimp only [gameteLD, durrettFourGameteLD]
      have h00 := hx (0, 0); have h11 := hx (1, 1); have h01 := hx (0, 1); have h10 := hx (1, 0)
      have ha1 : 0 ≤ x (0, 0) * x (1, 1) := mul_nonneg h00.1 h11.1
      have ha2 : x (0, 0) * x (1, 1) ≤ 1 := mul_le_one_of_Icc h00.1 h00.2 h11.1 h11.2
      have hb1 : 0 ≤ x (0, 1) * x (1, 0) := mul_nonneg h01.1 h10.1
      have hb2 : x (0, 1) * x (1, 0) ≤ 1 := mul_le_one_of_Icc h01.1 h01.2 h10.1 h10.2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hπA1' : ∀ a, πA a ≤ 1 := fun a =>
      (Finset.single_le_sum (f := πA) (fun a' _ => hπA0 a') (mem_univ a)).trans_eq hπA1
    have hπB1' : ∀ b, πB b ≤ 1 := fun b =>
      (Finset.single_le_sum (f := πB) (fun b' _ => hπB0 b') (mem_univ b)).trans_eq hπB1
    have hmA1 : ∀ a, gameteMargA x a ≤ 1 := fun a =>
      (Finset.single_le_sum (f := gameteMargA x)
        (fun a' _ => gameteMargA_nonneg hx_simp.1 a') (mem_univ a)).trans_eq
        (gameteMargA_sum hx_simp.2)
    have hmB1 : ∀ b, gameteMargB x b ≤ 1 := fun b =>
      (Finset.single_le_sum (f := gameteMargB x)
        (fun b' _ => gameteMargB_nonneg hx_simp.1 b') (mem_univ b)).trans_eq
        (gameteMargB_sum hx_simp.2)
    have hrec : |-ρ * recombSign g * gameteLD x| ≤ ρ := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hρ, hsign, mul_one]
      exact mul_le_of_le_one_right hρ hld1
    have hmut : |twoLocusMutDrift θA θB πA πB g x| ≤ 2 * θA + 2 * θB := by
      dsimp only [twoLocusMutDrift]
      have h1 : |πA g.1 * gameteMargB x g.2 - x g| ≤ 2 := by
        have p0 : 0 ≤ πA g.1 * gameteMargB x g.2 :=
          mul_nonneg (hπA0 _) (gameteMargB_nonneg hx_simp.1 _)
        have p1 : πA g.1 * gameteMargB x g.2 ≤ 1 :=
          mul_le_one_of_Icc (hπA0 _) (hπA1' _) (gameteMargB_nonneg hx_simp.1 _) (hmB1 _)
        exact abs_le.mpr ⟨by linarith [(hx g).2], by linarith [(hx g).1]⟩
      have h2 : |πB g.2 * gameteMargA x g.1 - x g| ≤ 2 := by
        have p0 : 0 ≤ πB g.2 * gameteMargA x g.1 :=
          mul_nonneg (hπB0 _) (gameteMargA_nonneg hx_simp.1 _)
        have p1 : πB g.2 * gameteMargA x g.1 ≤ 1 :=
          mul_le_one_of_Icc (hπB0 _) (hπB1' _) (gameteMargA_nonneg hx_simp.1 _) (hmA1 _)
        exact abs_le.mpr ⟨by linarith [(hx g).2], by linarith [(hx g).1]⟩
      calc _ ≤ |θA * (πA g.1 * gameteMargB x g.2 - x g)| +
            |θB * (πB g.2 * gameteMargA x g.1 - x g)| := abs_add_le _ _
        _ ≤ θA * 2 + θB * 2 := by
            rw [abs_mul, abs_of_nonneg hθA, abs_mul, abs_of_nonneg hθB]
            exact add_le_add (mul_le_mul_of_nonneg_left h1 hθA) (mul_le_mul_of_nonneg_left h2 hθB)
        _ = 2 * θA + 2 * θB := by ring
    exact (abs_add_le _ _).trans (by linarith)
  have hpx_err : ∀ g, |(N : ℝ) * (p g - x g) - drift g| ≤ Kdrift / (N : ℝ) := by
    intro g
    rw [hKdriftdef]
    exact twoLocusStepProb_drift_error hθA hθB hρ hπA0 hπA1 hπB0 hπB1 hN1 hNθA hNθB hNρ hx_simp g
  have hpx_le : ∀ g, |p g - x g| ≤ Kstep / (N : ℝ) := by
    intro g
    have htri := abs_sub_abs_le_abs_sub ((N : ℝ) * (p g - x g)) (drift g)
    have hkd : Kdrift / (N : ℝ) ≤ Kdrift := div_le_self hKdrift hN1r
    rw [abs_mul, abs_of_nonneg hNpos.le] at htri
    exact (le_div_iff₀' hNpos).mpr (by rw [hKstepdef]; linarith [hpx_err g, hdrift_le g])
  let R3 : Simplex4 N → ℝ := fun k' =>
    eval (gameteGrid k') f - eval p f -
      ∑ g, (gameteGrid k' g - p g) * eval p (pderiv g f) -
      (1 / 2) * ∑ g, ∑ h, (gameteGrid k' g - p g) * (gameteGrid k' h - p h) *
        eval p (pderiv h (pderiv g f)) -
      (1 / 6) * ∑ g, ∑ h, ∑ l, (gameteGrid k' g - p g) * (gameteGrid k' h - p h) *
        (gameteGrid k' l - p l) * eval p (pderiv l (pderiv h (pderiv g f)))
  have hER3 : |ch.expect R3 k| ≤ 12 * C3 / (N : ℝ) ^ 2 := by
    have hpt : ∀ k', |R3 k'| ≤ C3 * ∑ g : Gamete, (gameteGrid k' g - p g) ^ 4 := fun k' =>
      ht3 p hp (gameteGrid k') (gameteGrid_mem_unitCube hN1 k')
    calc |ch.expect R3 k|
        ≤ ∑ k', ch.P k k' * |R3 k'| := by
          rw [ch.expect_apply]
          refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k' _ => ?_)
          rw [abs_mul, abs_of_nonneg (ch.nonneg k k')]
      _ ≤ ∑ k', ch.P k k' * (C3 * ∑ g : Gamete, (gameteGrid k' g - p g) ^ 4) :=
          Finset.sum_le_sum fun k' _ => mul_le_mul_of_nonneg_left (hpt k') (ch.nonneg k k')
      _ = C3 * ∑ g : Gamete, ∑ k', multinomProb N p k' * (gameteGrid k' g - p g) ^ 4 := by
          simp only [mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun k' _ => ?_
          dsimp only [ch, haploidTwoLocusWFChain, p, x]
          ring
      _ ≤ C3 * ∑ _g : Gamete, (3 / (N : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun g _ => multinom_fourth_central_le hN1 hp_simp g) hC3
      _ = 12 * C3 / (N : ℝ) ^ 2 := by
          have hcard : (Fintype.card Gamete : ℝ) = 4 := by norm_num
          simp only [sum_const, card_univ, nsmul_eq_mul, hcard]
          ring
  have hE_decomp : ch.expect (fun k' => eval (gameteGrid k') f) k - eval p f =
      (1 / 2) * ∑ g : Gamete, ∑ h : Gamete,
          (p g * ((if g = h then 1 else 0) - p h) / (N : ℝ)) *
            eval p (pderiv h (pderiv g f)) +
        (1 / 6) * ∑ g : Gamete, ∑ h : Gamete, ∑ l : Gamete,
          ch.expect (fun k' => (gameteGrid k' g - p g) * (gameteGrid k' h - p h) *
            (gameteGrid k' l - p l)) k * eval p (pderiv l (pderiv h (pderiv g f))) +
        ch.expect R3 k := by
    have hE1 : ∑ g : Gamete,
        ch.expect (fun k' => (gameteGrid k' g - p g) * eval p (pderiv g f)) k = 0 := by
      refine Finset.sum_eq_zero fun g _ => ?_
      have hs : ch.expect (fun k' => (gameteGrid k' g - p g) * eval p (pderiv g f)) k =
          (∑ k', multinomProb N p k' * (gameteGrid k' g - p g)) * eval p (pderiv g f) := by
        simp only [ch.expect_apply, sum_mul]
        refine Finset.sum_congr rfl fun k' _ => ?_
        change multinomProb N p k' * ((gameteGrid k' g - p g) * eval p (pderiv g f)) = _
        ring
      rw [hs, multinom_expect_freq hN1 hp_simp.2 g, zero_mul]
    have hE2 : ∑ g : Gamete, ∑ h : Gamete,
        ch.expect (fun k' => (gameteGrid k' g - p g) * (gameteGrid k' h - p h) *
          eval p (pderiv h (pderiv g f))) k =
        ∑ g : Gamete, ∑ h : Gamete,
          (p g * ((if g = h then 1 else 0) - p h) / (N : ℝ)) *
            eval p (pderiv h (pderiv g f)) := by
      refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => ?_
      have hs : ch.expect (fun k' => (gameteGrid k' g - p g) * (gameteGrid k' h - p h) *
          eval p (pderiv h (pderiv g f))) k =
          (∑ k', multinomProb N p k' * ((gameteGrid k' g - p g) * (gameteGrid k' h - p h))) *
            eval p (pderiv h (pderiv g f)) := by
        simp only [ch.expect_apply, sum_mul]
        refine Finset.sum_congr rfl fun k' _ => ?_
        change multinomProb N p k' *
          ((gameteGrid k' g - p g) * (gameteGrid k' h - p h) * eval p (pderiv h (pderiv g f))) = _
        ring
      rw [hs, multinom_cov_freq hN1 hp_simp.2 g h]
    have hE3 : ∀ g h l, ch.expect (fun k' => (gameteGrid k' g - p g) *
        (gameteGrid k' h - p h) * (gameteGrid k' l - p l) *
        eval p (pderiv l (pderiv h (pderiv g f)))) k =
        ch.expect (fun k' => (gameteGrid k' g - p g) * (gameteGrid k' h - p h) *
          (gameteGrid k' l - p l)) k * eval p (pderiv l (pderiv h (pderiv g f))) := by
      intro g h l
      simp only [ch.expect_apply, sum_mul]
      exact Finset.sum_congr rfl fun k' _ => by ring
    have hR3_eq : ch.expect R3 k =
        ch.expect (fun k' => eval (gameteGrid k') f) k - eval p f -
          (∑ g : Gamete, ch.expect (fun k' => (gameteGrid k' g - p g) * eval p (pderiv g f)) k) -
          (1 / 2) * (∑ g : Gamete, ∑ h : Gamete,
            ch.expect (fun k' => (gameteGrid k' g - p g) * (gameteGrid k' h - p h) *
              eval p (pderiv h (pderiv g f))) k) -
          (1 / 6) * (∑ g : Gamete, ∑ h : Gamete, ∑ l : Gamete,
            ch.expect (fun k' => (gameteGrid k' g - p g) * (gameteGrid k' h - p h) *
              (gameteGrid k' l - p l) * eval p (pderiv l (pderiv h (pderiv g f)))) k) := by
      have hsub4 : ∀ a b : Simplex4 N → ℝ,
          ch.expect (fun k' => a k' - b k') k = ch.expect a k - ch.expect b k := fun a b =>
        congrFun (ch.expect_sub_fun a b) k
      dsimp only [R3]
      rw [hsub4, hsub4, hsub4, hsub4, congrFun (ch.expect_const (eval p f)) k,
        finChain_expect_sum ch univ,
        finChain_expect_const_mul ch (1 / 2), finChain_expect_sum ch univ,
        finChain_expect_const_mul ch (1 / 6), finChain_expect_sum ch univ]
      simp_rw [finChain_expect_sum ch univ]
    rw [hE1, hE2] at hR3_eq
    simp_rw [hE3] at hR3_eq
    linarith
  have hT3 : |(N : ℝ) * ((1 / 6) * ∑ g : Gamete, ∑ h : Gamete, ∑ l : Gamete,
      ch.expect (fun k' => (gameteGrid k' g - p g) * (gameteGrid k' h - p h) *
        (gameteGrid k' l - p l)) k * eval p (pderiv l (pderiv h (pderiv g f))))| ≤
      (1 / 6) * B3 / (N : ℝ) := by
    rw [abs_mul, abs_of_nonneg hNpos.le, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 6)]
    have hsum : |∑ g : Gamete, ∑ h : Gamete, ∑ l : Gamete,
        ch.expect (fun k' => (gameteGrid k' g - p g) * (gameteGrid k' h - p h) *
          (gameteGrid k' l - p l)) k * eval p (pderiv l (pderiv h (pderiv g f)))| ≤
        (1 / (N : ℝ) ^ 2) * B3 := by
      calc _ ≤ ∑ g, ∑ h, ∑ l,
            |ch.expect (fun k' => (gameteGrid k' g - p g) * (gameteGrid k' h - p h) *
              (gameteGrid k' l - p l)) k * eval p (pderiv l (pderiv h (pderiv g f)))| := by
            refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun g _ => ?_)
            exact (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun h _ =>
              abs_sum_le_sum_abs _ _)
        _ ≤ ∑ g, ∑ h, ∑ l,
            (1 / (N : ℝ) ^ 2) * mvPolyCoeffNorm (pderiv l (pderiv h (pderiv g f))) := by
            refine Finset.sum_le_sum fun g _ => Finset.sum_le_sum fun h _ =>
              Finset.sum_le_sum fun l _ => ?_
            rw [abs_mul]
            exact mul_le_mul (multinom_third_central_abs_le hN1 hp_simp g h l)
              (abs_eval_le_mvPolyCoeffNorm _ hp) (abs_nonneg _) (by positivity)
        _ = (1 / (N : ℝ) ^ 2) * B3 := by simp only [← mul_sum, hB3def]
    calc (N : ℝ) * ((1 / 6) * _) ≤ (N : ℝ) * ((1 / 6) * ((1 / (N : ℝ) ^ 2) * B3)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (by positivity)) hNpos.le
      _ = (1 / 6) * B3 / (N : ℝ) := by field_simp
  have hT2 : |(N : ℝ) * ((1 / 2) * ∑ g : Gamete, ∑ h : Gamete,
      (p g * ((if g = h then 1 else 0) - p h) / (N : ℝ)) * eval p (pderiv h (pderiv g f))) -
      (1 / 2) * ∑ g : Gamete, ∑ h : Gamete,
        x g * ((if g = h then 1 else 0) - x h) * eval x (pderiv g (pderiv h f))| ≤
      (1 / 2) * (3 * B2 * Kstep + 4 * L2max * Kstep) / (N : ℝ) := by
    have hcomm_pderiv : ∀ g h : Gamete, pderiv g (pderiv h f) = pderiv h (pderiv g f) := fun g h =>
      pderiv_comm f g h
    have heq : (N : ℝ) * ((1 / 2) * ∑ g : Gamete, ∑ h : Gamete,
        (p g * ((if g = h then 1 else 0) - p h) / (N : ℝ)) * eval p (pderiv h (pderiv g f))) -
        (1 / 2) * ∑ g : Gamete, ∑ h : Gamete,
          x g * ((if g = h then 1 else 0) - x h) * eval x (pderiv g (pderiv h f)) =
        (1 / 2) * ∑ g : Gamete, ∑ h : Gamete,
          ((p g * ((if g = h then 1 else 0) - p h) - x g * ((if g = h then 1 else 0) - x h)) *
              eval p (pderiv h (pderiv g f)) +
            x g * ((if g = h then 1 else 0) - x h) *
              (eval p (pderiv h (pderiv g f)) - eval x (pderiv h (pderiv g f)))) := by
      have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
      simp_rw [hcomm_pderiv, mul_sum, ← sum_sub_distrib]
      refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => ?_
      field_simp
      ring
    rw [heq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hsum_le : |∑ g : Gamete, ∑ h : Gamete,
        ((p g * ((if g = h then 1 else 0) - p h) - x g * ((if g = h then 1 else 0) - x h)) *
            eval p (pderiv h (pderiv g f)) +
          x g * ((if g = h then 1 else 0) - x h) *
            (eval p (pderiv h (pderiv g f)) - eval x (pderiv h (pderiv g f))))| ≤
        (3 * B2 * Kstep + 4 * L2max * Kstep) / (N : ℝ) := by
      calc _ ≤ ∑ g : Gamete, ∑ h : Gamete,
            |(p g * ((if g = h then 1 else 0) - p h) - x g * ((if g = h then 1 else 0) - x h)) *
                eval p (pderiv h (pderiv g f)) +
              x g * ((if g = h then 1 else 0) - x h) *
                (eval p (pderiv h (pderiv g f)) - eval x (pderiv h (pderiv g f)))| :=
            (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun g _ => abs_sum_le_sum_abs _ _)
        _ ≤ ∑ g : Gamete, ∑ h : Gamete,
            (3 * (Kstep / (N : ℝ)) * mvPolyCoeffNorm (pderiv h (pderiv g f)) +
              4 * L2 g h * (Kstep / (N : ℝ))) := by
            refine Finset.sum_le_sum fun g _ => Finset.sum_le_sum fun h _ => ?_
            refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [abs_mul]
              have hcov_diff : |p g * ((if g = h then 1 else 0) - p h) -
                  x g * ((if g = h then 1 else 0) - x h)| ≤ 3 * (Kstep / (N : ℝ)) := by
                have hd : p g * ((if g = h then 1 else 0) - p h) -
                    x g * ((if g = h then 1 else 0) - x h) =
                    (if g = h then (p g - x g) else 0) -
                      ((p g - x g) * p h + x g * (p h - x h)) := by
                  split_ifs <;> ring
                rw [hd]
                have h1 : |if g = h then (p g - x g) else 0| ≤ |p g - x g| := by
                  split_ifs <;> simp
                have h2 : |(p g - x g) * p h| ≤ |p g - x g| := by
                  rw [abs_mul, abs_of_nonneg (hp h).1]
                  exact mul_le_of_le_one_right (abs_nonneg _) (hp h).2
                have h3 : |x g * (p h - x h)| ≤ |p h - x h| := by
                  rw [abs_mul, abs_of_nonneg (hx g).1]
                  exact mul_le_of_le_one_left (abs_nonneg _) (hx g).2
                have htri := (abs_sub _ _).trans (add_le_add h1
                  ((abs_add_le _ _).trans (add_le_add h2 h3)))
                linarith [hpx_le g, hpx_le h]
              exact mul_le_mul hcov_diff (abs_eval_le_mvPolyCoeffNorm _ hp)
                (abs_nonneg _) (by positivity)
            · rw [abs_mul]
              have hxcov : |x g * ((if g = h then 1 else 0) - x h)| ≤ 1 := by
                rw [abs_mul, abs_of_nonneg (hx g).1]
                have h2 : |(if g = h then (1 : ℝ) else 0) - x h| ≤ 1 := by
                  split_ifs <;> exact abs_le.mpr ⟨by linarith [(hx h).2], by linarith [(hx h).1]⟩
                exact mul_le_one_of_Icc (hx g).1 (hx g).2 (abs_nonneg _) h2
              have hsumpx : ∑ a : Gamete, |p a - x a| ≤ 4 * (Kstep / (N : ℝ)) := by
                calc ∑ a : Gamete, |p a - x a| ≤ ∑ _a : Gamete, (Kstep / (N : ℝ)) :=
                      Finset.sum_le_sum fun a _ => hpx_le a
                  _ = 4 * (Kstep / (N : ℝ)) := by simp
              have hlip : |eval p (pderiv h (pderiv g f)) - eval x (pderiv h (pderiv g f))| ≤
                  L2 g h * (4 * (Kstep / (N : ℝ))) :=
                (hL2 g h x hx p hp).trans (mul_le_mul_of_nonneg_left hsumpx (hL20 g h))
              calc |x g * ((if g = h then 1 else 0) - x h)| *
                    |eval p (pderiv h (pderiv g f)) - eval x (pderiv h (pderiv g f))|
                  ≤ 1 * (L2 g h * (4 * (Kstep / (N : ℝ)))) :=
                    mul_le_mul hxcov hlip (abs_nonneg _) zero_le_one
                _ = 4 * L2 g h * (Kstep / (N : ℝ)) := by ring
        _ = (3 * B2 * Kstep + 4 * L2max * Kstep) / (N : ℝ) := by
            simp only [sum_add_distrib, ← mul_sum, ← sum_mul, hB2def, hL2maxdef]
            ring
    calc (1 / 2) * _ ≤ (1 / 2) * ((3 * B2 * Kstep + 4 * L2max * Kstep) / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (1 / 2) * (3 * B2 * Kstep + 4 * L2max * Kstep) / (N : ℝ) := by ring
  have hT1 : |(N : ℝ) * (eval p f - eval x f) - ∑ g : Gamete, drift g * eval x (pderiv g f)| ≤
      (4 * C1 * Kstep ^ 2 + B1 * Kdrift) / (N : ℝ) := by
    have hsplit : (N : ℝ) * (eval p f - eval x f) - ∑ g : Gamete, drift g * eval x (pderiv g f) =
        (N : ℝ) * (eval p f - eval x f - ∑ g : Gamete, (p g - x g) * eval x (pderiv g f)) +
          ∑ g : Gamete, ((N : ℝ) * (p g - x g) - drift g) * eval x (pderiv g f) := by
      have hsum_eq : ∑ g : Gamete, ((N : ℝ) * (p g - x g) - drift g) * eval x (pderiv g f) =
          (N : ℝ) * (∑ g : Gamete, (p g - x g) * eval x (pderiv g f)) -
            ∑ g : Gamete, drift g * eval x (pderiv g f) := by
        rw [mul_sum, ← sum_sub_distrib]
        exact Finset.sum_congr rfl fun g _ => by ring
      rw [hsum_eq]
      ring
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    have ha : |(N : ℝ) * (eval p f - eval x f -
        ∑ g : Gamete, (p g - x g) * eval x (pderiv g f))| ≤ 4 * C1 * Kstep ^ 2 / (N : ℝ) := by
      rw [abs_mul, abs_of_nonneg hNpos.le]
      have hsqsum : ∑ g : Gamete, (p g - x g) ^ 2 ≤ 4 * (Kstep / (N : ℝ)) ^ 2 := by
        calc ∑ g : Gamete, (p g - x g) ^ 2 ≤ ∑ _g : Gamete, (Kstep / (N : ℝ)) ^ 2 := by
              refine Finset.sum_le_sum fun g _ => ?_
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hpx_le g) 2
          _ = 4 * (Kstep / (N : ℝ)) ^ 2 := by simp
      calc (N : ℝ) * |eval p f - eval x f - ∑ g : Gamete, (p g - x g) * eval x (pderiv g f)|
          ≤ (N : ℝ) * (C1 * ∑ g : Gamete, (p g - x g) ^ 2) :=
            mul_le_mul_of_nonneg_left (ht1 x hx p hp) hNpos.le
        _ ≤ (N : ℝ) * (C1 * (4 * (Kstep / (N : ℝ)) ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqsum hC1) hNpos.le
        _ = 4 * C1 * Kstep ^ 2 / (N : ℝ) := by field_simp
    have hb : |∑ g : Gamete, ((N : ℝ) * (p g - x g) - drift g) * eval x (pderiv g f)| ≤
        B1 * Kdrift / (N : ℝ) := by
      calc _ ≤ ∑ g : Gamete, |((N : ℝ) * (p g - x g) - drift g) * eval x (pderiv g f)| :=
            abs_sum_le_sum_abs _ _
        _ ≤ ∑ g : Gamete, (Kdrift / (N : ℝ)) * mvPolyCoeffNorm (pderiv g f) := by
            refine Finset.sum_le_sum fun g _ => ?_
            rw [abs_mul]
            exact mul_le_mul (hpx_err g) (abs_eval_le_mvPolyCoeffNorm _ hx)
              (abs_nonneg _) (by positivity)
        _ = B1 * Kdrift / (N : ℝ) := by rw [← mul_sum, ← hB1def]; ring
    calc _ ≤ 4 * C1 * Kstep ^ 2 / (N : ℝ) + B1 * Kdrift / (N : ℝ) := add_le_add ha hb
      _ = (4 * C1 * Kstep ^ 2 + B1 * Kdrift) / (N : ℝ) := by ring
  have hTR3 : |(N : ℝ) * ch.expect R3 k| ≤ 12 * C3 / (N : ℝ) := by
    rw [abs_mul, abs_of_nonneg hNpos.le]
    calc (N : ℝ) * |ch.expect R3 k| ≤ (N : ℝ) * (12 * C3 / (N : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hER3 hNpos.le
      _ = 12 * C3 / (N : ℝ) := by field_simp
  have htotal : (N : ℝ) * (ch.expect (fun k' => eval (gameteGrid k') f) k - eval x f) -
      haploidTwoLocusGen θA θB ρ πA πB f x =
      ((N : ℝ) * (eval p f - eval x f) - ∑ g : Gamete, drift g * eval x (pderiv g f)) +
      ((N : ℝ) * ((1 / 2) * ∑ g : Gamete, ∑ h : Gamete,
        (p g * ((if g = h then 1 else 0) - p h) / (N : ℝ)) * eval p (pderiv h (pderiv g f))) -
        (1 / 2) * ∑ g : Gamete, ∑ h : Gamete,
          x g * ((if g = h then 1 else 0) - x h) * eval x (pderiv g (pderiv h f))) +
      (N : ℝ) * ((1 / 6) * ∑ g : Gamete, ∑ h : Gamete, ∑ l : Gamete,
        ch.expect (fun k' => (gameteGrid k' g - p g) * (gameteGrid k' h - p h) *
          (gameteGrid k' l - p l)) k * eval p (pderiv l (pderiv h (pderiv g f)))) +
      (N : ℝ) * ch.expect R3 k := by
    have h1 : ch.expect (fun k' => eval (gameteGrid k') f) k - eval x f =
        (ch.expect (fun k' => eval (gameteGrid k') f) k - eval p f) + (eval p f - eval x f) := by
      ring
    rw [h1, hE_decomp]
    dsimp only [haploidTwoLocusGen, drift]
    ring
  change |(N : ℝ) * (ch.expect (fun k' => eval (gameteGrid k') f) k - eval x f) -
      haploidTwoLocusGen θA θB ρ πA πB f x| ≤ C / (N : ℝ)
  rw [htotal]
  have htri1 := abs_add_le
    (((N : ℝ) * (eval p f - eval x f) - ∑ g : Gamete, drift g * eval x (pderiv g f)) +
    ((N : ℝ) * ((1 / 2) * ∑ g : Gamete, ∑ h : Gamete,
      (p g * ((if g = h then 1 else 0) - p h) / (N : ℝ)) * eval p (pderiv h (pderiv g f))) -
      (1 / 2) * ∑ g : Gamete, ∑ h : Gamete,
        x g * ((if g = h then 1 else 0) - x h) * eval x (pderiv g (pderiv h f))) +
    (N : ℝ) * ((1 / 6) * ∑ g : Gamete, ∑ h : Gamete, ∑ l : Gamete,
      ch.expect (fun k' => (gameteGrid k' g - p g) * (gameteGrid k' h - p h) *
        (gameteGrid k' l - p l)) k * eval p (pderiv l (pderiv h (pderiv g f)))))
    ((N : ℝ) * ch.expect R3 k)
  have htri2 := abs_add_le
    (((N : ℝ) * (eval p f - eval x f) - ∑ g : Gamete, drift g * eval x (pderiv g f)) +
    ((N : ℝ) * ((1 / 2) * ∑ g : Gamete, ∑ h : Gamete,
      (p g * ((if g = h then 1 else 0) - p h) / (N : ℝ)) * eval p (pderiv h (pderiv g f))) -
      (1 / 2) * ∑ g : Gamete, ∑ h : Gamete,
        x g * ((if g = h then 1 else 0) - x h) * eval x (pderiv g (pderiv h f))))
    ((N : ℝ) * ((1 / 6) * ∑ g : Gamete, ∑ h : Gamete, ∑ l : Gamete,
      ch.expect (fun k' => (gameteGrid k' g - p g) * (gameteGrid k' h - p h) *
        (gameteGrid k' l - p l)) k * eval p (pderiv l (pderiv h (pderiv g f)))))
  have htri3 := abs_add_le
    ((N : ℝ) * (eval p f - eval x f) - ∑ g : Gamete, drift g * eval x (pderiv g f))
    ((N : ℝ) * ((1 / 2) * ∑ g : Gamete, ∑ h : Gamete,
      (p g * ((if g = h then 1 else 0) - p h) / (N : ℝ)) * eval p (pderiv h (pderiv g f))) -
      (1 / 2) * ∑ g : Gamete, ∑ h : Gamete,
        x g * ((if g = h then 1 else 0) - x h) * eval x (pderiv g (pderiv h f)))
  have hCeq : C / (N : ℝ) =
      (4 * C1 * Kstep ^ 2 + B1 * Kdrift) / (N : ℝ) +
      (1 / 2) * (3 * B2 * Kstep + 4 * L2max * Kstep) / (N : ℝ) +
      (1 / 6) * B3 / (N : ℝ) +
      12 * C3 / (N : ℝ) := by
    dsimp only [C]; ring
  linarith

/-- Source: durrett2008, Thm 8.6, pp. 322–323; ewens2004, ch. 5; ethier_kurtz1986, ch. 4. -/
theorem haploidTwoLocusWF_generatorLimit {θA θB ρ : ℝ}
    (hθA : 0 ≤ θA) (hθB : 0 ≤ θB) (hρ : 0 ≤ ρ)
    {πA πB : Fin 2 → ℝ} (hπA0 : ∀ a, 0 ≤ πA a) (hπA1 : ∑ a, πA a = 1)
    (hπB0 : ∀ b, 0 ≤ πB b) (hπB1 : ∑ b, πB b = 1) :
    GeneratorLimit (haploidTwoLocusWFChain θA θB ρ πA πB hπA0 hπA1 hπB0 hπB1)
      (fun N => (N : ℝ)) (fun _ => gameteGrid)
      (haploidTwoLocusGenFn θA θB ρ πA πB) (mvPolyFunctions Gamete) := by
  refine GeneratorLimit.of_bound fun q hq => ?_
  rcases hq with ⟨f, rfl⟩
  obtain ⟨C, _, hbound⟩ :=
    haploidTwoLocusWF_generatorError_le hθA hθB hρ hπA0 hπA1 hπB0 hπB1 f
  refine ⟨fun N => C / (N : ℝ), tendsto_const_div_atTop_nhds_zero_nat C, ?_⟩
  filter_upwards [hbound] with N hN k
  simpa only [generatorError, Function.comp_def, haploidTwoLocusGenFn_eval] using hN k

/-- Source: durrett2008, ch. 8; ethier_kurtz1986, ch. 4. -/
theorem haploidTwoLocusWF_martingale_problem_error_le {θA θB ρ : ℝ}
    (hθA : 0 ≤ θA) (hθB : 0 ≤ θB) (hρ : 0 ≤ ρ)
    {πA πB : Fin 2 → ℝ} (hπA0 : ∀ a, 0 ≤ πA a) (hπA1 : ∑ a, πA a = 1)
    (hπB0 : ∀ b, 0 ≤ πB b) (hπB1 : ∑ b, πB b = 1) (f : MvPolynomial Gamete ℝ) :
    ∃ C ≥ 0, ∀ᶠ N in atTop, ∀ (m : ℕ) (k : Simplex4 N),
      |(haploidTwoLocusWFChain θA θB ρ πA πB hπA0 hπA1 hπB0 hπB1 N).expectN m
          (fun k' => eval (gameteGrid k') f) k -
        eval (gameteGrid k) f -
        (1 / (N : ℝ)) * ∑ r ∈ Finset.range m,
          (haploidTwoLocusWFChain θA θB ρ πA πB hπA0 hπA1 hπB0 hπB1 N).expectN r
            (fun k' => haploidTwoLocusGen θA θB ρ πA πB f (gameteGrid k')) k| ≤
        (m : ℝ) / (N : ℝ) ^ 2 * C := by
  obtain ⟨C, hC, hbound⟩ :=
    haploidTwoLocusWF_generatorError_le hθA hθB hρ hπA0 hπA1 hπB0 hπB1 f
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound, eventually_ge_atTop 1] with N hN hN1 m k
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hmp := finChain_martingale_problem_error_le
    (haploidTwoLocusWFChain θA θB ρ πA πB hπA0 hπA1 hπB0 hπB1 N) hNpos
    gameteGrid (fun x => eval x f) (haploidTwoLocusGen θA θB ρ πA πB f) hN m k
  have hrhs : (m : ℝ) / (N : ℝ) * (C / (N : ℝ)) = (m : ℝ) / (N : ℝ) ^ 2 * C := by field_simp
  rwa [hrhs] at hmp

/-- Source: durrett2008, ch. 8; ethier_kurtz1986, ch. 4. -/
theorem haploidTwoLocusWF_martingale_problem_tendsto {θA θB ρ : ℝ}
    (hθA : 0 ≤ θA) (hθB : 0 ≤ θB) (hρ : 0 ≤ ρ)
    {πA πB : Fin 2 → ℝ} (hπA0 : ∀ a, 0 ≤ πA a) (hπA1 : ∑ a, πA a = 1)
    (hπB0 : ∀ b, 0 ≤ πB b) (hπB1 : ∑ b, πB b = 1) (f : MvPolynomial Gamete ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun N : ℕ => ⨆ k : Simplex4 N,
      |(haploidTwoLocusWFChain θA θB ρ πA πB hπA0 hπA1 hπB0 hπB1 N).expectN ⌊t * (N : ℝ)⌋₊
          (fun k' => eval (gameteGrid k') f) k -
        eval (gameteGrid k) f -
        (1 / (N : ℝ)) * ∑ r ∈ Finset.range ⌊t * (N : ℝ)⌋₊,
          (haploidTwoLocusWFChain θA θB ρ πA πB hπA0 hπA1 hπB0 hπB1 N).expectN r
            (fun k' => haploidTwoLocusGen θA θB ρ πA πB f (gameteGrid k')) k|)
      atTop (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ :=
    haploidTwoLocusWF_martingale_problem_error_le hθA hθB hρ hπA0 hπA1 hπB0 hπB1 f
  refine squeeze_zero' (Eventually.of_forall fun N => Real.iSup_nonneg fun _ => abs_nonneg _)
    ?_ (tendsto_const_div_atTop_nhds_zero_nat (t * C))
  filter_upwards [hbound, eventually_ge_atTop 1] with N hN hN1
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  refine Real.iSup_le (fun k => (hN ⌊t * (N : ℝ)⌋₊ k).trans ?_) (by positivity)
  have hfl : (⌊t * (N : ℝ)⌋₊ : ℝ) ≤ t * (N : ℝ) := Nat.floor_le (by positivity)
  calc (⌊t * (N : ℝ)⌋₊ : ℝ) / (N : ℝ) ^ 2 * C
      ≤ (t * (N : ℝ)) / (N : ℝ) ^ 2 * C := by gcongr
    _ = t * C / (N : ℝ) := by field_simp

/-- Source: durrett2008, ch. 8; ohta_kimura1969_ld. -/
noncomputable def ldPoly : MvPolynomial Gamete ℝ :=
  X (0, 0) * X (1, 1) - X (0, 1) * X (1, 0)

/-- Source: durrett2008, ch. 8; ohta_kimura1969_ld. -/
theorem eval_ldPoly (x : Gamete → ℝ) : eval x ldPoly = gameteLD x := by
  simp [ldPoly, gameteLD, durrettFourGameteLD]

/-- Source: durrett2008, ch. 8; ohta_kimura1969_ld. -/
theorem haploidTwoLocusGen_ldPoly (ρ : ℝ) (πA πB : Fin 2 → ℝ) {x : Gamete → ℝ}
    (hx : ∑ g, x g = 1) :
    haploidTwoLocusGen 0 0 ρ πA πB ldPoly x = -(1 + ρ) * gameteLD x := by
  have hx11 : x (1, 1) = 1 - x (0, 0) - x (0, 1) - x (1, 0) := by
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two] at hx
    linarith
  have hp1 : ∀ g : Gamete, pderiv g ldPoly =
      if g = (0, 0) then X (1, 1)
      else if g = (1, 1) then X (0, 0)
      else if g = (0, 1) then -X (1, 0)
      else -X (0, 1) := by
    intro ⟨a, b⟩
    fin_cases a <;> fin_cases b <;>
      simp [ldPoly, Derivation.leibniz]
  have hp2 : ∀ g h : Gamete, eval x (pderiv g (pderiv h ldPoly)) =
      if (g = (0, 0) ∧ h = (1, 1)) ∨ (g = (1, 1) ∧ h = (0, 0)) then 1
      else if (g = (0, 1) ∧ h = (1, 0)) ∨ (g = (1, 0) ∧ h = (0, 1)) then -1
      else 0 := by
    intro ⟨a, b⟩ ⟨c, d⟩
    rw [hp1 (c, d)]
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      simp
  dsimp only [haploidTwoLocusGen]
  simp_rw [hp2, hp1]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, twoLocusMutDrift, zero_mul, add_zero,
    recombSign, durrettRecombinationSign, gameteLD, durrettFourGameteLD]
  norm_num [hx11]
  ring

/-- Source: durrett2008, ch. 8; ohta_kimura1969_ld. -/
theorem haploidTwoLocusWF_expect_ld_one_step {ρ : ℝ} (hρ : 0 ≤ ρ)
    {πA πB : Fin 2 → ℝ} (hπA0 : ∀ a, 0 ≤ πA a) (hπA1 : ∑ a, πA a = 1)
    (hπB0 : ∀ b, 0 ≤ πB b) (hπB1 : ∑ b, πB b = 1)
    {N : ℕ} (hN : 1 ≤ N) (hNρ : ρ ≤ (N : ℝ)) (k : Simplex4 N) :
    (haploidTwoLocusWFChain 0 0 ρ πA πB hπA0 hπA1 hπB0 hπB1 N).expect
        (fun k' => gameteLD (gameteGrid k')) k =
      (1 - 1 / (N : ℝ)) * (1 - ρ / (N : ℝ)) * gameteLD (gameteGrid k) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  let x : Gamete → ℝ := gameteGrid k
  have hx : x ∈ gameteSimplex 2 2 := gameteGrid_mem_simplex hN k
  let p : Gamete → ℝ := twoLocusStepProb 0 0 ρ πA πB N x
  have hp : p ∈ gameteSimplex 2 2 :=
    twoLocusStepProb_mem_simplex 0 0 ρ hπA0 hπA1 hπB0 hπB1 N hx
  have hprod : ∀ a b : Gamete, a ≠ b →
      ∑ k' : Simplex4 N, multinomProb N p k' * (gameteGrid k' a * gameteGrid k' b) =
        (1 - 1 / (N : ℝ)) * (p a * p b) := by
    intro a b hab
    have hcov := multinom_cov_freq hN hp.2 a b
    rw [ite_eq_right hab] at hcov
    have hEa := multinom_expect_freq_eq hN hp.2 a
    have hEb := multinom_expect_freq_eq hN hp.2 b
    have h1 := multinomProb_sum (N := N) (p := p) (Or.inr hp.2)
    have hexp : ∑ k' : Simplex4 N, multinomProb N p k' *
          ((gameteGrid k' a - p a) * (gameteGrid k' b - p b)) =
        (∑ k' : Simplex4 N, multinomProb N p k' * (gameteGrid k' a * gameteGrid k' b)) -
          p b * (∑ k' : Simplex4 N, multinomProb N p k' * gameteGrid k' a) -
          p a * (∑ k' : Simplex4 N, multinomProb N p k' * gameteGrid k' b) +
          p a * p b * (∑ k' : Simplex4 N, multinomProb N p k') := by
      simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact Finset.sum_congr rfl fun k' _ => by ring
    rw [hexp, hEa, hEb, h1] at hcov
    linear_combination hcov
  have hEL : (haploidTwoLocusWFChain 0 0 ρ πA πB hπA0 hπA1 hπB0 hπB1 N).expect
        (fun k' => gameteLD (gameteGrid k')) k = (1 - 1 / (N : ℝ)) * gameteLD p := by
    change ∑ k' : Simplex4 N, multinomProb N p k' *
      (gameteGrid k' (0, 0) * gameteGrid k' (1, 1) -
        gameteGrid k' (0, 1) * gameteGrid k' (1, 0)) = _
    simp only [mul_sub, sum_sub_distrib]
    rw [hprod (0, 0) (1, 1) (by decide), hprod (0, 1) (1, 0) (by decide)]
    dsimp only [gameteLD, durrettFourGameteLD]
    ring
  have hp_eq : ∀ g : Gamete, p g = x g - (ρ / (N : ℝ)) * recombSign g * gameteLD x := by
    intro g
    have hu0 : min 1 (max 0 ((0 : ℝ) / (N : ℝ))) = 0 := by simp
    have hr : min 1 (max 0 (ρ / (N : ℝ))) = ρ / (N : ℝ) := by
      rw [max_eq_right (div_nonneg hρ hNpos.le), min_eq_right ((div_le_one hNpos).mpr hNρ)]
    have hmut : twoLocusMutStep 0 0 πA πB x = x := by
      funext g'; simp [twoLocusMutStep]
    dsimp only [p, twoLocusStepProb]
    rw [hu0, hr, hmut]
    exact twoLocusRecombStep_eq_sub_ld (ρ / (N : ℝ)) hx.2 g
  have hLD_p : gameteLD p = (1 - ρ / (N : ℝ)) * gameteLD x := by
    have hxsum : x (0, 0) + x (0, 1) + x (1, 0) + x (1, 1) = 1 := by
      have := hx.2
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two] at this
      linarith
    dsimp only [gameteLD, durrettFourGameteLD]
    rw [hp_eq (0, 0), hp_eq (1, 1), hp_eq (0, 1), hp_eq (1, 0)]
    simp only [recombSign, durrettRecombinationSign, gameteLD, durrettFourGameteLD]
    norm_num
    linear_combination (-(ρ / (N : ℝ)) * (x (0, 0) * x (1, 1) - x (0, 1) * x (1, 0))) * hxsum
  rw [hEL, hLD_p]
  ring

/-- Source: durrett2008, ch. 8; ohta_kimura1969_ld. -/
theorem haploidTwoLocusWF_expectN_ld {ρ : ℝ} (hρ : 0 ≤ ρ)
    {πA πB : Fin 2 → ℝ} (hπA0 : ∀ a, 0 ≤ πA a) (hπA1 : ∑ a, πA a = 1)
    (hπB0 : ∀ b, 0 ≤ πB b) (hπB1 : ∑ b, πB b = 1)
    {N : ℕ} (hN : 1 ≤ N) (hNρ : ρ ≤ (N : ℝ)) (m : ℕ) (k : Simplex4 N) :
    (haploidTwoLocusWFChain 0 0 ρ πA πB hπA0 hπA1 hπB0 hπB1 N).expectN m
        (fun k' => gameteLD (gameteGrid k')) k =
      ((1 - 1 / (N : ℝ)) * (1 - ρ / (N : ℝ))) ^ m * gameteLD (gameteGrid k) := by
  let ch := haploidTwoLocusWFChain 0 0 ρ πA πB hπA0 hπA1 hπB0 hπB1 N
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
      change ch.expectN (m + 1) (fun k' => gameteLD (gameteGrid k')) k = _
      rw [ch.expectN_succ]
      have hfn : ch.expectN m (fun k' => gameteLD (gameteGrid k')) =
          (((1 - 1 / (N : ℝ)) * (1 - ρ / (N : ℝ))) ^ m) •
            (fun k' => gameteLD (gameteGrid k')) := funext ih
      rw [hfn]
      have hsmul : ch.expect ((((1 - 1 / (N : ℝ)) * (1 - ρ / (N : ℝ))) ^ m) •
          (fun k' => gameteLD (gameteGrid k'))) k =
          (((1 - 1 / (N : ℝ)) * (1 - ρ / (N : ℝ))) ^ m) *
            ch.expect (fun k' => gameteLD (gameteGrid k')) k := by
        simp only [ch.expect_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
        exact Finset.sum_congr rfl fun k' _ => by ring
      rw [hsmul, haploidTwoLocusWF_expect_ld_one_step hρ hπA0 hπA1 hπB0 hπB1 hN hNρ k, pow_succ]
      ring

private theorem tendsto_floor_div_self (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun N : ℕ => (⌊t * (N : ℝ)⌋₊ : ℝ) / (N : ℝ)) atTop (𝓝 t) := by
  have hlow : Tendsto (fun N : ℕ => t - 1 / (N : ℝ)) atTop (𝓝 t) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    rw [le_div_iff₀ hNpos]
    have hlt := Nat.lt_floor_add_one (t * (N : ℝ))
    have he : (t - 1 / (N : ℝ)) * (N : ℝ) = t * (N : ℝ) - 1 := by field_simp
    linarith
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    rw [div_le_iff₀ hNpos]
    exact Nat.floor_le (by positivity)

private theorem tendsto_one_sub_div_pow_floor (c : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun N : ℕ => (1 - c / (N : ℝ)) ^ ⌊t * (N : ℝ)⌋₊) atTop (𝓝 (Real.exp (-c * t))) := by
  by_cases hc : c = 0
  · subst hc; simp
  · have hlog_deriv : HasDerivAt (fun u : ℝ => Real.log (1 + u)) 1 0 := by
      have h1 : HasDerivAt (fun u : ℝ => 1 + u) 1 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add (hasDerivAt_id 0)
      simpa using h1.log (by norm_num : (1 : ℝ) + 0 ≠ 0)
    have hslope := hlog_deriv.tendsto_slope_zero
    have hseq : Tendsto (fun N : ℕ => -c / (N : ℝ)) atTop (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨tendsto_const_div_atTop_nhds_zero_nat (-c), ?_⟩
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact div_ne_zero (neg_ne_zero.mpr hc) hN0
    have hcomp := hslope.comp hseq
    have hNlog : Tendsto (fun N : ℕ => (N : ℝ) * Real.log (1 - c / (N : ℝ))) atTop (𝓝 (-c)) := by
      have hmul : Tendsto (fun N : ℕ => (-c) * (((-c / (N : ℝ))⁻¹) *
          (Real.log (1 + (-c / (N : ℝ))) - Real.log (1 + 0)))) atTop (𝓝 ((-c) * 1)) := by
        simpa only [Function.comp_def, smul_eq_mul, zero_add] using hcomp.const_mul (-c)
      rw [mul_one] at hmul
      refine hmul.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have harg : 1 + -c / (N : ℝ) = 1 - c / (N : ℝ) := by ring
      rw [add_zero, Real.log_one, sub_zero, harg]
      field_simp [hc, hN0]
    have hexp_arg : Tendsto (fun N : ℕ =>
        ((⌊t * (N : ℝ)⌋₊ : ℝ) / (N : ℝ)) * ((N : ℝ) * Real.log (1 - c / (N : ℝ))))
        atTop (𝓝 (t * (-c))) :=
      (tendsto_floor_div_self t ht).mul hNlog
    have hexp := (Real.continuous_exp.tendsto (t * (-c))).comp hexp_arg
    have hlim : Real.exp (t * (-c)) = Real.exp (-c * t) := by ring_nf
    rw [hlim] at hexp
    refine hexp.congr' ?_
    filter_upwards [eventually_ge_atTop (max 1 (⌈2 * |c|⌉₊ + 1))] with N hN
    have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
    have hbig : 2 * |c| < (N : ℝ) := by
      have h1 : ⌈2 * |c|⌉₊ + 1 ≤ N := le_trans (le_max_right _ _) hN
      have h2 : (⌈2 * |c|⌉₊ : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast h1
      linarith [Nat.le_ceil (2 * |c|)]
    have hpos : 0 < 1 - c / (N : ℝ) := by
      have hle : c / (N : ℝ) ≤ |c| / (N : ℝ) := div_le_div_of_nonneg_right (le_abs_self c) hNpos.le
      have hlt : |c| / (N : ℝ) < 1 / 2 := by
        rw [div_lt_div_iff₀ hNpos (by norm_num : (0 : ℝ) < 2)]
        linarith
      linarith
    dsimp only [Function.comp_def]
    have harg : ((⌊t * (N : ℝ)⌋₊ : ℝ) / (N : ℝ)) * ((N : ℝ) * Real.log (1 - c / (N : ℝ))) =
        (⌊t * (N : ℝ)⌋₊ : ℝ) * Real.log (1 - c / (N : ℝ)) := by field_simp
    rw [harg, Real.exp_nat_mul, Real.exp_log hpos]

/-- Source: durrett2008, ch. 8; ohta_kimura1969_ld. -/
theorem haploidTwoLocusWF_ld_decay_tendsto {ρ : ℝ} (hρ : 0 ≤ ρ)
    {πA πB : Fin 2 → ℝ} (hπA0 : ∀ a, 0 ≤ πA a) (hπA1 : ∑ a, πA a = 1)
    (hπB0 : ∀ b, 0 ≤ πB b) (hπB1 : ∑ b, πB b = 1)
    {t : ℝ} (ht : 0 ≤ t) (k : ∀ N : ℕ, Simplex4 N) {x₀ : Gamete → ℝ}
    (hk : Tendsto (fun N => gameteGrid (k N)) atTop (𝓝 x₀)) :
    Tendsto (fun N : ℕ =>
      (haploidTwoLocusWFChain 0 0 ρ πA πB hπA0 hπA1 hπB0 hπB1 N).expectN ⌊t * (N : ℝ)⌋₊
        (fun k' => gameteLD (gameteGrid k')) (k N))
      atTop (𝓝 (Real.exp (-(1 + ρ) * t) * gameteLD x₀)) := by
  have hld_cont : Continuous gameteLD := by
    change Continuous fun x : Gamete → ℝ => x (0, 0) * x (1, 1) - x (0, 1) * x (1, 0)
    fun_prop
  have hld_lim : Tendsto (fun N => gameteLD (gameteGrid (k N))) atTop (𝓝 (gameteLD x₀)) :=
    (hld_cont.tendsto x₀).comp hk
  have h1 := tendsto_one_sub_div_pow_floor 1 ht
  have h2 := tendsto_one_sub_div_pow_floor ρ ht
  have hprod := (h1.mul h2).mul hld_lim
  have hlim : Real.exp (-1 * t) * Real.exp (-ρ * t) * gameteLD x₀ =
      Real.exp (-(1 + ρ) * t) * gameteLD x₀ := by
    rw [← Real.exp_add]
    congr 2
    ring
  rw [hlim] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop (max 1 ⌈ρ⌉₊)] with N hN
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  have hNρ : ρ ≤ (N : ℝ) := (Nat.le_ceil ρ).trans (by exact_mod_cast le_trans (le_max_right _ _) hN)
  rw [haploidTwoLocusWF_expectN_ld hρ hπA0 hπA1 hπB0 hπB1 hN1 hNρ ⌊t * (N : ℝ)⌋₊ (k N), mul_pow]

/-- Source: durrett2008, ch. 8; ohta_kimura1969_ld. -/
theorem haploidTwoLocusWF_ld_decay_uniform {ρ : ℝ} (hρ : 0 ≤ ρ)
    {πA πB : Fin 2 → ℝ} (hπA0 : ∀ a, 0 ≤ πA a) (hπA1 : ∑ a, πA a = 1)
    (hπB0 : ∀ b, 0 ≤ πB b) (hπB1 : ∑ b, πB b = 1)
    {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun N : ℕ => ⨆ k : Simplex4 N,
      |(haploidTwoLocusWFChain 0 0 ρ πA πB hπA0 hπA1 hπB0 hπB1 N).expectN ⌊t * (N : ℝ)⌋₊
          (fun k' => gameteLD (gameteGrid k')) k -
        Real.exp (-(1 + ρ) * t) * gameteLD (gameteGrid k)|)
      atTop (𝓝 0) := by
  let a : ℕ → ℝ := fun N =>
    |((1 - 1 / (N : ℝ)) * (1 - ρ / (N : ℝ))) ^ ⌊t * (N : ℝ)⌋₊ - Real.exp (-(1 + ρ) * t)|
  have ha : Tendsto a atTop (𝓝 0) := by
    have h1 := tendsto_one_sub_div_pow_floor 1 ht
    have h2 := tendsto_one_sub_div_pow_floor ρ ht
    have hprod : Tendsto (fun N : ℕ =>
        ((1 - 1 / (N : ℝ)) * (1 - ρ / (N : ℝ))) ^ ⌊t * (N : ℝ)⌋₊)
        atTop (𝓝 (Real.exp (-(1 + ρ) * t))) := by
      have hp := h1.mul h2
      have hlim : Real.exp (-1 * t) * Real.exp (-ρ * t) = Real.exp (-(1 + ρ) * t) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hlim] at hp
      exact hp.congr fun N => (mul_pow _ _ _).symm
    simpa only [a, sub_self, abs_zero] using (hprod.sub_const (Real.exp (-(1 + ρ) * t))).abs
  refine squeeze_zero' (Eventually.of_forall fun N => Real.iSup_nonneg fun _ => abs_nonneg _)
    ?_ ha
  filter_upwards [eventually_ge_atTop (max 1 ⌈ρ⌉₊)] with N hN
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  have hNρ : ρ ≤ (N : ℝ) := (Nat.le_ceil ρ).trans (by exact_mod_cast le_trans (le_max_right _ _) hN)
  refine Real.iSup_le (fun k => ?_) (abs_nonneg _)
  rw [haploidTwoLocusWF_expectN_ld hρ hπA0 hπA1 hπB0 hπB1 hN1 hNρ ⌊t * (N : ℝ)⌋₊ k, ← sub_mul,
    abs_mul]
  have hld1 : |gameteLD (gameteGrid k)| ≤ 1 := by
    have hx := gameteGrid_mem_unitCube hN1 k
    dsimp only [gameteLD, durrettFourGameteLD]
    have h00 := hx (0, 0); have h11 := hx (1, 1); have h01 := hx (0, 1); have h10 := hx (1, 0)
    have ha1 : 0 ≤ gameteGrid k (0, 0) * gameteGrid k (1, 1) := mul_nonneg h00.1 h11.1
    have ha2 : gameteGrid k (0, 0) * gameteGrid k (1, 1) ≤ 1 :=
      mul_le_one_of_Icc h00.1 h00.2 h11.1 h11.2
    have hb1 : 0 ≤ gameteGrid k (0, 1) * gameteGrid k (1, 0) := mul_nonneg h01.1 h10.1
    have hb2 : gameteGrid k (0, 1) * gameteGrid k (1, 0) ≤ 1 :=
      mul_le_one_of_Icc h01.1 h01.2 h10.1 h10.2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact mul_le_of_le_one_right (abs_nonneg _) hld1

end HaploidTwoLocus

end Rhone.Diffusion
