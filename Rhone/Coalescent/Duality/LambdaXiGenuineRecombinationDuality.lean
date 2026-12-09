/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.LambdaRates
public import Rhone.Diffusion.WeakSelectionGenerator
public import Rhone.MarkovChain.Semigroup
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Two-locus Λ-ARG and Ξ-ARG recombination duality

Source: birkner_blath_eldon2013, sec. 2. -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent

open Finset MvPolynomial MeasureTheory Matrix Rhone.MarkovChain Rhone.Diffusion
open scoped ENNReal

abbrev Hap2 := Bool × Bool

def isSimplex (x : Hap2 → ℝ) : Prop :=
  (∀ h : Hap2, 0 ≤ x h) ∧ ∑ h : Hap2, x h = 1

abbrev Simplex2 := { x : Hap2 → ℝ // isSimplex x }

def margA (x : Hap2 → ℝ) (a : Bool) : ℝ :=
  ∑ b : Bool, x (a, b)

def margB (x : Hap2 → ℝ) (b : Bool) : ℝ :=
  ∑ a : Bool, x (a, b)

def hapBasis (h : Hap2) : Hap2 → ℝ :=
  fun g => if g = h then 1 else 0

theorem sum_margA (x : Hap2 → ℝ) : ∑ a : Bool, margA x a = ∑ h : Hap2, x h := by
  simp [margA, Fintype.sum_prod_type]

theorem sum_margB (x : Hap2 → ℝ) : ∑ b : Bool, margB x b = ∑ h : Hap2, x h := by
  simp [margB, Fintype.sum_prod_type_right]

inductive LocusMask
  | AOnly
  | BOnly
  | BothAB
  deriving DecidableEq

inductive Lineage2
  | aOnly (φA : Bool → ℝ)
  | bOnly (φB : Bool → ℝ)
  | bothAB (φA : Bool → ℝ) (φB : Bool → ℝ)

def Lineage2.mask : Lineage2 → LocusMask
  | .aOnly _ => .AOnly
  | .bOnly _ => .BOnly
  | .bothAB _ _ => .BothAB

def Lineage2.eval : Lineage2 → Hap2 → ℝ
  | .aOnly φA => fun h => φA h.1
  | .bOnly φB => fun h => φB h.2
  | .bothAB φA φB => fun h => φA h.1 * φB h.2

def Lineage2.mul : Lineage2 → Lineage2 → Lineage2
  | .aOnly f, .aOnly g => .aOnly (fun a => f a * g a)
  | .aOnly f, .bOnly g => .bothAB f g
  | .aOnly f, .bothAB g₁ g₂ => .bothAB (fun a => f a * g₁ a) g₂
  | .bOnly f, .aOnly g => .bothAB g f
  | .bOnly f, .bOnly g => .bOnly (fun b => f b * g b)
  | .bOnly f, .bothAB g₁ g₂ => .bothAB g₁ (fun b => f b * g₂ b)
  | .bothAB f₁ f₂, .aOnly g => .bothAB (fun a => f₁ a * g a) f₂
  | .bothAB f₁ f₂, .bOnly g => .bothAB f₁ (fun b => f₂ b * g b)
  | .bothAB f₁ f₂, .bothAB g₁ g₂ => .bothAB (fun a => f₁ a * g₁ a) (fun b => f₂ b * g₂ b)

theorem Lineage2.eval_mul (ℓ₁ ℓ₂ : Lineage2) (h : Hap2) :
    (ℓ₁.mul ℓ₂).eval h = ℓ₁.eval h * ℓ₂.eval h := by
  cases ℓ₁ <;> cases ℓ₂ <;> simp only [Lineage2.mul, Lineage2.eval] <;> ring

def linEval (x : Hap2 → ℝ) (φ : Hap2 → ℝ) : ℝ :=
  ∑ h : Hap2, x h * φ h

def hapLinPoly (φ : Hap2 → ℝ) : MvPolynomial Hap2 ℝ :=
  ∑ h : Hap2, C (φ h) * X h

def prodLinPoly {n : ℕ} (φ : Fin n → Hap2 → ℝ) : MvPolynomial Hap2 ℝ :=
  ∏ k : Fin n, hapLinPoly (φ k)

def momentH {n : ℕ} (x : Hap2 → ℝ) (φ : Fin n → Hap2 → ℝ) : ℝ :=
  ∏ k : Fin n, linEval x (φ k)

def configPoly {n : ℕ} (η : Fin n → Lineage2) : MvPolynomial Hap2 ℝ :=
  prodLinPoly (fun k => (η k).eval)

def configH {n : ℕ} (x : Hap2 → ℝ) (η : Fin n → Lineage2) : ℝ :=
  momentH x (fun k => (η k).eval)

theorem eval_hapLinPoly (x φ : Hap2 → ℝ) :
    MvPolynomial.eval x (hapLinPoly φ) = linEval x φ := by
  unfold hapLinPoly linEval
  rw [map_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [map_mul, eval_C, eval_X, mul_comm]

theorem eval_prodLinPoly {n : ℕ} (x : Hap2 → ℝ) (φ : Fin n → Hap2 → ℝ) :
    MvPolynomial.eval x (prodLinPoly φ) = momentH x φ := by
  unfold prodLinPoly momentH
  rw [map_prod]
  exact prod_congr rfl fun k _ => eval_hapLinPoly x (φ k)

theorem eval_configPoly {n : ℕ} (x : Hap2 → ℝ) (η : Fin n → Lineage2) :
    MvPolynomial.eval x (configPoly η) = configH x η :=
  eval_prodLinPoly x (fun k => (η k).eval)

private theorem pderiv_hapLinPoly (φ : Hap2 → ℝ) (h : Hap2) :
    pderiv h (hapLinPoly φ) = C (φ h) := by
  unfold hapLinPoly
  rw [map_sum, Finset.sum_eq_single h]
  · rw [pderiv_C_mul, pderiv_X_self, mul_one]
  · intro g _ hgh
    rw [pderiv_C_mul, pderiv_X, Pi.single_eq_of_ne hgh, mul_zero]
  · intro habs; exact absurd (mem_univ h) habs

private theorem pderiv_prodLinPoly {n : ℕ} (φ : Fin n → Hap2 → ℝ) (h : Hap2) :
    pderiv h (prodLinPoly φ) =
      ∑ k : Fin n, C (φ k h) * ∏ i ∈ univ.erase k, hapLinPoly (φ i) := by
  unfold prodLinPoly
  rw [derivation_prod]
  refine sum_congr rfl fun k _ => ?_
  rw [pderiv_hapLinPoly]

private theorem pderiv_pderiv_prodLinPoly {n : ℕ} (φ : Fin n → Hap2 → ℝ) (h h' : Hap2) :
    pderiv h (pderiv h' (prodLinPoly φ)) =
      ∑ k : Fin n, ∑ l ∈ univ.erase k,
        C (φ k h' * φ l h) * ∏ i ∈ (univ.erase k).erase l, hapLinPoly (φ i) := by
  rw [pderiv_prodLinPoly, map_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [pderiv_C_mul, derivation_prod, mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [pderiv_hapLinPoly, map_mul]
  ring

def kingmanOp (F : MvPolynomial Hap2 ℝ) (x : Hap2 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ h : Hap2, ∑ h' : Hap2,
    x h * ((if h = h' then (1 : ℝ) else 0) - x h') *
      MvPolynomial.eval x (pderiv h (pderiv h' F))

def lambdaJumpState (x : Hap2 → ℝ) (u : ℝ) (h : Hap2) : Hap2 → ℝ :=
  fun g => (1 - u) * x g + u * hapBasis h g

def lambdaJumpIncrement (F : MvPolynomial Hap2 ℝ) (x : Hap2 → ℝ) (u : ℝ) : ℝ :=
  (∑ h : Hap2, x h * MvPolynomial.eval (lambdaJumpState x u h) F) - MvPolynomial.eval x F

def lambdaJumpIntegrand (F : MvPolynomial Hap2 ℝ) (x : Hap2 → ℝ) (u : ℝ) : ℝ :=
  lambdaJumpIncrement F x u / u ^ 2

def recombOp (ρ : ℝ) (F : MvPolynomial Hap2 ℝ) (x : Hap2 → ℝ) : ℝ :=
  ρ * ∑ h : Hap2, (margA x h.1 * margB x h.2 - x h) * MvPolynomial.eval x (pderiv h F)

/-- Source: birkner_blath_eldon2013, sec. 2. -/
def forwardLambdaARGGen (Λ : Measure ℝ) (ρ : ℝ) (F : MvPolynomial Hap2 ℝ) (x : Hap2 → ℝ) : ℝ :=
  (Λ {0}).toReal * kingmanOp F x +
    (∫ u in Set.Ioc (0 : ℝ) 1, lambdaJumpIntegrand F x u ∂Λ) +
    recombOp ρ F x

def mergedH {n : ℕ} (x : Hap2 → ℝ) (φ : Fin n → Hap2 → ℝ) (S : Finset (Fin n)) : ℝ :=
  linEval x (fun h => ∏ k ∈ S, φ k h) * ∏ k ∈ univ \ S, linEval x (φ k)

def recombTerm (x : Hap2 → ℝ) : Lineage2 → ℝ
  | .aOnly _ => 0
  | .bOnly _ => 0
  | .bothAB φA φB =>
      linEval x (Lineage2.aOnly φA).eval * linEval x (Lineage2.bOnly φB).eval -
        linEval x (Lineage2.bothAB φA φB).eval

/-- Source: birkner_blath_eldon2013, sec. 2. -/
def backwardLambdaARGGen (Λ : Measure ℝ) (ρ : ℝ) {n : ℕ}
    (η : Fin n → Lineage2) (x : Hap2 → ℝ) : ℝ :=
  (∑ S ∈ univ.filter (fun S : Finset (Fin n) => 2 ≤ S.card),
    lambdaRate Λ n S.card * (mergedH x (fun k => (η k).eval) S - configH x η)) +
  (∑ k : Fin n, ρ * recombTerm x (η k) * ∏ i ∈ univ.erase k, linEval x ((η i).eval))

private theorem linEval_lambdaJumpState (x φ : Hap2 → ℝ) (u : ℝ) (h : Hap2) :
    linEval (lambdaJumpState x u h) φ = (1 - u) * linEval x φ + u * φ h := by
  unfold linEval lambdaJumpState hapBasis
  have hsplit : ∀ g : Hap2,
      ((1 - u) * x g + u * (if g = h then 1 else 0)) * φ g =
        (1 - u) * (x g * φ g) + (if g = h then u * φ g else 0) := by
    intro g
    split_ifs <;> ring
  simp_rw [hsplit, sum_add_distrib, ← mul_sum]
  simp

private theorem mergedH_empty {n : ℕ} {x : Hap2 → ℝ} (hx : ∑ h, x h = 1)
    (φ : Fin n → Hap2 → ℝ) :
    mergedH x φ ∅ = momentH x φ := by
  simp [mergedH, linEval, momentH, hx]

private theorem mergedH_singleton {n : ℕ} (x : Hap2 → ℝ) (φ : Fin n → Hap2 → ℝ) (j : Fin n) :
    mergedH x φ {j} = momentH x φ := by
  unfold mergedH momentH
  have h1 : (fun h => ∏ k ∈ ({j} : Finset (Fin n)), φ k h) = φ j := by
    ext h; simp
  rw [h1, sdiff_singleton_eq_erase]
  exact mul_prod_erase univ (fun k => linEval x (φ k)) (mem_univ j)

theorem lambdaJumpIncrement_prodLinPoly {n : ℕ} (φ : Fin n → Hap2 → ℝ)
    {x : Hap2 → ℝ} (hx : ∑ h, x h = 1) (u : ℝ) :
    lambdaJumpIncrement (prodLinPoly φ) x u =
      ∑ S ∈ univ.filter (fun S : Finset (Fin n) => 2 ≤ S.card),
        u ^ S.card * (1 - u) ^ (n - S.card) * (mergedH x φ S - momentH x φ) := by
  unfold lambdaJumpIncrement
  simp_rw [eval_prodLinPoly]
  have hexp : ∀ h : Hap2,
      momentH (lambdaJumpState x u h) φ =
        ∑ S : Finset (Fin n),
          u ^ S.card * (1 - u) ^ (n - S.card) *
            ((∏ k ∈ S, φ k h) * ∏ k ∈ univ \ S, linEval x (φ k)) := by
    intro h
    unfold momentH
    simp_rw [linEval_lambdaJumpState, add_comm ((1 - u) * _)]
    rw [Fintype.prod_add]
    refine sum_congr rfl fun S _ => ?_
    rw [prod_mul_distrib, prod_mul_distrib, prod_const, prod_const]
    have hcard : (univ \ S).card = n - S.card := by
      rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]
    have hc : Sᶜ = univ \ S := by
      ext k; simp
    rw [hc, hcard]
    ring
  simp_rw [hexp, mul_sum]
  rw [Finset.sum_comm]
  have h1 : ∀ S : Finset (Fin n),
      (∑ h : Hap2, x h * (u ^ S.card * (1 - u) ^ (n - S.card) *
        ((∏ k ∈ S, φ k h) * ∏ k ∈ univ \ S, linEval x (φ k)))) =
      u ^ S.card * (1 - u) ^ (n - S.card) * mergedH x φ S := by
    intro S
    have hpull : ∀ h : Hap2,
        x h * (u ^ S.card * (1 - u) ^ (n - S.card) *
          ((∏ k ∈ S, φ k h) * ∏ k ∈ univ \ S, linEval x (φ k))) =
        (u ^ S.card * (1 - u) ^ (n - S.card) * ∏ k ∈ univ \ S, linEval x (φ k)) *
          (x h * ∏ k ∈ S, φ k h) := fun h => by ring
    simp_rw [hpull, ← mul_sum]
    unfold mergedH linEval
    ring
  simp_rw [h1]
  have hbinom : (∑ S : Finset (Fin n), u ^ S.card * (1 - u) ^ (n - S.card)) = 1 := by
    have hprod : (∏ _k : Fin n, (u + (1 - u))) = 1 := by simp
    conv_rhs => rw [← hprod, Fintype.prod_add]
    refine sum_congr rfl fun S _ => ?_
    rw [prod_const, prod_const]
    have hcard : Sᶜ.card = n - S.card := by
      rw [card_compl, Fintype.card_fin]
    rw [hcard]
  have hm : momentH x φ =
      ∑ S : Finset (Fin n), u ^ S.card * (1 - u) ^ (n - S.card) * momentH x φ := by
    rw [← sum_mul, hbinom, one_mul]
  conv_lhs => rw [hm, ← sum_sub_distrib]
  have hsub : ∀ S : Finset (Fin n),
      u ^ S.card * (1 - u) ^ (n - S.card) * mergedH x φ S -
        u ^ S.card * (1 - u) ^ (n - S.card) * momentH x φ =
      u ^ S.card * (1 - u) ^ (n - S.card) * (mergedH x φ S - momentH x φ) := fun _ => by ring
  simp_rw [hsub]
  symm
  refine Finset.sum_subset (filter_subset _ _) fun S _ hnot => ?_
  have hlt : S.card < 2 := by
    simp only [mem_filter, mem_univ, true_and, not_le] at hnot
    exact hnot
  by_cases h0 : S.card = 0
  · rw [card_eq_zero.mp h0, mergedH_empty hx, sub_self, mul_zero]
  · have h1' : S.card = 1 := by omega
    obtain ⟨j, rfl⟩ := card_eq_one.mp h1'
    rw [mergedH_singleton, sub_self, mul_zero]

theorem lambdaJumpIntegrand_prodLinPoly {n : ℕ} (φ : Fin n → Hap2 → ℝ)
    {x : Hap2 → ℝ} (hx : ∑ h, x h = 1) {u : ℝ} (hu : u ≠ 0) :
    lambdaJumpIntegrand (prodLinPoly φ) x u =
      ∑ S ∈ univ.filter (fun S : Finset (Fin n) => 2 ≤ S.card),
        u ^ (S.card - 2) * (1 - u) ^ (n - S.card) * (mergedH x φ S - momentH x φ) := by
  unfold lambdaJumpIntegrand
  rw [lambdaJumpIncrement_prodLinPoly φ hx u, sum_div]
  refine sum_congr rfl fun S hS => ?_
  have h2 : 2 ≤ S.card := (mem_filter.mp hS).2
  have hpow : u ^ S.card = u ^ (S.card - 2) * u ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel h2]
  have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu
  rw [hpow]
  field_simp

private theorem kingmanOp_prodLinPoly_pairs {n : ℕ} (φ : Fin n → Hap2 → ℝ) (x : Hap2 → ℝ) :
    kingmanOp (prodLinPoly φ) x =
      ∑ k : Fin n, ∑ l ∈ univ.filter (fun l : Fin n => k < l),
        (linEval x (fun h => φ k h * φ l h) - linEval x (φ k) * linEval x (φ l)) *
          ∏ i ∈ (univ.erase k).erase l, linEval x (φ i) := by
  unfold kingmanOp
  have hev : ∀ h h' : Hap2,
      MvPolynomial.eval x (pderiv h (pderiv h' (prodLinPoly φ))) =
        ∑ k : Fin n, ∑ l ∈ univ.erase k,
          (φ k h' * φ l h) * ∏ i ∈ (univ.erase k).erase l, linEval x (φ i) := by
    intro h h'
    rw [pderiv_pderiv_prodLinPoly, map_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [map_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [map_mul, eval_C, map_prod]
    congr 1
    exact prod_congr rfl fun i _ => eval_hapLinPoly x (φ i)
  have hdist :
      (∑ h : Hap2, ∑ h' : Hap2,
        x h * ((if h = h' then (1 : ℝ) else 0) - x h') *
          MvPolynomial.eval x (pderiv h (pderiv h' (prodLinPoly φ)))) =
      ∑ h : Hap2, ∑ h' : Hap2, ∑ k : Fin n, ∑ l ∈ univ.erase k,
        x h * ((if h = h' then (1 : ℝ) else 0) - x h') *
          ((φ k h' * φ l h) * ∏ i ∈ (univ.erase k).erase l, linEval x (φ i)) := by
    refine sum_congr rfl fun h _ => sum_congr rfl fun h' _ => ?_
    rw [hev h h', mul_sum]
    exact sum_congr rfl fun k _ => mul_sum _ _ _
  have hswap :
      (∑ h : Hap2, ∑ h' : Hap2, ∑ k : Fin n, ∑ l ∈ univ.erase k,
        x h * ((if h = h' then (1 : ℝ) else 0) - x h') *
          ((φ k h' * φ l h) * ∏ i ∈ (univ.erase k).erase l, linEval x (φ i))) =
      ∑ k : Fin n, ∑ l ∈ univ.erase k,
        (∑ h : Hap2, ∑ h' : Hap2,
          x h * ((if h = h' then (1 : ℝ) else 0) - x h') * (φ k h' * φ l h)) *
          ∏ i ∈ (univ.erase k).erase l, linEval x (φ i) := by
    trans ∑ h' : Hap2, ∑ k : Fin n, ∑ l ∈ univ.erase k, ∑ h : Hap2,
      x h * ((if h = h' then (1 : ℝ) else 0) - x h') *
        ((φ k h' * φ l h) * ∏ i ∈ (univ.erase k).erase l, linEval x (φ i))
    · rw [Finset.sum_comm]
      refine sum_congr rfl fun h' _ => ?_
      rw [Finset.sum_comm]
      refine sum_congr rfl fun k _ => Finset.sum_comm
    · rw [Finset.sum_comm]
      refine sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      refine sum_congr rfl fun l _ => ?_
      rw [Finset.sum_comm, sum_mul]
      refine sum_congr rfl fun h _ => ?_
      rw [sum_mul]
      refine sum_congr rfl fun h' _ => by ring
  rw [hdist, hswap]
  have hpair : ∀ k l : Fin n,
      (∑ h : Hap2, ∑ h' : Hap2,
        x h * ((if h = h' then (1 : ℝ) else 0) - x h') * (φ k h' * φ l h)) =
      linEval x (fun h => φ k h * φ l h) - linEval x (φ k) * linEval x (φ l) := by
    intro k l
    have hsplit : ∀ h h' : Hap2,
        x h * ((if h = h' then (1 : ℝ) else 0) - x h') * (φ k h' * φ l h) =
          (if h = h' then x h * (φ k h * φ l h) else 0) - (x h' * φ k h') * (x h * φ l h) := by
      intro h h'
      by_cases hh : h = h'
      · subst hh; simp; ring
      · simp [hh]; ring
    simp_rw [hsplit, sum_sub_distrib]
    congr 1
    · unfold linEval
      refine sum_congr rfl fun h _ => ?_
      rw [Finset.sum_ite_eq]; simp
    · unfold linEval
      rw [mul_sum]
      refine sum_congr rfl fun h _ => ?_
      rw [sum_mul]
  simp_rw [hpair]
  let F (k l : Fin n) : ℝ :=
    (linEval x (fun h => φ k h * φ l h) - linEval x (φ k) * linEval x (φ l)) *
      ∏ i ∈ (univ.erase k).erase l, linEval x (φ i)
  have hFsym : ∀ k l : Fin n, F k l = F l k := fun k l => by
    unfold F
    rw [Finset.erase_right_comm]
    congr 1
    have hlin : linEval x (fun h => φ k h * φ l h) = linEval x (fun h => φ l h * φ k h) :=
      sum_congr rfl fun h _ => by ring
    rw [hlin, mul_comm (linEval x (φ k))]
  have hsym : ∑ k : Fin n, ∑ l ∈ univ.erase k, F k l =
      2 * ∑ k : Fin n, ∑ l ∈ univ.filter (fun l : Fin n => k < l), F k l := by
    have hsplit : ∀ k : Fin n,
        ∑ l ∈ univ.erase k, F k l =
          (∑ l ∈ univ.filter (fun l : Fin n => k < l), F k l) +
          (∑ l ∈ univ.filter (fun l : Fin n => l < k), F k l) := by
      intro k
      rw [← sum_union]
      · refine sum_congr ?_ fun _ _ => rfl
        ext l
        simp only [mem_erase, mem_univ, and_true, mem_union, mem_filter, true_and]
        rw [ne_comm]
        exact ne_iff_lt_or_gt
      · rw [disjoint_left]
        intro l h1 h2
        exact lt_asymm (mem_filter.mp h1).2 (mem_filter.mp h2).2
    simp_rw [hsplit, sum_add_distrib]
    have h2 : (∑ k : Fin n, ∑ l ∈ univ.filter (fun l : Fin n => l < k), F k l) =
        ∑ k : Fin n, ∑ l ∈ univ.filter (fun l : Fin n => k < l), F k l := by
      simp_rw [sum_filter]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
      split_ifs
      · exact hFsym l k
      · rfl
    rw [h2, two_mul]
  change (1 / 2 : ℝ) * ∑ k : Fin n, ∑ l ∈ univ.erase k, F k l =
    ∑ k : Fin n, ∑ l ∈ univ.filter (fun l : Fin n => k < l), F k l
  rw [hsym]
  ring

private theorem mergedH_pair {n : ℕ} (x : Hap2 → ℝ) (φ : Fin n → Hap2 → ℝ)
    {k l : Fin n} (hkl : k ≠ l) :
    mergedH x φ {k, l} - momentH x φ =
      (linEval x (fun h => φ k h * φ l h) - linEval x (φ k) * linEval x (φ l)) *
        ∏ i ∈ (univ.erase k).erase l, linEval x (φ i) := by
  have hsdiff : univ \ ({k, l} : Finset (Fin n)) = (univ.erase k).erase l := by
    ext i
    simp [and_comm, ne_comm]
  have hprod : ∀ h : Hap2, (∏ i ∈ ({k, l} : Finset (Fin n)), φ i h) = φ k h * φ l h := fun h =>
    prod_pair hkl
  have hmom : momentH x φ =
      (linEval x (φ k) * linEval x (φ l)) * ∏ i ∈ (univ.erase k).erase l, linEval x (φ i) := by
    unfold momentH
    rw [← mul_prod_erase univ (fun i => linEval x (φ i)) (mem_univ k)]
    rw [← mul_prod_erase (univ.erase k) (fun i => linEval x (φ i))
      (mem_erase.mpr ⟨hkl.symm, mem_univ l⟩)]
    ring
  unfold mergedH
  simp_rw [hprod]
  rw [hsdiff, hmom]
  ring

theorem kingmanOp_prodLinPoly {n : ℕ} (φ : Fin n → Hap2 → ℝ) (x : Hap2 → ℝ) :
    kingmanOp (prodLinPoly φ) x =
      ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S.card = 2),
        (mergedH x φ S - momentH x φ) := by
  rw [kingmanOp_prodLinPoly_pairs]
  have hsig :
      (∑ k : Fin n, ∑ l ∈ univ.filter (fun l : Fin n => k < l),
        (linEval x (fun h => φ k h * φ l h) - linEval x (φ k) * linEval x (φ l)) *
          ∏ i ∈ (univ.erase k).erase l, linEval x (φ i)) =
      ∑ p ∈ (univ : Finset (Fin n)).sigma (fun k => univ.filter (fun l : Fin n => k < l)),
        (linEval x (fun h => φ p.1 h * φ p.2 h) - linEval x (φ p.1) * linEval x (φ p.2)) *
          ∏ i ∈ (univ.erase p.1).erase p.2, linEval x (φ i) :=
    (Finset.sum_sigma (univ : Finset (Fin n)) (fun k => univ.filter (fun l : Fin n => k < l))
      (fun p => (linEval x (fun h => φ p.1 h * φ p.2 h) - linEval x (φ p.1) * linEval x (φ p.2)) *
        ∏ i ∈ (univ.erase p.1).erase p.2, linEval x (φ i))).symm
  rw [hsig]
  refine Finset.sum_nbij (fun p => ({p.1, p.2} : Finset (Fin n))) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [mem_sigma, mem_univ, mem_filter, true_and] at hp ⊢
    exact card_pair (ne_of_lt hp)
  · rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ heq
    simp only [mem_coe, mem_sigma, mem_univ, mem_filter, true_and] at hp₁ hp₂
    dsimp only at heq
    have h1 : a₁ ∈ ({a₂, b₂} : Finset (Fin n)) := heq ▸ mem_insert_self a₁ {b₁}
    have h2 : b₁ ∈ ({a₂, b₂} : Finset (Fin n)) :=
      heq ▸ mem_insert_of_mem (mem_singleton_self b₁)
    simp only [mem_insert, mem_singleton] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · exact absurd hp₁ (lt_irrefl _)
    · rfl
    · exact absurd (lt_trans hp₁ hp₂) (lt_irrefl _)
    · exact absurd hp₁ (lt_irrefl _)
  · intro S hS
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hS
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hS
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact ⟨⟨a, b⟩, by simp [hlt], rfl⟩
    · refine ⟨⟨b, a⟩, by simp [hgt], ?_⟩
      exact pair_comm b a
  · intro p hp
    simp only [mem_sigma, mem_univ, mem_filter, true_and] at hp
    exact (mergedH_pair x φ (ne_of_lt hp)).symm

private theorem recomb_single_lineage {x : Hap2 → ℝ} (hx : ∑ h, x h = 1) (ℓ : Lineage2) :
    (∑ h : Hap2, (margA x h.1 * margB x h.2 - x h) * ℓ.eval h) = recombTerm x ℓ := by
  cases ℓ with
  | aOnly φA =>
    simp only [Lineage2.eval, recombTerm]
    have h1 : (∑ h : Hap2, (margA x h.1 * margB x h.2 - x h) * φA h.1) =
        (∑ h : Hap2, margA x h.1 * margB x h.2 * φA h.1) - ∑ h : Hap2, x h * φA h.1 := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun _ _ => by ring
    rw [h1, Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hleft : (∑ a : Bool, ∑ b : Bool, margA x a * margB x b * φA a) =
        (∑ a : Bool, margA x a * φA a) * (∑ b : Bool, margB x b) := by
      rw [sum_mul]
      refine sum_congr rfl fun a _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun b _ => by ring
    have hright : (∑ a : Bool, ∑ b : Bool, x (a, b) * φA a) =
        ∑ a : Bool, margA x a * φA a := by
      refine sum_congr rfl fun a _ => ?_
      rw [← sum_mul, margA]
    rw [hleft, sum_margB, hx, mul_one, hright, sub_self]
  | bOnly φB =>
    simp only [Lineage2.eval, recombTerm]
    have h1 : (∑ h : Hap2, (margA x h.1 * margB x h.2 - x h) * φB h.2) =
        (∑ h : Hap2, margA x h.1 * margB x h.2 * φB h.2) - ∑ h : Hap2, x h * φB h.2 := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun _ _ => by ring
    rw [h1, Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
    have hleft : (∑ b : Bool, ∑ a : Bool, margA x a * margB x b * φB b) =
        (∑ b : Bool, margB x b * φB b) * (∑ a : Bool, margA x a) := by
      rw [sum_mul]
      refine sum_congr rfl fun b _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun a _ => by ring
    have hright : (∑ b : Bool, ∑ a : Bool, x (a, b) * φB b) =
        ∑ b : Bool, margB x b * φB b := by
      refine sum_congr rfl fun b _ => ?_
      rw [← sum_mul, margB]
    rw [hleft, sum_margA, hx, mul_one, hright, sub_self]
  | bothAB φA φB =>
    simp only [Lineage2.eval, recombTerm, linEval]
    have h1 : (∑ h : Hap2, (margA x h.1 * margB x h.2 - x h) * (φA h.1 * φB h.2)) =
        (∑ h : Hap2, margA x h.1 * margB x h.2 * (φA h.1 * φB h.2)) -
          ∑ h : Hap2, x h * (φA h.1 * φB h.2) := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun _ _ => by ring
    rw [h1]
    congr 1
    rw [Fintype.sum_prod_type]
    have hA : (∑ h : Hap2, x h * φA h.1) = ∑ a : Bool, margA x a * φA a := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun a _ => ?_
      dsimp only
      rw [← sum_mul, margA]
    have hB : (∑ h : Hap2, x h * φB h.2) = ∑ b : Bool, margB x b * φB b := by
      rw [Fintype.sum_prod_type_right]
      refine sum_congr rfl fun b _ => ?_
      dsimp only
      rw [← sum_mul, margB]
    rw [hA, hB, sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun b _ => by ring

theorem recombOp_configPoly (ρ : ℝ) {n : ℕ} (η : Fin n → Lineage2)
    {x : Hap2 → ℝ} (hx : ∑ h, x h = 1) :
    recombOp ρ (configPoly η) x =
      ∑ k : Fin n, ρ * recombTerm x (η k) * ∏ i ∈ univ.erase k, linEval x ((η i).eval) := by
  unfold recombOp configPoly
  have hev : ∀ h : Hap2,
      MvPolynomial.eval x (pderiv h (prodLinPoly (fun k => (η k).eval))) =
        ∑ k : Fin n, (η k).eval h * ∏ i ∈ univ.erase k, linEval x ((η i).eval) := by
    intro h
    rw [pderiv_prodLinPoly, map_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [map_mul, eval_C, map_prod]
    congr 1
    exact prod_congr rfl fun i _ => eval_hapLinPoly x ((η i).eval)
  have h1 :
      ρ * (∑ h : Hap2, (margA x h.1 * margB x h.2 - x h) *
        MvPolynomial.eval x (pderiv h (prodLinPoly (fun k => (η k).eval)))) =
      ρ * ∑ k : Fin n, ∑ h : Hap2, (margA x h.1 * margB x h.2 - x h) *
        ((η k).eval h * ∏ i ∈ univ.erase k, linEval x ((η i).eval)) := by
    congr 1
    have h2 :
        (∑ h : Hap2, (margA x h.1 * margB x h.2 - x h) *
          MvPolynomial.eval x (pderiv h (prodLinPoly (fun k => (η k).eval)))) =
        ∑ h : Hap2, ∑ k : Fin n, (margA x h.1 * margB x h.2 - x h) *
          ((η k).eval h * ∏ i ∈ univ.erase k, linEval x ((η i).eval)) :=
      sum_congr rfl fun h _ => by rw [hev h, mul_sum]
    rw [h2, Finset.sum_comm]
  rw [h1, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have hpull :
      ρ * (∑ h : Hap2, (margA x h.1 * margB x h.2 - x h) *
        ((η k).eval h * ∏ i ∈ univ.erase k, linEval x ((η i).eval))) =
      ρ * (∑ h : Hap2, (margA x h.1 * margB x h.2 - x h) * (η k).eval h) *
        ∏ i ∈ univ.erase k, linEval x ((η i).eval) := by
    have h2 : ∀ h : Hap2,
        (margA x h.1 * margB x h.2 - x h) *
          ((η k).eval h * ∏ i ∈ univ.erase k, linEval x ((η i).eval)) =
        ((margA x h.1 * margB x h.2 - x h) * (η k).eval h) *
          ∏ i ∈ univ.erase k, linEval x ((η i).eval) := fun _ => by ring
    simp_rw [h2, ← sum_mul]
    ring
  rw [hpull, recomb_single_lineage hx]

private theorem lambdaRate_eq_atom_add_Ioc (Λ : Measure ℝ) [IsFiniteMeasure Λ]
    (n k : ℕ) (hk : 2 ≤ k) :
    lambdaRate Λ n k =
      (Λ {0}).toReal * (if k = 2 then (1 : ℝ) else 0) +
        ∫ u in Set.Ioc (0 : ℝ) 1, u ^ (k - 2) * (1 - u) ^ (n - k) ∂Λ := by
  unfold lambdaRate
  have hunion : Set.Icc (0 : ℝ) 1 = {0} ∪ Set.Ioc (0 : ℝ) 1 := by
    ext u
    simp only [Set.mem_Icc, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioc]
    constructor
    · rintro ⟨h0, h1⟩
      rcases eq_or_lt_of_le h0 with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨hlt, h1⟩
    · rintro (rfl | ⟨hlt, h1⟩)
      · exact ⟨le_rfl, zero_le_one⟩
      · exact ⟨hlt.le, h1⟩
  have hdisj : Disjoint ({0} : Set ℝ) (Set.Ioc (0 : ℝ) 1) := by
    rw [Set.disjoint_singleton_left]
    simp
  have hint : IntegrableOn (fun u : ℝ => u ^ (k - 2) * (1 - u) ^ (n - k)) (Set.Icc 0 1) Λ :=
    integrableOn_lambdaIntegrand (measure_ne_top Λ _) (k - 2) (n - k)
  rw [hunion, setIntegral_union hdisj measurableSet_Ioc
    (hint.mono_set (by intro x hx; rw [hunion]; exact Or.inl hx))
    (hint.mono_set (by intro x hx; rw [hunion]; exact Or.inr hx))]
  congr 1
  rw [Measure.restrict_singleton, integral_smul_measure, integral_dirac, smul_eq_mul]
  congr 1
  by_cases h2 : k = 2
  · subst h2; simp
  · have hpos : k - 2 ≠ 0 := by omega
    simp [h2, zero_pow hpos]

/-- Source: birkner_blath_eldon2013, sec. 2. -/
theorem lambdaARG_generator_duality (Λ : Measure ℝ) [IsFiniteMeasure Λ] (ρ : ℝ)
    {n : ℕ} (η : Fin n → Lineage2) {x : Hap2 → ℝ} (hx : ∑ h, x h = 1) :
    forwardLambdaARGGen Λ ρ (configPoly η) x = backwardLambdaARGGen Λ ρ η x := by
  unfold forwardLambdaARGGen backwardLambdaARGGen
  rw [recombOp_configPoly ρ η hx]
  congr 1
  set φ : Fin n → Hap2 → ℝ := fun k => (η k).eval
  have hcongr :
      ∫ u in Set.Ioc (0 : ℝ) 1, lambdaJumpIntegrand (configPoly η) x u ∂Λ =
      ∫ u in Set.Ioc (0 : ℝ) 1,
        ∑ S ∈ univ.filter (fun S : Finset (Fin n) => 2 ≤ S.card),
          u ^ (S.card - 2) * (1 - u) ^ (n - S.card) * (mergedH x φ S - configH x η) ∂Λ := by
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
    exact lambdaJumpIntegrand_prodLinPoly φ hx (ne_of_gt hu.1)
  rw [hcongr]
  have hint_term : ∀ S ∈ univ.filter (fun S : Finset (Fin n) => 2 ≤ S.card),
      IntegrableOn (fun u : ℝ =>
        u ^ (S.card - 2) * (1 - u) ^ (n - S.card) * (mergedH x φ S - configH x η))
        (Set.Ioc (0 : ℝ) 1) Λ := by
    intro S _
    have h0 := (integrableOn_lambdaIntegrand (Λ := Λ) (measure_ne_top Λ _) (S.card - 2)
      (n - S.card)).mono_set Set.Ioc_subset_Icc_self
    exact h0.mul_const _
  rw [integral_finsetSum _ hint_term]
  have hking : (Λ {0}).toReal * kingmanOp (configPoly η) x =
      ∑ S ∈ univ.filter (fun S : Finset (Fin n) => 2 ≤ S.card),
        (Λ {0}).toReal * (if S.card = 2 then (1 : ℝ) else 0) *
          (mergedH x φ S - configH x η) := by
    rw [configPoly, kingmanOp_prodLinPoly, mul_sum]
    have hfilt :
        (∑ S ∈ univ.filter (fun S : Finset (Fin n) => 2 ≤ S.card),
          (Λ {0}).toReal * (if S.card = 2 then (1 : ℝ) else 0) *
            (mergedH x φ S - configH x η)) =
        ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S.card = 2),
          (Λ {0}).toReal * (mergedH x φ S - configH x η) := by
      symm
      refine Finset.sum_subset_zero_on_sdiff ?_ ?_ ?_
      · intro S hS
        simp only [mem_filter, mem_univ, true_and] at hS ⊢
        omega
      · intro S hS
        simp only [mem_sdiff, mem_filter, mem_univ, true_and] at hS
        simp [hS.2]
      · intro S hS
        simp only [mem_filter, mem_univ, true_and] at hS
        simp [hS]
    exact hfilt.symm
  rw [hking, ← sum_add_distrib]
  refine sum_congr rfl fun S hS => ?_
  have h2 : 2 ≤ S.card := (mem_filter.mp hS).2
  rw [integral_mul_const, lambdaRate_eq_atom_add_Ioc Λ n S.card h2]
  ring

def collisionMass {r : ℕ} (u : Fin r → ℝ) : ℝ :=
  ∑ j : Fin r, (u j) ^ 2

def PaintboxSimplex (r : ℕ) : Set (Fin r → ℝ) :=
  { u | (∀ j : Fin r, 0 ≤ u j) ∧ ∑ j : Fin r, u j ≤ 1 }

def PaintboxSimplexPos (r : ℕ) : Set (Fin r → ℝ) :=
  { u | (∀ j : Fin r, 0 ≤ u j) ∧ ∑ j : Fin r, u j ≤ 1 ∧ 0 < collisionMass u }

theorem measurableSet_paintboxSimplexPos (r : ℕ) :
    MeasurableSet (PaintboxSimplexPos r) := by
  have h1 : MeasurableSet { u : Fin r → ℝ | ∀ j : Fin r, 0 ≤ u j } := by
    have : { u : Fin r → ℝ | ∀ j : Fin r, 0 ≤ u j } =
        ⋂ j : Fin r, { u : Fin r → ℝ | 0 ≤ u j } := by ext u; simp
    rw [this]
    refine MeasurableSet.iInter fun j => ?_
    exact isClosed_le continuous_const (continuous_apply j) |>.measurableSet
  have h2 : MeasurableSet { u : Fin r → ℝ | ∑ j : Fin r, u j ≤ 1 } :=
    (isClosed_le (continuous_finsetSum univ fun j _ => continuous_apply j)
      continuous_const).measurableSet
  have h3 : MeasurableSet { u : Fin r → ℝ | 0 < collisionMass u } :=
    (isOpen_lt continuous_const
      (continuous_finsetSum univ fun j _ => (continuous_apply j).pow 2)).measurableSet
  exact h1.inter (h2.inter h3)

def paintboxWeight {r : ℕ} (u : Fin r → ℝ) : Option (Fin r) → ℝ
  | none => 1 - ∑ j : Fin r, u j
  | some j => u j

theorem sum_paintboxWeight {r : ℕ} (u : Fin r → ℝ) :
    ∑ o : Option (Fin r), paintboxWeight u o = 1 := by
  rw [Fintype.sum_option]
  simp [paintboxWeight]

theorem paintboxWeight_mem_Icc {r : ℕ} {u : Fin r → ℝ} (hu : u ∈ PaintboxSimplexPos r)
    (o : Option (Fin r)) :
    0 ≤ paintboxWeight u o ∧ paintboxWeight u o ≤ 1 := by
  obtain ⟨hnn, hsum, _⟩ := hu
  cases o with
  | none =>
    simp only [paintboxWeight]
    have hsum0 : 0 ≤ ∑ j : Fin r, u j := sum_nonneg fun j _ => hnn j
    exact ⟨by linarith, by linarith⟩
  | some j =>
    simp only [paintboxWeight]
    have hle : u j ≤ ∑ i : Fin r, u i :=
      single_le_sum (fun i _ => hnn i) (mem_univ j)
    exact ⟨hnn j, hle.trans hsum⟩

def xiJumpState {r : ℕ} (x : Hap2 → ℝ) (u : Fin r → ℝ) (h : Fin r → Hap2) : Hap2 → ℝ :=
  fun g => (1 - ∑ j : Fin r, u j) * x g + ∑ j : Fin r, u j * hapBasis (h j) g

def xiJumpIncrement {r : ℕ} (u : Fin r → ℝ) (F : MvPolynomial Hap2 ℝ) (x : Hap2 → ℝ) : ℝ :=
  (∑ h : Fin r → Hap2, (∏ j : Fin r, x (h j)) * MvPolynomial.eval (xiJumpState x u h) F) -
    MvPolynomial.eval x F

def xiJumpOp {r : ℕ} (u : Fin r → ℝ) (F : MvPolynomial Hap2 ℝ) (x : Hap2 → ℝ) : ℝ :=
  xiJumpIncrement u F x / collisionMass u

/-- Source: birkner_blath_eldon2013, sec. 2. -/
def forwardXiARGGen {r : ℕ} (Ξ : Measure (Fin r → ℝ)) (ρ : ℝ)
    (F : MvPolynomial Hap2 ℝ) (x : Hap2 → ℝ) : ℝ :=
  (Ξ {0}).toReal * kingmanOp F x +
    (∫ u in PaintboxSimplexPos r, xiJumpOp u F x ∂Ξ) +
    recombOp ρ F x

def recBlockOf {n r : ℕ} (a : Fin n → Option (Fin r)) (j : Fin r) : Finset (Fin n) :=
  univ.filter (fun k => a k = some j)

def dustOf {n r : ℕ} (a : Fin n → Option (Fin r)) : Finset (Fin n) :=
  univ.filter (fun k => a k = none)

def isMerging {n r : ℕ} (a : Fin n → Option (Fin r)) : Prop :=
  ∃ j : Fin r, 2 ≤ (recBlockOf a j).card

instance {n r : ℕ} (a : Fin n → Option (Fin r)) : Decidable (isMerging a) :=
  Fintype.decidableExistsFintype

def xiMergedH {n r : ℕ} (x : Hap2 → ℝ) (φ : Fin n → Hap2 → ℝ)
    (a : Fin n → Option (Fin r)) : ℝ :=
  (∏ k ∈ dustOf a, linEval x (φ k)) *
    (∏ j : Fin r, linEval x (fun h => ∏ k ∈ recBlockOf a j, φ k h))

def xiAssignRate {n r : ℕ} (Ξ : Measure (Fin r → ℝ)) (a : Fin n → Option (Fin r)) : ℝ :=
  ∫ u in PaintboxSimplexPos r, (∏ k : Fin n, paintboxWeight u (a k)) / collisionMass u ∂Ξ

/-- Source: birkner_blath_eldon2013, sec. 2. -/
def backwardXiARGGen {r : ℕ} (Ξ : Measure (Fin r → ℝ)) (ρ : ℝ) {n : ℕ}
    (η : Fin n → Lineage2) (x : Hap2 → ℝ) : ℝ :=
  (Ξ {0}).toReal * (∑ S ∈ univ.filter (fun S : Finset (Fin n) => S.card = 2),
    (mergedH x (fun k => (η k).eval) S - configH x η)) +
  (∑ a ∈ univ.filter (fun a : Fin n → Option (Fin r) => isMerging a),
    xiAssignRate Ξ a * (xiMergedH x (fun k => (η k).eval) a - configH x η)) +
  (∑ k : Fin n, ρ * recombTerm x (η k) * ∏ i ∈ univ.erase k, linEval x ((η i).eval))

private theorem linEval_xiJumpState {r : ℕ} (x φ : Hap2 → ℝ) (u : Fin r → ℝ) (h : Fin r → Hap2) :
    linEval (xiJumpState x u h) φ =
      ∑ o : Option (Fin r),
        paintboxWeight u o * (match o with | none => linEval x φ | some j => φ (h j)) := by
  rw [Fintype.sum_option]
  simp only [paintboxWeight]
  unfold linEval xiJumpState hapBasis
  have h1 : ∀ g : Hap2,
      ((1 - ∑ j : Fin r, u j) * x g + ∑ j : Fin r, u j * (if g = h j then 1 else 0)) * φ g =
      (1 - ∑ j : Fin r, u j) * (x g * φ g) +
        ∑ j : Fin r, (if g = h j then u j * φ g else 0) := by
    intro g
    rw [add_mul, sum_mul]
    congr 1
    · ring
    · refine sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
  simp_rw [h1, sum_add_distrib, ← mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [Finset.sum_ite_eq']
  simp

private theorem prod_fibers_option {n r : ℕ} (a : Fin n → Option (Fin r)) (f : Fin n → ℝ) :
    (∏ k : Fin n, f k) = (∏ k ∈ dustOf a, f k) * ∏ j : Fin r, ∏ k ∈ recBlockOf a j, f k := by
  have hpart : (∏ k : Fin n, f k) =
      ∏ o : Option (Fin r), ∏ k ∈ univ.filter (fun k => a k = o), f k := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := a) (t := univ) (fun _ _ => mem_univ _)]
  rw [hpart, Fintype.prod_option]
  rfl

private theorem xiMergedH_of_not_isMerging {n r : ℕ} {x : Hap2 → ℝ} (hx : ∑ h, x h = 1)
    (φ : Fin n → Hap2 → ℝ) {a : Fin n → Option (Fin r)} (hnot : ¬ isMerging a) :
    xiMergedH x φ a = momentH x φ := by
  unfold xiMergedH momentH
  rw [prod_fibers_option a (fun k => linEval x (φ k))]
  congr 1
  refine prod_congr rfl fun j _ => ?_
  have hle : (recBlockOf a j).card ≤ 1 := by
    by_contra hgt
    push Not at hgt
    exact hnot ⟨j, hgt⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
  · rw [card_eq_zero.mp h0]
    simp [linEval, hx]
  · obtain ⟨k, hk⟩ := card_eq_one.mp h1
    rw [hk]
    simp

theorem xiJumpIncrement_prodLinPoly {n r : ℕ} (u : Fin r → ℝ) (φ : Fin n → Hap2 → ℝ)
    {x : Hap2 → ℝ} (hx : ∑ h, x h = 1) :
    xiJumpIncrement u (prodLinPoly φ) x =
      ∑ a ∈ univ.filter (fun a : Fin n → Option (Fin r) => isMerging a),
        (∏ k : Fin n, paintboxWeight u (a k)) * (xiMergedH x φ a - momentH x φ) := by
  unfold xiJumpIncrement
  simp_rw [eval_prodLinPoly]
  have hexp : ∀ h : Fin r → Hap2,
      momentH (xiJumpState x u h) φ =
        ∑ a : Fin n → Option (Fin r),
          (∏ k : Fin n, paintboxWeight u (a k)) *
            (∏ k : Fin n, match a k with | none => linEval x (φ k) | some j => φ k (h j)) := by
    intro h
    unfold momentH
    simp_rw [linEval_xiJumpState]
    rw [Fintype.prod_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [prod_mul_distrib]
  simp_rw [hexp, mul_sum]
  rw [Finset.sum_comm]
  have havg : ∀ a : Fin n → Option (Fin r),
      (∑ h : Fin r → Hap2, (∏ j : Fin r, x (h j)) *
        ((∏ k : Fin n, paintboxWeight u (a k)) *
          (∏ k : Fin n, match a k with | none => linEval x (φ k) | some j => φ k (h j)))) =
      (∏ k : Fin n, paintboxWeight u (a k)) * xiMergedH x φ a := by
    intro a
    have hsplit : ∀ h : Fin r → Hap2,
        (∏ k : Fin n, match a k with | none => linEval x (φ k) | some j => φ k (h j)) =
          (∏ k ∈ dustOf a, linEval x (φ k)) *
            (∏ j : Fin r, ∏ k ∈ recBlockOf a j, φ k (h j)) := by
      intro h
      rw [prod_fibers_option a]
      congr 1
      · refine prod_congr rfl fun k hk => ?_
        have hnone : a k = none := (mem_filter.mp hk).2
        simp [hnone]
      · refine prod_congr rfl fun j _ => prod_congr rfl fun k hk => ?_
        have hsome : a k = some j := (mem_filter.mp hk).2
        simp [hsome]
    simp_rw [hsplit]
    have hpull :
        (∑ h : Fin r → Hap2, (∏ j : Fin r, x (h j)) *
          ((∏ k : Fin n, paintboxWeight u (a k)) *
            ((∏ k ∈ dustOf a, linEval x (φ k)) *
              (∏ j : Fin r, ∏ k ∈ recBlockOf a j, φ k (h j))))) =
        (∏ k : Fin n, paintboxWeight u (a k)) * (∏ k ∈ dustOf a, linEval x (φ k)) *
          ∑ h : Fin r → Hap2, ∏ j : Fin r, (x (h j) * ∏ k ∈ recBlockOf a j, φ k (h j)) := by
      rw [mul_sum]
      refine sum_congr rfl fun h _ => ?_
      rw [prod_mul_distrib]
      ring
    have hps := Fintype.prod_sum (fun (j : Fin r) (g : Hap2) => x g * ∏ k ∈ recBlockOf a j, φ k g)
    rw [hpull, ← hps]
    unfold xiMergedH linEval
    ring
  simp_rw [havg]
  have hsum1 : (1 : ℝ) = ∑ a : Fin n → Option (Fin r), ∏ k : Fin n, paintboxWeight u (a k) := by
    have hps := Fintype.prod_sum (fun (_k : Fin n) (o : Option (Fin r)) => paintboxWeight u o)
    rw [← hps]
    simp only [sum_paintboxWeight, prod_const_one]
  have hm : momentH x φ =
      ∑ a : Fin n → Option (Fin r), (∏ k : Fin n, paintboxWeight u (a k)) * momentH x φ := by
    rw [← sum_mul, ← hsum1, one_mul]
  conv_lhs => rw [hm, ← sum_sub_distrib]
  have hsub : ∀ a : Fin n → Option (Fin r),
      (∏ k : Fin n, paintboxWeight u (a k)) * xiMergedH x φ a -
        (∏ k : Fin n, paintboxWeight u (a k)) * momentH x φ =
      (∏ k : Fin n, paintboxWeight u (a k)) * (xiMergedH x φ a - momentH x φ) := fun _ => by ring
  simp_rw [hsub]
  symm
  refine Finset.sum_subset (filter_subset _ _) fun a _ hnot => ?_
  simp only [mem_filter, mem_univ, true_and] at hnot
  rw [xiMergedH_of_not_isMerging hx φ hnot, sub_self, mul_zero]

theorem xiAssignIntegrand_mem_Icc {n r : ℕ} {a : Fin n → Option (Fin r)} (ha : isMerging a)
    {u : Fin r → ℝ} (hu : u ∈ PaintboxSimplexPos r) :
    0 ≤ (∏ k : Fin n, paintboxWeight u (a k)) / collisionMass u ∧
      (∏ k : Fin n, paintboxWeight u (a k)) / collisionMass u ≤ 1 := by
  obtain ⟨j₀, hj₀⟩ := ha
  have hpos : 0 < collisionMass u := hu.2.2
  have hprod_nn : 0 ≤ ∏ k : Fin n, paintboxWeight u (a k) :=
    prod_nonneg fun k _ => (paintboxWeight_mem_Icc hu (a k)).1
  refine ⟨div_nonneg hprod_nn hpos.le, ?_⟩
  rw [div_le_one hpos]
  obtain ⟨k₁, hk₁, k₂, hk₂, hne⟩ := one_lt_card.mp (by omega : 1 < (recBlockOf a j₀).card)
  have ha1 : a k₁ = some j₀ := (mem_filter.mp hk₁).2
  have ha2 : a k₂ = some j₀ := (mem_filter.mp hk₂).2
  have hsub : ({k₁, k₂} : Finset (Fin n)) ⊆ univ := subset_univ _
  rw [← prod_sdiff hsub, prod_pair hne, ha1, ha2]
  simp only [paintboxWeight]
  have hrem_le : (∏ k ∈ univ \ ({k₁, k₂} : Finset (Fin n)), paintboxWeight u (a k)) ≤ 1 :=
    Finset.prod_le_one₀ (fun k _ => (paintboxWeight_mem_Icc hu (a k)).1)
      (fun k _ => (paintboxWeight_mem_Icc hu (a k)).2)
  have hsq_nn : 0 ≤ u j₀ * u j₀ := mul_self_nonneg (u j₀)
  have hle_sq : (∏ k ∈ univ \ ({k₁, k₂} : Finset (Fin n)), paintboxWeight u (a k)) *
      (u j₀ * u j₀) ≤ (u j₀) ^ 2 := by
    calc (∏ k ∈ univ \ ({k₁, k₂} : Finset (Fin n)), paintboxWeight u (a k)) * (u j₀ * u j₀)
        ≤ 1 * (u j₀ * u j₀) := mul_le_mul_of_nonneg_right hrem_le hsq_nn
      _ = (u j₀) ^ 2 := by ring
  have hsq_le : (u j₀) ^ 2 ≤ collisionMass u :=
    single_le_sum (fun j _ => sq_nonneg (u j)) (mem_univ j₀)
  exact hle_sq.trans hsq_le

theorem integrableOn_xiAssignIntegrand {n r : ℕ} (Ξ : Measure (Fin r → ℝ)) [IsFiniteMeasure Ξ]
    {a : Fin n → Option (Fin r)} (ha : isMerging a) :
    IntegrableOn (fun u : Fin r → ℝ =>
      (∏ k : Fin n, paintboxWeight u (a k)) / collisionMass u)
      (PaintboxSimplexPos r) Ξ := by
  refine Measure.integrableOn_of_bounded (M := 1) (measure_ne_top Ξ _) ?_ ?_
  · have hnum : Continuous fun u : Fin r → ℝ => ∏ k : Fin n, paintboxWeight u (a k) := by
      refine continuous_finsetProd univ fun k _ => ?_
      cases a k with
      | none =>
        simp only [paintboxWeight]
        exact continuous_const.sub (continuous_finsetSum univ fun j _ => continuous_apply j)
      | some j =>
        simp only [paintboxWeight]
        exact continuous_apply j
    have hden : Continuous fun u : Fin r → ℝ => collisionMass u :=
      continuous_finsetSum univ fun j _ => (continuous_apply j).pow 2
    exact (hnum.measurable.div hden.measurable).aestronglyMeasurable
  · refine (ae_restrict_iff' (measurableSet_paintboxSimplexPos r)).2
      (Filter.Eventually.of_forall fun u hu => ?_)
    obtain ⟨h0, h1⟩ := xiAssignIntegrand_mem_Icc ha hu
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact h1

theorem xiAssignRate_nonneg {n r : ℕ} (Ξ : Measure (Fin r → ℝ))
    {a : Fin n → Option (Fin r)} (ha : isMerging a) :
    0 ≤ xiAssignRate Ξ a :=
  setIntegral_nonneg (measurableSet_paintboxSimplexPos r) fun _ hu =>
    (xiAssignIntegrand_mem_Icc ha hu).1

/-- Source: birkner_blath_eldon2013, sec. 2. -/
theorem xiARG_generator_duality {r : ℕ} (Ξ : Measure (Fin r → ℝ)) [IsFiniteMeasure Ξ] (ρ : ℝ)
    {n : ℕ} (η : Fin n → Lineage2) {x : Hap2 → ℝ} (hx : ∑ h, x h = 1) :
    forwardXiARGGen Ξ ρ (configPoly η) x = backwardXiARGGen Ξ ρ η x := by
  unfold forwardXiARGGen backwardXiARGGen
  rw [configPoly, kingmanOp_prodLinPoly, ← configPoly, recombOp_configPoly ρ η hx]
  congr 1
  congr 1
  set φ : Fin n → Hap2 → ℝ := fun k => (η k).eval
  have hcongr :
      ∫ u in PaintboxSimplexPos r, xiJumpOp u (configPoly η) x ∂Ξ =
      ∫ u in PaintboxSimplexPos r,
        ∑ a ∈ univ.filter (fun a : Fin n → Option (Fin r) => isMerging a),
          ((∏ k : Fin n, paintboxWeight u (a k)) / collisionMass u) *
            (xiMergedH x φ a - configH x η) ∂Ξ := by
    refine setIntegral_congr_fun (measurableSet_paintboxSimplexPos r) fun u _ => ?_
    unfold xiJumpOp configPoly configH
    rw [xiJumpIncrement_prodLinPoly u φ hx, sum_div]
    refine sum_congr rfl fun a _ => ?_
    ring
  rw [hcongr, integral_finsetSum]
  · refine sum_congr rfl fun a _ => ?_
    rw [integral_mul_const]
    rfl
  · intro a ha
    exact (integrableOn_xiAssignIntegrand Ξ (mem_filter.mp ha).2).mul_const _

/-- Source: birkner_blath_eldon2013, sec. 2. -/
theorem xiAtomARG_generator_duality {r : ℕ} {u : Fin r → ℝ} (hu : u ∈ PaintboxSimplexPos r)
    (ρ : ℝ) {n : ℕ} (η : Fin n → Lineage2) {x : Hap2 → ℝ} (hx : ∑ h, x h = 1) :
    xiJumpOp u (configPoly η) x + recombOp ρ (configPoly η) x =
      (∑ a ∈ univ.filter (fun a : Fin n → Option (Fin r) => isMerging a),
        ((∏ k : Fin n, paintboxWeight u (a k)) / collisionMass u) *
          (xiMergedH x (fun k => (η k).eval) a - configH x η)) +
      (∑ k : Fin n, ρ * recombTerm x (η k) * ∏ i ∈ univ.erase k, linEval x ((η i).eval)) := by
  have hne : u ≠ 0 := by
    intro h0
    have hcm : collisionMass u = 0 := by simp [collisionMass, h0]
    linarith [hu.2.2]
  have h := xiARG_generator_duality (Measure.dirac u) ρ η hx
  unfold forwardXiARGGen backwardXiARGGen at h
  have h0 : (Measure.dirac u {0}).toReal = 0 := by
    rw [Measure.dirac_apply' _ (measurableSet_singleton 0)]
    simp [Set.indicator, hne]
  have hdirac : ∫ v in PaintboxSimplexPos r, xiJumpOp v (configPoly η) x ∂(Measure.dirac u) =
      xiJumpOp u (configPoly η) x := by
    classical
    rw [setIntegral_dirac, ite_eq_left hu]
  have hrate : ∀ a : Fin n → Option (Fin r),
      xiAssignRate (Measure.dirac u) a =
        (∏ k : Fin n, paintboxWeight u (a k)) / collisionMass u := by
    intro a
    unfold xiAssignRate
    classical
    rw [setIntegral_dirac, ite_eq_left hu]
  simp_rw [h0, zero_mul, zero_add, hdirac, hrate] at h
  exact h

structure State2 (N : ℕ) where
  c : Fin (N + 1)
  a : Fin (N + 1)
  b : Fin (N + 1)
  hca : c.val + a.val ≤ N
  hcb : c.val + b.val ≤ N
  deriving DecidableEq

def State2.total {N : ℕ} (s : State2 N) : ℕ :=
  s.c.val + s.a.val + s.b.val

theorem State2.total_le {N : ℕ} (s : State2 N) : s.total ≤ 2 * N := by
  unfold State2.total
  have := s.hca
  have := s.hcb
  omega

def state2Equiv (N : ℕ) :
    State2 N ≃ { t : Fin (N + 1) × Fin (N + 1) × Fin (N + 1) //
      t.1.val + t.2.1.val ≤ N ∧ t.1.val + t.2.2.val ≤ N } where
  toFun s := ⟨(s.c, s.a, s.b), s.hca, s.hcb⟩
  invFun t := ⟨t.1.1, t.1.2.1, t.1.2.2, t.2.1, t.2.2⟩
  left_inv s := by cases s; rfl
  right_inv t := by rcases t with ⟨⟨c, a, b⟩, h1, h2⟩; rfl

instance (N : ℕ) : Fintype (State2 N) :=
  Fintype.ofEquiv _ (state2Equiv N).symm

def indA (a0 : Bool) : Bool → ℝ := fun a => if a = a0 then 1 else 0

def indB (b0 : Bool) : Bool → ℝ := fun b => if b = b0 then 1 else 0

def linAB (a0 b0 : Bool) : Lineage2 := .bothAB (indA a0) (indB b0)

def linA (a0 : Bool) : Lineage2 := .aOnly (indA a0)

def linB (b0 : Bool) : Lineage2 := .bOnly (indB b0)

theorem linEval_linAB (x : Hap2 → ℝ) (a0 b0 : Bool) :
    linEval x (linAB a0 b0).eval = x (a0, b0) := by
  unfold linEval linAB Lineage2.eval indA indB
  rw [Finset.sum_eq_single (a0, b0)]
  · simp
  · intro h _ hne
    rcases h with ⟨a, b⟩
    have hdisj : a ≠ a0 ∨ b ≠ b0 := by
      by_contra hall
      push Not at hall
      exact hne (Prod.ext hall.1 hall.2)
    rcases hdisj with ha | hb
    · simp [ha]
    · simp [hb]
  · intro habs; exact absurd (mem_univ _) habs

theorem linEval_linA (x : Hap2 → ℝ) (a0 : Bool) :
    linEval x (linA a0).eval = margA x a0 := by
  unfold linEval linA Lineage2.eval indA margA
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a0]
  · simp
  · intro a _ ha; simp [ha]
  · intro habs; exact absurd (mem_univ _) habs

theorem linEval_linB (x : Hap2 → ℝ) (b0 : Bool) :
    linEval x (linB b0).eval = margB x b0 := by
  unfold linEval linB Lineage2.eval indB margB
  rw [Fintype.sum_prod_type_right, Finset.sum_eq_single b0]
  · simp
  · intro b _ hb; simp [hb]
  · intro habs; exact absurd (mem_univ _) habs

def stateConfig {N : ℕ} (a0 b0 : Bool) (s : State2 N) : Fin s.total → Lineage2 :=
  fun k =>
    if k.val < s.c.val then linAB a0 b0
    else if k.val < s.c.val + s.a.val then linA a0
    else linB b0

def statePoly {N : ℕ} (a0 b0 : Bool) (s : State2 N) : MvPolynomial Hap2 ℝ :=
  configPoly (stateConfig a0 b0 s)

def stateH {N : ℕ} (a0 b0 : Bool) (s : State2 N) (x : Hap2 → ℝ) : ℝ :=
  (x (a0, b0)) ^ s.c.val * (margA x a0) ^ s.a.val * (margB x b0) ^ s.b.val

def idxC {N : ℕ} (s : State2 N) : Finset (Fin s.total) :=
  univ.filter (fun k => k.val < s.c.val)

def idxA {N : ℕ} (s : State2 N) : Finset (Fin s.total) :=
  univ.filter (fun k => s.c.val ≤ k.val ∧ k.val < s.c.val + s.a.val)

def idxB {N : ℕ} (s : State2 N) : Finset (Fin s.total) :=
  univ.filter (fun k => s.c.val + s.a.val ≤ k.val)

theorem card_idxC {N : ℕ} (s : State2 N) : (idxC s).card = s.c.val := by
  unfold idxC
  conv_rhs => rw [← Fintype.card_fin s.c.val, ← card_univ]
  refine Finset.card_bij (fun (k : Fin s.total) (hk : k ∈ univ.filter (fun k : Fin s.total =>
      k.val < s.c.val)) => (⟨k.val, (mem_filter.mp hk).2⟩ : Fin s.c.val))
    (fun _ _ => mem_univ _) ?_ ?_
  · intro k₁ _ k₂ _ heq; exact Fin.ext (congrArg (fun j : Fin s.c.val => j.val) heq)
  · intro j _
    refine ⟨⟨j.val, by unfold State2.total; omega⟩, ?_, by simp⟩
    simp [j.isLt]

theorem card_idxA {N : ℕ} (s : State2 N) : (idxA s).card = s.a.val := by
  unfold idxA
  conv_rhs => rw [← Fintype.card_fin s.a.val, ← card_univ]
  refine Finset.card_bij (fun (k : Fin s.total) (hk : k ∈ univ.filter (fun k : Fin s.total =>
      s.c.val ≤ k.val ∧ k.val < s.c.val + s.a.val)) =>
      (⟨k.val - s.c.val, by have := (mem_filter.mp hk).2; omega⟩ : Fin s.a.val))
    (fun _ _ => mem_univ _) ?_ ?_
  · intro k₁ hk₁ k₂ hk₂ heq
    have h1 := (mem_filter.mp hk₁).2
    have h2 := (mem_filter.mp hk₂).2
    have hv : k₁.val - s.c.val = k₂.val - s.c.val := congrArg Fin.val heq
    exact Fin.ext (by omega)
  · intro j _
    refine ⟨⟨s.c.val + j.val, by unfold State2.total; omega⟩, ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and]
      omega
    · exact Fin.ext (by simp)

theorem card_idxB {N : ℕ} (s : State2 N) : (idxB s).card = s.b.val := by
  unfold idxB
  conv_rhs => rw [← Fintype.card_fin s.b.val, ← card_univ]
  refine Finset.card_bij (fun (k : Fin s.total) (hk : k ∈ univ.filter (fun k : Fin s.total =>
      s.c.val + s.a.val ≤ k.val)) =>
      (⟨k.val - (s.c.val + s.a.val), by
        have hge := (mem_filter.mp hk).2
        have hlt := k.isLt; unfold State2.total at hlt; omega⟩ : Fin s.b.val))
    (fun _ _ => mem_univ _) ?_ ?_
  · intro k₁ hk₁ k₂ hk₂ heq
    have h1 := (mem_filter.mp hk₁).2
    have h2 := (mem_filter.mp hk₂).2
    have hv : k₁.val - (s.c.val + s.a.val) = k₂.val - (s.c.val + s.a.val) := congrArg Fin.val heq
    exact Fin.ext (by omega)
  · intro j _
    refine ⟨⟨s.c.val + s.a.val + j.val, by unfold State2.total; omega⟩, ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and]
      omega
    · exact Fin.ext (by simp)

private theorem prod_stateConfig_subset {N : ℕ} (a0 b0 : Bool) (s : State2 N)
    (T : Finset (Fin s.total)) (x : Hap2 → ℝ) :
    (∏ k ∈ T, linEval x ((stateConfig a0 b0 s k).eval)) =
      (x (a0, b0)) ^ (T ∩ idxC s).card *
      (margA x a0) ^ (T ∩ idxA s).card *
      (margB x b0) ^ (T ∩ idxB s).card := by
  have hunion : T = (T ∩ idxC s) ∪ ((T ∩ idxA s) ∪ (T ∩ idxB s)) := by
    ext k
    simp only [mem_union, mem_inter, idxC, idxA, idxB, mem_filter, mem_univ, true_and]
    constructor
    · intro hk
      by_cases h1 : k.val < s.c.val
      · exact Or.inl ⟨hk, h1⟩
      · by_cases h2 : k.val < s.c.val + s.a.val
        · exact Or.inr (Or.inl ⟨hk, by omega, h2⟩)
        · exact Or.inr (Or.inr ⟨hk, by omega⟩)
    · rintro (⟨hk, _⟩ | ⟨hk, _⟩ | ⟨hk, _⟩) <;> exact hk
  have hd1 : Disjoint (T ∩ idxC s) ((T ∩ idxA s) ∪ (T ∩ idxB s)) := by
    rw [disjoint_left]
    intro k hk1 hk2
    simp only [mem_inter, mem_union, idxC, idxA, idxB, mem_filter, mem_univ, true_and] at hk1 hk2
    omega
  have hd2 : Disjoint (T ∩ idxA s) (T ∩ idxB s) := by
    rw [disjoint_left]
    intro k hk1 hk2
    simp only [mem_inter, idxA, idxB, mem_filter, mem_univ, true_and] at hk1 hk2
    omega
  conv_lhs => rw [hunion]
  rw [prod_union hd1, prod_union hd2]
  have hc : (∏ k ∈ T ∩ idxC s, linEval x ((stateConfig a0 b0 s k).eval)) =
      (x (a0, b0)) ^ (T ∩ idxC s).card := by
    rw [← prod_const]
    refine prod_congr rfl fun k hk => ?_
    have hlt : k.val < s.c.val := (mem_filter.mp (mem_inter.mp hk).2).2
    simp [stateConfig, hlt, linEval_linAB]
  have ha : (∏ k ∈ T ∩ idxA s, linEval x ((stateConfig a0 b0 s k).eval)) =
      (margA x a0) ^ (T ∩ idxA s).card := by
    rw [← prod_const]
    refine prod_congr rfl fun k hk => ?_
    have h := (mem_filter.mp (mem_inter.mp hk).2).2
    have hnot : ¬ k.val < s.c.val := by omega
    simp [stateConfig, hnot, h.2, linEval_linA]
  have hb : (∏ k ∈ T ∩ idxB s, linEval x ((stateConfig a0 b0 s k).eval)) =
      (margB x b0) ^ (T ∩ idxB s).card := by
    rw [← prod_const]
    refine prod_congr rfl fun k hk => ?_
    have h := (mem_filter.mp (mem_inter.mp hk).2).2
    have hnot1 : ¬ k.val < s.c.val := by omega
    have hnot2 : ¬ k.val < s.c.val + s.a.val := by omega
    simp [stateConfig, hnot1, hnot2, linEval_linB]
  rw [hc, ha, hb]
  ring

theorem eval_statePoly {N : ℕ} (a0 b0 : Bool) (s : State2 N) (x : Hap2 → ℝ) :
    MvPolynomial.eval x (statePoly a0 b0 s) = stateH a0 b0 s x := by
  unfold statePoly stateH
  rw [eval_configPoly]
  unfold configH momentH
  rw [prod_stateConfig_subset]
  simp [card_idxC, card_idxA, card_idxB]

private theorem prod_eval_stateConfig_block {N : ℕ} (a0 b0 : Bool) (s : State2 N)
    (B : Finset (Fin s.total)) (h : Hap2) :
    (∏ k ∈ B, (stateConfig a0 b0 s k).eval h) =
      (if (B ∩ idxC s).Nonempty ∨ (B ∩ idxA s).Nonempty then indA a0 h.1 else 1) *
      (if (B ∩ idxC s).Nonempty ∨ (B ∩ idxB s).Nonempty then indB b0 h.2 else 1) := by
  have hA_idem : ∀ m : ℕ, 0 < m → (indA a0 h.1) ^ m = indA a0 h.1 := by
    intro m hm
    unfold indA
    split_ifs
    · exact one_pow m
    · exact zero_pow (by omega)
  have hB_idem : ∀ m : ℕ, 0 < m → (indB b0 h.2) ^ m = indB b0 h.2 := by
    intro m hm
    unfold indB
    split_ifs
    · exact one_pow m
    · exact zero_pow (by omega)
  have hunion : B = (B ∩ idxC s) ∪ ((B ∩ idxA s) ∪ (B ∩ idxB s)) := by
    ext k
    simp only [mem_union, mem_inter, idxC, idxA, idxB, mem_filter, mem_univ, true_and]
    constructor
    · intro hk
      by_cases h1 : k.val < s.c.val
      · exact Or.inl ⟨hk, h1⟩
      · by_cases h2 : k.val < s.c.val + s.a.val
        · exact Or.inr (Or.inl ⟨hk, by omega, h2⟩)
        · exact Or.inr (Or.inr ⟨hk, by omega⟩)
    · rintro (⟨hk, _⟩ | ⟨hk, _⟩ | ⟨hk, _⟩) <;> exact hk
  have hd1 : Disjoint (B ∩ idxC s) ((B ∩ idxA s) ∪ (B ∩ idxB s)) := by
    rw [disjoint_left]
    intro k hk1 hk2
    simp only [mem_inter, mem_union, idxC, idxA, idxB, mem_filter, mem_univ, true_and] at hk1 hk2
    omega
  have hd2 : Disjoint (B ∩ idxA s) (B ∩ idxB s) := by
    rw [disjoint_left]
    intro k hk1 hk2
    simp only [mem_inter, idxA, idxB, mem_filter, mem_univ, true_and] at hk1 hk2
    omega
  conv_lhs => rw [hunion]
  rw [prod_union hd1, prod_union hd2]
  have hc : (∏ k ∈ B ∩ idxC s, (stateConfig a0 b0 s k).eval h) =
      (indA a0 h.1 * indB b0 h.2) ^ (B ∩ idxC s).card := by
    rw [← prod_const]
    refine prod_congr rfl fun k hk => ?_
    have hlt : k.val < s.c.val := (mem_filter.mp (mem_inter.mp hk).2).2
    simp [stateConfig, hlt, linAB, Lineage2.eval]
  have ha : (∏ k ∈ B ∩ idxA s, (stateConfig a0 b0 s k).eval h) =
      (indA a0 h.1) ^ (B ∩ idxA s).card := by
    rw [← prod_const]
    refine prod_congr rfl fun k hk => ?_
    have hmem := (mem_filter.mp (mem_inter.mp hk).2).2
    have hnot : ¬ k.val < s.c.val := by omega
    simp [stateConfig, hnot, hmem.2, linA, Lineage2.eval]
  have hb : (∏ k ∈ B ∩ idxB s, (stateConfig a0 b0 s k).eval h) =
      (indB b0 h.2) ^ (B ∩ idxB s).card := by
    rw [← prod_const]
    refine prod_congr rfl fun k hk => ?_
    have hmem := (mem_filter.mp (mem_inter.mp hk).2).2
    have hnot1 : ¬ k.val < s.c.val := by omega
    have hnot2 : ¬ k.val < s.c.val + s.a.val := by omega
    simp [stateConfig, hnot1, hnot2, linB, Lineage2.eval]
  rw [hc, ha, hb, mul_pow]
  have hpowA : (indA a0 h.1) ^ (B ∩ idxC s).card * (indA a0 h.1) ^ (B ∩ idxA s).card =
      if (B ∩ idxC s).Nonempty ∨ (B ∩ idxA s).Nonempty then indA a0 h.1 else 1 := by
    rw [← pow_add]
    by_cases hne : (B ∩ idxC s).Nonempty ∨ (B ∩ idxA s).Nonempty
    · rw [ite_eq_left hne]
      apply hA_idem
      rcases hne with h1 | h2
      · have := card_pos.mpr h1; omega
      · have := card_pos.mpr h2; omega
    · rw [ite_eq_right hne]
      push Not at hne
      rw [hne.1, hne.2]
      simp
  have hpowB : (indB b0 h.2) ^ (B ∩ idxC s).card * (indB b0 h.2) ^ (B ∩ idxB s).card =
      if (B ∩ idxC s).Nonempty ∨ (B ∩ idxB s).Nonempty then indB b0 h.2 else 1 := by
    rw [← pow_add]
    by_cases hne : (B ∩ idxC s).Nonempty ∨ (B ∩ idxB s).Nonempty
    · rw [ite_eq_left hne]
      apply hB_idem
      rcases hne with h1 | h2
      · have := card_pos.mpr h1; omega
      · have := card_pos.mpr h2; omega
    · rw [ite_eq_right hne]
      push Not at hne
      rw [hne.1, hne.2]
      simp
  calc (indA a0 h.1) ^ (B ∩ idxC s).card * (indB b0 h.2) ^ (B ∩ idxC s).card *
        ((indA a0 h.1) ^ (B ∩ idxA s).card * (indB b0 h.2) ^ (B ∩ idxB s).card)
      = ((indA a0 h.1) ^ (B ∩ idxC s).card * (indA a0 h.1) ^ (B ∩ idxA s).card) *
        ((indB b0 h.2) ^ (B ∩ idxC s).card * (indB b0 h.2) ^ (B ∩ idxB s).card) := by ring
    _ = _ := by rw [hpowA, hpowB]

private theorem linEval_block_stateConfig {N : ℕ} (a0 b0 : Bool) (s : State2 N)
    (B : Finset (Fin s.total)) {x : Hap2 → ℝ} (hx : ∑ h, x h = 1) :
    linEval x (fun h => ∏ k ∈ B, (stateConfig a0 b0 s k).eval h) =
      if ((B ∩ idxC s).Nonempty ∨ (B ∩ idxA s).Nonempty) ∧
         ((B ∩ idxC s).Nonempty ∨ (B ∩ idxB s).Nonempty) then x (a0, b0)
      else if (B ∩ idxC s).Nonempty ∨ (B ∩ idxA s).Nonempty then margA x a0
      else if (B ∩ idxC s).Nonempty ∨ (B ∩ idxB s).Nonempty then margB x b0
      else 1 := by
  have heq : (fun h => ∏ k ∈ B, (stateConfig a0 b0 s k).eval h) =
      fun h =>
        (if (B ∩ idxC s).Nonempty ∨ (B ∩ idxA s).Nonempty then indA a0 h.1 else 1) *
        (if (B ∩ idxC s).Nonempty ∨ (B ∩ idxB s).Nonempty then indB b0 h.2 else 1) :=
    funext fun h => prod_eval_stateConfig_block a0 b0 s B h
  rw [heq]
  by_cases hA : (B ∩ idxC s).Nonempty ∨ (B ∩ idxA s).Nonempty <;>
    by_cases hB : (B ∩ idxC s).Nonempty ∨ (B ∩ idxB s).Nonempty
  · simp only [hA, hB, and_self, ite_true]
    exact linEval_linAB x a0 b0
  · simp only [hA, hB, and_false, ite_true, ite_false, mul_one]
    exact linEval_linA x a0
  · simp only [hA, hB, false_and, ite_true, ite_false, one_mul]
    exact linEval_linB x b0
  · simp only [hA, hB, and_self, ite_false, mul_one]
    simp [linEval, hx]

def mergeState {N : ℕ} (s : State2 N) (S : Finset (Fin s.total)) : State2 N :=
  let kc := (S ∩ idxC s).card
  let ka := (S ∩ idxA s).card
  let kb := (S ∩ idxB s).card
  let hasA := (S ∩ idxC s).Nonempty ∨ (S ∩ idxA s).Nonempty
  let hasB := (S ∩ idxC s).Nonempty ∨ (S ∩ idxB s).Nonempty
  let c' := s.c.val - kc + if hasA ∧ hasB then 1 else 0
  let a' := s.a.val - ka + if hasA ∧ ¬ hasB then 1 else 0
  let b' := s.b.val - kb + if ¬ hasA ∧ hasB then 1 else 0
  have hkc : kc ≤ s.c.val := (card_le_card inter_subset_right).trans_eq (card_idxC s)
  have hka : ka ≤ s.a.val := (card_le_card inter_subset_right).trans_eq (card_idxA s)
  have hkb : kb ≤ s.b.val := (card_le_card inter_subset_right).trans_eq (card_idxB s)
  have hca_le : c' + a' ≤ N := by
    have h1 : (if hasA ∧ hasB then 1 else 0) + (if hasA ∧ ¬ hasB then 1 else 0) ≤ kc + ka := by
      by_cases hA : hasA
      · have hpos : 1 ≤ kc + ka := by
          rcases hA with h | h
          · have := card_pos.mpr h; omega
          · have := card_pos.mpr h; omega
        by_cases hB : hasB <;> simp [hA, hB, hpos]
      · simp [hA]
    have := s.hca
    omega
  have hcb_le : c' + b' ≤ N := by
    have h1 : (if hasA ∧ hasB then 1 else 0) + (if ¬ hasA ∧ hasB then 1 else 0) ≤ kc + kb := by
      by_cases hB : hasB
      · have hpos : 1 ≤ kc + kb := by
          rcases hB with h | h
          · have := card_pos.mpr h; omega
          · have := card_pos.mpr h; omega
        by_cases hA : hasA <;> simp [hA, hB, hpos]
      · simp [hB]
    have := s.hcb
    omega
  ⟨⟨c', by omega⟩, ⟨a', by omega⟩, ⟨b', by omega⟩, hca_le, hcb_le⟩

theorem mergedH_stateConfig {N : ℕ} (a0 b0 : Bool) (s : State2 N)
    (S : Finset (Fin s.total)) {x : Hap2 → ℝ} (hx : ∑ h, x h = 1) :
    mergedH x (fun k => (stateConfig a0 b0 s k).eval) S = stateH a0 b0 (mergeState s S) x := by
  unfold mergedH stateH mergeState
  rw [linEval_block_stateConfig a0 b0 s S hx, prod_stateConfig_subset]
  have hsc : ((univ \ S) ∩ idxC s).card = s.c.val - (S ∩ idxC s).card := by
    have h1 : (univ \ S) ∩ idxC s = idxC s \ (S ∩ idxC s) := by
      ext k; simp only [mem_inter, mem_sdiff, mem_univ, true_and]; tauto
    rw [h1, card_sdiff, inter_eq_left.mpr inter_subset_right, card_idxC]
  have hsa : ((univ \ S) ∩ idxA s).card = s.a.val - (S ∩ idxA s).card := by
    have h1 : (univ \ S) ∩ idxA s = idxA s \ (S ∩ idxA s) := by
      ext k; simp only [mem_inter, mem_sdiff, mem_univ, true_and]; tauto
    rw [h1, card_sdiff, inter_eq_left.mpr inter_subset_right, card_idxA]
  have hsb : ((univ \ S) ∩ idxB s).card = s.b.val - (S ∩ idxB s).card := by
    have h1 : (univ \ S) ∩ idxB s = idxB s \ (S ∩ idxB s) := by
      ext k; simp only [mem_inter, mem_sdiff, mem_univ, true_and]; tauto
    rw [h1, card_sdiff, inter_eq_left.mpr inter_subset_right, card_idxB]
  rw [hsc, hsa, hsb]
  dsimp only
  by_cases hA : (S ∩ idxC s).Nonempty ∨ (S ∩ idxA s).Nonempty <;>
    by_cases hB : (S ∩ idxC s).Nonempty ∨ (S ∩ idxB s).Nonempty <;>
    simp [hA, hB, pow_add] <;> ring

def splitState {N : ℕ} (s : State2 N) (hc : 0 < s.c.val) : State2 N :=
  ⟨⟨s.c.val - 1, by omega⟩,
   ⟨s.a.val + 1, by have := s.hca; omega⟩,
   ⟨s.b.val + 1, by have := s.hcb; omega⟩,
   by dsimp only; have := s.hca; omega,
   by dsimp only; have := s.hcb; omega⟩

theorem recombOp_statePoly {N : ℕ} (ρ : ℝ) (a0 b0 : Bool) (s : State2 N)
    {x : Hap2 → ℝ} (hx : ∑ h, x h = 1) :
    recombOp ρ (statePoly a0 b0 s) x =
      if hc : 0 < s.c.val then
        (s.c.val : ℝ) * ρ * (stateH a0 b0 (splitState s hc) x - stateH a0 b0 s x)
      else 0 := by
  unfold statePoly
  rw [recombOp_configPoly ρ (stateConfig a0 b0 s) hx]
  have hterm : ∀ k : Fin s.total,
      ρ * recombTerm x (stateConfig a0 b0 s k) *
        ∏ i ∈ univ.erase k, linEval x ((stateConfig a0 b0 s i).eval) =
      if hc : k.val < s.c.val then
        ρ * (stateH a0 b0 (splitState s (by omega)) x - stateH a0 b0 s x)
      else 0 := by
    intro k
    by_cases hk : k.val < s.c.val
    · rw [dite_eq_left hk]
      have hcfg : stateConfig a0 b0 s k = linAB a0 b0 := by simp [stateConfig, hk]
      rw [hcfg]
      have hrt : recombTerm x (linAB a0 b0) = margA x a0 * margB x b0 - x (a0, b0) := by
        dsimp only [linAB, recombTerm]
        rw [show Lineage2.aOnly (indA a0) = linA a0 from rfl,
          show Lineage2.bOnly (indB b0) = linB b0 from rfl,
          show Lineage2.bothAB (indA a0) (indB b0) = linAB a0 b0 from rfl,
          linEval_linA, linEval_linB, linEval_linAB]
      rw [hrt, prod_stateConfig_subset]
      have hkc : ((univ.erase k) ∩ idxC s).card = s.c.val - 1 := by
        have h1 : (univ.erase k) ∩ idxC s = (idxC s).erase k := by
          ext i; simp only [mem_inter, mem_erase, mem_univ, and_true]
        have hmem : k ∈ idxC s := by simp [idxC, hk]
        rw [h1, card_erase_of_mem hmem, card_idxC]
      have hka : ((univ.erase k) ∩ idxA s).card = s.a.val := by
        have h1 : (univ.erase k) ∩ idxA s = idxA s := by
          ext i
          simp only [mem_inter, mem_erase, mem_univ, and_true, idxA, mem_filter]
          constructor
          · exact fun h => h.2
          · intro h; exact ⟨fun heq => by subst heq; omega, h⟩
        rw [h1, card_idxA]
      have hkb : ((univ.erase k) ∩ idxB s).card = s.b.val := by
        have h1 : (univ.erase k) ∩ idxB s = idxB s := by
          ext i
          simp only [mem_inter, mem_erase, mem_univ, and_true, idxB, mem_filter]
          constructor
          · exact fun h => h.2
          · intro h; exact ⟨fun heq => by subst heq; omega, h⟩
        rw [h1, card_idxB]
      rw [hkc, hka, hkb]
      have hpow : x (a0, b0) ^ s.c.val = x (a0, b0) ^ (s.c.val - 1) * x (a0, b0) := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ s.c.val)]
      unfold stateH splitState
      dsimp only
      rw [hpow]
      simp only [pow_succ]
      ring
    · rw [dite_eq_right hk]
      have hzero : recombTerm x (stateConfig a0 b0 s k) = 0 := by
        by_cases hk2 : k.val < s.c.val + s.a.val
        · simp [stateConfig, hk, hk2, linA, recombTerm]
        · simp [stateConfig, hk, hk2, linB, recombTerm]
      rw [hzero, mul_zero, zero_mul]
  simp_rw [hterm]
  by_cases hc : 0 < s.c.val
  · rw [dite_eq_left hc]
    have hsum :
        (∑ k : Fin s.total,
          if hk : k.val < s.c.val then
            ρ * (stateH a0 b0 (splitState s (by omega)) x - stateH a0 b0 s x)
          else 0) =
        ∑ _k ∈ idxC s, ρ * (stateH a0 b0 (splitState s hc) x - stateH a0 b0 s x) := by
      unfold idxC
      rw [sum_filter]
      refine sum_congr rfl fun k _ => ?_
      by_cases hk : k.val < s.c.val <;> simp [hk]
    rw [hsum, sum_const, card_idxC, nsmul_eq_mul]
    ring
  · rw [dite_eq_right hc]
    refine sum_eq_zero fun k _ => ?_
    have hnot : ¬ k.val < s.c.val := by omega
    simp [hnot]

def xiMergeState {N r : ℕ} (s : State2 N) (a : Fin s.total → Option (Fin r)) : State2 N :=
  let hasA (j : Fin r) : Prop :=
    (recBlockOf a j ∩ idxC s).Nonempty ∨ (recBlockOf a j ∩ idxA s).Nonempty
  let hasB (j : Fin r) : Prop :=
    (recBlockOf a j ∩ idxC s).Nonempty ∨ (recBlockOf a j ∩ idxB s).Nonempty
  let c' := (dustOf a ∩ idxC s).card + (univ.filter (fun j => hasA j ∧ hasB j)).card
  let a' := (dustOf a ∩ idxA s).card + (univ.filter (fun j => hasA j ∧ ¬ hasB j)).card
  let b' := (dustOf a ∩ idxB s).card + (univ.filter (fun j => ¬ hasA j ∧ hasB j)).card
  have hca_le : c' + a' ≤ N := by
    have h1 : (univ.filter (fun j => hasA j ∧ hasB j)).card +
        (univ.filter (fun j => hasA j ∧ ¬ hasB j)).card =
        (univ.filter hasA).card := by
      rw [← card_union_of_disjoint]
      · congr 1; ext j; simp only [mem_union, mem_filter, mem_univ, true_and]; tauto
      · rw [disjoint_left]; intro j h1 h2
        simp only [mem_filter, mem_univ, true_and] at h1 h2; exact h2.2 h1.2
    have h2 : (dustOf a ∩ idxC s).card + (dustOf a ∩ idxA s).card =
        (dustOf a ∩ (idxC s ∪ idxA s)).card := by
      rw [inter_union_distrib_left, card_union_of_disjoint]
      rw [disjoint_left]; intro k hk1 hk2
      simp only [mem_inter, idxC, idxA, mem_filter, mem_univ, true_and] at hk1 hk2
      omega
    have hcard_CA : (idxC s ∪ idxA s).card = s.c.val + s.a.val := by
      rw [card_union_of_disjoint, card_idxC, card_idxA]
      rw [disjoint_left]; intro k hk1 hk2
      simp only [idxC, idxA, mem_filter, mem_univ, true_and] at hk1 hk2
      omega
    have hblockA : (univ.filter hasA).card ≤ ((idxC s ∪ idxA s) \ dustOf a).card := by
      by_cases hne_f : (univ.filter hasA).Nonempty
      · have htot_pos : 0 < s.total := by
          obtain ⟨j0, hj0⟩ := hne_f
          have hA : hasA j0 := (mem_filter.mp hj0).2
          rcases hA with ⟨k, _⟩ | ⟨k, _⟩ <;> exact lt_of_le_of_lt (Nat.zero_le k.val) k.isLt
        have hex : ∀ j ∈ univ.filter hasA, ∃ k ∈ (idxC s ∪ idxA s) \ dustOf a, a k = some j := by
          intro j hj
          have hA : hasA j := (mem_filter.mp hj).2
          have hne : (recBlockOf a j ∩ (idxC s ∪ idxA s)).Nonempty := by
            rw [inter_union_distrib_left]
            rcases hA with h | h
            · exact h.mono subset_union_left
            · exact h.mono subset_union_right
          obtain ⟨k, hk⟩ := hne
          obtain ⟨hkb, hkCA⟩ := mem_inter.mp hk
          have hak : a k = some j := (mem_filter.mp hkb).2
          refine ⟨k, mem_sdiff.mpr ⟨hkCA, ?_⟩, hak⟩
          simp [dustOf, hak]
        choose f hf using hex
        refine Finset.card_le_card_of_injOn (fun j => if hj : j ∈ univ.filter hasA then f j hj else
          ⟨0, htot_pos⟩) ?_ ?_
        · intro j hj
          have hj' : j ∈ univ.filter hasA := Finset.mem_coe.mp hj
          dsimp only
          rw [dite_eq_left hj']
          exact Finset.mem_coe.mpr (hf j hj').1
        · intro j₁ hj₁ j₂ hj₂ heq
          have hj₁' : j₁ ∈ univ.filter hasA := Finset.mem_coe.mp hj₁
          have hj₂' : j₂ ∈ univ.filter hasA := Finset.mem_coe.mp hj₂
          dsimp only at heq
          rw [dite_eq_left hj₁', dite_eq_left hj₂'] at heq
          have h1 := (hf j₁ hj₁').2
          have h2 := (hf j₂ hj₂').2
          rw [heq] at h1
          exact Option.some.inj (h1.symm.trans h2)
      · rw [not_nonempty_iff_eq_empty.mp hne_f, card_empty]
        exact Nat.zero_le _
    have hsum_le : (dustOf a ∩ (idxC s ∪ idxA s)).card + ((idxC s ∪ idxA s) \ dustOf a).card =
        (idxC s ∪ idxA s).card := by
      rw [inter_comm, card_inter_add_card_sdiff]
    have := s.hca
    omega
  have hcb_le : c' + b' ≤ N := by
    have h1 : (univ.filter (fun j => hasA j ∧ hasB j)).card +
        (univ.filter (fun j => ¬ hasA j ∧ hasB j)).card =
        (univ.filter hasB).card := by
      rw [← card_union_of_disjoint]
      · congr 1; ext j; simp only [mem_union, mem_filter, mem_univ, true_and]; tauto
      · rw [disjoint_left]; intro j h1 h2
        simp only [mem_filter, mem_univ, true_and] at h1 h2; exact h2.1 h1.1
    have h2 : (dustOf a ∩ idxC s).card + (dustOf a ∩ idxB s).card =
        (dustOf a ∩ (idxC s ∪ idxB s)).card := by
      rw [inter_union_distrib_left, card_union_of_disjoint]
      rw [disjoint_left]; intro k hk1 hk2
      simp only [mem_inter, idxC, idxB, mem_filter, mem_univ, true_and] at hk1 hk2
      omega
    have hcard_CB : (idxC s ∪ idxB s).card = s.c.val + s.b.val := by
      rw [card_union_of_disjoint, card_idxC, card_idxB]
      rw [disjoint_left]; intro k hk1 hk2
      simp only [idxC, idxB, mem_filter, mem_univ, true_and] at hk1 hk2
      omega
    have hblockB : (univ.filter hasB).card ≤ ((idxC s ∪ idxB s) \ dustOf a).card := by
      by_cases hne_f : (univ.filter hasB).Nonempty
      · have htot_pos : 0 < s.total := by
          obtain ⟨j0, hj0⟩ := hne_f
          have hB : hasB j0 := (mem_filter.mp hj0).2
          rcases hB with ⟨k, _⟩ | ⟨k, _⟩ <;> exact lt_of_le_of_lt (Nat.zero_le k.val) k.isLt
        have hex : ∀ j ∈ univ.filter hasB, ∃ k ∈ (idxC s ∪ idxB s) \ dustOf a, a k = some j := by
          intro j hj
          have hB : hasB j := (mem_filter.mp hj).2
          have hne : (recBlockOf a j ∩ (idxC s ∪ idxB s)).Nonempty := by
            rw [inter_union_distrib_left]
            rcases hB with h | h
            · exact h.mono subset_union_left
            · exact h.mono subset_union_right
          obtain ⟨k, hk⟩ := hne
          obtain ⟨hkb, hkCB⟩ := mem_inter.mp hk
          have hak : a k = some j := (mem_filter.mp hkb).2
          refine ⟨k, mem_sdiff.mpr ⟨hkCB, ?_⟩, hak⟩
          simp [dustOf, hak]
        choose f hf using hex
        refine Finset.card_le_card_of_injOn (fun j => if hj : j ∈ univ.filter hasB then f j hj else
          ⟨0, htot_pos⟩) ?_ ?_
        · intro j hj
          have hj' : j ∈ univ.filter hasB := Finset.mem_coe.mp hj
          dsimp only
          rw [dite_eq_left hj']
          exact Finset.mem_coe.mpr (hf j hj').1
        · intro j₁ hj₁ j₂ hj₂ heq
          have hj₁' : j₁ ∈ univ.filter hasB := Finset.mem_coe.mp hj₁
          have hj₂' : j₂ ∈ univ.filter hasB := Finset.mem_coe.mp hj₂
          dsimp only at heq
          rw [dite_eq_left hj₁', dite_eq_left hj₂'] at heq
          have h1 := (hf j₁ hj₁').2
          have h2 := (hf j₂ hj₂').2
          rw [heq] at h1
          exact Option.some.inj (h1.symm.trans h2)
      · rw [not_nonempty_iff_eq_empty.mp hne_f, card_empty]
        exact Nat.zero_le _
    have hsum_le : (dustOf a ∩ (idxC s ∪ idxB s)).card + ((idxC s ∪ idxB s) \ dustOf a).card =
        (idxC s ∪ idxB s).card := by
      rw [inter_comm, card_inter_add_card_sdiff]
    have := s.hcb
    omega
  ⟨⟨c', by omega⟩, ⟨a', by omega⟩, ⟨b', by omega⟩, hca_le, hcb_le⟩

theorem xiMergedH_stateConfig {N r : ℕ} (a0 b0 : Bool) (s : State2 N)
    (a : Fin s.total → Option (Fin r)) {x : Hap2 → ℝ} (hx : ∑ h, x h = 1) :
    xiMergedH x (fun k => (stateConfig a0 b0 s k).eval) a =
      stateH a0 b0 (xiMergeState s a) x := by
  unfold xiMergedH stateH xiMergeState
  rw [prod_stateConfig_subset]
  let hasA (j : Fin r) : Prop :=
    (recBlockOf a j ∩ idxC s).Nonempty ∨ (recBlockOf a j ∩ idxA s).Nonempty
  let hasB (j : Fin r) : Prop :=
    (recBlockOf a j ∩ idxC s).Nonempty ∨ (recBlockOf a j ∩ idxB s).Nonempty
  let sAB := univ.filter (fun j : Fin r => hasA j ∧ hasB j)
  let sA := univ.filter (fun j : Fin r => hasA j ∧ ¬ hasB j)
  let sB := univ.filter (fun j : Fin r => ¬ hasA j ∧ hasB j)
  let s0 := univ.filter (fun j : Fin r => ¬ hasA j ∧ ¬ hasB j)
  have hunion : (univ : Finset (Fin r)) = sAB ∪ (sA ∪ (sB ∪ s0)) := by
    ext j; simp only [mem_univ, mem_union, sAB, sA, sB, s0, mem_filter, true_and]; tauto
  have hd1 : Disjoint sAB (sA ∪ (sB ∪ s0)) := by
    rw [disjoint_left]; intro j h1 h2
    simp only [mem_union, sAB, sA, sB, s0, mem_filter, mem_univ, true_and] at h1 h2; tauto
  have hd2 : Disjoint sA (sB ∪ s0) := by
    rw [disjoint_left]; intro j h1 h2
    simp only [mem_union, sA, sB, s0, mem_filter, mem_univ, true_and] at h1 h2; tauto
  have hd3 : Disjoint sB s0 := by
    rw [disjoint_left]; intro j h1 h2
    simp only [sB, s0, mem_filter, mem_univ, true_and] at h1 h2; tauto
  have hprod :
      (∏ j : Fin r, linEval x (fun h => ∏ k ∈ recBlockOf a j, (stateConfig a0 b0 s k).eval h)) =
      (x (a0, b0)) ^ sAB.card * (margA x a0) ^ sA.card * (margB x b0) ^ sB.card := by
    conv_lhs => rw [hunion]
    rw [prod_union hd1, prod_union hd2, prod_union hd3]
    have hAB : (∏ j ∈ sAB, linEval x (fun h => ∏ k ∈ recBlockOf a j, (stateConfig a0 b0 s k).eval h)) =
        (x (a0, b0)) ^ sAB.card := by
      rw [← prod_const]
      refine prod_congr rfl fun j hj => ?_
      have h : hasA j ∧ hasB j := (mem_filter.mp hj).2
      rw [linEval_block_stateConfig a0 b0 s (recBlockOf a j) hx]
      change (if hasA j ∧ hasB j then x (a0, b0) else if hasA j then margA x a0
        else if hasB j then margB x b0 else 1) = x (a0, b0)
      simp only [h.1, h.2, and_self, ite_true]
    have hA' : (∏ j ∈ sA, linEval x (fun h => ∏ k ∈ recBlockOf a j, (stateConfig a0 b0 s k).eval h)) =
        (margA x a0) ^ sA.card := by
      rw [← prod_const]
      refine prod_congr rfl fun j hj => ?_
      have h : hasA j ∧ ¬ hasB j := (mem_filter.mp hj).2
      rw [linEval_block_stateConfig a0 b0 s (recBlockOf a j) hx]
      change (if hasA j ∧ hasB j then x (a0, b0) else if hasA j then margA x a0
        else if hasB j then margB x b0 else 1) = margA x a0
      simp only [h.1, h.2, and_false, ite_true, ite_false]
    have hB' : (∏ j ∈ sB, linEval x (fun h => ∏ k ∈ recBlockOf a j, (stateConfig a0 b0 s k).eval h)) =
        (margB x b0) ^ sB.card := by
      rw [← prod_const]
      refine prod_congr rfl fun j hj => ?_
      have h : ¬ hasA j ∧ hasB j := (mem_filter.mp hj).2
      rw [linEval_block_stateConfig a0 b0 s (recBlockOf a j) hx]
      change (if hasA j ∧ hasB j then x (a0, b0) else if hasA j then margA x a0
        else if hasB j then margB x b0 else 1) = margB x b0
      simp only [h.1, h.2, false_and, ite_true, ite_false]
    have h0' : (∏ j ∈ s0, linEval x (fun h => ∏ k ∈ recBlockOf a j, (stateConfig a0 b0 s k).eval h)) =
        1 := by
      refine prod_eq_one fun j hj => ?_
      have h : ¬ hasA j ∧ ¬ hasB j := (mem_filter.mp hj).2
      rw [linEval_block_stateConfig a0 b0 s (recBlockOf a j) hx]
      change (if hasA j ∧ hasB j then x (a0, b0) else if hasA j then margA x a0
        else if hasB j then margB x b0 else 1) = 1
      simp only [h.1, h.2, and_self, ite_false]
    rw [hAB, hA', hB', h0']
    ring
  rw [hprod]
  dsimp only
  simp only [pow_add]
  ring

def jumpRow {S : Type*} [DecidableEq S] (s t : S) (r : ℝ) (s' : S) : ℝ :=
  r * ((if s' = t then (1 : ℝ) else 0) - (if s' = s then (1 : ℝ) else 0))

theorem jumpRow_offDiag_nonneg {S : Type*} [DecidableEq S] {s t s' : S} {r : ℝ}
    (hr : 0 ≤ r) (hne : s ≠ s') :
    0 ≤ jumpRow s t r s' := by
  unfold jumpRow
  rw [ite_eq_right hne.symm, sub_zero]
  split_ifs <;> positivity

theorem sum_jumpRow {S : Type*} [Fintype S] [DecidableEq S] (s t : S) (r : ℝ) :
    ∑ s' : S, jumpRow s t r s' = 0 := by
  unfold jumpRow
  simp_rw [mul_sub, sum_sub_distrib, mul_ite, mul_one, mul_zero, sum_ite_eq']
  simp

theorem sum_jumpRow_mul {S : Type*} [Fintype S] [DecidableEq S] (s t : S) (r : ℝ) (f : S → ℝ) :
    ∑ s' : S, jumpRow s t r s' * f s' = r * (f t - f s) := by
  unfold jumpRow
  have h1 : ∀ s' : S,
      r * ((if s' = t then (1 : ℝ) else 0) - (if s' = s then (1 : ℝ) else 0)) * f s' =
      (if s' = t then r * f s' else 0) - (if s' = s then r * f s' else 0) := by
    intro s'; split_ifs <;> ring
  simp_rw [h1, sum_sub_distrib, sum_ite_eq']
  simp only [mem_univ, ite_true]
  ring

/-- Source: birkner_blath_eldon2013, sec. 2. -/
def lambdaARGMatrix (N : ℕ) (Λ : Measure ℝ) (ρ : ℝ) : Matrix (State2 N) (State2 N) ℝ :=
  fun s s' =>
    (∑ S ∈ univ.filter (fun S : Finset (Fin s.total) => 2 ≤ S.card),
      jumpRow s (mergeState s S) (lambdaRate Λ s.total S.card) s') +
    (if hc : 0 < s.c.val then
      jumpRow s (splitState s hc) ((s.c.val : ℝ) * ρ) s'
    else 0)

theorem lambdaARGMatrix_offDiag_nonneg (N : ℕ) (Λ : Measure ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (s s' : State2 N) (hne : s ≠ s') :
    0 ≤ lambdaARGMatrix N Λ ρ s s' := by
  unfold lambdaARGMatrix
  refine add_nonneg ?_ ?_
  · exact sum_nonneg fun S _ => jumpRow_offDiag_nonneg (lambdaRate_nonneg _ _) hne
  · split_ifs with hc
    · exact jumpRow_offDiag_nonneg (mul_nonneg (Nat.cast_nonneg _) hρ) hne
    · exact le_rfl

theorem lambdaARGMatrix_row_sum (N : ℕ) (Λ : Measure ℝ) (ρ : ℝ) (s : State2 N) :
    ∑ s' : State2 N, lambdaARGMatrix N Λ ρ s s' = 0 := by
  unfold lambdaARGMatrix
  rw [sum_add_distrib, Finset.sum_comm]
  have h1 : (∑ S ∈ univ.filter (fun S : Finset (Fin s.total) => 2 ≤ S.card),
      ∑ s' : State2 N, jumpRow s (mergeState s S) (lambdaRate Λ s.total S.card) s') = 0 :=
    sum_eq_zero fun S _ => sum_jumpRow _ _ _
  have h2 : (∑ s' : State2 N, if hc : 0 < s.c.val then
      jumpRow s (splitState s hc) ((s.c.val : ℝ) * ρ) s' else 0) = 0 := by
    by_cases hc : 0 < s.c.val
    · simp only [dite_eq_left hc]; exact sum_jumpRow _ _ _
    · simp [hc]
  rw [h1, h2, add_zero]

/-- Source: birkner_blath_eldon2013, sec. 2. -/
def lambdaARGChain (N : ℕ) (Λ : Measure ℝ) (ρ : ℝ) (hρ : 0 ≤ ρ) : RateChain (State2 N) where
  Q := lambdaARGMatrix N Λ ρ
  off_diag_nonneg := lambdaARGMatrix_offDiag_nonneg N Λ hρ
  row_sum := lambdaARGMatrix_row_sum N Λ ρ

/-- Source: birkner_blath_eldon2013, sec. 2. -/
def xiARGMatrix {r : ℕ} (N : ℕ) (Ξ : Measure (Fin r → ℝ)) (ρ : ℝ) :
    Matrix (State2 N) (State2 N) ℝ :=
  fun s s' =>
    (Ξ {0}).toReal * (∑ S ∈ univ.filter (fun S : Finset (Fin s.total) => S.card = 2),
      jumpRow s (mergeState s S) 1 s') +
    (∑ a ∈ univ.filter (fun a : Fin s.total → Option (Fin r) => isMerging a),
      jumpRow s (xiMergeState s a) (xiAssignRate Ξ a) s') +
    (if hc : 0 < s.c.val then
      jumpRow s (splitState s hc) ((s.c.val : ℝ) * ρ) s'
    else 0)

theorem xiARGMatrix_offDiag_nonneg {r : ℕ} (N : ℕ) (Ξ : Measure (Fin r → ℝ)) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (s s' : State2 N) (hne : s ≠ s') :
    0 ≤ xiARGMatrix N Ξ ρ s s' := by
  unfold xiARGMatrix
  refine add_nonneg (add_nonneg ?_ ?_) ?_
  · refine mul_nonneg ENNReal.toReal_nonneg ?_
    exact sum_nonneg fun S _ => jumpRow_offDiag_nonneg zero_le_one hne
  · exact sum_nonneg fun a ha =>
      jumpRow_offDiag_nonneg (xiAssignRate_nonneg Ξ (mem_filter.mp ha).2) hne
  · split_ifs with hc
    · exact jumpRow_offDiag_nonneg (mul_nonneg (Nat.cast_nonneg _) hρ) hne
    · exact le_rfl

theorem xiARGMatrix_row_sum {r : ℕ} (N : ℕ) (Ξ : Measure (Fin r → ℝ)) (ρ : ℝ) (s : State2 N) :
    ∑ s' : State2 N, xiARGMatrix N Ξ ρ s s' = 0 := by
  unfold xiARGMatrix
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum]
  have h1 : (∑ s' : State2 N, ∑ S ∈ univ.filter (fun S : Finset (Fin s.total) => S.card = 2),
      jumpRow s (mergeState s S) 1 s') = 0 := by
    rw [Finset.sum_comm]
    exact sum_eq_zero fun S _ => sum_jumpRow _ _ _
  have h2 : (∑ s' : State2 N,
      ∑ a ∈ univ.filter (fun a : Fin s.total → Option (Fin r) => isMerging a),
        jumpRow s (xiMergeState s a) (xiAssignRate Ξ a) s') = 0 := by
    rw [Finset.sum_comm]
    exact sum_eq_zero fun a _ => sum_jumpRow _ _ _
  have h3 : (∑ s' : State2 N, if hc : 0 < s.c.val then
      jumpRow s (splitState s hc) ((s.c.val : ℝ) * ρ) s' else 0) = 0 := by
    by_cases hc : 0 < s.c.val
    · simp only [dite_eq_left hc]; exact sum_jumpRow _ _ _
    · simp [hc]
  rw [h1, h2, h3]
  ring

/-- Source: birkner_blath_eldon2013, sec. 2. -/
def xiARGChain {r : ℕ} (N : ℕ) (Ξ : Measure (Fin r → ℝ)) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    RateChain (State2 N) where
  Q := xiARGMatrix N Ξ ρ
  off_diag_nonneg := xiARGMatrix_offDiag_nonneg N Ξ hρ
  row_sum := xiARGMatrix_row_sum N Ξ ρ

theorem lambdaARGMatrix_duality (N : ℕ) (Λ : Measure ℝ) [IsFiniteMeasure Λ] (ρ : ℝ)
    (a0 b0 : Bool) (s : State2 N) {x : Hap2 → ℝ} (hx : ∑ h, x h = 1) :
    forwardLambdaARGGen Λ ρ (statePoly a0 b0 s) x =
      (lambdaARGMatrix N Λ ρ *ᵥ fun s' => stateH a0 b0 s' x) s := by
  unfold statePoly
  rw [lambdaARG_generator_duality Λ ρ (stateConfig a0 b0 s) hx]
  unfold backwardLambdaARGGen
  have hrec : (∑ k : Fin s.total, ρ * recombTerm x (stateConfig a0 b0 s k) *
        ∏ i ∈ univ.erase k, linEval x ((stateConfig a0 b0 s i).eval)) =
      if hc : 0 < s.c.val then
        (s.c.val : ℝ) * ρ * (stateH a0 b0 (splitState s hc) x - stateH a0 b0 s x)
      else 0 := by
    rw [← recombOp_configPoly ρ (stateConfig a0 b0 s) hx]
    exact recombOp_statePoly ρ a0 b0 s hx
  rw [hrec]
  have hcfg : configH x (stateConfig a0 b0 s) = stateH a0 b0 s x := by
    rw [← eval_configPoly]; exact eval_statePoly a0 b0 s x
  simp_rw [hcfg, mergedH_stateConfig a0 b0 s _ hx]
  simp only [Matrix.mulVec, dotProduct, lambdaARGMatrix, add_mul, sum_add_distrib]
  congr 1
  · simp_rw [sum_mul]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun S _ => ?_
    rw [sum_jumpRow_mul]
  · by_cases hc : 0 < s.c.val
    · simp only [dite_eq_left hc]
      rw [sum_jumpRow_mul]
    · simp [hc]

theorem xiARGMatrix_duality {r : ℕ} (N : ℕ) (Ξ : Measure (Fin r → ℝ)) [IsFiniteMeasure Ξ] (ρ : ℝ)
    (a0 b0 : Bool) (s : State2 N) {x : Hap2 → ℝ} (hx : ∑ h, x h = 1) :
    forwardXiARGGen Ξ ρ (statePoly a0 b0 s) x =
      (xiARGMatrix N Ξ ρ *ᵥ fun s' => stateH a0 b0 s' x) s := by
  unfold statePoly
  rw [xiARG_generator_duality Ξ ρ (stateConfig a0 b0 s) hx]
  unfold backwardXiARGGen
  have hrec : (∑ k : Fin s.total, ρ * recombTerm x (stateConfig a0 b0 s k) *
        ∏ i ∈ univ.erase k, linEval x ((stateConfig a0 b0 s i).eval)) =
      if hc : 0 < s.c.val then
        (s.c.val : ℝ) * ρ * (stateH a0 b0 (splitState s hc) x - stateH a0 b0 s x)
      else 0 := by
    rw [← recombOp_configPoly ρ (stateConfig a0 b0 s) hx]
    exact recombOp_statePoly ρ a0 b0 s hx
  rw [hrec]
  have hcfg : configH x (stateConfig a0 b0 s) = stateH a0 b0 s x := by
    rw [← eval_configPoly]; exact eval_statePoly a0 b0 s x
  simp_rw [hcfg, mergedH_stateConfig a0 b0 s _ hx, xiMergedH_stateConfig a0 b0 s _ hx]
  simp only [Matrix.mulVec, dotProduct, xiARGMatrix, add_mul, sum_add_distrib]
  congr 1
  · congr 1
    · simp_rw [mul_assoc, ← mul_sum, sum_mul]
      rw [Finset.sum_comm]
      congr 1
      refine sum_congr rfl fun S _ => ?_
      rw [sum_jumpRow_mul, one_mul]
    · simp_rw [sum_mul]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_jumpRow_mul]
  · by_cases hc : 0 < s.c.val
    · simp only [dite_eq_left hc]
      rw [sum_jumpRow_mul]
    · simp [hc]

private lemma poly_eq_zero_of_eval_Ioo {a b : ℝ} (hab : a < b) (p : Polynomial ℝ)
    (hp : ∀ t ∈ Set.Ioo a b, p.eval t = 0) : p = 0 := by
  by_contra hne
  have hsub : Set.Ioo a b ⊆ (p.roots.toFinset : Set ℝ) := by
    intro t ht
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne]
    exact hp t ht
  exact Set.Ioo_infinite hab (Set.Finite.subset (Finset.finite_toSet _) hsub)

def stateFun (N : ℕ) (a0 b0 : Bool) (s : State2 N) : Simplex2 → ℝ :=
  fun x => stateH a0 b0 s x.1

private def boxPoint (a0 b0 : Bool) (u v w : ℝ) : Hap2 → ℝ :=
  fun h =>
    if h.1 = a0 ∧ h.2 = b0 then u
    else if h.1 = a0 then v - u
    else if h.2 = b0 then w - u
    else 1 - v - w + u

private theorem boxPoint_isSimplex (a0 b0 : Bool) {u v w : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) (1 / 4)) (hv : v ∈ Set.Ioo (1 / 4 : ℝ) (1 / 2))
    (hw : w ∈ Set.Ioo (1 / 4 : ℝ) (1 / 2)) :
    isSimplex (boxPoint a0 b0 u v w) := by
  refine ⟨fun h => ?_, ?_⟩
  · unfold boxPoint
    split_ifs <;> linarith [hu.1, hu.2, hv.1, hv.2, hw.1, hw.2]
  · unfold boxPoint
    rw [Fintype.sum_prod_type]
    cases a0 <;> cases b0 <;> simp

private theorem stateH_boxPoint {N : ℕ} (a0 b0 : Bool) (s : State2 N) (u v w : ℝ) :
    stateH a0 b0 s (boxPoint a0 b0 u v w) = u ^ s.c.val * v ^ s.a.val * w ^ s.b.val := by
  unfold stateH margA margB boxPoint
  cases a0 <;> cases b0 <;> simp

theorem stateFun_linearIndependent (N : ℕ) (a0 b0 : Bool) :
    LinearIndependent ℝ (stateFun N a0 b0) := by
  rw [Fintype.linearIndependent_iff]
  intro coeff hsum
  have hbox : ∀ u ∈ Set.Ioo (0 : ℝ) (1 / 4), ∀ v ∈ Set.Ioo (1 / 4 : ℝ) (1 / 2),
      ∀ w ∈ Set.Ioo (1 / 4 : ℝ) (1 / 2),
      ∑ s : State2 N, coeff s * (u ^ s.c.val * v ^ s.a.val * w ^ s.b.val) = 0 := by
    intro u hu v hv w hw
    have hpt := congrFun hsum ⟨boxPoint a0 b0 u v w, boxPoint_isSimplex a0 b0 hu hv hw⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      stateFun, stateH_boxPoint] at hpt
    exact hpt
  have hstep1 : ∀ (c0 : Fin (N + 1)), ∀ v ∈ Set.Ioo (1 / 4 : ℝ) (1 / 2),
      ∀ w ∈ Set.Ioo (1 / 4 : ℝ) (1 / 2),
      ∑ s ∈ univ.filter (fun s : State2 N => s.c = c0),
        coeff s * v ^ s.a.val * w ^ s.b.val = 0 := by
    intro c0 v hv w hw
    let p : Polynomial ℝ :=
      ∑ s : State2 N, Polynomial.C (coeff s * v ^ s.a.val * w ^ s.b.val) * Polynomial.X ^ s.c.val
    have hp0 : p = 0 := by
      refine poly_eq_zero_of_eval_Ioo (a := 0) (b := 1 / 4) (by norm_num) p fun u hu => ?_
      simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      have h := hbox u hu v hv w hw
      refine (sum_congr rfl fun s _ => ?_).trans h
      ring
    have hcoeff := congrArg (fun q : Polynomial ℝ => q.coeff c0.val) hp0
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_zero, mul_ite, mul_one, mul_zero] at hcoeff
    rw [← sum_filter] at hcoeff
    refine (sum_congr ?_ fun _ _ => rfl).trans hcoeff
    ext s
    simp only [mem_filter, mem_univ, true_and, Fin.ext_iff, eq_comm]
  have hstep2 : ∀ (c0 a0' : Fin (N + 1)), ∀ w ∈ Set.Ioo (1 / 4 : ℝ) (1 / 2),
      ∑ s ∈ univ.filter (fun s : State2 N => s.c = c0 ∧ s.a = a0'),
        coeff s * w ^ s.b.val = 0 := by
    intro c0 a0' w hw
    let p : Polynomial ℝ :=
      ∑ s ∈ univ.filter (fun s : State2 N => s.c = c0),
        Polynomial.C (coeff s * w ^ s.b.val) * Polynomial.X ^ s.a.val
    have hp0 : p = 0 := by
      refine poly_eq_zero_of_eval_Ioo (a := 1 / 4) (b := 1 / 2) (by norm_num) p fun v hv => ?_
      simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      have h := hstep1 c0 v hv w hw
      refine (sum_congr rfl fun s _ => ?_).trans h
      ring
    have hcoeff := congrArg (fun q : Polynomial ℝ => q.coeff a0'.val) hp0
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_zero, mul_ite, mul_one, mul_zero] at hcoeff
    rw [← sum_filter] at hcoeff
    refine (sum_congr ?_ fun _ _ => rfl).trans hcoeff
    ext s
    simp only [mem_filter, mem_univ, true_and, Fin.ext_iff, eq_comm]
  intro s0
  let p : Polynomial ℝ :=
    ∑ s ∈ univ.filter (fun s : State2 N => s.c = s0.c ∧ s.a = s0.a),
      Polynomial.C (coeff s) * Polynomial.X ^ s.b.val
  have hp0 : p = 0 := by
    refine poly_eq_zero_of_eval_Ioo (a := 1 / 4) (b := 1 / 2) (by norm_num) p fun w hw => ?_
    simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    exact hstep2 s0.c s0.a w hw
  have hcoeff := congrArg (fun q : Polynomial ℝ => q.coeff s0.b.val) hp0
  simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_zero, mul_ite, mul_one, mul_zero] at hcoeff
  rw [Finset.sum_eq_single s0] at hcoeff
  · simpa using hcoeff
  · intro s hs hne
    simp only [mem_filter, mem_univ, true_and] at hs
    have hbn : s0.b.val ≠ s.b.val := by
      intro hb
      apply hne
      cases s; cases s0
      simp only at hs hb
      obtain ⟨rfl, rfl⟩ := hs
      have : _ = _ := Fin.ext hb.symm
      subst this
      rfl
    simp [hbn]
  · intro habs
    exact absurd (mem_filter.mpr ⟨mem_univ s0, rfl, rfl⟩) habs

def MomentSpan (N : ℕ) (a0 b0 : Bool) : Submodule ℝ (Simplex2 → ℝ) :=
  Submodule.span ℝ (Set.range (stateFun N a0 b0))

def stateBasis (N : ℕ) (a0 b0 : Bool) : Module.Basis (State2 N) ℝ (MomentSpan N a0 b0) :=
  Module.Basis.span (stateFun_linearIndependent N a0 b0)

def forwardPolyEnd {N : ℕ} (a0 b0 : Bool) (Q : Matrix (State2 N) (State2 N) ℝ) :
    Module.End ℝ (MomentSpan N a0 b0) :=
  (stateBasis N a0 b0).constr ℝ fun s => ∑ s' : State2 N, Q s s' • stateBasis N a0 b0 s'

def evalMomentCoord {N : ℕ} (a0 b0 : Bool) (x : Hap2 → ℝ) (v : State2 N → ℝ) : ℝ :=
  dotProduct v (fun s' => stateH a0 b0 s' x)

private theorem stateBasis_val {N : ℕ} (a0 b0 : Bool) (s : State2 N) (x : Simplex2) :
    (stateBasis N a0 b0 s).val x = stateH a0 b0 s x.1 := by
  have h : ((Module.Basis.span (stateFun_linearIndependent N a0 b0) s :
      Submodule.span ℝ (Set.range (stateFun N a0 b0))) : Simplex2 → ℝ) = stateFun N a0 b0 s :=
    congrArg Subtype.val (Module.Basis.span_apply (stateFun_linearIndependent N a0 b0) s)
  exact congrFun h x

theorem forwardPolyEnd_basis {N : ℕ} (a0 b0 : Bool) (Q : Matrix (State2 N) (State2 N) ℝ)
    (s : State2 N) (x : Simplex2) :
    (forwardPolyEnd a0 b0 Q (stateBasis N a0 b0 s)).val x =
      (Q *ᵥ fun s' => stateH a0 b0 s' x.1) s := by
  unfold forwardPolyEnd
  rw [Module.Basis.constr_basis]
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Matrix.mulVec, dotProduct]
  exact sum_congr rfl fun s' _ => by rw [stateBasis_val]

theorem forwardPolyEnd_pow_basis {N : ℕ} (a0 b0 : Bool) (Q : Matrix (State2 N) (State2 N) ℝ)
    (k : ℕ) (s : State2 N) (x : Simplex2) :
    ((forwardPolyEnd a0 b0 Q ^ k) (stateBasis N a0 b0 s)).val x =
      ((Q ^ k) *ᵥ fun s' => stateH a0 b0 s' x.1) s := by
  induction k generalizing s with
  | zero =>
    simp [stateBasis_val]
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply]
    have hstep : forwardPolyEnd a0 b0 Q (stateBasis N a0 b0 s) =
        ∑ s' : State2 N, Q s s' • stateBasis N a0 b0 s' := by
      unfold forwardPolyEnd
      exact Module.Basis.constr_basis (stateBasis N a0 b0) ℝ _ s
    rw [hstep, map_sum]
    simp only [map_smul, Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    simp_rw [ih]
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    rfl

theorem forwardPolyEnd_matrix_eq_transpose {N : ℕ} (a0 b0 : Bool)
    (Q : Matrix (State2 N) (State2 N) ℝ) :
    LinearMap.toMatrix (stateBasis N a0 b0) (stateBasis N a0 b0) (forwardPolyEnd a0 b0 Q) = Qᵀ := by
  ext s' s
  rw [LinearMap.toMatrix_apply, forwardPolyEnd, Module.Basis.constr_basis, map_sum]
  simp only [map_smul, Module.Basis.repr_self, Finsupp.finsetSum_apply, Finsupp.smul_apply,
    smul_eq_mul, Finsupp.single_apply, mul_ite, mul_one, mul_zero, Matrix.transpose_apply]
  rw [Finset.sum_ite_eq']
  simp

/-- Source: birkner_blath_eldon2013, sec. 2. -/
theorem lambdaARG_iterated_duality (N : ℕ) (Λ : Measure ℝ) [IsFiniteMeasure Λ] (ρ : ℝ)
    (a0 b0 : Bool) (k : ℕ) (s : State2 N) (x : Simplex2) :
    (forwardPolyEnd a0 b0 (lambdaARGMatrix N Λ ρ) (stateBasis N a0 b0 s)).val x =
        forwardLambdaARGGen Λ ρ (statePoly a0 b0 s) x.1 ∧
      ((forwardPolyEnd a0 b0 (lambdaARGMatrix N Λ ρ) ^ k) (stateBasis N a0 b0 s)).val x =
        (((lambdaARGMatrix N Λ ρ) ^ k) *ᵥ fun s' => stateH a0 b0 s' x.1) s :=
  ⟨by rw [forwardPolyEnd_basis, lambdaARGMatrix_duality N Λ ρ a0 b0 s x.2.2],
    forwardPolyEnd_pow_basis a0 b0 (lambdaARGMatrix N Λ ρ) k s x⟩

/-- Source: birkner_blath_eldon2013, sec. 2. -/
theorem xiARG_iterated_duality {r : ℕ} (N : ℕ) (Ξ : Measure (Fin r → ℝ)) [IsFiniteMeasure Ξ]
    (ρ : ℝ) (a0 b0 : Bool) (k : ℕ) (s : State2 N) (x : Simplex2) :
    (forwardPolyEnd a0 b0 (xiARGMatrix N Ξ ρ) (stateBasis N a0 b0 s)).val x =
        forwardXiARGGen Ξ ρ (statePoly a0 b0 s) x.1 ∧
      ((forwardPolyEnd a0 b0 (xiARGMatrix N Ξ ρ) ^ k) (stateBasis N a0 b0 s)).val x =
        (((xiARGMatrix N Ξ ρ) ^ k) *ᵥ fun s' => stateH a0 b0 s' x.1) s :=
  ⟨by rw [forwardPolyEnd_basis, xiARGMatrix_duality N Ξ ρ a0 b0 s x.2.2],
    forwardPolyEnd_pow_basis a0 b0 (xiARGMatrix N Ξ ρ) k s x⟩

theorem matrix_exp_semigroup_duality {N : ℕ} (a0 b0 : Bool)
    (Q : Matrix (State2 N) (State2 N) ℝ) (t : ℝ) (s : State2 N) (x : Hap2 → ℝ) :
    evalMomentCoord a0 b0 x (NormedSpace.exp (t • Qᵀ) *ᵥ Pi.single s 1) =
      (NormedSpace.exp (t • Q) *ᵥ fun s' => stateH a0 b0 s' x) s := by
  unfold evalMomentCoord
  rw [← Matrix.transpose_smul, Matrix.exp_transpose]
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Pi.single_apply, mul_ite, mul_one,
    mul_zero, sum_ite_eq', mem_univ, ite_true]

theorem matrix_exp_hasSum_forwardPow {N : ℕ} (a0 b0 : Bool)
    (Q : Matrix (State2 N) (State2 N) ℝ) (t : ℝ) (s : State2 N) (x : Simplex2) :
    HasSum
      (fun k : ℕ =>
        (t ^ k / (k.factorial : ℝ)) *
          ((forwardPolyEnd a0 b0 Q ^ k) (stateBasis N a0 b0 s)).val x)
      ((NormedSpace.exp (t • Q) *ᵥ fun s' => stateH a0 b0 s' x.1) s) := by
  open scoped Matrix.Norms.Operator in
  have hexp := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • Q)
  have hrow : ∀ s' : State2 N,
      HasSum (fun k : ℕ => (t ^ k / (k.factorial : ℝ)) * ((Q ^ k) s s' * stateH a0 b0 s' x.1))
        ((NormedSpace.exp (t • Q)) s s' * stateH a0 b0 s' x.1) := by
    intro s'
    have he := ((LinearMap.toContinuousLinearMap
      (Matrix.entryLinearMap ℝ ℝ s s')).hasSum hexp).mul_right (stateH a0 b0 s' x.1)
    refine he.congr_fun fun k => ?_
    simp only [LinearMap.coe_toContinuousLinearMap', Matrix.entryLinearMap_apply, smul_pow,
      Matrix.smul_apply, smul_eq_mul]
    ring
  have hsum := hasSum_sum (s := univ) fun s' _ => hrow s'
  refine hsum.congr_fun fun k => ?_
  rw [forwardPolyEnd_pow_basis, Matrix.mulVec, dotProduct, mul_sum]

/-- Source: birkner_blath_eldon2013, sec. 2. -/
theorem lambdaARG_semigroup_duality (N : ℕ) (Λ : Measure ℝ) [IsFiniteMeasure Λ]
    (ρ : ℝ) (hρ : 0 ≤ ρ) (a0 b0 : Bool) (t : ℝ) (s : State2 N) (x : Simplex2) :
    let L := LinearMap.toMatrix (stateBasis N a0 b0) (stateBasis N a0 b0)
      (forwardPolyEnd a0 b0 (lambdaARGMatrix N Λ ρ))
    evalMomentCoord a0 b0 x.1 (NormedSpace.exp (t • L) *ᵥ Pi.single s 1) =
      ((lambdaARGChain N Λ ρ hρ).semigroup t *ᵥ fun s' => stateH a0 b0 s' x.1) s := by
  dsimp only
  rw [forwardPolyEnd_matrix_eq_transpose]
  exact matrix_exp_semigroup_duality a0 b0 (lambdaARGMatrix N Λ ρ) t s x.1

/-- Source: birkner_blath_eldon2013, sec. 2. -/
theorem xiARG_semigroup_duality {r : ℕ} (N : ℕ) (Ξ : Measure (Fin r → ℝ)) [IsFiniteMeasure Ξ]
    (ρ : ℝ) (hρ : 0 ≤ ρ) (a0 b0 : Bool) (t : ℝ) (s : State2 N) (x : Simplex2) :
    let L := LinearMap.toMatrix (stateBasis N a0 b0) (stateBasis N a0 b0)
      (forwardPolyEnd a0 b0 (xiARGMatrix N Ξ ρ))
    evalMomentCoord a0 b0 x.1 (NormedSpace.exp (t • L) *ᵥ Pi.single s 1) =
      ((xiARGChain N Ξ ρ hρ).semigroup t *ᵥ fun s' => stateH a0 b0 s' x.1) s := by
  dsimp only
  rw [forwardPolyEnd_matrix_eq_transpose]
  exact matrix_exp_semigroup_duality a0 b0 (xiARGMatrix N Ξ ρ) t s x.1

/-- Source: birkner_blath_eldon2013, sec. 2. -/
theorem witness_dirac_p_lambdaARG {p ρ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hρ : 0 < ρ) :
    IsFiniteMeasure (Measure.dirac p) ∧
      lambdaRate (Measure.dirac p) 3 3 = p ∧
      0 < lambdaRate (Measure.dirac p) 3 3 ∧
      lambdaRate (Measure.dirac p) 3 3 ≠ lambdaRate (Measure.dirac 0) 3 3 ∧
      (∀ {n : ℕ} (η : Fin n → Lineage2) {x : Hap2 → ℝ}, ∑ h, x h = 1 →
        forwardLambdaARGGen (Measure.dirac p) ρ (configPoly η) x =
          backwardLambdaARGGen (Measure.dirac p) ρ η x) ∧
      (let s0 : State2 1 := ⟨⟨1, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩, by decide, by decide⟩
       let s1 : State2 1 := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨1, by omega⟩, by decide, by decide⟩
       lambdaARGMatrix 1 (Measure.dirac p) ρ s0 s1 = ρ ∧
         0 < lambdaARGMatrix 1 (Measure.dirac p) ρ s0 s1) := by
  have hmem : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0.le, hp1.le⟩
  have hrate : lambdaRate (Measure.dirac p) 3 3 = p := by
    unfold lambdaRate
    rw [setIntegral_dirac]
    simp [hmem]
  have hking : lambdaRate (Measure.dirac 0) 3 3 = 0 :=
    lambdaRate_dirac_zero_of_three_le 3 (by omega)
  refine ⟨inferInstance, hrate, hrate.symm ▸ hp0, ?_, ?_, ?_⟩
  · rw [hrate, hking]; exact ne_of_gt hp0
  · intro n η x hx
    exact lambdaARG_generator_duality (Measure.dirac p) ρ η hx
  · dsimp only
    set s0 : State2 1 := ⟨⟨1, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩, by decide, by decide⟩
    set s1 : State2 1 := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨1, by omega⟩, by decide, by decide⟩
    have hfilt : (univ.filter (fun S : Finset (Fin s0.total) => 2 ≤ S.card)) = ∅ := by
      ext S
      simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_le]
      have hcard : S.card ≤ s0.total := (card_le_univ S).trans_eq (Fintype.card_fin _)
      have htot : s0.total = 1 := rfl
      omega
    have hsplit : splitState s0 (by decide : 0 < s0.c.val) = s1 := rfl
    have hne : s1 ≠ s0 := by intro h; exact absurd (congrArg (fun s => s.c.val) h) (by decide)
    have hmat : lambdaARGMatrix 1 (Measure.dirac p) ρ s0 s1 = ρ := by
      unfold lambdaARGMatrix
      rw [hfilt, sum_empty, zero_add, dite_eq_left (by decide : 0 < s0.c.val), hsplit]
      unfold jumpRow
      rw [ite_eq_left rfl, ite_eq_right hne]
      simp [s0]
    exact ⟨hmat, hmat.symm ▸ hρ⟩

/-- Source: birkner_blath_eldon2013, sec. 2; bolthausen_sznitman1998, Prop. 1.3. -/
theorem witness_bolthausen_sznitman_lambdaARG {ρ : ℝ} (hρ : 0 < ρ) :
    let Λ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    IsFiniteMeasure Λ ∧
      0 < Λ (Set.Ioc (0 : ℝ) 1) ∧
      lambdaRate Λ 3 3 = 1 / 2 ∧
      0 < lambdaRate Λ 3 3 ∧
      lambdaRate Λ 3 3 ≠ lambdaRate (Measure.dirac 0) 3 3 ∧
      0 < ρ ∧
      (∀ {n : ℕ} (η : Fin n → Lineage2) {x : Hap2 → ℝ}, ∑ h, x h = 1 →
        forwardLambdaARGGen Λ ρ (configPoly η) x = backwardLambdaARGGen Λ ρ η x) := by
  dsimp only
  set Λ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hfin : IsFiniteMeasure Λ := by
    refine ⟨?_⟩
    simp [Λ, Real.volume_Icc]
  have hpos_meas : 0 < Λ (Set.Ioc (0 : ℝ) 1) := by
    rw [Measure.restrict_apply measurableSet_Ioc, Set.inter_eq_left.mpr Set.Ioc_subset_Icc_self,
      Real.volume_Ioc]
    norm_num
  have hrate : lambdaRate Λ 3 3 = 1 / 2 := by
    rw [lambdaRate_lebesgue (by omega) (by omega)]
    norm_num [Nat.factorial]
  have hking : lambdaRate (Measure.dirac 0) 3 3 = 0 :=
    lambdaRate_dirac_zero_of_three_le 3 (by omega)
  refine ⟨hfin, hpos_meas, hrate, by linarith, ?_, hρ, ?_⟩
  · rw [hrate, hking]; norm_num
  · intro n η x hx
    exact @lambdaARG_generator_duality Λ hfin ρ n η x hx

/-- Source: birkner_blath_eldon2013, sec. 2. -/
theorem witness_simultaneous_two_two_xiARG {p₁ p₂ ρ : ℝ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hsum : p₁ + p₂ ≤ 1) (hρ : 0 < ρ) :
    let u : Fin 2 → ℝ := ![p₁, p₂]
    let a : Fin 4 → Option (Fin 2) := ![some 0, some 0, some 1, some 1]
    u ∈ PaintboxSimplexPos 2 ∧
      isMerging a ∧
      xiAssignRate (Measure.dirac u) a = p₁ ^ 2 * p₂ ^ 2 / (p₁ ^ 2 + p₂ ^ 2) ∧
      0 < xiAssignRate (Measure.dirac u) a ∧
      0 < ρ ∧
      (∀ {n : ℕ} (η : Fin n → Lineage2) {x : Hap2 → ℝ}, ∑ h, x h = 1 →
        forwardXiARGGen (Measure.dirac u) ρ (configPoly η) x =
          backwardXiARGGen (Measure.dirac u) ρ η x) := by
  dsimp only
  set u : Fin 2 → ℝ := ![p₁, p₂]
  set a : Fin 4 → Option (Fin 2) := ![some 0, some 0, some 1, some 1]
  have hcm : collisionMass u = p₁ ^ 2 + p₂ ^ 2 := by
    simp [collisionMass, u, Fin.sum_univ_two]
  have hu : u ∈ PaintboxSimplexPos 2 := by
    refine ⟨fun j => ?_, ?_, ?_⟩
    · fin_cases j <;> simp [u, hp₁.le, hp₂.le]
    · simpa [u, Fin.sum_univ_two] using hsum
    · rw [hcm]; positivity
  have ha : isMerging a := by
    refine ⟨0, ?_⟩
    have h0 : (0 : Fin 4) ∈ recBlockOf a 0 := by simp [recBlockOf, a]
    have h1 : (1 : Fin 4) ∈ recBlockOf a 0 := by simp [recBlockOf, a]
    have hsub : ({0, 1} : Finset (Fin 4)) ⊆ recBlockOf a 0 := by
      intro k hk
      simp only [mem_insert, mem_singleton] at hk
      rcases hk with rfl | rfl <;> assumption
    exact (by decide : 2 ≤ ({0, 1} : Finset (Fin 4)).card).trans (card_le_card hsub)
  have hrate : xiAssignRate (Measure.dirac u) a = p₁ ^ 2 * p₂ ^ 2 / (p₁ ^ 2 + p₂ ^ 2) := by
    unfold xiAssignRate
    classical
    rw [setIntegral_dirac, ite_eq_left hu]
    simp only [Fin.prod_univ_four, a, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      paintboxWeight, u, hcm]
    ring
  refine ⟨hu, ha, hrate, ?_, hρ, ?_⟩
  · rw [hrate]; positivity
  · intro n η x hx
    exact xiARG_generator_duality (Measure.dirac u) ρ η hx

end Rhone.Coalescent

end
