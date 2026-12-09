/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.TwoLocus.LinkedFixationGenerator
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Order.Interval.Set.Infinite

/-! # Degree growth for a fixed selected two-locus generator -/

@[expose] public section

namespace Rhone.Diffusion

open Finset MvPolynomial Set

noncomputable def twoLocusLDCoefficientOperator (θA θB ρ σ pA : ℝ)
    (f : Polynomial ℝ) : Polynomial ℝ :=
  let X := (Polynomial.X : Polynomial ℝ)
  let C := (Polynomial.C : ℝ →+* Polynomial ℝ)
  X * f.derivative.derivative - X ^ 2 * f.derivative.derivative +
    C (θA * pA + 2) * f.derivative + C (σ - θA - 4) * (X * f.derivative) -
    C σ * (X ^ 2 * f.derivative) + C (σ - (2 + ρ + θA + θB)) * f -
    C (2 * σ) * (X * f)

theorem eval_twoLocusLDCoefficientOperator (θA θB ρ σ pA y : ℝ) (f : Polynomial ℝ) :
    (twoLocusLDCoefficientOperator θA θB ρ σ pA f).eval y =
      y * (1 - y) * f.derivative.derivative.eval y +
        (θA * (pA - y) + σ * (y * (1 - y)) + 2 * (1 - 2 * y)) * f.derivative.eval y +
        (σ * (1 - 2 * y) - (2 + ρ + θA + θB)) * f.eval y := by
  simp [twoLocusLDCoefficientOperator]
  ring

theorem twoLocusLDCoefficientOperator_coeff_succ (θA θB ρ σ pA : ℝ)
    (f : Polynomial ℝ) (n : ℕ) (hf : ∀ j > n, f.coeff j = 0) :
    (twoLocusLDCoefficientOperator θA θB ρ σ pA f).coeff (n + 1) =
      -σ * (n + 2 : ℝ) * f.coeff n := by
  cases n with
  | zero =>
      have h₁ := hf 1 (by decide)
      have h₂ := hf 2 (by decide)
      simp only [twoLocusLDCoefficientOperator, Polynomial.coeff_sub, Polynomial.coeff_add,
        Polynomial.coeff_C_mul, Nat.zero_add, Polynomial.coeff_X_mul,
        Polynomial.coeff_X_pow_mul', Polynomial.coeff_derivative]
      norm_num [h₁, h₂, mul_comm (2 : ℝ) σ]
  | succ n =>
      have h₁ := hf (n + 2) (by omega)
      have h₂ := hf (n + 3) (by omega)
      change (twoLocusLDCoefficientOperator θA θB ρ σ pA f).coeff (n + 2) = _
      simp only [twoLocusLDCoefficientOperator, Polynomial.coeff_sub, Polynomial.coeff_add,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, Polynomial.coeff_X_pow_mul,
        Polynomial.coeff_derivative]
      simp only [show n + 1 + 1 = n + 2 by omega, show n + 2 + 1 = n + 3 by omega,
        h₁, h₂, zero_mul, mul_zero, add_zero, sub_zero, Nat.cast_succ]
      ring

theorem twoLocusLDCoefficientOperator_coeff_eq_zero_above (θA θB ρ σ pA : ℝ)
    (f : Polynomial ℝ) (n : ℕ) (hf : ∀ j > n, f.coeff j = 0) (j : ℕ) (hj : n + 1 < j) :
    (twoLocusLDCoefficientOperator θA θB ρ σ pA f).coeff j = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = k + 2 := ⟨j - 2, by omega⟩
  have h₁ := hf (k + 1) (by omega)
  have h₂ := hf (k + 2) (by omega)
  have h₃ := hf (k + 3) (by omega)
  simp only [twoLocusLDCoefficientOperator, Polynomial.coeff_sub, Polynomial.coeff_add,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, Polynomial.coeff_X_pow_mul,
    Polynomial.coeff_derivative]
  simp only [show k + 1 + 1 = k + 2 by omega, show k + 2 + 1 = k + 3 by omega,
    h₁, h₂, h₃, zero_mul, mul_zero, add_zero, sub_zero]

noncomputable def twoLocusLDIteratedCoefficient (θA θB ρ σ pA : ℝ) (n : ℕ) : Polynomial ℝ :=
  (twoLocusLDCoefficientOperator θA θB ρ σ pA)^[n] 1

theorem twoLocusLDIteratedCoefficient_top (θA θB ρ σ pA : ℝ) (n : ℕ) :
    ((twoLocusLDIteratedCoefficient θA θB ρ σ pA n).coeff n =
      (-σ) ^ n * ((n + 1).factorial : ℝ)) ∧
      ∀ j > n, (twoLocusLDIteratedCoefficient θA θB ρ σ pA n).coeff j = 0 := by
  induction n with
  | zero =>
      simp only [twoLocusLDIteratedCoefficient, Function.iterate_zero_apply, pow_zero,
        Nat.zero_add, Nat.factorial_one, Nat.cast_one, mul_one, Polynomial.coeff_one]
      exact ⟨rfl, fun j h => ite_eq_right (Nat.ne_of_gt h)⟩
  | succ n ih =>
      rw [twoLocusLDIteratedCoefficient, Function.iterate_succ_apply']
      let f := twoLocusLDIteratedCoefficient θA θB ρ σ pA n
      change (twoLocusLDCoefficientOperator θA θB ρ σ pA f).coeff (n + 1) = _ ∧ _
      refine ⟨?_, twoLocusLDCoefficientOperator_coeff_eq_zero_above θA θB ρ σ pA f n ih.2⟩
      rw [twoLocusLDCoefficientOperator_coeff_succ θA θB ρ σ pA f n ih.2,
        show f.coeff n = _ from ih.1, pow_succ]
      change _ = (-σ) ^ n * -σ * ((n + 1 + 1).factorial : ℝ)
      rw [Nat.factorial_succ (n + 1), Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_one]
      ring

theorem twoLocusLDIteratedCoefficient_natDegree (θA θB ρ σ pA : ℝ) (hσ : σ ≠ 0)
    (n : ℕ) : (twoLocusLDIteratedCoefficient θA θB ρ σ pA n).natDegree = n := by
  obtain ⟨h₁, h₂⟩ := twoLocusLDIteratedCoefficient_top θA θB ρ σ pA n
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (Polynomial.natDegree_le_iff_coeff_eq_zero.2 h₂)
  rw [h₁]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr hσ))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

private theorem linearIndependent_polynomials_of_top
    (f : ℕ → Polynomial ℝ)
    (htop : ∀ n, (f n).coeff n ≠ 0)
    (hvanish : ∀ n j, n < j → (f n).coeff j = 0) :
    LinearIndependent ℝ f := by
  classical
  rw [linearIndependent_iff']
  intro s c h i hi
  by_contra hi0
  let t := s.filter fun j => c j ≠ 0
  have ht : t.Nonempty := ⟨i, mem_filter.2 ⟨hi, hi0⟩⟩
  let n := t.max' ht
  have hn := mem_filter.1 (max'_mem t ht)
  have hc := congrArg (fun p : Polynomial ℝ => p.coeff n) h
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_smul, Polynomial.coeff_zero,
    smul_eq_mul] at hc
  rw [sum_eq_single n] at hc
  · exact mul_ne_zero hn.2 (htop n) hc
  · intro j hj hjn
    rcases lt_or_gt_of_ne hjn with hlt | hgt
    · rw [hvanish j n hlt, mul_zero]
    · have hh : c j = 0 := by
        by_contra hcj
        exact (not_le_of_gt hgt) (le_max' _ _ (mem_filter.2 ⟨hj, hcj⟩))
      rw [hh, zero_mul]
  · exact fun hn' => (hn' hn.1).elim

noncomputable def twoLocusMarkerCyclicCoefficient (θA θB ρ σ pA : ℝ) :
    ℕ → Polynomial ℝ
  | 0 => 0
  | n + 1 => twoLocusLDCoefficientOperator θA θB ρ σ pA
      (twoLocusMarkerCyclicCoefficient θA θB ρ σ pA n) + Polynomial.C (σ * (-θB) ^ n)

theorem twoLocusMarkerCyclicCoefficient_top (θA θB ρ σ pA : ℝ) (n : ℕ) :
    ((twoLocusMarkerCyclicCoefficient θA θB ρ σ pA (n + 1)).coeff n =
      σ * (-σ) ^ n * ((n + 1).factorial : ℝ)) ∧
      ∀ j > n, (twoLocusMarkerCyclicCoefficient θA θB ρ σ pA (n + 1)).coeff j = 0 := by
  induction n with
  | zero =>
      have hzero : twoLocusLDCoefficientOperator θA θB ρ σ pA 0 = 0 := by
        simp [twoLocusLDCoefficientOperator]
      simp only [twoLocusMarkerCyclicCoefficient, hzero, pow_zero, mul_one, zero_add,
        Nat.factorial_one, Nat.cast_one, Polynomial.coeff_C]
      exact ⟨rfl, fun j hj => ite_eq_right (Nat.ne_of_gt hj)⟩
  | succ n ih =>
      let p := twoLocusMarkerCyclicCoefficient θA θB ρ σ pA (n + 1)
      rw [twoLocusMarkerCyclicCoefficient]
      refine ⟨?_, fun j hj => ?_⟩
      · rw [Polynomial.coeff_add,
          twoLocusLDCoefficientOperator_coeff_succ θA θB ρ σ pA p n ih.2,
          show p.coeff n = _ from ih.1, Polynomial.coeff_C,
          ite_eq_right (Nat.succ_ne_zero n), add_zero, pow_succ]
        change _ = σ * ((-σ) ^ n * -σ) * ((n + 1 + 1).factorial : ℝ)
        rw [Nat.factorial_succ (n + 1), Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_one]
        ring
      · rw [Polynomial.coeff_add,
          twoLocusLDCoefficientOperator_coeff_eq_zero_above θA θB ρ σ pA p n ih.2 j hj,
          Polynomial.coeff_C, ite_eq_right (by omega), add_zero]

theorem twoLocusMarkerCyclicCoefficient_linearIndependent (θA θB ρ σ pA : ℝ) (hσ : σ ≠ 0) :
    LinearIndependent ℝ (fun n =>
      twoLocusMarkerCyclicCoefficient θA θB ρ σ pA (n + 1)) := by
  apply linearIndependent_polynomials_of_top
  · intro n
    rw [(twoLocusMarkerCyclicCoefficient_top θA θB ρ σ pA n).1]
    exact mul_ne_zero (mul_ne_zero hσ (pow_ne_zero _ (neg_ne_zero.mpr hσ)))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  · intro n
    exact (twoLocusMarkerCyclicCoefficient_top θA θB ρ σ pA n).2

section ActualGenerator

variable {KA KB : ℕ} {θA θB ρ σ : ℝ} {πA : Fin KA → ℝ} {πB : Fin KB → ℝ}
variable {i₀ : Fin KA}

local notation "G" => Fin KA × Fin KB
local notation "MPoly" => MvPolynomial G ℝ
local notation "L" => twoLocusGenerator θA θB ρ πA πB i₀ σ
local notation "A" => margA (KB := KB) i₀

theorem eval_twoLocusGenerator_markerLD_mul_polynomial (hπA : ∑ i, πA i = 1)
    (hπB : ∑ j, πB j = 1) (b : Fin KB) (p : Polynomial ℝ) (x : gameteSimplex KA KB) :
    eval x.val (L (twoLocusMarkerLDPolynomial i₀ b * p.eval₂ C A)) =
      eval x.val (twoLocusMarkerLDPolynomial i₀ b) *
        (twoLocusLDCoefficientOperator θA θB ρ σ (πA i₀) p).eval (eval x.val A) := by
  let D := twoLocusMarkerLDPolynomial i₀ b
  let Q := margB (KA := KA) b
  let P := D * p.eval₂ C A
  have hAdd : L (Q + P) = L Q + L P := by
    simp_rw [twoLocusGenerator_eq_simplexDiffusionOp]
    exact map_add (simplexDiffusionOpLin (twoLocusDrift θA θB ρ πA πB i₀ σ)) Q P
  have h := eval_twoLocusGenerator_linked_weight_polynomial_with_mutation
    (θA := θA) (θB := θB) (ρ := ρ) (σ := σ) (i₀ := i₀) hπA hπB b p x
  change eval x.val (L (Q + P)) = _ at h
  rw [hAdd, map_add, eval_twoLocusGenerator_marker_marginal hπA b x] at h
  rw [eval_twoLocusLDCoefficientOperator]
  change eval x.val (L P) = _
  linarith only [h]

theorem eval_twoLocusGenerator_eq_of_eval_eq_on_gameteSimplex
    (hθA : 0 ≤ θA) (hθB : 0 ≤ θB) (hρ : 0 ≤ ρ)
    (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1)
    {f g : MPoly} (h : ∀ x : gameteSimplex KA KB, eval x.val f = eval x.val g)
    (x : gameteSimplex KA KB) : eval x.val (L f) = eval x.val (L g) := by
  let d := twoLocusDrift θA θB ρ πA πB i₀ σ
  have hz (z : gameteSimplex KA KB) : eval z.val (f - g) = 0 := by
    rw [map_sub, h, sub_self]
  have hb₀ := sum_eval_twoLocusDrift θA θB ρ hπA hπB i₀ σ x.property.2
  have hbpos := eval_twoLocusDrift_nonneg hθA hθB hρ hπA0 hπB0 i₀ σ x.property.1
  have hmax (y : G → ℝ) (hy0 : ∀ a, 0 ≤ y a) (hy1 : ∑ a, y a = 1) :
      eval y (f - g) ≤ eval x.val (f - g) := by
    rw [hz ⟨y, hy0, hy1⟩, hz x]
  have hmin (y : G → ℝ) (hy0 : ∀ a, 0 ≤ y a) (hy1 : ∑ a, y a = 1) :
      eval y (-(f - g)) ≤ eval x.val (-(f - g)) := by
    rw [map_neg, map_neg, hz ⟨y, hy0, hy1⟩, hz x]
  have h₁ := eval_simplexDiffusionOp_nonpos_of_isMax (b := d)
    x.property.1 x.property.2 hmax hb₀ hbpos
  have h₂ := eval_simplexDiffusionOp_nonpos_of_isMax (b := d)
    x.property.1 x.property.2 hmin hb₀ hbpos
  rw [simplexDiffusionOp_neg, map_neg] at h₂
  have hzero := le_antisymm h₁ (neg_nonpos.mp h₂)
  change eval x.val (simplexDiffusionOpLin d (f - g)) = 0 at hzero
  rw [map_sub, map_sub] at hzero
  change eval x.val (simplexDiffusionOp d f) - eval x.val (simplexDiffusionOp d g) = 0 at hzero
  rw [twoLocusGenerator_eq_simplexDiffusionOp, twoLocusGenerator_eq_simplexDiffusionOp]
  exact sub_eq_zero.mp hzero

theorem eval_twoLocusGenerator_iterate_markerLD
    (hθA : 0 ≤ θA) (hθB : 0 ≤ θB) (hρ : 0 ≤ ρ)
    (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1)
    (b : Fin KB) (n : ℕ) (x : gameteSimplex KA KB) :
    eval x.val (L^[n] (twoLocusMarkerLDPolynomial i₀ b)) =
      eval x.val (twoLocusMarkerLDPolynomial i₀ b) *
       (twoLocusLDIteratedCoefficient θA θB ρ σ (πA i₀) n).eval (eval x.val A) := by
  let D := twoLocusMarkerLDPolynomial i₀ b
  have he (p : Polynomial ℝ) (z : gameteSimplex KA KB) :
      eval z.val (p.eval₂ C A) = p.eval (eval z.val A) := by
    induction p using Polynomial.induction_on with
    | C c => simp
    | add f g hf hg => simp [Polynomial.eval₂_add, hf, hg]
    | monomial m c ih => simp
  induction n generalizing x with
  | zero => simp [twoLocusLDIteratedCoefficient]
  | succ n ih =>
      let p := twoLocusLDIteratedCoefficient θA θB ρ σ (πA i₀) n
      rw [Function.iterate_succ_apply']
      have hh (z : gameteSimplex KA KB) : eval z.val (L^[n] D) = eval z.val (D * p.eval₂ C A) := by
        rw [map_mul, he]
        exact ih z
      rw [eval_twoLocusGenerator_eq_of_eval_eq_on_gameteSimplex
        hθA hθB hρ hπA0 hπB0 hπA hπB hh x,
        eval_twoLocusGenerator_markerLD_mul_polynomial hπA hπB]
      simp only [twoLocusLDIteratedCoefficient, Function.iterate_succ_apply']
      rfl

private theorem twoLocusGenerator_constant (c : ℝ) :
    L (C c : MPoly) = 0 := by
  rw [twoLocusGenerator_eq_simplexDiffusionOp]
  simp [simplexDiffusionOp]

theorem eval_twoLocusGenerator_iterate_centered_marker
    (hθA : 0 ≤ θA) (hθB : 0 ≤ θB) (hρ : 0 ≤ ρ)
    (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1)
    (b : Fin KB) (n : ℕ) (x : gameteSimplex KA KB) :
    let q := margB (KA := KA) b - C (πB b)
    let D := twoLocusMarkerLDPolynomial i₀ b
    eval x.val (L^[n] q) =
      (-θB) ^ n * eval x.val q + eval x.val D *
        (twoLocusMarkerCyclicCoefficient θA θB ρ σ (πA i₀) n).eval (eval x.val A) := by
  intro q D
  let Llin := simplexDiffusionOpLin (twoLocusDrift θA θB ρ πA πB i₀ σ)
  have hlin (f : MPoly) : L f = Llin f := twoLocusGenerator_eq_simplexDiffusionOp _ _ _ _ _ _ _ _
  have hq (z : gameteSimplex KA KB) :
      eval z.val (L q) = -θB * eval z.val q + σ * eval z.val D := by
    change eval z.val (L (margB b - C (πB b))) = _
    rw [hlin, map_sub, ← hlin, ← hlin, twoLocusGenerator_constant, sub_zero,
      eval_twoLocusGenerator_marker_marginal hπA b z]
    simp only [q, D, map_sub, eval_C]
    ring
  have he (p : Polynomial ℝ) (z : gameteSimplex KA KB) :
      eval z.val (p.eval₂ C A) = p.eval (eval z.val A) := by
    induction p using Polynomial.induction_on with
    | C c => simp
    | add f g hf hg => simp [Polynomial.eval₂_add, hf, hg]
    | monomial m c ih => simp
  induction n generalizing x with
  | zero => simp [twoLocusMarkerCyclicCoefficient]
  | succ n ih =>
      let p := twoLocusMarkerCyclicCoefficient θA θB ρ σ (πA i₀) n
      have hm (z : gameteSimplex KA KB) (c : ℝ) (f : MPoly) :
          eval z.val (c • f) = c * eval z.val f := by
        rw [Algebra.smul_def, algebraMap_eq, map_mul, eval_C]
      have hf (z : gameteSimplex KA KB) :
          eval z.val (L^[n] q) = eval z.val (((-θB) ^ n) • q + D * p.eval₂ C A) := by
        rw [ih, map_add, hm, map_mul, he]
      rw [Function.iterate_succ_apply',
        eval_twoLocusGenerator_eq_of_eval_eq_on_gameteSimplex
          hθA hθB hρ hπA0 hπB0 hπA hπB hf x]
      rw [hlin, map_add, map_smul, ← hlin, ← hlin, map_add, hm, hq]
      have hLd := eval_twoLocusGenerator_markerLD_mul_polynomial
        (θA := θA) (θB := θB) (ρ := ρ) (πA := πA) (πB := πB) (σ := σ) (i₀ := i₀)
        hπA hπB b p x
      change eval x.val (L (D * p.eval₂ C A)) = _ at hLd
      rw [hLd, twoLocusMarkerCyclicCoefficient, Polynomial.eval_add, Polynomial.eval_C, pow_succ]
      change _ = _
      ring

theorem eval_twoLocusGenerator_positive_iterate_marker
    (hθA : 0 ≤ θA) (hθB : 0 ≤ θB) (hρ : 0 ≤ ρ)
    (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1)
    (b : Fin KB) (n : ℕ) (x : gameteSimplex KA KB) :
    eval x.val (L^[n + 1] (margB (KA := KA) b)) =
      (-θB) ^ (n + 1) * (eval x.val (margB b) - πB b) +
        eval x.val (twoLocusMarkerLDPolynomial i₀ b) *
        (twoLocusMarkerCyclicCoefficient θA θB ρ σ (πA i₀) (n + 1)).eval (eval x.val A) := by
  let Llin := simplexDiffusionOpLin (twoLocusDrift θA θB ρ πA πB i₀ σ)
  have hlin (f : MPoly) : L f = Llin f := twoLocusGenerator_eq_simplexDiffusionOp _ _ _ _ _ _ _ _
  have hq : L (margB b - C (πB b)) = L (margB b) := by
    rw [hlin, map_sub, ← hlin, ← hlin, twoLocusGenerator_constant, sub_zero]
  have h := eval_twoLocusGenerator_iterate_centered_marker (σ := σ) (i₀ := i₀)
    hθA hθB hρ hπA0 hπB0 hπA hπB b (n + 1) x
  simpa only [Function.iterate_succ_apply, hq, map_sub, eval_C] using h

end ActualGenerator

section PhysicalIndependence

private abbrev MarkerProbeInterval := Ioo (0 : ℝ) 1

private noncomputable def markerProbeLD (y : MarkerProbeInterval) (high : Bool) : ℝ :=
  if high then y.val * (1 - y.val) / 4 else 0

private noncomputable def markerProbe (y : MarkerProbeInterval) (high : Bool) :
    gameteSimplex 2 2 := by
  let p := y.val
  let d := markerProbeLD y high
  have hp : 0 < p ∧ p < 1 := y.property
  have hd₀ : 0 ≤ d := by
    dsimp only [d, markerProbeLD]
    split_ifs
    · exact div_nonneg (mul_nonneg y.property.1.le (sub_nonneg.mpr y.property.2.le)) (by norm_num)
    · exact le_rfl
  have hd₁ : d ≤ p / 2 := by
    dsimp only [d, markerProbeLD]
    split_ifs
    · nlinarith only [hp.1, sq_nonneg p]
    · linarith only [hp.1]
  have hd₂ : d ≤ (1 - p) / 2 := by
    dsimp only [d, markerProbeLD]
    split_ifs
    · nlinarith only [hp.2, sq_nonneg (1 - p)]
    · linarith only [hp.2]
  let x (g : Fin 2 × Fin 2) :=
    if g.1 = 0 then (if g.2 = 0 then p / 2 + d else p / 2 - d)
    else if g.2 = 0 then (1 - p) / 2 - d else (1 - p) / 2 + d
  refine ⟨x, ?_, ?_⟩
  · intro g
    dsimp only [x]
    split_ifs <;> linarith only [hp.1, hp.2, hd₀, hd₁, hd₂]
  · norm_num [x, Fintype.sum_prod_type, Fin.sum_univ_two]

private theorem markerProbe_margA (y : MarkerProbeInterval) (high : Bool) :
    eval (markerProbe y high).val (margA (KB := 2) (0 : Fin 2)) = y.val := by
  simp only [margA, Fin.sum_univ_two, map_add, eval_X]
  change y.val / 2 + markerProbeLD y high + (y.val / 2 - markerProbeLD y high) = _
  ring

private theorem markerProbe_margB (y : MarkerProbeInterval) (high : Bool) :
    eval (markerProbe y high).val (margB (KA := 2) (0 : Fin 2)) = 1 / 2 := by
  simp only [margB, Fin.sum_univ_two, map_add, eval_X]
  change y.val / 2 + markerProbeLD y high + ((1 - y.val) / 2 - markerProbeLD y high) = _
  ring

private theorem markerProbe_linkage (y : MarkerProbeInterval) (high : Bool) :
    eval (markerProbe y high).val (twoLocusMarkerLDPolynomial (0 : Fin 2) (0 : Fin 2)) =
      markerProbeLD y high := by
  rw [eval_twoLocusMarkerLDPolynomial, markerProbe_margA, markerProbe_margB]
  change y.val / 2 + markerProbeLD y high - y.val * (1 / 2) = _
  ring

private noncomputable def markerProbeReadout :
    MvPolynomial (Fin 2 × Fin 2) ℝ →ₗ[ℝ] (MarkerProbeInterval → ℝ) where
  toFun f y := (eval (markerProbe y true).val f - eval (markerProbe y false).val f) /
    markerProbeLD y true
  map_add' f g := by
    funext y
    simp only [map_add, Pi.add_apply]
    ring
  map_smul' r f := by
    funext y
    simp only [Pi.smul_apply, Algebra.smul_def, algebraMap_eq, map_mul, eval_C,
      Algebra.algebraMap_self_apply, RingHom.id_apply]
    ring

private noncomputable def polynomialProbeReadout :
    Polynomial ℝ →ₗ[ℝ] (MarkerProbeInterval → ℝ) where
  toFun f y := f.eval y.val
  map_add' _ _ := funext fun _ => Polynomial.eval_add
  map_smul' r f := funext fun y => Polynomial.eval_smul r f y.val

private theorem polynomialProbeReadout_injective : Function.Injective polynomialProbeReadout := by
  intro f g h
  apply sub_eq_zero.mp
  have he : polynomialProbeReadout (f - g) = 0 := by rw [map_sub, h, sub_self]
  apply Polynomial.eq_zero_of_infinite_isRoot
  refine (Set.Ioo_infinite (by norm_num : (0 : ℝ) < 1)).mono ?_
  intro y hy
  exact congrFun he ⟨y, hy⟩

theorem twoLocusGenerator_biallelic_marker_positive_iterates_linearIndependent
    {θA θB ρ σ : ℝ} {πA πB : Fin 2 → ℝ}
    (hθA : 0 ≤ θA) (hθB : 0 ≤ θB) (hρ : 0 ≤ ρ) (hσ : σ ≠ 0)
    (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1) :
    LinearIndependent ℝ (fun n =>
      (twoLocusGenerator θA θB ρ πA πB (0 : Fin 2) σ)^[n + 1]
        (margB (KA := 2) (0 : Fin 2))) := by
  let L := twoLocusGenerator θA θB ρ πA πB (0 : Fin 2) σ
  let q := margB (KA := 2) (0 : Fin 2)
  let c := twoLocusMarkerCyclicCoefficient θA θB ρ σ (πA 0)
  have ht (n : ℕ) : markerProbeReadout (L^[n + 1] q) = polynomialProbeReadout (c (n + 1)) := by
    funext y
    change (eval (markerProbe y true).val (L^[n + 1] q) -
      eval (markerProbe y false).val (L^[n + 1] q)) / markerProbeLD y true = _
    have hh (high : Bool) := eval_twoLocusGenerator_positive_iterate_marker
      (σ := σ) (i₀ := (0 : Fin 2)) hθA hθB hρ hπA0 hπB0 hπA hπB (0 : Fin 2) n
      (markerProbe y high)
    rw [hh true, hh false, markerProbe_margA, markerProbe_margA, markerProbe_margB,
      markerProbe_margB, markerProbe_linkage, markerProbe_linkage]
    have hz : markerProbeLD y false = 0 := rfl
    have hpos : 0 < markerProbeLD y true := by
      change 0 < y.val * (1 - y.val) / 4
      exact div_pos (mul_pos y.property.1 (sub_pos.mpr y.property.2)) (by norm_num)
    rw [hz, zero_mul, add_zero, add_sub_cancel_left]
    change markerProbeLD y true * (c (n + 1)).eval y.val / markerProbeLD y true =
      (c (n + 1)).eval y.val
    rw [mul_comm, mul_div_cancel_right₀ _ hpos.ne']
  have hc := (twoLocusMarkerCyclicCoefficient_linearIndependent θA θB ρ σ (πA 0) hσ).map'
    polynomialProbeReadout (LinearMap.ker_eq_bot.mpr polynomialProbeReadout_injective)
  have hw : LinearIndependent ℝ (markerProbeReadout ∘ fun n : ℕ => L^[n + 1] q) := by
    rw [show (markerProbeReadout ∘ fun n : ℕ => L^[n + 1] q) =
      (polynomialProbeReadout ∘ fun n : ℕ => c (n + 1)) from funext ht]
    exact hc
  exact hw.of_comp markerProbeReadout

theorem not_finiteDimensional_of_twoLocusGenerator_marker_invariant
    {θA θB ρ σ : ℝ} {πA πB : Fin 2 → ℝ}
    (hθA : 0 ≤ θA) (hθB : 0 ≤ θB) (hρ : 0 ≤ ρ) (hσ : σ ≠ 0)
    (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1)
    (V : Submodule ℝ (MvPolynomial (Fin 2 × Fin 2) ℝ))
    (hq : margB (KA := 2) (0 : Fin 2) ∈ V)
    (hV : ∀ f ∈ V, twoLocusGenerator θA θB ρ πA πB (0 : Fin 2) σ f ∈ V) :
    ¬ FiniteDimensional ℝ V := by
  intro h
  let := h
  let L := twoLocusGenerator θA θB ρ πA πB (0 : Fin 2) σ
  let q := margB (KA := 2) (0 : Fin 2)
  have hm (n : ℕ) : L^[n] q ∈ V := by
    induction n with
    | zero => exact hq
    | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact hV _ ih
  let f (n : ℕ) : V := ⟨L^[n + 1] q, hm (n + 1)⟩
  have hu : LinearIndependent ℝ (V.subtype ∘ f) :=
    twoLocusGenerator_biallelic_marker_positive_iterates_linearIndependent
      hθA hθB hρ hσ hπA0 hπB0 hπA hπB
  have hh := (hu.of_comp V.subtype).lt_aleph0_of_finiteDimensional
  simp only [Cardinal.mk_nat, lt_self_iff_false] at hh

end PhysicalIndependence

end Rhone.Diffusion
