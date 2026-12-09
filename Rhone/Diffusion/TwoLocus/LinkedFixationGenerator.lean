/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.TwoLocus.NonfavoredFixationGenerator
public import Rhone.Diffusion.TwoLocusStationary
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Scalar generator reduction for linked marker fixation -/

@[expose] public section

namespace Rhone.Diffusion

open MvPolynomial Finset

variable {KA KB : ℕ} {θA θB ρ σ : ℝ} {πA : Fin KA → ℝ} {πB : Fin KB → ℝ}
variable {i₀ : Fin KA}

local notation "G" => Fin KA × Fin KB
local notation "Poly" => MvPolynomial G ℝ

private theorem weighted_mask_A (x : G → ℝ) (i : Fin KA) :
    (∑ k, x k * (if k.1 = i then (1 : ℝ) else 0)) = eval x (margA i) := by
  simp only [margA, map_sum, eval_X, mul_ite, mul_one, mul_zero, Fintype.sum_prod_type]
  rw [sum_eq_single i]
  · simp
  · intro k _ hk
    simp [hk]
  · simp

private theorem weighted_mask_B (x : G → ℝ) (b : Fin KB) :
    (∑ k, x k * (if k.2 = b then (1 : ℝ) else 0)) = eval x (margB b) := by
  simp only [margB, map_sum, eval_X, mul_ite, mul_one, mul_zero, Fintype.sum_prod_type]
  exact sum_congr rfl fun i _ => by simp

private theorem eval_generator_linear_coordinate (g : G) (x : G → ℝ) :
    eval x (twoLocusGenerator θA θB ρ πA πB i₀ σ (X g)) =
      eval x (twoLocusDrift θA θB ρ πA πB i₀ σ g) := by
  classical
  have hfirst (h : G) : pderiv h (X g : Poly) = if h = g then 1 else 0 := by
    rw [pderiv_X]
    by_cases he : h = g
    · subst h
      simp
    · simp [he, Ne.symm he]
  have hsecond (h k : G) : pderiv h (pderiv k (X g : Poly)) = 0 := by
    rw [hfirst]
    split_ifs <;> simp
  rw [eval_twoLocusGenerator_eq_sum]
  simp only [hsecond, map_zero, mul_zero, sum_const_zero, sub_zero, add_zero]
  rw [sum_eq_single g]
  · simp only [hfirst, eq_self, ite_true, map_one, mul_one]
  · intro h _ hne
    rw [hfirst, ite_eq_right hne, map_zero, mul_zero]
  · simp

private theorem eval_generator_favored_marginal
    (hπB : ∑ j, πB j = 1) (x : gameteSimplex KA KB) :
    let y := eval x.val (margA (KB := KB) i₀)
    eval x.val (twoLocusGenerator θA θB ρ πA πB i₀ σ (margA i₀)) =
      θA * (πA i₀ - y) + σ * (y * (1 - y)) := by
  dsimp only
  rw [eval_twoLocusGenerator_margA_eq_sum]
  simp only [twoLocusDrift, map_add, sum_add_distrib]
  rw [sum_eval_neutralDrift_row θA θB ρ πA hπB x.property.2 i₀]
  simp only [ite_true, map_mul, map_sub, eval_C, eval_X, margA, map_sum, ← mul_sum, ← sum_mul]

theorem eval_twoLocusGenerator_marker_marginal (hπA : ∑ i, πA i = 1)
    (b : Fin KB) (x : gameteSimplex KA KB) :
    eval x.val (twoLocusGenerator θA θB ρ πA πB i₀ σ (margB b)) =
      θB * (πB b - eval x.val (margB b)) + σ * eval x.val (twoLocusMarkerLDPolynomial i₀ b) := by
  have hn : eval x.val (neutralGenerator θA θB ρ πA πB (margB b)) =
      θB * (πB b - eval x.val (margB b)) := by
    rw [← show twoLocusGenerator θA θB ρ πA πB i₀ 0 (margB b) =
      neutralGenerator θA θB ρ πA πB (margB b) by simp [twoLocusGenerator],
      eval_twoLocusGenerator_margB_eq_sum]
    simp only [twoLocusDrift, map_add, map_mul, eval_C, zero_mul, add_zero]
    exact sum_eval_neutralDrift_col θA θB ρ πB hπA x.property.2 b
  rw [twoLocusGenerator, map_add, hn, map_mul, eval_C, selDrift_margB]
  simp only [twoLocusMarkerLDPolynomial, mul_comm (margB b)]

theorem eval_twoLocusGenerator_linked_weight_polynomial_with_mutation
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1)
    (b : Fin KB) (p : Polynomial ℝ) (x : gameteSimplex KA KB) :
    let y := eval x.val (margA (KB := KB) i₀)
    let D := twoLocusMarkerLDPolynomial i₀ b
    eval x.val (twoLocusGenerator θA θB ρ πA πB i₀ σ
      (margB b + D * p.eval₂ C (margA (KB := KB) i₀))) =
      θB * (πB b - eval x.val (margB b)) + eval x.val D *
        (y * (1 - y) * p.derivative.derivative.eval y +
          (θA * (πA i₀ - y) + σ * (y * (1 - y)) + 2 * (1 - 2 * y)) * p.derivative.eval y +
          (σ * (1 - 2 * y) - (2 + ρ + θA + θB)) * p.eval y + σ) := by
  classical
  intro y D
  let Y := margA (KB := KB) i₀
  let Q := margB (KA := KA) b
  let q := eval x.val Q
  let r := x.val (i₀, b)
  let e (f : Polynomial ℝ) : Poly := f.eval₂ C Y
  let E (k : G) : ℝ := if k.1 = i₀ then 1 else 0
  let B (k : G) : ℝ := if k.2 = b then 1 else 0
  let J (k : G) : ℝ := if k = (i₀, b) then 1 else 0
  let v (k : G) : ℝ := eval x.val (pderiv k D)
  let d := eval x.val D
  let s := p.derivative.eval y
  have hd : d = r - y * q := eval_twoLocusMarkerLDPolynomial i₀ b x.val
  have hY (k : G) : pderiv k Y = C (E k) := by
    rw [show Y = margA (KB := KB) i₀ from rfl, pderiv_margA]
    by_cases hk : k.1 = i₀ <;> simp [E, hk]
  have hQ (k : G) : pderiv k Q = C (B k) := by
    rw [show Q = margB (KA := KA) b from rfl, pderiv_margB]
    by_cases hk : k.2 = b <;> simp [B, hk]
  have hJ (k : G) : eval x.val (pderiv k (X (i₀, b))) = J k := by
    by_cases hk : k = (i₀, b)
    · subst k
      simp [J]
    · simp [pderiv_X, hk, Ne.symm hk, J]
  have hv (k : G) : v k = J k - q * E k - y * B k := by
    change eval x.val (pderiv k (X (i₀, b) - Y * Q)) = _
    simp only [map_sub, Derivation.leibniz, smul_eq_mul, map_add, map_mul, hY, hQ, hJ,
      eval_C, y, q, Y]
    ring
  have hEE (k : G) : E k * E k = E k := by
    by_cases hk : k.1 = i₀ <;> simp [E, hk]
  have hBE (k : G) : B k * E k = J k := by
    rcases k with ⟨i, j⟩
    by_cases hi : i = i₀ <;> by_cases hj : j = b <;> simp [E, B, J, hi, hj]
  have hJE (k : G) : J k * E k = J k := by
    by_cases hk : k = (i₀, b)
    · subst k
      simp [J, E]
    · simp [J, hk]
  have hSumE : (∑ k, x.val k * E k) = y := weighted_mask_A x.val i₀
  have hSumB : (∑ k, x.val k * B k) = q := weighted_mask_B x.val b
  have hSumJ : (∑ k, x.val k * J k) = r := by simp [J, r, mul_ite]
  have hSumV : (∑ k, x.val k * v k) = r - q * y - y * q := by
    simp only [hv, mul_sub, sum_sub_distrib, ← hSumJ, ← hSumE, ← hSumB, mul_sum]
    congr 1
    · congr 1
      exact sum_congr rfl fun k _ => by ring
    · exact sum_congr rfl fun k _ => by ring
  have hSumVE : (∑ k, x.val k * v k * E k) = r - q * y - y * r := by
    calc
      _ = ∑ k, (x.val k * J k - q * (x.val k * E k) - y * (x.val k * J k)) := by
        apply sum_congr rfl
        intro k _
        rw [hv]
        calc
          _ = x.val k * (J k * E k) - q * (x.val k * (E k * E k)) -
              y * (x.val k * (B k * E k)) := by ring
          _ = _ := by rw [hJE, hEE, hBE]
      _ = _ := by rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hSumJ, hSumE]
  have he (f : Polynomial ℝ) : eval x.val (e f) = f.eval y := by
    induction f using Polynomial.induction_on with
    | C c => simp [e]
    | add f g hf hg => simp [e, Polynomial.eval₂_add, hf, hg]
    | monomial n c ih => simp [e, y, Y]
  have hchain (k : G) : eval x.val (pderiv k (e p)) = s * E k := by
    have hc : pderiv k (e p) = e p.derivative * C (E k) := by
      rw [← hY]
      simpa only [e, Polynomial.aeval_def, smul_eq_mul, algebraMap_eq] using
        (pderiv k).map_aeval p Y
    rw [hc, map_mul, he, eval_C]
  have hCross : ((∑ k, x.val k * v k * (s * E k)) -
      (∑ k, x.val k * v k) * ∑ k, x.val k * (s * E k)) = s * ((1 - 2 * y) * d) := by
    have h₁ : (∑ k, x.val k * v k * (s * E k)) = s * ∑ k, x.val k * v k * E k := by
      rw [mul_sum]
      exact sum_congr rfl fun k _ => by ring
    have h₂ : (∑ k, x.val k * (s * E k)) = s * ∑ k, x.val k * E k := by
      rw [mul_sum]
      exact sum_congr rfl fun k _ => by ring
    rw [h₁, h₂, hSumVE, hSumV, hSumE, hd]
    ring
  let L := twoLocusGenerator θA θB ρ πA πB i₀ σ
  change eval x.val (L (Q + D * e p)) = _
  have hLQ : eval x.val (L Q) = θB * (πB b - q) + σ * d :=
    eval_twoLocusGenerator_marker_marginal hπA b x
  have hLY : eval x.val (L Y) = θA * (πA i₀ - y) + σ * (y * (1 - y)) :=
    eval_generator_favored_marginal hπB x
  have hLX : eval x.val (L (X (i₀, b))) = θA * (πA i₀ * q - r) +
      θB * (πB b * y - r) + ρ * (y * q - r) + σ * (r * (1 - y)) := by
    dsimp only [L]
    rw [eval_generator_linear_coordinate]
    simp only [twoLocusDrift, neutralDrift, map_add, map_mul, map_sub, eval_C, eval_X,
      eq_self, ite_true]
    rfl
  have hAB (k : G) : E k * B k = J k := by rw [mul_comm, hBE]
  have hEB : (∑ k, x.val k * E k * B k) = r := by
    rw [← hSumJ]
    exact sum_congr rfl fun k _ => by rw [mul_assoc, hAB]
  have hProd : eval x.val (L (Y * Q)) =
      y * eval x.val (L Q) + q * eval x.val (L Y) + 2 * d := by
    dsimp only [L]
    rw [eval_twoLocusGenerator_mul]
    simp only [hY, hQ, eval_C, hEB, hSumE, hSumB, hd]
    rfl
  have hSub : L D = L (X (i₀, b)) - L (Y * Q) := by
    change L (X (i₀, b) - Y * Q) = _
    dsimp only [L]
    simp_rw [twoLocusGenerator_eq_simplexDiffusionOp]
    exact map_sub (simplexDiffusionOpLin (twoLocusDrift θA θB ρ πA πB i₀ σ)) _ _
  have hLD : eval x.val (L D) = -(2 + ρ + θA + θB) * d + σ * ((1 - 2 * y) * d) := by
    rw [hSub, map_sub, hProd, hLX, hLQ, hLY, hd]
    ring
  have hLp : eval x.val (L (e p)) =
      s * eval x.val (L Y) + p.derivative.derivative.eval y * (y * (1 - y)) :=
    eval_twoLocusGenerator_margAPolynomial i₀ x.val p
  have hAdd : L (Q + D * e p) = L Q + L (D * e p) := by
    dsimp only [L]
    simp_rw [twoLocusGenerator_eq_simplexDiffusionOp]
    exact map_add (simplexDiffusionOpLin (twoLocusDrift θA θB ρ πA πB i₀ σ)) _ _
  rw [hAdd, map_add]
  change eval x.val (L Q) + eval x.val (twoLocusGenerator θA θB ρ πA πB i₀ σ (D * e p)) = _
  rw [hLQ]
  rw [eval_twoLocusGenerator_mul]
  change θB * (πB b - q) + σ * d + (d * eval x.val (L (e p)) + eval x.val (e p) * eval x.val (L D) +
    2 * _) = _
  rw [hLp, hLY, hLD, he]
  simp only [hchain]
  change θB * (πB b - q) + σ * d + (d * _ + _ + 2 *
    ((∑ k, x.val k * v k * (s * E k)) -
      (∑ k, x.val k * v k) * ∑ k, x.val k * (s * E k))) = _
  rw [hCross]
  change _ = θB * (πB b - q) + d * _
  dsimp only [s]
  ring

theorem eval_twoLocusGenerator_linked_weight_polynomial
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1)
    (b : Fin KB) (p : Polynomial ℝ) (x : gameteSimplex KA KB) :
    let y := eval x.val (margA (KB := KB) i₀)
    let D := twoLocusMarkerLDPolynomial i₀ b
    eval x.val (twoLocusGenerator 0 0 ρ πA πB i₀ σ
      (margB b + D * p.eval₂ C (margA (KB := KB) i₀))) =
      eval x.val D *
        (y * (1 - y) * p.derivative.derivative.eval y +
          (σ * (y * (1 - y)) + 2 * (1 - 2 * y)) * p.derivative.eval y +
          (σ * (1 - 2 * y) - (2 + ρ)) * p.eval y + σ) := by
  simpa only [zero_mul, zero_add, add_zero] using
    eval_twoLocusGenerator_linked_weight_polynomial_with_mutation
      (θA := 0) (θB := 0) hπA hπB b p x

noncomputable def twoLocusLinkedFixationOperator (ρ σ : ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  y * (1 - y) * deriv (deriv f) y +
    (σ * (y * (1 - y)) + 2 * (1 - 2 * y)) * deriv f y +
    (σ * (1 - 2 * y) - (2 + ρ)) * f y

theorem twoLocusLinkedFixationOperator_exp_mul
    (ρ σ : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (y : ℝ) :
    let A (z : ℝ) := Real.exp (-(σ / 2) * z)
    twoLocusLinkedFixationOperator ρ σ (fun z => A z * f z) y =
      A y * (y * (1 - y) * deriv (deriv f) y + 2 * (1 - 2 * y) * deriv f y -
        (2 + ρ + (σ ^ 2 / 4) * (y * (1 - y))) * f y) := by
  intro A
  have hf1 : ContDiff ℝ 1 (deriv f) :=
    (contDiff_succ_iff_deriv (n := 1)).mp (show ContDiff ℝ (1 + 1) f from hf) |>.2.2
  have hD (z : ℝ) : HasDerivAt f (deriv f z) z :=
    ((hf.differentiable (by norm_num)) z).hasDerivAt
  have hD' (z : ℝ) : HasDerivAt (deriv f) (deriv (deriv f) z) z :=
    ((hf1.differentiable (by norm_num)) z).hasDerivAt
  let c := -(σ / 2)
  have hA (z : ℝ) : HasDerivAt A (A z * c) z := by
    simpa only [A, c, id, mul_one] using ((hasDerivAt_id z).const_mul (-(σ / 2))).exp
  have h₁ (z : ℝ) : deriv (fun x => A x * f x) z = A z * c * f z + A z * deriv f z :=
    ((hA z).mul (hD z)).deriv
  have h₂ : deriv (deriv (fun x => A x * f x)) y =
      A y * c * c * f y + A y * c * deriv f y + (A y * c * deriv f y +
        A y * deriv (deriv f) y) := by
    rw [show deriv (fun x => A x * f x) = _ from funext h₁]
    exact ((((hA y).mul_const c).mul (hD y)).add ((hA y).mul (hD' y))).deriv
  rw [twoLocusLinkedFixationOperator, h₂, h₁]
  dsimp only [c]
  ring

theorem twoLocusLinkedFixation_killing_pos (ρ σ y : ℝ) (hρ : 0 ≤ ρ)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    0 < 2 + ρ + (σ ^ 2 / 4) * (y * (1 - y)) := by
  have h : 0 ≤ (σ ^ 2 / 4) * (y * (1 - y)) :=
    mul_nonneg (by positivity) (mul_nonneg hy.1 (sub_nonneg.mpr hy.2))
  linarith

end Rhone.Diffusion
