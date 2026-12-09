/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.TwoLocus.FixationSelectionGenerator

/-! # Generator product rule for a nonfavored allele weight -/

@[expose] public section

namespace Rhone.Diffusion

open MvPolynomial Finset

variable {KA KB : ℕ} {θA θB ρ : ℝ} {πA : Fin KA → ℝ} {πB : Fin KB → ℝ}
variable {i₀ : Fin KA} {σ : ℝ}

local notation "G" => Fin KA × Fin KB
local notation "Poly" => MvPolynomial G ℝ
local notation "L" => twoLocusGenerator θA θB ρ πA πB i₀ σ

theorem eval_twoLocusGenerator_mul
    (f g : Poly) (x : G → ℝ) :
    eval x (L (f * g)) = eval x f * eval x (L g) + eval x g * eval x (L f) +
      2 * ((∑ k, x k * eval x (pderiv k f) * eval x (pderiv k g)) -
        (∑ k, x k * eval x (pderiv k f)) * ∑ k, x k * eval x (pderiv k g)) := by
  let A (k l : G) := x k * ((if k = l then (1 : ℝ) else 0) - x l)
  let b (k : G) := eval x (twoLocusDrift θA θB ρ πA πB i₀ σ k)
  let d (p : Poly) (k : G) := eval x (pderiv k p)
  let dd (p : Poly) (k l : G) := eval x (pderiv k (pderiv l p))
  let cov (p : Poly) := ∑ k, ∑ l, A k l * dd p k l
  let drift (p : Poly) := ∑ k, b k * d p k
  let cross (p q : Poly) := ∑ k, ∑ l, A k l * (d p k * d q l)
  let u := eval x f
  let v := eval x g
  have hA (k l : G) : A k l = A l k := by
    by_cases hk : k = l
    · subst l
      rfl
    · simp only [A, ite_eq_right hk, ite_eq_right (Ne.symm hk), zero_sub, mul_neg]
      rw [mul_comm (x k)]
  have hOp (p : Poly) : eval x (L p) = cov p + drift p := by
    rw [twoLocusGenerator_eq_simplexDiffusionOp, simplexDiffusionOp]
    simp only [A, b, d, dd, cov, drift, map_add, map_sum, map_mul, map_sub, eval_X, eval_C]
  have hfirst (k : G) : d (f * g) k = v * d f k + u * d g k := by
    simp only [d, u, v, Derivation.leibniz, smul_eq_mul, map_add, map_mul]
    ring
  have hsecond (k l : G) :
      dd (f * g) k l =
        v * dd f k l + u * dd g k l + d f k * d g l + d g k * d f l := by
    simp only [dd, d, u, v, Derivation.leibniz, smul_eq_mul, map_add, map_mul]
    ring
  have hsym : cross g f = cross f g := by
    unfold cross
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    apply sum_congr rfl
    intro l _
    rw [hA l k]
    ring
  have hc_mul (p : Poly) (c : ℝ) :
      (∑ k, ∑ l, A k l * (c * dd p k l)) = c * cov p := by
    simp only [cov, mul_sum]
    apply sum_congr rfl
    intro k _
    apply sum_congr rfl
    intro l _
    ring
  have hd_mul (p : Poly) (c : ℝ) :
      (∑ k, b k * (c * d p k)) = c * drift p := by
    simp only [drift, mul_sum]
    exact sum_congr rfl fun k _ => by ring
  have hCov : cov (f * g) = v * cov f + u * cov g + 2 * cross f g := by
    calc
      _ = v * cov f + u * cov g + cross f g + cross g f := by
        change (∑ k, ∑ l, A k l * dd (f * g) k l) = _
        simp only [hsecond, mul_add, sum_add_distrib, hc_mul, cross]
      _ = _ := by rw [hsym]; ring
  have hDrift : drift (f * g) = v * drift f + u * drift g := by
    change (∑ k, b k * d (f * g) k) = _
    simp only [hfirst, mul_add, sum_add_distrib, hd_mul]
  have hCross : cross f g =
      (∑ k, x k * d f k * d g k) - (∑ k, x k * d f k) * ∑ k, x k * d g k := by
    unfold cross
    have hs (k : G) :
        (∑ l, A k l * (d f k * d g l)) =
          x k * d f k * d g k - x k * d f k * ∑ l, x l * d g l := by
      have hdiag : (∑ l : G, if l = k then x k * d f k * d g l else 0) =
          x k * d f k * d g k := by simp
      rw [← hdiag, mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl
      intro l _
      by_cases hk : l = k
      · subst l
        simp only [A, eq_self, ite_true]
        ring
      · simp only [A, ite_eq_right hk, ite_eq_right (Ne.symm hk)]
        ring
    simp only [hs, sum_sub_distrib, sum_mul]
  rw [hOp, hCov, hDrift, hOp, hOp, hCross]
  change _ = u * _ + v * _ + _
  ring

private theorem eval_margA_mask_sum (x : G → ℝ) (i : Fin KA) :
    (∑ k, x k * (if k.1 = i then (1 : ℝ) else 0)) = eval x (margA i) := by
  simp only [margA, map_sum, eval_X, mul_ite, mul_one, mul_zero, Fintype.sum_prod_type]
  rw [sum_eq_single i]
  · simp
  · intro k _ hk
    simp [hk]
  · simp

theorem eval_twoLocusGenerator_nonfavored_weight_polynomial
    (hπB : ∑ j, πB j = 1) {a : Fin KA} (ha : a ≠ i₀)
    (p : Polynomial ℝ) (x : gameteSimplex KA KB) :
    let y := eval x.val (margA (KB := KB) i₀)
    let z := eval x.val (margA (KB := KB) a)
    eval x.val (twoLocusGenerator 0 θB ρ πA πB i₀ σ
      (margA a * p.eval₂ C (margA (KB := KB) i₀))) =
        z * y * ((1 - y) * p.derivative.derivative.eval y +
          (σ * (1 - y) - 2) * p.derivative.eval y - σ * p.eval y) := by
  intro y z
  let q := margA (KB := KB) i₀
  let f := margA (KB := KB) a
  let e (r : Polynomial ℝ) : Poly := r.eval₂ C q
  let D (k : G) : ℝ := if k.1 = a then 1 else 0
  let E (k : G) : ℝ := if k.1 = i₀ then 1 else 0
  have hF (k : G) : pderiv k f = C (D k) := by
    rw [show f = margA (KB := KB) a from rfl, pderiv_margA]
    by_cases hk : k.1 = a <;> simp [D, hk]
  have hQ (k : G) : pderiv k q = C (E k) := by
    rw [show q = margA (KB := KB) i₀ from rfl, pderiv_margA]
    by_cases hk : k.1 = i₀ <;> simp [E, hk]
  have hchain (k : G) : pderiv k (e p) = e p.derivative * C (E k) := by
    rw [← hQ]
    simpa only [e, Polynomial.aeval_def, smul_eq_mul, algebraMap_eq] using
      (pderiv k).map_aeval p q
  have he (r : Polynomial ℝ) : eval x.val (e r) = r.eval y := by
    induction r using Polynomial.induction_on with
    | C r => simp [e]
    | add r s hr hs => simp [e, Polynomial.eval₂_add, hr, hs]
    | monomial n r ih => simp [e, y, q]
  have hd (k : G) : D k * E k = 0 := by
    by_cases hk : k.1 = a
    · simp [D, E, hk, ha]
    · simp [D, hk]
  have hz : (∑ k, x.val k * D k) = z := eval_margA_mask_sum x.val a
  have hy : (∑ k, x.val k * E k) = y := eval_margA_mask_sum x.val i₀
  have hDiag : (∑ k, x.val k * D k * (p.derivative.eval y * E k)) = 0 := by
    apply sum_eq_zero
    intro k _
    rw [show x.val k * D k * (p.derivative.eval y * E k) =
      (x.val k * p.derivative.eval y) * (D k * E k) by ring, hd, mul_zero]
  have hFreq : (∑ k, x.val k * (p.derivative.eval y * E k)) = p.derivative.eval y * y := by
    rw [← hy, mul_sum]
    exact sum_congr rfl fun k _ => by ring
  change eval x.val (twoLocusGenerator 0 θB ρ πA πB i₀ σ (f * e p)) = _
  rw [eval_twoLocusGenerator_mul]
  simp only [hF, hchain, map_mul, he, eval_C, hDiag, hz, hFreq]
  have hGp := eval_twoLocusGenerator_margAPolynomial
    (θA := 0) (θB := θB) (πA := πA) (πB := πB) (i₀ := i₀) (σ := σ) (ρ := ρ) i₀ x.val p
  change eval x.val (twoLocusGenerator 0 θB ρ πA πB i₀ σ (e p)) =
    p.derivative.eval y * eval x.val (twoLocusGenerator 0 θB ρ πA πB i₀ σ q) +
      p.derivative.derivative.eval y * (y * (1 - y)) at hGp
  rw [hGp]
  have hGA := eval_twoLocusGenerator_margA_zero_mutation
    (θB := θB) (ρ := ρ) (πA := πA) (i₀ := i₀) (σ := σ) hπB a x
  have hGY := eval_twoLocusGenerator_margA_zero_mutation
    (θB := θB) (ρ := ρ) (πA := πA) (i₀ := i₀) (σ := σ) hπB i₀ x
  simp only [ha, eq_self, ite_true, ite_false, zero_sub, mul_neg] at hGA hGY
  change eval x.val (twoLocusGenerator 0 θB ρ πA πB i₀ σ f) = -(σ * (z * y)) at hGA
  change eval x.val (twoLocusGenerator 0 θB ρ πA πB i₀ σ q) = σ * (y * (1 - y)) at hGY
  rw [hGA, hGY]
  change z * _ + _ + _ = _
  ring

end Rhone.Diffusion
