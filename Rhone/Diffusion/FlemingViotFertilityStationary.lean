/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.Polynomial.SimplexPolynomialDriftUniqueness
public import Rhone.Diffusion.TwoLocusMaximumPrinciple
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Stationary tilted-Dirichlet projections for the finite-type Fleming–Viot diffusion

For every finite type count `K + 1` (`K : ℕ`), parent-independent mutation rate `θ > 0` with
parental distribution `ν`, and symmetric fertility-selection matrix `σ` (with `σ = 0` in the
neutral mutation regime), proves:
1. Exact pointwise zero probability flux on the open `K`-simplex for the tilted Dirichlet density
   `p(x) = exp(xᵀ σ x) * ∏ k, x_k^(θ ν_k - 1)` under the standard `(1/2)`-normalized generator.
2. Exact neutral Dirichlet polynomial generator annihilation `E_{Dir(θ ν)}[L_{θ,ν,0}(f)] = 0` for
   every multivariate polynomial `f : MvPolynomial (Fin (K + 1)) ℝ`.
3. Exact projective / lumping consistency of Dirichlet moments under merging types (Chu-Vandermonde
   rising-factorial identity).
4. Path-law uniqueness of the `(K + 1)`-type fertility-selection simplex diffusion via
   `simplexDiffusion_polynomialDrift_unique`.

Source: ruggiero_walker2009_fertility, sec. 1, p. 708, eqs. (1.1)–(1.3). -/

@[expose] public section

namespace Rhone.Diffusion.FlemingViotFertility

open Finset Matrix MvPolynomial MeasureTheory
open scoped NNReal BoundedContinuousFunction

variable {K : ℕ}

/-- Full simplex coordinates `(x_0, ..., x_{K-1}, 1 - ∑ x_j)` on `Fin (K + 1)`. -/
def fullCoord (x : Fin K → ℝ) : Fin (K + 1) → ℝ :=
  Fin.snoc x (1 - ∑ j : Fin K, x j)

theorem fullCoord_castSucc (x : Fin K → ℝ) (j : Fin K) :
    fullCoord x j.castSucc = x j := by
  simp [fullCoord]

theorem fullCoord_last (x : Fin K → ℝ) :
    fullCoord x (Fin.last K) = 1 - ∑ j : Fin K, x j := by
  simp [fullCoord]

theorem sum_fullCoord (x : Fin K → ℝ) : ∑ k : Fin (K + 1), fullCoord x k = 1 := by
  rw [Fin.sum_univ_castSucc]
  simp [fullCoord]

/-- Quadratic fertility form `⟨σ, x²⟩ = ∑ a, ∑ b, x_a σ_{ab} x_b`. -/
def quadForm (σ : Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ) (y : Fin (K + 1) → ℝ) : ℝ :=
  ∑ a, ∑ b, y a * σ a b * y b

/-- Unnormalized Dirichlet weight `∏ k, y_k^(α_k - 1)` on the positive orthant. -/
noncomputable def dirichletWeight (α : Fin (K + 1) → ℝ) (y : Fin (K + 1) → ℝ) : ℝ :=
  ∏ k : Fin (K + 1), y k ^ (α k - 1)

/-- Unnormalized fertility-tilted Dirichlet density `exp(⟨σ, x²⟩) ∏ k, x_k^(θ ν_k - 1)`. -/
noncomputable def tiltedDensity (θ : ℝ) (ν : Fin (K + 1) → ℝ)
    (σ : Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ) (x : Fin K → ℝ) : ℝ :=
  Real.exp (quadForm σ (fullCoord x)) * dirichletWeight (fun k => θ * ν k) (fullCoord x)

/-- Reduced Wright–Fisher / Fleming–Viot covariance matrix `a_{ij}(x) = x_i (δ_{ij} - x_j)`. -/
def fvCov (x : Fin K → ℝ) (i j : Fin K) : ℝ :=
  x i * ((if i = j then (1 : ℝ) else 0) - x j)

/-- Reduced Fleming–Viot drift `(θ/2)(ν_i - x_i) + x_i ((σ x)_i - xᵀ σ x)`. -/
noncomputable def fvDrift (θ : ℝ) (ν : Fin (K + 1) → ℝ)
    (σ : Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ) (x : Fin K → ℝ) (i : Fin K) : ℝ :=
  (θ / 2) * (ν i.castSucc - x i) +
    x i * ((∑ b, σ i.castSucc b * fullCoord x b) - quadForm σ (fullCoord x))

private theorem sum_update_eq (x : Fin K → ℝ) (j : Fin K) (t : ℝ) :
    (∑ a : Fin K, Function.update x j t a) = t + ∑ a ∈ univ.erase j, x a := by
  rw [← add_sum_erase univ (Function.update x j t) (mem_univ j), Function.update_self]
  congr 1
  exact sum_congr rfl fun a ha => Function.update_of_ne (mem_erase.mp ha).1 _ _

private theorem fullCoord_update_last (x : Fin K → ℝ) (j : Fin K) (t : ℝ) :
    fullCoord (Function.update x j t) (Fin.last K) =
      (1 - ∑ a ∈ univ.erase j, x a) - t := by
  rw [fullCoord_last, sum_update_eq]
  ring

private theorem hasDerivAt_fullCoord_update (x : Fin K → ℝ) (j : Fin K) (k : Fin (K + 1)) :
    HasDerivAt (fun t : ℝ => fullCoord (Function.update x j t) k)
      (if k = j.castSucc then 1 else if k = Fin.last K then -1 else 0) (x j) := by
  refine Fin.lastCases ?_ (fun a => ?_) k
  · have hne : (Fin.last K : Fin (K + 1)) ≠ j.castSucc := (Fin.castSucc_lt_last j).ne'
    simp only [hne, ite_false, ite_true]
    have hfun : (fun t : ℝ => fullCoord (Function.update x j t) (Fin.last K)) =
        fun t : ℝ => (1 - ∑ a ∈ univ.erase j, x a) - t :=
      funext (fullCoord_update_last x j)
    rw [hfun]
    exact ((hasDerivAt_const (x j) (1 - ∑ a ∈ univ.erase j, x a)).fun_sub
      (hasDerivAt_id (x j))).congr_deriv (by ring)
  · have hne : a.castSucc ≠ Fin.last K := (Fin.castSucc_lt_last a).ne
    by_cases haj : a = j
    · subst a
      simp only [ite_true]
      have hfun : (fun t : ℝ => fullCoord (Function.update x j t) j.castSucc) = id :=
        funext fun t => by simp [fullCoord_castSucc]
      rw [hfun]
      exact hasDerivAt_id (x j)
    · have hne2 : a.castSucc ≠ j.castSucc := fun h => haj (Fin.castSucc_inj.mp h)
      simp only [hne2, hne, ite_false]
      have hfun : (fun t : ℝ => fullCoord (Function.update x j t) a.castSucc) =
          fun _ => x a := funext fun t => by simp [fullCoord_castSucc, Function.update_of_ne haj]
      rw [hfun]
      exact hasDerivAt_const (x j) (x a)

private theorem hasDerivAt_quadForm_update (σ : Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ)
    (hσ : ∀ a b, σ a b = σ b a) (x : Fin K → ℝ) (j : Fin K) :
    HasDerivAt (fun t : ℝ => quadForm σ (fullCoord (Function.update x j t)))
      (2 * ((∑ b, σ j.castSucc b * fullCoord x b) -
        (∑ b, σ (Fin.last K) b * fullCoord x b))) (x j) := by
  let d (k : Fin (K + 1)) : ℝ := if k = j.castSucc then 1 else if k = Fin.last K then -1 else 0
  have hd (a b : Fin (K + 1)) :
      HasDerivAt (fun t : ℝ => fullCoord (Function.update x j t) a * σ a b *
        fullCoord (Function.update x j t) b)
        (d a * σ a b * fullCoord x b + fullCoord x a * σ a b * d b) (x j) := by
    have ha := hasDerivAt_fullCoord_update x j a
    have hb := hasDerivAt_fullCoord_update x j b
    have hmul := (ha.mul_const (σ a b)).mul hb
    simp only [Function.update_eq_self] at hmul
    exact hmul.congr_deriv (by ring)
  have hsum : HasDerivAt (fun t : ℝ => quadForm σ (fullCoord (Function.update x j t)))
      (∑ a, ∑ b, (d a * σ a b * fullCoord x b + fullCoord x a * σ a b * d b)) (x j) := by
    unfold quadForm
    exact HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ => hd a b
  refine hsum.congr_deriv ?_
  have hne : (Fin.last K : Fin (K + 1)) ≠ j.castSucc := (Fin.castSucc_lt_last j).ne'
  have hsum_d (f : Fin (K + 1) → ℝ) :
      (∑ k, d k * f k) = f j.castSucc - f (Fin.last K) := by
    have hterm (k : Fin (K + 1)) :
        d k * f k = (if k = j.castSucc then f k else 0) -
          (if k = Fin.last K then f k else 0) := by
      dsimp [d]
      by_cases h1 : k = j.castSucc
      · subst k; simp [hne.symm]
      · by_cases h2 : k = Fin.last K
        · subst k; simp [h1]
        · simp [h1, h2]
    simp_rw [hterm, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true]
  have h1 : (∑ a, ∑ b, d a * σ a b * fullCoord x b) =
      (∑ b, σ j.castSucc b * fullCoord x b) - ∑ b, σ (Fin.last K) b * fullCoord x b := by
    simp_rw [mul_assoc, ← mul_sum]
    rw [hsum_d (fun a => ∑ b, σ a b * fullCoord x b)]
  have h2 : (∑ a, ∑ b, fullCoord x a * σ a b * d b) =
      (∑ b, σ j.castSucc b * fullCoord x b) - ∑ b, σ (Fin.last K) b * fullCoord x b := by
    rw [sum_comm]
    have hrew (b : Fin (K + 1)) :
        (∑ a, fullCoord x a * σ a b * d b) = d b * ∑ a, σ b a * fullCoord x a := by
      rw [mul_sum]
      exact sum_congr rfl fun a _ => by rw [hσ a b]; ring
    simp_rw [hrew]
    rw [hsum_d (fun b => ∑ a, σ b a * fullCoord x a)]
  simp_rw [sum_add_distrib]
  rw [h1, h2]
  ring

private theorem hasDerivAt_dirichletWeight_update (α : Fin (K + 1) → ℝ) (x : Fin K → ℝ)
    (hx : ∀ k : Fin (K + 1), 0 < fullCoord x k) (j : Fin K) :
    HasDerivAt (fun t : ℝ => dirichletWeight α (fullCoord (Function.update x j t)))
      (((α j.castSucc - 1) / fullCoord x j.castSucc -
        (α (Fin.last K) - 1) / fullCoord x (Fin.last K)) *
        dirichletWeight α (fullCoord x)) (x j) := by
  let Crest : ℝ := ∏ a ∈ univ.erase j, (x a) ^ (α a.castSucc - 1)
  let cLast : ℝ := 1 - ∑ a ∈ univ.erase j, x a
  have hsplit (t : ℝ) :
      dirichletWeight α (fullCoord (Function.update x j t)) =
        Crest * (t ^ (α j.castSucc - 1) * (cLast - t) ^ (α (Fin.last K) - 1)) := by
    unfold dirichletWeight
    rw [Fin.prod_univ_castSucc, fullCoord_update_last,
      ← prod_erase_mul univ _ (mem_univ j), fullCoord_castSucc, Function.update_self]
    have hrest : (∏ a ∈ univ.erase j,
        fullCoord (Function.update x j t) a.castSucc ^ (α a.castSucc - 1)) = Crest := by
      apply prod_congr rfl
      intro a ha
      rw [fullCoord_castSucc, Function.update_of_ne (mem_erase.mp ha).1]
    rw [hrest]
    ring
  have hxj : 0 < x j := by simpa [fullCoord_castSucc] using hx j.castSucc
  have hxl : 0 < cLast - x j := by
    have h := hx (Fin.last K)
    rw [← Function.update_eq_self j x, fullCoord_update_last] at h
    exact h
  have hd1 : HasDerivAt (fun t : ℝ => t ^ (α j.castSucc - 1))
      ((α j.castSucc - 1) * (x j) ^ ((α j.castSucc - 1) - 1)) (x j) :=
    Real.hasDerivAt_rpow_const (Or.inl hxj.ne')
  have hd2_base : HasDerivAt (fun t : ℝ => cLast - t) (-1) (x j) :=
    ((hasDerivAt_const (x j) cLast).fun_sub (hasDerivAt_id (x j))).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun t : ℝ => (cLast - t) ^ (α (Fin.last K) - 1))
      ((α (Fin.last K) - 1) * (cLast - x j) ^ ((α (Fin.last K) - 1) - 1) * (-1)) (x j) :=
    (Real.hasDerivAt_rpow_const (Or.inl hxl.ne')).comp (x j) hd2_base
  have hprod := (hd1.mul hd2).const_mul Crest
  have hfun : (fun t : ℝ => dirichletWeight α (fullCoord (Function.update x j t))) =
      fun t : ℝ => Crest * (t ^ (α j.castSucc - 1) * (cLast - t) ^ (α (Fin.last K) - 1)) :=
    funext hsplit
  rw [hfun]
  refine hprod.congr_deriv ?_
  have hval := hsplit (x j)
  rw [Function.update_eq_self] at hval
  have heq1 : (x j) ^ ((α j.castSucc - 1) - 1) = (x j) ^ (α j.castSucc - 1) / x j :=
    Real.rpow_sub_one hxj.ne' _
  have heq2 : (cLast - x j) ^ ((α (Fin.last K) - 1) - 1) =
      (cLast - x j) ^ (α (Fin.last K) - 1) / (cLast - x j) :=
    Real.rpow_sub_one hxl.ne' _
  have hlast_eq : cLast - x j = fullCoord x (Fin.last K) := by
    rw [← Function.update_eq_self j x, fullCoord_update_last, Function.update_eq_self]
  rw [heq1, heq2, hval, fullCoord_castSucc, ← hlast_eq]
  field_simp [hxj.ne', hxl.ne']
  ring

private theorem hasDerivAt_tiltedDensity_update (θ : ℝ) (ν : Fin (K + 1) → ℝ)
    (σ : Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ) (hσ : ∀ a b, σ a b = σ b a)
    (x : Fin K → ℝ) (hx : ∀ k : Fin (K + 1), 0 < fullCoord x k) (j : Fin K) :
    HasDerivAt (fun t : ℝ => tiltedDensity θ ν σ (Function.update x j t))
      ((2 * ((∑ b, σ j.castSucc b * fullCoord x b) -
          (∑ b, σ (Fin.last K) b * fullCoord x b)) +
        ((θ * ν j.castSucc - 1) / fullCoord x j.castSucc -
          (θ * ν (Fin.last K) - 1) / fullCoord x (Fin.last K))) *
        tiltedDensity θ ν σ x) (x j) := by
  have hexp := (hasDerivAt_quadForm_update σ hσ x j).exp
  have hdir := hasDerivAt_dirichletWeight_update (fun k => θ * ν k) x hx j
  have hmul := hexp.mul hdir
  simp only [Function.update_eq_self] at hmul
  refine hmul.congr_deriv ?_
  unfold tiltedDensity
  ring

private theorem hasDerivAt_fvCov_update (x : Fin K → ℝ) (i j : Fin K) :
    HasDerivAt (fun t : ℝ => fvCov (Function.update x j t) i j)
      (if i = j then 1 - 2 * x i else -x i) (x j) := by
  by_cases hij : i = j
  · subst j
    have hfun : (fun t : ℝ => fvCov (Function.update x i t) i i) = fun t => t * (1 - t) :=
      funext fun t => by simp [fvCov]
    rw [hfun, ite_eq_left rfl]
    have hd := (hasDerivAt_id' (x i)).fun_mul
      ((hasDerivAt_const (x i) (1 : ℝ)).fun_sub (hasDerivAt_id' (x i)))
    exact hd.congr_deriv (by ring)
  · have hfun : (fun t : ℝ => fvCov (Function.update x j t) i j) = fun t => -(x i * t) :=
      funext fun t => by simp [fvCov, hij]
    rw [hfun, ite_eq_right hij]
    have hd := ((hasDerivAt_id (x j)).const_mul (x i)).neg
    exact hd.congr_deriv (by ring)

/-- Exact pointwise zero probability flux on the open `K`-simplex for ALL finite type counts
`K + 1`, arbitrary `θ > 0`, arbitrary `ν` (`∑ ν = 1`), and arbitrary symmetric fertility-selection
matrix `σ`:
`(1/2) ∑_j ∂_j (a_{ij}(x) p_{θ,ν,σ}(x)) = b_i(x) p_{θ,ν,σ}(x)`.
Source: ruggiero_walker2009_fertility, sec. 1, eqs. (1.1)–(1.3). -/
theorem tiltedDensity_zero_flux (θ : ℝ) (ν : Fin (K + 1) → ℝ) (hν : ∑ k, ν k = 1)
    (σ : Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ) (hσ : ∀ a b, σ a b = σ b a)
    (x : Fin K → ℝ) (hx : ∀ k : Fin (K + 1), 0 < fullCoord x k) (i : Fin K) :
    (1 / 2 : ℝ) * ∑ j : Fin K,
      deriv (fun t : ℝ => fvCov (Function.update x j t) i j *
        tiltedDensity θ ν σ (Function.update x j t)) (x j) =
      fvDrift θ ν σ x i * tiltedDensity θ ν σ x := by
  let p := tiltedDensity θ ν σ x
  let dlog (j : Fin K) : ℝ :=
    2 * ((∑ b, σ j.castSucc b * fullCoord x b) - (∑ b, σ (Fin.last K) b * fullCoord x b)) +
    ((θ * ν j.castSucc - 1) / fullCoord x j.castSucc -
      (θ * ν (Fin.last K) - 1) / fullCoord x (Fin.last K))
  have hterm (j : Fin K) :
      deriv (fun t : ℝ => fvCov (Function.update x j t) i j *
        tiltedDensity θ ν σ (Function.update x j t)) (x j) =
        ((if i = j then 1 - 2 * x i else -x i) + fvCov x i j * dlog j) * p := by
    have h1 := hasDerivAt_fvCov_update x i j
    have h2 := hasDerivAt_tiltedDensity_update θ ν σ hσ x hx j
    have hm := h1.fun_mul h2
    simp only [Function.update_eq_self] at hm
    rw [hm.deriv]
    dsimp [p, dlog]
    ring
  simp_rw [hterm, ← sum_mul, ← mul_assoc]
  congr 1
  rw [sum_add_distrib]
  have hdiv_a : (∑ j : Fin K, if i = j then 1 - 2 * x i else -x i) = 1 - ((K : ℝ) + 1) * x i := by
    have hrew (j : Fin K) :
        (if i = j then 1 - 2 * x i else -x i) = (if j = i then 1 - x i else 0) - x i := by
      by_cases h : j = i
      · subst j; simp; ring
      · simp [h, Ne.symm h]
    simp_rw [hrew, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have hsum_cov : (∑ j : Fin K, fvCov x i j) = x i * fullCoord x (Fin.last K) := by
    unfold fvCov
    simp_rw [← mul_sum, sum_sub_distrib, sum_ite_eq, mem_univ, ite_true, fullCoord_last]
  have hsum_mut1 : (∑ j : Fin K, fvCov x i j * ((θ * ν j.castSucc - 1) / fullCoord x j.castSucc)) =
      (θ * ν i.castSucc - 1) - x i * (θ * (1 - ν (Fin.last K)) - (K : ℝ)) := by
    have hitem (j : Fin K) :
        fvCov x i j * ((θ * ν j.castSucc - 1) / fullCoord x j.castSucc) =
          (if j = i then θ * ν j.castSucc - 1 else 0) - x i * (θ * ν j.castSucc - 1) := by
      have hxj : fullCoord x j.castSucc ≠ 0 := (hx j.castSucc).ne'
      unfold fvCov
      rw [fullCoord_castSucc] at hxj ⊢
      by_cases h : j = i
      · subst j; simp only [ite_true]; field_simp [hxj]
      · simp only [h, Ne.symm h, ite_false]; field_simp [hxj]; ring
    rw [sum_congr rfl fun j _ => hitem j, sum_sub_distrib, sum_ite_eq', ite_eq_left (mem_univ i),
      ← mul_sum, sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hν' : (∑ j : Fin K, ν j.castSucc) = 1 - ν (Fin.last K) := by
      have h := hν
      rw [Fin.sum_univ_castSucc] at h
      linarith
    rw [hν']
    ring
  have hsum_mut2 :
      (∑ j : Fin K, fvCov x i j * ((θ * ν (Fin.last K) - 1) / fullCoord x (Fin.last K))) =
      x i * (θ * ν (Fin.last K) - 1) := by
    rw [← sum_mul, hsum_cov]
    have hxl : fullCoord x (Fin.last K) ≠ 0 := (hx (Fin.last K)).ne'
    field_simp [hxl]
  have hsum_sel :
      (∑ j : Fin K, fvCov x i j * (2 * ((∑ b, σ j.castSucc b * fullCoord x b) -
        (∑ b, σ (Fin.last K) b * fullCoord x b)))) =
      2 * (x i * ((∑ b, σ i.castSucc b * fullCoord x b) - quadForm σ (fullCoord x))) := by
    let Sx (k : Fin (K + 1)) : ℝ := ∑ b, σ k b * fullCoord x b
    have hitem (j : Fin K) :
        fvCov x i j * (2 * (Sx j.castSucc - Sx (Fin.last K))) =
          2 * ((if j = i then x i * (Sx j.castSucc - Sx (Fin.last K)) else 0) -
            x i * (x j * Sx j.castSucc - x j * Sx (Fin.last K))) := by
      unfold fvCov
      by_cases h : j = i
      · subst j; simp; ring
      · simp [h, Ne.symm h]; ring
    have h1 : (∑ j : Fin K, fvCov x i j * (2 * (Sx j.castSucc - Sx (Fin.last K)))) =
        2 * (x i * (Sx i.castSucc - Sx (Fin.last K)) -
          x i * ((∑ j : Fin K, x j * Sx j.castSucc) - ∑ j : Fin K, x j * Sx (Fin.last K))) := by
      rw [sum_congr rfl fun j _ => hitem j, ← mul_sum, sum_sub_distrib, sum_ite_eq',
        ite_eq_left (mem_univ i), ← mul_sum, sum_sub_distrib]
    change (∑ j : Fin K, fvCov x i j * (2 * (Sx j.castSucc - Sx (Fin.last K)))) = _
    rw [h1]
    have hquad : quadForm σ (fullCoord x) =
        (∑ j : Fin K, x j * Sx j.castSucc) + fullCoord x (Fin.last K) * Sx (Fin.last K) := by
      unfold quadForm
      rw [Fin.sum_univ_castSucc]
      congr 1
      · apply sum_congr rfl
        intro j _
        rw [fullCoord_castSucc]
        dsimp [Sx]
        rw [mul_sum]
        exact sum_congr rfl fun b _ => by ring
      · dsimp [Sx]
        rw [mul_sum]
        exact sum_congr rfl fun b _ => by ring
    rw [fullCoord_last] at hquad
    have hlin : (∑ j : Fin K, x j * Sx j.castSucc) - (∑ j : Fin K, x j) * Sx (Fin.last K) =
        quadForm σ (fullCoord x) - Sx (Fin.last K) := by linarith
    have hsplit : (∑ j : Fin K, x j * Sx j.castSucc) - ∑ j : Fin K, x j * Sx (Fin.last K) =
        quadForm σ (fullCoord x) - Sx (Fin.last K) := by
      rw [← sum_mul]
      exact hlin
    rw [hsplit]
    dsimp [Sx]
    ring
  have hdecomp : (∑ j : Fin K, fvCov x i j * dlog j) =
      (∑ j : Fin K, fvCov x i j * (2 * ((∑ b, σ j.castSucc b * fullCoord x b) -
        (∑ b, σ (Fin.last K) b * fullCoord x b)))) +
      ((∑ j : Fin K, fvCov x i j * ((θ * ν j.castSucc - 1) / fullCoord x j.castSucc)) -
        (∑ j : Fin K, fvCov x i j * ((θ * ν (Fin.last K) - 1) / fullCoord x (Fin.last K)))) := by
    dsimp [dlog]
    simp_rw [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
  rw [hdiv_a, hdecomp, hsum_sel, hsum_mut1, hsum_mut2]
  unfold fvDrift
  ring

/-- Neutral mutation specialization (`σ = 0`): the Dirichlet(`θ ν`) density has exact zero flux
for all `K + 1` types. -/
theorem neutralDirichlet_zero_flux (θ : ℝ) (ν : Fin (K + 1) → ℝ) (hν : ∑ k, ν k = 1)
    (x : Fin K → ℝ) (hx : ∀ k : Fin (K + 1), 0 < fullCoord x k) (i : Fin K) :
    (1 / 2 : ℝ) * ∑ j : Fin K,
      deriv (fun t : ℝ => fvCov (Function.update x j t) i j *
        tiltedDensity θ ν 0 (Function.update x j t)) (x j) =
      ((θ / 2) * (ν i.castSucc - x i)) * tiltedDensity θ ν 0 x := by
  have h := tiltedDensity_zero_flux θ ν hν 0 (fun _ _ => rfl) x hx i
  simpa [fvDrift, quadForm] using h

/-! ## Exact Dirichlet moments, polynomial generator annihilation, and projective lumping -/

/-- Rising factorial `(x)_n = x (x + 1) ... (x + n - 1)`. -/
def rising (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => rising x n * (x + n)

theorem rising_zero (x : ℝ) : rising x 0 = 1 := rfl

theorem rising_succ (x : ℝ) (n : ℕ) : rising x (n + 1) = rising x n * (x + n) := rfl

theorem rising_pos {x : ℝ} (hx : 0 < x) (n : ℕ) : 0 < rising x n := by
  induction n with
  | zero => exact one_pos
  | succ n ih => exact mul_pos ih (by positivity)

/-- Chu–Vandermonde identity for rising factorials: `(a + b)_n = ∑ C(n, k) (a)_k (b)_{n-k}`. -/
theorem rising_add (a b : ℝ) (n : ℕ) :
    rising (a + b) n = ∑ k ∈ range (n + 1), (n.choose k : ℝ) * rising a k * rising b (n - k) := by
  induction n with
  | zero => simp [rising]
  | succ n ih =>
    rw [rising_succ, ih, sum_mul]
    have hsplit (k : ℕ) (hk : k ∈ range (n + 1)) :
        (n.choose k : ℝ) * rising a k * rising b (n - k) * (a + b + n) =
          (n.choose k : ℝ) * rising a (k + 1) * rising b (n - k) +
          (n.choose k : ℝ) * rising a k * rising b (n - k + 1) := by
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
      have hcast : ((n - k : ℕ) : ℝ) + (k : ℝ) = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel hkn
      rw [rising_succ, rising_succ]
      linear_combination -(n.choose k : ℝ) * rising a k * rising b (n - k) * hcast
    rw [sum_congr rfl hsplit, sum_add_distrib]
    have h1 : (∑ k ∈ range (n + 1), (n.choose k : ℝ) * rising a (k + 1) * rising b (n - k)) =
        ∑ k ∈ range (n + 2),
          (if 0 < k then (n.choose (k - 1) : ℝ) else 0) * rising a k * rising b (n + 1 - k) := by
      symm
      rw [sum_range_succ', ite_eq_right (Nat.not_lt_zero 0), zero_mul, zero_mul, add_zero]
      apply sum_congr rfl
      intro k _
      simp only [Nat.succ_pos, ite_true, Nat.add_sub_cancel, Nat.add_sub_add_right]
    have h2 : (∑ k ∈ range (n + 1), (n.choose k : ℝ) * rising a k * rising b (n - k + 1)) =
        ∑ k ∈ range (n + 2),
          (if k ≤ n then (n.choose k : ℝ) else 0) * rising a k * rising b (n + 1 - k) := by
      symm
      rw [sum_range_succ, ite_eq_right (Nat.not_succ_le_self n), zero_mul, zero_mul, add_zero]
      apply sum_congr rfl
      intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
      simp only [hkn, ite_true, show n + 1 - k = n - k + 1 by omega]
    rw [h1, h2, ← sum_add_distrib]
    apply sum_congr rfl
    intro k hk
    have hkle : k ≤ n + 1 := Nat.lt_succ_iff.mp (mem_range.mp hk)
    by_cases hk0 : k = 0
    · subst hk0; simp
    · by_cases hkn : k ≤ n
      · have hpos : 0 < k := Nat.pos_of_ne_zero hk0
        have hpas : ((n + 1).choose k : ℝ) = (n.choose (k - 1) : ℝ) + (n.choose k : ℝ) := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
          simp [Nat.choose_succ_succ]
        simp only [hpos, hkn, ite_true, hpas]
        ring
      · have hke : k = n + 1 := by omega
        subst hke
        simp

/-- Exact Dirichlet(`α`) monomial moment `E[∏ x_k^{m k}] = (∏ (α_k)_{m k}) / (∑ α)_{∑ m}`. -/
noncomputable def dirichletMonomial (α : Fin (K + 1) → ℝ) (m : Fin (K + 1) →₀ ℕ) : ℝ :=
  (∏ k : Fin (K + 1), rising (α k) (m k)) / rising (∑ k, α k) (∑ k, m k)

/-- Linear Dirichlet(`α`) expectation functional on multivariate polynomials. -/
noncomputable def dirichletExpect (α : Fin (K + 1) → ℝ) :
    MvPolynomial (Fin (K + 1)) ℝ →ₗ[ℝ] ℝ :=
  (Finsupp.linearCombination ℝ (dirichletMonomial α)).comp
    (AddMonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap

theorem dirichletExpect_monomial (α : Fin (K + 1) → ℝ) (m : Fin (K + 1) →₀ ℕ) (c : ℝ) :
    dirichletExpect α (MvPolynomial.monomial m c) = c * dirichletMonomial α m := by
  change Finsupp.linearCombination ℝ (dirichletMonomial α) (Finsupp.single m c) = _
  rw [Finsupp.linearCombination_single]
  rfl

/-- Multivariate polynomial drift for the `(K + 1)`-type Fleming–Viot diffusion with PIM `(θ, ν)`
and symmetric fertility selection `σ`, scaled for `simplexDiffusionOp` (factor `2` on drift). -/
noncomputable def fvPolyDrift (θ : ℝ) (ν : Fin (K + 1) → ℝ)
    (σ : Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ) (i : Fin (K + 1)) :
    MvPolynomial (Fin (K + 1)) ℝ :=
  C θ * (C (ν i) - X i) +
    (2 : ℝ) • (X i * ((∑ b, C (σ i b) * X b) - ∑ a, ∑ b, X a * C (σ a b) * X b))

/-- Standard `(1/2)`-normalized Fleming–Viot polynomial generator on
`MvPolynomial (Fin (K + 1)) ℝ`. -/
noncomputable def fvGeneratorOp (θ : ℝ) (ν : Fin (K + 1) → ℝ)
    (σ : Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ) (f : MvPolynomial (Fin (K + 1)) ℝ) :
    MvPolynomial (Fin (K + 1)) ℝ :=
  (1 / 2 : ℝ) • simplexDiffusionOp (fvPolyDrift θ ν σ) f

theorem simplexDiffusionOp_neutral_monomial (θ : ℝ) (ν : Fin (K + 1) → ℝ)
    (m : Fin (K + 1) →₀ ℕ) :
    let N : ℕ := ∑ k, m k
    simplexDiffusionOp (fvPolyDrift θ ν 0) (MvPolynomial.monomial m 1) =
      (∑ i : Fin (K + 1),
        MvPolynomial.monomial (m - Finsupp.single i 1)
          ((m i : ℝ) * (((m i - 1 : ℕ) : ℝ) + θ * ν i))) -
      MvPolynomial.monomial m (((N * (N - 1) : ℕ) : ℝ) + θ * (N : ℝ)) := by
  classical
  let M : MvPolynomial (Fin (K + 1)) ℝ := MvPolynomial.monomial m 1
  let N : ℕ := ∑ k, m k
  have hE : (∑ i : Fin (K + 1), X i * pderiv i M) = C (N : ℝ) * M := by
    dsimp [M]
    simp_rw [X_mul_pderiv_monomial]
    rw [sum_nsmul_assoc]
    simp only [N, nsmul_eq_mul, C_eq_coe_nat]
  have hEd (i : Fin (K + 1)) :
      pderiv i M + ∑ j, X j * pderiv i (pderiv j M) = C (N : ℝ) * pderiv i M := by
    have he := congrArg (fun p => pderiv i p) hE
    simpa only [map_sum, pderiv_mul, pderiv_C_mul, pderiv_X, Pi.single_apply,
      ite_mul, one_mul, zero_mul, pderiv_C, zero_add, sum_add_distrib,
      sum_ite_eq', Finset.mem_univ, ite_true] using he
  have hHi (i : Fin (K + 1)) :
      (∑ j, X i * X j * pderiv i (pderiv j M)) =
        C (N : ℝ) * (X i * pderiv i M) - X i * pderiv i M := by
    simp_rw [mul_assoc]
    rw [← mul_sum]
    linear_combination X i * hEd i
  have hK : C ((N * (N - 1) : ℕ) : ℝ) =
      C (N : ℝ) * C (N : ℝ) - (C (N : ℝ) : MvPolynomial (Fin (K + 1)) ℝ) := by
    cases N with
    | zero => simp
    | succ n =>
      simp only [Nat.succ_sub_one, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        map_mul, map_add, map_one]
      ring
  have hH : (∑ i, ∑ j, X i * X j * pderiv i (pderiv j M)) =
      C ((N * (N - 1) : ℕ) : ℝ) * M := by
    simp_rw [hHi]
    rw [sum_sub_distrib, ← mul_sum, hE, hK]
    ring
  have hD (i : Fin (K + 1)) :
      X i * pderiv i (pderiv i M) =
        MvPolynomial.monomial (m - Finsupp.single i 1) ((m i : ℝ) * ((m i - 1 : ℕ) : ℝ)) := by
    dsimp [M]
    rw [pderiv_monomial, X_mul_pderiv_monomial]
    simp only [Finsupp.tsub_apply, Finsupp.single_eq_same, smul_monomial, nsmul_eq_mul, one_mul]
    congr 1
    ring
  have hB : (∑ i : Fin (K + 1), fvPolyDrift θ ν 0 i * pderiv i M) =
      (∑ i : Fin (K + 1),
        MvPolynomial.monomial (m - Finsupp.single i 1) ((m i : ℝ) * (θ * ν i))) -
      C (θ * (N : ℝ)) * M := by
    have hdrift (i : Fin (K + 1)) :
        fvPolyDrift θ ν 0 i * pderiv i M =
          MvPolynomial.monomial (m - Finsupp.single i 1) ((m i : ℝ) * (θ * ν i)) -
          C θ * (X i * pderiv i M) := by
      unfold fvPolyDrift
      simp only [Matrix.zero_apply, map_zero, zero_mul, mul_zero, sum_const_zero, sub_zero,
        smul_zero, add_zero, mul_sub, sub_mul]
      congr 1
      · dsimp [M]
        rw [pderiv_monomial, ← map_mul, C_mul_monomial]
        congr 1
        ring
      · ring
    simp_rw [hdrift, sum_sub_distrib, ← mul_sum, hE]
    congr 1
    rw [map_mul, mul_assoc]
  unfold simplexDiffusionOp
  simp only [mul_sub, sub_mul, sum_sub_distrib]
  have hdiag : (∑ i, ∑ j, X i * C (if i = j then (1 : ℝ) else 0) * pderiv i (pderiv j M)) =
      ∑ i, X i * pderiv i (pderiv i M) := by
    apply sum_congr rfl
    intro i _
    simp [apply_ite, ite_mul]
  rw [hdiag, hH, hB]
  simp_rw [hD]
  have hadd :
      (∑ i : Fin (K + 1),
        MvPolynomial.monomial (m - Finsupp.single i 1) ((m i : ℝ) * ((m i - 1 : ℕ) : ℝ))) +
      (∑ i : Fin (K + 1),
        MvPolynomial.monomial (m - Finsupp.single i 1) ((m i : ℝ) * (θ * ν i))) =
      ∑ i : Fin (K + 1),
        MvPolynomial.monomial (m - Finsupp.single i 1)
          ((m i : ℝ) * (((m i - 1 : ℕ) : ℝ) + θ * ν i)) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [← map_add]
    congr 1
    ring
  have hsub : C ((N * (N - 1) : ℕ) : ℝ) * M + C (θ * (N : ℝ)) * M =
      MvPolynomial.monomial m (((N * (N - 1) : ℕ) : ℝ) + θ * (N : ℝ)) := by
    dsimp [M]
    rw [← add_mul, ← map_add, C_mul_monomial, mul_one]
  linear_combination hadd - hsub

/-- Exact neutral Dirichlet(`θ ν`) generator annihilation on every monomial `∏ x_k^{m k}` for
all `K + 1` types, `θ > 0`, and `∑ ν = 1`. -/
theorem dirichletExpect_fvGeneratorOp_zero_monomial {θ : ℝ} (hθ : 0 < θ)
    {ν : Fin (K + 1) → ℝ} (hν : ∑ k, ν k = 1) (m : Fin (K + 1) →₀ ℕ) :
    dirichletExpect (fun k => θ * ν k) (fvGeneratorOp θ ν 0 (MvPolynomial.monomial m 1)) = 0 := by
  let α : Fin (K + 1) → ℝ := fun k => θ * ν k
  have hsumα : ∑ k, α k = θ := by
    dsimp [α]
    rw [← mul_sum, hν, mul_one]
  let N : ℕ := ∑ k, m k
  unfold fvGeneratorOp
  rw [map_smul, simplexDiffusionOp_neutral_monomial θ ν m, map_sub, map_sum,
    dirichletExpect_monomial]
  simp_rw [dirichletExpect_monomial]
  suffices hzero :
      (∑ i : Fin (K + 1),
        ((m i : ℝ) * (((m i - 1 : ℕ) : ℝ) + α i)) *
          dirichletMonomial α (m - Finsupp.single i 1)) =
      (((N * (N - 1) : ℕ) : ℝ) + θ * (N : ℝ)) * dirichletMonomial α m by
    rw [hzero, sub_self, smul_zero]
  cases hN : N with
  | zero =>
    have hm0 (i : Fin (K + 1)) : m i = 0 := by
      have := single_le_sum (f := fun k => m k) (fun _ _ => Nat.zero_le _) (mem_univ i)
      omega
    simp [hm0]
  | succ n =>
    have hden_pos : 0 < rising θ n := rising_pos hθ n
    have hterm (i : Fin (K + 1)) :
        ((m i : ℝ) * (((m i - 1 : ℕ) : ℝ) + α i)) *
          dirichletMonomial α (m - Finsupp.single i 1) =
        (m i : ℝ) * (θ + (n : ℝ)) * dirichletMonomial α m := by
      by_cases hmi : m i = 0
      · simp [hmi]
      · obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hmi
        let m' : Fin (K + 1) →₀ ℕ := m - Finsupp.single i 1
        have hsum_dec : (∑ k : Fin (K + 1), m' k) = n := by
          have h1 : (∑ k : Fin (K + 1), m' k) + 1 = ∑ k, m k := by
            rw [← add_sum_erase univ (fun k => m' k) (mem_univ i),
              ← add_sum_erase univ (fun k => m k) (mem_univ i)]
            have hrest : (∑ k ∈ univ.erase i, m' k) = ∑ k ∈ univ.erase i, m k := by
              apply sum_congr rfl
              intro k hk
              simp [m', (mem_erase.mp hk).1]
            rw [hrest]
            have hmi' : m' i = r := by
              simp [m', hr]
            rw [hmi', hr]
            omega
          omega
        have hprod_dec :
            (∏ k : Fin (K + 1), rising (α k) (m' k)) * (α i + (r : ℝ)) =
              ∏ k : Fin (K + 1), rising (α k) (m k) := by
          rw [← prod_erase_mul univ (fun k => rising (α k) (m' k)) (mem_univ i),
            ← prod_erase_mul univ (fun k => rising (α k) (m k)) (mem_univ i)]
          have hrest : (∏ k ∈ univ.erase i, rising (α k) (m' k)) =
              ∏ k ∈ univ.erase i, rising (α k) (m k) := by
            apply prod_congr rfl
            intro k hk
            congr 1
            simp [m', (mem_erase.mp hk).1]
          rw [hrest, mul_assoc]
          congr 1
          have hmi' : m' i = r := by
            simp [m', hr]
          rw [hmi', hr, rising_succ]
        unfold dirichletMonomial
        change ((m i : ℝ) * (((m i - 1 : ℕ) : ℝ) + α i)) *
          ((∏ k, rising (α k) (m' k)) / rising (∑ k, α k) (∑ k, m' k)) = _
        rw [hsumα, hsum_dec, show ∑ k, m k = n + 1 from hN, rising_succ]
        have htn : θ + (n : ℝ) ≠ 0 := by positivity
        have hsub_eq : ((m i - 1 : ℕ) : ℝ) = (r : ℝ) := by simp [hr]
        rw [hsub_eq]
        rw [← hprod_dec]
        field_simp [hden_pos.ne', htn]
        ring
    simp_rw [hterm, ← sum_mul]
    have hsum_m : (∑ i : Fin (K + 1), (m i : ℝ)) = ((n + 1 : ℕ) : ℝ) := by
      rw [← Nat.cast_sum]
      exact_mod_cast hN
    rw [hsum_m]
    congr 1
    simp only [Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring

/-- Exact neutral Dirichlet(`θ ν`) generator annihilation on EVERY multivariate polynomial
`f : MvPolynomial (Fin (K + 1)) ℝ`, proving stationarity of the `K`-simplex Dirichlet law. -/
theorem dirichletExpect_fvGeneratorOp_zero {θ : ℝ} (hθ : 0 < θ)
    {ν : Fin (K + 1) → ℝ} (hν : ∑ k, ν k = 1) (f : MvPolynomial (Fin (K + 1)) ℝ) :
    dirichletExpect (fun k => θ * ν k) (fvGeneratorOp θ ν 0 f) = 0 := by
  have hlin (p q : MvPolynomial (Fin (K + 1)) ℝ) :
      fvGeneratorOp θ ν 0 (p + q) = fvGeneratorOp θ ν 0 p + fvGeneratorOp θ ν 0 q := by
    unfold fvGeneratorOp simplexDiffusionOp
    simp only [map_add, mul_add, sum_add_distrib, smul_add]
    abel
  have hsmul (c : ℝ) (p : MvPolynomial (Fin (K + 1)) ℝ) :
      fvGeneratorOp θ ν 0 (c • p) = c • fvGeneratorOp θ ν 0 p := by
    unfold fvGeneratorOp simplexDiffusionOp
    simp only [smul_eq_C_mul, pderiv_C_mul, mul_add, mul_sum]
    congr 1
    · apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      ring
    · apply sum_congr rfl
      intro i _
      ring
  rw [f.as_sum]
  induction f.support using Finset.induction_on with
  | empty =>
    simp [fvGeneratorOp, simplexDiffusionOp]
  | @insert a s has ih =>
    rw [sum_insert has, hlin, map_add, ih, add_zero]
    have hmon : MvPolynomial.monomial a (f.coeff a) = f.coeff a • MvPolynomial.monomial a 1 := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [hmon, hsmul, map_smul, dirichletExpect_fvGeneratorOp_zero_monomial hθ hν a, smul_zero]

/-- Projective / lumping consistency of Dirichlet moments: merging the last two types
`K` and `K + 1` in `Dir(α_0, ..., α_{K+1})` reproduces `Dir(α_0, ..., α_{K-1}, α_K + α_{K+1})`
exactly on all moments. -/
theorem dirichletMonomial_merge_last_two (α : Fin (K + 2) → ℝ)
    (m : Fin (K + 1) →₀ ℕ) :
    let α' : Fin (K + 1) → ℝ := Fin.snoc (fun i : Fin K => α i.castSucc.castSucc)
      (α (Fin.castSucc (Fin.last K)) + α (Fin.last (K + 1)))
    (∑ r ∈ range (m (Fin.last K) + 1),
      ((m (Fin.last K)).choose r : ℝ) *
        dirichletMonomial α (Finsupp.equivFunOnFinite.symm
          (Fin.snoc (Fin.snoc (fun i : Fin K => m i.castSucc) r) (m (Fin.last K) - r)))) =
      dirichletMonomial α' m := by
  intro α'
  have hsumα : (∑ k : Fin (K + 2), α k) = ∑ k : Fin (K + 1), α' k := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [α', Fin.snoc_castSucc, Fin.snoc_last]
    ring
  have hterm (r : ℕ) (hr : r ∈ range (m (Fin.last K) + 1)) :
      let m' : Fin (K + 2) →₀ ℕ := Finsupp.equivFunOnFinite.symm
        (Fin.snoc (Fin.snoc (fun i : Fin K => m i.castSucc) r) (m (Fin.last K) - r))
      ((m (Fin.last K)).choose r : ℝ) * dirichletMonomial α m' =
        ((∏ i : Fin K, rising (α i.castSucc.castSucc) (m i.castSucc)) *
          (((m (Fin.last K)).choose r : ℝ) *
            rising (α (Fin.castSucc (Fin.last K))) r *
            rising (α (Fin.last (K + 1))) (m (Fin.last K) - r))) /
          rising (∑ k, α' k) (∑ k, m k) := by
    intro m'
    have hrle : r ≤ m (Fin.last K) := Nat.lt_succ_iff.mp (mem_range.mp hr)
    have hsumm : (∑ k : Fin (K + 2), m' k) = ∑ k : Fin (K + 1), m k := by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [m', Finsupp.coe_equivFunOnFinite_symm, Fin.snoc_castSucc, Fin.snoc_last]
      omega
    have hprod : (∏ k : Fin (K + 2), rising (α k) (m' k)) =
        (∏ i : Fin K, rising (α i.castSucc.castSucc) (m i.castSucc)) *
          rising (α (Fin.castSucc (Fin.last K))) r *
          rising (α (Fin.last (K + 1))) (m (Fin.last K) - r) := by
      rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
      simp only [m', Finsupp.coe_equivFunOnFinite_symm, Fin.snoc_castSucc, Fin.snoc_last]
    unfold dirichletMonomial
    rw [hsumα, hsumm, hprod]
    ring
  rw [sum_congr rfl hterm, ← sum_div, ← mul_sum, ← rising_add]
  unfold dirichletMonomial
  congr 1
  rw [Fin.prod_univ_castSucc]
  simp only [α', Fin.snoc_castSucc, Fin.snoc_last]

/-- Path-law uniqueness for the `(K + 1)`-type Fleming–Viot simplex diffusion with
parent-independent mutation `(θ, ν)` and symmetric fertility selection `σ`, directly via
`simplexDiffusion_polynomialDrift_unique`. -/
theorem fvSimplexDiffusion_unique (θ : ℝ) (ν : Fin (K + 1) → ℝ)
    (σ : Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ)
    {P Q : Measure C(ℝ≥0, Fin (K + 1) → ℝ)}
    (hP : IsProbabilityMeasure P ∧
      (∀ᵐ w ∂P, ∀ t : ℝ≥0, (∀ i, 0 ≤ w t i) ∧ ∑ i, w t i = 1) ∧
      (∀ f : MvPolynomial (Fin (K + 1)) ℝ,
        ∀ s t : ℝ≥0, s ≤ t →
        ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s) →
        ∀ h : (Fin k → Fin (K + 1) → ℝ) →ᵇ ℝ,
          (∫ w, (MvPolynomial.eval (w t) f - MvPolynomial.eval (w s) f -
            ∫ u in (s : ℝ)..t, MvPolynomial.eval (w u.toNNReal)
              (simplexDiffusionOp (fvPolyDrift θ ν σ) f)) *
              h (fun j => w (r j)) ∂P) = 0))
    (hQ : IsProbabilityMeasure Q ∧
      (∀ᵐ w ∂Q, ∀ t : ℝ≥0, (∀ i, 0 ≤ w t i) ∧ ∑ i, w t i = 1) ∧
      (∀ f : MvPolynomial (Fin (K + 1)) ℝ,
        ∀ s t : ℝ≥0, s ≤ t →
        ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s) →
        ∀ h : (Fin k → Fin (K + 1) → ℝ) →ᵇ ℝ,
          (∫ w, (MvPolynomial.eval (w t) f - MvPolynomial.eval (w s) f -
            ∫ u in (s : ℝ)..t, MvPolynomial.eval (w u.toNNReal)
              (simplexDiffusionOp (fvPolyDrift θ ν σ) f)) *
              h (fun j => w (r j)) ∂Q) = 0))
    (hInit : P.map (fun w : C(ℝ≥0, Fin (K + 1) → ℝ) => w 0) =
      Q.map (fun w : C(ℝ≥0, Fin (K + 1) → ℝ) => w 0)) :
    P = Q :=
  simplexDiffusion_polynomialDrift_unique (fvPolyDrift θ ν σ) hP hQ hInit

end Rhone.Diffusion.FlemingViotFertility

