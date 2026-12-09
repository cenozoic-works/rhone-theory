/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Rhone.Diffusion.MullerRatchet.AudiffrenPardouxInfiniteLawBase
public import Rhone.Diffusion.MullerRatchet.AudiffrenPardouxInfiniteSimplex
public import Rhone.Diffusion.MullerRatchet.AudiffrenPardouxTruncated
public import Rhone.Diffusion.Boundary.ContinuousCylinderMaximal
public import Rhone.Diffusion.Polynomial.SimplexPolynomialDriftUniqueness
public import Rhone.Diffusion.PathSpace.VectorContinuousPathMoments

/-!
# Infinite-simplex Audiffren–Pardoux Muller's ratchet diffusion law and Theorem 2 clicking

Source: audiffren_pardoux2013, eq. (1.1), Theorems 1, 2, pp. 2–3. -/

@[expose] public section

namespace Rhone.Diffusion.AudiffrenPardouxInfiniteLaw

open Rhone.Diffusion
open MeasureTheory ProbabilityTheory MvPolynomial Finset Filter Topology Set
open MarkovChain Probability Analysis
open scoped NNReal ENNReal BoundedContinuousFunction Polynomial
open Function

section FellerBranchingClick

private theorem deriv_exp_neg_mul (b z : ℝ) :
    deriv (fun r : ℝ => Real.exp (-b * r)) z = -b * Real.exp (-b * z) := by
  have h1 : HasDerivAt (fun r : ℝ => -b * r) (-b) z := by
    simpa only [mul_one] using (hasDerivAt_id' z).const_mul (-b)
  exact (h1.exp.congr_deriv (by ring)).deriv

private theorem deriv_deriv_exp_neg_mul (b z : ℝ) :
    deriv (deriv (fun r : ℝ => Real.exp (-b * r))) z = b ^ 2 * Real.exp (-b * z) := by
  have heq : deriv (fun r : ℝ => Real.exp (-b * r)) = fun r => -b * Real.exp (-b * r) :=
    funext (deriv_exp_neg_mul b)
  rw [heq]
  have h1 : HasDerivAt (fun r : ℝ => Real.exp (-b * r)) (-b * Real.exp (-b * z)) z := by
    have h2 : HasDerivAt (fun r : ℝ => -b * r) (-b) z := by
      simpa only [mul_one] using (hasDerivAt_id' z).const_mul (-b)
    exact h2.exp.congr_deriv (by ring)
  exact ((h1.const_mul (-b)).congr_deriv (by ring)).deriv

private theorem apZeroCoordOp_exp_neg_mul (K : ℕ) (α lam b : ℝ) (x : Fin (K + 1) → ℝ) :
    apZeroCoordOp K α lam (fun r => Real.exp (-b * r)) x =
      x 0 * (1 - x 0) * b ^ 2 * Real.exp (-b * x 0) +
        MvPolynomial.eval x (apTruncatedDrift K α lam 0) * (-b * Real.exp (-b * x 0)) := by
  unfold apZeroCoordOp
  rw [deriv_exp_neg_mul, deriv_deriv_exp_neg_mul]
  ring

private theorem continuous_apZeroCoordOp_exp_neg_mul (K : ℕ) (α lam b : ℝ) :
    Continuous (apZeroCoordOp K α lam (fun r => Real.exp (-b * r))) := by
  have heq : apZeroCoordOp K α lam (fun r => Real.exp (-b * r)) = fun x =>
      x 0 * (1 - x 0) * b ^ 2 * Real.exp (-b * x 0) +
        MvPolynomial.eval x (apTruncatedDrift K α lam 0) * (-b * Real.exp (-b * x 0)) :=
    funext (apZeroCoordOp_exp_neg_mul K α lam b)
  rw [heq]
  have h0 : Continuous fun x : Fin (K + 1) → ℝ => x 0 := continuous_apply 0
  have hv0 : Continuous fun x : Fin (K + 1) → ℝ => Real.exp (-b * x 0) :=
    Real.continuous_exp.comp (continuous_const.mul h0)
  exact (((h0.mul (continuous_const.sub h0)).mul continuous_const).mul hv0).add
    ((MvPolynomial.continuous_eval _).mul (continuous_const.mul hv0))

private theorem exists_unique_grid_Ioc {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    {u : ℝ} (hu : u ∈ Ioc a b) :
    ∃ k < N, u ∈ Ioc (a + (k : ℝ) / (N : ℝ) * (b - a))
        (a + ((k + 1 : ℕ) : ℝ) / (N : ℝ) * (b - a)) ∧
      ∀ j < N, j ≠ k → u ∉ Ioc (a + (j : ℝ) / (N : ℝ) * (b - a))
        (a + ((j + 1 : ℕ) : ℝ) / (N : ℝ) * (b - a)) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  set t : ℝ := (N : ℝ) * (u - a) / (b - a)
  have htpos : 0 < t := div_pos (mul_pos hNr (sub_pos.mpr hu.1)) hba
  have htleN : t ≤ (N : ℝ) := by
    rw [div_le_iff₀ hba]
    have : u - a ≤ b - a := sub_le_sub_right hu.2 a
    nlinarith
  have hceil_pos : 1 ≤ ⌈t⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr htpos).ne'
  have hceil_le : ⌈t⌉₊ ≤ N := Nat.ceil_le.mpr htleN
  let k : ℕ := ⌈t⌉₊ - 1
  have hk_add : k + 1 = ⌈t⌉₊ := Nat.sub_add_cancel hceil_pos
  have hkN : k < N := by omega
  have hkt : (k : ℝ) < t := by
    by_contra hle
    push Not at hle
    have : ⌈t⌉₊ ≤ k := Nat.ceil_le.mpr hle
    omega
  have htk1 : t ≤ ((k + 1 : ℕ) : ℝ) := by
    rw [hk_add]
    exact Nat.le_ceil t
  have hlo : a + (k : ℝ) / (N : ℝ) * (b - a) < u := by
    have h1 : (k : ℝ) * (b - a) < (N : ℝ) * (u - a) := (lt_div_iff₀ hba).mp hkt
    have h2 : (k : ℝ) / (N : ℝ) * (b - a) < u - a := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hNr]
      linarith
    linarith
  have hhi : u ≤ a + ((k + 1 : ℕ) : ℝ) / (N : ℝ) * (b - a) := by
    have h1 : (N : ℝ) * (u - a) ≤ ((k + 1 : ℕ) : ℝ) * (b - a) := (div_le_iff₀ hba).mp htk1
    have h2 : u - a ≤ ((k + 1 : ℕ) : ℝ) / (N : ℝ) * (b - a) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hNr]
      linarith
    linarith
  refine ⟨k, hkN, ⟨hlo, hhi⟩, fun j _ hjk hjmem => ?_⟩
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · have hle : ((j + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show j + 1 ≤ k by omega)
    have hcmp : a + ((j + 1 : ℕ) : ℝ) / (N : ℝ) * (b - a) ≤ a + (k : ℝ) / (N : ℝ) * (b - a) := by
      have : ((j + 1 : ℕ) : ℝ) / (N : ℝ) ≤ (k : ℝ) / (N : ℝ) :=
        div_le_div_of_nonneg_right hle hNr.le
      nlinarith
    linarith [hjmem.2]
  · have hle : ((k + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show k + 1 ≤ j by omega)
    have hcmp : a + ((k + 1 : ℕ) : ℝ) / (N : ℝ) * (b - a) ≤ a + (j : ℝ) / (N : ℝ) * (b - a) := by
      have : ((k + 1 : ℕ) : ℝ) / (N : ℝ) ≤ (j : ℝ) / (N : ℝ) :=
        div_le_div_of_nonneg_right hle hNr.le
      nlinarith
    linarith [hjmem.1]

private theorem sum_integral_Ioc_grid {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (g : ℕ → ℝ → ℝ)
    (hg : ∀ k < N, IntegrableOn (g k) (Ioc (a + (k : ℝ) / (N : ℝ) * (b - a))
      (a + ((k + 1 : ℕ) : ℝ) / (N : ℝ) * (b - a))) volume) :
    (∑ k ∈ Finset.range N,
      ∫ u in (a + (k : ℝ) / (N : ℝ) * (b - a))..(a + ((k + 1 : ℕ) : ℝ) / (N : ℝ) * (b - a)),
        g k u) =
    ∫ u in Ioc a b, ∑ k ∈ Finset.range N,
      (Ioc (a + (k : ℝ) / (N : ℝ) * (b - a))
        (a + ((k + 1 : ℕ) : ℝ) / (N : ℝ) * (b - a))).indicator (g k) u := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let c : ℕ → ℝ := fun k => a + (k : ℝ) / (N : ℝ) * (b - a)
  have hcle (k : ℕ) : c k ≤ c (k + 1) := by
    dsimp [c]
    have : (k : ℝ) / (N : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (N : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hNr.le
    nlinarith
  have hsub (k : ℕ) (hk : k < N) : Ioc (c k) (c (k + 1)) ⊆ Ioc a b := by
    intro u hu
    refine ⟨lt_of_le_of_lt ?_ hu.1, hu.2.trans ?_⟩
    · dsimp [c]; have : 0 ≤ (k : ℝ) / (N : ℝ) * (b - a) := by positivity
      linarith
    · dsimp [c]
      have h1 : ((k + 1 : ℕ) : ℝ) / (N : ℝ) ≤ 1 :=
        (div_le_one hNr).mpr (by exact_mod_cast (show k + 1 ≤ N by omega))
      nlinarith
  have hterm (k : ℕ) (hk : k ∈ Finset.range N) :
      (∫ u in (c k)..(c (k + 1)), g k u) =
        ∫ u in Ioc a b, (Ioc (c k) (c (k + 1))).indicator (g k) u := by
    rw [intervalIntegral.integral_of_le (hcle k),
      setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr (hsub k (mem_range.mp hk))]
  rw [Finset.sum_congr rfl hterm, ← integral_finsetSum]
  intro k hk
  rw [integrable_indicator_iff measurableSet_Ioc]
  change Integrable (g k) ((volume.restrict (Ioc a b)).restrict (Ioc (c k) (c (k + 1))))
  rw [Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_left.mpr (hsub k (mem_range.mp hk))]
  exact hg k (mem_range.mp hk)

private theorem sum_weighted_increment (W f : ℕ → ℝ) (hW0 : W 0 = 1) (n : ℕ) :
    W n * f n + (∑ i ∈ Finset.range n, (W i - W (i + 1)) * f i) - f 0 =
      ∑ i ∈ Finset.range n, W (i + 1) * (f (i + 1) - f i) := by
  induction n with
  | zero => simp [hW0]
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    linarith

private theorem martingale_zeroCoord_timeDep_exp
    {K : ℕ} {α lam : ℝ} {y : Fin (K + 1) → ℝ} {P : Measure C(ℝ≥0, Fin (K + 1) → ℝ)}
    (hP : IsAPTruncatedDiffusionLaw K α lam y P)
    (t0 : ℝ≥0) (β β' : ℝ → ℝ)
    (hβd : ∀ u ∈ Icc (0 : ℝ) (t0 : ℝ), HasDerivAt β (β' u) u)
    (hβc : ContinuousOn β (Icc (0 : ℝ) (t0 : ℝ)))
    (hβ'c : ContinuousOn β' (Icc (0 : ℝ) (t0 : ℝ)))
    (s t : ℝ≥0) (hst : s ≤ t) (ht0 : t ≤ t0)
    (m : ℕ) (r : Fin m → ℝ≥0) (hr : ∀ j, r j ≤ s)
    (h : (Fin m → Fin (K + 1) → ℝ) →ᵇ ℝ) :
    let v : ℝ → ℝ → ℝ := fun u z => Real.exp (-β u * z)
    let A : ℝ → (Fin (K + 1) → ℝ) → ℝ := fun u x =>
      (-β' u * x 0 * v u (x 0)) + apZeroCoordOp K α lam (v u) x
    (∫ w, (v (t : ℝ) (w t 0) - v (s : ℝ) (w s 0) -
      ∫ u in (s : ℝ)..(t : ℝ), A u (w u.toNNReal)) * h (fun j => w (r j)) ∂P) = 0 := by
  intro v A
  let _ := hP.isProbabilityMeasure
  rcases eq_or_lt_of_le hst with rfl | hlt
  · simp
  let E := C(ℝ≥0, Fin (K + 1) → ℝ)
  let H : E → ℝ := fun w => h (fun j => w (r j))
  have hHc : Continuous H := h.continuous.comp (continuous_pi fun j => continuous_eval_const _)
  have hHb : ∀ w : E, ‖H w‖ ≤ ‖h‖ := fun w => h.norm_coe_le_norm _
  have hstR : (s : ℝ) < (t : ℝ) := hlt
  have hstLeR : (s : ℝ) ≤ (t : ℝ) := hst
  have hvc : ContinuousOn (fun p : ℝ × ℝ => v p.1 p.2) (Icc (0 : ℝ) (t0 : ℝ) ×ˢ Icc (0 : ℝ) 1) :=
    Real.continuous_exp.comp_continuousOn
      ((hβc.comp continuousOn_fst (fun p hp => hp.1)).neg.mul continuousOn_snd)
  obtain ⟨Bβ, hBβ⟩ := isCompact_Icc.exists_bound_of_continuousOn hβc
  obtain ⟨Bβ', hBβ'⟩ := isCompact_Icc.exists_bound_of_continuousOn hβ'c
  obtain ⟨Bv, hBv⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hvc
  obtain ⟨Bb, hBb⟩ := (isCompact_loadSimplex K).exists_bound_of_continuousOn
    (MvPolynomial.continuous_eval (apTruncatedDrift K α lam 0)).continuousOn
  have hvBd (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) (t0 : ℝ)) (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) :
      |v τ z| ≤ |Bv| := by
    have := (hBv (τ, z) ⟨hτ, hz⟩).trans (le_abs_self Bv)
    rwa [Real.norm_eq_abs] at this
  have hβBd (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) (t0 : ℝ)) : |β τ| ≤ |Bβ| := by
    have := (hBβ τ hτ).trans (le_abs_self Bβ)
    rwa [Real.norm_eq_abs] at this
  have hβ'Bd (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) (t0 : ℝ)) : |β' τ| ≤ |Bβ'| := by
    have := (hBβ' τ hτ).trans (le_abs_self Bβ')
    rwa [Real.norm_eq_abs] at this
  have hopBd (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) (t0 : ℝ)) (x : Fin (K + 1) → ℝ)
      (hx : x ∈ loadSimplex K) :
      |apZeroCoordOp K α lam (v τ) x| ≤ (|Bβ| ^ 2 + |Bb| * |Bβ|) * |Bv| := by
    have h0 : x 0 ∈ Icc (0 : ℝ) 1 := loadSimplex_subset_cube K hx 0 (mem_univ 0)
    have hprod : 0 ≤ x 0 * (1 - x 0) := mul_nonneg h0.1 (sub_nonneg.mpr h0.2)
    have hprod1 : x 0 * (1 - x 0) ≤ 1 := by nlinarith [sq_nonneg (x 0)]
    have hbx : |MvPolynomial.eval x (apTruncatedDrift K α lam 0)| ≤ |Bb| := by
      have := (hBb x hx).trans (le_abs_self Bb)
      rwa [Real.norm_eq_abs] at this
    rw [apZeroCoordOp_exp_neg_mul]
    refine (abs_add_le _ _).trans ?_
    have t1 : |x 0 * (1 - x 0) * (β τ) ^ 2 * v τ (x 0)| ≤ |Bβ| ^ 2 * |Bv| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hprod, abs_pow]
      have ha : x 0 * (1 - x 0) * |β τ| ^ 2 ≤ |Bβ| ^ 2 := by
        have hsq : |β τ| ^ 2 ≤ |Bβ| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hβBd τ hτ) 2
        exact (mul_le_mul hprod1 hsq (sq_nonneg _) zero_le_one).trans_eq (one_mul _)
      exact mul_le_mul ha (hvBd τ hτ (x 0) h0) (abs_nonneg _) (sq_nonneg _)
    have t2 : |MvPolynomial.eval x (apTruncatedDrift K α lam 0) * (-β τ * v τ (x 0))| ≤
        |Bb| * |Bβ| * |Bv| := by
      rw [abs_mul, abs_mul, abs_neg]
      have ha : |β τ| * |v τ (x 0)| ≤ |Bβ| * |Bv| :=
        mul_le_mul (hβBd τ hτ) (hvBd τ hτ (x 0) h0) (abs_nonneg _) (abs_nonneg _)
      exact (mul_le_mul hbx ha (by positivity) (abs_nonneg _)).trans_eq (by ring)
    linarith
  have hdtBd (u : ℝ) (hu : u ∈ Icc (0 : ℝ) (t0 : ℝ)) (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) :
      |-β' u * z * v u z| ≤ |Bβ'| * |Bv| := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hz.1]
    have h1 : |β' u| * z ≤ |Bβ'| :=
      (mul_le_mul (hβ'Bd u hu) hz.2 hz.1 (abs_nonneg _)).trans_eq (mul_one _)
    exact mul_le_mul h1 (hvBd u hu z hz) (abs_nonneg _) (abs_nonneg _)
  let Ctot : ℝ := |Bβ'| * |Bv| + (|Bβ| ^ 2 + |Bb| * |Bβ|) * |Bv|
  have hCtot0 : 0 ≤ Ctot := by dsimp [Ctot]; positivity
  have hABd (u : ℝ) (hu : u ∈ Icc (0 : ℝ) (t0 : ℝ)) (x : Fin (K + 1) → ℝ)
      (hx : x ∈ loadSimplex K) : |A u x| ≤ Ctot := by
    have h0 : x 0 ∈ Icc (0 : ℝ) 1 := loadSimplex_subset_cube K hx 0 (mem_univ 0)
    exact (abs_add_le _ _).trans (add_le_add (hdtBd u hu (x 0) h0) (hopBd u hu x hx))
  have hAcOn : ContinuousOn (fun p : ℝ × (Fin (K + 1) → ℝ) => A p.1 p.2)
      (Icc (0 : ℝ) (t0 : ℝ) ×ˢ loadSimplex K) := by
    have heq : (fun p : ℝ × (Fin (K + 1) → ℝ) => A p.1 p.2) = fun p =>
        (-β' p.1 * p.2 0 * v p.1 (p.2 0)) +
          (p.2 0 * (1 - p.2 0) * (β p.1) ^ 2 * v p.1 (p.2 0) +
            MvPolynomial.eval p.2 (apTruncatedDrift K α lam 0) * (-β p.1 * v p.1 (p.2 0))) := by
      ext p; dsimp only [A]; rw [apZeroCoordOp_exp_neg_mul]
    rw [heq]
    have hx0c : ContinuousOn (fun p : ℝ × (Fin (K + 1) → ℝ) => p.2 0)
        (Icc (0 : ℝ) (t0 : ℝ) ×ˢ loadSimplex K) :=
      ((continuous_apply 0).comp continuous_snd).continuousOn
    have hβ1 : ContinuousOn (fun p : ℝ × (Fin (K + 1) → ℝ) => β p.1)
        (Icc (0 : ℝ) (t0 : ℝ) ×ˢ loadSimplex K) :=
      hβc.comp continuousOn_fst (fun p hp => hp.1)
    have hβ'1 : ContinuousOn (fun p : ℝ × (Fin (K + 1) → ℝ) => β' p.1)
        (Icc (0 : ℝ) (t0 : ℝ) ×ˢ loadSimplex K) :=
      hβ'c.comp continuousOn_fst (fun p hp => hp.1)
    have hv1 : ContinuousOn (fun p : ℝ × (Fin (K + 1) → ℝ) => v p.1 (p.2 0))
        (Icc (0 : ℝ) (t0 : ℝ) ×ˢ loadSimplex K) :=
      Real.continuous_exp.comp_continuousOn (hβ1.neg.mul hx0c)
    have hbc : ContinuousOn (fun p : ℝ × (Fin (K + 1) → ℝ) =>
        MvPolynomial.eval p.2 (apTruncatedDrift K α lam 0))
        (Icc (0 : ℝ) (t0 : ℝ) ×ˢ loadSimplex K) :=
      ((MvPolynomial.continuous_eval _).comp continuous_snd).continuousOn
    exact ((hβ'1.neg.mul hx0c).mul hv1).add
      ((((hx0c.mul (continuousOn_const.sub hx0c)).mul (hβ1.pow 2)).mul hv1).add
        (hbc.mul (hβ1.neg.mul hv1)))
  have hvi (τ : ℝ≥0) (hτ : τ ≤ t0) : Integrable (fun w : E => v (τ : ℝ) (w τ 0) * H w) P := by
    have hcont : Continuous fun w : E => v (τ : ℝ) (w τ 0) * H w :=
      ((Real.continuous_exp.comp (continuous_const.mul ((continuous_apply 0).comp
        (continuous_eval_const τ)))).mul hHc)
    refine Integrable.of_bound hcont.aestronglyMeasurable (|Bv| * ‖h‖) ?_
    filter_upwards [hP.mem_ae] with w hw
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul (hvBd τ ⟨τ.coe_nonneg, hτ⟩ _ (loadSimplex_subset_cube K (hw τ) 0 (mem_univ 0)))
      (hHb w) (norm_nonneg _) (abs_nonneg _)
  let grid (n k : ℕ) : ℝ≥0 :=
    ⟨(s : ℝ) + (k : ℝ) / ((n + 1 : ℕ) : ℝ) * ((t : ℝ) - (s : ℝ)), by
      have : 0 ≤ (k : ℝ) / ((n + 1 : ℕ) : ℝ) * ((t : ℝ) - (s : ℝ)) := by
        have hsub : 0 ≤ (t : ℝ) - (s : ℝ) := sub_nonneg.mpr hstLeR
        positivity
      linarith [s.coe_nonneg]⟩
  have hgrid_val (n k : ℕ) :
      (grid n k : ℝ) = (s : ℝ) + (k : ℝ) / ((n + 1 : ℕ) : ℝ) * ((t : ℝ) - (s : ℝ)) := rfl
  have hgrid0 (n : ℕ) : grid n 0 = s := by
    apply NNReal.eq; rw [hgrid_val]; simp
  have hgridN (n : ℕ) : grid n (n + 1) = t := by
    apply NNReal.eq; rw [hgrid_val]
    have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hne]; ring
  have hgrid_le (n k : ℕ) : grid n k ≤ grid n (k + 1) := by
    change (grid n k : ℝ) ≤ (grid n (k + 1) : ℝ)
    rw [hgrid_val, hgrid_val]
    have hsub : 0 ≤ (t : ℝ) - (s : ℝ) := sub_nonneg.mpr hstLeR
    have h1 : (k : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (by positivity)
    nlinarith
  have hgrid_ge_s (n k : ℕ) : s ≤ grid n k := by
    change (s : ℝ) ≤ (grid n k : ℝ)
    rw [hgrid_val]
    have hsub : 0 ≤ (t : ℝ) - (s : ℝ) := sub_nonneg.mpr hstLeR
    have : 0 ≤ (k : ℝ) / ((n + 1 : ℕ) : ℝ) * ((t : ℝ) - (s : ℝ)) := by positivity
    linarith
  have hgrid_le_t (n k : ℕ) (hk : k ≤ n + 1) : grid n k ≤ t := by
    change (grid n k : ℝ) ≤ (t : ℝ)
    rw [hgrid_val]
    have hsub : 0 ≤ (t : ℝ) - (s : ℝ) := sub_nonneg.mpr hstLeR
    have h1 : (k : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by exact_mod_cast hk)
    nlinarith
  have hsubIcc (n k : ℕ) (hk : k < n + 1) :
      Icc (grid n k : ℝ) (grid n (k + 1) : ℝ) ⊆ Icc (0 : ℝ) (t0 : ℝ) :=
    fun u hu => ⟨(grid n k).coe_nonneg.trans hu.1,
      hu.2.trans ((hgrid_le_t n (k + 1) (by omega)).trans ht0)⟩
  have hintDt (n k : ℕ) (hk : k < n + 1) (w : E) :
      IntervalIntegrable
        (fun u : ℝ => -β' u * w (grid n (k + 1)) 0 * v u (w (grid n (k + 1)) 0))
        volume (grid n k : ℝ) (grid n (k + 1) : ℝ) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (show (grid n k : ℝ) ≤ grid n (k + 1) from hgrid_le n k)]
    exact (((hβ'c.mono (hsubIcc n k hk)).neg.mul continuousOn_const).mul
      (Real.continuous_exp.comp_continuousOn
        ((hβc.mono (hsubIcc n k hk)).neg.mul continuousOn_const)))
  have hftcPiece (n k : ℕ) (hk : k < n + 1) (w : E) :
      v (grid n (k + 1) : ℝ) (w (grid n (k + 1)) 0) -
        v (grid n k : ℝ) (w (grid n (k + 1)) 0) =
      ∫ u in (grid n k : ℝ)..(grid n (k + 1) : ℝ),
        (-β' u * w (grid n (k + 1)) 0 * v u (w (grid n (k + 1)) 0)) := by
    have hderiv : ∀ u ∈ uIcc (grid n k : ℝ) (grid n (k + 1) : ℝ),
        HasDerivAt (fun x : ℝ => v x (w (grid n (k + 1)) 0))
          (-β' u * w (grid n (k + 1)) 0 * v u (w (grid n (k + 1)) 0)) u := by
      intro u hu
      rw [uIcc_of_le (show (grid n k : ℝ) ≤ grid n (k + 1) from hgrid_le n k)] at hu
      exact (((hβd u (hsubIcc n k hk hu)).neg.mul_const _).exp).congr_deriv (by dsimp [v]; ring)
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hintDt n k hk w)).symm
  have hpieceCont (n k : ℕ) (hk : k < n + 1) (w : E) :
      ContinuousOn
        (fun u : ℝ => (-β' u * w (grid n (k + 1)) 0 * v u (w (grid n (k + 1)) 0)) +
          apZeroCoordOp K α lam (v (grid n k : ℝ)) (w u.toNNReal))
        (Icc (grid n k : ℝ) (grid n (k + 1) : ℝ)) :=
    (((hβ'c.mono (hsubIcc n k hk)).neg.mul continuousOn_const).mul
      (Real.continuous_exp.comp_continuousOn
        ((hβc.mono (hsubIcc n k hk)).neg.mul continuousOn_const))).add
      ((continuous_apZeroCoordOp_exp_neg_mul K α lam _).comp
        (w.continuous.comp continuous_real_toNNReal)).continuousOn
  have hpieceIntEq (n k : ℕ) (hk : k < n + 1) (w : E) :
      (∫ u in (grid n k : ℝ)..(grid n (k + 1) : ℝ),
        ((-β' u * w (grid n (k + 1)) 0 * v u (w (grid n (k + 1)) 0)) +
          apZeroCoordOp K α lam (v (grid n k : ℝ)) (w u.toNNReal))) =
      (v (grid n (k + 1) : ℝ) (w (grid n (k + 1)) 0) -
        v (grid n k : ℝ) (w (grid n (k + 1)) 0)) +
      ∫ u in (grid n k : ℝ)..(grid n (k + 1) : ℝ),
        apZeroCoordOp K α lam (v (grid n k : ℝ)) (w u.toNNReal) := by
    have hint2 : IntervalIntegrable
        (fun u : ℝ => apZeroCoordOp K α lam (v (grid n k : ℝ)) (w u.toNNReal))
        volume (grid n k : ℝ) (grid n (k + 1) : ℝ) :=
      ((continuous_apZeroCoordOp_exp_neg_mul K α lam _).comp
        (w.continuous.comp continuous_real_toNNReal)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add (hintDt n k hk w) hint2, ← hftcPiece n k hk w]
  have hIpiece (n k : ℕ) (hk : k < n + 1) :
      Integrable (fun w : E =>
        (∫ u in (grid n k : ℝ)..(grid n (k + 1) : ℝ),
          ((-β' u * w (grid n (k + 1)) 0 * v u (w (grid n (k + 1)) 0)) +
            apZeroCoordOp K α lam (v (grid n k : ℝ)) (w u.toNNReal))) * H w) P := by
    have hk1t0 : grid n (k + 1) ≤ t0 := (hgrid_le_t n (k + 1) (by omega)).trans ht0
    have hkt0 : grid n k ≤ t0 := (hgrid_le n k).trans hk1t0
    have heq : (fun w : E =>
        (∫ u in (grid n k : ℝ)..(grid n (k + 1) : ℝ),
          ((-β' u * w (grid n (k + 1)) 0 * v u (w (grid n (k + 1)) 0)) +
            apZeroCoordOp K α lam (v (grid n k : ℝ)) (w u.toNNReal))) * H w) =
        fun w => (v (grid n (k + 1) : ℝ) (w (grid n (k + 1)) 0) -
            v (grid n k : ℝ) (w (grid n (k + 1)) 0)) * H w +
          (∫ u in (grid n k : ℝ)..(grid n (k + 1) : ℝ),
            apZeroCoordOp K α lam (v (grid n k : ℝ)) (w u.toNNReal)) * H w := by
      ext w; rw [hpieceIntEq n k hk w]; ring
    rw [heq]
    have hIftc : Integrable (fun w : E =>
        (v (grid n (k + 1) : ℝ) (w (grid n (k + 1)) 0) -
          v (grid n k : ℝ) (w (grid n (k + 1)) 0)) * H w) P := by
      have hcont : Continuous fun w : E =>
          (v (grid n (k + 1) : ℝ) (w (grid n (k + 1)) 0) -
            v (grid n k : ℝ) (w (grid n (k + 1)) 0)) * H w :=
        ((Real.continuous_exp.comp (continuous_const.mul ((continuous_apply 0).comp
          (continuous_eval_const _)))).sub (Real.continuous_exp.comp (continuous_const.mul
          ((continuous_apply 0).comp (continuous_eval_const _))))).mul hHc
      refine Integrable.of_bound hcont.aestronglyMeasurable ((2 * |Bv|) * ‖h‖) ?_
      filter_upwards [hP.mem_ae] with w hw
      have h0 := loadSimplex_subset_cube K (hw (grid n (k + 1))) 0 (mem_univ 0)
      rw [norm_mul, Real.norm_eq_abs]
      refine mul_le_mul ((abs_sub _ _).trans ?_) (hHb w) (norm_nonneg _) (by positivity)
      linarith [hvBd _ ⟨(grid n (k + 1)).coe_nonneg, hk1t0⟩ _ h0,
        hvBd _ ⟨(grid n k).coe_nonneg, hkt0⟩ _ h0]
    have hIop : Integrable (fun w : E =>
        (∫ u in (grid n k : ℝ)..(grid n (k + 1) : ℝ),
          apZeroCoordOp K α lam (v (grid n k : ℝ)) (w u.toNNReal)) * H w) P := by
      have hJc : Continuous fun w : E =>
          ∫ u in (grid n k : ℝ)..(grid n (k + 1) : ℝ),
            apZeroCoordOp K α lam (v (grid n k : ℝ)) (w u.toNNReal) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun (w : E) (u : ℝ) => apZeroCoordOp K α lam (v (grid n k : ℝ)) (w u.toNNReal))
          ((continuous_apZeroCoordOp_exp_neg_mul K α lam _).comp (continuous_eval.comp
            (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd)))) _ _
      refine Integrable.of_bound (hJc.mul hHc).aestronglyMeasurable
        (((|Bβ| ^ 2 + |Bb| * |Bβ|) * |Bv|) * |(grid n (k + 1) : ℝ) - grid n k| * ‖h‖) ?_
      filter_upwards [hP.mem_ae] with w hw
      rw [norm_mul]
      exact mul_le_mul
        (intervalIntegral.norm_integral_le_of_norm_le_const fun u _ => by
          rw [Real.norm_eq_abs]
          exact hopBd _ ⟨(grid n k).coe_nonneg, hkt0⟩ _ (hw _))
        (hHb w) (norm_nonneg _) (by positivity)
    exact hIftc.add hIop
  let Ψ (n : ℕ) (w : E) (u : ℝ) : ℝ :=
    ∑ k ∈ Finset.range (n + 1),
      (Ioc (grid n k : ℝ) (grid n (k + 1) : ℝ)).indicator
        (fun u => (-β' u * w (grid n (k + 1)) 0 * v u (w (grid n (k + 1)) 0)) +
          apZeroCoordOp K α lam (v (grid n k : ℝ)) (w u.toNNReal)) u
  have hΨmeas_u (n : ℕ) (w : E) :
      AEStronglyMeasurable (Ψ n w) (volume.restrict (Ioc (s : ℝ) (t : ℝ))) := by
    refine Finset.aestronglyMeasurable_fun_sum _ fun k hk => ?_
    rw [aestronglyMeasurable_indicator_iff measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc]
    exact ((hpieceCont n k (mem_range.mp hk) w).aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono (Set.inter_subset_left.trans Set.Ioc_subset_Icc_self) le_rfl)
  have hΨptBd (n : ℕ) (w : E) (hw : ∀ r : ℝ≥0, w r ∈ loadSimplex K)
      (u : ℝ) (hu : u ∈ Ioc (s : ℝ) (t : ℝ)) : |Ψ n w u| ≤ Ctot := by
    obtain ⟨k, hkN, hku, huniq⟩ := exists_unique_grid_Ioc hstR (Nat.succ_pos n) hu
    have hval : Ψ n w u =
        (-β' u * w (grid n (k + 1)) 0 * v u (w (grid n (k + 1)) 0)) +
          apZeroCoordOp K α lam (v (grid n k : ℝ)) (w u.toNNReal) := by
      dsimp only [Ψ]
      rw [Finset.sum_eq_single k]
      · exact Set.indicator_of_mem hku _
      · intro j hj hjk
        exact Set.indicator_of_notMem (huniq j (mem_range.mp hj) hjk) _
      · intro hmem; exact absurd (mem_range.mpr hkN) hmem
    rw [hval]
    have huI : u ∈ Icc (0 : ℝ) (t0 : ℝ) := ⟨s.coe_nonneg.trans hu.1.le, hu.2.trans ht0⟩
    have hkt0 : grid n k ≤ t0 := (hgrid_le_t n k (by omega)).trans ht0
    have h0 := loadSimplex_subset_cube K (hw (grid n (k + 1))) 0 (mem_univ 0)
    exact (abs_add_le _ _).trans (add_le_add (hdtBd u huI _ h0)
      (hopBd _ ⟨(grid n k).coe_nonneg, hkt0⟩ _ (hw _)))
  have hΨsum (n : ℕ) (w : E) :
      (∑ k ∈ Finset.range (n + 1),
        ∫ u in (grid n k : ℝ)..(grid n (k + 1) : ℝ),
          ((-β' u * w (grid n (k + 1)) 0 * v u (w (grid n (k + 1)) 0)) +
            apZeroCoordOp K α lam (v (grid n k : ℝ)) (w u.toNNReal))) =
      ∫ u in Ioc (s : ℝ) (t : ℝ), Ψ n w u :=
    sum_integral_Ioc_grid hstR (Nat.succ_pos n) _ fun k hk =>
      (hpieceCont n k hk w).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hΨeq (n : ℕ) :
      (∫ w, (v (t : ℝ) (w t 0) - v (s : ℝ) (w s 0)) * H w ∂P) =
        ∫ w, (∫ u in Ioc (s : ℝ) (t : ℝ), Ψ n w u) * H w ∂P := by
    have hstep (k : ℕ) (hk : k < n + 1) :
        (∫ w, (v (grid n (k + 1) : ℝ) (w (grid n (k + 1)) 0) -
            v (grid n k : ℝ) (w (grid n k) 0)) * H w ∂P) =
          ∫ w, (∫ u in (grid n k : ℝ)..(grid n (k + 1) : ℝ),
            ((-β' u * w (grid n (k + 1)) 0 * v u (w (grid n (k + 1)) 0)) +
              apZeroCoordOp K α lam (v (grid n k : ℝ)) (w u.toNNReal))) * H w ∂P := by
      have hk1t0 : grid n (k + 1) ≤ t0 := (hgrid_le_t n (k + 1) (by omega)).trans ht0
      have hkt0 : grid n k ≤ t0 := (hgrid_le n k).trans hk1t0
      have hvC : ContDiff ℝ 2 (v (grid n k : ℝ)) := by dsimp [v]; fun_prop
      have hm := hP.martingale_zeroCoord_contDiff hvC (grid n k) (grid n (k + 1))
        (hgrid_le n k) m r (fun j => (hr j).trans (hgrid_ge_s n k)) h
      have hI1 : Integrable (fun w : E =>
          (v (grid n (k + 1) : ℝ) (w (grid n (k + 1)) 0) -
            v (grid n k : ℝ) (w (grid n k) 0)) * H w) P := by
        have heq : (fun w : E => (v (grid n (k + 1) : ℝ) (w (grid n (k + 1)) 0) -
            v (grid n k : ℝ) (w (grid n k) 0)) * H w) =
            fun w => v (grid n (k + 1) : ℝ) (w (grid n (k + 1)) 0) * H w -
              v (grid n k : ℝ) (w (grid n k) 0) * H w := by ext w; ring
        rw [heq]
        exact (hvi _ hk1t0).sub (hvi _ hkt0)
      have hcomb (w : E) :
          (v (grid n (k + 1) : ℝ) (w (grid n (k + 1)) 0) -
              v (grid n k : ℝ) (w (grid n k) 0)) * H w -
            (∫ u in (grid n k : ℝ)..(grid n (k + 1) : ℝ),
              ((-β' u * w (grid n (k + 1)) 0 * v u (w (grid n (k + 1)) 0)) +
                apZeroCoordOp K α lam (v (grid n k : ℝ)) (w u.toNNReal))) * H w =
          (v (grid n k : ℝ) (w (grid n (k + 1)) 0) - v (grid n k : ℝ) (w (grid n k) 0) -
            ∫ u in (grid n k : ℝ)..(grid n (k + 1) : ℝ),
              apZeroCoordOp K α lam (v (grid n k : ℝ)) (w u.toNNReal)) * H w := by
        rw [hpieceIntEq n k hk w]; ring
      have hzero : (∫ w, ((v (grid n (k + 1) : ℝ) (w (grid n (k + 1)) 0) -
          v (grid n k : ℝ) (w (grid n k) 0)) * H w -
          (∫ u in (grid n k : ℝ)..(grid n (k + 1) : ℝ),
            ((-β' u * w (grid n (k + 1)) 0 * v u (w (grid n (k + 1)) 0)) +
              apZeroCoordOp K α lam (v (grid n k : ℝ)) (w u.toNNReal))) * H w) ∂P) = 0 := by
        simp_rw [hcomb]; exact hm
      rw [integral_sub hI1 (hIpiece n k hk)] at hzero
      linarith
    have hsum := Finset.sum_congr (s₁ := Finset.range (n + 1)) rfl fun k hk =>
      hstep k (mem_range.mp hk)
    have hL : (∑ k ∈ Finset.range (n + 1),
        ∫ w, (v (grid n (k + 1) : ℝ) (w (grid n (k + 1)) 0) -
          v (grid n k : ℝ) (w (grid n k) 0)) * H w ∂P) =
        ∫ w, (v (t : ℝ) (w t 0) - v (s : ℝ) (w s 0)) * H w ∂P := by
      rw [← integral_finsetSum]
      · refine integral_congr_ae (Eventually.of_forall fun w => ?_)
        dsimp only
        rw [← Finset.sum_mul, Finset.sum_range_sub (fun k => v (grid n k : ℝ) (w (grid n k) 0)),
          hgrid0, hgridN]
      · intro k hk
        have hk' := mem_range.mp hk
        have hk1t0 : grid n (k + 1) ≤ t0 := (hgrid_le_t n (k + 1) (by omega)).trans ht0
        have hkt0 : grid n k ≤ t0 := (hgrid_le n k).trans hk1t0
        have heq : (fun w : E => (v (grid n (k + 1) : ℝ) (w (grid n (k + 1)) 0) -
            v (grid n k : ℝ) (w (grid n k) 0)) * H w) =
            fun w => v (grid n (k + 1) : ℝ) (w (grid n (k + 1)) 0) * H w -
              v (grid n k : ℝ) (w (grid n k) 0) * H w := by ext w; ring
        rw [heq]
        exact (hvi _ hk1t0).sub (hvi _ hkt0)
    have hR : (∑ k ∈ Finset.range (n + 1),
        ∫ w, (∫ u in (grid n k : ℝ)..(grid n (k + 1) : ℝ),
          ((-β' u * w (grid n (k + 1)) 0 * v u (w (grid n (k + 1)) 0)) +
            apZeroCoordOp K α lam (v (grid n k : ℝ)) (w u.toNNReal))) * H w ∂P) =
        ∫ w, (∫ u in Ioc (s : ℝ) (t : ℝ), Ψ n w u) * H w ∂P := by
      rw [← integral_finsetSum _ fun k hk => hIpiece n k (mem_range.mp hk)]
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      dsimp only
      rw [← Finset.sum_mul, hΨsum n w]
    rw [← hL, ← hR, hsum]
  have hΨlim_w : ∀ᵐ w ∂P,
      Tendsto (fun n => (∫ u in Ioc (s : ℝ) (t : ℝ), Ψ n w u) * H w) atTop
        (𝓝 ((∫ u in Ioc (s : ℝ) (t : ℝ), A u (w u.toNNReal)) * H w)) := by
    filter_upwards [hP.mem_ae] with w hw
    refine Tendsto.mul_const (H w) ?_
    refine tendsto_integral_of_dominated_convergence (fun _ : ℝ => Ctot)
      (fun n => hΨmeas_u n w) (integrable_const Ctot)
      (fun n => ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => by
        rw [Real.norm_eq_abs]; exact hΨptBd n w hw u hu) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => ?_
    have huI : u ∈ Icc (0 : ℝ) (t0 : ℝ) := ⟨s.coe_nonneg.trans hu.1.le, hu.2.trans ht0⟩
    choose kSeq hkN hkMem hkUniq using fun n => exists_unique_grid_Ioc hstR (Nat.succ_pos n) hu
    have hΨval (n : ℕ) : Ψ n w u =
        (-β' u * w (grid n (kSeq n + 1)) 0 * v u (w (grid n (kSeq n + 1)) 0)) +
          apZeroCoordOp K α lam (v (grid n (kSeq n) : ℝ)) (w u.toNNReal) := by
      dsimp only [Ψ]
      rw [Finset.sum_eq_single (kSeq n)]
      · exact Set.indicator_of_mem (hkMem n) _
      · intro j hj hjk
        exact Set.indicator_of_notMem (hkUniq n j (mem_range.mp hj) hjk) _
      · intro hmem; exact absurd (mem_range.mpr (hkN n)) hmem
    simp_rw [hΨval]
    have hstep_lim : Tendsto (fun n : ℕ => ((t : ℝ) - (s : ℝ)) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ((t : ℝ) - (s : ℝ))
      simpa only [mul_one_div, mul_zero] using h1
    have hgk_lim : Tendsto (fun n => (grid n (kSeq n) : ℝ)) atTop (𝓝 u) := by
      refine tendsto_iff_dist_tendsto_zero.mpr
        (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hstep_lim)
      have hlt1 : (grid n (kSeq n) : ℝ) < u := (hkMem n).1
      have hle2 : u ≤ (grid n (kSeq n + 1) : ℝ) := (hkMem n).2
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hlt1), neg_sub]
      have hdiff : (grid n (kSeq n + 1) : ℝ) - (grid n (kSeq n) : ℝ) =
          ((t : ℝ) - (s : ℝ)) / ((n : ℝ) + 1) := by
        rw [hgrid_val, hgrid_val]; push_cast; ring
      linarith
    have hgk1_lim : Tendsto (fun n => (grid n (kSeq n + 1) : ℝ)) atTop (𝓝 u) := by
      refine tendsto_iff_dist_tendsto_zero.mpr
        (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hstep_lim)
      have hlt1 : (grid n (kSeq n) : ℝ) < u := (hkMem n).1
      have hle2 : u ≤ (grid n (kSeq n + 1) : ℝ) := (hkMem n).2
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle2)]
      have hdiff : (grid n (kSeq n + 1) : ℝ) - (grid n (kSeq n) : ℝ) =
          ((t : ℝ) - (s : ℝ)) / ((n : ℝ) + 1) := by
        rw [hgrid_val, hgrid_val]; push_cast; ring
      linarith
    have hgk1_nn : Tendsto (fun n => grid n (kSeq n + 1)) atTop (𝓝 u.toNNReal) := by
      have := continuous_real_toNNReal.continuousAt.tendsto.comp hgk1_lim
      simpa only [Function.comp_def, Real.toNNReal_coe] using this
    have hw1_lim : Tendsto (fun n => w (grid n (kSeq n + 1)) 0) atTop (𝓝 (w u.toNNReal 0)) :=
      ((continuous_apply 0).comp w.continuous).continuousAt.tendsto.comp hgk1_nn
    have hβ_lim : Tendsto (fun n => β (grid n (kSeq n) : ℝ)) atTop (𝓝 (β u)) := by
      have hmemI : ∀ n, (grid n (kSeq n) : ℝ) ∈ Icc (0 : ℝ) (t0 : ℝ) := fun n =>
        ⟨(grid n (kSeq n)).coe_nonneg, (hgrid_le_t n (kSeq n) (by have := hkN n; omega)).trans ht0⟩
      exact (hβc u huI).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        hgk_lim (Eventually.of_forall hmemI))
    have ht1 : Tendsto (fun n => -β' u * w (grid n (kSeq n + 1)) 0 *
          v u (w (grid n (kSeq n + 1)) 0))
        atTop (𝓝 (-β' u * w u.toNNReal 0 * v u (w u.toNNReal 0))) :=
      (hw1_lim.const_mul (-β' u)).mul
        (Real.continuous_exp.continuousAt.tendsto.comp (hw1_lim.const_mul (-β u)))
    have ht2 : Tendsto (fun n => apZeroCoordOp K α lam (v (grid n (kSeq n) : ℝ)) (w u.toNNReal))
        atTop (𝓝 (apZeroCoordOp K α lam (v u) (w u.toNNReal))) := by
      dsimp only [v]
      simp_rw [apZeroCoordOp_exp_neg_mul]
      have hv_lim : Tendsto (fun n => Real.exp (-β (grid n (kSeq n) : ℝ) * w u.toNNReal 0)) atTop
          (𝓝 (Real.exp (-β u * w u.toNNReal 0))) :=
        Real.continuous_exp.continuousAt.tendsto.comp (hβ_lim.neg.mul_const (w u.toNNReal 0))
      exact (((hβ_lim.pow 2).const_mul (w u.toNNReal 0 * (1 - w u.toNNReal 0))).mul hv_lim).add
        ((hβ_lim.neg.mul hv_lim).const_mul
          (MvPolynomial.eval (w u.toNNReal) (apTruncatedDrift K α lam 0)))
    exact ht1.add ht2
  have hΨmeas (n : ℕ) : AEStronglyMeasurable (fun w =>
      (∫ u in Ioc (s : ℝ) (t : ℝ), Ψ n w u) * H w) P := by
    have heq : (fun w => (∫ u in Ioc (s : ℝ) (t : ℝ), Ψ n w u) * H w) =
        fun w => ∑ k ∈ Finset.range (n + 1),
          (∫ u in (grid n k : ℝ)..(grid n (k + 1) : ℝ),
            ((-β' u * w (grid n (k + 1)) 0 * v u (w (grid n (k + 1)) 0)) +
              apZeroCoordOp K α lam (v (grid n k : ℝ)) (w u.toNNReal))) * H w := by
      ext w; rw [← Finset.sum_mul, hΨsum n w]
    rw [heq]
    exact Finset.aestronglyMeasurable_fun_sum _ fun k hk =>
      (hIpiece n k (mem_range.mp hk)).aestronglyMeasurable
  have hvol : (∫ _u in Ioc (s : ℝ) (t : ℝ), Ctot) = Ctot * ((t : ℝ) - (s : ℝ)) := by
    rw [setIntegral_const, Measure.real_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hstLeR), smul_eq_mul, mul_comm]
  have hΨbd (n : ℕ) : ∀ᵐ w ∂P,
      ‖(∫ u in Ioc (s : ℝ) (t : ℝ), Ψ n w u) * H w‖ ≤ Ctot * ((t : ℝ) - (s : ℝ)) * ‖h‖ := by
    filter_upwards [hP.mem_ae] with w hw
    rw [norm_mul]
    refine mul_le_mul ?_ (hHb w) (norm_nonneg _) (by positivity)
    have hΨi : IntegrableOn (Ψ n w) (Ioc (s : ℝ) (t : ℝ)) volume :=
      Integrable.of_bound (hΨmeas_u n w) Ctot
        (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => by
          rw [Real.norm_eq_abs]; exact hΨptBd n w hw u hu)
    have h1 : ‖∫ u in Ioc (s : ℝ) (t : ℝ), Ψ n w u‖ ≤ ∫ _u in Ioc (s : ℝ) (t : ℝ), Ctot :=
      (norm_integral_le_integral_norm _).trans (integral_mono_ae hΨi.norm (integrable_const _)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => by
          dsimp only; rw [Real.norm_eq_abs]; exact hΨptBd n w hw u hu))
    linarith
  have hlim := tendsto_integral_of_dominated_convergence (μ := P)
    (fun _ : E => Ctot * ((t : ℝ) - (s : ℝ)) * ‖h‖)
    hΨmeas (integrable_const _) hΨbd hΨlim_w
  have hconstLim : Tendsto (fun n => ∫ w, (∫ u in Ioc (s : ℝ) (t : ℝ), Ψ n w u) * H w ∂P)
      atTop (𝓝 (∫ w, (v (t : ℝ) (w t 0) - v (s : ℝ) (w s 0)) * H w ∂P)) := by
    simp_rw [← hΨeq]
    exact tendsto_const_nhds
  have heqInt : (∫ w, (v (t : ℝ) (w t 0) - v (s : ℝ) (w s 0)) * H w ∂P) =
      ∫ w, (∫ u in Ioc (s : ℝ) (t : ℝ), A u (w u.toNNReal)) * H w ∂P :=
    tendsto_nhds_unique hconstLim hlim
  have hIA : Integrable (fun w : E =>
      (∫ u in (s : ℝ)..(t : ℝ), A u (w u.toNNReal)) * H w) P := by
    simp_rw [intervalIntegral.integral_of_le hstLeR]
    refine Integrable.of_bound
      (aestronglyMeasurable_of_tendsto_ae atTop hΨmeas hΨlim_w)
      (Ctot * ((t : ℝ) - (s : ℝ)) * ‖h‖) ?_
    filter_upwards [hP.mem_ae] with w hw
    rw [norm_mul]
    refine mul_le_mul ?_ (hHb w) (norm_nonneg _) (by positivity)
    have hAw : IntegrableOn (fun u => A u (w u.toNNReal)) (Ioc (s : ℝ) (t : ℝ)) volume := by
      have hcont : ContinuousOn (fun u : ℝ => A u (w u.toNNReal)) (Icc (s : ℝ) (t : ℝ)) :=
        hAcOn.comp
          (continuousOn_id.prodMk (w.continuous.comp continuous_real_toNNReal).continuousOn)
          fun u hu => ⟨⟨s.coe_nonneg.trans hu.1, hu.2.trans ht0⟩, hw u.toNNReal⟩
      exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have h1 : ‖∫ u in Ioc (s : ℝ) (t : ℝ), A u (w u.toNNReal)‖ ≤
        ∫ _u in Ioc (s : ℝ) (t : ℝ), Ctot :=
      (norm_integral_le_integral_norm _).trans
        (integral_mono_ae hAw.norm (integrable_const _)
          (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => by
            dsimp only; rw [Real.norm_eq_abs]
            exact hABd u ⟨s.coe_nonneg.trans hu.1.le, hu.2.trans ht0⟩ _ (hw _)))
    linarith
  have hIvs : Integrable (fun w : E => (v (t : ℝ) (w t 0) - v (s : ℝ) (w s 0)) * H w) P := by
    have heq : (fun w : E => (v (t : ℝ) (w t 0) - v (s : ℝ) (w s 0)) * H w) =
        fun w => v (t : ℝ) (w t 0) * H w - v (s : ℝ) (w s 0) * H w := by ext w; ring
    rw [heq]
    exact (hvi t ht0).sub (hvi s (hst.trans ht0))
  have hrew : (fun w : E => (v (t : ℝ) (w t 0) - v (s : ℝ) (w s 0) -
      ∫ u in (s : ℝ)..(t : ℝ), A u (w u.toNNReal)) * H w) =
      fun w => (v (t : ℝ) (w t 0) - v (s : ℝ) (w s 0)) * H w -
        (∫ u in (s : ℝ)..(t : ℝ), A u (w u.toNNReal)) * H w := by ext w; ring
  change (∫ w, (v (t : ℝ) (w t 0) - v (s : ℝ) (w s 0) -
      ∫ u in (s : ℝ)..(t : ℝ), A u (w u.toNNReal)) * H w ∂P) = 0
  rw [hrew, integral_sub hIvs hIA]
  simp_rw [intervalIntegral.integral_of_le hstLeR]
  linarith

private theorem apTruncated_feller_click_riccati_bound
    {K : ℕ} {α lam M0 κ : ℝ} (hM0_pos : 0 < M0) (hκpos : 0 < κ)
    {t0 : ℝ≥0} (ht0_pos : (0 : ℝ) < (t0 : ℝ))
    {y : Fin (K + 1) → ℝ} {P : Measure C(ℝ≥0, Fin (K + 1) → ℝ)}
    (hP : IsAPTruncatedDiffusionLaw K α lam y P)
    {Emean : Set C(ℝ≥0, Fin (K + 1) → ℝ)}
    (hEmean_eq : Emean = {w | ∃ s : ℝ≥0, s ≤ t0 ∧ 7 / 4 * M0 < meanLoadFin K (w s)})
    (hEmean_m : MeasurableSet Emean)
    (β β' : ℝ → ℝ)
    (hβpos : ∀ s ∈ Icc (0 : ℝ) (t0 : ℝ), 0 < β s)
    (hβd : ∀ s ∈ Icc (0 : ℝ) (t0 : ℝ), HasDerivAt β (β' s) s)
    (hβc : ContinuousOn β (Icc (0 : ℝ) (t0 : ℝ)))
    (hβ'c : ContinuousOn β' (Icc (0 : ℝ) (t0 : ℝ)))
    (hv_small : ∀ s ∈ Icc (0 : ℝ) (t0 : ℝ), ∀ z : ℝ, 3 / 8 ≤ z →
      Real.exp (-β s * z) ≤ κ / 4)
    (hAnonneg : ∀ u ∈ Icc (0 : ℝ) (t0 : ℝ), ∀ x ∈ loadSimplex K,
      x 0 ≤ 1 / 2 → meanLoadFin K x ≤ 2 * M0 →
      0 ≤ (-β' u * x 0 * Real.exp (-β u * x 0)) +
        apZeroCoordOp K α lam (fun z => Real.exp (-β u * z)) x) :
    Real.exp (-β 0 * y 0) ≤
      P.real Emean + κ / 4 + ∫ w, Real.exp (-β (t0 : ℝ) * w t0 0) ∂P := by
  classical
  let _ := hP.isProbabilityMeasure
  let E := C(ℝ≥0, Fin (K + 1) → ℝ)
  let v : ℝ → ℝ → ℝ := fun u z => Real.exp (-β u * z)
  let A : ℝ → (Fin (K + 1) → ℝ) → ℝ := fun u x =>
    (-β' u * x 0 * v u (x 0)) + apZeroCoordOp K α lam (v u) x
  let q1 : ℝ → ℝ := fun z => min (max ((z - 3 / 8) / (1 / 8)) 0) 1
  let q2 : ℝ → ℝ := fun r => min (max ((r - 7 / 4 * M0) / (1 / 4 * M0)) 0) 1
  have hq1_01 (z : ℝ) : q1 z ∈ Icc (0 : ℝ) 1 :=
    ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩
  have hq2_01 (r : ℝ) : q2 r ∈ Icc (0 : ℝ) 1 :=
    ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩
  have hq1c : Continuous q1 := by dsimp [q1]; fun_prop
  have hq2c : Continuous q2 := by dsimp [q2]; fun_prop
  have hq1_zero (z : ℝ) (hz : z ≤ 3 / 8) : q1 z = 0 := by
    dsimp only [q1]
    rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))]
    exact min_eq_left zero_le_one
  have hq1_one (z : ℝ) (hz : 1 / 2 ≤ z) : q1 z = 1 := by
    dsimp only [q1]
    refine min_eq_right (le_trans ?_ (le_max_left _ _))
    rw [one_le_div (by norm_num)]; linarith
  have hq2_zero (r : ℝ) (hr : r ≤ 7 / 4 * M0) : q2 r = 0 := by
    dsimp only [q2]
    rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))]
    exact min_eq_left zero_le_one
  have hq2_one (r : ℝ) (hr : 2 * M0 ≤ r) : q2 r = 1 := by
    dsimp only [q2]
    refine min_eq_right (le_trans ?_ (le_max_left _ _))
    rw [one_le_div (by positivity)]; linarith
  have hAcOn : ContinuousOn (fun p : ℝ × (Fin (K + 1) → ℝ) => A p.1 p.2)
      (Icc (0 : ℝ) (t0 : ℝ) ×ˢ loadSimplex K) := by
    have heq : (fun p : ℝ × (Fin (K + 1) → ℝ) => A p.1 p.2) = fun p =>
        (-β' p.1 * p.2 0 * v p.1 (p.2 0)) +
          (p.2 0 * (1 - p.2 0) * (β p.1) ^ 2 * v p.1 (p.2 0) +
            MvPolynomial.eval p.2 (apTruncatedDrift K α lam 0) * (-β p.1 * v p.1 (p.2 0))) := by
      ext p; dsimp only [A, v]; rw [apZeroCoordOp_exp_neg_mul]
    rw [heq]
    have hx0c : ContinuousOn (fun p : ℝ × (Fin (K + 1) → ℝ) => p.2 0)
        (Icc (0 : ℝ) (t0 : ℝ) ×ˢ loadSimplex K) :=
      ((continuous_apply 0).comp continuous_snd).continuousOn
    have hβ1 : ContinuousOn (fun p : ℝ × (Fin (K + 1) → ℝ) => β p.1)
        (Icc (0 : ℝ) (t0 : ℝ) ×ˢ loadSimplex K) :=
      hβc.comp continuousOn_fst (fun p hp => hp.1)
    have hβ'1 : ContinuousOn (fun p : ℝ × (Fin (K + 1) → ℝ) => β' p.1)
        (Icc (0 : ℝ) (t0 : ℝ) ×ˢ loadSimplex K) :=
      hβ'c.comp continuousOn_fst (fun p hp => hp.1)
    have hv1 : ContinuousOn (fun p : ℝ × (Fin (K + 1) → ℝ) => v p.1 (p.2 0))
        (Icc (0 : ℝ) (t0 : ℝ) ×ˢ loadSimplex K) :=
      Real.continuous_exp.comp_continuousOn (hβ1.neg.mul hx0c)
    have hbc : ContinuousOn (fun p : ℝ × (Fin (K + 1) → ℝ) =>
        MvPolynomial.eval p.2 (apTruncatedDrift K α lam 0))
        (Icc (0 : ℝ) (t0 : ℝ) ×ˢ loadSimplex K) :=
      ((MvPolynomial.continuous_eval _).comp continuous_snd).continuousOn
    exact ((hβ'1.neg.mul hx0c).mul hv1).add
      ((((hx0c.mul (continuousOn_const.sub hx0c)).mul (hβ1.pow 2)).mul hv1).add
        (hbc.mul (hβ1.neg.mul hv1)))
  obtain ⟨CA, hCA⟩ := (isCompact_Icc.prod (isCompact_loadSimplex K)).exists_bound_of_continuousOn
    hAcOn
  have hSdom : MeasurableSet ({p : E × ℝ | (∀ r : ℝ≥0, p.1 r ∈ loadSimplex K) ∧
      p.2 ∈ Icc (0 : ℝ) (t0 : ℝ)}) := by
    have h1 : IsClosed {w : E | ∀ r : ℝ≥0, w r ∈ loadSimplex K} := by
      have heq : {w : E | ∀ r : ℝ≥0, w r ∈ loadSimplex K} =
          ⋂ r : ℝ≥0, {w : E | w r ∈ loadSimplex K} := by ext w; simp
      rw [heq]
      exact isClosed_iInter fun r => (isClosed_loadSimplex K).preimage (continuous_eval_const r)
    exact (h1.preimage continuous_fst).measurableSet.inter
      (isClosed_Icc.preimage continuous_snd).measurableSet
  have hAcontDom : ContinuousOn (fun p : E × ℝ => A p.2 (p.1 p.2.toNNReal))
      {p : E × ℝ | (∀ r : ℝ≥0, p.1 r ∈ loadSimplex K) ∧ p.2 ∈ Icc (0 : ℝ) (t0 : ℝ)} :=
    hAcOn.comp (continuousOn_snd.prodMk (Continuous.comp continuous_eval (continuous_fst.prodMk
      (continuous_real_toNNReal.comp continuous_snd))).continuousOn)
      fun p hp => ⟨hp.2, hp.1 p.2.toNNReal⟩
  have hAmOn (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ (t0 : ℝ)) :
      AEStronglyMeasurable (fun p : E × ℝ => A p.2 (p.1 p.2.toNNReal))
        (P.prod (volume.restrict (Ioc a b))) := by
    have hae : ∀ᵐ p : E × ℝ ∂P.prod (volume.restrict (Ioc a b)),
        p ∈ {p : E × ℝ | (∀ r : ℝ≥0, p.1 r ∈ loadSimplex K) ∧ p.2 ∈ Icc (0 : ℝ) (t0 : ℝ)} := by
      have hp1 := (Measure.quasiMeasurePreserving_fst (μ := P)
        (ν := volume.restrict (Ioc a b))).ae hP.mem_ae
      have hp2 := (Measure.quasiMeasurePreserving_snd (μ := P)
        (ν := volume.restrict (Ioc a b))).ae (ae_restrict_mem measurableSet_Ioc)
      filter_upwards [hp1, hp2] with p h1 h2
      exact ⟨h1, ⟨ha.trans h2.1.le, h2.2.trans hb⟩⟩
    have hres : (P.prod (volume.restrict (Ioc a b))).restrict
        {p : E × ℝ | (∀ r : ℝ≥0, p.1 r ∈ loadSimplex K) ∧ p.2 ∈ Icc (0 : ℝ) (t0 : ℝ)} =
        P.prod (volume.restrict (Ioc a b)) := Measure.restrict_eq_self_of_ae_mem hae
    rw [← hres]
    exact hAcontDom.aestronglyMeasurable hSdom
  let tgrid (n k : ℕ) : ℝ≥0 := ⟨(k : ℝ) / ((n + 1 : ℕ) : ℝ) * (t0 : ℝ), by positivity⟩
  have htgrid_val (n k : ℕ) : (tgrid n k : ℝ) = (k : ℝ) / ((n + 1 : ℕ) : ℝ) * (t0 : ℝ) := rfl
  have htgrid0 (n : ℕ) : tgrid n 0 = 0 := by apply NNReal.eq; rw [htgrid_val]; simp
  have htgridN (n : ℕ) : tgrid n (n + 1) = t0 := by
    apply NNReal.eq; rw [htgrid_val]; field_simp [(by positivity : ((n + 1 : ℕ) : ℝ) ≠ 0)]
  have htgrid_le (n k : ℕ) : tgrid n k ≤ tgrid n (k + 1) := by
    change (tgrid n k : ℝ) ≤ (tgrid n (k + 1) : ℝ)
    rw [htgrid_val, htgrid_val]
    have h1 : (k : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (by positivity)
    exact mul_le_mul_of_nonneg_right h1 t0.coe_nonneg
  have htgrid_le_t0 (n k : ℕ) (hk : k ≤ n + 1) : tgrid n k ≤ t0 := by
    change (tgrid n k : ℝ) ≤ (t0 : ℝ)
    rw [htgrid_val]
    have h1 : (k : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by exact_mod_cast hk)
    exact (mul_le_mul_of_nonneg_right h1 t0.coe_nonneg).trans_eq (one_mul _)
  let aStep (n j : ℕ) (w : E) : ℝ :=
    (1 - q1 (w (tgrid n j) 0)) * (1 - q2 (meanLoadFin K (w (tgrid n j))))
  have haStep_01 (n j : ℕ) (w : E) : aStep n j w ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg (sub_nonneg.mpr (hq1_01 _).2) (sub_nonneg.mpr (hq2_01 _).2),
      (mul_le_mul (sub_le_self _ (hq1_01 _).1) (sub_le_self _ (hq2_01 _).1)
        (sub_nonneg.mpr (hq2_01 _).2) zero_le_one).trans_eq (one_mul 1)⟩
  have haStep_c (n j : ℕ) : Continuous (aStep n j) :=
    (continuous_const.sub (hq1c.comp ((continuous_apply 0).comp
      (continuous_eval_const (tgrid n j))))).mul
      (continuous_const.sub (hq2c.comp ((continuous_meanLoadFin K).comp
        (continuous_eval_const (tgrid n j)))))
  let W (n k : ℕ) (w : E) : ℝ := ∏ j ∈ Finset.range k, aStep n j w
  have hW0 (n : ℕ) (w : E) : W n 0 w = 1 := Finset.prod_range_zero _
  have hW01 (n k : ℕ) (w : E) : W n k w ∈ Icc (0 : ℝ) 1 :=
    ⟨Finset.prod_nonneg fun j _ => (haStep_01 n j w).1,
      Finset.prod_le_one₀ (fun j _ => (haStep_01 n j w).1) (fun j _ => (haStep_01 n j w).2)⟩
  have hWc (n k : ℕ) : Continuous (W n k) :=
    continuous_finsetProd _ fun j _ => haStep_c n j
  have hWdiff (n i : ℕ) (w : E) : W n i w - W n (i + 1) w = W n i w * (1 - aStep n i w) := by
    dsimp only [W]; rw [Finset.prod_range_succ]; ring
  have hWdiff_nn (n i : ℕ) (w : E) : 0 ≤ W n i w - W n (i + 1) w := by
    rw [hWdiff]; exact mul_nonneg (hW01 n i w).1 (sub_nonneg.mpr (haStep_01 n i w).2)
  let Vm (n : ℕ) (w : E) : ℝ :=
    W n (n + 1) w * v (t0 : ℝ) (w t0 0) +
      ∑ i ∈ Finset.range (n + 1),
        (W n i w - W n (i + 1) w) * v (tgrid n i : ℝ) (w (tgrid n i) 0)
  let Φm (n : ℕ) (w : E) (u : ℝ) : ℝ :=
    ∑ i ∈ Finset.range (n + 1),
      (Ioc (tgrid n i : ℝ) (tgrid n (i + 1) : ℝ)).indicator
        (fun u => W n (i + 1) w * A u (w u.toNNReal)) u
  let Bfn (w : E) : ℝ :=
    Emean.indicator (fun _ => (1 : ℝ)) w + κ / 4 + v (t0 : ℝ) (w t0 0)
  have hv01 (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) (t0 : ℝ)) (z : ℝ) (hz : 0 ≤ z) :
      v τ z ∈ Icc (0 : ℝ) 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by
      have := mul_nonneg (hβpos τ hτ).le hz; linarith)⟩
  have hWtel (n : ℕ) (w : E) :
      (∑ i ∈ Finset.range (n + 1), (W n i w - W n (i + 1) w)) = 1 - W n (n + 1) w := by
    have h1 : (∑ i ∈ Finset.range (n + 1), (W n i w - W n (i + 1) w)) =
        -(∑ i ∈ Finset.range (n + 1), (W n (i + 1) w - W n i w)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [h1, Finset.sum_range_sub (fun i => W n i w), hW0]
    ring
  have hVmI (n : ℕ) : Integrable (Vm n) P := by
    have hVmc : Continuous (Vm n) :=
      ((hWc n (n + 1)).mul (Real.continuous_exp.comp (continuous_const.mul
        ((continuous_apply 0).comp (continuous_eval_const t0))))).add
        (continuous_finsetSum _ fun i _ => ((hWc n i).sub (hWc n (i + 1))).mul
          (Real.continuous_exp.comp (continuous_const.mul
            ((continuous_apply 0).comp (continuous_eval_const (tgrid n i))))))
    refine Integrable.of_bound hVmc.aestronglyMeasurable 1 ?_
    filter_upwards [hP.mem_ae] with w hw
    have hnn : 0 ≤ Vm n w :=
      add_nonneg (mul_nonneg (hW01 n (n + 1) w).1 (Real.exp_pos _).le)
        (Finset.sum_nonneg fun i _ => mul_nonneg (hWdiff_nn n i w) (Real.exp_pos _).le)
    have hsum1 : W n (n + 1) w + ∑ i ∈ Finset.range (n + 1), (W n i w - W n (i + 1) w) = 1 := by
      rw [hWtel]; ring
    have hle1 : Vm n w ≤ 1 := by
      dsimp only [Vm]
      have ht1 : W n (n + 1) w * v (t0 : ℝ) (w t0 0) ≤ W n (n + 1) w :=
        mul_le_of_le_one_right (hW01 n (n + 1) w).1
          (hv01 t0 ⟨t0.coe_nonneg, le_rfl⟩ _ ((hw t0).1 0)).2
      have ht2 : (∑ i ∈ Finset.range (n + 1),
          (W n i w - W n (i + 1) w) * v (tgrid n i : ℝ) (w (tgrid n i) 0)) ≤
          ∑ i ∈ Finset.range (n + 1), (W n i w - W n (i + 1) w) :=
        Finset.sum_le_sum fun i hi => mul_le_of_le_one_right (hWdiff_nn n i w)
          (hv01 _ ⟨(tgrid n i).coe_nonneg, htgrid_le_t0 n i (by have := mem_range.mp hi; omega)⟩
            _ ((hw (tgrid n i)).1 0)).2
      linarith
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact hle1
  have hΦm_val (n : ℕ) (w : E) (u : ℝ) (hu : u ∈ Ioc (0 : ℝ) (t0 : ℝ)) :
      ∃ k < n + 1, u ∈ Ioc (tgrid n k : ℝ) (tgrid n (k + 1) : ℝ) ∧
        Φm n w u = W n (k + 1) w * A u (w u.toNNReal) := by
    obtain ⟨k, hkN, hku, huniq⟩ := exists_unique_grid_Ioc ht0_pos (Nat.succ_pos n) hu
    have hku' : u ∈ Ioc (tgrid n k : ℝ) (tgrid n (k + 1) : ℝ) := by
      simpa only [htgrid_val, zero_add, sub_zero] using hku
    refine ⟨k, hkN, hku', ?_⟩
    dsimp only [Φm]
    rw [Finset.sum_eq_single k]
    · exact Set.indicator_of_mem hku' _
    · intro j hj hjk
      have hnot : u ∉ Ioc (tgrid n j : ℝ) (tgrid n (j + 1) : ℝ) := by
        simpa only [htgrid_val, zero_add, sub_zero] using huniq j (mem_range.mp hj) hjk
      exact Set.indicator_of_notMem hnot _
    · intro hmem; exact absurd (mem_range.mpr hkN) hmem
  have hΦm_abs (n : ℕ) (w : E) (hw : ∀ r : ℝ≥0, w r ∈ loadSimplex K)
      (u : ℝ) (hu : u ∈ Ioc (0 : ℝ) (t0 : ℝ)) : |Φm n w u| ≤ |CA| := by
    obtain ⟨k, _, _, hval⟩ := hΦm_val n w u hu
    rw [hval, abs_mul, abs_of_nonneg (hW01 n (k + 1) w).1]
    have hAabs : |A u (w u.toNNReal)| ≤ |CA| := by
      have := (hCA (u, w u.toNNReal) ⟨⟨hu.1.le, hu.2⟩, hw _⟩).trans (le_abs_self CA)
      rwa [Real.norm_eq_abs] at this
    exact (mul_le_mul (hW01 n (k + 1) w).2 hAabs (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hΦw_int (n : ℕ) (w : E) (hw : ∀ r : ℝ≥0, w r ∈ loadSimplex K) :
      IntegrableOn (Φm n w) (Ioc (0 : ℝ) (t0 : ℝ)) volume := by
    refine Integrable.of_bound ?_ |CA|
      (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => by
        rw [Real.norm_eq_abs]; exact hΦm_abs n w hw u hu)
    refine Finset.aestronglyMeasurable_fun_sum _ fun i hi => ?_
    have hi' := mem_range.mp hi
    have hcont : ContinuousOn (fun u => W n (i + 1) w * A u (w u.toNNReal))
        (Icc (tgrid n i : ℝ) (tgrid n (i + 1) : ℝ)) :=
      continuousOn_const.mul (hAcOn.comp
        (continuousOn_id.prodMk (w.continuous.comp continuous_real_toNNReal).continuousOn)
        fun u hu => ⟨⟨(tgrid n i).coe_nonneg.trans hu.1,
          hu.2.trans (htgrid_le_t0 n (i + 1) (by omega))⟩, hw _⟩)
    rw [aestronglyMeasurable_indicator_iff measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc]
    exact (hcont.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono (Set.inter_subset_left.trans Set.Ioc_subset_Icc_self) le_rfl)
  have hΦmProd (n : ℕ) : Integrable (fun p : E × ℝ => Φm n p.1 p.2)
      (P.prod (volume.restrict (Ioc (0 : ℝ) (t0 : ℝ)))) := by
    have hAm := hAmOn 0 (t0 : ℝ) le_rfl le_rfl
    have hΦmM : AEStronglyMeasurable (fun p : E × ℝ => Φm n p.1 p.2)
        (P.prod (volume.restrict (Ioc (0 : ℝ) (t0 : ℝ)))) := by
      refine Finset.aestronglyMeasurable_fun_sum _ fun i _ => ?_
      have hindEq : (fun p : E × ℝ =>
          (Ioc (tgrid n i : ℝ) (tgrid n (i + 1) : ℝ)).indicator
            (fun u => W n (i + 1) p.1 * A u (p.1 u.toNNReal)) p.2) =
          (Set.univ ×ˢ Ioc (tgrid n i : ℝ) (tgrid n (i + 1) : ℝ)).indicator
            (fun p : E × ℝ => W n (i + 1) p.1 * A p.2 (p.1 p.2.toNNReal)) := by
        ext ⟨w, u⟩; simp [Set.indicator_apply]
      rw [hindEq]
      exact (((hWc n (i + 1)).comp continuous_fst).aestronglyMeasurable.mul hAm).indicator
        (MeasurableSet.univ.prod measurableSet_Ioc)
    refine Integrable.of_bound hΦmM |CA| ?_
    have hp1 := (Measure.quasiMeasurePreserving_fst (μ := P)
      (ν := volume.restrict (Ioc (0 : ℝ) (t0 : ℝ)))).ae hP.mem_ae
    have hp2 := (Measure.quasiMeasurePreserving_snd (μ := P)
      (ν := volume.restrict (Ioc (0 : ℝ) (t0 : ℝ)))).ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hp1, hp2] with p h1 h2
    rw [Real.norm_eq_abs]; exact hΦm_abs n p.1 h1 p.2 h2
  have hVm_le_B (n : ℕ) : ∀ᵐ w ∂P, Vm n w ≤ Bfn w := by
    filter_upwards [hP.mem_ae] with w hw
    by_cases hEm : w ∈ Emean
    · have hBval : Bfn w = 1 + κ / 4 + v (t0 : ℝ) (w t0 0) := by
        simp only [Bfn, Set.indicator_of_mem hEm]
      have hsum1 : W n (n + 1) w + ∑ i ∈ Finset.range (n + 1), (W n i w - W n (i + 1) w) = 1 := by
        rw [hWtel]; ring
      have hVm1 : Vm n w ≤ 1 := by
        dsimp only [Vm]
        have ht1 : W n (n + 1) w * v (t0 : ℝ) (w t0 0) ≤ W n (n + 1) w :=
          mul_le_of_le_one_right (hW01 n (n + 1) w).1
            (hv01 t0 ⟨t0.coe_nonneg, le_rfl⟩ _ ((hw t0).1 0)).2
        have ht2 : (∑ i ∈ Finset.range (n + 1),
            (W n i w - W n (i + 1) w) * v (tgrid n i : ℝ) (w (tgrid n i) 0)) ≤
            ∑ i ∈ Finset.range (n + 1), (W n i w - W n (i + 1) w) :=
          Finset.sum_le_sum fun i hi => mul_le_of_le_one_right (hWdiff_nn n i w)
            (hv01 _ ⟨(tgrid n i).coe_nonneg, htgrid_le_t0 n i (by
              have := mem_range.mp hi; omega)⟩ _ ((hw (tgrid n i)).1 0)).2
        linarith
      have hvnn : 0 ≤ v (t0 : ℝ) (w t0 0) := (Real.exp_pos _).le
      linarith
    · have hBval : Bfn w = κ / 4 + v (t0 : ℝ) (w t0 0) := by
        simp only [Bfn, Set.indicator_of_notMem hEm, zero_add]
      have hmeanLe (i : ℕ) (hi : i < n + 1) : meanLoadFin K (w (tgrid n i)) ≤ 7 / 4 * M0 :=
        le_of_not_gt fun hgt => hEm (hEmean_eq ▸ ⟨tgrid n i, htgrid_le_t0 n i (by omega), hgt⟩)
      have ht1 : W n (n + 1) w * v (t0 : ℝ) (w t0 0) ≤ v (t0 : ℝ) (w t0 0) :=
        mul_le_of_le_one_left (Real.exp_pos _).le (hW01 n (n + 1) w).2
      have ht2 : (∑ i ∈ Finset.range (n + 1),
          (W n i w - W n (i + 1) w) * v (tgrid n i : ℝ) (w (tgrid n i) 0)) ≤
          ∑ i ∈ Finset.range (n + 1), (W n i w - W n (i + 1) w) * (κ / 4) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' := mem_range.mp hi
        by_cases hz : 3 / 8 ≤ w (tgrid n i) 0
        · exact mul_le_mul_of_nonneg_left
            (hv_small _ ⟨(tgrid n i).coe_nonneg, htgrid_le_t0 n i (by omega)⟩ _ hz)
            (hWdiff_nn n i w)
        · have hq1z : q1 (w (tgrid n i) 0) = 0 := hq1_zero _ (le_of_not_ge hz)
          have hq2z : q2 (meanLoadFin K (w (tgrid n i))) = 0 := hq2_zero _ (hmeanLe i hi')
          have ha1 : aStep n i w = 1 := by simp [aStep, hq1z, hq2z]
          have hdiff0 : W n i w - W n (i + 1) w = 0 := by rw [hWdiff, ha1]; ring
          simp [hdiff0]
      have hsum_κ : (∑ i ∈ Finset.range (n + 1), (W n i w - W n (i + 1) w) * (κ / 4)) ≤
          κ / 4 := by
        rw [← Finset.sum_mul, hWtel]
        exact mul_le_of_le_one_left (by positivity) (sub_le_self 1 (hW01 n (n + 1) w).1)
      dsimp only [Vm]
      linarith
  have hVm_expect (n : ℕ) :
      (∫ w, Vm n w ∂P) - v 0 (y 0) = ∫ w, (∫ u in Ioc (0 : ℝ) (t0 : ℝ), Φm n w u) ∂P := by
    have hI1 (i : ℕ) (hi : i < n + 1) :
        Integrable (fun w : E => W n (i + 1) w *
          (v (tgrid n (i + 1) : ℝ) (w (tgrid n (i + 1)) 0) -
            v (tgrid n i : ℝ) (w (tgrid n i) 0))) P := by
      have hc : Continuous fun w : E => W n (i + 1) w *
          (v (tgrid n (i + 1) : ℝ) (w (tgrid n (i + 1)) 0) -
            v (tgrid n i : ℝ) (w (tgrid n i) 0)) :=
        (hWc n (i + 1)).mul ((Real.continuous_exp.comp (continuous_const.mul
          ((continuous_apply 0).comp (continuous_eval_const _)))).sub
          (Real.continuous_exp.comp (continuous_const.mul
            ((continuous_apply 0).comp (continuous_eval_const _)))))
      refine Integrable.of_bound hc.aestronglyMeasurable 2 ?_
      filter_upwards [hP.mem_ae] with w hw
      have hv1 := hv01 _ ⟨(tgrid n (i + 1)).coe_nonneg, htgrid_le_t0 n (i + 1) (by omega)⟩
        _ ((hw (tgrid n (i + 1))).1 0)
      have hv2 := hv01 _ ⟨(tgrid n i).coe_nonneg, htgrid_le_t0 n i (by omega)⟩
        _ ((hw (tgrid n i)).1 0)
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hW01 n (i + 1) w).1]
      have hsub : |v (tgrid n (i + 1) : ℝ) (w (tgrid n (i + 1)) 0) -
          v (tgrid n i : ℝ) (w (tgrid n i) 0)| ≤ 2 := by
        rw [abs_le]; constructor <;> linarith [hv1.1, hv1.2, hv2.1, hv2.2]
      exact (mul_le_mul (hW01 n (i + 1) w).2 hsub (abs_nonneg _) zero_le_one).trans_eq (one_mul 2)
    have hI2 (i : ℕ) (hi : i < n + 1) :
        Integrable (fun w : E => W n (i + 1) w *
          (∫ u in (tgrid n i : ℝ)..(tgrid n (i + 1) : ℝ), A u (w u.toNNReal))) P := by
      have hjointI : Integrable (fun p : E × ℝ => A p.2 (p.1 p.2.toNNReal))
          (P.prod (volume.restrict (Ioc (tgrid n i : ℝ) (tgrid n (i + 1) : ℝ)))) := by
        refine Integrable.of_bound
          (hAmOn (tgrid n i : ℝ) (tgrid n (i + 1) : ℝ) (tgrid n i).coe_nonneg
            (htgrid_le_t0 n (i + 1) (by omega))) |CA| ?_
        have hp1 := (Measure.quasiMeasurePreserving_fst (μ := P)
          (ν := volume.restrict (Ioc (tgrid n i : ℝ) (tgrid n (i + 1) : ℝ)))).ae hP.mem_ae
        have hp2 := (Measure.quasiMeasurePreserving_snd (μ := P)
          (ν := volume.restrict (Ioc (tgrid n i : ℝ) (tgrid n (i + 1) : ℝ)))).ae
            (ae_restrict_mem measurableSet_Ioc)
        filter_upwards [hp1, hp2] with p h1 h2
        exact (hCA (p.2, p.1 p.2.toNNReal)
          ⟨⟨(tgrid n i).coe_nonneg.trans h2.1.le,
            h2.2.trans (htgrid_le_t0 n (i + 1) (by omega))⟩, h1 _⟩).trans (le_abs_self CA)
      have hJmeas : AEStronglyMeasurable (fun w : E =>
          ∫ u in (tgrid n i : ℝ)..(tgrid n (i + 1) : ℝ), A u (w u.toNNReal)) P := by
        simp_rw [intervalIntegral.integral_of_le (show (tgrid n i : ℝ) ≤ tgrid n (i + 1) from
          htgrid_le n i)]
        exact hjointI.integral_prod_left.aestronglyMeasurable
      refine Integrable.of_bound ((hWc n (i + 1)).aestronglyMeasurable.mul hJmeas)
        (|CA| * |(tgrid n (i + 1) : ℝ) - tgrid n i|) ?_
      filter_upwards [hP.mem_ae] with w hw
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hW01 n (i + 1) w).1]
      refine (mul_le_mul (hW01 n (i + 1) w).2 ?_ (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      exact intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => by
        rw [uIoc_of_le (show (tgrid n i : ℝ) ≤ tgrid n (i + 1) from htgrid_le n i)] at hu
        exact (hCA (u, w u.toNNReal)
          ⟨⟨(tgrid n i).coe_nonneg.trans hu.1.le,
            hu.2.trans (htgrid_le_t0 n (i + 1) (by omega))⟩, hw _⟩).trans (le_abs_self CA)
    have hstep (i : ℕ) (hi : i < n + 1) :
        (∫ w, W n (i + 1) w *
            (v (tgrid n (i + 1) : ℝ) (w (tgrid n (i + 1)) 0) -
              v (tgrid n i : ℝ) (w (tgrid n i) 0)) ∂P) =
          ∫ w, W n (i + 1) w *
            (∫ u in (tgrid n i : ℝ)..(tgrid n (i + 1) : ℝ), A u (w u.toNNReal)) ∂P := by
      let r : Fin (i + 1) → ℝ≥0 := fun j => tgrid n j.val
      have hr : ∀ j : Fin (i + 1), r j ≤ tgrid n i := fun j => by
        change (tgrid n j.val : ℝ) ≤ (tgrid n i : ℝ)
        rw [htgrid_val, htgrid_val]
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by exact_mod_cast (show j.val ≤ i by omega))
            (by positivity)) t0.coe_nonneg
      let b : (Fin (i + 1) → Fin (K + 1) → ℝ) → ℝ := fun z =>
        ∏ j : Fin (i + 1), (1 - q1 (z j 0)) * (1 - q2 (meanLoadFin K (z j)))
      have hb01 (z) : b z ∈ Icc (0 : ℝ) 1 :=
        ⟨Finset.prod_nonneg fun j _ => mul_nonneg (sub_nonneg.mpr (hq1_01 _).2)
          (sub_nonneg.mpr (hq2_01 _).2),
         Finset.prod_le_one₀
          (fun j _ => mul_nonneg (sub_nonneg.mpr (hq1_01 _).2) (sub_nonneg.mpr (hq2_01 _).2))
          (fun j _ => (mul_le_mul (sub_le_self _ (hq1_01 _).1) (sub_le_self _ (hq2_01 _).1)
            (sub_nonneg.mpr (hq2_01 _).2) zero_le_one).trans_eq (one_mul 1))⟩
      have hbc : Continuous b := continuous_finsetProd _ fun j _ =>
        (continuous_const.sub (hq1c.comp ((continuous_apply 0).comp (continuous_apply j)))).mul
          (continuous_const.sub (hq2c.comp ((continuous_meanLoadFin K).comp (continuous_apply j))))
      let hbcf : (Fin (i + 1) → Fin (K + 1) → ℝ) →ᵇ ℝ :=
        BoundedContinuousFunction.ofNormedAddCommGroup b hbc 1 fun z => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hb01 z).1]; exact (hb01 z).2
      have hrep (w : E) : hbcf (fun j => w (r j)) = W n (i + 1) w := by
        change (∏ j : Fin (i + 1), aStep n j.val w) = ∏ j ∈ Finset.range (i + 1), aStep n j w
        exact Fin.prod_univ_eq_prod_range (fun j => aStep n j w) (i + 1)
      have hm := martingale_zeroCoord_timeDep_exp hP t0 β β' hβd hβc hβ'c
        (tgrid n i) (tgrid n (i + 1)) (htgrid_le n i) (htgrid_le_t0 n (i + 1) (by omega))
        (i + 1) r hr hbcf
      simp_rw [hrep] at hm
      have hrew : (fun w : E => (v (tgrid n (i + 1) : ℝ) (w (tgrid n (i + 1)) 0) -
          v (tgrid n i : ℝ) (w (tgrid n i) 0) -
          ∫ u in (tgrid n i : ℝ)..(tgrid n (i + 1) : ℝ), A u (w u.toNNReal)) * W n (i + 1) w) =
          fun w => W n (i + 1) w * (v (tgrid n (i + 1) : ℝ) (w (tgrid n (i + 1)) 0) -
            v (tgrid n i : ℝ) (w (tgrid n i) 0)) -
            W n (i + 1) w * (∫ u in (tgrid n i : ℝ)..(tgrid n (i + 1) : ℝ),
              A u (w u.toNNReal)) := by ext w; ring
      rw [hrew, integral_sub (hI1 i hi) (hI2 i hi)] at hm
      linarith
    have hsum := Finset.sum_congr (s₁ := Finset.range (n + 1)) rfl fun i hi =>
      hstep i (mem_range.mp hi)
    have hL : (∑ i ∈ Finset.range (n + 1),
        ∫ w, W n (i + 1) w * (v (tgrid n (i + 1) : ℝ) (w (tgrid n (i + 1)) 0) -
          v (tgrid n i : ℝ) (w (tgrid n i) 0)) ∂P) = (∫ w, Vm n w ∂P) - v 0 (y 0) := by
      rw [← integral_finsetSum _ fun i hi => hI1 i (mem_range.mp hi)]
      have htel (w : E) : (∑ i ∈ Finset.range (n + 1),
          W n (i + 1) w * (v (tgrid n (i + 1) : ℝ) (w (tgrid n (i + 1)) 0) -
            v (tgrid n i : ℝ) (w (tgrid n i) 0))) = Vm n w - v 0 (w 0 0) := by
        have h := sum_weighted_increment (fun k => W n k w)
          (fun k => v (tgrid n k : ℝ) (w (tgrid n k) 0)) (hW0 n w) (n + 1)
        rw [htgridN, htgrid0, NNReal.coe_zero] at h
        exact h.symm
      simp_rw [htel]
      have hv0I : Integrable (fun w : E => v 0 (w 0 0)) P := by
        have hc : Continuous fun w : E => v 0 (w 0 0) :=
          Real.continuous_exp.comp (continuous_const.mul
            ((continuous_apply 0).comp (continuous_eval_const 0)))
        refine Integrable.of_bound hc.aestronglyMeasurable 1 ?_
        filter_upwards [hP.mem_ae] with w hw
        have h0 := hv01 0 ⟨le_rfl, t0.coe_nonneg⟩ _ ((hw 0).1 0)
        rw [Real.norm_eq_abs, abs_of_nonneg h0.1]; exact h0.2
      rw [integral_sub (hVmI n) hv0I]
      have h0 : (∫ w, v 0 (w 0 0) ∂P) = v 0 (y 0) := by
        rw [integral_congr_ae (hP.start_ae.mono fun w hw => by rw [hw]), integral_const,
          probReal_univ, smul_eq_mul, one_mul]
      rw [h0]
    have hR : (∑ i ∈ Finset.range (n + 1),
        ∫ w, W n (i + 1) w *
          (∫ u in (tgrid n i : ℝ)..(tgrid n (i + 1) : ℝ), A u (w u.toNNReal)) ∂P) =
        ∫ w, (∫ u in Ioc (0 : ℝ) (t0 : ℝ), Φm n w u) ∂P := by
      rw [← integral_finsetSum _ fun i hi => hI2 i (mem_range.mp hi)]
      refine integral_congr_ae (hP.mem_ae.mono fun w hw => ?_)
      dsimp only
      have hmul (i : ℕ) : W n (i + 1) w *
          (∫ u in (tgrid n i : ℝ)..(tgrid n (i + 1) : ℝ), A u (w u.toNNReal)) =
          ∫ u in (tgrid n i : ℝ)..(tgrid n (i + 1) : ℝ), W n (i + 1) w * A u (w u.toNNReal) :=
        (intervalIntegral.integral_const_mul _ _).symm
      simp_rw [hmul]
      simpa only [Φm, htgrid_val, zero_add, sub_zero] using
        sum_integral_Ioc_grid ht0_pos (Nat.succ_pos n)
          (fun i u => W n (i + 1) w * A u (w u.toNNReal)) (fun i hi => by
            have hcont : ContinuousOn (fun u => W n (i + 1) w * A u (w u.toNNReal))
                (Icc (tgrid n i : ℝ) (tgrid n (i + 1) : ℝ)) :=
              continuousOn_const.mul (hAcOn.comp
                (continuousOn_id.prodMk (w.continuous.comp continuous_real_toNNReal).continuousOn)
                fun u hu => ⟨⟨(tgrid n i).coe_nonneg.trans hu.1,
                  hu.2.trans (htgrid_le_t0 n (i + 1) (by omega))⟩, hw _⟩)
            simpa only [htgrid_val, zero_add, sub_zero] using hcont.integrableOn_Icc.mono_set
              Set.Ioc_subset_Icc_self)
    rw [← hL, ← hR, hsum]
  have hNegAbs (n : ℕ) (w : E) (hw : ∀ r : ℝ≥0, w r ∈ loadSimplex K)
      (u : ℝ) (hu : u ∈ Ioc (0 : ℝ) (t0 : ℝ)) : |min (Φm n w u) 0| ≤ |CA| := by
    have hprod := abs_le.mp (hΦm_abs n w hw u hu)
    rw [abs_le]
    exact ⟨le_min hprod.1 (neg_nonpos.mpr (abs_nonneg _)),
      (min_le_right _ _).trans (abs_nonneg _)⟩
  have hNegLim : Tendsto (fun n => ∫ w, (∫ u in Ioc (0 : ℝ) (t0 : ℝ), min (Φm n w u) 0) ∂P)
      atTop (𝓝 0) := by
    have hNeg_lim_w : ∀ᵐ w ∂P,
        Tendsto (fun n => ∫ u in Ioc (0 : ℝ) (t0 : ℝ), min (Φm n w u) 0) atTop (𝓝 0) := by
      filter_upwards [hP.mem_ae] with w hw
      have hconv : Tendsto (fun n => ∫ u in Ioc (0 : ℝ) (t0 : ℝ), min (Φm n w u) 0) atTop
          (𝓝 (∫ _u in Ioc (0 : ℝ) (t0 : ℝ), (0 : ℝ))) := by
        refine tendsto_integral_of_dominated_convergence (fun _ : ℝ => |CA|)
          (fun n => (hΦw_int n w hw).aestronglyMeasurable.inf aestronglyMeasurable_const)
          (integrable_const _)
          (fun n => ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => by
            rw [Real.norm_eq_abs]; exact hNegAbs n w hw u hu) ?_
        refine ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => ?_
        by_cases hgood : w u.toNNReal 0 ≤ 1 / 2 ∧ meanLoadFin K (w u.toNNReal) ≤ 2 * M0
        · have hall (n : ℕ) : min (Φm n w u) 0 = 0 := by
            obtain ⟨k, _, _, hval⟩ := hΦm_val n w u hu
            rw [hval]
            exact min_eq_right (mul_nonneg (hW01 n (k + 1) w).1
              (hAnonneg u ⟨hu.1.le, hu.2⟩ _ (hw _) hgood.1 hgood.2))
          simpa only [hall] using tendsto_const_nhds
        · have hbad : 1 / 2 < w u.toNNReal 0 ∨ 2 * M0 < meanLoadFin K (w u.toNNReal) := by
            by_contra hc; push Not at hc; exact hgood hc
          let U : Set ℝ :=
            {r : ℝ | 1 / 2 < w r.toNNReal 0 ∨ 2 * M0 < meanLoadFin K (w r.toNNReal)}
          have hUopen : IsOpen U :=
            (isOpen_lt continuous_const ((continuous_apply 0).comp
              (w.continuous.comp continuous_real_toNNReal))).union
              (isOpen_lt continuous_const ((continuous_meanLoadFin K).comp
                (w.continuous.comp continuous_real_toNNReal)))
          obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp hUopen u hbad
          obtain ⟨N0, hN0⟩ := exists_nat_gt ((t0 : ℝ) / δ)
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_ge_atTop N0] with n hn
          obtain ⟨k, _, hku, hval⟩ := hΦm_val n w u hu
          have hdist : dist (tgrid n k : ℝ) u < δ := by
            rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hku.1), neg_sub]
            have hstep : (tgrid n (k + 1) : ℝ) - (tgrid n k : ℝ) =
                (t0 : ℝ) / ((n + 1 : ℕ) : ℝ) := by
              rw [htgrid_val, htgrid_val]; push_cast; ring
            have hNlt : (t0 : ℝ) / ((n + 1 : ℕ) : ℝ) < δ := by
              rw [div_lt_iff₀ (by positivity)]
              have h1 : (t0 : ℝ) < (N0 : ℝ) * δ := (div_lt_iff₀ hδpos).mp hN0
              have h2 : (N0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N0 ≤ n + 1)
              nlinarith
            linarith [hku.2]
          have hbad_k : 1 / 2 < w (tgrid n k) 0 ∨ 2 * M0 < meanLoadFin K (w (tgrid n k)) := by
            have hmem := hball hdist
            simpa only [U, mem_ofPred_eq, Real.toNNReal_coe] using hmem
          have ha0 : aStep n k w = 0 := by
            rcases hbad_k with h1 | h2
            · simp [aStep, hq1_one _ h1.le]
            · simp [aStep, hq2_one _ h2.le]
          have hW0k : W n (k + 1) w = 0 :=
            Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_succ_self k)) ha0
          rw [hval, hW0k, zero_mul, min_self]
      simpa only [integral_zero] using hconv
    have hconvP : Tendsto (fun n => ∫ w, (∫ u in Ioc (0 : ℝ) (t0 : ℝ), min (Φm n w u) 0) ∂P)
        atTop (𝓝 (∫ _w : E, (0 : ℝ) ∂P)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ : E => |CA| * (t0 : ℝ))
        (fun n => ((hΦmProd n).inf (integrable_const 0)).integral_prod_left.aestronglyMeasurable)
        (integrable_const _) (fun n => ?_) hNeg_lim_w
      filter_upwards [hP.mem_ae] with w hw
      have h1 : ‖∫ u in Ioc (0 : ℝ) (t0 : ℝ), min (Φm n w u) 0‖ ≤
          ∫ _u in Ioc (0 : ℝ) (t0 : ℝ), |CA| :=
        (norm_integral_le_integral_norm _).trans
          (integral_mono_ae ((hΦw_int n w hw).inf (integrable_const 0)).norm (integrable_const _)
            (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => by
              dsimp only; rw [Real.norm_eq_abs]; exact hNegAbs n w hw u hu))
      have hconst : (∫ _u in Ioc (0 : ℝ) (t0 : ℝ), |CA|) = |CA| * (t0 : ℝ) := by
        rw [setIntegral_const, Measure.real_def, Real.volume_Ioc, sub_zero,
          ENNReal.toReal_ofReal t0.coe_nonneg, smul_eq_mul, mul_comm]
      linarith
    have hzeroP : (∫ _w : E, (0 : ℝ) ∂P) = 0 := integral_zero E ℝ
    rwa [hzeroP] at hconvP
  have hvT_I : Integrable (fun w : E => v (t0 : ℝ) (w t0 0)) P := by
    have hc : Continuous fun w : E => v (t0 : ℝ) (w t0 0) :=
      Real.continuous_exp.comp (continuous_const.mul
        ((continuous_apply 0).comp (continuous_eval_const t0)))
    refine Integrable.of_bound hc.aestronglyMeasurable 1 ?_
    filter_upwards [hP.mem_ae] with w hw
    have h0 := hv01 t0 ⟨t0.coe_nonneg, le_rfl⟩ _ ((hw t0).1 0)
    rw [Real.norm_eq_abs, abs_of_nonneg h0.1]; exact h0.2
  have hBI : Integrable Bfn P :=
    (((integrable_const (1 : ℝ)).indicator hEmean_m).add (integrable_const (κ / 4))).add hvT_I
  have hNegLe (n : ℕ) :
      (∫ w, (∫ u in Ioc (0 : ℝ) (t0 : ℝ), min (Φm n w u) 0) ∂P) ≤
        (∫ w, Bfn w ∂P) - v 0 (y 0) := by
    have hstep1 : (∫ w, (∫ u in Ioc (0 : ℝ) (t0 : ℝ), min (Φm n w u) 0) ∂P) ≤
        ∫ w, (∫ u in Ioc (0 : ℝ) (t0 : ℝ), Φm n w u) ∂P := by
      refine integral_mono_ae ((hΦmProd n).inf (integrable_const 0)).integral_prod_left
        (hΦmProd n).integral_prod_left ?_
      filter_upwards [hP.mem_ae] with w hw
      exact integral_mono ((hΦw_int n w hw).inf (integrable_const 0)) (hΦw_int n w hw)
        fun u => min_le_left _ _
    have hstep2 := integral_mono_ae (hVmI n) hBI (hVm_le_B n)
    linarith [hVm_expect n]
  have h0le : 0 ≤ (∫ w, Bfn w ∂P) - v 0 (y 0) :=
    le_of_tendsto hNegLim (Eventually.of_forall hNegLe)
  have hBint : (∫ w, Bfn w ∂P) = P.real Emean + κ / 4 + ∫ w, v (t0 : ℝ) (w t0 0) ∂P := by
    have h1 : Integrable (Emean.indicator (fun _ => (1 : ℝ))) P :=
      (integrable_const (1 : ℝ)).indicator hEmean_m
    have h1c : Integrable (fun w : E => Emean.indicator (fun _ => (1 : ℝ)) w + κ / 4) P :=
      h1.add (integrable_const (κ / 4))
    have h1ind : (∫ w : E, Emean.indicator (fun _ => (1 : ℝ)) w ∂P) = P.real Emean := by
      have hi := integral_indicator_const (μ := P) (1 : ℝ) hEmean_m
      simpa only [smul_eq_mul, mul_one] using hi
    dsimp only [Bfn]
    rw [integral_add h1c hvT_I, integral_add h1 (integrable_const (κ / 4)),
      h1ind, integral_const, probReal_univ, smul_eq_mul, one_mul]
  linarith

private theorem apTruncated_feller_branching_click_eps
    {K : ℕ} (hK : 1 ≤ K) {α lam C M0 κ L γ ε : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hM0_pos : 0 < M0)
    (hκpos : 0 < κ) (hexp2 : 0 < 1 - Real.exp (-2 : ℝ))
    (hκeq : κ = Real.exp (-(4 * α * C / (1 - Real.exp (-2 : ℝ)))))
    (hexpL : Real.exp (-α * L) = κ / 4)
    (hLle : L ≤ 3 / 4 * M0)
    (hγeq : γ = 2 * α * M0) (hγpos : 0 < γ)
    {t0 : ℝ≥0} (ht0_pos : (0 : ℝ) < (t0 : ℝ)) (hγt0 : γ * (t0 : ℝ) = 2)
    {y : Fin (K + 1) → ℝ} (hy : y ∈ loadSimplex K) (hy0M : y 0 * M0 ≤ C)
    {P : Measure C(ℝ≥0, Fin (K + 1) → ℝ)} (hP : IsAPTruncatedDiffusionLaw K α lam y P)
    {Emean : Set C(ℝ≥0, Fin (K + 1) → ℝ)}
    (hEmean_eq : Emean = {w | ∃ s : ℝ≥0, s ≤ t0 ∧ 7 / 4 * M0 < meanLoadFin K (w s)})
    (hEmean_m : MeasurableSet Emean) (hEmean_le : P.real Emean ≤ κ / 4)
    (hε0 : 0 < ε) (hεhi : ε < 1 / (2 * γ)) :
    κ / 2 ≤ ∫ w, Real.exp (-w t0 0 / ε) ∂P := by
  let yFn : ℝ → ℝ := fun s =>
    ε * Real.exp (-γ * ((t0 : ℝ) - s)) + (1 - Real.exp (-γ * ((t0 : ℝ) - s))) / (2 * γ)
  have hyFn_pos (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (t0 : ℝ)) : 0 < yFn s := by
    dsimp only [yFn]
    have hexp_le : Real.exp (-γ * ((t0 : ℝ) - s)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hs.2])
    have h1 : 0 < ε * Real.exp (-γ * ((t0 : ℝ) - s)) := mul_pos hε0 (Real.exp_pos _)
    have h2 : 0 ≤ (1 - Real.exp (-γ * ((t0 : ℝ) - s))) / (2 * γ) :=
      div_nonneg (sub_nonneg.mpr hexp_le) (by positivity)
    linarith
  have hyFn_le (s : ℝ) : yFn s ≤ 1 / (2 * γ) := by
    dsimp only [yFn]
    have h1 : ε * Real.exp (-γ * ((t0 : ℝ) - s)) ≤
        (1 / (2 * γ)) * Real.exp (-γ * ((t0 : ℝ) - s)) :=
      mul_le_mul_of_nonneg_right hεhi.le (Real.exp_pos _).le
    have heq : (1 / (2 * γ)) * Real.exp (-γ * ((t0 : ℝ) - s)) +
        (1 - Real.exp (-γ * ((t0 : ℝ) - s))) / (2 * γ) = 1 / (2 * γ) := by ring
    linarith
  have hyFn_deriv (s : ℝ) : HasDerivAt yFn (γ * yFn s - 1 / 2) s := by
    have he1 : HasDerivAt (fun r : ℝ => -γ * ((t0 : ℝ) - r)) γ s := by
      have h1 : HasDerivAt (fun r : ℝ => (t0 : ℝ) - r) (-1) s :=
        (hasDerivAt_id' s).const_sub (t0 : ℝ)
      simpa only [mul_neg, mul_one, neg_neg] using h1.const_mul (-γ)
    have hexp : HasDerivAt (fun r : ℝ => Real.exp (-γ * ((t0 : ℝ) - r)))
        (γ * Real.exp (-γ * ((t0 : ℝ) - s))) s := he1.exp.congr_deriv (by ring)
    have hterm1 : HasDerivAt (fun r : ℝ => ε * Real.exp (-γ * ((t0 : ℝ) - r)))
        (ε * (γ * Real.exp (-γ * ((t0 : ℝ) - s)))) s := hexp.const_mul ε
    have hterm2 : HasDerivAt (fun r : ℝ => (1 - Real.exp (-γ * ((t0 : ℝ) - r))) / (2 * γ))
        (-(γ * Real.exp (-γ * ((t0 : ℝ) - s))) / (2 * γ)) s :=
      (hexp.const_sub 1).div_const (2 * γ)
    refine (hterm1.add hterm2).congr_deriv ?_
    dsimp only [yFn]
    field_simp [hγpos.ne']
    ring
  let β : ℝ → ℝ := fun s => (yFn s)⁻¹
  let β' : ℝ → ℝ := fun s => (1 / 2) * (β s) ^ 2 - γ * β s
  have hβpos (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (t0 : ℝ)) : 0 < β s := inv_pos.mpr (hyFn_pos s hs)
  have hβge (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (t0 : ℝ)) : 2 * γ ≤ β s := by
    dsimp only [β]
    rw [le_inv_comm₀ (by positivity) (hyFn_pos s hs)]
    simpa only [one_div] using hyFn_le s
  have hβd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (t0 : ℝ)) : HasDerivAt β (β' s) s := by
    have hd := (hyFn_deriv s).inv (hyFn_pos s hs).ne'
    refine hd.congr_deriv ?_
    dsimp only [β', β]
    field_simp [(hyFn_pos s hs).ne']
    ring
  have hyFn_c : Continuous yFn := by dsimp [yFn]; fun_prop
  have hβc : ContinuousOn β (Icc (0 : ℝ) (t0 : ℝ)) :=
    hyFn_c.continuousOn.inv₀ fun s hs => (hyFn_pos s hs).ne'
  have hβ'c : ContinuousOn β' (Icc (0 : ℝ) (t0 : ℝ)) :=
    (continuousOn_const.mul (hβc.pow 2)).sub (continuousOn_const.mul hβc)
  have hv0_ge : κ ≤ Real.exp (-β 0 * y 0) := by
    have hneg2 : -γ * ((t0 : ℝ) - 0) = -2 := by rw [sub_zero, neg_mul, hγt0]
    have hy0_lb : (1 - Real.exp (-2 : ℝ)) / (2 * γ) ≤ yFn 0 := by
      dsimp only [yFn]
      rw [hneg2]
      have hpos : 0 ≤ ε * Real.exp (-2 : ℝ) := mul_nonneg hε0.le (Real.exp_pos _).le
      linarith
    have hβ0_le : β 0 ≤ 2 * γ / (1 - Real.exp (-2 : ℝ)) := by
      dsimp only [β]
      rw [inv_le_comm₀ (hyFn_pos 0 ⟨le_rfl, t0.coe_nonneg⟩) (div_pos (by positivity) hexp2),
        inv_div]
      exact hy0_lb
    have hβy0 : β 0 * y 0 ≤ 4 * α * C / (1 - Real.exp (-2 : ℝ)) := by
      have h1 : β 0 * y 0 ≤ (2 * γ / (1 - Real.exp (-2 : ℝ))) * y 0 :=
        mul_le_mul_of_nonneg_right hβ0_le (hy.1 0)
      have h2 : (2 * γ / (1 - Real.exp (-2 : ℝ))) * y 0 =
          4 * α * (y 0 * M0) / (1 - Real.exp (-2 : ℝ)) := by rw [hγeq]; ring
      have h3 : 4 * α * (y 0 * M0) / (1 - Real.exp (-2 : ℝ)) ≤
          4 * α * C / (1 - Real.exp (-2 : ℝ)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy0M (by positivity)) hexp2.le
      linarith
    rw [hκeq]
    exact Real.exp_le_exp.mpr (by linarith)
  have hvt0 (z : ℝ) : Real.exp (-β (t0 : ℝ) * z) = Real.exp (-z / ε) := by
    have hyT : yFn (t0 : ℝ) = ε := by simp [yFn]
    have hβT : β (t0 : ℝ) = ε⁻¹ := by simp [β, hyT]
    rw [hβT]; congr 1; ring
  have hv_small (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (t0 : ℝ)) (z : ℝ) (hz : 3 / 8 ≤ z) :
      Real.exp (-β s * z) ≤ κ / 4 := by
    rw [← hexpL]
    refine Real.exp_le_exp.mpr ?_
    have h1 : 4 * α * M0 ≤ β s := by have := hβge s hs; linarith
    have h2 : (3 / 2 : ℝ) * α * M0 ≤ β s * z := by
      have := mul_le_mul h1 hz (by norm_num) (hβpos s hs).le
      linarith
    have h3 : α * L ≤ (3 / 2 : ℝ) * α * M0 := by nlinarith
    linarith
  have hAnonneg (u : ℝ) (hu : u ∈ Icc (0 : ℝ) (t0 : ℝ)) (x : Fin (K + 1) → ℝ)
      (hx : x ∈ loadSimplex K) (hx0 : x 0 ≤ 1 / 2) (hxm : meanLoadFin K x ≤ 2 * M0) :
      0 ≤ (-β' u * x 0 * Real.exp (-β u * x 0)) +
        apZeroCoordOp K α lam (fun z => Real.exp (-β u * z)) x := by
    rw [apZeroCoordOp_exp_neg_mul, eval_apTruncatedDrift_zero hK]
    have hcalc : -β' u * x 0 * Real.exp (-β u * x 0) +
        (x 0 * (1 - x 0) * (β u) ^ 2 * Real.exp (-β u * x 0) +
          (α * (∑ j : Fin (K + 1), (j.val : ℝ) * x j) * x 0 - lam * x 0) *
            (-β u * Real.exp (-β u * x 0))) =
        Real.exp (-β u * x 0) * x 0 *
          ((1 / 2 - x 0) * (β u) ^ 2 + (γ - α * meanLoadFin K x + lam) * β u) := by
      dsimp only [β', meanLoadFin]; ring
    rw [hcalc]
    have h1 : 0 ≤ (1 / 2 - x 0) * (β u) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have h2 : 0 ≤ (γ - α * meanLoadFin K x + lam) * β u :=
      mul_nonneg (by nlinarith) (hβpos u hu).le
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (hx.1 0)) (add_nonneg h1 h2)
  have hmain := apTruncated_feller_click_riccati_bound hM0_pos hκpos ht0_pos hP hEmean_eq hEmean_m
    β β' hβpos hβd hβc hβ'c hv_small hAnonneg
  simp_rw [hvt0] at hmain
  linarith

theorem apTruncated_feller_branching_click
    {α lam C : ℝ} (hα : 0 < α) (hlam : 0 < lam) (hC : 0 < C) :
    let κ : ℝ := Real.exp (-(4 * α * C / (1 - Real.exp (-2))))
    let L : ℝ := Real.log (4 / κ) / α
    let Rstar : ℝ := max 1 (max (4 * C) (4 * (lam / α + L) / 3))
    ∀ {K : ℕ} (_hK : 1 ≤ K) {M0 : ℝ} (_hM0 : Rstar ≤ M0)
      {y : Fin (K + 1) → ℝ} (_hy : y ∈ loadSimplex K)
      (_hy0M : y 0 * M0 ≤ C) (_hyM : meanLoadFin K y ≤ M0)
      {P : Measure C(ℝ≥0, Fin (K + 1) → ℝ)} (_hP : IsAPTruncatedDiffusionLaw K α lam y P),
      ENNReal.ofReal (κ / 2) ≤
        P {w | apTruncatedClickTime w ≤ (((1 / (α * M0)).toNNReal : ℝ≥0) : ℝ≥0∞)} := by
  intro κ L Rstar K hK M0 hM0 y hy hy0M hyM P hP
  classical
  let _ := hP.isProbabilityMeasure
  let E := C(ℝ≥0, Fin (K + 1) → ℝ)
  have hexp2 : 0 < 1 - Real.exp (-2 : ℝ) := by
    have hlt : Real.exp (-2 : ℝ) < Real.exp 0 := Real.exp_lt_exp.mpr (by norm_num)
    rw [Real.exp_zero] at hlt
    linarith
  have hκpos : 0 < κ := Real.exp_pos _
  have hκlt1 : κ < 1 := by
    calc κ = Real.exp (-(4 * α * C / (1 - Real.exp (-2 : ℝ)))) := rfl
      _ < Real.exp 0 := Real.exp_lt_exp.mpr (neg_lt_zero.mpr (div_pos (by positivity) hexp2))
      _ = 1 := Real.exp_zero
  have hLpos : 0 < L := by
    dsimp [L]
    refine div_pos (Real.log_pos ?_) hα
    rw [one_lt_div hκpos]
    linarith
  have hexpL : Real.exp (-α * L) = κ / 4 := by
    dsimp [L]
    have hcalc : -α * (Real.log (4 / κ) / α) = -Real.log (4 / κ) := by field_simp [hα.ne']
    rw [hcalc, Real.exp_neg, Real.exp_log (div_pos (by norm_num) hκpos), inv_div]
  have hM0_1 : 1 ≤ M0 := (le_max_left _ _).trans hM0
  have hM0_pos : 0 < M0 := lt_of_lt_of_le zero_lt_one hM0_1
  have hM0_L : 4 * (lam / α + L) / 3 ≤ M0 := ((le_max_right _ _).trans (le_max_right _ _)).trans hM0
  have hLle : L ≤ 3 / 4 * M0 := by
    have : 0 < lam / α := div_pos hlam hα
    linarith
  let t0 : ℝ≥0 := (1 / (α * M0)).toNNReal
  have ht0_val : (t0 : ℝ) = 1 / (α * M0) := Real.coe_toNNReal _ (by positivity)
  have ht0_pos : (0 : ℝ) < (t0 : ℝ) := by rw [ht0_val]; positivity
  let γ : ℝ := 2 * α * M0
  have hγpos : 0 < γ := by dsimp [γ]; positivity
  have hγt0 : γ * (t0 : ℝ) = 2 := by
    dsimp [γ]; rw [ht0_val]; field_simp [hα.ne', hM0_pos.ne']
  let Emean : Set E := {w | ∃ s : ℝ≥0, s ≤ t0 ∧ 7 / 4 * M0 < meanLoadFin K (w s)}
  have hEmean_m : MeasurableSet Emean := by
    obtain ⟨u0, hu0⟩ := TopologicalSpace.exists_dense_seq ℝ≥0
    let u : ℕ → ℝ≥0 := fun n => min t0 (u0 n)
    have hEq : Emean = ⋃ n : ℕ, {w : E | 7 / 4 * M0 < meanLoadFin K (w (u n))} := by
      ext w
      simp only [Emean, mem_ofPred_eq, mem_iUnion]
      constructor
      · rintro ⟨s, hs0, hs⟩
        rcases lt_or_eq_of_le hs0 with hlt | rfl
        · have hop : IsOpen {z : ℝ≥0 | z < t0 ∧ 7 / 4 * M0 < meanLoadFin K (w z)} :=
            (isOpen_lt continuous_id continuous_const).inter
              (isOpen_lt continuous_const ((continuous_meanLoadFin K).comp w.continuous))
          obtain ⟨n, hn1, hn2⟩ := hu0.exists_mem_open hop ⟨s, hlt, hs⟩
          exact ⟨n, by simpa only [u, min_eq_right hn1.le] using hn2⟩
        · obtain ⟨n, hn⟩ := hu0.exists_mem_open isOpen_Ioi ⟨t0 + 1, lt_add_one t0⟩
          have hle : t0 ≤ u0 n := le_of_lt hn
          exact ⟨n, by simpa only [u, min_eq_left hle] using hs⟩
      · rintro ⟨n, hn⟩
        exact ⟨u n, min_le_left _ _, hn⟩
    rw [hEq]
    exact MeasurableSet.iUnion fun n =>
      (isOpen_lt continuous_const ((continuous_meanLoadFin K).comp
        (continuous_eval_const (u n)))).measurableSet
  have hEmean_le : P.real Emean ≤ κ / 4 := by
    have hville := apTruncated_meanLoad_exp_ville hα hlam.le hy hP t0 hLpos
    have hsub : Emean ⊆ {w | ∃ s : ℝ≥0, s ≤ t0 ∧
        meanLoadFin K y + lam * (t0 : ℝ) + L < meanLoadFin K (w s)} := by
      rintro w ⟨s, hs0, hs⟩
      refine ⟨s, hs0, lt_of_le_of_lt ?_ hs⟩
      have ht0_le : (t0 : ℝ) ≤ 1 / α := by
        rw [ht0_val]
        exact div_le_div_of_nonneg_left zero_le_one hα (by nlinarith)
      have hlam_t0 : lam * (t0 : ℝ) ≤ lam / α := by
        have := mul_le_mul_of_nonneg_left ht0_le hlam.le
        simpa only [mul_one_div] using this
      linarith
    have hmeas := (measure_mono hsub).trans hville
    rw [hexpL] at hmeas
    have htoR := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas
    rwa [ENNReal.toReal_ofReal (by positivity)] at htoR
  let epsSeq : ℕ → ℝ := fun n => 1 / (2 * γ * ((n : ℝ) + 2))
  have heps0 (n : ℕ) : 0 < epsSeq n := by dsimp [epsSeq]; positivity
  have hepsHi (n : ℕ) : epsSeq n < 1 / (2 * γ) := by
    dsimp [epsSeq]
    refine div_lt_div_of_pos_left zero_lt_one (by positivity) ?_
    have hn : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    nlinarith
  let Zset : Set E := {w | w t0 0 = 0}
  have hZclosed : IsClosed Zset :=
    isClosed_eq ((continuous_apply 0).comp (continuous_eval_const t0)) continuous_const
  have hZlim : Tendsto (fun n => ∫ w, Real.exp (-w t0 0 / epsSeq n) ∂P) atTop
      (𝓝 (P.real Zset)) := by
    have hrew : P.real Zset = ∫ w, Zset.indicator (fun _ => (1 : ℝ)) w ∂P :=
      (integral_indicator_one hZclosed.measurableSet).symm
    rw [hrew]
    have hZcont (n : ℕ) : Continuous fun w : E => Real.exp (-w t0 0 / epsSeq n) := by
      have h0 : Continuous fun w : E => w t0 0 :=
        (continuous_apply 0).comp (continuous_eval_const t0)
      fun_prop
    refine tendsto_integral_of_dominated_convergence (fun _ : E => (1 : ℝ))
      (fun n => (hZcont n).aestronglyMeasurable)
      (integrable_const 1) ?_ ?_
    · intro n
      filter_upwards [hP.mem_ae] with w hw
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr ((hw t0).1 0)) (heps0 n).le)
    · filter_upwards [hP.mem_ae] with w hw
      by_cases hz : w t0 0 = 0
      · have hmem : w ∈ Zset := hz
        rw [Set.indicator_of_mem hmem]
        have hall (n : ℕ) : Real.exp (-w t0 0 / epsSeq n) = 1 := by simp [hz]
        simpa only [hall] using tendsto_const_nhds
      · have hnot : w ∉ Zset := hz
        rw [Set.indicator_of_notMem hnot]
        have hpos : 0 < w t0 0 := lt_of_le_of_ne ((hw t0).1 0) (Ne.symm hz)
        have hdiv (n : ℕ) : -w t0 0 / epsSeq n = -(w t0 0 * (2 * γ)) * ((n : ℝ) + 2) := by
          dsimp only [epsSeq]
          field_simp [(by positivity : 2 * γ * ((n : ℝ) + 2) ≠ 0)]
        simp_rw [hdiv]
        have hbot : Tendsto (fun n : ℕ => -(w t0 0 * (2 * γ)) * ((n : ℝ) + 2)) atTop atBot := by
          have ht : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
            tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
          exact ht.const_mul_atTop_of_neg (by nlinarith)
        exact Real.tendsto_exp_atBot.comp hbot
  have hZge : κ / 2 ≤ P.real Zset :=
    ge_of_tendsto hZlim (Eventually.of_forall fun n =>
      apTruncated_feller_branching_click_eps hK hα hlam hM0_pos hκpos hexp2 rfl hexpL hLle
        rfl hγpos ht0_pos hγt0 hy hy0M hP rfl hEmean_m hEmean_le (heps0 n) (hepsHi n))
  have hsub : Zset ⊆ {w | apTruncatedClickTime w ≤ (t0 : ℝ≥0∞)} := by
    intro w hw
    exact sInf_le (show (t0 : ℝ≥0∞) ∈ (fun t : ℝ≥0 => (t : ℝ≥0∞)) '' {t : ℝ≥0 | w t 0 = 0} from
      ⟨t0, hw, rfl⟩)
  have hofReal : ENNReal.ofReal (κ / 2) ≤ P Zset := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top P Zset)]
    exact ENNReal.ofReal_le_ofReal hZge
  exact hofReal.trans (measure_mono hsub)

end FellerBranchingClick

section InfiniteDawsonGirsanov

/-- Source: audiffren_pardoux2013, eq. (1.1), Thm 1. -/
noncomputable def apInfDG (α lam : ℝ) (T : ℝ≥0) (w : C(ℝ≥0, ℕ → ℝ)) : ℝ :=
  Real.exp (-(α / 2) * (meanLoad (w T) - meanLoad (w 0)) +
    (α * lam / 2) * (T : ℝ) -
    (α ^ 2 / 4) * (∫ u in (0 : ℝ)..(T : ℝ), loadVariance (w u.toNNReal)))

private theorem measurable_meanLoad : Measurable meanLoad :=
  Measurable.tsum fun k => measurable_const.mul (measurable_pi_apply k)

private theorem measurable_secondLoad : Measurable secondLoad :=
  Measurable.tsum fun k => measurable_const.mul (measurable_pi_apply k)

private theorem measurable_loadVariance : Measurable loadVariance :=
  Measurable.tsum fun k =>
    ((measurable_const.sub measurable_meanLoad).pow_const 2).mul (measurable_pi_apply k)

private theorem measurable_eval_uncurry :
    Measurable fun p : C(ℝ≥0, ℕ → ℝ) × ℝ => p.1 p.2.toNNReal :=
  (ContinuousEval.continuous_eval.comp
    (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd))).measurable

theorem measurable_apInfDG (α lam : ℝ) (T : ℝ≥0) : Measurable (apInfDG α lam T) := by
  have hM (t : ℝ≥0) : Measurable (fun w : C(ℝ≥0, ℕ → ℝ) => meanLoad (w t)) :=
    measurable_meanLoad.comp (continuous_eval_const t).measurable
  have hI : Measurable (fun w : C(ℝ≥0, ℕ → ℝ) =>
      ∫ u in (0 : ℝ)..(T : ℝ), loadVariance (w u.toNNReal)) := by
    have hfun : (fun w : C(ℝ≥0, ℕ → ℝ) =>
        ∫ u in (0 : ℝ)..(T : ℝ), loadVariance (w u.toNNReal)) =
        fun w => ∫ u, loadVariance (w u.toNNReal) ∂(volume.restrict (Ioc (0 : ℝ) (T : ℝ))) := by
      funext w
      rw [intervalIntegral.integral_of_le T.coe_nonneg]
    rw [hfun]
    have hprod : StronglyMeasurable
        (fun p : C(ℝ≥0, ℕ → ℝ) × ℝ => loadVariance (p.1 p.2.toNNReal)) :=
      (measurable_loadVariance.comp measurable_eval_uncurry).stronglyMeasurable
    exact hprod.integral_prod_right'.measurable
  unfold apInfDG
  exact Real.continuous_exp.measurable.comp
    (((measurable_const.mul ((hM T).sub (hM 0))).add measurable_const).sub
      (measurable_const.mul hI))

theorem apInfDG_pos (α lam : ℝ) (T : ℝ≥0) (w : C(ℝ≥0, ℕ → ℝ)) :
    0 < apInfDG α lam T w :=
  Real.exp_pos _

theorem clampInfPath_apply (T : ℝ≥0) (w : C(ℝ≥0, ℕ → ℝ)) (t : ℝ≥0) :
    clampInfPath T w t = w (min t T) := rfl

theorem clampInfPath_of_le {s t : ℝ≥0} (hst : s ≤ t) (w : C(ℝ≥0, ℕ → ℝ)) :
    clampInfPath s (clampInfPath t w) = clampInfPath s w := by
  ext u k
  exact congrFun (congrArg w (min_eq_left ((min_le_right u s).trans hst))) k

theorem apInfDG_clampInfPath (α lam : ℝ) (T : ℝ≥0) (w : C(ℝ≥0, ℕ → ℝ)) :
    apInfDG α lam T (clampInfPath T w) = apInfDG α lam T w := by
  unfold apInfDG
  have hT : clampInfPath T w T = w T := congrArg w (min_self T)
  have h0 : clampInfPath T w 0 = w 0 := congrArg w (min_eq_left zero_le)
  have hI : (∫ u in (0 : ℝ)..(T : ℝ), loadVariance (clampInfPath T w u.toNNReal)) =
      ∫ u in (0 : ℝ)..(T : ℝ), loadVariance (w u.toNNReal) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le T.coe_nonneg] at hu
    have huT : u.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hu.2
    simp only [clampInfPath_apply, min_eq_left huT]
  rw [hT, h0, hI]

theorem apInfDG_cocycle (α lam : ℝ) (T S : ℝ≥0) {w : C(ℝ≥0, ℕ → ℝ)}
    (hint : IntervalIntegrable (fun u : ℝ => loadVariance (w u.toNNReal)) volume
      0 ((T + S : ℝ≥0) : ℝ)) :
    apInfDG α lam (T + S) w = apInfDG α lam T w * apInfDG α lam S (shiftPath T w) := by
  unfold apInfDG
  rw [← Real.exp_add]
  congr 1
  have hTS : ((T + S : ℝ≥0) : ℝ) = (T : ℝ) + (S : ℝ) := NNReal.coe_add T S
  have hsh0 : shiftPath T w 0 = w T := by simp [shiftPath]
  have hshS : shiftPath T w S = w (T + S) := rfl
  have h0T : IntervalIntegrable (fun u : ℝ => loadVariance (w u.toNNReal)) volume 0 (T : ℝ) := by
    refine hint.mono_set ?_
    rw [Set.uIcc_of_le T.coe_nonneg, Set.uIcc_of_le (T + S).coe_nonneg]
    exact Icc_subset_Icc_right (by exact_mod_cast le_self_add)
  have hTSi : IntervalIntegrable (fun u : ℝ => loadVariance (w u.toNNReal)) volume
      (T : ℝ) ((T + S : ℝ≥0) : ℝ) := by
    refine hint.mono_set ?_
    rw [Set.uIcc_of_le (by exact_mod_cast le_self_add), Set.uIcc_of_le (T + S).coe_nonneg]
    exact Icc_subset_Icc_left T.coe_nonneg
  have hsplit : (∫ u in (0 : ℝ)..((T + S : ℝ≥0) : ℝ), loadVariance (w u.toNNReal)) =
      (∫ u in (0 : ℝ)..(T : ℝ), loadVariance (w u.toNNReal)) +
        (∫ u in (T : ℝ)..((T : ℝ) + (S : ℝ)), loadVariance (w u.toNNReal)) := by
    rw [← hTS]
    exact (intervalIntegral.integral_add_adjacent_intervals h0T hTSi).symm
  have hshiftI : (∫ u in (T : ℝ)..((T : ℝ) + (S : ℝ)), loadVariance (w u.toNNReal)) =
      ∫ v in (0 : ℝ)..(S : ℝ), loadVariance (shiftPath T w v.toNNReal) := by
    have hcomp := intervalIntegral.integral_comp_add_left
      (f := fun u : ℝ => loadVariance (w u.toNNReal)) (T : ℝ) (a := (0 : ℝ)) (b := (S : ℝ))
    rw [add_zero] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [Set.uIcc_of_le S.coe_nonneg] at hv
    have hnn : ((T : ℝ) + v).toNNReal = T + v.toNNReal := by
      ext
      rw [Real.coe_toNNReal _ (add_nonneg T.coe_nonneg hv.1), NNReal.coe_add,
        Real.coe_toNNReal _ hv.1]
    simp only [shiftPath, ContinuousMap.coe_mk, hnn]
  rw [hsplit, hshiftI, hTS, hsh0, hshS]
  ring

private theorem meanLoadFin_projTail_eq (K : ℕ) (y : ℕ → ℝ) :
    meanLoadFin (K + 1) (projTail K y) =
      (∑ k ∈ Finset.range (K + 1), (k : ℝ) * y k) +
        ((K + 1 : ℕ) : ℝ) * (1 - ∑ k ∈ Finset.range (K + 1), y k) := by
  unfold meanLoadFin
  rw [Fin.sum_univ_castSucc]
  have hhead : (∑ k : Fin (K + 1), (k.castSucc.val : ℝ) * projTail K y k.castSucc) =
      ∑ k ∈ Finset.range (K + 1), (k : ℝ) * y k := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [projTail, Fin.val_castSucc, k.is_lt, ↓reduceIte]
  have hlast : ((Fin.last (K + 1)).val : ℝ) * projTail K y (Fin.last (K + 1)) =
      ((K + 1 : ℕ) : ℝ) * (1 - ∑ k ∈ Finset.range (K + 1), y k) := by
    simp only [projTail, Fin.val_last, lt_self_iff_false, ↓reduceIte]
  rw [hhead, hlast]

private theorem secondLoadFin_projTail_eq (K : ℕ) (y : ℕ → ℝ) :
    secondLoadFin (K + 1) (projTail K y) =
      (∑ k ∈ Finset.range (K + 1), (k : ℝ) ^ 2 * y k) +
        ((K + 1 : ℕ) : ℝ) ^ 2 * (1 - ∑ k ∈ Finset.range (K + 1), y k) := by
  unfold secondLoadFin
  rw [Fin.sum_univ_castSucc]
  have hhead : (∑ k : Fin (K + 1), (k.castSucc.val : ℝ) ^ 2 * projTail K y k.castSucc) =
      ∑ k ∈ Finset.range (K + 1), (k : ℝ) ^ 2 * y k := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [projTail, Fin.val_castSucc, k.is_lt, ↓reduceIte]
  have hlast : ((Fin.last (K + 1)).val : ℝ) ^ 2 * projTail K y (Fin.last (K + 1)) =
      ((K + 1 : ℕ) : ℝ) ^ 2 * (1 - ∑ k ∈ Finset.range (K + 1), y k) := by
    simp only [projTail, Fin.val_last, lt_self_iff_false, ↓reduceIte]
  rw [hhead, hlast]

private theorem meanLoadFin_projTail_bounds {y : ℕ → ℝ} (hy : y ∈ infiniteSimplex)
    (h1 : FiniteFirstLoad y) (K : ℕ) :
    (∑ k ∈ Finset.range (K + 1), (k : ℝ) * y k) ≤ meanLoadFin (K + 1) (projTail K y) ∧
      meanLoadFin (K + 1) (projTail K y) ≤ meanLoad y := by
  rw [meanLoadFin_projTail_eq]
  have htail_nn : 0 ≤ 1 - ∑ k ∈ Finset.range (K + 1), y k :=
    sub_nonneg.mpr (infiniteSimplex_sum_range_le_one hy (K + 1))
  constructor
  · have : 0 ≤ ((K + 1 : ℕ) : ℝ) * (1 - ∑ k ∈ Finset.range (K + 1), y k) :=
      mul_nonneg (Nat.cast_nonneg _) htail_nn
    linarith
  · have htail0 : HasSum (fun m : ℕ => y (m + (K + 1))) (1 - ∑ k ∈ Finset.range (K + 1), y k) :=
      (hasSum_nat_add_iff' (f := y) (K + 1)).mpr hy.2
    have htail1 : HasSum (fun m : ℕ => ((m + (K + 1) : ℕ) : ℝ) * y (m + (K + 1)))
        (meanLoad y - ∑ k ∈ Finset.range (K + 1), (k : ℝ) * y k) :=
      (hasSum_nat_add_iff' (f := fun k => (k : ℝ) * y k) (K + 1)).mpr h1.hasSum
    have hmul := htail0.mul_left ((K + 1 : ℕ) : ℝ)
    have hle : ((K + 1 : ℕ) : ℝ) * (1 - ∑ k ∈ Finset.range (K + 1), y k) ≤
        meanLoad y - ∑ k ∈ Finset.range (K + 1), (k : ℝ) * y k := by
      rw [← hmul.tsum_eq, ← htail1.tsum_eq]
      refine hmul.summable.tsum_le_tsum (fun m => ?_) htail1.summable
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_left (K + 1) m) (hy.1 _)
    linarith

private theorem secondLoadFin_projTail_bounds {y : ℕ → ℝ} (hy : y ∈ infiniteSimplex)
    (h2 : FiniteSecondLoad y) (K : ℕ) :
    (∑ k ∈ Finset.range (K + 1), (k : ℝ) ^ 2 * y k) ≤ secondLoadFin (K + 1) (projTail K y) ∧
      secondLoadFin (K + 1) (projTail K y) ≤ secondLoad y := by
  rw [secondLoadFin_projTail_eq]
  have htail_nn : 0 ≤ 1 - ∑ k ∈ Finset.range (K + 1), y k :=
    sub_nonneg.mpr (infiniteSimplex_sum_range_le_one hy (K + 1))
  constructor
  · have : 0 ≤ ((K + 1 : ℕ) : ℝ) ^ 2 * (1 - ∑ k ∈ Finset.range (K + 1), y k) :=
      mul_nonneg (sq_nonneg _) htail_nn
    linarith
  · have htail0 : HasSum (fun m : ℕ => y (m + (K + 1))) (1 - ∑ k ∈ Finset.range (K + 1), y k) :=
      (hasSum_nat_add_iff' (f := y) (K + 1)).mpr hy.2
    have htail2 : HasSum (fun m : ℕ => ((m + (K + 1) : ℕ) : ℝ) ^ 2 * y (m + (K + 1)))
        (secondLoad y - ∑ k ∈ Finset.range (K + 1), (k : ℝ) ^ 2 * y k) :=
      (hasSum_nat_add_iff' (f := fun k => (k : ℝ) ^ 2 * y k) (K + 1)).mpr h2.hasSum
    have hmul := htail0.mul_left (((K + 1 : ℕ) : ℝ) ^ 2)
    have hle : ((K + 1 : ℕ) : ℝ) ^ 2 * (1 - ∑ k ∈ Finset.range (K + 1), y k) ≤
        secondLoad y - ∑ k ∈ Finset.range (K + 1), (k : ℝ) ^ 2 * y k := by
      rw [← hmul.tsum_eq, ← htail2.tsum_eq]
      refine hmul.summable.tsum_le_tsum (fun m => ?_) htail2.summable
      have hsq : ((K + 1 : ℕ) : ℝ) ^ 2 ≤ ((m + (K + 1) : ℕ) : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.le_add_left (K + 1) m) 2
      exact mul_le_mul_of_nonneg_right hsq (hy.1 _)
    linarith

private theorem tendsto_meanLoadFin_projTail {y : ℕ → ℝ} (hy : y ∈ infiniteSimplex)
    (h1 : FiniteFirstLoad y) :
    Tendsto (fun K : ℕ => meanLoadFin (K + 1) (projTail K y)) atTop (𝓝 (meanLoad y)) := by
  have hlo : Tendsto (fun K : ℕ => ∑ k ∈ Finset.range (K + 1), (k : ℝ) * y k)
      atTop (𝓝 (meanLoad y)) :=
    h1.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
    (fun K => (meanLoadFin_projTail_bounds hy h1 K).1)
    (fun K => (meanLoadFin_projTail_bounds hy h1 K).2)

private theorem tendsto_secondLoadFin_projTail {y : ℕ → ℝ} (hy : y ∈ infiniteSimplex)
    (h2 : FiniteSecondLoad y) :
    Tendsto (fun K : ℕ => secondLoadFin (K + 1) (projTail K y)) atTop (𝓝 (secondLoad y)) := by
  have hlo : Tendsto (fun K : ℕ => ∑ k ∈ Finset.range (K + 1), (k : ℝ) ^ 2 * y k)
      atTop (𝓝 (secondLoad y)) :=
    h2.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
    (fun K => (secondLoadFin_projTail_bounds hy h2 K).1)
    (fun K => (secondLoadFin_projTail_bounds hy h2 K).2)

private theorem tendsto_loadVarianceFin_projTail {y : ℕ → ℝ} (hy : y ∈ infiniteSimplex)
    (h2 : FiniteSecondLoad y) :
    Tendsto (fun K : ℕ => loadVarianceFin (K + 1) (projTail K y)) atTop (𝓝 (loadVariance y)) := by
  rw [loadVariance_eq_secondLoad_sub_sq hy h2]
  exact (tendsto_secondLoadFin_projTail hy h2).sub
    ((tendsto_meanLoadFin_projTail hy (h2.finiteFirstLoad hy)).pow 2)

private theorem loadVarianceFin_projTail_le_secondLoad {y : ℕ → ℝ} (hy : y ∈ infiniteSimplex)
    (h2 : FiniteSecondLoad y) (K : ℕ) :
    loadVarianceFin (K + 1) (projTail K y) ≤ secondLoad y := by
  unfold loadVarianceFin
  have h2le := (secondLoadFin_projTail_bounds hy h2 K).2
  nlinarith [sq_nonneg (meanLoadFin (K + 1) (projTail K y))]

private theorem continuous_apTruncatedDG_local (K : ℕ) (α lam : ℝ) (T : ℝ≥0) :
    Continuous (apTruncatedDG K α lam T) := by
  let Ω := C(ℝ≥0, Fin (K + 1) → ℝ)
  have hX : Continuous (fun wu : Ω × ℝ => wu.1 wu.2.toNNReal) :=
    continuous_eval.comp (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd))
  have hJ1 : Continuous (fun w : Ω =>
      ∫ u in (0 : ℝ)..(T : ℝ), (1 - w u.toNNReal (Fin.last K))) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (w : Ω) (u : ℝ) => (1 : ℝ) - w u.toNNReal (Fin.last K))
      ((continuous_const (y := (1 : ℝ))).sub ((continuous_apply (Fin.last K)).comp hX)) _ _
  have hJ2 : Continuous (fun w : Ω =>
      ∫ u in (0 : ℝ)..(T : ℝ), loadVarianceFin K (w u.toNNReal)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (w : Ω) (u : ℝ) => loadVarianceFin K (w u.toNNReal))
      ((continuous_loadVarianceFin K).comp hX) _ _
  unfold apTruncatedDG
  exact Real.continuous_exp.comp
    (((continuous_const.mul (((continuous_meanLoadFin K).comp (continuous_eval_const T)).sub
      ((continuous_meanLoadFin K).comp (continuous_eval_const 0)))).add
      (continuous_const.mul hJ1)).sub (continuous_const.mul hJ2))

private theorem ae_secondLoad_prod {α lam : ℝ} (hlam : 0 ≤ lam)
    {x : ℕ → ℝ} (hx : x ∈ infiniteSimplex) (_h2 : FiniteSecondLoad x)
    {P : Measure C(ℝ≥0, ℕ → ℝ)} (hP : IsAPInfiniteSimplexLaw α lam x P) (T : ℝ≥0) :
    let E := C(ℝ≥0, ℕ → ℝ)
    let μ := P.prod (volume.restrict (Ioc (0 : ℝ) (T : ℝ)))
    Integrable (fun p : E × ℝ => secondLoad (p.1 p.2.toNNReal)) μ ∧
      (∀ᵐ p : E × ℝ ∂μ, FiniteSecondLoad (p.1 p.2.toNNReal)) ∧
      (∫⁻ w, (∫⁻ u in Ioc (0 : ℝ) (T : ℝ), ENNReal.ofReal (secondLoad (w u.toNNReal))) ∂P) ≤
        ENNReal.ofReal ((secondLoad x + (2 * lam * meanLoad x + lam) * (T : ℝ) +
          lam ^ 2 * (T : ℝ) ^ 2) * (T : ℝ)) := by
  intro E μ
  let _ := hP.isProbabilityMeasure
  let C2 : ℝ := secondLoad x + (2 * lam * meanLoad x + lam) * (T : ℝ) + lam ^ 2 * (T : ℝ) ^ 2
  have hC20 : 0 ≤ C2 := by
    dsimp only [C2]
    have h1 := secondLoad_nonneg hx.1
    have h2' := meanLoad_nonneg hx.1
    positivity
  let secondLoadCl (y : ℕ → ℝ) : ℝ≥0∞ :=
    ∑' k : ℕ, ENNReal.ofReal ((k : ℝ) ^ 2 * clampUnit (y k))
  have hS2_meas : Measurable secondLoadCl :=
    Measurable.tsum fun k =>
      (ENNReal.continuous_ofReal.comp
        (continuous_const.mul (continuous_clampUnit.comp (continuous_apply k)))).measurable
  have hS2_eq (y : ℕ → ℝ) (hy : y ∈ infiniteSimplex) (hfin : secondLoadCl y ≠ ⊤) :
      FiniteSecondLoad y ∧ (secondLoadCl y).toReal = secondLoad y := by
    have hcl (k : ℕ) : clampUnit (y k) = y k :=
      clampUnit_of_mem (infiniteSimplex_subset_cube hy k (Set.mem_univ k))
    have hnn (k : ℕ) : 0 ≤ (k : ℝ) ^ 2 * y k := mul_nonneg (sq_nonneg _) (hy.1 k)
    have hsum : FiniteSecondLoad y := by
      refine summable_of_sum_range_le hnn (c := (secondLoadCl y).toReal) fun L => ?_
      have h1 : ENNReal.ofReal (∑ k ∈ Finset.range L, (k : ℝ) ^ 2 * y k) ≤ secondLoadCl y := by
        rw [ENNReal.ofReal_sum_of_nonneg fun k _ => hnn k]
        refine (ENNReal.sum_le_tsum (Finset.range L)).trans_eq ?_
        exact tsum_congr fun k => by simp only [hcl]
      exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp h1
    refine ⟨hsum, ?_⟩
    have hts : secondLoadCl y = ENNReal.ofReal (secondLoad y) := by
      rw [secondLoad, ENNReal.ofReal_tsum_of_nonneg hnn hsum]
      exact tsum_congr fun k => by simp only [hcl]
    rw [hts, ENNReal.toReal_ofReal (secondLoad_nonneg hy.1)]
  have hS2_int_t (u : ℝ) (hu : u ∈ Ioc (0 : ℝ) (T : ℝ)) :
      ∫⁻ w, secondLoadCl (w u.toNNReal) ∂P ≤ ENNReal.ofReal C2 := by
    have hcongr : (∫⁻ w, secondLoadCl (w u.toNNReal) ∂P) =
        ∫⁻ w, (∑' k : ℕ, ENNReal.ofReal ((k : ℝ) ^ 2 * w u.toNNReal k)) ∂P := by
      refine lintegral_congr_ae ?_
      filter_upwards [hP.mem_ae] with w hw
      exact tsum_congr fun k => by
        rw [clampUnit_of_mem (infiniteSimplex_subset_cube (hw u.toNNReal) k (Set.mem_univ k))]
    rw [hcongr]
    refine (hP.secondLoad_ennreal_bound u.toNNReal).trans (ENNReal.ofReal_le_ofReal ?_)
    have hu0 : 0 ≤ u := hu.1.le
    have h1 : 0 ≤ 2 * lam * meanLoad x + lam :=
      add_nonneg (mul_nonneg (mul_nonneg zero_le_two hlam) (meanLoad_nonneg hx.1)) hlam
    have huT : (u.toNNReal : ℝ) ≤ (T : ℝ) := by
      rw [Real.coe_toNNReal u hu0]; exact hu.2
    have hsq : (u.toNNReal : ℝ) ^ 2 ≤ (T : ℝ) ^ 2 :=
      pow_le_pow_left₀ u.toNNReal.coe_nonneg huT 2
    dsimp only [C2]
    nlinarith [sq_nonneg lam]
  have hcomp_m : Measurable fun p : E × ℝ => secondLoadCl (p.1 p.2.toNNReal) :=
    hS2_meas.comp measurable_eval_uncurry
  have hProd_lint : ∫⁻ p : E × ℝ, secondLoadCl (p.1 p.2.toNNReal) ∂μ ≤
      ENNReal.ofReal (C2 * (T : ℝ)) := by
    rw [lintegral_prod_symm _ hcomp_m.aemeasurable]
    calc ∫⁻ u in Ioc (0 : ℝ) (T : ℝ), ∫⁻ w, secondLoadCl (w u.toNNReal) ∂P
        ≤ ∫⁻ _u in Ioc (0 : ℝ) (T : ℝ), ENNReal.ofReal C2 :=
          setLIntegral_mono_ae measurable_const.aemeasurable
            (Eventually.of_forall fun u hu => hS2_int_t u hu)
      _ = ENNReal.ofReal C2 * volume (Ioc (0 : ℝ) (T : ℝ)) := by rw [setLIntegral_const]
      _ = ENNReal.ofReal (C2 * (T : ℝ)) := by
          rw [Real.volume_Ioc, sub_zero, ENNReal.ofReal_mul hC20]
  have hS2_prod_fin : ∀ᵐ p : E × ℝ ∂μ,
      FiniteSecondLoad (p.1 p.2.toNNReal) ∧
        (secondLoadCl (p.1 p.2.toNNReal)).toReal = secondLoad (p.1 p.2.toNNReal) := by
    have hlt : ∀ᵐ p : E × ℝ ∂μ, secondLoadCl (p.1 p.2.toNNReal) < ⊤ :=
      ae_lt_top hcomp_m (hProd_lint.trans_lt ENNReal.ofReal_lt_top).ne
    have hpm : ∀ᵐ p : E × ℝ ∂μ, ∀ u : ℝ≥0, p.1 u ∈ infiniteSimplex :=
      Measure.quasiMeasurePreserving_fst.ae hP.mem_ae
    filter_upwards [hpm, hlt] with p hp hfin
    exact hS2_eq _ (hp p.2.toNNReal) hfin.ne
  have hInt : Integrable (fun p : E × ℝ => secondLoad (p.1 p.2.toNNReal)) μ := by
    have hIntCl : Integrable (fun p : E × ℝ => (secondLoadCl (p.1 p.2.toNNReal)).toReal) μ := by
      refine ⟨hcomp_m.ennreal_toReal.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      calc ∫⁻ p, ‖(secondLoadCl (p.1 p.2.toNNReal)).toReal‖ₑ ∂μ
          ≤ ∫⁻ p, secondLoadCl (p.1 p.2.toNNReal) ∂μ := lintegral_mono fun p => by
            rw [Real.enorm_eq_ofReal ENNReal.toReal_nonneg]
            exact ENNReal.ofReal_toReal_le
        _ < ⊤ := hProd_lint.trans_lt ENNReal.ofReal_lt_top
    exact hIntCl.congr (hS2_prod_fin.mono fun _ hp => hp.2)
  have hLint : (∫⁻ w, (∫⁻ u in Ioc (0 : ℝ) (T : ℝ),
        ENNReal.ofReal (secondLoad (w u.toNNReal))) ∂P) ≤ ENNReal.ofReal (C2 * (T : ℝ)) := by
    have hlp := lintegral_prod (μ := P) (ν := volume.restrict (Ioc (0 : ℝ) (T : ℝ)))
      (fun p : E × ℝ => ENNReal.ofReal (secondLoad (p.1 p.2.toNNReal)))
      ((ENNReal.measurable_ofReal.comp
        (measurable_secondLoad.comp measurable_eval_uncurry)).aemeasurable)
    rw [← hlp]
    refine le_trans (lintegral_mono_ae ?_) hProd_lint
    filter_upwards [hS2_prod_fin] with p hp
    rw [← hp.2]
    exact ENNReal.ofReal_toReal_le
  exact ⟨hInt, hS2_prod_fin.mono fun _ hp => hp.1, hLint⟩

theorem apTruncatedDG_projTail_bound {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam)
    {x : ℕ → ℝ} (hx : x ∈ infiniteSimplex) (h2 : FiniteSecondLoad x) (T : ℝ≥0) :
    ∀ᵐ w ∂apNeutralLaw lam x, ∀ K : ℕ,
      0 < apTruncatedDG (K + 1) α lam T (projTailPath K w) ∧
        apTruncatedDG (K + 1) α lam T (projTailPath K w) ≤
          Real.exp (α / 2 * meanLoad x + α * lam / 2 * (T : ℝ)) := by
  have hLaw := apNeutralLaw_isAPInfiniteSimplexLaw hlam hx h2
  have h1x := h2.finiteFirstLoad hx
  filter_upwards [hLaw.start_ae, hLaw.mem_ae] with w hw0 hwmem K
  refine ⟨Real.exp_pos _, ?_⟩
  unfold apTruncatedDG
  refine Real.exp_le_exp.mpr ?_
  have hwK (u : ℝ≥0) : projTail K (w u) ∈ loadSimplex (K + 1) := projTail_mem_loadSimplex (hwmem u)
  have hMT : 0 ≤ meanLoadFin (K + 1) (projTail K (w T)) := meanLoadFin_nonneg (hwK T)
  have hM0 : meanLoadFin (K + 1) (projTail K (w 0)) ≤ meanLoad x := by
    rw [hw0]
    exact (meanLoadFin_projTail_bounds hx h1x K).2
  have h1 : -(α / 2) * (meanLoadFin (K + 1) (projTail K (w T)) -
      meanLoadFin (K + 1) (projTail K (w 0))) ≤ α / 2 * meanLoad x := by
    nlinarith
  have hJ1 : (∫ u in (0 : ℝ)..(T : ℝ), (1 - projTail K (w u.toNNReal) (Fin.last (K + 1)))) ≤
      (T : ℝ) := by
    calc (∫ u in (0 : ℝ)..(T : ℝ), (1 - projTail K (w u.toNNReal) (Fin.last (K + 1))))
        ≤ ∫ _u in (0 : ℝ)..(T : ℝ), (1 : ℝ) := by
          refine intervalIntegral.integral_mono_on T.coe_nonneg
            ((continuous_const.sub ((continuous_apply (Fin.last (K + 1))).comp
              ((projTailPath K w).continuous.comp continuous_real_toNNReal))).intervalIntegrable
              _ _)
            intervalIntegrable_const fun u _ => by
              linarith [(hwK u.toNNReal).1 (Fin.last (K + 1))]
      _ = (T : ℝ) := by simp
  have h2' : (α * lam / 2) *
      (∫ u in (0 : ℝ)..(T : ℝ), (1 - projTail K (w u.toNNReal) (Fin.last (K + 1)))) ≤
      α * lam / 2 * (T : ℝ) :=
    mul_le_mul_of_nonneg_left hJ1 (by positivity)
  have hJ2 : 0 ≤ ∫ u in (0 : ℝ)..(T : ℝ), loadVarianceFin (K + 1) (projTail K (w u.toNNReal)) :=
    intervalIntegral.integral_nonneg T.coe_nonneg fun u _ => loadVarianceFin_nonneg (hwK _)
  have h3 : 0 ≤ (α ^ 2 / 4) *
      (∫ u in (0 : ℝ)..(T : ℝ), loadVarianceFin (K + 1) (projTail K (w u.toNNReal))) :=
    mul_nonneg (by positivity) hJ2
  simp only [projTailPath, ContinuousMap.coe_mk]
  linarith

private theorem apInfDG_bound_ae {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam)
    {x : ℕ → ℝ} (hx : x ∈ infiniteSimplex) (h2 : FiniteSecondLoad x) (T : ℝ≥0) :
    ∀ᵐ w ∂apNeutralLaw lam x,
      apInfDG α lam T w ≤ Real.exp (α / 2 * meanLoad x + α * lam / 2 * (T : ℝ)) := by
  have hLaw := apNeutralLaw_isAPInfiniteSimplexLaw hlam hx h2
  filter_upwards [hLaw.start_ae, hLaw.mem_ae] with w hw0 hwmem
  unfold apInfDG
  refine Real.exp_le_exp.mpr ?_
  have hMT : 0 ≤ meanLoad (w T) := meanLoad_nonneg (hwmem T).1
  have hM0 : meanLoad (w 0) = meanLoad x := by rw [hw0]
  have hJ : 0 ≤ ∫ u in (0 : ℝ)..(T : ℝ), loadVariance (w u.toNNReal) :=
    intervalIntegral.integral_nonneg T.coe_nonneg fun u _ => loadVariance_nonneg (hwmem _).1
  have h3 : 0 ≤ (α ^ 2 / 4) * (∫ u in (0 : ℝ)..(T : ℝ), loadVariance (w u.toNNReal)) :=
    mul_nonneg (by positivity) hJ
  nlinarith

theorem apTruncatedDG_projTail_tendsto_ae {α lam : ℝ} (_hα : 0 ≤ α) (hlam : 0 ≤ lam)
    {x : ℕ → ℝ} (hx : x ∈ infiniteSimplex) (h2 : FiniteSecondLoad x) (T : ℝ≥0) :
    ∀ᵐ w ∂apNeutralLaw lam x,
      Tendsto (fun K : ℕ => apTruncatedDG (K + 1) α lam T (projTailPath K w))
        atTop (𝓝 (apInfDG α lam T w)) := by
  have hLaw := apNeutralLaw_isAPInfiniteSimplexLaw hlam hx h2
  let _ := hLaw.isProbabilityMeasure
  obtain ⟨hS2_int, hS2_fin, _⟩ := ae_secondLoad_prod hlam hx h2 hLaw T
  have hSlice : ∀ᵐ w ∂apNeutralLaw lam x,
      Integrable (fun u : ℝ => secondLoad (w u.toNNReal)) (volume.restrict (Ioc (0 : ℝ) (T : ℝ))) ∧
        (∀ᵐ u ∂volume.restrict (Ioc (0 : ℝ) (T : ℝ)), FiniteSecondLoad (w u.toNNReal)) :=
    hS2_int.prod_right_ae.and (Measure.ae_ae_of_ae_prod hS2_fin)
  filter_upwards [hLaw.start_ae, hLaw.mem_ae, hLaw.finiteSecondLoad_ae T, hSlice]
    with w hw0 hwmem h2T ⟨hwi, hwfin⟩
  have h1T : FiniteFirstLoad (w T) := h2T.finiteFirstLoad (hwmem T)
  have h10 : FiniteFirstLoad (w 0) := by rw [hw0]; exact h2.finiteFirstLoad hx
  have hMT := tendsto_meanLoadFin_projTail (hwmem T) h1T
  have hM0 := tendsto_meanLoadFin_projTail (hwmem 0) h10
  have hJ1 : Tendsto (fun K : ℕ =>
      ∫ u in (0 : ℝ)..(T : ℝ), (1 - projTail K (w u.toNNReal) (Fin.last (K + 1))))
      atTop (𝓝 (T : ℝ)) := by
    have hT_eq : (T : ℝ) = ∫ _u in Ioc (0 : ℝ) (T : ℝ), (1 : ℝ) := by
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal T.coe_nonneg]
    simp_rw [intervalIntegral.integral_of_le T.coe_nonneg]
    conv_rhs => rw [hT_eq]
    refine tendsto_integral_of_dominated_convergence (μ := volume.restrict (Ioc (0 : ℝ) (T : ℝ)))
      (F := fun K (u : ℝ) => 1 - projTail K (w u.toNNReal) (Fin.last (K + 1)))
      (f := fun _ : ℝ => (1 : ℝ)) (fun _ : ℝ => (1 : ℝ)) ?_
      (integrable_const (1 : ℝ)) ?_ ?_
    · intro K
      exact (continuous_const.sub ((continuous_apply (Fin.last (K + 1))).comp
        ((projTailPath K w).continuous.comp continuous_real_toNNReal))).aestronglyMeasurable
    · intro K
      filter_upwards with u
      have hmemK := projTail_mem_loadSimplex (K := K) (hwmem u.toNNReal)
      have h0 : 0 ≤ projTail K (w u.toNNReal) (Fin.last (K + 1)) := hmemK.1 _
      have h1 : projTail K (w u.toNNReal) (Fin.last (K + 1)) ≤ 1 :=
        (loadSimplex_subset_cube (K + 1) hmemK _ (Set.mem_univ _)).2
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      linarith
    · filter_upwards with u
      have hsimp : (fun K : ℕ => 1 - projTail K (w u.toNNReal) (Fin.last (K + 1))) =
          fun K => ∑ j ∈ Finset.range (K + 1), w u.toNNReal j := by
        funext K
        simp only [projTail, Fin.val_last, lt_self_iff_false, ↓reduceIte, sub_sub_cancel]
      rw [hsimp]
      exact (hwmem u.toNNReal).2.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hJ2 : Tendsto (fun K : ℕ =>
      ∫ u in (0 : ℝ)..(T : ℝ), loadVarianceFin (K + 1) (projTail K (w u.toNNReal)))
      atTop (𝓝 (∫ u in (0 : ℝ)..(T : ℝ), loadVariance (w u.toNNReal))) := by
    simp_rw [intervalIntegral.integral_of_le T.coe_nonneg]
    refine tendsto_integral_of_dominated_convergence
      (fun u => secondLoad (w u.toNNReal)) ?_ hwi ?_ ?_
    · intro K
      exact ((continuous_loadVarianceFin (K + 1)).comp
        ((projTailPath K w).continuous.comp continuous_real_toNNReal)).aestronglyMeasurable
    · intro K
      filter_upwards [hwfin] with u h2u
      have hmemK := projTail_mem_loadSimplex (K := K) (hwmem u.toNNReal)
      rw [Real.norm_eq_abs, abs_of_nonneg (loadVarianceFin_nonneg hmemK)]
      exact loadVarianceFin_projTail_le_secondLoad (hwmem u.toNNReal) h2u K
    · filter_upwards [hwfin] with u h2u
      exact tendsto_loadVarianceFin_projTail (hwmem u.toNNReal) h2u
  unfold apTruncatedDG apInfDG
  exact Real.continuous_exp.continuousAt.tendsto.comp
    ((((hMT.sub hM0).const_mul (-(α / 2))).add (hJ1.const_mul (α * lam / 2))).sub
      (hJ2.const_mul (α ^ 2 / 4)))

private theorem apTruncatedDG_projTail_integral_eq_one {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam)
    {x : ℕ → ℝ} (hx : x ∈ infiniteSimplex) (h2 : FiniteSecondLoad x) (T : ℝ≥0) (K : ℕ) :
    (∫ w, apTruncatedDG (K + 1) α lam T (projTailPath K w) ∂apNeutralLaw lam x) = 1 := by
  have hLaw := apNeutralLaw_isAPInfiniteSimplexLaw hlam hx h2
  let _ := hLaw.isProbabilityMeasure
  have hP0 := apNeutralLaw_map_projTail hlam hx h2 K
  obtain ⟨Pα, hPα⟩ := apTruncatedDiffusionLaw_exists hα hlam (projTail_mem_loadSimplex hx)
  let _ := hPα.isProbabilityMeasure
  have hmap := apTruncated_dawsonGirsanov_map hα hlam (projTail_mem_loadSimplex hx) hP0 hPα T
  have huniv := congrArg (fun M : Measure _ => M Set.univ) hmap
  rw [Measure.map_apply (continuous_clampTruncPath (K + 1) T).measurable MeasurableSet.univ,
    Measure.map_apply (continuous_clampTruncPath (K + 1) T).measurable MeasurableSet.univ,
    Set.preimage_univ, measure_univ, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at huniv
  have hlint : (∫⁻ w, ENNReal.ofReal (apTruncatedDG (K + 1) α lam T (projTailPath K w))
      ∂apNeutralLaw lam x) = 1 := by
    have hmapL := lintegral_map (μ := apNeutralLaw lam x)
      (f := fun v => ENNReal.ofReal (apTruncatedDG (K + 1) α lam T v))
      (g := projTailPath K)
      (ENNReal.measurable_ofReal.comp
        (continuous_apTruncatedDG_local (K + 1) α lam T).measurable)
      (continuous_projTailPath K).measurable
    rw [← hmapL]
    exact huniv.symm
  have hInt : Integrable (fun w => apTruncatedDG (K + 1) α lam T (projTailPath K w))
      (apNeutralLaw lam x) := by
    refine Integrable.of_bound
      ((continuous_apTruncatedDG_local (K + 1) α lam T).comp
        (continuous_projTailPath K)).aestronglyMeasurable
      (Real.exp (α / 2 * meanLoad x + α * lam / 2 * (T : ℝ))) ?_
    filter_upwards [apTruncatedDG_projTail_bound hα hlam hx h2 T] with w hw
    rw [Real.norm_eq_abs, abs_of_pos (hw K).1]
    exact (hw K).2
  have hof := ofReal_integral_eq_lintegral_ofReal hInt
    (Eventually.of_forall fun w => (Real.exp_pos _).le)
  rw [hlint, ← ENNReal.ofReal_one] at hof
  have hnn : 0 ≤ ∫ w, apTruncatedDG (K + 1) α lam T (projTailPath K w) ∂apNeutralLaw lam x :=
    integral_nonneg fun w => (Real.exp_pos _).le
  exact (ENNReal.ofReal_eq_ofReal_iff hnn zero_le_one).mp hof

theorem apInfDG_tilt_isProbabilityMeasure {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam)
    {x : ℕ → ℝ} (hx : x ∈ infiniteSimplex) (h2 : FiniteSecondLoad x) (T : ℝ≥0) :
    IsProbabilityMeasure
      ((apNeutralLaw lam x).withDensity (fun w => ENNReal.ofReal (apInfDG α lam T w))) := by
  have hLaw := apNeutralLaw_isAPInfiniteSimplexLaw hlam hx h2
  let _ := hLaw.isProbabilityMeasure
  let B : ℝ := Real.exp (α / 2 * meanLoad x + α * lam / 2 * (T : ℝ))
  have hlim : Tendsto
      (fun K : ℕ => ∫ w, apTruncatedDG (K + 1) α lam T (projTailPath K w) ∂apNeutralLaw lam x)
      atTop (𝓝 (∫ w, apInfDG α lam T w ∂apNeutralLaw lam x)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => B) ?_ (integrable_const B) ?_ ?_
    · intro K
      exact ((continuous_apTruncatedDG_local (K + 1) α lam T).comp
        (continuous_projTailPath K)).aestronglyMeasurable
    · intro K
      filter_upwards [apTruncatedDG_projTail_bound hα hlam hx h2 T] with w hw
      rw [Real.norm_eq_abs, abs_of_pos (hw K).1]
      exact (hw K).2
    · exact apTruncatedDG_projTail_tendsto_ae hα hlam hx h2 T
  have hmean : (∫ w, apInfDG α lam T w ∂apNeutralLaw lam x) = 1 := by
    have hconst : Tendsto
        (fun K : ℕ => ∫ w, apTruncatedDG (K + 1) α lam T (projTailPath K w) ∂apNeutralLaw lam x)
        atTop (𝓝 1) := by
      simp_rw [apTruncatedDG_projTail_integral_eq_one hα hlam hx h2 T]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique hlim hconst
  have hInt : Integrable (apInfDG α lam T) (apNeutralLaw lam x) := by
    refine Integrable.of_bound (measurable_apInfDG α lam T).aestronglyMeasurable B ?_
    filter_upwards [apInfDG_bound_ae hα hlam hx h2 T] with w hw
    rw [Real.norm_eq_abs, abs_of_pos (apInfDG_pos α lam T w)]
    exact hw
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun w => (apInfDG_pos α lam T w).le),
    hmean, ENNReal.ofReal_one]

private def dropTail (M K : ℕ) (hMK : M ≤ K) (y : Fin (K + 2) → ℝ) : Fin (M + 2) → ℝ :=
  fun k => if h : k.val < M + 1 then y ⟨k.val, by omega⟩
    else 1 - ∑ j : Fin (M + 1), y ⟨j.val, by omega⟩

private theorem continuous_dropTail (M K : ℕ) (hMK : M ≤ K) : Continuous (dropTail M K hMK) := by
  refine continuous_pi fun k => ?_
  dsimp only [dropTail]
  split_ifs
  · exact continuous_apply _
  · exact continuous_const.sub (continuous_finsetSum _ fun j _ => continuous_apply _)

private def dropTailPath (M K : ℕ) (hMK : M ≤ K)
    (v : C(ℝ≥0, Fin (K + 2) → ℝ)) : C(ℝ≥0, Fin (M + 2) → ℝ) where
  toFun t := dropTail M K hMK (v t)
  continuous_toFun := (continuous_dropTail M K hMK).comp v.continuous

private theorem continuous_dropTailPath (M K : ℕ) (hMK : M ≤ K) :
    Continuous (dropTailPath M K hMK) :=
  (ContinuousMap.mk (dropTail M K hMK) (continuous_dropTail M K hMK)).continuous_postcomp

private theorem dropTail_projTail (M K : ℕ) (hMK : M ≤ K) (y : ℕ → ℝ) :
    dropTail M K hMK (projTail K y) = projTail M y := by
  funext k
  dsimp only [dropTail, projTail]
  by_cases h1 : k.val < M + 1
  · have h2 : k.val < K + 1 := by omega
    simp only [h1, h2, ↓reduceDIte, ↓reduceIte]
  · simp only [h1, ↓reduceDIte, ↓reduceIte]
    congr 1
    conv_rhs => rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : j.val < K + 1 := by omega
    simp only [hj, ↓reduceIte]

private theorem dropTailPath_clampTrunc_projTail (M K : ℕ) (hMK : M ≤ K) (s : ℝ≥0)
    (w : C(ℝ≥0, ℕ → ℝ)) :
    dropTailPath M K hMK (clampTruncPath (K + 1) s (projTailPath K w)) =
      projTailPath M (clampInfPath s w) := by
  ext t k
  exact congrFun (dropTail_projTail M K hMK (w (min t s))) k

theorem apInfDG_tilt_projective {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam)
    {x : ℕ → ℝ} (hx : x ∈ infiniteSimplex) (h2 : FiniteSecondLoad x)
    {s t : ℝ≥0} (hst : s ≤ t) :
    ((apNeutralLaw lam x).withDensity (fun w => ENNReal.ofReal (apInfDG α lam t w))).map
        (clampInfPath s) =
      ((apNeutralLaw lam x).withDensity (fun w => ENNReal.ofReal (apInfDG α lam s w))).map
        (clampInfPath s) := by
  have hLaw := apNeutralLaw_isAPInfiniteSimplexLaw hlam hx h2
  let _ := hLaw.isProbabilityMeasure
  let ν (u : ℝ≥0) := (apNeutralLaw lam x).withDensity (fun w => ENNReal.ofReal (apInfDG α lam u w))
  have _ : IsProbabilityMeasure (ν t) := apInfDG_tilt_isProbabilityMeasure hα hlam hx h2 t
  have _ : IsProbabilityMeasure (ν s) := apInfDG_tilt_isProbabilityMeasure hα hlam hx h2 s
  have hcs := continuous_clampInfPath s
  have _ : IsProbabilityMeasure ((ν t).map (clampInfPath s)) :=
    (Measure.isProbabilityMeasure_map_iff hcs.measurable.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure ((ν s).map (clampInfPath s)) :=
    (Measure.isProbabilityMeasure_map_iff hcs.measurable.aemeasurable).mpr inferInstance
  refine eq_of_map_projTailPath_eq fun M => ?_
  let μ₁ : ProbabilityMeasure C(ℝ≥0, Fin (M + 2) → ℝ) :=
    ⟨((ν t).map (clampInfPath s)).map (projTailPath M),
      (Measure.isProbabilityMeasure_map_iff
        (continuous_projTailPath M).measurable.aemeasurable).mpr inferInstance⟩
  let μ₂ : ProbabilityMeasure C(ℝ≥0, Fin (M + 2) → ℝ) :=
    ⟨((ν s).map (clampInfPath s)).map (projTailPath M),
      (Measure.isProbabilityMeasure_map_iff
        (continuous_projTailPath M).measurable.aemeasurable).mpr inferInstance⟩
  suffices hprob : μ₁ = μ₂ from congrArg ProbabilityMeasure.toMeasure hprob
  have hint_eq : ∀ Φ : C(ℝ≥0, Fin (M + 2) → ℝ) →ᵇ ℝ,
      (∫ v, Φ v ∂(μ₁ : Measure _)) = ∫ v, Φ v ∂(μ₂ : Measure _) := by
    intro Φ
    have hEval (u : ℝ≥0) :
        (∫ v, Φ v ∂(((ν u).map (clampInfPath s)).map (projTailPath M))) =
          ∫ w, Φ (projTailPath M (clampInfPath s w)) * apInfDG α lam u w
            ∂apNeutralLaw lam x := by
      have hcomp := (continuous_projTailPath M).comp hcs
      rw [Measure.map_map (continuous_projTailPath M).measurable hcs.measurable,
        integral_map hcomp.measurable.aemeasurable Φ.continuous.aestronglyMeasurable]
      change (∫ w, Φ (projTailPath M (clampInfPath s w)) ∂(apNeutralLaw lam x).withDensity _) = _
      rw [integral_withDensity_eq_integral_toReal_smul
        (measurable_apInfDG α lam u).ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun w => ?_)
      simp only [smul_eq_mul, ENNReal.toReal_ofReal (apInfDG_pos α lam u w).le, mul_comm]
    change (∫ v, Φ v ∂(((ν t).map (clampInfPath s)).map (projTailPath M))) =
      ∫ v, Φ v ∂(((ν s).map (clampInfPath s)).map (projTailPath M))
    rw [hEval t, hEval s]
    have hTruncEq (K : ℕ) (hMK : M ≤ K) :
        (∫ w, Φ (projTailPath M (clampInfPath s w)) *
            apTruncatedDG (K + 1) α lam t (projTailPath K w) ∂apNeutralLaw lam x) =
          ∫ w, Φ (projTailPath M (clampInfPath s w)) *
            apTruncatedDG (K + 1) α lam s (projTailPath K w) ∂apNeutralLaw lam x := by
      have hP0 := apNeutralLaw_map_projTail hlam hx h2 K
      obtain ⟨Pα, hPα⟩ := apTruncatedDiffusionLaw_exists hα hlam (projTail_mem_loadSimplex hx)
      have hmap_t := apTruncated_dawsonGirsanov_map hα hlam (projTail_mem_loadSimplex hx) hP0 hPα t
      have hmap_s := apTruncated_dawsonGirsanov_map hα hlam (projTail_mem_loadSimplex hx) hP0 hPα s
      have hproj : (((apNeutralLaw lam x).map (projTailPath K)).withDensity
            (fun v => ENNReal.ofReal (apTruncatedDG (K + 1) α lam t v))).map
            (clampTruncPath (K + 1) s) =
          (((apNeutralLaw lam x).map (projTailPath K)).withDensity
            (fun v => ENNReal.ofReal (apTruncatedDG (K + 1) α lam s v))).map
            (clampTruncPath (K + 1) s) := by
        have hcomp_cl : clampTruncPath (K + 1) s ∘ clampTruncPath (K + 1) t =
            clampTruncPath (K + 1) s := funext fun v => clampTruncPath_of_le (K + 1) hst v
        calc (((apNeutralLaw lam x).map (projTailPath K)).withDensity
              (fun v => ENNReal.ofReal (apTruncatedDG (K + 1) α lam t v))).map
              (clampTruncPath (K + 1) s)
            = ((((apNeutralLaw lam x).map (projTailPath K)).withDensity
                (fun v => ENNReal.ofReal (apTruncatedDG (K + 1) α lam t v))).map
                (clampTruncPath (K + 1) t)).map (clampTruncPath (K + 1) s) := by
              rw [Measure.map_map (continuous_clampTruncPath (K + 1) s).measurable
                (continuous_clampTruncPath (K + 1) t).measurable, hcomp_cl]
          _ = (Pα.map (clampTruncPath (K + 1) t)).map (clampTruncPath (K + 1) s) := by
              rw [← hmap_t]
          _ = Pα.map (clampTruncPath (K + 1) s) := by
              rw [Measure.map_map (continuous_clampTruncPath (K + 1) s).measurable
                (continuous_clampTruncPath (K + 1) t).measurable, hcomp_cl]
          _ = _ := hmap_s
      let Ψ : C(ℝ≥0, Fin (K + 2) → ℝ) →ᵇ ℝ :=
        Φ.compContinuous ⟨dropTailPath M K hMK, continuous_dropTailPath M K hMK⟩
      have hSide (u : ℝ≥0) :
          (∫ w, Φ (projTailPath M (clampInfPath s w)) *
              apTruncatedDG (K + 1) α lam u (projTailPath K w) ∂apNeutralLaw lam x) =
            ∫ v, Ψ v ∂((((apNeutralLaw lam x).map (projTailPath K)).withDensity
              (fun v => ENNReal.ofReal (apTruncatedDG (K + 1) α lam u v))).map
              (clampTruncPath (K + 1) s)) := by
        rw [integral_map (continuous_clampTruncPath (K + 1) s).measurable.aemeasurable
          Ψ.continuous.aestronglyMeasurable,
          integral_withDensity_eq_integral_toReal_smul
            (continuous_apTruncatedDG_local (K + 1) α lam u).measurable.ennreal_ofReal
            (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
        have hfun : (fun v : C(ℝ≥0, Fin (K + 2) → ℝ) =>
            (ENNReal.ofReal (apTruncatedDG (K + 1) α lam u v)).toReal •
              Ψ (clampTruncPath (K + 1) s v)) =
            fun v => Ψ (clampTruncPath (K + 1) s v) * apTruncatedDG (K + 1) α lam u v := by
          funext v
          have hpos : 0 ≤ apTruncatedDG (K + 1) α lam u v := (Real.exp_pos _).le
          rw [smul_eq_mul, ENNReal.toReal_ofReal hpos, mul_comm]
        rw [hfun]
        have hcont' : Continuous fun v : C(ℝ≥0, Fin (K + 2) → ℝ) =>
            Ψ (clampTruncPath (K + 1) s v) * apTruncatedDG (K + 1) α lam u v :=
          (Ψ.continuous.comp (continuous_clampTruncPath (K + 1) s)).mul
            (continuous_apTruncatedDG_local (K + 1) α lam u)
        rw [integral_map (continuous_projTailPath K).measurable.aemeasurable
          hcont'.aestronglyMeasurable]
        refine integral_congr_ae (ae_of_all _ fun w => ?_)
        change _ = Φ (dropTailPath M K hMK (clampTruncPath (K + 1) s (projTailPath K w))) * _
        rw [dropTailPath_clampTrunc_projTail M K hMK s w]
      rw [hSide t, hSide s, hproj]
    have hLim (u : ℝ≥0) :
        Tendsto (fun K : ℕ => ∫ w, Φ (projTailPath M (clampInfPath s w)) *
            apTruncatedDG (K + 1) α lam u (projTailPath K w) ∂apNeutralLaw lam x)
          atTop (𝓝 (∫ w, Φ (projTailPath M (clampInfPath s w)) *
            apInfDG α lam u w ∂apNeutralLaw lam x)) := by
      let B : ℝ := ‖Φ‖ * Real.exp (α / 2 * meanLoad x + α * lam / 2 * (u : ℝ))
      refine tendsto_integral_of_dominated_convergence (fun _ => B) ?_ (integrable_const B) ?_ ?_
      · intro K
        exact ((Φ.continuous.comp ((continuous_projTailPath M).comp hcs)).mul
          ((continuous_apTruncatedDG_local (K + 1) α lam u).comp
            (continuous_projTailPath K))).aestronglyMeasurable
      · intro K
        filter_upwards [apTruncatedDG_projTail_bound hα hlam hx h2 u] with w hw
        rw [norm_mul, Real.norm_eq_abs (apTruncatedDG _ _ _ _ _), abs_of_pos (hw K).1]
        exact mul_le_mul (Φ.norm_coe_le_norm _) (hw K).2 (hw K).1.le (norm_nonneg _)
      · filter_upwards [apTruncatedDG_projTail_tendsto_ae hα hlam hx h2 u] with w hw
        exact tendsto_const_nhds.mul hw
    have hev : (fun K : ℕ => ∫ w, Φ (projTailPath M (clampInfPath s w)) *
          apTruncatedDG (K + 1) α lam t (projTailPath K w) ∂apNeutralLaw lam x) =ᶠ[atTop]
        fun K : ℕ => ∫ w, Φ (projTailPath M (clampInfPath s w)) *
          apTruncatedDG (K + 1) α lam s (projTailPath K w) ∂apNeutralLaw lam x := by
      filter_upwards [eventually_ge_atTop M] with K hMK
      exact hTruncEq K hMK
    exact tendsto_nhds_unique (hLim t) ((hLim s).congr' hev.symm)
  have h1 : Tendsto (fun _ : ℕ => μ₁) atTop (𝓝 μ₁) := tendsto_const_nhds
  have h2' : Tendsto (fun _ : ℕ => μ₁) atTop (𝓝 μ₂) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun Φ => by
      simp_rw [hint_eq Φ]; exact tendsto_const_nhds
  exact tendsto_nhds_unique h1 h2'

end InfiniteDawsonGirsanov

section InfiniteLawConstruction

private theorem apInfDG_tilt_isTight {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam)
    {x : ℕ → ℝ} (hx : x ∈ infiniteSimplex) (h2 : FiniteSecondLoad x) :
    let ν : ℕ → ProbabilityMeasure C(ℝ≥0, ℕ → ℝ) := fun n =>
      ⟨(apNeutralLaw lam x).withDensity (fun w => ENNReal.ofReal (apInfDG α lam (n : ℝ≥0) w)),
        apInfDG_tilt_isProbabilityMeasure hα hlam hx h2 (n : ℝ≥0)⟩
    IsTightMeasureSet
      {((μ : ProbabilityMeasure C(ℝ≥0, ℕ → ℝ)) : Measure C(ℝ≥0, ℕ → ℝ)) | μ ∈ range ν} := by
  classical
  intro ν
  have hLaw := apNeutralLaw_isAPInfiniteSimplexLaw hlam hx h2
  let P0 := apNeutralLaw lam x
  let _ := hLaw.isProbabilityMeasure
  let E := C(ℝ≥0, ℕ → ℝ)
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  let η : ℝ≥0∞ := min 1 ε
  have hη_pos : 0 < η := lt_min zero_lt_one hε
  have hη_le : η ≤ ε := min_le_right _ _
  have hη_ne_top : η ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _)
  let Cbd (j : ℕ) : ℝ := Real.exp (α / 2 * meanLoad x + α * lam / 2 * ((j : ℝ) + 1))
  have hCbd_pos (j : ℕ) : 0 < Cbd j := Real.exp_pos _
  let A (k j : ℕ) (d : ℝ) : Set E := {w | ¬ ModulusAt j d (fun t => w t k)}
  have hAm (k j : ℕ) (d : ℝ) : MeasurableSet (A k j d) := by
    have hcl : IsClosed {w : E | ModulusAt j d (fun t => w t k)} := by
      simp only [ModulusAt, Set.ofPred_forall]
      exact isClosed_iInter fun s => isClosed_iInter fun t => isClosed_iInter fun _ =>
        isClosed_iInter fun _ => isClosed_iInter fun _ =>
          isClosed_le (((continuous_apply k).comp (continuous_eval_const s)).dist
            ((continuous_apply k).comp (continuous_eval_const t))) continuous_const
    exact hcl.measurableSet.compl
  have hAclamp (k j : ℕ) (d : ℝ) (w : E) :
      w ∈ A k j d ↔ clampInfPath ((j + 1 : ℕ) : ℝ≥0) w ∈ A k j d := by
    change (¬ ModulusAt j d (fun t => w t k)) ↔
      (¬ ModulusAt j d (fun t => clampInfPath ((j + 1 : ℕ) : ℝ≥0) w t k))
    rw [not_iff_not]
    unfold ModulusAt
    refine forall_congr' fun s => forall_congr' fun t => forall_congr' fun hs =>
      forall_congr' fun ht => forall_congr' fun _ => ?_
    have hs' : s ≤ ((j + 1 : ℕ) : ℝ≥0) := by
      rw [← NNReal.coe_le_coe]; push_cast; exact hs
    have ht' : t ≤ ((j + 1 : ℕ) : ℝ≥0) := by
      rw [← NNReal.coe_le_coe]; push_cast; exact ht
    simp only [clampInfPath_apply, min_eq_left hs', min_eq_left ht']
  have hν_le (k j : ℕ) (d : ℝ) (n : ℕ) :
      (ν n : Measure E) (A k j d) ≤ ENNReal.ofReal (Cbd j) * P0 (A k j d) := by
    have hle_of_le : ∀ m : ℕ, m ≤ j + 1 →
        (ν m : Measure E) (A k j d) ≤ ENNReal.ofReal (Cbd j) * P0 (A k j d) := by
      intro m hm
      change (P0.withDensity (fun w => ENNReal.ofReal (apInfDG α lam (m : ℝ≥0) w)))
        (A k j d) ≤ _
      rw [withDensity_apply _ (hAm k j d)]
      calc (∫⁻ w in A k j d, ENNReal.ofReal (apInfDG α lam (m : ℝ≥0) w) ∂P0)
          ≤ ∫⁻ _w in A k j d, ENNReal.ofReal (Cbd j) ∂P0 := by
            refine setLIntegral_mono_ae measurable_const.aemeasurable ?_
            filter_upwards [apInfDG_bound_ae hα hlam hx h2 (m : ℝ≥0)] with w hw _
            refine ENNReal.ofReal_le_ofReal (hw.trans (Real.exp_le_exp.mpr ?_))
            have hm' : ((m : ℝ≥0) : ℝ) ≤ (j : ℝ) + 1 := by exact_mod_cast hm
            have hmul := mul_le_mul_of_nonneg_left hm' (show 0 ≤ α * lam / 2 by positivity)
            linarith
        _ = ENNReal.ofReal (Cbd j) * P0 (A k j d) := by rw [setLIntegral_const]
    rcases le_total n (j + 1) with hn | hn
    · exact hle_of_le n hn
    · have hpre : clampInfPath ((j + 1 : ℕ) : ℝ≥0) ⁻¹' A k j d = A k j d := by
        ext w; exact (hAclamp k j d w).symm
      have hSc := (continuous_clampInfPath ((j + 1 : ℕ) : ℝ≥0)).measurable
      have hproj := apInfDG_tilt_projective (α := α) hα hlam hx h2
        (s := ((j + 1 : ℕ) : ℝ≥0)) (t := (n : ℝ≥0)) (by exact_mod_cast hn)
      have heq : (ν n : Measure E) (A k j d) = (ν (j + 1) : Measure E) (A k j d) := by
        calc (ν n : Measure E) (A k j d)
            = (ν n : Measure E) (clampInfPath ((j + 1 : ℕ) : ℝ≥0) ⁻¹' A k j d) := by rw [hpre]
          _ = ((ν n : Measure E).map (clampInfPath ((j + 1 : ℕ) : ℝ≥0))) (A k j d) :=
              (Measure.map_apply hSc (hAm k j d)).symm
          _ = ((ν (j + 1) : Measure E).map (clampInfPath ((j + 1 : ℕ) : ℝ≥0))) (A k j d) :=
              congrArg (fun M : Measure E => M (A k j d)) hproj
          _ = (ν (j + 1) : Measure E) (clampInfPath ((j + 1 : ℕ) : ℝ≥0) ⁻¹' A k j d) :=
              Measure.map_apply hSc (hAm k j d)
          _ = (ν (j + 1) : Measure E) (A k j d) := by rw [hpre]
      rw [heq]
      exact hle_of_le (j + 1) le_rfl
  have hP0_tendsto (k j : ℕ) :
      Tendsto (fun m : ℕ => P0 (A k j (1 / ((m : ℝ) + 1)))) atTop (𝓝 0) := by
    have hempty : (⋂ m : ℕ, A k j (1 / ((m : ℝ) + 1))) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro w hw
      rw [mem_iInter] at hw
      have hcomp : IsCompact (Icc (0 : ℝ≥0) ((j + 1 : ℕ) : ℝ≥0)) := isCompact_Icc
      have huc := hcomp.uniformContinuousOn_of_continuous
        (((continuous_apply k).comp w.continuous).continuousOn)
      rw [Metric.uniformContinuousOn_iff] at huc
      obtain ⟨δ, hδ, hδu⟩ := huc (1 / ((j : ℝ) + 1)) (by positivity)
      obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ)
      have hdm : 1 / ((m : ℝ) + 1) < δ := by
        rw [div_lt_iff₀ (by positivity)]
        have h1 : 1 < δ * (m : ℝ) := by
          have := (div_lt_iff₀ hδ).mp hm
          linarith
        nlinarith
      have hmod : ModulusAt j (1 / ((m : ℝ) + 1)) (fun t => w t k) := by
        intro s t hs ht hst
        have hsI : s ∈ Icc (0 : ℝ≥0) ((j + 1 : ℕ) : ℝ≥0) :=
          ⟨zero_le, by rw [← NNReal.coe_le_coe]; push_cast; exact hs⟩
        have htI : t ∈ Icc (0 : ℝ≥0) ((j + 1 : ℕ) : ℝ≥0) :=
          ⟨zero_le, by rw [← NNReal.coe_le_coe]; push_cast; exact ht⟩
        exact (hδu s hsI t htI (hst.trans_lt hdm)).le
      exact hw m hmod
    have hanti : Antitone (fun m : ℕ => A k j (1 / ((m : ℝ) + 1))) := by
      intro m1 m2 hm w hw hmod
      have hd : 1 / ((m2 : ℝ) + 1) ≤ 1 / ((m1 : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
      exact hw (hmod.mono hd)
    have hlim := tendsto_measure_iInter_atTop
      (s := fun m : ℕ => A k j (1 / ((m : ℝ) + 1)))
      (fun m => (hAm k j (1 / ((m : ℝ) + 1))).nullMeasurableSet) hanti
      ⟨0, measure_ne_top P0 _⟩
    rwa [hempty, measure_empty] at hlim
  let ρ (k j : ℕ) : ℝ≥0∞ := η * ((2 : ℝ≥0∞)⁻¹) ^ (k + 1) * ((2 : ℝ≥0∞)⁻¹) ^ (j + 1)
  have hchoose (k j : ℕ) : ∃ d > 0, ENNReal.ofReal (Cbd j) * P0 (A k j d) ≤ ρ k j := by
    have hρ_pos : 0 < ρ k j / ENNReal.ofReal (Cbd j) := by
      refine ENNReal.div_pos ?_ ENNReal.ofReal_ne_top
      dsimp only [ρ]
      exact mul_ne_zero (mul_ne_zero hη_pos.ne' (pow_ne_zero _ (by simp)))
        (pow_ne_zero _ (by simp))
    obtain ⟨m, hm⟩ := ((hP0_tendsto k j).eventually (gt_mem_nhds hρ_pos)).exists
    refine ⟨1 / ((m : ℝ) + 1), by positivity, ?_⟩
    have hle := (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr (hCbd_pos j)).ne')
      (Or.inl ENNReal.ofReal_ne_top)).mp hm.le
    rwa [mul_comm] at hle
  choose d hdpos hdle using hchoose
  let Φ : (ℕ → C(ℝ≥0, ℝ)) → E := fun f => ContinuousMap.pi f
  have hΦ : Continuous Φ := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact continuous_pi fun k => continuous_eval.comp
      (((continuous_apply k).comp continuous_fst).prodMk continuous_snd)
  let Kc : Set E := Φ '' Set.pi univ fun k => unitModulusSet (d k)
  have hKc : IsCompact Kc :=
    (isCompact_univ_pi fun k => isCompact_unitModulusSet (hdpos k)).image hΦ
  refine ⟨Kc, hKc, ?_⟩
  rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
  let EC : Set E := {w | ∀ t : ℝ≥0, w t ∈ cube ℕ}
  have hEC0 : (ν n : Measure E) ECᶜ = 0 := by
    have hP00 : P0 ECᶜ = 0 :=
      ae_iff.mp (hLaw.mem_ae.mono fun w hw t => infiniteSimplex_subset_cube (hw t))
    exact (withDensity_absolutelyContinuous P0 _) hP00
  have hsub : Kcᶜ ⊆ ECᶜ ∪ ⋃ k : ℕ, ⋃ j : ℕ, A k j (d k j) := by
    intro w hw
    by_cases hwEC : w ∈ EC
    · right
      by_contra hnot
      simp only [mem_iUnion, A, mem_ofPred_eq, not_exists, not_not] at hnot
      refine hw ⟨fun k => ⟨fun t => w t k, (continuous_apply k).comp w.continuous⟩, ?_, ?_⟩
      · intro k _
        exact ⟨fun t => hwEC t k (Set.mem_univ k), fun j => hnot k j⟩
      · ext t k; rfl
    · exact Or.inl hwEC
  have hpow : (∑' j : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ (j + 1)) = 1 := by
    have h1 : (fun j : ℕ => ((2 : ℝ≥0∞)⁻¹) ^ (j + 1)) =
        fun j => (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹) ^ j := funext fun j => pow_succ' _ j
    rw [h1, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    have hsub2 : (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
      rw [ENNReal.sub_eq_of_eq_add (by simp)]
      rw [← two_mul, ENNReal.mul_inv_cancel (by simp) (by simp)]
    rw [hsub2, ENNReal.mul_inv_cancel (by simp) (by simp)]
  have hgeom : (∑' k : ℕ, ∑' j : ℕ, ρ k j) = η := by
    have hinner (k : ℕ) : (∑' j : ℕ, ρ k j) = η * ((2 : ℝ≥0∞)⁻¹) ^ (k + 1) := by
      simp_rw [ρ, ENNReal.tsum_mul_left, hpow, mul_one]
    simp_rw [hinner, ENNReal.tsum_mul_left, hpow, mul_one]
  calc (ν n : Measure E) Kcᶜ
      ≤ (ν n : Measure E) (ECᶜ ∪ ⋃ k : ℕ, ⋃ j : ℕ, A k j (d k j)) := measure_mono hsub
    _ ≤ (ν n : Measure E) ECᶜ + (ν n : Measure E) (⋃ k : ℕ, ⋃ j : ℕ, A k j (d k j)) :=
        measure_union_le _ _
    _ = (ν n : Measure E) (⋃ k : ℕ, ⋃ j : ℕ, A k j (d k j)) := by rw [hEC0, zero_add]
    _ ≤ ∑' k : ℕ, (ν n : Measure E) (⋃ j : ℕ, A k j (d k j)) := measure_iUnion_le _
    _ ≤ ∑' k : ℕ, ∑' j : ℕ, (ν n : Measure E) (A k j (d k j)) :=
        ENNReal.tsum_le_tsum fun k => measure_iUnion_le _
    _ ≤ ∑' k : ℕ, ∑' j : ℕ, ρ k j :=
        ENNReal.tsum_le_tsum fun k => ENNReal.tsum_le_tsum fun j =>
          (hν_le k j (d k j) n).trans (hdle k j)
    _ = η := hgeom
    _ ≤ ε := hη_le

theorem apInfLaw_exists_projective {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam)
    {x : ℕ → ℝ} (hx : x ∈ infiniteSimplex) (h2 : FiniteSecondLoad x) :
    ∃ Q : ProbabilityMeasure C(ℝ≥0, ℕ → ℝ), ∀ T : ℝ≥0,
      (Q : Measure C(ℝ≥0, ℕ → ℝ)).map (clampInfPath T) =
        ((apNeutralLaw lam x).withDensity (fun w => ENNReal.ofReal (apInfDG α lam T w))).map
          (clampInfPath T) := by
  classical
  let E := C(ℝ≥0, ℕ → ℝ)
  let ν : ℕ → ProbabilityMeasure E := fun n =>
    ⟨(apNeutralLaw lam x).withDensity (fun w => ENNReal.ofReal (apInfDG α lam (n : ℝ≥0) w)),
      apInfDG_tilt_isProbabilityMeasure hα hlam hx h2 (n : ℝ≥0)⟩
  have hCompact : IsCompact (closure (range ν)) :=
    isCompact_closure_of_isTightMeasureSet (apInfDG_tilt_isTight hα hlam hx h2)
  obtain ⟨Q, _, psi, hPsi, hWeak⟩ := hCompact.tendsto_subseq
    (fun n => subset_closure (mem_range_self n))
  refine ⟨Q, fun T => ?_⟩
  let μT : ProbabilityMeasure E :=
    ⟨(apNeutralLaw lam x).withDensity (fun w => ENNReal.ofReal (apInfDG α lam T w)),
      apInfDG_tilt_isProbabilityMeasure hα hlam hx h2 T⟩
  have hPush := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous (ν ∘ psi) Q hWeak
    (continuous_clampInfPath T)
  have hConst : Tendsto (fun n => (ν (psi n)).map (clampInfPath T)) atTop
      (𝓝 (μT.map (clampInfPath T))) := by
    obtain ⟨N, hN⟩ := exists_nat_ge (T : ℝ)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hPsi.tendsto_atTop.eventually_ge_atTop N] with n hn
    have hTN : T ≤ (psi n : ℝ≥0) := by
      rw [← NNReal.coe_le_coe]
      exact hN.trans (by exact_mod_cast hn)
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map]
    exact (apInfDG_tilt_projective hα hlam hx h2 hTN).symm
  have hEqProb : Q.map (clampInfPath T) = μT.map (clampInfPath T) :=
    tendsto_nhds_unique hPush hConst
  have hEqMeas := congrArg ProbabilityMeasure.toMeasure hEqProb
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map] at hEqMeas
  exact hEqMeas

open Classical in
/-- Source: audiffren_pardoux2013, eq. (1.1), Thm 1. -/
noncomputable def apInfLaw (α lam : ℝ) (x : ℕ → ℝ) : Measure C(ℝ≥0, ℕ → ℝ) :=
  if h : 0 ≤ α ∧ 0 ≤ lam ∧ x ∈ infiniteSimplex ∧ FiniteSecondLoad x then
    (Classical.choose (apInfLaw_exists_projective h.1 h.2.1 h.2.2.1 h.2.2.2)).toMeasure
  else 0

theorem apInfLaw_isProbabilityMeasure {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam)
    {x : ℕ → ℝ} (hx : x ∈ infiniteSimplex) (h2 : FiniteSecondLoad x) :
    IsProbabilityMeasure (apInfLaw α lam x) := by
  classical
  unfold apInfLaw
  rw [dite_eq_left ⟨hα, hlam, hx, h2⟩]
  infer_instance

theorem apInfLaw_map_clampInfPath {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam)
    {x : ℕ → ℝ} (hx : x ∈ infiniteSimplex) (h2 : FiniteSecondLoad x) (T : ℝ≥0) :
    (apInfLaw α lam x).map (clampInfPath T) =
      ((apNeutralLaw lam x).withDensity (fun w => ENNReal.ofReal (apInfDG α lam T w))).map
        (clampInfPath T) := by
  classical
  unfold apInfLaw
  rw [dite_eq_left ⟨hα, hlam, hx, h2⟩]
  exact Classical.choose_spec (apInfLaw_exists_projective hα hlam hx h2) T

private theorem apInfLaw_integral_of_clamped {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam)
    {x : ℕ → ℝ} (hx : x ∈ infiniteSimplex) (h2 : FiniteSecondLoad x) (T : ℝ≥0)
    {F : C(ℝ≥0, ℕ → ℝ) → ℝ} (hFm : Measurable F)
    (hFcl : ∀ w, F (clampInfPath T w) = F w) :
    (∫ w, F w ∂apInfLaw α lam x) =
      ∫ w, F w * apInfDG α lam T w ∂apNeutralLaw lam x := by
  have hcl := (continuous_clampInfPath T).measurable
  calc (∫ w, F w ∂apInfLaw α lam x)
      = ∫ w, F (clampInfPath T w) ∂apInfLaw α lam x := by simp_rw [hFcl]
    _ = ∫ w, F w ∂((apInfLaw α lam x).map (clampInfPath T)) :=
        (integral_map hcl.aemeasurable hFm.aestronglyMeasurable).symm
    _ = ∫ w, F w ∂(((apNeutralLaw lam x).withDensity
          (fun w => ENNReal.ofReal (apInfDG α lam T w))).map (clampInfPath T)) := by
        rw [apInfLaw_map_clampInfPath hα hlam hx h2 T]
    _ = ∫ w, F (clampInfPath T w) ∂((apNeutralLaw lam x).withDensity
          (fun w => ENNReal.ofReal (apInfDG α lam T w))) :=
        integral_map hcl.aemeasurable hFm.aestronglyMeasurable
    _ = ∫ w, F w ∂((apNeutralLaw lam x).withDensity
          (fun w => ENNReal.ofReal (apInfDG α lam T w))) := by simp_rw [hFcl]
    _ = ∫ w, (ENNReal.ofReal (apInfDG α lam T w)).toReal • F w ∂apNeutralLaw lam x :=
        integral_withDensity_eq_integral_toReal_smul (measurable_apInfDG α lam T).ennreal_ofReal
          (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) F
    _ = ∫ w, F w * apInfDG α lam T w ∂apNeutralLaw lam x := by
        refine integral_congr_ae (ae_of_all _ fun w => ?_)
        dsimp only
        rw [smul_eq_mul, ENNReal.toReal_ofReal (apInfDG_pos α lam T w).le, mul_comm]

theorem apInfLaw_map_projTail_tendsto_integral {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam)
    {x : ℕ → ℝ} (hx : x ∈ infiniteSimplex) (h2 : FiniteSecondLoad x) (T : ℝ≥0)
    {F : C(ℝ≥0, ℕ → ℝ) → ℝ} (hFm : Measurable F) {B : ℝ} (hFB : ∀ w, |F w| ≤ B)
    (hFcl : ∀ w, F (clampInfPath T w) = F w) :
    Tendsto (fun K : ℕ => ∫ w, F w * apTruncatedDG (K + 1) α lam T (projTailPath K w)
      ∂apNeutralLaw lam x) atTop (𝓝 (∫ w, F w ∂apInfLaw α lam x)) := by
  have hLaw := apNeutralLaw_isAPInfiniteSimplexLaw hlam hx h2
  let _ := hLaw.isProbabilityMeasure
  rw [apInfLaw_integral_of_clamped hα hlam hx h2 T hFm hFcl]
  let C : ℝ := |B| * Real.exp (α / 2 * meanLoad x + α * lam / 2 * (T : ℝ))
  refine tendsto_integral_of_dominated_convergence (fun _ => C) ?_ (integrable_const C) ?_ ?_
  · intro K
    exact (hFm.mul ((continuous_apTruncatedDG_local (K + 1) α lam T).comp
      (continuous_projTailPath K)).measurable).aestronglyMeasurable
  · intro K
    filter_upwards [apTruncatedDG_projTail_bound hα hlam hx h2 T] with w hw
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (hw K).1]
    exact mul_le_mul ((hFB w).trans (le_abs_self B)) (hw K).2 (hw K).1.le (abs_nonneg B)
  · filter_upwards [apTruncatedDG_projTail_tendsto_ae hα hlam hx h2 T] with w hw
    exact tendsto_const_nhds.mul hw

private theorem apInfLaw_mem_ae_on_window {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam)
    {x : ℕ → ℝ} (hx : x ∈ infiniteSimplex) (h2 : FiniteSecondLoad x) (N : ℕ) :
    ∀ᵐ w ∂apInfLaw α lam x, ∀ t ≤ (N : ℝ≥0), w t ∈ infiniteSimplex := by
  let E := C(ℝ≥0, ℕ → ℝ)
  let S : Set E := {w | ∀ t ≤ (N : ℝ≥0), w t ∈ infiniteSimplex}
  let S' : Set E :=
    {w | (∀ t ≤ (N : ℝ≥0), ∀ k : ℕ, 0 ≤ w t k) ∧
      (∀ t ≤ (N : ℝ≥0), ∀ L : ℕ, ∑ k ∈ Finset.range L, w t k ≤ 1) ∧
      ∀ m : ℕ, ∃ L : ℕ, ∀ t ≤ (N : ℝ≥0),
        1 - 1 / ((m : ℝ) + 1) ≤ ∑ k ∈ Finset.range L, w t k}
  have hEq : S = S' := by
    ext w
    simp only [S, S', Set.mem_ofPred_eq]
    constructor
    · intro hw
      refine ⟨fun t ht k => (hw t ht).1 k,
        fun t ht L => infiniteSimplex_sum_range_le_one (hw t ht) L, fun m => ?_⟩
      let U (L : ℕ) : Set ℝ≥0 := {t | 1 - 1 / ((m : ℝ) + 1) < ∑ k ∈ Finset.range L, w t k}
      have hUo (L : ℕ) : IsOpen (U L) :=
        isOpen_lt continuous_const
          (continuous_finsetSum _ fun k _ => (continuous_apply k).comp w.continuous)
      have hcov : Icc (0 : ℝ≥0) (N : ℝ≥0) ⊆ ⋃ L : ℕ, U L := by
        intro t ht
        have hlim := (hw t ht.2).2.tendsto_sum_nat
        have hlt : 1 - 1 / ((m : ℝ) + 1) < 1 := by
          have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
          linarith
        obtain ⟨L, hL⟩ := (hlim.eventually (lt_mem_nhds hlt)).exists
        exact mem_iUnion.mpr ⟨L, hL⟩
      obtain ⟨F, hF⟩ := isCompact_Icc.elim_finite_subcover U hUo hcov
      let L0 : ℕ := F.sup id
      refine ⟨L0, fun t ht => ?_⟩
      have htmem := hF ⟨zero_le, ht⟩
      simp only [mem_iUnion] at htmem
      obtain ⟨L, hLF, hLt⟩ := htmem
      have hLL0 : L ≤ L0 := Finset.le_sup (f := id) hLF
      have hmono : ∑ k ∈ Finset.range L, w t k ≤ ∑ k ∈ Finset.range L0, w t k :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hLL0)
          fun k _ _ => (hw t ht).1 k
      exact hLt.le.trans hmono
    · rintro ⟨hnn, hle1, hlow⟩ t ht
      have hsumm : Summable (w t) :=
        summable_of_sum_range_le (fun k => hnn t ht k) (c := 1) (fun L => hle1 t ht L)
      have hts_le : ∑' k : ℕ, w t k ≤ 1 :=
        le_of_tendsto hsumm.hasSum.tendsto_sum_nat (Eventually.of_forall fun L => hle1 t ht L)
      have hts_ge : 1 ≤ ∑' k : ℕ, w t k := by
        have h1 : ∀ m : ℕ, 1 - 1 / ((m : ℝ) + 1) ≤ ∑' k : ℕ, w t k := by
          intro m
          obtain ⟨L, hL⟩ := hlow m
          exact (hL t ht).trans (hsumm.sum_le_tsum (Finset.range L) fun k _ => hnn t ht k)
        have hlim : Tendsto (fun m : ℕ => 1 - 1 / ((m : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
        rw [sub_zero] at hlim
        exact le_of_tendsto hlim (Eventually.of_forall h1)
      have heq1 : ∑' k : ℕ, w t k = 1 := le_antisymm hts_le hts_ge
      exact ⟨fun k => hnn t ht k, heq1 ▸ hsumm.hasSum⟩
  have hSm : MeasurableSet S := by
    rw [hEq]
    have h1 : IsClosed {w : E | ∀ t ≤ (N : ℝ≥0), ∀ k : ℕ, 0 ≤ w t k} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun t => isClosed_iInter fun _ => isClosed_iInter fun k =>
        isClosed_le continuous_const ((continuous_apply k).comp (continuous_eval_const t))
    have h2 : IsClosed {w : E | ∀ t ≤ (N : ℝ≥0), ∀ L : ℕ, ∑ k ∈ Finset.range L, w t k ≤ 1} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun t => isClosed_iInter fun _ => isClosed_iInter fun L =>
        isClosed_le (continuous_finsetSum _ fun k _ =>
          (continuous_apply k).comp (continuous_eval_const t)) continuous_const
    have h3 : MeasurableSet {w : E | ∀ m : ℕ, ∃ L : ℕ, ∀ t ≤ (N : ℝ≥0),
        1 - 1 / ((m : ℝ) + 1) ≤ ∑ k ∈ Finset.range L, w t k} := by
      have heq3 : {w : E | ∀ m : ℕ, ∃ L : ℕ, ∀ t ≤ (N : ℝ≥0),
          1 - 1 / ((m : ℝ) + 1) ≤ ∑ k ∈ Finset.range L, w t k} =
          ⋂ m : ℕ, ⋃ L : ℕ, {w : E | ∀ t ≤ (N : ℝ≥0),
            1 - 1 / ((m : ℝ) + 1) ≤ ∑ k ∈ Finset.range L, w t k} := by
        ext w; simp
      rw [heq3]
      refine MeasurableSet.iInter fun m => MeasurableSet.iUnion fun L => ?_
      have hcl : IsClosed {w : E | ∀ t ≤ (N : ℝ≥0),
          1 - 1 / ((m : ℝ) + 1) ≤ ∑ k ∈ Finset.range L, w t k} := by
        simp only [Set.ofPred_forall]
        exact isClosed_iInter fun t => isClosed_iInter fun _ =>
          isClosed_le continuous_const (continuous_finsetSum _ fun k _ =>
            (continuous_apply k).comp (continuous_eval_const t))
      exact hcl.measurableSet
    exact h1.measurableSet.inter (h2.measurableSet.inter h3)
  have hpre : clampInfPath (N : ℝ≥0) ⁻¹' S = S := by
    ext w
    simp only [Set.mem_preimage, S]
    refine forall_congr' fun t => forall_congr' fun ht => ?_
    rw [clampInfPath_apply, min_eq_left ht]
  have hLaw := apNeutralLaw_isAPInfiniteSimplexLaw hlam hx h2
  have hcl := (continuous_clampInfPath (N : ℝ≥0)).measurable
  have hzero : apInfLaw α lam x Sᶜ = 0 := by
    have hpreC : clampInfPath (N : ℝ≥0) ⁻¹' Sᶜ = Sᶜ := by rw [Set.preimage_compl, hpre]
    calc apInfLaw α lam x Sᶜ
        = apInfLaw α lam x (clampInfPath (N : ℝ≥0) ⁻¹' Sᶜ) := by rw [hpreC]
      _ = ((apInfLaw α lam x).map (clampInfPath (N : ℝ≥0))) Sᶜ :=
          (Measure.map_apply hcl hSm.compl).symm
      _ = (((apNeutralLaw lam x).withDensity
            (fun w => ENNReal.ofReal (apInfDG α lam (N : ℝ≥0) w))).map
            (clampInfPath (N : ℝ≥0))) Sᶜ := by
          rw [apInfLaw_map_clampInfPath hα hlam hx h2 (N : ℝ≥0)]
      _ = ((apNeutralLaw lam x).withDensity
            (fun w => ENNReal.ofReal (apInfDG α lam (N : ℝ≥0) w))) Sᶜ := by
          rw [Measure.map_apply hcl hSm.compl, hpreC]
      _ = 0 := (withDensity_absolutelyContinuous _ _)
          (ae_iff.mp (hLaw.mem_ae.mono fun w hw t _ => hw t))
  exact ae_iff.mpr hzero

private theorem apInfLaw_mem_ae {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam)
    {x : ℕ → ℝ} (hx : x ∈ infiniteSimplex) (h2 : FiniteSecondLoad x) :
    ∀ᵐ w ∂apInfLaw α lam x, ∀ t : ℝ≥0, w t ∈ infiniteSimplex := by
  have hall : ∀ᵐ w ∂apInfLaw α lam x, ∀ N : ℕ, ∀ t ≤ (N : ℝ≥0), w t ∈ infiniteSimplex :=
    ae_all_iff.mpr fun N => apInfLaw_mem_ae_on_window hα hlam hx h2 N
  filter_upwards [hall] with w hw t
  obtain ⟨N, hN⟩ := exists_nat_ge (t : ℝ)
  exact hw N t (by rw [← NNReal.coe_le_coe]; exact hN)

private theorem apInfLaw_start_ae {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam)
    {x : ℕ → ℝ} (hx : x ∈ infiniteSimplex) (h2 : FiniteSecondLoad x) :
    ∀ᵐ w ∂apInfLaw α lam x, w 0 = x := by
  let E := C(ℝ≥0, ℕ → ℝ)
  let E0 : Set E := {w | w 0 = x}
  have hE0 : IsClosed E0 := isClosed_eq (continuous_eval_const 0) continuous_const
  have hpre : clampInfPath 0 ⁻¹' E0ᶜ = E0ᶜ := by
    ext w
    change clampInfPath 0 w 0 ≠ x ↔ w 0 ≠ x
    rw [clampInfPath_apply, min_self]
  have hcl := (continuous_clampInfPath 0).measurable
  have hLaw := apNeutralLaw_isAPInfiniteSimplexLaw hlam hx h2
  have hzero : apInfLaw α lam x E0ᶜ = 0 := by
    calc apInfLaw α lam x E0ᶜ
        = apInfLaw α lam x (clampInfPath 0 ⁻¹' E0ᶜ) := by rw [hpre]
      _ = ((apInfLaw α lam x).map (clampInfPath 0)) E0ᶜ :=
          (Measure.map_apply hcl hE0.measurableSet.compl).symm
      _ = (((apNeutralLaw lam x).withDensity
            (fun w => ENNReal.ofReal (apInfDG α lam 0 w))).map (clampInfPath 0)) E0ᶜ := by
          rw [apInfLaw_map_clampInfPath hα hlam hx h2 0]
      _ = ((apNeutralLaw lam x).withDensity
            (fun w => ENNReal.ofReal (apInfDG α lam 0 w))) E0ᶜ := by
          rw [Measure.map_apply hcl hE0.measurableSet.compl, hpre]
      _ = 0 := (withDensity_absolutelyContinuous _ _) (ae_iff.mp hLaw.start_ae)
  exact ae_iff.mpr hzero

private theorem apInfLaw_meanLoad_ennreal_bound {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam)
    {x : ℕ → ℝ} (hx : x ∈ infiniteSimplex) (h2 : FiniteSecondLoad x) (t : ℝ≥0) :
    ∫⁻ w, (∑' k : ℕ, ENNReal.ofReal ((k : ℝ) * w t k)) ∂apInfLaw α lam x ≤
      ENNReal.ofReal (meanLoad x + lam * (t : ℝ)) := by
  let P := apInfLaw α lam x
  let _ := apInfLaw_isProbabilityMeasure hα hlam hx h2
  have hLaw0 := apNeutralLaw_isAPInfiniteSimplexLaw hlam hx h2
  let _ := hLaw0.isProbabilityMeasure
  have hmem := apInfLaw_mem_ae hα hlam hx h2
  have h1x := h2.finiteFirstLoad hx
  let F (L : ℕ) (w : C(ℝ≥0, ℕ → ℝ)) : ℝ := ∑ k ∈ Finset.range L, (k : ℝ) * clampUnit (w t k)
  have hFc (L : ℕ) : Continuous (F L) :=
    continuous_finsetSum _ fun k _ =>
      continuous_const.mul (continuous_clampUnit.comp
        ((continuous_apply k).comp (continuous_eval_const t)))
  have hFnn (L : ℕ) (w : C(ℝ≥0, ℕ → ℝ)) : 0 ≤ F L w :=
    Finset.sum_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg _) (clampUnit_mem _).1
  have hFbd (L : ℕ) (w : C(ℝ≥0, ℕ → ℝ)) : |F L w| ≤ ∑ k ∈ Finset.range L, (k : ℝ) := by
    rw [abs_of_nonneg (hFnn L w)]
    refine Finset.sum_le_sum fun k _ => ?_
    have h1 := (clampUnit_mem (w t k)).2
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith
  have hFcl (L : ℕ) (w : C(ℝ≥0, ℕ → ℝ)) : F L (clampInfPath t w) = F L w := by
    simp [F, clampInfPath_apply]
  have hFint (L : ℕ) : (∫ w, F L w ∂P) ≤ meanLoad x + lam * (t : ℝ) := by
    have hlim := apInfLaw_map_projTail_tendsto_integral hα hlam hx h2 t (hFc L).measurable
      (hFbd L) (hFcl L)
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop L] with K hLK
    have hP0 := apNeutralLaw_map_projTail hlam hx h2 K
    obtain ⟨Pα, hPα⟩ := apTruncatedDiffusionLaw_exists hα hlam (projTail_mem_loadSimplex hx)
    have hmap := apTruncated_dawsonGirsanov_map hα hlam (projTail_mem_loadSimplex hx) hP0 hPα t
    have hB : (∫ w, F L w * apTruncatedDG (K + 1) α lam t (projTailPath K w)
          ∂apNeutralLaw lam x) ≤
        ∫ w, meanLoadFin (K + 1) (projTail K (w t)) *
          apTruncatedDG (K + 1) α lam t (projTailPath K w) ∂apNeutralLaw lam x := by
      have hi1 : Integrable (fun w => F L w * apTruncatedDG (K + 1) α lam t (projTailPath K w))
          (apNeutralLaw lam x) := by
        refine Integrable.of_bound
          ((hFc L).mul ((continuous_apTruncatedDG_local (K + 1) α lam t).comp
            (continuous_projTailPath K))).aestronglyMeasurable
          ((∑ k ∈ Finset.range L, (k : ℝ)) * Real.exp (α / 2 * meanLoad x + α * lam / 2 * (t : ℝ)))
          ?_
        filter_upwards [apTruncatedDG_projTail_bound hα hlam hx h2 t] with w hw
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (hw K).1]
        exact mul_le_mul (hFbd L w) (hw K).2 (hw K).1.le
          (Finset.sum_nonneg fun k _ => Nat.cast_nonneg _)
      have hi2 : Integrable (fun w => meanLoadFin (K + 1) (projTail K (w t)) *
          apTruncatedDG (K + 1) α lam t (projTailPath K w)) (apNeutralLaw lam x) := by
        refine Integrable.of_bound ((((continuous_meanLoadFin (K + 1)).comp
          ((continuous_projTail K).comp (continuous_eval_const t))).mul
          ((continuous_apTruncatedDG_local (K + 1) α lam t).comp
            (continuous_projTailPath K)))).aestronglyMeasurable
          (((K + 1 : ℕ) : ℝ) * Real.exp (α / 2 * meanLoad x + α * lam / 2 * (t : ℝ))) ?_
        filter_upwards [hLaw0.mem_ae, apTruncatedDG_projTail_bound hα hlam hx h2 t] with w hw hwb
        have hmemK := projTail_mem_loadSimplex (K := K) (hw t)
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (meanLoadFin_nonneg hmemK),
          abs_of_pos (hwb K).1]
        exact mul_le_mul (meanLoadFin_le hmemK) (hwb K).2 (hwb K).1.le (Nat.cast_nonneg _)
      refine integral_mono_ae hi1 hi2 ?_
      filter_upwards [hLaw0.mem_ae] with w hw
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      have hFeq : F L w = ∑ k ∈ Finset.range L, (k : ℝ) * w t k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [clampUnit_of_mem (infiniteSimplex_subset_cube (hw t) k (Set.mem_univ k))]
      rw [hFeq, meanLoadFin_projTail_eq]
      have hsub : ∑ k ∈ Finset.range L, (k : ℝ) * w t k ≤
          ∑ k ∈ Finset.range (K + 1), (k : ℝ) * w t k :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
          fun k _ _ => mul_nonneg (Nat.cast_nonneg _) ((hw t).1 k)
      have htail : 0 ≤ ((K + 1 : ℕ) : ℝ) * (1 - ∑ k ∈ Finset.range (K + 1), w t k) :=
        mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (infiniteSimplex_sum_range_le_one (hw t) _))
      linarith
    have hEqPα : (∫ w, meanLoadFin (K + 1) (projTail K (w t)) *
          apTruncatedDG (K + 1) α lam t (projTailPath K w) ∂apNeutralLaw lam x) =
        ∫ v, meanLoadFin (K + 1) (v t) ∂Pα := by
      have hmCont : Continuous fun v : C(ℝ≥0, Fin (K + 2) → ℝ) => meanLoadFin (K + 1) (v t) :=
        (continuous_meanLoadFin (K + 1)).comp (continuous_eval_const t)
      have hclK := (continuous_clampTruncPath (K + 1) t).measurable
      calc (∫ w, meanLoadFin (K + 1) (projTail K (w t)) *
              apTruncatedDG (K + 1) α lam t (projTailPath K w) ∂apNeutralLaw lam x)
          = ∫ v, meanLoadFin (K + 1) (v t) * apTruncatedDG (K + 1) α lam t v
              ∂((apNeutralLaw lam x).map (projTailPath K)) :=
            (integral_map (continuous_projTailPath K).measurable.aemeasurable
              (hmCont.mul
                (continuous_apTruncatedDG_local (K + 1) α lam t)).aestronglyMeasurable).symm
        _ = ∫ v, meanLoadFin (K + 1) (clampTruncPath (K + 1) t v t)
              ∂(((apNeutralLaw lam x).map (projTailPath K)).withDensity
                (fun v => ENNReal.ofReal (apTruncatedDG (K + 1) α lam t v))) := by
            rw [integral_withDensity_eq_integral_toReal_smul
              (continuous_apTruncatedDG_local (K + 1) α lam t).measurable.ennreal_ofReal
              (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
            refine integral_congr_ae (ae_of_all _ fun v => ?_)
            have hpos : 0 ≤ apTruncatedDG (K + 1) α lam t v := (Real.exp_pos _).le
            dsimp only
            rw [clampTruncPath_apply, min_self, smul_eq_mul, ENNReal.toReal_ofReal hpos, mul_comm]
        _ = ∫ v, meanLoadFin (K + 1) (v t)
              ∂((((apNeutralLaw lam x).map (projTailPath K)).withDensity
                (fun v => ENNReal.ofReal (apTruncatedDG (K + 1) α lam t v))).map
                (clampTruncPath (K + 1) t)) :=
            (integral_map hclK.aemeasurable hmCont.aestronglyMeasurable).symm
        _ = ∫ v, meanLoadFin (K + 1) (v t) ∂(Pα.map (clampTruncPath (K + 1) t)) := by
            rw [← hmap]
        _ = ∫ v, meanLoadFin (K + 1) (v t) ∂Pα := by
            rw [integral_map hclK.aemeasurable hmCont.aestronglyMeasurable]
            simp only [clampTruncPath_apply, min_self]
    have hbd :=
      (apTruncated_meanLoad_secondLoad_bounds hα hlam (projTail_mem_loadSimplex hx) hPα t).1
    have h0le := (meanLoadFin_projTail_bounds hx h1x K).2
    linarith
  have hLint (L : ℕ) : (∫⁻ w, ENNReal.ofReal (F L w) ∂P) ≤
      ENNReal.ofReal (meanLoad x + lam * (t : ℝ)) := by
    have hiF : Integrable (F L) P :=
      Integrable.of_bound (hFc L).aestronglyMeasurable (∑ k ∈ Finset.range L, (k : ℝ))
        (Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact hFbd L w)
    rw [← ofReal_integral_eq_lintegral_ofReal hiF (Eventually.of_forall (hFnn L))]
    exact ENNReal.ofReal_le_ofReal (hFint L)
  have hcongr : (∫⁻ w, (∑' k : ℕ, ENNReal.ofReal ((k : ℝ) * w t k)) ∂P) =
      ∫⁻ w, ⨆ L : ℕ, ENNReal.ofReal (F L w) ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [hmem] with w hw
    rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_congr fun L => ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg _) (clampUnit_mem _).1]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [clampUnit_of_mem (infiniteSimplex_subset_cube (hw t) k (Set.mem_univ k))]
  rw [hcongr, lintegral_iSup (fun L => (hFc L).measurable.ennreal_ofReal)
    (fun L1 L2 hL w => ENNReal.ofReal_le_ofReal
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hL)
        fun k _ _ => mul_nonneg (Nat.cast_nonneg _) (clampUnit_mem _).1))]
  exact iSup_le hLint

private theorem apInfLaw_secondLoad_ennreal_bound {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam)
    {x : ℕ → ℝ} (hx : x ∈ infiniteSimplex) (h2 : FiniteSecondLoad x) (t : ℝ≥0) :
    ∫⁻ w, (∑' k : ℕ, ENNReal.ofReal ((k : ℝ) ^ 2 * w t k)) ∂apInfLaw α lam x ≤
      ENNReal.ofReal (secondLoad x + (2 * lam * meanLoad x + lam) * (t : ℝ) +
        lam ^ 2 * (t : ℝ) ^ 2) := by
  let P := apInfLaw α lam x
  let _ := apInfLaw_isProbabilityMeasure hα hlam hx h2
  have hLaw0 := apNeutralLaw_isAPInfiniteSimplexLaw hlam hx h2
  let _ := hLaw0.isProbabilityMeasure
  have hmem := apInfLaw_mem_ae hα hlam hx h2
  have h1x := h2.finiteFirstLoad hx
  let G (L : ℕ) (w : C(ℝ≥0, ℕ → ℝ)) : ℝ := ∑ k ∈ Finset.range L, (k : ℝ) ^ 2 * clampUnit (w t k)
  have hGc (L : ℕ) : Continuous (G L) :=
    continuous_finsetSum _ fun k _ =>
      continuous_const.mul (continuous_clampUnit.comp
        ((continuous_apply k).comp (continuous_eval_const t)))
  have hGnn (L : ℕ) (w : C(ℝ≥0, ℕ → ℝ)) : 0 ≤ G L w :=
    Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (clampUnit_mem _).1
  have hGbd (L : ℕ) (w : C(ℝ≥0, ℕ → ℝ)) : |G L w| ≤ ∑ k ∈ Finset.range L, (k : ℝ) ^ 2 := by
    rw [abs_of_nonneg (hGnn L w)]
    refine Finset.sum_le_sum fun k _ => ?_
    have h1 := (clampUnit_mem (w t k)).2
    have hk : (0 : ℝ) ≤ (k : ℝ) ^ 2 := sq_nonneg _
    nlinarith
  have hGcl (L : ℕ) (w : C(ℝ≥0, ℕ → ℝ)) : G L (clampInfPath t w) = G L w := by
    simp [G, clampInfPath_apply]
  let RHS : ℝ := secondLoad x + (2 * lam * meanLoad x + lam) * (t : ℝ) + lam ^ 2 * (t : ℝ) ^ 2
  have hGint (L : ℕ) : (∫ w, G L w ∂P) ≤ RHS := by
    have hlim := apInfLaw_map_projTail_tendsto_integral hα hlam hx h2 t (hGc L).measurable
      (hGbd L) (hGcl L)
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop L] with K hLK
    have hP0 := apNeutralLaw_map_projTail hlam hx h2 K
    obtain ⟨Pα, hPα⟩ := apTruncatedDiffusionLaw_exists hα hlam (projTail_mem_loadSimplex hx)
    have hmap := apTruncated_dawsonGirsanov_map hα hlam (projTail_mem_loadSimplex hx) hP0 hPα t
    have hB : (∫ w, G L w * apTruncatedDG (K + 1) α lam t (projTailPath K w)
          ∂apNeutralLaw lam x) ≤
        ∫ w, secondLoadFin (K + 1) (projTail K (w t)) *
          apTruncatedDG (K + 1) α lam t (projTailPath K w) ∂apNeutralLaw lam x := by
      have hi1 : Integrable (fun w => G L w * apTruncatedDG (K + 1) α lam t (projTailPath K w))
          (apNeutralLaw lam x) := by
        refine Integrable.of_bound
          ((hGc L).mul ((continuous_apTruncatedDG_local (K + 1) α lam t).comp
            (continuous_projTailPath K))).aestronglyMeasurable
          ((∑ k ∈ Finset.range L, (k : ℝ) ^ 2) *
            Real.exp (α / 2 * meanLoad x + α * lam / 2 * (t : ℝ))) ?_
        filter_upwards [apTruncatedDG_projTail_bound hα hlam hx h2 t] with w hw
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (hw K).1]
        exact mul_le_mul (hGbd L w) (hw K).2 (hw K).1.le (Finset.sum_nonneg fun k _ => sq_nonneg _)
      have hi2 : Integrable (fun w => secondLoadFin (K + 1) (projTail K (w t)) *
          apTruncatedDG (K + 1) α lam t (projTailPath K w)) (apNeutralLaw lam x) := by
        obtain ⟨B2, hB2⟩ := (isCompact_loadSimplex (K + 1)).exists_bound_of_continuousOn
          (continuous_secondLoadFin (K + 1)).continuousOn
        refine Integrable.of_bound ((((continuous_secondLoadFin (K + 1)).comp
          ((continuous_projTail K).comp (continuous_eval_const t))).mul
          ((continuous_apTruncatedDG_local (K + 1) α lam t).comp
            (continuous_projTailPath K)))).aestronglyMeasurable
          (|B2| * Real.exp (α / 2 * meanLoad x + α * lam / 2 * (t : ℝ))) ?_
        filter_upwards [hLaw0.mem_ae, apTruncatedDG_projTail_bound hα hlam hx h2 t] with w hw hwb
        have hmemK := projTail_mem_loadSimplex (K := K) (hw t)
        rw [norm_mul, Real.norm_eq_abs (apTruncatedDG _ _ _ _ _), abs_of_pos (hwb K).1]
        exact mul_le_mul ((hB2 _ hmemK).trans (le_abs_self B2)) (hwb K).2 (hwb K).1.le
          (abs_nonneg _)
      refine integral_mono_ae hi1 hi2 ?_
      filter_upwards [hLaw0.mem_ae] with w hw
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      have hGeq : G L w = ∑ k ∈ Finset.range L, (k : ℝ) ^ 2 * w t k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [clampUnit_of_mem (infiniteSimplex_subset_cube (hw t) k (Set.mem_univ k))]
      rw [hGeq, secondLoadFin_projTail_eq]
      have hsub : ∑ k ∈ Finset.range L, (k : ℝ) ^ 2 * w t k ≤
          ∑ k ∈ Finset.range (K + 1), (k : ℝ) ^ 2 * w t k :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
          fun k _ _ => mul_nonneg (sq_nonneg _) ((hw t).1 k)
      have htail : 0 ≤ ((K + 1 : ℕ) : ℝ) ^ 2 * (1 - ∑ k ∈ Finset.range (K + 1), w t k) :=
        mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (infiniteSimplex_sum_range_le_one (hw t) _))
      linarith
    have hEqPα : (∫ w, secondLoadFin (K + 1) (projTail K (w t)) *
          apTruncatedDG (K + 1) α lam t (projTailPath K w) ∂apNeutralLaw lam x) =
        ∫ v, secondLoadFin (K + 1) (v t) ∂Pα := by
      have hmCont : Continuous fun v : C(ℝ≥0, Fin (K + 2) → ℝ) => secondLoadFin (K + 1) (v t) :=
        (continuous_secondLoadFin (K + 1)).comp (continuous_eval_const t)
      have hclK := (continuous_clampTruncPath (K + 1) t).measurable
      calc (∫ w, secondLoadFin (K + 1) (projTail K (w t)) *
              apTruncatedDG (K + 1) α lam t (projTailPath K w) ∂apNeutralLaw lam x)
          = ∫ v, secondLoadFin (K + 1) (v t) * apTruncatedDG (K + 1) α lam t v
              ∂((apNeutralLaw lam x).map (projTailPath K)) :=
            (integral_map (continuous_projTailPath K).measurable.aemeasurable
              (hmCont.mul
                (continuous_apTruncatedDG_local (K + 1) α lam t)).aestronglyMeasurable).symm
        _ = ∫ v, secondLoadFin (K + 1) (clampTruncPath (K + 1) t v t)
              ∂(((apNeutralLaw lam x).map (projTailPath K)).withDensity
                (fun v => ENNReal.ofReal (apTruncatedDG (K + 1) α lam t v))) := by
            rw [integral_withDensity_eq_integral_toReal_smul
              (continuous_apTruncatedDG_local (K + 1) α lam t).measurable.ennreal_ofReal
              (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
            refine integral_congr_ae (ae_of_all _ fun v => ?_)
            have hpos : 0 ≤ apTruncatedDG (K + 1) α lam t v := (Real.exp_pos _).le
            dsimp only
            rw [clampTruncPath_apply, min_self, smul_eq_mul, ENNReal.toReal_ofReal hpos, mul_comm]
        _ = ∫ v, secondLoadFin (K + 1) (v t)
              ∂((((apNeutralLaw lam x).map (projTailPath K)).withDensity
                (fun v => ENNReal.ofReal (apTruncatedDG (K + 1) α lam t v))).map
                (clampTruncPath (K + 1) t)) :=
            (integral_map hclK.aemeasurable hmCont.aestronglyMeasurable).symm
        _ = ∫ v, secondLoadFin (K + 1) (v t) ∂(Pα.map (clampTruncPath (K + 1) t)) := by
            rw [← hmap]
        _ = ∫ v, secondLoadFin (K + 1) (v t) ∂Pα := by
            rw [integral_map hclK.aemeasurable hmCont.aestronglyMeasurable]
            simp only [clampTruncPath_apply, min_self]
    have hbd :=
      (apTruncated_meanLoad_secondLoad_bounds hα hlam (projTail_mem_loadSimplex hx) hPα t).2
    have h1le := (meanLoadFin_projTail_bounds hx h1x K).2
    have h2le := (secondLoadFin_projTail_bounds hx h2 K).2
    have hmul : 2 * lam * meanLoadFin (K + 1) (projTail K x) * (t : ℝ) ≤
        2 * lam * meanLoad x * (t : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1le (by positivity)) t.coe_nonneg
    dsimp only [RHS]
    linarith
  have hLint (L : ℕ) : (∫⁻ w, ENNReal.ofReal (G L w) ∂P) ≤ ENNReal.ofReal RHS := by
    have hiG : Integrable (G L) P :=
      Integrable.of_bound (hGc L).aestronglyMeasurable (∑ k ∈ Finset.range L, (k : ℝ) ^ 2)
        (Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact hGbd L w)
    rw [← ofReal_integral_eq_lintegral_ofReal hiG (Eventually.of_forall (hGnn L))]
    exact ENNReal.ofReal_le_ofReal (hGint L)
  have hcongr : (∫⁻ w, (∑' k : ℕ, ENNReal.ofReal ((k : ℝ) ^ 2 * w t k)) ∂P) =
      ∫⁻ w, ⨆ L : ℕ, ENNReal.ofReal (G L w) ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [hmem] with w hw
    rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_congr fun L => ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ => mul_nonneg (sq_nonneg _) (clampUnit_mem _).1]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [clampUnit_of_mem (infiniteSimplex_subset_cube (hw t) k (Set.mem_univ k))]
  rw [hcongr, lintegral_iSup (fun L => (hGc L).measurable.ennreal_ofReal)
    (fun L1 L2 hL w => ENNReal.ofReal_le_ofReal
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hL)
        fun k _ _ => mul_nonneg (sq_nonneg _) (clampUnit_mem _).1))]
  exact iSup_le hLint

private theorem meanLoad_le_secondLoad {y : ℕ → ℝ} (hy : y ∈ infiniteSimplex)
    (h2 : FiniteSecondLoad y) : meanLoad y ≤ secondLoad y := by
  have h1 := h2.finiteFirstLoad hy
  refine h1.tsum_le_tsum (fun k => ?_) h2
  have hk : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
    cases k with
    | zero => simp
    | succ m =>
      have hm : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      nlinarith
  exact mul_le_mul_of_nonneg_right hk (hy.1 k)

private def embFin (K0 K : ℕ) (hK : K0 ≤ K) : Fin (K0 + 1) → Fin (K + 2) :=
  fun i => ⟨i.val, by omega⟩

private theorem eval_rename_embFin_projTail {K0 K : ℕ} (hK : K0 ≤ K)
    (f : MvPolynomial (Fin (K0 + 1)) ℝ) (y : ℕ → ℝ) :
    MvPolynomial.eval (projTail K y) (MvPolynomial.rename (embFin K0 K hK) f) =
      MvPolynomial.eval (projFin K0 y) f := by
  rw [MvPolynomial.eval_rename]
  refine congrArg (fun z => MvPolynomial.eval z f) ?_
  funext i
  have hi : i.val < K + 1 := by omega
  simp [embFin, projTail, projFin, hi]

private theorem pderiv_rename_embFin {K0 K : ℕ} (hK : K0 ≤ K)
    (f : MvPolynomial (Fin (K0 + 1)) ℝ) (g : Fin (K + 2)) :
    pderiv g (MvPolynomial.rename (embFin K0 K hK) f) =
      if hg : g.val < K0 + 1 then
        MvPolynomial.rename (embFin K0 K hK) (pderiv ⟨g.val, hg⟩ f)
      else 0 := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq]
    split_ifs <;> simp
  | mul_X p i hp =>
    rw [map_mul, rename_X, Derivation.leibniz, hp, pderiv_X, Pi.single_apply]
    by_cases hg : g.val < K0 + 1
    · simp only [hg, ↓reduceDIte, Derivation.leibniz, pderiv_X, Pi.single_apply, map_add, map_mul,
        rename_X, smul_eq_mul]
      have hiff : embFin K0 K hK i = g ↔ i = ⟨g.val, hg⟩ := by
        constructor <;> intro h <;> exact Fin.ext (by simpa [embFin] using congrArg Fin.val h)
      by_cases hi : i = ⟨g.val, hg⟩
      · subst hi
        have hg' : embFin K0 K hK ⟨g.val, hg⟩ = g := Fin.ext rfl
        simp [hg']
      · have hg' : embFin K0 K hK i ≠ g := fun h => hi (hiff.mp h)
        simp [hi, hg']
    · have hne : embFin K0 K hK i ≠ g := by
        intro h; exact hg (by simpa [embFin, ← h] using i.is_lt)
      simp [hg, hne]

private theorem eval_apTruncatedGenerator_rename_projTail {K0 K : ℕ} (hK : K0 ≤ K)
    (α lam : ℝ) (f : MvPolynomial (Fin (K0 + 1)) ℝ) {y : ℕ → ℝ} (_hy : y ∈ infiniteSimplex) :
    MvPolynomial.eval (projTail K y)
        (apTruncatedGenerator (K + 1) α lam (MvPolynomial.rename (embFin K0 K hK) f)) =
      apInfGenerator α lam f y +
        α * (meanLoadFin (K + 1) (projTail K y) - meanLoad y) *
          (∑ g : Fin (K0 + 1), y g.val * MvPolynomial.eval (projFin K0 y) (pderiv g f)) := by
  let fK := MvPolynomial.rename (embFin K0 K hK) f
  have hDiff : (∑ g : Fin (K + 2), ∑ h : Fin (K + 2),
        projTail K y g * ((if g = h then (1 : ℝ) else 0) - projTail K y h) *
          MvPolynomial.eval (projTail K y) (pderiv g (pderiv h fK))) =
      ∑ g : Fin (K0 + 1), ∑ h : Fin (K0 + 1),
        y g.val * ((if g = h then (1 : ℝ) else 0) - y h.val) *
          MvPolynomial.eval (projFin K0 y) (pderiv g (pderiv h f)) := by
    have houter : ∀ g : Fin (K + 2),
        (∑ h : Fin (K + 2), projTail K y g * ((if g = h then (1 : ℝ) else 0) - projTail K y h) *
          MvPolynomial.eval (projTail K y) (pderiv g (pderiv h fK))) =
        if hg : g.val < K0 + 1 then
          ∑ h : Fin (K0 + 1),
            y g.val * ((if (⟨g.val, hg⟩ : Fin (K0 + 1)) = h then (1 : ℝ) else 0) - y h.val) *
              MvPolynomial.eval (projFin K0 y) (pderiv ⟨g.val, hg⟩ (pderiv h f))
        else 0 := by
      intro g
      split_ifs with hg
      · rw [← Finset.sum_subset (Finset.subset_univ (Finset.image (embFin K0 K hK) Finset.univ))]
        · rw [Finset.sum_image (fun a _ b _ hab =>
            Fin.ext (by simpa [embFin] using congrArg Fin.val hab))]
          refine Finset.sum_congr rfl fun h _ => ?_
          have hh : (embFin K0 K hK h).val < K0 + 1 := h.is_lt
          have hgK : g.val < K + 1 := by omega
          have hhK : h.val < K + 1 := by omega
          have hgh : g = embFin K0 K hK h ↔ (⟨g.val, hg⟩ : Fin (K0 + 1)) = h := by
            constructor <;> intro eq <;> exact Fin.ext (by simpa [embFin] using congrArg Fin.val eq)
          rw [pderiv_rename_embFin hK f (embFin K0 K hK h)]
          simp only [hh, ↓reduceDIte]
          rw [pderiv_rename_embFin hK _ g]
          simp only [hg, ↓reduceDIte, eval_rename_embFin_projTail hK]
          have heta : (⟨(embFin K0 K hK h).val, hh⟩ : Fin (K0 + 1)) = h := Fin.ext rfl
          rw [heta]
          simp only [hgh]
          simp only [projTail, embFin, hgK, hhK, ↓reduceIte]
        · intro h _ hnot
          have hh : ¬ h.val < K0 + 1 := by
            intro hlt
            exact hnot (Finset.mem_image.mpr ⟨⟨h.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          rw [pderiv_rename_embFin hK f h]
          simp [hh]
      · refine Finset.sum_eq_zero fun h _ => ?_
        rw [pderiv_rename_embFin hK f h]
        by_cases hh : h.val < K0 + 1
        · simp only [hh, ↓reduceDIte]
          rw [pderiv_rename_embFin hK _ g]
          simp [hg]
        · simp [hh]
    simp_rw [houter]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.image (embFin K0 K hK) Finset.univ))]
    · rw [Finset.sum_image (fun a _ b _ hab =>
        Fin.ext (by simpa [embFin] using congrArg Fin.val hab))]
      refine Finset.sum_congr rfl fun g _ => ?_
      have hg : g.val < K0 + 1 := g.is_lt
      simp only [embFin, hg, ↓reduceDIte, Fin.eta]
      rfl
    · intro g _ hnot
      have hg : ¬ g.val < K0 + 1 := by
        intro hlt
        exact hnot (Finset.mem_image.mpr ⟨⟨g.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      simp [hg]
  have hDrift : (∑ g : Fin (K + 2),
        MvPolynomial.eval (projTail K y) (apTruncatedDrift (K + 1) α lam g) *
          MvPolynomial.eval (projTail K y) (pderiv g fK)) =
      (∑ g : Fin (K0 + 1), apInfDrift α lam y g.val *
          MvPolynomial.eval (projFin K0 y) (pderiv g f)) +
        α * (meanLoadFin (K + 1) (projTail K y) - meanLoad y) *
          (∑ g : Fin (K0 + 1), y g.val * MvPolynomial.eval (projFin K0 y) (pderiv g f)) := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.image (embFin K0 K hK) Finset.univ))]
    · rw [Finset.sum_image (fun a _ b _ hab =>
        Fin.ext (by simpa [embFin] using congrArg Fin.val hab))]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun g _ => ?_
      have hg : (embFin K0 K hK g).val < K0 + 1 := g.is_lt
      have hgK : g.val < K + 1 := by omega
      rw [pderiv_rename_embFin hK f (embFin K0 K hK g)]
      simp only [hg, ↓reduceDIte, eval_rename_embFin_projTail hK]
      rw [eval_apTruncatedDrift]
      have hpg : projTail K y (embFin K0 K hK g) = y g.val := by
        simp [projTail, embFin, hgK]
      have hmut : (if h : 0 < (embFin K0 K hK g).val then
            lam * projTail K y ⟨(embFin K0 K hK g).val - 1, by omega⟩ else 0) -
          (if (embFin K0 K hK g).val < K + 1 then lam * projTail K y (embFin K0 K hK g) else 0) =
          lam * ((if g.val = 0 then 0 else y (g.val - 1)) - y g.val) := by
        rw [hpg]
        simp only [embFin, hgK, ↓reduceIte]
        by_cases hg0 : g.val = 0
        · simp [hg0]
        · have hpos : 0 < g.val := Nat.pos_of_ne_zero hg0
          have hprev : projTail K y ⟨g.val - 1, by omega⟩ = y (g.val - 1) := by
            simp only [projTail]
            have hlt : g.val - 1 < K + 1 := by omega
            simp [hlt]
          simp only [hg0, hpos, ↓reduceDIte, ↓reduceIte, hprev]
          ring
      change (α * (meanLoadFin (K + 1) (projTail K y) - ((embFin K0 K hK g).val : ℝ)) *
          projTail K y (embFin K0 K hK g) +
          (if h : 0 < (embFin K0 K hK g).val then
            lam * projTail K y ⟨(embFin K0 K hK g).val - 1, by omega⟩ else 0) -
          (if (embFin K0 K hK g).val < K + 1 then lam * projTail K y (embFin K0 K hK g) else 0)) *
          MvPolynomial.eval (projFin K0 y) (pderiv g f) = _
      rw [add_sub_assoc, hmut, hpg]
      simp only [apInfDrift, embFin]
      ring
    · intro g _ hnot
      have hg : ¬ g.val < K0 + 1 := by
        intro hlt
        exact hnot (Finset.mem_image.mpr ⟨⟨g.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      rw [pderiv_rename_embFin hK f g]
      simp [hg]
  unfold apTruncatedGenerator simplexDiffusionOp apInfGenerator
  simp only [map_add, map_sum, map_mul, map_sub, eval_X, eval_C]
  change (∑ g : Fin (K + 2), ∑ h : Fin (K + 2),
        projTail K y g * ((if g = h then (1 : ℝ) else 0) - projTail K y h) *
          MvPolynomial.eval (projTail K y) (pderiv g (pderiv h fK))) +
      ∑ g : Fin (K + 2), MvPolynomial.eval (projTail K y) (apTruncatedDrift (K + 1) α lam g) *
        MvPolynomial.eval (projTail K y) (pderiv g fK) = _
  rw [hDiff, hDrift]
  ring

private def embedTail (K : ℕ) (v : Fin (K + 2) → ℝ) : ℕ → ℝ :=
  fun k => if hk : k < K + 1 then v ⟨k, by omega⟩ else 0

private theorem continuous_embedTail (K : ℕ) : Continuous (embedTail K) := by
  refine continuous_pi fun k => ?_
  dsimp only [embedTail]
  split_ifs
  · exact continuous_apply _
  · exact continuous_const

private theorem tendsto_embedTail_projTail (y : ℕ → ℝ) :
    Tendsto (fun K : ℕ => embedTail K (projTail K y)) atTop (𝓝 y) := by
  rw [tendsto_pi_nhds]
  intro k
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop k] with K hK
  have hk : k < K + 1 := by omega
  simp [embedTail, projTail, hk]

private theorem measurable_apInfGenerator (α lam : ℝ) {K0 : ℕ}
    (f : MvPolynomial (Fin (K0 + 1)) ℝ) :
    Measurable (apInfGenerator α lam f) := by
  unfold apInfGenerator apInfDrift
  have hpf : Continuous (projFin K0) := continuous_pi fun i => continuous_apply i.val
  have hev (p : MvPolynomial (Fin (K0 + 1)) ℝ) :
      Measurable (fun x : ℕ → ℝ => MvPolynomial.eval (projFin K0 x) p) :=
    ((MvPolynomial.continuous_eval p).comp hpf).measurable
  refine Measurable.add ?_ ?_
  · refine Finset.measurable_sum _ fun g _ => Finset.measurable_sum _ fun h _ => ?_
    exact (((measurable_pi_apply g.val).mul
      (measurable_const.sub (measurable_pi_apply h.val))).mul (hev _))
  · refine Finset.measurable_sum _ fun g _ => ?_
    have hmut : Measurable (fun x : ℕ → ℝ => if g.val = 0 then (0 : ℝ) else x (g.val - 1)) := by
      by_cases hg : g.val = 0
      · simp only [hg, ↓reduceIte]; exact measurable_const
      · simp only [hg, ↓reduceIte]; exact measurable_pi_apply _
    exact ((((measurable_const.mul (measurable_meanLoad.sub measurable_const)).mul
      (measurable_pi_apply g.val)).add
      (measurable_const.mul (hmut.sub (measurable_pi_apply g.val)))).mul (hev _))

private theorem apInfLaw_martingale {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam)
    {x : ℕ → ℝ} (hx : x ∈ infiniteSimplex) (h2 : FiniteSecondLoad x) :
    ∀ (K0 : ℕ) (f : MvPolynomial (Fin (K0 + 1)) ℝ) (s t : ℝ≥0), s ≤ t →
    ∀ (m : ℕ) (r : Fin m → ℝ≥0), (∀ j, r j ≤ s) →
    ∀ h : (Fin m → ℕ → ℝ) →ᵇ ℝ,
      (∫ w, (MvPolynomial.eval (projFin K0 (w t)) f -
          MvPolynomial.eval (projFin K0 (w s)) f -
          ∫ u in (s : ℝ)..t, apInfGenerator α lam f (w u.toNNReal)) *
        h (fun j => w (r j)) ∂apInfLaw α lam x) = 0 := by
  intro K0 f s t hst m r hr h
  have hLaw0 := apNeutralLaw_isAPInfiniteSimplexLaw hlam hx h2
  let _ := hLaw0.isProbabilityMeasure
  let E := C(ℝ≥0, ℕ → ℝ)
  have hstR : (s : ℝ) ≤ (t : ℝ) := hst
  obtain ⟨Bf, hBf⟩ := isCompact_cube.exists_bound_of_continuousOn
    (MvPolynomial.continuous_eval f).continuousOn
  have hB1ex : ∀ g : Fin (K0 + 1), ∃ B : ℝ, ∀ u ∈ cube (Fin (K0 + 1)),
      ‖MvPolynomial.eval u (pderiv g f)‖ ≤ B := fun g =>
    isCompact_cube.exists_bound_of_continuousOn
      (MvPolynomial.continuous_eval (pderiv g f)).continuousOn
  choose B1 hB1 using hB1ex
  have hB2ex : ∀ g h' : Fin (K0 + 1), ∃ B : ℝ, ∀ u ∈ cube (Fin (K0 + 1)),
      ‖MvPolynomial.eval u (pderiv g (pderiv h' f))‖ ≤ B := fun g h' =>
    isCompact_cube.exists_bound_of_continuousOn
      (MvPolynomial.continuous_eval (pderiv g (pderiv h' f))).continuousOn
  choose B2 hB2 using hB2ex
  let M1 : ℝ := ∑ g : Fin (K0 + 1), |B1 g|
  let M2 : ℝ := ∑ g : Fin (K0 + 1), ∑ h' : Fin (K0 + 1), |B2 g h'|
  let M0 : ℝ := M2 + (α * (K0 : ℝ) + 2 * lam) * M1
  have hM1_nn : 0 ≤ M1 := Finset.sum_nonneg fun g _ => abs_nonneg _
  have hM2_nn : 0 ≤ M2 := Finset.sum_nonneg fun g _ => Finset.sum_nonneg fun h' _ => abs_nonneg _
  have hM0_nn : 0 ≤ M0 := by dsimp only [M0]; positivity
  have hpf_cube {y : ℕ → ℝ} (hy : y ∈ infiniteSimplex) : projFin K0 y ∈ cube (Fin (K0 + 1)) :=
    fun i _ => infiniteSimplex_subset_cube hy i.val (Set.mem_univ _)
  have hcoeff_bd {y : ℕ → ℝ} (hy : y ∈ infiniteSimplex) :
      |∑ g : Fin (K0 + 1), y g.val * MvPolynomial.eval (projFin K0 y) (pderiv g f)| ≤ M1 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun g _ => ?_)
    rw [abs_mul, abs_of_nonneg (hy.1 g.val)]
    have hy1 : y g.val ≤ 1 := infiniteSimplex_le_one hy g.val
    have hbg : |MvPolynomial.eval (projFin K0 y) (pderiv g f)| ≤ |B1 g| := by
      rw [← Real.norm_eq_abs]; exact (hB1 g _ (hpf_cube hy)).trans (le_abs_self _)
    calc y g.val * |MvPolynomial.eval (projFin K0 y) (pderiv g f)|
        ≤ 1 * |B1 g| := mul_le_mul hy1 hbg (abs_nonneg _) zero_le_one
      _ = |B1 g| := one_mul _
  have hgen_bd {y : ℕ → ℝ} (hy : y ∈ infiniteSimplex) :
      |apInfGenerator α lam f y| ≤ M0 + α * M1 * meanLoad y := by
    unfold apInfGenerator
    refine (abs_add_le _ _).trans ?_
    have hd1 : |∑ g : Fin (K0 + 1), ∑ h' : Fin (K0 + 1),
        y g.val * ((if g = h' then (1 : ℝ) else 0) - y h'.val) *
          MvPolynomial.eval (projFin K0 y) (pderiv g (pderiv h' f))| ≤ M2 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun g _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun h' _ => ?_)
      rw [abs_mul, abs_mul, abs_of_nonneg (hy.1 g.val)]
      have hy1 : y g.val ≤ 1 := infiniteSimplex_le_one hy g.val
      have hdiff1 : |(if g = h' then (1 : ℝ) else 0) - y h'.val| ≤ 1 := by
        have h0 := hy.1 h'.val
        have h1 := infiniteSimplex_le_one hy h'.val
        split_ifs <;> rw [abs_le] <;> constructor <;> linarith
      have hb2 : |MvPolynomial.eval (projFin K0 y) (pderiv g (pderiv h' f))| ≤ |B2 g h'| := by
        rw [← Real.norm_eq_abs]; exact (hB2 g h' _ (hpf_cube hy)).trans (le_abs_self _)
      have hprod1 : y g.val * |(if g = h' then (1 : ℝ) else 0) - y h'.val| ≤ 1 := by
        calc y g.val * |(if g = h' then (1 : ℝ) else 0) - y h'.val|
            ≤ 1 * 1 := mul_le_mul hy1 hdiff1 (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      calc y g.val * |(if g = h' then (1 : ℝ) else 0) - y h'.val| *
            |MvPolynomial.eval (projFin K0 y) (pderiv g (pderiv h' f))|
          ≤ 1 * |B2 g h'| := mul_le_mul hprod1 hb2 (abs_nonneg _) zero_le_one
        _ = |B2 g h'| := one_mul _
    have hd2 : |∑ g : Fin (K0 + 1), apInfDrift α lam y g.val *
          MvPolynomial.eval (projFin K0 y) (pderiv g f)| ≤
        (α * (K0 : ℝ) + 2 * lam) * M1 + α * M1 * meanLoad y := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ g : Fin (K0 + 1),
          |apInfDrift α lam y g.val * MvPolynomial.eval (projFin K0 y) (pderiv g f)| ≤
            (α * meanLoad y + α * (K0 : ℝ) + 2 * lam) * |B1 g| := by
        intro g
        rw [abs_mul]
        have hb1 : |MvPolynomial.eval (projFin K0 y) (pderiv g f)| ≤ |B1 g| := by
          rw [← Real.norm_eq_abs]; exact (hB1 g _ (hpf_cube hy)).trans (le_abs_self _)
        have hdr : |apInfDrift α lam y g.val| ≤ α * meanLoad y + α * (K0 : ℝ) + 2 * lam := by
          unfold apInfDrift
          refine (abs_add_le _ _).trans ?_
          have hy1 : y g.val ≤ 1 := infiniteSimplex_le_one hy g.val
          have hgK0 : (g.val : ℝ) ≤ (K0 : ℝ) := by exact_mod_cast Nat.le_of_lt_succ g.is_lt
          have hsel : |α * (meanLoad y - (g.val : ℝ)) * y g.val| ≤
              α * meanLoad y + α * (K0 : ℝ) := by
            rw [abs_mul, abs_mul, abs_of_nonneg hα, abs_of_nonneg (hy.1 g.val)]
            have habs : |meanLoad y - (g.val : ℝ)| ≤ meanLoad y + (K0 : ℝ) := by
              refine (abs_sub _ _).trans ?_
              rw [abs_of_nonneg (meanLoad_nonneg hy.1), abs_of_nonneg (Nat.cast_nonneg _)]
              linarith
            calc α * |meanLoad y - (g.val : ℝ)| * y g.val
                ≤ α * (meanLoad y + (K0 : ℝ)) * 1 :=
                  mul_le_mul (mul_le_mul_of_nonneg_left habs hα) hy1 (hy.1 g.val)
                    (mul_nonneg hα (add_nonneg (meanLoad_nonneg hy.1) (Nat.cast_nonneg _)))
              _ = α * meanLoad y + α * (K0 : ℝ) := by ring
          have hmut : |lam * ((if g.val = 0 then (0 : ℝ) else y (g.val - 1)) - y g.val)| ≤
              2 * lam := by
            rw [abs_mul, abs_of_nonneg hlam]
            have hdiff2 : |(if g.val = 0 then (0 : ℝ) else y (g.val - 1)) - y g.val| ≤ 2 := by
              refine (abs_sub _ _).trans ?_
              have h1 : |if g.val = 0 then (0 : ℝ) else y (g.val - 1)| ≤ 1 := by
                split_ifs
                · simp
                · rw [abs_of_nonneg (hy.1 _)]; exact infiniteSimplex_le_one hy _
              have h2' : |y g.val| ≤ 1 := by
                rw [abs_of_nonneg (hy.1 _)]; exact infiniteSimplex_le_one hy _
              linarith
            nlinarith
          linarith
        exact mul_le_mul hdr hb1 (abs_nonneg _)
          (add_nonneg (add_nonneg (mul_nonneg hα (meanLoad_nonneg hy.1))
            (mul_nonneg hα (Nat.cast_nonneg _))) (by positivity))
      calc ∑ g : Fin (K0 + 1), |apInfDrift α lam y g.val *
              MvPolynomial.eval (projFin K0 y) (pderiv g f)|
          ≤ ∑ g : Fin (K0 + 1), (α * meanLoad y + α * (K0 : ℝ) + 2 * lam) * |B1 g| :=
            Finset.sum_le_sum fun g _ => hterm g
        _ = (α * meanLoad y + α * (K0 : ℝ) + 2 * lam) * M1 := by rw [← Finset.mul_sum]
        _ = (α * (K0 : ℝ) + 2 * lam) * M1 + α * M1 * meanLoad y := by ring
    dsimp only [M0]
    linarith
  obtain ⟨hS2_int, hS2_fin, _⟩ := ae_secondLoad_prod hlam hx h2 hLaw0 t
  have hS2_slice : ∀ᵐ w ∂apNeutralLaw lam x,
      Integrable (fun u : ℝ => secondLoad (w u.toNNReal)) (volume.restrict (Ioc (0 : ℝ) (t : ℝ))) ∧
        (∀ᵐ u ∂volume.restrict (Ioc (0 : ℝ) (t : ℝ)), FiniteSecondLoad (w u.toNNReal)) :=
    hS2_int.prod_right_ae.and (Measure.ae_ae_of_ae_prod hS2_fin)
  have hS2_w_int : Integrable (fun w : E =>
      ∫ u in (0 : ℝ)..(t : ℝ), secondLoad (w u.toNNReal)) (apNeutralLaw lam x) := by
    simpa only [intervalIntegral.integral_of_le t.coe_nonneg] using hS2_int.integral_prod_left
  let Ψtrue (w : E) : ℝ :=
    (MvPolynomial.eval (projFin K0 (w t)) f - MvPolynomial.eval (projFin K0 (w s)) f -
      ∫ u in (s : ℝ)..(t : ℝ), apInfGenerator α lam f (w u.toNNReal)) *
      h (fun j => w (r j))
  have hΨm : Measurable Ψtrue := by
    have hpf : Continuous (projFin K0) := continuous_pi fun i => continuous_apply i.val
    have hev (u : ℝ≥0) : Measurable fun w : E => MvPolynomial.eval (projFin K0 (w u)) f :=
      ((MvPolynomial.continuous_eval f).comp (hpf.comp (continuous_eval_const u))).measurable
    have hI : Measurable fun w : E =>
        ∫ u in (s : ℝ)..(t : ℝ), apInfGenerator α lam f (w u.toNNReal) := by
      have hfun : (fun w : E => ∫ u in (s : ℝ)..(t : ℝ), apInfGenerator α lam f (w u.toNNReal)) =
          fun w => ∫ u, apInfGenerator α lam f (w u.toNNReal)
            ∂(volume.restrict (Ioc (s : ℝ) (t : ℝ))) :=
        funext fun w => intervalIntegral.integral_of_le hstR
      rw [hfun]
      exact ((measurable_apInfGenerator α lam f).comp
        measurable_eval_uncurry).stronglyMeasurable.integral_prod_right'.measurable
    have hh : Measurable fun w : E => h (fun j => w (r j)) :=
      (h.continuous.comp (continuous_pi fun j => continuous_eval_const (r j))).measurable
    exact (((hev t).sub (hev s)).sub hI).mul hh
  have hΨcl (w : E) : Ψtrue (clampInfPath t w) = Ψtrue w := by
    dsimp only [Ψtrue]
    have ht1 : clampInfPath t w t = w t := congrArg w (min_self t)
    have hs1 : clampInfPath t w s = w s := congrArg w (min_eq_left hst)
    have hr1 : (fun j => clampInfPath t w (r j)) = fun j => w (r j) :=
      funext fun j => congrArg w (min_eq_left ((hr j).trans hst))
    have hI : (∫ u in (s : ℝ)..(t : ℝ), apInfGenerator α lam f (clampInfPath t w u.toNNReal)) =
        ∫ u in (s : ℝ)..(t : ℝ), apInfGenerator α lam f (w u.toNNReal) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le hstR] at hu
      have hut : u.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hu.2
      simp only [clampInfPath_apply, min_eq_left hut]
    rw [ht1, hs1, hr1, hI]
  change (∫ w, Ψtrue w ∂apInfLaw α lam x) = 0
  rw [apInfLaw_integral_of_clamped hα hlam hx h2 t hΨm hΨcl]
  let gTrunc (n : ℕ) (w : E) : ℝ :=
    let K := n + K0
    let hK : K0 ≤ K := Nat.le_add_left K0 n
    let fK := MvPolynomial.rename (embFin K0 K hK) f
    (MvPolynomial.eval (projFin K0 (w t)) f - MvPolynomial.eval (projFin K0 (w s)) f -
      ∫ u in (s : ℝ)..(t : ℝ), MvPolynomial.eval (projTail K (w u.toNNReal))
        (apTruncatedGenerator (K + 1) α lam fK)) *
      h (fun j => embedTail K (projTail K (w (r j)))) *
      apTruncatedDG (K + 1) α lam t (projTailPath K w)
  have hgZero (n : ℕ) : (∫ w, gTrunc n w ∂apNeutralLaw lam x) = 0 := by
    let K := n + K0
    have hK : K0 ≤ K := Nat.le_add_left K0 n
    let fK := MvPolynomial.rename (embFin K0 K hK) f
    let hKfun : (Fin m → Fin (K + 2) → ℝ) →ᵇ ℝ :=
      h.compContinuous ⟨fun z j => embedTail K (z j),
        continuous_pi fun j => (continuous_embedTail K).comp (continuous_apply j)⟩
    have hP0 := apNeutralLaw_map_projTail hlam hx h2 K
    obtain ⟨Pα, hPα⟩ := apTruncatedDiffusionLaw_exists hα hlam (projTail_mem_loadSimplex hx)
    have hmap := apTruncated_dawsonGirsanov_map hα hlam (projTail_mem_loadSimplex hx) hP0 hPα t
    let Φ (v : C(ℝ≥0, Fin (K + 2) → ℝ)) : ℝ :=
      (MvPolynomial.eval (v t) fK - MvPolynomial.eval (v s) fK -
        ∫ u in (s : ℝ)..(t : ℝ), MvPolynomial.eval (v u.toNNReal)
          (apTruncatedGenerator (K + 1) α lam fK)) * hKfun (fun j => v (r j))
    have hΦc : Continuous Φ := by
      have hIc : Continuous fun v : C(ℝ≥0, Fin (K + 2) → ℝ) =>
          ∫ u in (s : ℝ)..(t : ℝ), MvPolynomial.eval (v u.toNNReal)
            (apTruncatedGenerator (K + 1) α lam fK) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun (v : C(ℝ≥0, Fin (K + 2) → ℝ)) (u : ℝ) =>
            MvPolynomial.eval (v u.toNNReal) (apTruncatedGenerator (K + 1) α lam fK))
          ((MvPolynomial.continuous_eval (apTruncatedGenerator (K + 1) α lam fK)).comp
            (continuous_eval.comp
              (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd)))) _ _
      exact ((((MvPolynomial.continuous_eval fK).comp (continuous_eval_const t)).sub
        ((MvPolynomial.continuous_eval fK).comp (continuous_eval_const s))).sub hIc).mul
        (hKfun.continuous.comp (continuous_pi fun j => continuous_eval_const (r j)))
    have hΦcl (v : C(ℝ≥0, Fin (K + 2) → ℝ)) : Φ (clampTruncPath (K + 1) t v) = Φ v := by
      dsimp only [Φ]
      have ht1 : clampTruncPath (K + 1) t v t = v t := congrArg v (min_self t)
      have hs1 : clampTruncPath (K + 1) t v s = v s := congrArg v (min_eq_left hst)
      have hr1 : (fun j => clampTruncPath (K + 1) t v (r j)) = fun j => v (r j) :=
        funext fun j => congrArg v (min_eq_left ((hr j).trans hst))
      have hI : (∫ u in (s : ℝ)..(t : ℝ), MvPolynomial.eval (clampTruncPath (K + 1) t v u.toNNReal)
            (apTruncatedGenerator (K + 1) α lam fK)) =
          ∫ u in (s : ℝ)..(t : ℝ), MvPolynomial.eval (v u.toNNReal)
            (apTruncatedGenerator (K + 1) α lam fK) := by
        refine intervalIntegral.integral_congr fun u hu => ?_
        rw [Set.uIcc_of_le hstR] at hu
        have hut : u.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hu.2
        simp only [clampTruncPath_apply, min_eq_left hut]
      rw [ht1, hs1, hr1, hI]
    have hclK := (continuous_clampTruncPath (K + 1) t).measurable
    have hEqPα : (∫ w, gTrunc n w ∂apNeutralLaw lam x) = ∫ v, Φ v ∂Pα := by
      calc (∫ w, gTrunc n w ∂apNeutralLaw lam x)
          = ∫ w, Φ (projTailPath K w) * apTruncatedDG (K + 1) α lam t (projTailPath K w)
              ∂apNeutralLaw lam x := by
            refine integral_congr_ae (ae_of_all _ fun w => ?_)
            dsimp only [gTrunc, Φ, hKfun, BoundedContinuousFunction.compContinuous_apply,
              ContinuousMap.coe_mk, projTailPath]
            rw [eval_rename_embFin_projTail hK f (w t), eval_rename_embFin_projTail hK f (w s)]
        _ = ∫ v, Φ v * apTruncatedDG (K + 1) α lam t v
              ∂((apNeutralLaw lam x).map (projTailPath K)) :=
            (integral_map (continuous_projTailPath K).measurable.aemeasurable
              (hΦc.mul (continuous_apTruncatedDG_local (K + 1) α lam t)).aestronglyMeasurable).symm
        _ = ∫ v, Φ (clampTruncPath (K + 1) t v)
              ∂(((apNeutralLaw lam x).map (projTailPath K)).withDensity
                (fun v => ENNReal.ofReal (apTruncatedDG (K + 1) α lam t v))) := by
            rw [integral_withDensity_eq_integral_toReal_smul
              (continuous_apTruncatedDG_local (K + 1) α lam t).measurable.ennreal_ofReal
              (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
            refine integral_congr_ae (ae_of_all _ fun v => ?_)
            have hpos : 0 ≤ apTruncatedDG (K + 1) α lam t v := (Real.exp_pos _).le
            dsimp only
            rw [hΦcl v, smul_eq_mul, ENNReal.toReal_ofReal hpos, mul_comm]
        _ = ∫ v, Φ v ∂((((apNeutralLaw lam x).map (projTailPath K)).withDensity
              (fun v => ENNReal.ofReal (apTruncatedDG (K + 1) α lam t v))).map
              (clampTruncPath (K + 1) t)) :=
            (integral_map hclK.aemeasurable hΦc.aestronglyMeasurable).symm
        _ = ∫ v, Φ v ∂(Pα.map (clampTruncPath (K + 1) t)) := by rw [← hmap]
        _ = ∫ v, Φ v ∂Pα := by
            rw [integral_map hclK.aemeasurable hΦc.aestronglyMeasurable]
            simp_rw [hΦcl]
    rw [hEqPα]
    exact hPα.martingale fK s t hst m r hr hKfun
  let Cdg : ℝ := Real.exp (α / 2 * meanLoad x + α * lam / 2 * (t : ℝ))
  let dom (w : E) : ℝ :=
    ((2 * |Bf| + M0 * ((t : ℝ) - s)) + (2 * α * M1) *
      ∫ u in (0 : ℝ)..(t : ℝ), secondLoad (w u.toNNReal)) * ‖h‖ * Cdg
  have hdom_int : Integrable dom (apNeutralLaw lam x) :=
    (((integrable_const _).add (hS2_w_int.const_mul _)).mul_const ‖h‖).mul_const Cdg
  have hlim : Tendsto (fun n : ℕ => ∫ w, gTrunc n w ∂apNeutralLaw lam x)
      atTop (𝓝 (∫ w, Ψtrue w * apInfDG α lam t w ∂apNeutralLaw lam x)) := by
    refine tendsto_integral_of_dominated_convergence dom ?_ hdom_int ?_ ?_
    · intro n
      let K := n + K0
      have hK : K0 ≤ K := Nat.le_add_left K0 n
      let fK := MvPolynomial.rename (embFin K0 K hK) f
      have hpf : Continuous (projFin K0) := continuous_pi fun i => continuous_apply i.val
      have hIc : Continuous fun w : E => ∫ u in (s : ℝ)..(t : ℝ),
          MvPolynomial.eval (projTail K (w u.toNNReal))
            (apTruncatedGenerator (K + 1) α lam fK) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun (w : E) (u : ℝ) =>
            MvPolynomial.eval (projTail K (w u.toNNReal)) (apTruncatedGenerator (K + 1) α lam fK))
          ((MvPolynomial.continuous_eval (apTruncatedGenerator (K + 1) α lam fK)).comp
            ((continuous_projTail K).comp (continuous_eval.comp (continuous_fst.prodMk
              (continuous_real_toNNReal.comp continuous_snd))))) _ _
      have hhKc : Continuous fun w : E => h (fun j => embedTail K (projTail K (w (r j)))) :=
        h.continuous.comp (continuous_pi fun j =>
          (continuous_embedTail K).comp
            ((continuous_projTail K).comp (continuous_eval_const (r j))))
      exact (((((MvPolynomial.continuous_eval f).comp (hpf.comp (continuous_eval_const t))).sub
        ((MvPolynomial.continuous_eval f).comp (hpf.comp (continuous_eval_const s)))).sub hIc).mul
        hhKc).mul ((continuous_apTruncatedDG_local (K + 1) α lam t).comp
          (continuous_projTailPath K)) |>.aestronglyMeasurable
    · intro n
      let K := n + K0
      have hK : K0 ≤ K := Nat.le_add_left K0 n
      let fK := MvPolynomial.rename (embFin K0 K hK) f
      filter_upwards [hLaw0.mem_ae, apTruncatedDG_projTail_bound hα hlam hx h2 t, hS2_slice]
        with w hw hwb ⟨hwi, hwfin⟩
      have hst_sub : Ioc (s : ℝ) (t : ℝ) ⊆ Ioc (0 : ℝ) (t : ℝ) :=
        Ioc_subset_Ioc_left s.coe_nonneg
      have hwi_st : Integrable (fun u : ℝ => secondLoad (w u.toNNReal))
          (volume.restrict (Ioc (s : ℝ) (t : ℝ))) :=
        hwi.mono_measure (Measure.restrict_mono hst_sub le_rfl)
      have hwfin_st :
          ∀ᵐ u ∂volume.restrict (Ioc (s : ℝ) (t : ℝ)), FiniteSecondLoad (w u.toNNReal) :=
        ae_mono (Measure.restrict_mono hst_sub le_rfl) hwfin
      have hIbd : |∫ u in (s : ℝ)..(t : ℝ), MvPolynomial.eval (projTail K (w u.toNNReal))
            (apTruncatedGenerator (K + 1) α lam fK)| ≤
          M0 * ((t : ℝ) - s) + (2 * α * M1) *
            ∫ u in (0 : ℝ)..(t : ℝ), secondLoad (w u.toNNReal) := by
        rw [intervalIntegral.integral_of_le hstR]
        refine abs_integral_le_integral_abs.trans ?_
        have hpt : ∀ᵐ u ∂volume.restrict (Ioc (s : ℝ) (t : ℝ)),
            |MvPolynomial.eval (projTail K (w u.toNNReal))
              (apTruncatedGenerator (K + 1) α lam fK)| ≤
              M0 + (2 * α * M1) * secondLoad (w u.toNNReal) := by
          filter_upwards [hwfin_st] with u h2u
          have hy := hw u.toNNReal
          rw [eval_apTruncatedGenerator_rename_projTail hK α lam f hy]
          refine (abs_add_le _ _).trans ?_
          have h1 := hgen_bd hy
          have hml := meanLoad_le_secondLoad hy h2u
          have h2' : |α * (meanLoadFin (K + 1) (projTail K (w u.toNNReal)) -
                meanLoad (w u.toNNReal)) *
              ∑ g : Fin (K0 + 1), w u.toNNReal g.val *
                MvPolynomial.eval (projFin K0 (w u.toNNReal)) (pderiv g f)| ≤
              α * M1 * secondLoad (w u.toNNReal) := by
            rw [abs_mul, abs_mul, abs_of_nonneg hα]
            have hmb := meanLoadFin_projTail_bounds hy (h2u.finiteFirstLoad hy) K
            have hmn : 0 ≤ meanLoadFin (K + 1) (projTail K (w u.toNNReal)) :=
              meanLoadFin_nonneg (projTail_mem_loadSimplex hy)
            have hdiff : |meanLoadFin (K + 1) (projTail K (w u.toNNReal)) -
                meanLoad (w u.toNNReal)| ≤ secondLoad (w u.toNNReal) := by
              rw [abs_le]
              constructor <;> linarith [meanLoad_nonneg hy.1]
            calc α * |meanLoadFin (K + 1) (projTail K (w u.toNNReal)) - meanLoad (w u.toNNReal)| *
                  |∑ g : Fin (K0 + 1), w u.toNNReal g.val *
                    MvPolynomial.eval (projFin K0 (w u.toNNReal)) (pderiv g f)|
                ≤ α * secondLoad (w u.toNNReal) * M1 :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hdiff hα) (hcoeff_bd hy) (abs_nonneg _)
                    (mul_nonneg hα (secondLoad_nonneg hy.1))
              _ = α * M1 * secondLoad (w u.toNNReal) := by ring
          have h1' : α * M1 * meanLoad (w u.toNNReal) ≤ α * M1 * secondLoad (w u.toNNReal) :=
            mul_le_mul_of_nonneg_left hml (by positivity)
          linarith
        have hi_lhs : Integrable (fun u : ℝ => |MvPolynomial.eval (projTail K (w u.toNNReal))
            (apTruncatedGenerator (K + 1) α lam fK)|) (volume.restrict (Ioc (s : ℝ) (t : ℝ))) :=
          ((MvPolynomial.continuous_eval _).comp ((continuous_projTail K).comp
            (w.continuous.comp continuous_real_toNNReal))).abs.integrableOn_Ioc
        have hi_rhs : Integrable (fun u : ℝ => M0 + (2 * α * M1) * secondLoad (w u.toNNReal))
            (volume.restrict (Ioc (s : ℝ) (t : ℝ))) :=
          (integrable_const M0).add (hwi_st.const_mul _)
        calc (∫ u in Ioc (s : ℝ) (t : ℝ), |MvPolynomial.eval (projTail K (w u.toNNReal))
              (apTruncatedGenerator (K + 1) α lam fK)|)
            ≤ ∫ u in Ioc (s : ℝ) (t : ℝ), (M0 + (2 * α * M1) * secondLoad (w u.toNNReal)) :=
              integral_mono_ae hi_lhs hi_rhs hpt
          _ = (∫ _u in Ioc (s : ℝ) (t : ℝ), M0) +
                (2 * α * M1) * ∫ u in Ioc (s : ℝ) (t : ℝ), secondLoad (w u.toNNReal) := by
              rw [integral_add (integrable_const M0) (hwi_st.const_mul _), integral_const_mul]
          _ ≤ M0 * ((t : ℝ) - s) + (2 * α * M1) *
                ∫ u in (0 : ℝ)..(t : ℝ), secondLoad (w u.toNNReal) := by
              have hconst : (∫ _u in Ioc (s : ℝ) (t : ℝ), M0) = M0 * ((t : ℝ) - s) := by
                rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
                  ENNReal.toReal_ofReal (sub_nonneg.mpr hstR), mul_comm]
              have hmono : (∫ u in Ioc (s : ℝ) (t : ℝ), secondLoad (w u.toNNReal)) ≤
                  ∫ u in Ioc (0 : ℝ) (t : ℝ), secondLoad (w u.toNNReal) :=
                setIntegral_mono_set hwi (Eventually.of_forall fun u => secondLoad_nonneg (hw _).1)
                  (Eventually.of_forall fun u hu => hst_sub hu)
              rw [hconst, intervalIntegral.integral_of_le t.coe_nonneg]
              exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hmono (by positivity))
      have hbr : |MvPolynomial.eval (projFin K0 (w t)) f - MvPolynomial.eval (projFin K0 (w s)) f -
          ∫ u in (s : ℝ)..(t : ℝ), MvPolynomial.eval (projTail K (w u.toNNReal))
            (apTruncatedGenerator (K + 1) α lam fK)| ≤
          (2 * |Bf| + M0 * ((t : ℝ) - s)) + (2 * α * M1) *
            ∫ u in (0 : ℝ)..(t : ℝ), secondLoad (w u.toNNReal) := by
        have hft : |MvPolynomial.eval (projFin K0 (w t)) f| ≤ |Bf| := by
          rw [← Real.norm_eq_abs]; exact (hBf _ (hpf_cube (hw t))).trans (le_abs_self _)
        have hfs : |MvPolynomial.eval (projFin K0 (w s)) f| ≤ |Bf| := by
          rw [← Real.norm_eq_abs]; exact (hBf _ (hpf_cube (hw s))).trans (le_abs_self _)
        have hsub1 : |MvPolynomial.eval (projFin K0 (w t)) f -
            MvPolynomial.eval (projFin K0 (w s)) f| ≤ 2 * |Bf| := by
          refine (abs_sub _ _).trans ?_; linarith
        refine (abs_sub _ _).trans ?_
        linarith
      have hhb : |h (fun j => embedTail K (projTail K (w (r j))))| ≤ ‖h‖ := by
        simpa only [Real.norm_eq_abs] using h.norm_coe_le_norm _
      have hdom0 : 0 ≤ (2 * |Bf| + M0 * ((t : ℝ) - s)) + (2 * α * M1) *
          ∫ u in (0 : ℝ)..(t : ℝ), secondLoad (w u.toNNReal) := by
        have hI0 : 0 ≤ ∫ u in (0 : ℝ)..(t : ℝ), secondLoad (w u.toNNReal) :=
          intervalIntegral.integral_nonneg t.coe_nonneg fun u _ => secondLoad_nonneg (hw _).1
        have hts0 : 0 ≤ (t : ℝ) - s := sub_nonneg.mpr hstR
        positivity
      dsimp only [gTrunc, dom]
      rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (hwb K).1]
      exact mul_le_mul (mul_le_mul hbr hhb (abs_nonneg _) hdom0) (hwb K).2
        (hwb K).1.le (mul_nonneg hdom0 (norm_nonneg _))
    · filter_upwards [hLaw0.mem_ae, apTruncatedDG_projTail_tendsto_ae hα hlam hx h2 t, hS2_slice]
        with w hw hdg ⟨hwi, hwfin⟩
      have hst_sub : Ioc (s : ℝ) (t : ℝ) ⊆ Ioc (0 : ℝ) (t : ℝ) :=
        Ioc_subset_Ioc_left s.coe_nonneg
      have hwi_st : Integrable (fun u : ℝ => secondLoad (w u.toNNReal))
          (volume.restrict (Ioc (s : ℝ) (t : ℝ))) :=
        hwi.mono_measure (Measure.restrict_mono hst_sub le_rfl)
      have hwfin_st :
          ∀ᵐ u ∂volume.restrict (Ioc (s : ℝ) (t : ℝ)), FiniteSecondLoad (w u.toNNReal) :=
        ae_mono (Measure.restrict_mono hst_sub le_rfl) hwfin
      have hIlim : Tendsto (fun n : ℕ => ∫ u in (s : ℝ)..(t : ℝ),
            MvPolynomial.eval (projTail (n + K0) (w u.toNNReal))
              (apTruncatedGenerator (n + K0 + 1) α lam
                (MvPolynomial.rename (embFin K0 (n + K0) (Nat.le_add_left K0 n)) f)))
          atTop (𝓝 (∫ u in (s : ℝ)..(t : ℝ), apInfGenerator α lam f (w u.toNNReal))) := by
        simp_rw [intervalIntegral.integral_of_le hstR]
        refine tendsto_integral_of_dominated_convergence
          (fun u => M0 + (2 * α * M1) * secondLoad (w u.toNNReal)) ?_
          ((integrable_const M0).add (hwi_st.const_mul _)) ?_ ?_
        · intro n
          exact ((MvPolynomial.continuous_eval _).comp ((continuous_projTail (n + K0)).comp
            (w.continuous.comp continuous_real_toNNReal))).aestronglyMeasurable
        · intro n
          filter_upwards [hwfin_st] with u h2u
          have hy := hw u.toNNReal
          rw [Real.norm_eq_abs,
            eval_apTruncatedGenerator_rename_projTail (Nat.le_add_left K0 n) α lam f hy]
          refine (abs_add_le _ _).trans ?_
          have h1 := hgen_bd hy
          have hml := meanLoad_le_secondLoad hy h2u
          have hmb := meanLoadFin_projTail_bounds hy (h2u.finiteFirstLoad hy) (n + K0)
          have hmn : 0 ≤ meanLoadFin (n + K0 + 1) (projTail (n + K0) (w u.toNNReal)) :=
            meanLoadFin_nonneg (projTail_mem_loadSimplex hy)
          have hdiff : |meanLoadFin (n + K0 + 1) (projTail (n + K0) (w u.toNNReal)) -
              meanLoad (w u.toNNReal)| ≤ secondLoad (w u.toNNReal) := by
            rw [abs_le]; constructor <;> linarith [meanLoad_nonneg hy.1]
          have h2' : |α * (meanLoadFin (n + K0 + 1) (projTail (n + K0) (w u.toNNReal)) -
                meanLoad (w u.toNNReal)) *
              ∑ g : Fin (K0 + 1), w u.toNNReal g.val *
                MvPolynomial.eval (projFin K0 (w u.toNNReal)) (pderiv g f)| ≤
              α * M1 * secondLoad (w u.toNNReal) := by
            rw [abs_mul, abs_mul, abs_of_nonneg hα]
            calc α * |meanLoadFin (n + K0 + 1) (projTail (n + K0) (w u.toNNReal)) -
                    meanLoad (w u.toNNReal)| *
                  |∑ g : Fin (K0 + 1), w u.toNNReal g.val *
                    MvPolynomial.eval (projFin K0 (w u.toNNReal)) (pderiv g f)|
                ≤ α * secondLoad (w u.toNNReal) * M1 :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hdiff hα) (hcoeff_bd hy) (abs_nonneg _)
                    (mul_nonneg hα (secondLoad_nonneg hy.1))
              _ = α * M1 * secondLoad (w u.toNNReal) := by ring
          have h1' : α * M1 * meanLoad (w u.toNNReal) ≤ α * M1 * secondLoad (w u.toNNReal) :=
            mul_le_mul_of_nonneg_left hml (by positivity)
          linarith
        · filter_upwards [hwfin_st] with u h2u
          have hy := hw u.toNNReal
          have hrew : (fun n : ℕ => MvPolynomial.eval (projTail (n + K0) (w u.toNNReal))
              (apTruncatedGenerator (n + K0 + 1) α lam
                (MvPolynomial.rename (embFin K0 (n + K0) (Nat.le_add_left K0 n)) f))) =
              fun n => apInfGenerator α lam f (w u.toNNReal) +
                α * (meanLoadFin (n + K0 + 1) (projTail (n + K0) (w u.toNNReal)) -
                  meanLoad (w u.toNNReal)) *
                (∑ g : Fin (K0 + 1), w u.toNNReal g.val *
                  MvPolynomial.eval (projFin K0 (w u.toNNReal)) (pderiv g f)) :=
            funext fun n => eval_apTruncatedGenerator_rename_projTail (Nat.le_add_left K0 n)
              α lam f hy
          rw [hrew]
          have hml : Tendsto (fun n : ℕ =>
              meanLoadFin (n + K0 + 1) (projTail (n + K0) (w u.toNNReal)))
              atTop (𝓝 (meanLoad (w u.toNNReal))) :=
            (tendsto_meanLoadFin_projTail hy (h2u.finiteFirstLoad hy)).comp
              (tendsto_add_atTop_nat K0)
          have hsub0 : Tendsto (fun n : ℕ =>
              meanLoadFin (n + K0 + 1) (projTail (n + K0) (w u.toNNReal)) -
                meanLoad (w u.toNNReal)) atTop (𝓝 0) := by
            simpa only [sub_self] using
              hml.sub (tendsto_const_nhds (x := meanLoad (w u.toNNReal)))
          have hprod0 : Tendsto (fun n : ℕ =>
              α * (meanLoadFin (n + K0 + 1) (projTail (n + K0) (w u.toNNReal)) -
                meanLoad (w u.toNNReal)) *
              (∑ g : Fin (K0 + 1), w u.toNNReal g.val *
                MvPolynomial.eval (projFin K0 (w u.toNNReal)) (pderiv g f))) atTop (𝓝 0) := by
            simpa only [mul_zero, zero_mul] using (hsub0.const_mul α).mul_const _
          simpa only [add_zero] using tendsto_const_nhds.add hprod0
      have hhlim : Tendsto (fun n : ℕ =>
            h (fun j => embedTail (n + K0) (projTail (n + K0) (w (r j)))))
          atTop (𝓝 (h (fun j => w (r j)))) := by
        refine h.continuous.continuousAt.tendsto.comp ?_
        rw [tendsto_pi_nhds]
        intro j
        exact (tendsto_embedTail_projTail (w (r j))).comp (tendsto_add_atTop_nat K0)
      have hdg' : Tendsto (fun n : ℕ =>
            apTruncatedDG (n + K0 + 1) α lam t (projTailPath (n + K0) w))
          atTop (𝓝 (apInfDG α lam t w)) :=
        hdg.comp (tendsto_add_atTop_nat K0)
      exact ((tendsto_const_nhds.sub hIlim).mul hhlim).mul hdg'
  have hconst : Tendsto (fun n : ℕ => ∫ w, gTrunc n w ∂apNeutralLaw lam x) atTop (𝓝 0) := by
    simp_rw [hgZero]; exact tendsto_const_nhds
  exact tendsto_nhds_unique hlim hconst

theorem apInfLaw_isAPInfiniteSimplexLaw {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam)
    {x : ℕ → ℝ} (hx : x ∈ infiniteSimplex) (h2 : FiniteSecondLoad x) :
    IsAPInfiniteSimplexLaw α lam x (apInfLaw α lam x) where
  isProbabilityMeasure := apInfLaw_isProbabilityMeasure hα hlam hx h2
  start_ae := apInfLaw_start_ae hα hlam hx h2
  mem_ae := apInfLaw_mem_ae hα hlam hx h2
  meanLoad_ennreal_bound := apInfLaw_meanLoad_ennreal_bound hα hlam hx h2
  secondLoad_ennreal_bound := apInfLaw_secondLoad_ennreal_bound hα hlam hx h2
  martingale := apInfLaw_martingale hα hlam hx h2

theorem apInfLaw_zeroCoord_lower_absorbing_ae {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam)
    {x : ℕ → ℝ} (hx : x ∈ infiniteSimplex) (h2 : FiniteSecondLoad x) :
    ∀ᵐ w ∂apInfLaw α lam x, ∀ s t : ℝ≥0, s ≤ t → w s 0 = 0 → w t 0 = 0 := by
  let E := C(ℝ≥0, ℕ → ℝ)
  have hN : ∀ N : ℕ, ∀ᵐ w ∂apInfLaw α lam x,
      ∀ s t : ℝ≥0, s ≤ t → t ≤ (N : ℝ≥0) → w s 0 = 0 → w t 0 = 0 := by
    intro N
    let Au (u : ℝ≥0) : Set E := {w | apInfClickTime w ≤ (u : ℝ≥0∞) → w u 0 = 0}
    have hAum (u : ℝ≥0) : MeasurableSet (Au u) := by
      have heq : Au u = {w : E | apInfClickTime w ≤ (u : ℝ≥0∞)}ᶜ ∪ {w : E | w u 0 = 0} := by
        ext w; simp [Au, imp_iff_not_or]
      rw [heq]
      exact (measurable_apInfClickTime measurableSet_Iic).compl.union
        ((isClosed_eq ((continuous_apply 0).comp (continuous_eval_const u))
          continuous_const).measurableSet)
    have hAucl (u : ℝ≥0) (hu : u ≤ (N : ℝ≥0)) (w : E) :
        clampInfPath (N : ℝ≥0) w ∈ Au u ↔ w ∈ Au u := by
      change (apInfClickTime (clampInfPath (N : ℝ≥0) w) ≤ (u : ℝ≥0∞) →
          clampInfPath (N : ℝ≥0) w u 0 = 0) ↔
        (apInfClickTime w ≤ (u : ℝ≥0∞) → w u 0 = 0)
      rw [apInfClickTime_le_iff, apInfClickTime_le_iff, clampInfPath_apply, min_eq_left hu]
      refine imp_congr_left ?_
      constructor
      · rintro ⟨r, hr, h0⟩
        exact ⟨r, hr, by rwa [clampInfPath_apply, min_eq_left (hr.trans hu)] at h0⟩
      · rintro ⟨r, hr, h0⟩
        exact ⟨r, hr, by rwa [clampInfPath_apply, min_eq_left (hr.trans hu)]⟩
    let B : Set E := Au (N : ℝ≥0) ∩ ⋂ q : ℚ≥0, if (q : ℝ≥0) ≤ (N : ℝ≥0) then Au (q : ℝ≥0) else univ
    have hBm : MeasurableSet B := by
      refine (hAum _).inter (MeasurableSet.iInter fun q => ?_)
      split_ifs
      · exact hAum _
      · exact MeasurableSet.univ
    have hBpre : clampInfPath (N : ℝ≥0) ⁻¹' Bᶜ = Bᶜ := by
      rw [Set.preimage_compl]
      congr 1
      ext w
      simp only [Set.mem_preimage, B, Set.mem_inter_iff, Set.mem_iInter, hAucl _ le_rfl]
      refine and_congr_right fun _ => forall_congr' fun q => ?_
      split_ifs with hq
      · exact hAucl _ hq w
      · rfl
    have hcl := (continuous_clampInfPath (N : ℝ≥0)).measurable
    have hP0B : ∀ᵐ w ∂apNeutralLaw lam x, w ∈ B := by
      filter_upwards [apNeutralLaw_zeroCoord_lower_absorbing_ae hlam hx h2] with w hw
      refine ⟨fun hclN => ?_, mem_iInter.mpr fun q => ?_⟩
      · obtain ⟨r, hr, hr0⟩ := (apInfClickTime_le_iff w (N : ℝ≥0)).mp hclN
        exact hw r (N : ℝ≥0) hr hr0
      · split_ifs
        · intro hclq
          obtain ⟨r, hr, hr0⟩ := (apInfClickTime_le_iff w (q : ℝ≥0)).mp hclq
          exact hw r (q : ℝ≥0) hr hr0
        · trivial
    have hzero : apInfLaw α lam x Bᶜ = 0 := by
      calc apInfLaw α lam x Bᶜ
          = apInfLaw α lam x (clampInfPath (N : ℝ≥0) ⁻¹' Bᶜ) := by rw [hBpre]
        _ = ((apInfLaw α lam x).map (clampInfPath (N : ℝ≥0))) Bᶜ :=
            (Measure.map_apply hcl hBm.compl).symm
        _ = (((apNeutralLaw lam x).withDensity
              (fun w => ENNReal.ofReal (apInfDG α lam (N : ℝ≥0) w))).map
              (clampInfPath (N : ℝ≥0))) Bᶜ := by
            rw [apInfLaw_map_clampInfPath hα hlam hx h2 (N : ℝ≥0)]
        _ = ((apNeutralLaw lam x).withDensity
              (fun w => ENNReal.ofReal (apInfDG α lam (N : ℝ≥0) w))) Bᶜ := by
            rw [Measure.map_apply hcl hBm.compl, hBpre]
        _ = 0 := (withDensity_absolutelyContinuous _ _) (ae_iff.mp hP0B)
    have hBae : ∀ᵐ w ∂apInfLaw α lam x, w ∈ B := ae_iff.mpr hzero
    filter_upwards [hBae] with w hw s t hst htN hs0
    rcases eq_or_lt_of_le htN with rfl | hlt
    · exact hw.1 ((apInfClickTime_le_iff w (N : ℝ≥0)).mpr ⟨s, hst, hs0⟩)
    · have hcont : Continuous (fun u : ℝ≥0 => w u 0) := (continuous_apply 0).comp w.continuous
      by_contra hne
      have hpos : 0 < |w t 0| := abs_pos.mpr hne
      have ho : IsOpen {u : ℝ≥0 | 0 < |w u 0|} :=
        isOpen_lt continuous_const (continuous_abs.comp hcont)
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp ho t hpos
      let hi : ℝ := min ((N : ℝ)) ((t : ℝ) + δ)
      have hthi : (t : ℝ) < hi := lt_min (by exact_mod_cast hlt) (by linarith)
      obtain ⟨q, hqt, hqhi⟩ := exists_rat_btwn hthi
      have hq0 : 0 ≤ q := by
        have : (0 : ℝ) ≤ (q : ℝ) := le_trans t.coe_nonneg hqt.le
        exact_mod_cast this
      let qnn : ℚ≥0 := ⟨q, hq0⟩
      have hqnn_coe : ((qnn : ℝ≥0) : ℝ) = (q : ℝ) := rfl
      have hqN : (qnn : ℝ≥0) ≤ (N : ℝ≥0) := by
        rw [← NNReal.coe_le_coe, hqnn_coe]
        exact hqhi.le.trans (min_le_left _ _)
      have hsq : s ≤ (qnn : ℝ≥0) := hst.trans (by rw [← NNReal.coe_le_coe, hqnn_coe]; exact hqt.le)
      have hqzero : w (qnn : ℝ≥0) 0 = 0 := by
        have hmemq := mem_iInter.mp hw.2 qnn
        simp only [hqN, ↓reduceIte] at hmemq
        exact hmemq ((apInfClickTime_le_iff w (qnn : ℝ≥0)).mpr ⟨s, hsq, hs0⟩)
      have hdist : dist (qnn : ℝ≥0) t < δ := by
        rw [NNReal.dist_eq, hqnn_coe, abs_of_nonneg (sub_nonneg.mpr hqt.le)]
        have : (q : ℝ) < (t : ℝ) + δ := lt_of_lt_of_le hqhi (min_le_right _ _)
        linarith
      have hqpos : 0 < |w (qnn : ℝ≥0) 0| := hball hdist
      rw [hqzero, abs_zero] at hqpos
      exact lt_irrefl 0 hqpos
  filter_upwards [ae_all_iff.mpr hN] with w hw s t hst hs0
  obtain ⟨N, hNle⟩ := exists_nat_ge (t : ℝ)
  exact hw N s t hst (by rw [← NNReal.coe_le_coe]; exact hNle) hs0

theorem apInfLaw_markov {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam)
    {x : ℕ → ℝ} (hx : x ∈ infiniteSimplex) (h2 : FiniteSecondLoad x) (T S : ℝ≥0)
    {G : C(ℝ≥0, ℕ → ℝ) → ℝ≥0∞} (hG : Measurable G)
    {F : C(ℝ≥0, ℕ → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ w, G (clampInfPath T w) * F (clampInfPath S (shiftPath T w)) ∂apInfLaw α lam x =
      ∫⁻ w, G (clampInfPath T w) *
        (∫⁻ w', F (clampInfPath S w') ∂apInfLaw α lam (w T)) ∂apInfLaw α lam x := by
  have hLaw0 := apNeutralLaw_isAPInfiniteSimplexLaw hlam hx h2
  let E := C(ℝ≥0, ℕ → ℝ)
  let H (w : E) : ℝ≥0∞ := G (clampInfPath T w) * F (clampInfPath S (shiftPath T w))
  have hHm : Measurable H :=
    (hG.comp (continuous_clampInfPath T).measurable).mul
      (hF.comp ((continuous_clampInfPath S).comp (continuous_shiftPath T)).measurable)
  have hHcl (w : E) : H (clampInfPath (T + S) w) = H w := by
    dsimp only [H]
    have h1 : clampInfPath T (clampInfPath (T + S) w) = clampInfPath T w :=
      clampInfPath_of_le le_self_add w
    have h2' : clampInfPath S (shiftPath T (clampInfPath (T + S) w)) =
        clampInfPath S (shiftPath T w) := by
      ext u k
      simp only [clampInfPath_apply, shiftPath, ContinuousMap.coe_mk]
      have hle : T + min u S ≤ T + S := add_le_add le_rfl (min_le_right u S)
      rw [min_eq_left hle]
    rw [h1, h2']
  let F1 (w' : E) : ℝ≥0∞ := ENNReal.ofReal (apInfDG α lam S w') * F (clampInfPath S w')
  have hF1m : Measurable F1 :=
    (ENNReal.measurable_ofReal.comp (measurable_apInfDG α lam S)).mul
      (hF.comp (continuous_clampInfPath S).measurable)
  have hInner (y : ℕ → ℝ) :
      (∫⁻ w', F (clampInfPath S w') ∂apInfLaw α lam y) =
        ∫⁻ w', F1 w' ∂apNeutralLaw lam y := by
    by_cases hy : y ∈ infiniteSimplex ∧ FiniteSecondLoad y
    · have hclS := (continuous_clampInfPath S).measurable
      calc (∫⁻ w', F (clampInfPath S w') ∂apInfLaw α lam y)
          = ∫⁻ w', F w' ∂((apInfLaw α lam y).map (clampInfPath S)) :=
            (lintegral_map hF hclS).symm
        _ = ∫⁻ w', F w' ∂(((apNeutralLaw lam y).withDensity
              (fun w' => ENNReal.ofReal (apInfDG α lam S w'))).map (clampInfPath S)) := by
            rw [apInfLaw_map_clampInfPath hα hlam hy.1 hy.2 S]
        _ = ∫⁻ w', F (clampInfPath S w') ∂((apNeutralLaw lam y).withDensity
              (fun w' => ENNReal.ofReal (apInfDG α lam S w'))) :=
            lintegral_map hF hclS
        _ = ∫⁻ w', F1 w' ∂apNeutralLaw lam y :=
            lintegral_withDensity_eq_lintegral_mul _
              (ENNReal.measurable_ofReal.comp (measurable_apInfDG α lam S))
              (hF.comp hclS)
    · have h1 : apInfLaw α lam y = 0 := by
        classical
        unfold apInfLaw
        exact dite_eq_right (fun (h : 0 ≤ α ∧ 0 ≤ lam ∧ y ∈ infiniteSimplex ∧ FiniteSecondLoad y) =>
          hy ⟨h.2.2.1, h.2.2.2⟩)
      have h2' : apNeutralLaw lam y = 0 := by
        classical
        unfold apNeutralLaw
        exact dite_eq_right (fun (h : 0 ≤ lam ∧ y ∈ infiniteSimplex ∧ FiniteSecondLoad y) =>
          hy ⟨h.2.1, h.2.2⟩)
      rw [h1, h2', lintegral_zero_measure, lintegral_zero_measure]
  have hPhi_m : Measurable (fun y : ℕ → ℝ => ∫⁻ w', F (clampInfPath S w') ∂apInfLaw α lam y) := by
    simp_rw [hInner]
    exact measurable_apNeutralLaw_lintegral hlam hF1m
  have hLHS : (∫⁻ w, H w ∂apInfLaw α lam x) =
      ∫⁻ w, ENNReal.ofReal (apInfDG α lam (T + S) w) * H w ∂apNeutralLaw lam x := by
    have hclTS := (continuous_clampInfPath (T + S)).measurable
    calc (∫⁻ w, H w ∂apInfLaw α lam x)
        = ∫⁻ w, H (clampInfPath (T + S) w) ∂apInfLaw α lam x := by simp_rw [hHcl]
      _ = ∫⁻ w, H w ∂((apInfLaw α lam x).map (clampInfPath (T + S))) :=
          (lintegral_map hHm hclTS).symm
      _ = ∫⁻ w, H w ∂(((apNeutralLaw lam x).withDensity
            (fun w => ENNReal.ofReal (apInfDG α lam (T + S) w))).map (clampInfPath (T + S))) := by
          rw [apInfLaw_map_clampInfPath hα hlam hx h2 (T + S)]
      _ = ∫⁻ w, H (clampInfPath (T + S) w) ∂((apNeutralLaw lam x).withDensity
            (fun w => ENNReal.ofReal (apInfDG α lam (T + S) w))) :=
          lintegral_map hHm hclTS
      _ = ∫⁻ w, H w ∂((apNeutralLaw lam x).withDensity
            (fun w => ENNReal.ofReal (apInfDG α lam (T + S) w))) := by simp_rw [hHcl]
      _ = ∫⁻ w, ENNReal.ofReal (apInfDG α lam (T + S) w) * H w ∂apNeutralLaw lam x :=
          lintegral_withDensity_eq_lintegral_mul _
            (ENNReal.measurable_ofReal.comp (measurable_apInfDG α lam (T + S))) hHm
  let _ := hLaw0.isProbabilityMeasure
  obtain ⟨hS2_int, hS2_fin, _⟩ := ae_secondLoad_prod hlam hx h2 hLaw0 (T + S)
  have hCocycle_ae : ∀ᵐ w ∂apNeutralLaw lam x,
      apInfDG α lam (T + S) w = apInfDG α lam T w * apInfDG α lam S (shiftPath T w) := by
    have hSlice := hS2_int.prod_right_ae.and (Measure.ae_ae_of_ae_prod hS2_fin)
    filter_upwards [hLaw0.mem_ae, hSlice] with w hw ⟨hwi, hwfin⟩
    refine apInfDG_cocycle α lam T S ?_
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (T + S).coe_nonneg]
    refine hwi.mono' ((measurable_loadVariance.comp
      ((w.continuous.comp continuous_real_toNNReal).measurable)).aestronglyMeasurable) ?_
    filter_upwards [hwfin] with u h2u
    have hy := hw u.toNNReal
    rw [Real.norm_eq_abs, abs_of_nonneg (loadVariance_nonneg hy.1),
      loadVariance_eq_secondLoad_sub_sq hy h2u]
    nlinarith [sq_nonneg (meanLoad (w u.toNNReal))]
  let G1 (w : E) : ℝ≥0∞ := ENNReal.ofReal (apInfDG α lam T w) * G w
  have hG1m : Measurable G1 :=
    (ENNReal.measurable_ofReal.comp (measurable_apInfDG α lam T)).mul hG
  have hRHS_eq : (∫⁻ w, G (clampInfPath T w) *
        (∫⁻ w', F (clampInfPath S w') ∂apInfLaw α lam (w T)) ∂apInfLaw α lam x) =
      ∫⁻ w, G1 (clampInfPath T w) *
        (∫⁻ w', F1 w' ∂apNeutralLaw lam (w T)) ∂apNeutralLaw lam x := by
    let K (w : E) : ℝ≥0∞ :=
      G (clampInfPath T w) * (∫⁻ w', F (clampInfPath S w') ∂apInfLaw α lam (w T))
    have hKm : Measurable K :=
      (hG.comp (continuous_clampInfPath T).measurable).mul
        (hPhi_m.comp (continuous_eval_const T).measurable)
    have hKcl (w : E) : K (clampInfPath T w) = K w := by
      dsimp only [K]
      rw [clampInfPath_of_le le_rfl, clampInfPath_apply, min_self]
    have hclT := (continuous_clampInfPath T).measurable
    calc (∫⁻ w, K w ∂apInfLaw α lam x)
        = ∫⁻ w, K (clampInfPath T w) ∂apInfLaw α lam x := by simp_rw [hKcl]
      _ = ∫⁻ w, K w ∂((apInfLaw α lam x).map (clampInfPath T)) :=
          (lintegral_map hKm hclT).symm
      _ = ∫⁻ w, K w ∂(((apNeutralLaw lam x).withDensity
            (fun w => ENNReal.ofReal (apInfDG α lam T w))).map (clampInfPath T)) := by
          rw [apInfLaw_map_clampInfPath hα hlam hx h2 T]
      _ = ∫⁻ w, K (clampInfPath T w) ∂((apNeutralLaw lam x).withDensity
            (fun w => ENNReal.ofReal (apInfDG α lam T w))) :=
          lintegral_map hKm hclT
      _ = ∫⁻ w, K w ∂((apNeutralLaw lam x).withDensity
            (fun w => ENNReal.ofReal (apInfDG α lam T w))) := by simp_rw [hKcl]
      _ = ∫⁻ w, ENNReal.ofReal (apInfDG α lam T w) * K w ∂apNeutralLaw lam x :=
          lintegral_withDensity_eq_lintegral_mul _
            (ENNReal.measurable_ofReal.comp (measurable_apInfDG α lam T)) hKm
      _ = ∫⁻ w, G1 (clampInfPath T w) *
            (∫⁻ w', F1 w' ∂apNeutralLaw lam (w T)) ∂apNeutralLaw lam x := by
          refine lintegral_congr fun w => ?_
          dsimp only [K, G1]
          rw [apInfDG_clampInfPath, hInner (w T), mul_assoc]
  change (∫⁻ w, H w ∂apInfLaw α lam x) = _
  rw [hLHS, hRHS_eq, ← apNeutralLaw_markov hlam hx h2 T hG1m hF1m]
  refine lintegral_congr_ae ?_
  filter_upwards [hCocycle_ae] with w hw
  dsimp only [H, G1, F1]
  rw [hw, ENNReal.ofReal_mul (apInfDG_pos α lam T w).le, apInfDG_clampInfPath]
  ring

theorem apInfLaw_isAPMarkovFamily {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam) :
    IsAPMarkovFamily α lam (apInfLaw α lam) where
  law := fun _ hx h2 => apInfLaw_isAPInfiniteSimplexLaw hα hlam hx h2
  markov_click := fun x hx h2 T S => by
    let ET : Set C(ℝ≥0, ℕ → ℝ) := {w | (T : ℝ≥0∞) < apInfClickTime w}
    let ES : Set C(ℝ≥0, ℕ → ℝ) := {w | (S : ℝ≥0∞) < apInfClickTime w}
    let ETS : Set C(ℝ≥0, ℕ → ℝ) := {w | ((T + S : ℝ≥0) : ℝ≥0∞) < apInfClickTime w}
    have hETm : MeasurableSet ET := measurable_apInfClickTime measurableSet_Ioi
    have hESm : MeasurableSet ES := measurable_apInfClickTime measurableSet_Ioi
    have hETSm : MeasurableSet ETS := measurable_apInfClickTime measurableSet_Ioi
    have hcl_iff (U : ℝ≥0) (w : C(ℝ≥0, ℕ → ℝ)) :
        (U : ℝ≥0∞) < apInfClickTime (clampInfPath U w) ↔ (U : ℝ≥0∞) < apInfClickTime w := by
      simp only [← not_le, apInfClickTime_le_iff, clampInfPath_apply]
      refine not_congr ⟨?_, ?_⟩
      · rintro ⟨r, hr, h0⟩; exact ⟨r, hr, by rwa [min_eq_left hr] at h0⟩
      · rintro ⟨r, hr, h0⟩; exact ⟨r, hr, by rwa [min_eq_left hr]⟩
    have hm := apInfLaw_markov hα hlam hx h2 T S
      (measurable_one.indicator hETm) (measurable_one.indicator hESm)
    have hL : (∫⁻ w, ET.indicator (1 : C(ℝ≥0, ℕ → ℝ) → ℝ≥0∞) (clampInfPath T w) *
          ES.indicator 1 (clampInfPath S (shiftPath T w)) ∂apInfLaw α lam x) =
        apInfLaw α lam x ETS := by
      rw [← lintegral_indicator_one hETSm]
      refine lintegral_congr fun w => ?_
      have h1 : clampInfPath T w ∈ ET ↔ w ∈ ET := hcl_iff T w
      have h2' : clampInfPath S (shiftPath T w) ∈ ES ↔ shiftPath T w ∈ ES :=
        hcl_iff S (shiftPath T w)
      have h3 : w ∈ ETS ↔ w ∈ ET ∧ shiftPath T w ∈ ES := apInfClickTime_gt_add_iff T S w
      by_cases hw : w ∈ ETS
      · have ⟨ha, hb⟩ := h3.mp hw
        simp [hw, h1.mpr ha, h2'.mpr hb]
      · simp only [Set.indicator_of_notMem hw]
        by_cases ha : w ∈ ET
        · have hb : shiftPath T w ∉ ES := fun hb => hw (h3.mpr ⟨ha, hb⟩)
          simp [h1.mpr ha, show clampInfPath S (shiftPath T w) ∉ ES from fun h => hb (h2'.mp h)]
        · simp [show clampInfPath T w ∉ ET from fun h => ha (h1.mp h)]
    have hR : (∫⁻ w, ET.indicator (1 : C(ℝ≥0, ℕ → ℝ) → ℝ≥0∞) (clampInfPath T w) *
          (∫⁻ w', ES.indicator 1 (clampInfPath S w') ∂apInfLaw α lam (w T)) ∂apInfLaw α lam x) =
        ∫⁻ w in ET, apInfLaw α lam (w T) ES ∂apInfLaw α lam x := by
      rw [← lintegral_indicator hETm]
      refine lintegral_congr fun w => ?_
      have h1 : clampInfPath T w ∈ ET ↔ w ∈ ET := hcl_iff T w
      have hin : (∫⁻ w', ES.indicator (1 : C(ℝ≥0, ℕ → ℝ) → ℝ≥0∞) (clampInfPath S w')
            ∂apInfLaw α lam (w T)) = apInfLaw α lam (w T) ES := by
        rw [← lintegral_indicator_one hESm]
        refine lintegral_congr fun w' => ?_
        have h2' : clampInfPath S w' ∈ ES ↔ w' ∈ ES := hcl_iff S w'
        by_cases hw' : w' ∈ ES
        · simp [hw', h2'.mpr hw']
        · simp [hw', show clampInfPath S w' ∉ ES from fun h => hw' (h2'.mp h)]
      rw [hin]
      by_cases ha : w ∈ ET
      · simp [ha, h1.mpr ha]
      · simp [ha, show clampInfPath T w ∉ ET from fun h => ha (h1.mp h)]
    rw [← hL, ← hR]
    exact hm

end InfiniteLawConstruction

section ClickingAndStageA

theorem apInfLaw_sublevel_click {α lam R₂ : ℝ} (hα : 0 ≤ α) (hlam : 0 < lam) (hR₂ : 0 ≤ R₂) :
    ∃ T₂ : ℝ≥0, ∃ p₂ : ℝ, 0 < T₂ ∧ 0 < p₂ ∧
      ∀ x ∈ infiniteSimplex, FiniteSecondLoad x → secondLoad x ≤ R₂ →
        ENNReal.ofReal p₂ ≤ apInfLaw α lam x {w | apInfClickTime w ≤ (T₂ : ℝ≥0∞)} := by
  obtain ⟨T₂, hT₂, hunif⟩ := apNeutralLaw_uniform_click hlam
  let C1 : ℝ := Real.sqrt R₂ + lam * (T₂ : ℝ)
  let C2 : ℝ := R₂ + (2 * lam * Real.sqrt R₂ + lam) * (T₂ : ℝ) + lam ^ 2 * (T₂ : ℝ) ^ 2
  have hC1_nn : 0 ≤ C1 := by dsimp only [C1]; positivity
  have hC2_nn : 0 ≤ C2 := by dsimp only [C2]; positivity
  let M1 : ℝ := 4 * (C1 + 1)
  let M2 : ℝ := 4 * (C2 * (T₂ : ℝ) + 1)
  have hM1_pos : 0 < M1 := by dsimp only [M1]; linarith
  have hM2_pos : 0 < M2 := by
    have hCT : 0 ≤ C2 * (T₂ : ℝ) := by positivity
    dsimp only [M2]
    linarith
  let c : ℝ := Real.exp (-(α / 2) * M1 - (α ^ 2 / 4) * M2)
  have hc_pos : 0 < c := Real.exp_pos _
  refine ⟨T₂, c / 4, hT₂, by positivity, fun x hx h2 hR2x => ?_⟩
  let P0 := apNeutralLaw lam x
  have hLaw0 := apNeutralLaw_isAPInfiniteSimplexLaw hlam.le hx h2
  let _ := hLaw0.isProbabilityMeasure
  let E := C(ℝ≥0, ℕ → ℝ)
  have hmx_le : meanLoad x ≤ Real.sqrt R₂ :=
    Real.le_sqrt_of_sq_le ((meanLoad_sq_le_secondLoad hx h2).trans hR2x)
  let Eclick : Set E := {w | apInfClickTime w ≤ (T₂ : ℝ≥0∞)}
  have hEclick_m : MeasurableSet Eclick := measurable_apInfClickTime measurableSet_Iic
  have hEclick_pre : clampInfPath T₂ ⁻¹' Eclick = Eclick := by
    ext w
    change apInfClickTime (clampInfPath T₂ w) ≤ (T₂ : ℝ≥0∞) ↔ apInfClickTime w ≤ (T₂ : ℝ≥0∞)
    rw [apInfClickTime_le_iff, apInfClickTime_le_iff]
    constructor
    · rintro ⟨r, hr, h0⟩; exact ⟨r, hr, by rwa [clampInfPath_apply, min_eq_left hr] at h0⟩
    · rintro ⟨r, hr, h0⟩; exact ⟨r, hr, by rwa [clampInfPath_apply, min_eq_left hr]⟩
  let B1 : Set E := {w | M1 < meanLoad (w T₂)}
  have hB1_m : MeasurableSet B1 :=
    measurableSet_lt measurable_const
      (measurable_meanLoad.comp (continuous_eval_const T₂).measurable)
  have hB1_le : P0 B1 ≤ ENNReal.ofReal (1 / 4 : ℝ) := by
    have hmarkov : ENNReal.ofReal M1 * P0 B1 ≤ ∫⁻ w, ENNReal.ofReal (meanLoad (w T₂)) ∂P0 := by
      calc ENNReal.ofReal M1 * P0 B1
          = ∫⁻ _w in B1, ENNReal.ofReal M1 ∂P0 := by rw [setLIntegral_const]
        _ ≤ ∫⁻ w in B1, ENNReal.ofReal (meanLoad (w T₂)) ∂P0 :=
            setLIntegral_mono' hB1_m fun w hw => ENNReal.ofReal_le_ofReal hw.le
        _ ≤ ∫⁻ w, ENNReal.ofReal (meanLoad (w T₂)) ∂P0 := setLIntegral_le_lintegral _ _
    have hbd : ∫⁻ w, ENNReal.ofReal (meanLoad (w T₂)) ∂P0 ≤ ENNReal.ofReal (M1 / 4) := by
      refine (hLaw0.meanLoad_bound T₂).trans (ENNReal.ofReal_le_ofReal ?_)
      dsimp only [M1, C1]
      linarith
    have hM1ne0 : ENNReal.ofReal M1 ≠ 0 := (ENNReal.ofReal_pos.mpr hM1_pos).ne'
    have hM1neT : ENNReal.ofReal M1 ≠ ⊤ := ENNReal.ofReal_ne_top
    have hprod : ENNReal.ofReal M1 * P0 B1 ≤ ENNReal.ofReal M1 * ENNReal.ofReal (1 / 4 : ℝ) := by
      rw [← ENNReal.ofReal_mul hM1_pos.le, show M1 * (1 / 4 : ℝ) = M1 / 4 by ring]
      exact hmarkov.trans hbd
    exact (ENNReal.mul_le_mul_iff_right hM1ne0 hM1neT).mp hprod
  let J (w : E) : ℝ := ∫ u in (0 : ℝ)..(T₂ : ℝ), loadVariance (w u.toNNReal)
  have hJm : Measurable J := by
    have hfun : J = fun w => ∫ u, loadVariance (w u.toNNReal)
        ∂(volume.restrict (Ioc (0 : ℝ) (T₂ : ℝ))) :=
      funext fun w => intervalIntegral.integral_of_le T₂.coe_nonneg
    rw [hfun]
    exact (measurable_loadVariance.comp
      measurable_eval_uncurry).stronglyMeasurable.integral_prod_right'.measurable
  let B2 : Set E := {w | M2 < J w}
  have hB2_m : MeasurableSet B2 := measurableSet_lt measurable_const hJm
  have hB2_le : P0 B2 ≤ ENNReal.ofReal (1 / 4 : ℝ) := by
    obtain ⟨hS2_int, hS2_fin, hS2_lint⟩ := ae_secondLoad_prod hlam.le hx h2 hLaw0 T₂
    have hSlice := hS2_int.prod_right_ae.and (Measure.ae_ae_of_ae_prod hS2_fin)
    have hJ_le : ∫⁻ w, ENNReal.ofReal (J w) ∂P0 ≤ ENNReal.ofReal (M2 / 4) := by
      have hmono : (∫⁻ w, ENNReal.ofReal (J w) ∂P0) ≤
          ∫⁻ w, (∫⁻ u in Ioc (0 : ℝ) (T₂ : ℝ), ENNReal.ofReal (secondLoad (w u.toNNReal))) ∂P0 := by
        refine lintegral_mono_ae ?_
        filter_upwards [hLaw0.mem_ae, hSlice] with w hw ⟨hwi, hwfin⟩
        have hlv_int : Integrable (fun u : ℝ => loadVariance (w u.toNNReal))
            (volume.restrict (Ioc (0 : ℝ) (T₂ : ℝ))) := by
          refine hwi.mono' ((measurable_loadVariance.comp
            (w.continuous.comp continuous_real_toNNReal).measurable).aestronglyMeasurable) ?_
          filter_upwards [hwfin] with u h2u
          have hy := hw u.toNNReal
          rw [Real.norm_eq_abs, abs_of_nonneg (loadVariance_nonneg hy.1),
            loadVariance_eq_secondLoad_sub_sq hy h2u]
          nlinarith [sq_nonneg (meanLoad (w u.toNNReal))]
        dsimp only [J]
        rw [intervalIntegral.integral_of_le T₂.coe_nonneg,
          ofReal_integral_eq_lintegral_ofReal hlv_int
            (Eventually.of_forall fun u => loadVariance_nonneg (hw _).1)]
        refine lintegral_mono_ae ?_
        filter_upwards [hwfin] with u h2u
        refine ENNReal.ofReal_le_ofReal ?_
        rw [loadVariance_eq_secondLoad_sub_sq (hw u.toNNReal) h2u]
        nlinarith [sq_nonneg (meanLoad (w u.toNNReal))]
      refine hmono.trans (hS2_lint.trans (ENNReal.ofReal_le_ofReal ?_))
      have hC2le : secondLoad x + (2 * lam * meanLoad x + lam) * (T₂ : ℝ) +
          lam ^ 2 * (T₂ : ℝ) ^ 2 ≤ C2 := by
        dsimp only [C2]
        have hmul : 2 * lam * meanLoad x * (T₂ : ℝ) ≤ 2 * lam * Real.sqrt R₂ * (T₂ : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hmx_le (by positivity)) T₂.coe_nonneg
        linarith
      have hmul2 := mul_le_mul_of_nonneg_right hC2le T₂.coe_nonneg
      dsimp only [M2]
      linarith
    have hmarkov : ENNReal.ofReal M2 * P0 B2 ≤ ∫⁻ w, ENNReal.ofReal (J w) ∂P0 := by
      calc ENNReal.ofReal M2 * P0 B2
          = ∫⁻ _w in B2, ENNReal.ofReal M2 ∂P0 := by rw [setLIntegral_const]
        _ ≤ ∫⁻ w in B2, ENNReal.ofReal (J w) ∂P0 :=
            setLIntegral_mono' hB2_m fun w hw => ENNReal.ofReal_le_ofReal hw.le
        _ ≤ ∫⁻ w, ENNReal.ofReal (J w) ∂P0 := setLIntegral_le_lintegral _ _
    have hM2ne0 : ENNReal.ofReal M2 ≠ 0 := (ENNReal.ofReal_pos.mpr hM2_pos).ne'
    have hM2neT : ENNReal.ofReal M2 ≠ ⊤ := ENNReal.ofReal_ne_top
    have hprod : ENNReal.ofReal M2 * P0 B2 ≤ ENNReal.ofReal M2 * ENNReal.ofReal (1 / 4 : ℝ) := by
      rw [← ENNReal.ofReal_mul hM2_pos.le, show M2 * (1 / 4 : ℝ) = M2 / 4 by ring]
      exact hmarkov.trans hJ_le
    exact (ENNReal.mul_le_mul_iff_right hM2ne0 hM2neT).mp hprod
  let G : Set E := Eclick ∩ (B1ᶜ ∩ B2ᶜ)
  have hGm : MeasurableSet G := hEclick_m.inter (hB1_m.compl.inter hB2_m.compl)
  have hG_ge : ENNReal.ofReal (1 / 4 : ℝ) ≤ P0 G := by
    have hsub : Eclick ⊆ G ∪ (B1 ∪ B2) := by
      intro w hw
      by_cases h1 : w ∈ B1
      · exact Or.inr (Or.inl h1)
      · by_cases h2' : w ∈ B2
        · exact Or.inr (Or.inr h2')
        · exact Or.inl ⟨hw, h1, h2'⟩
    have hsum : ENNReal.ofReal (3 / 4 : ℝ) ≤ P0 G + P0 B1 + P0 B2 := by
      calc ENNReal.ofReal (3 / 4 : ℝ)
          ≤ P0 Eclick := hunif x hx h2
        _ ≤ P0 (G ∪ (B1 ∪ B2)) := measure_mono hsub
        _ ≤ P0 G + P0 (B1 ∪ B2) := measure_union_le _ _
        _ ≤ P0 G + (P0 B1 + P0 B2) := add_le_add le_rfl (measure_union_le _ _)
        _ = P0 G + P0 B1 + P0 B2 := (add_assoc _ _ _).symm
    have hsum2 : ENNReal.ofReal (3 / 4 : ℝ) ≤ P0 G + ENNReal.ofReal (1 / 2 : ℝ) := by
      have h12 : ENNReal.ofReal (1 / 4 : ℝ) + ENNReal.ofReal (1 / 4 : ℝ) =
          ENNReal.ofReal (1 / 2 : ℝ) := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
      calc ENNReal.ofReal (3 / 4 : ℝ)
          ≤ P0 G + (P0 B1 + P0 B2) := by rwa [add_assoc] at hsum
        _ ≤ P0 G + (ENNReal.ofReal (1 / 4 : ℝ) + ENNReal.ofReal (1 / 4 : ℝ)) :=
            add_le_add le_rfl (add_le_add hB1_le hB2_le)
        _ = P0 G + ENNReal.ofReal (1 / 2 : ℝ) := by rw [h12]
    have hreal := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩) hsum2
    rw [ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by norm_num)] at hreal
    calc ENNReal.ofReal (1 / 4 : ℝ)
        ≤ ENNReal.ofReal (P0 G).toReal := ENNReal.ofReal_le_ofReal (by linarith)
      _ = P0 G := ENNReal.ofReal_toReal (measure_ne_top _ _)
  have hlow_ae : ∀ᵐ w ∂P0, w ∈ G → ENNReal.ofReal c ≤ ENNReal.ofReal (apInfDG α lam T₂ w) := by
    filter_upwards [hLaw0.start_ae, hLaw0.mem_ae] with w hw0 hwmem hwG
    refine ENNReal.ofReal_le_ofReal ?_
    unfold apInfDG
    refine Real.exp_le_exp.mpr ?_
    have hM1le : meanLoad (w T₂) ≤ M1 := not_lt.mp hwG.2.1
    have hM2le : J w ≤ M2 := not_lt.mp hwG.2.2
    have hM0nn : 0 ≤ meanLoad (w 0) := by rw [hw0]; exact meanLoad_nonneg hx.1
    have hlamT : 0 ≤ α * lam / 2 * (T₂ : ℝ) := by positivity
    have h1 : -(α / 2) * M1 ≤ -(α / 2) * (meanLoad (w T₂) - meanLoad (w 0)) := by nlinarith
    have h2' : -(α ^ 2 / 4) * M2 ≤ -(α ^ 2 / 4) * J w := by
      have : 0 ≤ α ^ 2 / 4 := by positivity
      nlinarith
    dsimp only [J] at h2'
    linarith
  have hclT := (continuous_clampInfPath T₂).measurable
  have hPα_eq : apInfLaw α lam x Eclick =
      ∫⁻ w in Eclick, ENNReal.ofReal (apInfDG α lam T₂ w) ∂P0 := by
    calc apInfLaw α lam x Eclick
        = apInfLaw α lam x (clampInfPath T₂ ⁻¹' Eclick) := by rw [hEclick_pre]
      _ = ((apInfLaw α lam x).map (clampInfPath T₂)) Eclick :=
          (Measure.map_apply hclT hEclick_m).symm
      _ = ((P0.withDensity (fun w => ENNReal.ofReal (apInfDG α lam T₂ w))).map
            (clampInfPath T₂)) Eclick := by
          rw [apInfLaw_map_clampInfPath hα hlam.le hx h2 T₂]
      _ = (P0.withDensity (fun w => ENNReal.ofReal (apInfDG α lam T₂ w))) Eclick := by
          rw [Measure.map_apply hclT hEclick_m, hEclick_pre]
      _ = ∫⁻ w in Eclick, ENNReal.ofReal (apInfDG α lam T₂ w) ∂P0 :=
          withDensity_apply _ hEclick_m
  rw [hPα_eq]
  calc ENNReal.ofReal (c / 4)
      = ENNReal.ofReal c * ENNReal.ofReal (1 / 4 : ℝ) := by
        rw [← ENNReal.ofReal_mul hc_pos.le]; ring_nf
    _ ≤ ENNReal.ofReal c * P0 G := mul_le_mul_right hG_ge _
    _ = ∫⁻ _w in G, ENNReal.ofReal c ∂P0 := by rw [setLIntegral_const]
    _ ≤ ∫⁻ w in G, ENNReal.ofReal (apInfDG α lam T₂ w) ∂P0 := setLIntegral_mono_ae' hGm hlow_ae
    _ ≤ ∫⁻ w in Eclick, ENNReal.ofReal (apInfDG α lam T₂ w) ∂P0 :=
        lintegral_mono_set fun _ hw => hw.1

theorem apInfLaw_stageA_product_bound {α lam : ℝ} (hα : 0 < α) (hlam : 0 ≤ lam)
    {x : ℕ → ℝ} (hx : x ∈ infiniteSimplex) (h2 : FiniteSecondLoad x) :
    ∃ tstar : ℝ≥0, tstar ≤ 1 ∧
      ENNReal.ofReal (3 / 4 : ℝ) ≤
        apInfLaw α lam x {w | w tstar 0 * meanLoad (w tstar) ≤ 4 * (1 + lam) / α} := by
  let P := apInfLaw α lam x
  have hLaw := apInfLaw_isAPInfiniteSimplexLaw hα.le hlam hx h2
  let _ := hLaw.isProbabilityMeasure
  let E := C(ℝ≥0, ℕ → ℝ)
  have hm := hLaw.martingale 0 (MvPolynomial.X 0) 0 1 zero_le 0 Fin.elim0 (fun j => Fin.elim0 j)
    (BoundedContinuousFunction.const _ 1)
  simp only [BoundedContinuousFunction.const_apply, mul_one, NNReal.coe_zero, NNReal.coe_one] at hm
  have hev0 (y : ℕ → ℝ) : MvPolynomial.eval (projFin 0 y) (MvPolynomial.X 0) = y 0 := by
    simp [projFin]
  have hgen0 (y : ℕ → ℝ) :
      apInfGenerator α lam (MvPolynomial.X (0 : Fin 1)) y = α * (y 0 * meanLoad y) - lam * y 0 := by
    unfold apInfGenerator apInfDrift
    change (∑ g : Fin 1, ∑ h : Fin 1,
        y g.val * ((if g = h then (1 : ℝ) else 0) - y h.val) *
          MvPolynomial.eval (projFin 0 y) (pderiv g (pderiv h (MvPolynomial.X 0)))) +
      ∑ g : Fin 1,
        (α * (meanLoad y - (g.val : ℝ)) * y g.val +
          lam * ((if g.val = 0 then 0 else y (g.val - 1)) - y g.val)) *
          MvPolynomial.eval (projFin 0 y) (pderiv g (MvPolynomial.X 0)) = _
    simp only [Fin.sum_univ_one, Fin.val_zero, ↓reduceIte, pderiv_X_self, pderiv_one, map_zero,
      mul_zero, zero_add, map_one, mul_one, Nat.cast_zero, sub_zero, zero_sub]
    ring
  simp_rw [hev0, hgen0] at hm
  obtain ⟨hS2_int, hS2_fin, _⟩ := ae_secondLoad_prod hlam hx h2 hLaw 1
  have hProd_int : Integrable (fun p : E × ℝ => p.1 p.2.toNNReal 0 * meanLoad (p.1 p.2.toNNReal))
      (P.prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    have hpm : ∀ᵐ p : E × ℝ ∂(P.prod (volume.restrict (Ioc (0 : ℝ) 1))),
        ∀ u : ℝ≥0, p.1 u ∈ infiniteSimplex :=
      Measure.quasiMeasurePreserving_fst.ae hLaw.mem_ae
    refine hS2_int.mono' ((((measurable_pi_apply 0).comp measurable_eval_uncurry).mul
      (measurable_meanLoad.comp measurable_eval_uncurry)).aestronglyMeasurable) ?_
    filter_upwards [hpm, hS2_fin] with p hp h2p
    have hy := hp p.2.toNNReal
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hy.1 0) (meanLoad_nonneg hy.1))]
    calc p.1 p.2.toNNReal 0 * meanLoad (p.1 p.2.toNNReal)
        ≤ 1 * meanLoad (p.1 p.2.toNNReal) :=
          mul_le_mul_of_nonneg_right (infiniteSimplex_le_one hy 0) (meanLoad_nonneg hy.1)
      _ = meanLoad (p.1 p.2.toNNReal) := one_mul _
      _ ≤ secondLoad (p.1 p.2.toNNReal) := meanLoad_le_secondLoad hy h2p
  have hProd_x0 : Integrable (fun p : E × ℝ => lam * p.1 p.2.toNNReal 0)
      (P.prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    have hpm : ∀ᵐ p : E × ℝ ∂(P.prod (volume.restrict (Ioc (0 : ℝ) 1))),
        ∀ u : ℝ≥0, p.1 u ∈ infiniteSimplex :=
      Measure.quasiMeasurePreserving_fst.ae hLaw.mem_ae
    refine Integrable.of_bound
      (measurable_const.mul ((measurable_pi_apply 0).comp
        measurable_eval_uncurry)).aestronglyMeasurable lam ?_
    filter_upwards [hpm] with p hp
    have hy := hp p.2.toNNReal
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hlam (hy.1 0))]
    nlinarith [infiniteSimplex_le_one hy 0]
  have hInt_prod_w : Integrable (fun w : E =>
      ∫ u in (0 : ℝ)..(1 : ℝ), α * (w u.toNNReal 0 * meanLoad (w u.toNNReal))) P := by
    simpa only [intervalIntegral.integral_of_le zero_le_one] using
      (hProd_int.const_mul α).integral_prod_left
  have hInt_lam_w : Integrable (fun w : E =>
      ∫ u in (0 : ℝ)..(1 : ℝ), lam * w u.toNNReal 0) P := by
    simpa only [intervalIntegral.integral_of_le zero_le_one] using hProd_x0.integral_prod_left
  have hInt_end (u : ℝ≥0) : Integrable (fun w : E => w u 0) P := by
    refine Integrable.of_bound
      ((continuous_apply 0).comp (continuous_eval_const u)).aestronglyMeasurable 1 ?_
    filter_upwards [hLaw.mem_ae] with w hw
    rw [Real.norm_eq_abs, abs_of_nonneg ((hw u).1 0)]
    exact infiniteSimplex_le_one (hw u) 0
  have hSplit : ∀ᵐ w ∂P,
      (∫ u in (0 : ℝ)..(1 : ℝ), (α * (w u.toNNReal 0 * meanLoad (w u.toNNReal)) -
        lam * w u.toNNReal 0)) =
      (∫ u in (0 : ℝ)..(1 : ℝ), α * (w u.toNNReal 0 * meanLoad (w u.toNNReal))) -
        (∫ u in (0 : ℝ)..(1 : ℝ), lam * w u.toNNReal 0) := by
    filter_upwards [(hProd_int.const_mul α).prod_right_ae, hProd_x0.prod_right_ae] with w hw1 hw2
    exact intervalIntegral.integral_sub
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hw1)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hw2)
  have hEq0 : (∫ w, (w 1 0 - w 0 0 -
        ((∫ u in (0 : ℝ)..(1 : ℝ), α * (w u.toNNReal 0 * meanLoad (w u.toNNReal))) -
          (∫ u in (0 : ℝ)..(1 : ℝ), lam * w u.toNNReal 0))) ∂P) = 0 := by
    refine (integral_congr_ae ?_).trans hm
    filter_upwards [hSplit] with w hw
    rw [hw]
  have hInt_end_sub : Integrable (fun w : E => w 1 0 - w 0 0) P := (hInt_end 1).sub (hInt_end 0)
  have hInt_rhs_sub : Integrable (fun w : E =>
      (∫ u in (0 : ℝ)..(1 : ℝ), α * (w u.toNNReal 0 * meanLoad (w u.toNNReal))) -
        (∫ u in (0 : ℝ)..(1 : ℝ), lam * w u.toNNReal 0)) P :=
    hInt_prod_w.sub hInt_lam_w
  rw [integral_sub hInt_end_sub hInt_rhs_sub,
    integral_sub (hInt_end 1) (hInt_end 0), integral_sub hInt_prod_w hInt_lam_w] at hEq0
  have hEnd_le : (∫ w, w 1 0 ∂P) - (∫ w, w 0 0 ∂P) ≤ 1 := by
    have h1 : (∫ w, w 1 0 ∂P) ≤ 1 := by
      calc (∫ w, w 1 0 ∂P)
          ≤ ∫ _w, (1 : ℝ) ∂P := integral_mono_ae (hInt_end 1) (integrable_const 1)
            (hLaw.mem_ae.mono fun w hw => infiniteSimplex_le_one (hw 1) 0)
        _ = 1 := by simp
    have h0 : 0 ≤ ∫ w, w 0 0 ∂P :=
      integral_nonneg_of_ae (hLaw.mem_ae.mono fun w hw => (hw 0).1 0)
    linarith
  have hLam_le : (∫ w, (∫ u in (0 : ℝ)..(1 : ℝ), lam * w u.toNNReal 0) ∂P) ≤ lam := by
    calc (∫ w, (∫ u in (0 : ℝ)..(1 : ℝ), lam * w u.toNNReal 0) ∂P)
        ≤ ∫ _w, lam ∂P := by
          refine integral_mono_ae hInt_lam_w (integrable_const lam) ?_
          filter_upwards [hLaw.mem_ae] with w hw
          calc (∫ u in (0 : ℝ)..(1 : ℝ), lam * w u.toNNReal 0)
              ≤ ∫ _u in (0 : ℝ)..(1 : ℝ), lam := by
                refine intervalIntegral.integral_mono_on zero_le_one
                  ((continuous_const.mul ((continuous_apply 0).comp
                    (w.continuous.comp continuous_real_toNNReal))).intervalIntegrable _ _)
                  intervalIntegrable_const fun u _ => by
                    nlinarith [infiniteSimplex_le_one (hw u.toNNReal) 0]
            _ = lam := by simp
      _ = lam := by simp
  have hAlpha_le : (∫ w, (∫ u in (0 : ℝ)..(1 : ℝ),
        α * (w u.toNNReal 0 * meanLoad (w u.toNNReal))) ∂P) ≤ 1 + lam := by
    linarith
  have hSwap : (∫ u in Ioc (0 : ℝ) 1, ∫ w, w u.toNNReal 0 * meanLoad (w u.toNNReal) ∂P) ≤
      (1 + lam) / α := by
    have h1 : α * (∫ w, (∫ u in Ioc (0 : ℝ) 1, w u.toNNReal 0 * meanLoad (w u.toNNReal)) ∂P) ≤
        1 + lam := by
      rw [← integral_const_mul]
      have hcongr : (∫ w, α * (∫ u in Ioc (0 : ℝ) 1, w u.toNNReal 0 * meanLoad (w u.toNNReal)) ∂P) =
          ∫ w, (∫ u in (0 : ℝ)..(1 : ℝ), α * (w u.toNNReal 0 * meanLoad (w u.toNNReal))) ∂P := by
        refine integral_congr_ae (ae_of_all _ fun w => ?_)
        dsimp only
        rw [intervalIntegral.integral_of_le zero_le_one, integral_const_mul]
      rwa [hcongr]
    rw [integral_integral_swap hProd_int] at h1
    exact (le_div_iff₀ hα).mpr (by linarith)
  have hex : ∃ u ∈ Ioc (0 : ℝ) 1,
      (∫ w, w u.toNNReal 0 * meanLoad (w u.toNNReal) ∂P) ≤ (1 + lam) / α := by
    by_contra hnot
    push Not at hnot
    let g (u : ℝ) : ℝ := ∫ w, w u.toNNReal 0 * meanLoad (w u.toNNReal) ∂P
    have hg_int : Integrable g (volume.restrict (Ioc (0 : ℝ) 1)) := hProd_int.integral_prod_right
    have hdiff_int : Integrable (fun u => g u - (1 + lam) / α) (volume.restrict (Ioc (0 : ℝ) 1)) :=
      hg_int.sub (integrable_const _)
    have hpos_int : 0 < ∫ u in Ioc (0 : ℝ) 1, (g u - (1 + lam) / α) := by
      rw [integral_pos_iff_support_of_nonneg_ae]
      · have hsub : Ioc (0 : ℝ) 1 ⊆ Function.support (fun u => g u - (1 + lam) / α) := fun u hu =>
          ne_of_gt (sub_pos.mpr (hnot u hu))
        have hvol : 0 < (volume.restrict (Ioc (0 : ℝ) 1)) (Ioc (0 : ℝ) 1) := by
          rw [Measure.restrict_apply_self, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one]
          exact zero_lt_one
        exact lt_of_lt_of_le hvol (measure_mono hsub)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        exact (sub_pos.mpr (hnot u hu)).le
      · exact hdiff_int
    rw [integral_sub hg_int (integrable_const _), setIntegral_const, smul_eq_mul, Measure.real_def,
      Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one, one_mul] at hpos_int
    linarith
  obtain ⟨u, huI, huLe⟩ := hex
  let tstar : ℝ≥0 := u.toNNReal
  have htstar_le : tstar ≤ 1 := Real.toNNReal_le_iff_le_coe.mpr (by simpa using huI.2)
  refine ⟨tstar, htstar_le, ?_⟩
  let M : ℝ := 4 * (1 + lam) / α
  have hMpos : 0 < M := by dsimp only [M]; positivity
  let B : Set E := {w | M < w tstar 0 * meanLoad (w tstar)}
  have h0m : Measurable fun w : E => w tstar 0 :=
    (measurable_pi_apply 0).comp (continuous_eval_const tstar).measurable
  have hmm : Measurable fun w : E => meanLoad (w tstar) :=
    measurable_meanLoad.comp (continuous_eval_const tstar).measurable
  have hprod_m : Measurable fun w : E => w tstar 0 * meanLoad (w tstar) := h0m.mul hmm
  have hBm : MeasurableSet B := measurableSet_lt measurable_const hprod_m
  have hB_le : P B ≤ ENNReal.ofReal (1 / 4 : ℝ) := by
    have hP_int_t : Integrable (fun w : E => w tstar 0 * meanLoad (w tstar)) P := by
      have hlint : ∫⁻ w, ‖w tstar 0 * meanLoad (w tstar)‖ₑ ∂P < ⊤ := by
        calc ∫⁻ w, ‖w tstar 0 * meanLoad (w tstar)‖ₑ ∂P
            ≤ ∫⁻ w, ENNReal.ofReal (meanLoad (w tstar)) ∂P := by
              refine lintegral_mono_ae ?_
              filter_upwards [hLaw.mem_ae] with w hw
              have hy := hw tstar
              rw [Real.enorm_eq_ofReal (mul_nonneg (hy.1 0) (meanLoad_nonneg hy.1))]
              refine ENNReal.ofReal_le_ofReal ?_
              calc w tstar 0 * meanLoad (w tstar)
                  ≤ 1 * meanLoad (w tstar) :=
                    mul_le_mul_of_nonneg_right (infiniteSimplex_le_one hy 0) (meanLoad_nonneg hy.1)
                _ = meanLoad (w tstar) := one_mul _
          _ ≤ ENNReal.ofReal (meanLoad x + lam * (tstar : ℝ)) := hLaw.meanLoad_bound tstar
          _ < ⊤ := ENNReal.ofReal_lt_top
      exact ⟨hprod_m.aestronglyMeasurable, hlint⟩
    have hmarkov : ENNReal.ofReal M * P B ≤
        ∫⁻ w, ENNReal.ofReal (w tstar 0 * meanLoad (w tstar)) ∂P := by
      calc ENNReal.ofReal M * P B
          = ∫⁻ _w in B, ENNReal.ofReal M ∂P := by rw [setLIntegral_const]
        _ ≤ ∫⁻ w in B, ENNReal.ofReal (w tstar 0 * meanLoad (w tstar)) ∂P :=
            setLIntegral_mono' hBm fun w hw => ENNReal.ofReal_le_ofReal hw.le
        _ ≤ ∫⁻ w, ENNReal.ofReal (w tstar 0 * meanLoad (w tstar)) ∂P :=
            setLIntegral_le_lintegral _ _
    have hlint_eq : (∫⁻ w, ENNReal.ofReal (w tstar 0 * meanLoad (w tstar)) ∂P) =
        ENNReal.ofReal (∫ w, w tstar 0 * meanLoad (w tstar) ∂P) :=
      (ofReal_integral_eq_lintegral_ofReal hP_int_t
        (hLaw.mem_ae.mono fun w hw =>
          mul_nonneg ((hw tstar).1 0) (meanLoad_nonneg (hw tstar).1))).symm
    have hprod : ENNReal.ofReal M * P B ≤ ENNReal.ofReal M * ENNReal.ofReal (1 / 4 : ℝ) := by
      have hM4 : M * (1 / 4 : ℝ) = (1 + lam) / α := by dsimp only [M]; ring
      rw [← ENNReal.ofReal_mul hMpos.le, hM4]
      exact hmarkov.trans (hlint_eq ▸ ENNReal.ofReal_le_ofReal huLe)
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hMpos).ne'
      ENNReal.ofReal_ne_top).mp hprod
  have hcompl : {w : E | w tstar 0 * meanLoad (w tstar) ≤ 4 * (1 + lam) / α} = Bᶜ := by
    ext w; simp [B, M]
  rw [hcompl, prob_compl_eq_one_sub hBm]
  calc ENNReal.ofReal (3 / 4 : ℝ)
      = 1 - ENNReal.ofReal (1 / 4 : ℝ) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by norm_num)]
        norm_num
    _ ≤ 1 - P B := tsub_le_tsub_left hB_le 1

end ClickingAndStageA

section Helpers

private theorem measurable_meanLoad' : Measurable meanLoad :=
  Measurable.tsum fun k => measurable_const.mul (measurable_pi_apply k)

private theorem measurable_secondLoad' : Measurable secondLoad :=
  Measurable.tsum fun k => measurable_const.mul (measurable_pi_apply k)

private theorem measurable_eval_uncurry' :
    Measurable fun p : C(ℝ≥0, ℕ → ℝ) × ℝ => p.1 p.2.toNNReal :=
  (ContinuousEval.continuous_eval.comp
    (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd))).measurable

private theorem continuous_apTruncatedDG' (K : ℕ) (α lam : ℝ) (T : ℝ≥0) :
    Continuous (apTruncatedDG K α lam T) := by
  let Ω := C(ℝ≥0, Fin (K + 1) → ℝ)
  have hX : Continuous (fun wu : Ω × ℝ => wu.1 wu.2.toNNReal) :=
    continuous_eval.comp (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd))
  have hJ1 : Continuous (fun w : Ω =>
      ∫ u in (0 : ℝ)..(T : ℝ), (1 - w u.toNNReal (Fin.last K))) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (w : Ω) (u : ℝ) => (1 : ℝ) - w u.toNNReal (Fin.last K))
      ((continuous_const (y := (1 : ℝ))).sub ((continuous_apply (Fin.last K)).comp hX)) _ _
  have hJ2 : Continuous (fun w : Ω =>
      ∫ u in (0 : ℝ)..(T : ℝ), loadVarianceFin K (w u.toNNReal)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (w : Ω) (u : ℝ) => loadVarianceFin K (w u.toNNReal))
      ((continuous_loadVarianceFin K).comp hX) _ _
  unfold apTruncatedDG
  exact Real.continuous_exp.comp
    (((continuous_const.mul (((continuous_meanLoadFin K).comp (continuous_eval_const T)).sub
      ((continuous_meanLoadFin K).comp (continuous_eval_const 0)))).add
      (continuous_const.mul hJ1)).sub (continuous_const.mul hJ2))

private theorem meanLoadFin_projTail_eq' (K : ℕ) (y : ℕ → ℝ) :
    meanLoadFin (K + 1) (projTail K y) =
      (∑ k ∈ Finset.range (K + 1), (k : ℝ) * y k) +
        ((K + 1 : ℕ) : ℝ) * (1 - ∑ k ∈ Finset.range (K + 1), y k) := by
  unfold meanLoadFin
  rw [Fin.sum_univ_castSucc]
  have hhead : (∑ k : Fin (K + 1), (k.castSucc.val : ℝ) * projTail K y k.castSucc) =
      ∑ k ∈ Finset.range (K + 1), (k : ℝ) * y k := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [projTail, Fin.val_castSucc, k.is_lt, ↓reduceIte]
  have hlast : ((Fin.last (K + 1)).val : ℝ) * projTail K y (Fin.last (K + 1)) =
      ((K + 1 : ℕ) : ℝ) * (1 - ∑ k ∈ Finset.range (K + 1), y k) := by
    simp only [projTail, Fin.val_last, lt_self_iff_false, ↓reduceIte]
  rw [hhead, hlast]

private theorem secondLoadFin_projTail_eq' (K : ℕ) (y : ℕ → ℝ) :
    secondLoadFin (K + 1) (projTail K y) =
      (∑ k ∈ Finset.range (K + 1), (k : ℝ) ^ 2 * y k) +
        ((K + 1 : ℕ) : ℝ) ^ 2 * (1 - ∑ k ∈ Finset.range (K + 1), y k) := by
  unfold secondLoadFin
  rw [Fin.sum_univ_castSucc]
  have hhead : (∑ k : Fin (K + 1), (k.castSucc.val : ℝ) ^ 2 * projTail K y k.castSucc) =
      ∑ k ∈ Finset.range (K + 1), (k : ℝ) ^ 2 * y k := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [projTail, Fin.val_castSucc, k.is_lt, ↓reduceIte]
  have hlast : ((Fin.last (K + 1)).val : ℝ) ^ 2 * projTail K y (Fin.last (K + 1)) =
      ((K + 1 : ℕ) : ℝ) ^ 2 * (1 - ∑ k ∈ Finset.range (K + 1), y k) := by
    simp only [projTail, Fin.val_last, lt_self_iff_false, ↓reduceIte]
  rw [hhead, hlast]

private theorem meanLoadFin_projTail_le' {y : ℕ → ℝ} (hy : y ∈ infiniteSimplex)
    (h1 : FiniteFirstLoad y) (K : ℕ) :
    meanLoadFin (K + 1) (projTail K y) ≤ meanLoad y := by
  rw [meanLoadFin_projTail_eq']
  have htail0 : HasSum (fun m : ℕ => y (m + (K + 1))) (1 - ∑ k ∈ Finset.range (K + 1), y k) :=
    (hasSum_nat_add_iff' (f := y) (K + 1)).mpr hy.2
  have htail1 : HasSum (fun m : ℕ => ((m + (K + 1) : ℕ) : ℝ) * y (m + (K + 1)))
      (meanLoad y - ∑ k ∈ Finset.range (K + 1), (k : ℝ) * y k) :=
    (hasSum_nat_add_iff' (f := fun k => (k : ℝ) * y k) (K + 1)).mpr h1.hasSum
  have hmul := htail0.mul_left ((K + 1 : ℕ) : ℝ)
  have hle : ((K + 1 : ℕ) : ℝ) * (1 - ∑ k ∈ Finset.range (K + 1), y k) ≤
      meanLoad y - ∑ k ∈ Finset.range (K + 1), (k : ℝ) * y k := by
    rw [← hmul.tsum_eq, ← htail1.tsum_eq]
    refine hmul.summable.tsum_le_tsum (fun m => ?_) htail1.summable
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_left (K + 1) m) (hy.1 _)
  linarith

private theorem secondLoadFin_projTail_bounds' {y : ℕ → ℝ} (hy : y ∈ infiniteSimplex)
    (h2 : FiniteSecondLoad y) (K : ℕ) :
    (∑ k ∈ Finset.range (K + 1), (k : ℝ) ^ 2 * y k) ≤ secondLoadFin (K + 1) (projTail K y) ∧
      secondLoadFin (K + 1) (projTail K y) ≤ secondLoad y := by
  rw [secondLoadFin_projTail_eq']
  have htail_nn : 0 ≤ 1 - ∑ k ∈ Finset.range (K + 1), y k :=
    sub_nonneg.mpr (infiniteSimplex_sum_range_le_one hy (K + 1))
  constructor
  · have : 0 ≤ ((K + 1 : ℕ) : ℝ) ^ 2 * (1 - ∑ k ∈ Finset.range (K + 1), y k) :=
      mul_nonneg (sq_nonneg _) htail_nn
    linarith
  · have htail0 : HasSum (fun m : ℕ => y (m + (K + 1))) (1 - ∑ k ∈ Finset.range (K + 1), y k) :=
      (hasSum_nat_add_iff' (f := y) (K + 1)).mpr hy.2
    have htail2 : HasSum (fun m : ℕ => ((m + (K + 1) : ℕ) : ℝ) ^ 2 * y (m + (K + 1)))
        (secondLoad y - ∑ k ∈ Finset.range (K + 1), (k : ℝ) ^ 2 * y k) :=
      (hasSum_nat_add_iff' (f := fun k => (k : ℝ) ^ 2 * y k) (K + 1)).mpr h2.hasSum
    have hmul := htail0.mul_left (((K + 1 : ℕ) : ℝ) ^ 2)
    have hle : ((K + 1 : ℕ) : ℝ) ^ 2 * (1 - ∑ k ∈ Finset.range (K + 1), y k) ≤
        secondLoad y - ∑ k ∈ Finset.range (K + 1), (k : ℝ) ^ 2 * y k := by
      rw [← hmul.tsum_eq, ← htail2.tsum_eq]
      refine hmul.summable.tsum_le_tsum (fun m => ?_) htail2.summable
      have hsq : ((K + 1 : ℕ) : ℝ) ^ 2 ≤ ((m + (K + 1) : ℕ) : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.le_add_left (K + 1) m) 2
      exact mul_le_mul_of_nonneg_right hsq (hy.1 _)
    linarith

private theorem tendsto_secondLoadFin_projTail' {y : ℕ → ℝ} (hy : y ∈ infiniteSimplex)
    (h2 : FiniteSecondLoad y) :
    Tendsto (fun K : ℕ => secondLoadFin (K + 1) (projTail K y)) atTop (𝓝 (secondLoad y)) := by
  have hlo : Tendsto (fun K : ℕ => ∑ k ∈ Finset.range (K + 1), (k : ℝ) ^ 2 * y k)
      atTop (𝓝 (secondLoad y)) :=
    h2.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
    (fun K => (secondLoadFin_projTail_bounds' hy h2 K).1)
    (fun K => (secondLoadFin_projTail_bounds' hy h2 K).2)

private theorem measurable_apTruncatedClickTime' (K : ℕ) :
    Measurable (apTruncatedClickTime (K := K)) := by
  let embed0 : C(ℝ≥0, Fin (K + 1) → ℝ) → C(ℝ≥0, ℕ → ℝ) := fun v =>
    ⟨fun t k => if k = 0 then v t 0 else 0,
      continuous_pi fun k => by
        split_ifs
        · exact (continuous_apply 0).comp v.continuous
        · exact continuous_const⟩
  have hembed0c : Continuous embed0 := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    refine continuous_pi fun k => ?_
    dsimp only [embed0, Function.uncurry, ContinuousMap.coe_mk]
    split_ifs
    · exact (continuous_apply 0).comp continuous_eval
    · exact continuous_const
  have heq : (apTruncatedClickTime (K := K)) = apInfClickTime ∘ embed0 := funext fun _ => rfl
  rw [heq]
  exact measurable_apInfClickTime.comp hembed0c.measurable

private theorem apTruncatedClickTime_le_iff' {K : ℕ} (v : C(ℝ≥0, Fin (K + 1) → ℝ)) (T : ℝ≥0) :
    apTruncatedClickTime v ≤ (T : ℝ≥0∞) ↔ ∃ t ≤ T, v t 0 = 0 := by
  let w : C(ℝ≥0, ℕ → ℝ) :=
    ⟨fun t k => if k = 0 then v t 0 else 0,
      continuous_pi fun k => by
        split_ifs
        · exact (continuous_apply 0).comp v.continuous
        · exact continuous_const⟩
  exact apInfClickTime_le_iff w T

private theorem apInfLaw_click_of_good_event_at_time {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam)
    {x : ℕ → ℝ} (hx : x ∈ infiniteSimplex) (h2x : FiniteSecondLoad x)
    {tstar S : ℝ≥0} {A : Set (ℕ → ℝ)} (hAm : MeasurableSet A)
    {p1 q : ℝ} (hp1 : 0 ≤ p1) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hgood : ENNReal.ofReal p1 ≤ apInfLaw α lam x {w | w tstar ∈ A})
    (hclick : ∀ y ∈ infiniteSimplex, FiniteSecondLoad y → y ∈ A →
      ENNReal.ofReal q ≤ apInfLaw α lam y {w' | apInfClickTime w' ≤ (S : ℝ≥0∞)}) :
    ENNReal.ofReal (p1 * q) ≤
      apInfLaw α lam x {w | apInfClickTime w ≤ ((tstar + S : ℝ≥0) : ℝ≥0∞)} := by
  let P := apInfLaw α lam
  have hFam := apInfLaw_isAPMarkovFamily hα hlam
  have hLaw := hFam.law x hx h2x
  let _ := hLaw.isProbabilityMeasure
  let E := C(ℝ≥0, ℕ → ℝ)
  have hm1 : MeasurableSet {w : E | apInfClickTime w ≤ (tstar : ℝ≥0∞)} :=
    measurable_apInfClickTime measurableSet_Iic
  have hm1gt : MeasurableSet {w : E | (tstar : ℝ≥0∞) < apInfClickTime w} :=
    measurable_apInfClickTime measurableSet_Ioi
  have hAt_m : MeasurableSet {w : E | w tstar ∈ A} :=
    hAm.preimage (continuous_eval_const tstar).measurable
  let B : Set E := {w | (tstar : ℝ≥0∞) < apInfClickTime w ∧ w tstar ∈ A}
  let C : Set E := {w | (tstar : ℝ≥0∞) < apInfClickTime w ∧ w tstar ∉ A}
  have hBm : MeasurableSet B := hm1gt.inter hAt_m
  have hCm : MeasurableSet C := hm1gt.inter hAt_m.compl
  have hBCdisj : Disjoint B C := Set.disjoint_left.mpr fun _ hb hc => hc.2 hb.2
  have hBCunion : B ∪ C = {w : E | (tstar : ℝ≥0∞) < apInfClickTime w} := by
    ext w; simp only [B, C, Set.mem_union, Set.mem_ofPred_eq]; tauto
  have hret_sum : ENNReal.ofReal p1 ≤
      P x {w | apInfClickTime w ≤ (tstar : ℝ≥0∞)} + P x B := by
    have hsub : {w : E | w tstar ∈ A} ⊆ {w | apInfClickTime w ≤ (tstar : ℝ≥0∞)} ∪ B := by
      intro w hw
      by_cases hle : apInfClickTime w ≤ (tstar : ℝ≥0∞)
      · exact Or.inl hle
      · exact Or.inr ⟨lt_of_not_ge hle, hw⟩
    exact hgood.trans ((measure_mono hsub).trans (measure_union_le _ _))
  have hq_sub : ∀ y ∈ infiniteSimplex, FiniteSecondLoad y → y ∈ A →
      P y {w' | (S : ℝ≥0∞) < apInfClickTime w'} ≤ ENNReal.ofReal (1 - q) := by
    intro y hy h2y hyA
    let _ := (hFam.law y hy h2y).isProbabilityMeasure
    have hm2 : MeasurableSet {w' : E | apInfClickTime w' ≤ (S : ℝ≥0∞)} :=
      measurable_apInfClickTime measurableSet_Iic
    have hcompl : {w' : E | (S : ℝ≥0∞) < apInfClickTime w'} =
        {w' : E | apInfClickTime w' ≤ (S : ℝ≥0∞)}ᶜ := by
      ext w'; simp [not_le]
    rw [hcompl, prob_compl_eq_one_sub hm2]
    calc 1 - P y {w' | apInfClickTime w' ≤ (S : ℝ≥0∞)}
        ≤ 1 - ENNReal.ofReal q := tsub_le_tsub_left (hclick y hy h2y hyA) 1
      _ = ENNReal.ofReal (1 - q) := by
          rw [← ENNReal.ofReal_one, ENNReal.ofReal_sub 1 hq0.le]
  have hsurv12 : P x {w | ((tstar + S : ℝ≥0) : ℝ≥0∞) < apInfClickTime w} ≤
      P x {w | (tstar : ℝ≥0∞) < apInfClickTime w} - ENNReal.ofReal q * P x B := by
    rw [hFam.markov_click x hx h2x tstar S, ← hBCunion, Measure.restrict_union hBCdisj hCm,
      lintegral_add_measure]
    have hB_int : ∫⁻ w in B, P (w tstar) {w' | (S : ℝ≥0∞) < apInfClickTime w'} ∂(P x) ≤
        ENNReal.ofReal (1 - q) * P x B := by
      have hae : ∀ᵐ w ∂(P x), w ∈ B →
          P (w tstar) {w' | (S : ℝ≥0∞) < apInfClickTime w'} ≤ ENNReal.ofReal (1 - q) := by
        filter_upwards [hLaw.mem_ae, hLaw.finiteSecondLoad_ae tstar] with w hw h2w hwB
        exact hq_sub (w tstar) (hw tstar) h2w hwB.2
      calc ∫⁻ w in B, P (w tstar) {w' | (S : ℝ≥0∞) < apInfClickTime w'} ∂(P x)
          ≤ ∫⁻ _w in B, ENNReal.ofReal (1 - q) ∂(P x) := setLIntegral_mono_ae' hBm hae
        _ = ENNReal.ofReal (1 - q) * P x B := by rw [setLIntegral_const]
    have hC_int : ∫⁻ w in C, P (w tstar) {w' | (S : ℝ≥0∞) < apInfClickTime w'} ∂(P x) ≤
        P x C := by
      have hae : ∀ᵐ w ∂(P x), w ∈ C →
          P (w tstar) {w' | (S : ℝ≥0∞) < apInfClickTime w'} ≤ 1 := by
        filter_upwards [hLaw.mem_ae, hLaw.finiteSecondLoad_ae tstar] with w hw h2w _
        let _ := (hFam.law (w tstar) (hw tstar) h2w).isProbabilityMeasure
        exact prob_le_one
      calc ∫⁻ w in C, P (w tstar) {w' | (S : ℝ≥0∞) < apInfClickTime w'} ∂(P x)
          ≤ ∫⁻ _w in C, (1 : ℝ≥0∞) ∂(P x) := setLIntegral_mono_ae' hCm hae
        _ = P x C := by rw [setLIntegral_const, one_mul]
    have hsub_eq : ENNReal.ofReal (1 - q) * P x B + P x C =
        P x (B ∪ C) - ENNReal.ofReal q * P x B := by
      rw [measure_union hBCdisj hCm]
      have h1q : ENNReal.ofReal (1 - q) + ENNReal.ofReal q = 1 := by
        rw [← ENNReal.ofReal_add (by linarith) hq0.le, sub_add_cancel, ENNReal.ofReal_one]
      symm
      refine ENNReal.sub_eq_of_eq_add
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) ?_
      calc P x B + P x C
          = (ENNReal.ofReal (1 - q) + ENNReal.ofReal q) * P x B + P x C := by rw [h1q, one_mul]
        _ = (ENNReal.ofReal (1 - q) * P x B + P x C) + ENNReal.ofReal q * P x B := by ring
    exact (add_le_add hB_int hC_int).trans_eq hsub_eq
  have hcompl12 : P x {w | apInfClickTime w ≤ ((tstar + S : ℝ≥0) : ℝ≥0∞)} =
      1 - P x {w | ((tstar + S : ℝ≥0) : ℝ≥0∞) < apInfClickTime w} := by
    have hcomp : {w : E | apInfClickTime w ≤ ((tstar + S : ℝ≥0) : ℝ≥0∞)} =
        {w : E | ((tstar + S : ℝ≥0) : ℝ≥0∞) < apInfClickTime w}ᶜ := by
      ext w; simp [not_lt]
    have hm12gt : MeasurableSet {w : E | ((tstar + S : ℝ≥0) : ℝ≥0∞) < apInfClickTime w} :=
      measurable_apInfClickTime measurableSet_Ioi
    rw [hcomp, prob_compl_eq_one_sub hm12gt]
  have hcompl1 : P x {w | (tstar : ℝ≥0∞) < apInfClickTime w} =
      1 - P x {w | apInfClickTime w ≤ (tstar : ℝ≥0∞)} := by
    have hcomp : {w : E | (tstar : ℝ≥0∞) < apInfClickTime w} =
        {w : E | apInfClickTime w ≤ (tstar : ℝ≥0∞)}ᶜ := by
      ext w; simp [not_le]
    rw [hcomp, prob_compl_eq_one_sub hm1]
  have hp1_real : p1 ≤ (P x {w | apInfClickTime w ≤ (tstar : ℝ≥0∞)}).toReal + (P x B).toReal := by
    have h := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) hret_sum
    rwa [ENNReal.toReal_ofReal hp1,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h
  have hsurv_real : (P x {w | ((tstar + S : ℝ≥0) : ℝ≥0∞) < apInfClickTime w}).toReal ≤
      1 - (P x {w | apInfClickTime w ≤ (tstar : ℝ≥0∞)}).toReal - q * (P x B).toReal := by
    have hle_sub : ENNReal.ofReal q * P x B ≤ P x {w | (tstar : ℝ≥0∞) < apInfClickTime w} := by
      calc ENNReal.ofReal q * P x B
          ≤ 1 * P x {w | (tstar : ℝ≥0∞) < apInfClickTime w} :=
            mul_le_mul' (ENNReal.ofReal_le_one.mpr hq1) (measure_mono fun _ hw => hw.1)
        _ = P x {w | (tstar : ℝ≥0∞) < apInfClickTime w} := one_mul _
    have h := ENNReal.toReal_mono (ENNReal.sub_ne_top (measure_ne_top _ _)) hsurv12
    rw [ENNReal.toReal_sub_of_le hle_sub (measure_ne_top _ _), hcompl1,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hq0.le] at h
    exact h
  have hclick_real : (P x {w | apInfClickTime w ≤ ((tstar + S : ℝ≥0) : ℝ≥0∞)}).toReal =
      1 - (P x {w | ((tstar + S : ℝ≥0) : ℝ≥0∞) < apInfClickTime w}).toReal := by
    rw [hcompl12, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
  have h1_nn : 0 ≤ (P x {w | apInfClickTime w ≤ (tstar : ℝ≥0∞)}).toReal := ENNReal.toReal_nonneg
  have hlow : p1 * q ≤ (P x {w | apInfClickTime w ≤ ((tstar + S : ℝ≥0) : ℝ≥0∞)}).toReal := by
    have hcomb : q * p1 ≤
        (P x {w | apInfClickTime w ≤ (tstar : ℝ≥0∞)}).toReal + q * (P x B).toReal := by
      calc q * p1
          ≤ q * ((P x {w | apInfClickTime w ≤ (tstar : ℝ≥0∞)}).toReal + (P x B).toReal) :=
            mul_le_mul_of_nonneg_left hp1_real hq0.le
        _ = q * (P x {w | apInfClickTime w ≤ (tstar : ℝ≥0∞)}).toReal + q * (P x B).toReal :=
            mul_add _ _ _
        _ ≤ 1 * (P x {w | apInfClickTime w ≤ (tstar : ℝ≥0∞)}).toReal + q * (P x B).toReal :=
            add_le_add (mul_le_mul_of_nonneg_right hq1 h1_nn) le_rfl
        _ = _ := by rw [one_mul]
    linarith
  calc ENNReal.ofReal (p1 * q)
      ≤ ENNReal.ofReal (P x {w | apInfClickTime w ≤ ((tstar + S : ℝ≥0) : ℝ≥0∞)}).toReal :=
        ENNReal.ofReal_le_ofReal hlow
    _ = P x {w | apInfClickTime w ≤ ((tstar + S : ℝ≥0) : ℝ≥0∞)} :=
        ENNReal.ofReal_toReal (measure_ne_top _ _)

end Helpers

section Theorem2Assembly

theorem apInfLaw_large_meanLoad_click {α lam C : ℝ} (hα : 0 < α) (hlam : 0 < lam) (hC : 0 < C) :
    let κ : ℝ := Real.exp (-(4 * α * C / (1 - Real.exp (-2))))
    let L : ℝ := Real.log (4 / κ) / α
    let Rstar : ℝ := max 1 (max (4 * C) (4 * (lam / α + L) / 3))
    ∀ y ∈ infiniteSimplex, FiniteSecondLoad y → Rstar ≤ meanLoad y → y 0 * meanLoad y ≤ C →
      ENNReal.ofReal (κ / 2) ≤
        apInfLaw α lam y {w | apInfClickTime w ≤ (((1 / α).toNNReal : ℝ≥0) : ℝ≥0∞)} := by
  intro κ L Rstar y hy h2y hRstar hy0M
  classical
  let E := C(ℝ≥0, ℕ → ℝ)
  let M0 : ℝ := meanLoad y
  have hM0_1 : 1 ≤ M0 := (le_max_left _ _).trans hRstar
  have hM0_pos : 0 < M0 := lt_of_lt_of_le zero_lt_one hM0_1
  let t0 : ℝ≥0 := (1 / (α * M0)).toNNReal
  let t1 : ℝ≥0 := (1 / α).toNNReal
  have ht0_le : t0 ≤ t1 := by
    refine Real.toNNReal_le_toNNReal ?_
    exact one_div_le_one_div_of_le hα (le_mul_of_one_le_right hα.le hM0_1)
  let Eclick : Set E := {w | apInfClickTime w ≤ (t0 : ℝ≥0∞)}
  have hEclick_m : MeasurableSet Eclick := measurable_apInfClickTime measurableSet_Iic
  have hsub_t : Eclick ⊆ {w : E | apInfClickTime w ≤ (t1 : ℝ≥0∞)} :=
    fun _ hw => le_trans hw (ENNReal.coe_le_coe.mpr ht0_le)
  let F : E → ℝ := fun w => if apInfClickTime w ≤ (t0 : ℝ≥0∞) then 1 else 0
  have hFm : Measurable F := measurable_const.ite hEclick_m measurable_const
  have hFB : ∀ w, |F w| ≤ 1 := by
    intro w; dsimp only [F]; split_ifs <;> norm_num
  have hFcl : ∀ w, F (clampInfPath t0 w) = F w := by
    intro w
    have hiff : apInfClickTime (clampInfPath t0 w) ≤ (t0 : ℝ≥0∞) ↔
        apInfClickTime w ≤ (t0 : ℝ≥0∞) := by
      rw [apInfClickTime_le_iff, apInfClickTime_le_iff]
      constructor
      · rintro ⟨r, hr, h0⟩; exact ⟨r, hr, by rwa [clampInfPath_apply, min_eq_left hr] at h0⟩
      · rintro ⟨r, hr, h0⟩; exact ⟨r, hr, by rwa [clampInfPath_apply, min_eq_left hr]⟩
    dsimp only [F]
    simp only [hiff]
  have hLaw0 := apNeutralLaw_isAPInfiniteSimplexLaw hlam.le hy h2y
  let _ := hLaw0.isProbabilityMeasure
  have hLawα := apInfLaw_isAPInfiniteSimplexLaw hα.le hlam.le hy h2y
  let _ := hLawα.isProbabilityMeasure
  have hK_le : ∀ K : ℕ,
      κ / 2 ≤ ∫ w, F w * apTruncatedDG (K + 1) α lam t0 (projTailPath K w)
        ∂apNeutralLaw lam y := by
    intro K
    have hyK : projTail K y ∈ loadSimplex (K + 1) := projTail_mem_loadSimplex hy
    have hK1 : 1 ≤ K + 1 := Nat.succ_pos K
    have hy0K : projTail K y 0 * M0 ≤ C := by
      simpa only [projTail, Fin.val_zero, Nat.succ_pos, ↓reduceIte] using hy0M
    have hmeanK : meanLoadFin (K + 1) (projTail K y) ≤ M0 :=
      meanLoadFin_projTail_le' hy (h2y.finiteFirstLoad hy) K
    obtain ⟨Pα, hPα⟩ := apTruncatedDiffusionLaw_exists hα.le hlam.le hyK
    have hclickK := apTruncated_feller_branching_click hα hlam hC hK1 hRstar hyK hy0K hmeanK hPα
    let Etrunc : Set C(ℝ≥0, Fin (K + 2) → ℝ) := {v | apTruncatedClickTime v ≤ (t0 : ℝ≥0∞)}
    have hEtrunc_m : MeasurableSet Etrunc :=
      measurable_apTruncatedClickTime' (K + 1) measurableSet_Iic
    have hEtrunc_pre : clampTruncPath (K + 1) t0 ⁻¹' Etrunc = Etrunc := by
      ext v
      change apTruncatedClickTime (clampTruncPath (K + 1) t0 v) ≤ (t0 : ℝ≥0∞) ↔
        apTruncatedClickTime v ≤ (t0 : ℝ≥0∞)
      rw [apTruncatedClickTime_le_iff', apTruncatedClickTime_le_iff']
      constructor
      · rintro ⟨r, hr, h0⟩; exact ⟨r, hr, by rwa [clampTruncPath_apply, min_eq_left hr] at h0⟩
      · rintro ⟨r, hr, h0⟩; exact ⟨r, hr, by rwa [clampTruncPath_apply, min_eq_left hr]⟩
    have hproj_click (w : E) : apTruncatedClickTime (projTailPath K w) = apInfClickTime w := by
      unfold apTruncatedClickTime apInfClickTime
      congr 2
    have hP0 := apNeutralLaw_map_projTail hlam.le hy h2y K
    have hmap := apTruncated_dawsonGirsanov_map hα.le hlam.le hyK hP0 hPα t0
    have hclm := (continuous_clampTruncPath (K + 1) t0).measurable
    have hpm := (continuous_projTailPath K).measurable
    have hdgm := (continuous_apTruncatedDG' (K + 1) α lam t0).measurable
    have hPα_eq : Pα Etrunc =
        ∫⁻ w, ENNReal.ofReal (F w * apTruncatedDG (K + 1) α lam t0 (projTailPath K w))
          ∂apNeutralLaw lam y := by
      calc Pα Etrunc
          = Pα (clampTruncPath (K + 1) t0 ⁻¹' Etrunc) := by rw [hEtrunc_pre]
        _ = (Pα.map (clampTruncPath (K + 1) t0)) Etrunc := (Measure.map_apply hclm hEtrunc_m).symm
        _ = ((((apNeutralLaw lam y).map (projTailPath K)).withDensity
              (fun v => ENNReal.ofReal (apTruncatedDG (K + 1) α lam t0 v))).map
              (clampTruncPath (K + 1) t0)) Etrunc := by rw [hmap]
        _ = (((apNeutralLaw lam y).map (projTailPath K)).withDensity
              (fun v => ENNReal.ofReal (apTruncatedDG (K + 1) α lam t0 v))) Etrunc := by
            rw [Measure.map_apply hclm hEtrunc_m, hEtrunc_pre]
        _ = ∫⁻ v in Etrunc, ENNReal.ofReal (apTruncatedDG (K + 1) α lam t0 v)
              ∂((apNeutralLaw lam y).map (projTailPath K)) := withDensity_apply _ hEtrunc_m
        _ = ∫⁻ v, Etrunc.indicator
              (fun v => ENNReal.ofReal (apTruncatedDG (K + 1) α lam t0 v)) v
              ∂((apNeutralLaw lam y).map (projTailPath K)) := (lintegral_indicator hEtrunc_m _).symm
        _ = ∫⁻ w, Etrunc.indicator
              (fun v => ENNReal.ofReal (apTruncatedDG (K + 1) α lam t0 v)) (projTailPath K w)
              ∂apNeutralLaw lam y :=
            lintegral_map ((ENNReal.measurable_ofReal.comp hdgm).indicator hEtrunc_m) hpm
        _ = ∫⁻ w, ENNReal.ofReal (F w * apTruncatedDG (K + 1) α lam t0 (projTailPath K w))
              ∂apNeutralLaw lam y := by
            refine lintegral_congr fun w => ?_
            have hmem : projTailPath K w ∈ Etrunc ↔ apInfClickTime w ≤ (t0 : ℝ≥0∞) := by
              change apTruncatedClickTime (projTailPath K w) ≤ (t0 : ℝ≥0∞) ↔ _
              rw [hproj_click w]
            by_cases hw : apInfClickTime w ≤ (t0 : ℝ≥0∞)
            · simp [Set.indicator_of_mem (hmem.mpr hw), F, hw]
            · simp [Set.indicator_of_notMem (mt hmem.mp hw), F, hw]
    have hInt : Integrable (fun w => F w * apTruncatedDG (K + 1) α lam t0 (projTailPath K w))
        (apNeutralLaw lam y) := by
      refine Integrable.of_bound
        (hFm.mul (hdgm.comp hpm)).aestronglyMeasurable
        (Real.exp (α / 2 * meanLoad y + α * lam / 2 * (t0 : ℝ))) ?_
      filter_upwards [apTruncatedDG_projTail_bound hα.le hlam.le hy h2y t0] with w hw
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (hw K).1]
      calc |F w| * apTruncatedDG (K + 1) α lam t0 (projTailPath K w)
          ≤ 1 * Real.exp (α / 2 * meanLoad y + α * lam / 2 * (t0 : ℝ)) :=
            mul_le_mul (hFB w) (hw K).2 (hw K).1.le zero_le_one
        _ = Real.exp (α / 2 * meanLoad y + α * lam / 2 * (t0 : ℝ)) := one_mul _
    have hnn : ∀ᵐ w ∂apNeutralLaw lam y,
        0 ≤ F w * apTruncatedDG (K + 1) α lam t0 (projTailPath K w) := by
      filter_upwards [apTruncatedDG_projTail_bound hα.le hlam.le hy h2y t0] with w hw
      have hFnn : 0 ≤ F w := by dsimp only [F]; split_ifs <;> norm_num
      exact mul_nonneg hFnn (hw K).1.le
    rw [hPα_eq, ← ofReal_integral_eq_lintegral_ofReal hInt hnn] at hclickK
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae hnn)).mp hclickK
  have htend := apInfLaw_map_projTail_tendsto_integral hα.le hlam.le hy h2y t0 hFm hFB hFcl
  have hlim_ge : κ / 2 ≤ ∫ w, F w ∂apInfLaw α lam y :=
    ge_of_tendsto htend (Eventually.of_forall hK_le)
  have hF_ind : F = Eclick.indicator (1 : E → ℝ) := by
    ext w
    by_cases hw : apInfClickTime w ≤ (t0 : ℝ≥0∞)
    · have hw' : w ∈ Eclick := hw
      simp [F, hw, hw']
    · have hw' : w ∉ Eclick := hw
      simp [F, hw, hw']
  rw [hF_ind, integral_indicator_one hEclick_m, Measure.real_def] at hlim_ge
  calc ENNReal.ofReal (κ / 2)
      ≤ ENNReal.ofReal (apInfLaw α lam y Eclick).toReal := ENNReal.ofReal_le_ofReal hlim_ge
    _ = apInfLaw α lam y Eclick := ENNReal.ofReal_toReal (measure_ne_top _ _)
    _ ≤ apInfLaw α lam y {w | apInfClickTime w ≤ (t1 : ℝ≥0∞)} := measure_mono hsub_t

theorem apInfLaw_meanLoad_sublevel_click {α lam Rstar : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hRstar : 0 ≤ Rstar) :
    ∃ T_B2 : ℝ≥0, ∃ p_B2 : ℝ, 0 < T_B2 ∧ 0 < p_B2 ∧
      ∀ y ∈ infiniteSimplex, FiniteSecondLoad y → meanLoad y ≤ Rstar →
        ENNReal.ofReal p_B2 ≤ apInfLaw α lam y {w | apInfClickTime w ≤ (T_B2 : ℝ≥0∞)} := by
  classical
  let R1 : ℝ := 8 * (Rstar + lam) + 1
  have hR1_pos : 0 < R1 := by dsimp only [R1]; linarith
  let R2' : ℝ := max (2 * R1 ^ 2) (max 1 (64 * R1 * (1 + 2 * lam) / α))
  have hR2'_1 : 2 * R1 ^ 2 ≤ R2' := le_max_left _ _
  have hR2'_2 : 1 ≤ R2' := (le_max_left _ _).trans (le_max_right _ _)
  have hR2'_3 : 64 * R1 * (1 + 2 * lam) / α ≤ R2' := (le_max_right _ _).trans (le_max_right _ _)
  let R2 : ℝ := R2' + 1
  have hR2_nn : 0 ≤ R2 := by dsimp only [R2]; linarith
  obtain ⟨T₂, p₂, hT₂_pos, hp₂_pos, hsub₂⟩ := apInfLaw_sublevel_click hα.le hlam hR2_nn
  let q : ℝ := min p₂ 1
  have hq0 : 0 < q := lt_min hp₂_pos zero_lt_one
  have hq1 : q ≤ 1 := min_le_right _ _
  refine ⟨1 + T₂, (3 / 4 : ℝ) * q, lt_of_lt_of_le hT₂_pos le_add_self, by positivity,
    fun y hy h2y hmy => ?_⟩
  let E := C(ℝ≥0, ℕ → ℝ)
  let P := apInfLaw α lam y
  let P0 := apNeutralLaw lam y
  have hLaw := apInfLaw_isAPInfiniteSimplexLaw hα.le hlam.le hy h2y
  have hLaw0 := apNeutralLaw_isAPInfiniteSimplexLaw hlam.le hy h2y
  let _ := hLaw.isProbabilityMeasure
  let _ := hLaw0.isProbabilityMeasure
  let ν : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  have hν_fin : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one]
    exact ENNReal.one_lt_top
  let μ0 : Measure (E × ℝ) := P0.prod ν
  let μP : Measure (E × ℝ) := P.prod ν
  let hK (K : ℕ) (p : E × ℝ) : ℝ≥0∞ :=
    (if meanLoadFin (K + 1) (projTail K (p.1 p.2.toNNReal)) ≤ R1 ∧
        R2' ≤ secondLoadFin (K + 1) (projTail K (p.1 p.2.toNNReal))
      then (1 : ℝ≥0∞) else 0) *
      ENNReal.ofReal (apTruncatedDG (K + 1) α lam 1 (projTailPath K p.1))
  have hKm (K : ℕ) : Measurable (hK K) := by
    have hS : MeasurableSet {p : E × ℝ |
        meanLoadFin (K + 1) (projTail K (p.1 p.2.toNNReal)) ≤ R1 ∧
          R2' ≤ secondLoadFin (K + 1) (projTail K (p.1 p.2.toNNReal))} := by
      have hm1 : Measurable fun p : E × ℝ =>
          meanLoadFin (K + 1) (projTail K (p.1 p.2.toNNReal)) :=
        (continuous_meanLoadFin (K + 1)).measurable.comp
          ((continuous_projTail K).measurable.comp measurable_eval_uncurry')
      have hm2 : Measurable fun p : E × ℝ =>
          secondLoadFin (K + 1) (projTail K (p.1 p.2.toNNReal)) :=
        (continuous_secondLoadFin (K + 1)).measurable.comp
          ((continuous_projTail K).measurable.comp measurable_eval_uncurry')
      exact (measurableSet_le hm1 measurable_const).inter (measurableSet_le measurable_const hm2)
    have hdg : Measurable fun p : E × ℝ =>
        ENNReal.ofReal (apTruncatedDG (K + 1) α lam 1 (projTailPath K p.1)) :=
      ENNReal.measurable_ofReal.comp
        (((continuous_apTruncatedDG' (K + 1) α lam 1).comp
          (continuous_projTailPath K)).measurable.comp measurable_fst)
    exact (measurable_const.ite hS measurable_const).mul hdg
  have hStepA : ∀ K : ℕ, ∫⁻ p, hK K p ∂μ0 ≤ ENNReal.ofReal (1 / 8 : ℝ) := by
    intro K
    have hyK : projTail K y ∈ loadSimplex (K + 1) := projTail_mem_loadSimplex hy
    obtain ⟨Pα, hPα⟩ := apTruncatedDiffusionLaw_exists hα.le hlam.le hyK
    let _ := hPα.isProbabilityMeasure
    have hret := apTruncated_secondLoad_return_bound hα hlam hR1_pos hR2'_1 hR2'_2 hR2'_3 hyK hPα
    let ΩK := C(ℝ≥0, Fin (K + 2) → ℝ)
    let indK (v : ΩK) (u : ℝ) : ℝ :=
      if meanLoadFin (K + 1) (v u.toNNReal) ≤ R1 ∧ R2' ≤ secondLoadFin (K + 1) (v u.toNNReal)
      then 1 else 0
    have hindK_m : Measurable fun p : ΩK × ℝ => indK p.1 p.2 := by
      have hev : Measurable fun p : ΩK × ℝ => p.1 p.2.toNNReal :=
        (ContinuousEval.continuous_eval.comp
          (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd))).measurable
      have hm1 : Measurable fun p : ΩK × ℝ => meanLoadFin (K + 1) (p.1 p.2.toNNReal) :=
        (continuous_meanLoadFin (K + 1)).measurable.comp hev
      have hm2 : Measurable fun p : ΩK × ℝ => secondLoadFin (K + 1) (p.1 p.2.toNNReal) :=
        (continuous_secondLoadFin (K + 1)).measurable.comp hev
      exact measurable_const.ite
        ((measurableSet_le hm1 measurable_const).inter (measurableSet_le measurable_const hm2))
        measurable_const
    let gK (v : ΩK) : ℝ := ∫ u in (0 : ℝ)..1, indK v u
    have hgK_eq (v : ΩK) : gK v = ∫ u, indK v u ∂ν :=
      intervalIntegral.integral_of_le zero_le_one
    have hgK_m : Measurable gK := by
      have hfun : gK = fun v => ∫ u, indK v u ∂ν := funext hgK_eq
      rw [hfun]
      exact hindK_m.stronglyMeasurable.integral_prod_right'.measurable
    have hgK_nn (v : ΩK) : 0 ≤ gK v := by
      rw [hgK_eq]
      exact integral_nonneg fun u => by dsimp only [indK]; split_ifs <;> norm_num
    have hgK_le1 (v : ΩK) : gK v ≤ 1 := by
      rw [hgK_eq]
      have hint : Integrable (fun u => indK v u) ν :=
        Integrable.of_bound
          (hindK_m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
          (ae_of_all _ fun u => by dsimp only [indK]; split_ifs <;> norm_num)
      calc (∫ u, indK v u ∂ν)
          ≤ ∫ _u, (1 : ℝ) ∂ν :=
            integral_mono hint (integrable_const 1) fun u => by
              dsimp only [indK]; split_ifs <;> norm_num
        _ = 1 := by
            rw [integral_const, smul_eq_mul, mul_one, Measure.real_def,
              Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one,
              ENNReal.toReal_one]
    have hgK_int : Integrable gK Pα :=
      Integrable.of_bound hgK_m.aestronglyMeasurable 1 (ae_of_all _ fun v => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hgK_nn v)]; exact hgK_le1 v)
    have hgK_cl (v : ΩK) : gK (clampTruncPath (K + 1) 1 v) = gK v := by
      dsimp only [gK, indK]
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le zero_le_one] at hu
      have hu1 : u.toNNReal ≤ 1 := Real.toNNReal_le_iff_le_coe.mpr (by simpa using hu.2)
      have hev : clampTruncPath (K + 1) 1 v u.toNNReal = v u.toNNReal := by
        change v (min u.toNNReal 1) = v u.toNNReal
        rw [min_eq_left hu1]
      rw [hev]
    have hgK_ofReal (v : ΩK) :
        ENNReal.ofReal (gK v) = ∫⁻ u, ENNReal.ofReal (indK v u) ∂ν := by
      rw [hgK_eq]
      have hint : Integrable (fun u => indK v u) ν :=
        Integrable.of_bound
          (hindK_m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
          (ae_of_all _ fun u => by dsimp only [indK]; split_ifs <;> norm_num)
      exact ofReal_integral_eq_lintegral_ofReal hint
        (ae_of_all _ fun u => by dsimp only [indK]; split_ifs <;> norm_num)
    have hP0 := apNeutralLaw_map_projTail hlam.le hy h2y K
    have hmap := apTruncated_dawsonGirsanov_map hα.le hlam.le hyK hP0 hPα 1
    have hclm := (continuous_clampTruncPath (K + 1) 1).measurable
    have hpm := (continuous_projTailPath K).measurable
    have hdgm := (continuous_apTruncatedDG' (K + 1) α lam 1).measurable
    have hLHS_eq : ∫⁻ p, hK K p ∂μ0 = ∫⁻ v, ENNReal.ofReal (gK v) ∂Pα := by
      calc ∫⁻ p, hK K p ∂μ0
          = ∫⁻ w, (∫⁻ u, hK K (w, u) ∂ν) ∂P0 := lintegral_prod _ (hKm K).aemeasurable
        _ = ∫⁻ w, ENNReal.ofReal (gK (projTailPath K w)) *
              ENNReal.ofReal (apTruncatedDG (K + 1) α lam 1 (projTailPath K w)) ∂P0 := by
            refine lintegral_congr fun w => ?_
            dsimp only [hK]
            have heq_fn (u : ℝ) :
                (if meanLoadFin (K + 1) (projTail K (w u.toNNReal)) ≤ R1 ∧
                    R2' ≤ secondLoadFin (K + 1) (projTail K (w u.toNNReal))
                  then (1 : ℝ≥0∞) else 0) =
                ENNReal.ofReal (indK (projTailPath K w) u) := by
              have hpt : projTailPath K w u.toNNReal = projTail K (w u.toNNReal) := rfl
              dsimp only [indK]
              rw [hpt]
              split_ifs <;> simp
            simp_rw [heq_fn]
            have hsub_m : Measurable fun u : ℝ => ENNReal.ofReal (indK (projTailPath K w) u) :=
              ENNReal.measurable_ofReal.comp
                (hindK_m.comp ((measurable_const (a := projTailPath K w)).prodMk measurable_id))
            rw [lintegral_mul_const _ hsub_m, hgK_ofReal]
        _ = ∫⁻ v, ENNReal.ofReal (gK v) * ENNReal.ofReal (apTruncatedDG (K + 1) α lam 1 v)
              ∂(P0.map (projTailPath K)) :=
            (lintegral_map
              ((ENNReal.measurable_ofReal.comp hgK_m).mul
                (ENNReal.measurable_ofReal.comp hdgm)) hpm).symm
        _ = ∫⁻ v, ENNReal.ofReal (gK v)
              ∂((P0.map (projTailPath K)).withDensity
                (fun v => ENNReal.ofReal (apTruncatedDG (K + 1) α lam 1 v))) := by
            have hwd := lintegral_withDensity_eq_lintegral_mul (P0.map (projTailPath K))
              (f := fun v => ENNReal.ofReal (apTruncatedDG (K + 1) α lam 1 v))
              (ENNReal.measurable_ofReal.comp hdgm)
              (g := fun v => ENNReal.ofReal (gK v))
              (ENNReal.measurable_ofReal.comp hgK_m)
            rw [hwd]
            exact lintegral_congr fun v => mul_comm _ _
        _ = ∫⁻ v, ENNReal.ofReal (gK (clampTruncPath (K + 1) 1 v))
              ∂((P0.map (projTailPath K)).withDensity
                (fun v => ENNReal.ofReal (apTruncatedDG (K + 1) α lam 1 v))) := by
            simp_rw [hgK_cl]
        _ = ∫⁻ v, ENNReal.ofReal (gK v)
              ∂(((P0.map (projTailPath K)).withDensity
                (fun v => ENNReal.ofReal (apTruncatedDG (K + 1) α lam 1 v))).map
                (clampTruncPath (K + 1) 1)) :=
            (lintegral_map (ENNReal.measurable_ofReal.comp hgK_m) hclm).symm
        _ = ∫⁻ v, ENNReal.ofReal (gK v) ∂(Pα.map (clampTruncPath (K + 1) 1)) := by rw [← hmap]
        _ = ∫⁻ v, ENNReal.ofReal (gK (clampTruncPath (K + 1) 1 v)) ∂Pα :=
            lintegral_map (ENNReal.measurable_ofReal.comp hgK_m) hclm
        _ = ∫⁻ v, ENNReal.ofReal (gK v) ∂Pα := by simp_rw [hgK_cl]
    rw [hLHS_eq, ← ofReal_integral_eq_lintegral_ofReal hgK_int (ae_of_all _ hgK_nn)]
    exact ENNReal.ofReal_le_ofReal hret
  have hS2_prod_fin : ∀ᵐ p : E × ℝ ∂μ0, FiniteSecondLoad (p.1 p.2.toNNReal) := by
    let secondLoadCl (z : ℕ → ℝ) : ℝ≥0∞ :=
      ∑' k : ℕ, ENNReal.ofReal ((k : ℝ) ^ 2 * clampUnit (z k))
    have hS2_meas : Measurable secondLoadCl :=
      Measurable.tsum fun k =>
        (ENNReal.continuous_ofReal.comp
          (continuous_const.mul (continuous_clampUnit.comp (continuous_apply k)))).measurable
    have hcomp_m : Measurable fun p : E × ℝ => secondLoadCl (p.1 p.2.toNNReal) :=
      hS2_meas.comp measurable_eval_uncurry'
    let C2 : ℝ := secondLoad y + (2 * lam * meanLoad y + lam) * 1 + lam ^ 2 * 1 ^ 2
    have hC20 : 0 ≤ C2 := by
      have h1 := secondLoad_nonneg hy.1
      have h2' := meanLoad_nonneg hy.1
      dsimp only [C2]; positivity
    have hProd_lint : ∫⁻ p : E × ℝ, secondLoadCl (p.1 p.2.toNNReal) ∂μ0 ≤ ENNReal.ofReal C2 := by
      rw [lintegral_prod_symm _ hcomp_m.aemeasurable]
      calc ∫⁻ u in Ioc (0 : ℝ) 1, ∫⁻ w, secondLoadCl (w u.toNNReal) ∂P0
          ≤ ∫⁻ _u in Ioc (0 : ℝ) 1, ENNReal.ofReal C2 := by
            refine setLIntegral_mono_ae measurable_const.aemeasurable
              (Eventually.of_forall fun u hu => ?_)
            have hcongr : (∫⁻ w, secondLoadCl (w u.toNNReal) ∂P0) =
                ∫⁻ w, (∑' k : ℕ, ENNReal.ofReal ((k : ℝ) ^ 2 * w u.toNNReal k)) ∂P0 := by
              refine lintegral_congr_ae ?_
              filter_upwards [hLaw0.mem_ae] with w hw
              exact tsum_congr fun k => by
                rw [clampUnit_of_mem
                  (infiniteSimplex_subset_cube (hw u.toNNReal) k (Set.mem_univ k))]
            rw [hcongr]
            refine (hLaw0.secondLoad_ennreal_bound u.toNNReal).trans (ENNReal.ofReal_le_ofReal ?_)
            have hu1 : (u.toNNReal : ℝ) ≤ 1 := by
              rw [Real.coe_toNNReal u hu.1.le]; exact hu.2
            have hsq : (u.toNNReal : ℝ) ^ 2 ≤ 1 ^ 2 :=
              pow_le_pow_left₀ u.toNNReal.coe_nonneg hu1 2
            have h1 : 0 ≤ 2 * lam * meanLoad y + lam :=
              add_nonneg (mul_nonneg (mul_nonneg zero_le_two hlam.le) (meanLoad_nonneg hy.1))
                hlam.le
            dsimp only [C2]
            nlinarith [sq_nonneg lam]
        _ = ENNReal.ofReal C2 * volume (Ioc (0 : ℝ) 1) := by rw [setLIntegral_const]
        _ = ENNReal.ofReal C2 := by
            rw [Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one]
    have hlt : ∀ᵐ p : E × ℝ ∂μ0, secondLoadCl (p.1 p.2.toNNReal) < ⊤ :=
      ae_lt_top hcomp_m (hProd_lint.trans_lt ENNReal.ofReal_lt_top).ne
    have hpm : ∀ᵐ p : E × ℝ ∂μ0, ∀ t : ℝ≥0, p.1 t ∈ infiniteSimplex :=
      Measure.quasiMeasurePreserving_fst.ae hLaw0.mem_ae
    filter_upwards [hpm, hlt] with p hp hfin
    have hz := hp p.2.toNNReal
    have hnn (k : ℕ) : 0 ≤ (k : ℝ) ^ 2 * p.1 p.2.toNNReal k := mul_nonneg (sq_nonneg _) (hz.1 k)
    refine summable_of_sum_range_le hnn (c := (secondLoadCl (p.1 p.2.toNNReal)).toReal) fun L => ?_
    have h1 : ENNReal.ofReal (∑ k ∈ Finset.range L, (k : ℝ) ^ 2 * p.1 p.2.toNNReal k) ≤
        secondLoadCl (p.1 p.2.toNNReal) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun k _ => hnn k]
      refine (ENNReal.sum_le_tsum (Finset.range L)).trans_eq ?_
      exact tsum_congr fun k => by
        rw [clampUnit_of_mem (infiniteSimplex_subset_cube hz k (Set.mem_univ k))]
    exact (ENNReal.ofReal_le_iff_le_toReal hfin.ne).mp h1
  let hInf (p : E × ℝ) : ℝ≥0∞ :=
    (if meanLoad (p.1 p.2.toNNReal) ≤ R1 ∧ R2 ≤ secondLoad (p.1 p.2.toNNReal)
      then (1 : ℝ≥0∞) else 0) * ENNReal.ofReal (apInfDG α lam 1 p.1)
  have hSInf_m : MeasurableSet {p : E × ℝ |
      meanLoad (p.1 p.2.toNNReal) ≤ R1 ∧ R2 ≤ secondLoad (p.1 p.2.toNNReal)} :=
    (measurableSet_le (measurable_meanLoad'.comp measurable_eval_uncurry') measurable_const).inter
      (measurableSet_le measurable_const (measurable_secondLoad'.comp measurable_eval_uncurry'))
  have hInf_m : Measurable hInf :=
    (measurable_const.ite hSInf_m measurable_const).mul
      (ENNReal.measurable_ofReal.comp ((measurable_apInfDG α lam 1).comp measurable_fst))
  have hFatou_pt : ∀ᵐ p : E × ℝ ∂μ0, hInf p ≤ atTop.liminf fun K => hK K p := by
    have hpm : ∀ᵐ p : E × ℝ ∂μ0, ∀ t : ℝ≥0, p.1 t ∈ infiniteSimplex :=
      Measure.quasiMeasurePreserving_fst.ae hLaw0.mem_ae
    have hdg : ∀ᵐ p : E × ℝ ∂μ0,
        Tendsto (fun K : ℕ => apTruncatedDG (K + 1) α lam 1 (projTailPath K p.1))
          atTop (𝓝 (apInfDG α lam 1 p.1)) :=
      Measure.quasiMeasurePreserving_fst.ae
        (apTruncatedDG_projTail_tendsto_ae hα.le hlam.le hy h2y 1)
    filter_upwards [hpm, hS2_prod_fin, hdg] with p hp h2p hdg_p
    by_cases hcond : meanLoad (p.1 p.2.toNNReal) ≤ R1 ∧ R2 ≤ secondLoad (p.1 p.2.toNNReal)
    · have hzm := hp p.2.toNNReal
      have h1z := h2p.finiteFirstLoad hzm
      have htend2 := tendsto_secondLoadFin_projTail' hzm h2p
      have hR2lt : R2' < secondLoad (p.1 p.2.toNNReal) := by
        dsimp only [R2] at hcond; linarith
      have hev2 : ∀ᶠ K : ℕ in atTop, R2' ≤ secondLoadFin (K + 1) (projTail K (p.1 p.2.toNNReal)) :=
        (htend2.eventually (eventually_ge_nhds hR2lt))
      have hev_eq : (fun K : ℕ => hK K p) =ᶠ[atTop]
          fun K => ENNReal.ofReal (apTruncatedDG (K + 1) α lam 1 (projTailPath K p.1)) := by
        filter_upwards [hev2] with K hK2
        have hK1 : meanLoadFin (K + 1) (projTail K (p.1 p.2.toNNReal)) ≤ R1 :=
          (meanLoadFin_projTail_le' hzm h1z K).trans hcond.1
        dsimp only [hK]
        simp only [hK1, hK2, and_self, ↓reduceIte, one_mul]
      have htend_h : Tendsto (fun K : ℕ => hK K p) atTop
          (𝓝 (ENNReal.ofReal (apInfDG α lam 1 p.1))) :=
        (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hdg_p).congr' hev_eq.symm
      rw [htend_h.liminf_eq]
      dsimp only [hInf]
      simp only [hcond, and_self, ↓reduceIte, one_mul, le_rfl]
    · dsimp only [hInf]
      simp only [hcond, ↓reduceIte, zero_mul, zero_le]
  have hInf_le : ∫⁻ p, hInf p ∂μ0 ≤ ENNReal.ofReal (1 / 8 : ℝ) := by
    calc ∫⁻ p, hInf p ∂μ0
        ≤ ∫⁻ p, atTop.liminf (fun K => hK K p) ∂μ0 := lintegral_mono_ae hFatou_pt
      _ ≤ atTop.liminf (fun K => ∫⁻ p, hK K p ∂μ0) := lintegral_liminf_le hKm
      _ ≤ ENNReal.ofReal (1 / 8 : ℝ) :=
          liminf_le_of_frequently_le' (Frequently.of_forall hStepA)
  let indInf (p : E × ℝ) : ℝ≥0∞ :=
    if meanLoad (p.1 p.2.toNNReal) ≤ R1 ∧ R2 ≤ secondLoad (p.1 p.2.toNNReal) then 1 else 0
  have hindInf_m : Measurable indInf := measurable_const.ite hSInf_m measurable_const
  let Ginf (w : E) : ℝ≥0∞ := ∫⁻ u, indInf (w, u) ∂ν
  have hGinf_m : Measurable Ginf := hindInf_m.lintegral_prod_right'
  have hGinf_cl (w : E) : Ginf (clampInfPath 1 w) = Ginf w := by
    dsimp only [Ginf]
    refine setLIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
    have hu1 : u.toNNReal ≤ 1 := Real.toNNReal_le_iff_le_coe.mpr (by simpa using hu.2)
    dsimp only [indInf]
    rw [clampInfPath_apply, min_eq_left hu1]
  have hStepB : (∫⁻ u in Ioc (0 : ℝ) 1,
      P {w | meanLoad (w u.toNNReal) ≤ R1 ∧ R2 ≤ secondLoad (w u.toNNReal)}) ≤
        ENNReal.ofReal (1 / 8 : ℝ) := by
    have hclm := (continuous_clampInfPath 1).measurable
    have hEqP : (∫⁻ u in Ioc (0 : ℝ) 1,
        P {w | meanLoad (w u.toNNReal) ≤ R1 ∧ R2 ≤ secondLoad (w u.toNNReal)}) =
        ∫⁻ p, hInf p ∂μ0 := by
      have h1 : (∫⁻ u in Ioc (0 : ℝ) 1,
          P {w | meanLoad (w u.toNNReal) ≤ R1 ∧ R2 ≤ secondLoad (w u.toNNReal)}) =
          ∫⁻ p, indInf p ∂μP := by
        rw [lintegral_prod_symm _ hindInf_m.aemeasurable]
        refine lintegral_congr fun u => ?_
        let Su : Set E := {w | meanLoad (w u.toNNReal) ≤ R1 ∧ R2 ≤ secondLoad (w u.toNNReal)}
        have hSum : MeasurableSet Su :=
          (measurableSet_le (measurable_meanLoad'.comp (continuous_eval_const _).measurable)
            measurable_const).inter
          (measurableSet_le measurable_const
            (measurable_secondLoad'.comp (continuous_eval_const _).measurable))
        rw [← lintegral_indicator_one hSum]
        refine lintegral_congr fun w => ?_
        by_cases hw : meanLoad (w u.toNNReal) ≤ R1 ∧ R2 ≤ secondLoad (w u.toNNReal)
        · have hw' : w ∈ Su := hw
          simp [indInf, hw, hw']
        · have hw' : w ∉ Su := hw
          simp [indInf, hw, hw']
      rw [h1, lintegral_prod _ hindInf_m.aemeasurable]
      change (∫⁻ w, Ginf w ∂P) = ∫⁻ p, hInf p ∂μ0
      calc ∫⁻ w, Ginf w ∂P
          = ∫⁻ w, Ginf (clampInfPath 1 w) ∂P := by simp_rw [hGinf_cl]
        _ = ∫⁻ w, Ginf w ∂(P.map (clampInfPath 1)) := (lintegral_map hGinf_m hclm).symm
        _ = ∫⁻ w, Ginf w ∂((P0.withDensity
              (fun w => ENNReal.ofReal (apInfDG α lam 1 w))).map (clampInfPath 1)) := by
            rw [apInfLaw_map_clampInfPath hα.le hlam.le hy h2y 1]
        _ = ∫⁻ w, Ginf (clampInfPath 1 w) ∂(P0.withDensity
              (fun w => ENNReal.ofReal (apInfDG α lam 1 w))) := lintegral_map hGinf_m hclm
        _ = ∫⁻ w, Ginf w ∂(P0.withDensity
              (fun w => ENNReal.ofReal (apInfDG α lam 1 w))) := by simp_rw [hGinf_cl]
        _ = ∫⁻ w, ENNReal.ofReal (apInfDG α lam 1 w) * Ginf w ∂P0 :=
            lintegral_withDensity_eq_lintegral_mul _
              (ENNReal.measurable_ofReal.comp (measurable_apInfDG α lam 1)) hGinf_m
        _ = ∫⁻ w, (∫⁻ u, hInf (w, u) ∂ν) ∂P0 := by
            refine lintegral_congr fun w => ?_
            dsimp only [Ginf, hInf]
            have hmw : Measurable fun u : ℝ => indInf (w, u) :=
              hindInf_m.comp ((measurable_const (a := w)).prodMk measurable_id)
            rw [mul_comm, ← lintegral_mul_const _ hmw]
        _ = ∫⁻ p, hInf p ∂μ0 := (lintegral_prod _ hInf_m.aemeasurable).symm
    exact hEqP.le.trans hInf_le
  have hStepC : ∀ u ∈ Ioc (0 : ℝ) 1,
      P {w | R1 < meanLoad (w u.toNNReal)} ≤ ENNReal.ofReal (1 / 8 : ℝ) := by
    intro u hu
    let Bu : Set E := {w | R1 < meanLoad (w u.toNNReal)}
    have hBum : MeasurableSet Bu :=
      measurableSet_lt measurable_const
        (measurable_meanLoad'.comp (continuous_eval_const u.toNNReal).measurable)
    have hmarkov : ENNReal.ofReal R1 * P Bu ≤ ∫⁻ w, ENNReal.ofReal (meanLoad (w u.toNNReal)) ∂P :=
      calc ENNReal.ofReal R1 * P Bu
          = ∫⁻ _w in Bu, ENNReal.ofReal R1 ∂P := by rw [setLIntegral_const]
        _ ≤ ∫⁻ w in Bu, ENNReal.ofReal (meanLoad (w u.toNNReal)) ∂P :=
            setLIntegral_mono' hBum fun w hw => ENNReal.ofReal_le_ofReal hw.le
        _ ≤ ∫⁻ w, ENNReal.ofReal (meanLoad (w u.toNNReal)) ∂P := setLIntegral_le_lintegral _ _
    have hbd : ∫⁻ w, ENNReal.ofReal (meanLoad (w u.toNNReal)) ∂P ≤
        ENNReal.ofReal (R1 * (1 / 8)) := by
      refine (hLaw.meanLoad_bound u.toNNReal).trans (ENNReal.ofReal_le_ofReal ?_)
      have hu1 : (u.toNNReal : ℝ) ≤ 1 := by rw [Real.coe_toNNReal u hu.1.le]; exact hu.2
      dsimp only [R1]
      nlinarith
    have hprod : ENNReal.ofReal R1 * P Bu ≤ ENNReal.ofReal R1 * ENNReal.ofReal (1 / 8 : ℝ) := by
      rw [← ENNReal.ofReal_mul hR1_pos.le]
      exact hmarkov.trans hbd
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hR1_pos).ne'
      ENNReal.ofReal_ne_top).mp hprod
  let φ (u : ℝ) : ℝ≥0∞ := P {w | R2 ≤ secondLoad (w u.toNNReal)}
  have hφ_m : Measurable φ := by
    let S2 : Set (E × ℝ) := {p | R2 ≤ secondLoad (p.1 p.2.toNNReal)}
    have hS2m : MeasurableSet S2 :=
      measurableSet_le measurable_const (measurable_secondLoad'.comp measurable_eval_uncurry')
    have hfun : φ = fun u => ∫⁻ w, S2.indicator (1 : E × ℝ → ℝ≥0∞) (w, u) ∂P := by
      funext u
      have hSu : MeasurableSet {w : E | R2 ≤ secondLoad (w u.toNNReal)} :=
        measurableSet_le measurable_const
          (measurable_secondLoad'.comp (continuous_eval_const _).measurable)
      dsimp only [φ]
      rw [← lintegral_indicator_one hSu]
      refine lintegral_congr fun w => ?_
      by_cases hw : R2 ≤ secondLoad (w u.toNNReal)
      · simp [S2, hw]
      · simp [S2, hw]
    rw [hfun]
    exact (measurable_one.indicator hS2m).lintegral_prod_left'
  have hφ_int : ∫⁻ u in Ioc (0 : ℝ) 1, φ u ≤ ENNReal.ofReal (1 / 4 : ℝ) := by
    have hle : ∀ u ∈ Ioc (0 : ℝ) 1,
        φ u ≤ P {w | meanLoad (w u.toNNReal) ≤ R1 ∧ R2 ≤ secondLoad (w u.toNNReal)} +
          ENNReal.ofReal (1 / 8 : ℝ) := by
      intro u hu
      have hsub : {w : E | R2 ≤ secondLoad (w u.toNNReal)} ⊆
          {w | meanLoad (w u.toNNReal) ≤ R1 ∧ R2 ≤ secondLoad (w u.toNNReal)} ∪
            {w | R1 < meanLoad (w u.toNNReal)} := by
        intro w hw
        rcases le_or_gt (meanLoad (w u.toNNReal)) R1 with h | h
        · exact Or.inl ⟨h, hw⟩
        · exact Or.inr h
      exact (measure_mono hsub).trans ((measure_union_le _ _).trans
        (add_le_add le_rfl (hStepC u hu)))
    have hA_m : Measurable fun u : ℝ =>
        P {w | meanLoad (w u.toNNReal) ≤ R1 ∧ R2 ≤ secondLoad (w u.toNNReal)} := by
      have hfun : (fun u : ℝ =>
          P {w | meanLoad (w u.toNNReal) ≤ R1 ∧ R2 ≤ secondLoad (w u.toNNReal)}) =
          fun u => ∫⁻ w, indInf (w, u) ∂P := by
        funext u
        have hSu : MeasurableSet {w : E |
            meanLoad (w u.toNNReal) ≤ R1 ∧ R2 ≤ secondLoad (w u.toNNReal)} :=
          (measurableSet_le (measurable_meanLoad'.comp (continuous_eval_const _).measurable)
            measurable_const).inter
          (measurableSet_le measurable_const
            (measurable_secondLoad'.comp (continuous_eval_const _).measurable))
        rw [← lintegral_indicator_one hSu]
        refine lintegral_congr fun w => ?_
        by_cases hw : meanLoad (w u.toNNReal) ≤ R1 ∧ R2 ≤ secondLoad (w u.toNNReal)
        · simp [indInf, hw]
        · simp [indInf, hw]
      rw [hfun]
      exact hindInf_m.lintegral_prod_left'
    calc ∫⁻ u in Ioc (0 : ℝ) 1, φ u
        ≤ ∫⁻ u in Ioc (0 : ℝ) 1,
            (P {w | meanLoad (w u.toNNReal) ≤ R1 ∧ R2 ≤ secondLoad (w u.toNNReal)} +
              ENNReal.ofReal (1 / 8 : ℝ)) :=
          setLIntegral_mono' measurableSet_Ioc hle
      _ = (∫⁻ u in Ioc (0 : ℝ) 1,
            P {w | meanLoad (w u.toNNReal) ≤ R1 ∧ R2 ≤ secondLoad (w u.toNNReal)}) +
            ∫⁻ _u in Ioc (0 : ℝ) 1, ENNReal.ofReal (1 / 8 : ℝ) :=
          lintegral_add_right _ measurable_const
      _ ≤ ENNReal.ofReal (1 / 8 : ℝ) + ENNReal.ofReal (1 / 8 : ℝ) := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one]
          exact add_le_add hStepB le_rfl
      _ = ENNReal.ofReal (1 / 4 : ℝ) := by
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have hex : ∃ u ∈ Ioc (0 : ℝ) 1, φ u ≤ ENNReal.ofReal (1 / 4 : ℝ) := by
    by_contra hnot
    push Not at hnot
    have hφ_real_int : Integrable (fun u => (φ u).toReal) ν :=
      Integrable.of_bound hφ_m.ennreal_toReal.aestronglyMeasurable 1 (ae_of_all _ fun u => by
        rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one))
    have hdiff_int : Integrable (fun u => (φ u).toReal - (1 / 4 : ℝ)) ν :=
      hφ_real_int.sub (integrable_const _)
    have hgt : ∀ u ∈ Ioc (0 : ℝ) 1, (1 / 4 : ℝ) < (φ u).toReal := by
      intro u hu
      have h1 := hnot u hu
      have h2 := ENNReal.toReal_strict_mono (measure_ne_top _ _) h1
      rwa [ENNReal.toReal_ofReal (by norm_num)] at h2
    have hpos : 0 < ∫ u in Ioc (0 : ℝ) 1, ((φ u).toReal - (1 / 4 : ℝ)) := by
      rw [integral_pos_iff_support_of_nonneg_ae]
      · have hsub : Ioc (0 : ℝ) 1 ⊆ Function.support (fun u => (φ u).toReal - (1 / 4 : ℝ)) :=
          fun u hu => ne_of_gt (sub_pos.mpr (hgt u hu))
        have hvol : 0 < ν (Ioc (0 : ℝ) 1) := by
          rw [Measure.restrict_apply_self, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one]
          exact zero_lt_one
        exact lt_of_lt_of_le hvol (measure_mono hsub)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        exact (sub_pos.mpr (hgt u hu)).le
      · exact hdiff_int
    have hle_real : (∫ u in Ioc (0 : ℝ) 1, (φ u).toReal) ≤ 1 / 4 := by
      have h1 : ENNReal.ofReal (∫ u in Ioc (0 : ℝ) 1, (φ u).toReal) =
          ∫⁻ u in Ioc (0 : ℝ) 1, φ u := by
        rw [ofReal_integral_eq_lintegral_ofReal hφ_real_int
          (ae_of_all _ fun _ => ENNReal.toReal_nonneg)]
        exact lintegral_congr fun u => ENNReal.ofReal_toReal (measure_ne_top _ _)
      exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp (h1.le.trans hφ_int)
    rw [integral_sub hφ_real_int (integrable_const _), setIntegral_const, smul_eq_mul,
      Measure.real_def, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one,
      one_mul] at hpos
    linarith
  obtain ⟨u, huI, huLe⟩ := hex
  let tstar : ℝ≥0 := u.toNNReal
  have htstar_le : tstar ≤ 1 := Real.toNNReal_le_iff_le_coe.mpr (by simpa using huI.2)
  have hgood : ENNReal.ofReal (3 / 4 : ℝ) ≤ P {w | secondLoad (w tstar) ≤ R2} := by
    have hBm : MeasurableSet {w : E | R2 ≤ secondLoad (w tstar)} :=
      measurableSet_le measurable_const
        (measurable_secondLoad'.comp (continuous_eval_const tstar).measurable)
    have hsub : {w : E | R2 ≤ secondLoad (w tstar)}ᶜ ⊆ {w | secondLoad (w tstar) ≤ R2} := by
      intro w hw
      have hw' : ¬ R2 ≤ secondLoad (w tstar) := hw
      exact le_of_lt (not_le.mp hw')
    calc ENNReal.ofReal (3 / 4 : ℝ)
        = 1 - ENNReal.ofReal (1 / 4 : ℝ) := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by norm_num)]; norm_num
      _ ≤ 1 - P {w | R2 ≤ secondLoad (w tstar)} := tsub_le_tsub_left huLe 1
      _ = P {w | R2 ≤ secondLoad (w tstar)}ᶜ := (prob_compl_eq_one_sub hBm).symm
      _ ≤ P {w | secondLoad (w tstar) ≤ R2} := measure_mono hsub
  have hAm : MeasurableSet {z : ℕ → ℝ | secondLoad z ≤ R2} :=
    measurableSet_le measurable_secondLoad' measurable_const
  have hstep := apInfLaw_click_of_good_event_at_time hα.le hlam.le hy h2y hAm
    (by norm_num : (0 : ℝ) ≤ 3 / 4) hq0 hq1 hgood (fun z hz h2z hRz =>
      (ENNReal.ofReal_le_ofReal (min_le_left p₂ 1)).trans (hsub₂ z hz h2z hRz))
  refine hstep.trans (measure_mono fun _ hw => ?_)
  exact le_trans hw (ENNReal.coe_le_coe.mpr (add_le_add htstar_le le_rfl))

theorem apInfLaw_uniform_click {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    ∃ T : ℝ≥0, ∃ p : ℝ, 0 < T ∧ 0 < p ∧ p < 1 ∧
      ∀ x ∈ infiniteSimplex, FiniteSecondLoad x →
        ENNReal.ofReal p ≤ apInfLaw α lam x {w | apInfClickTime w ≤ (T : ℝ≥0∞)} := by
  let C : ℝ := 4 * (1 + lam) / α
  have hC : 0 < C := by dsimp only [C]; positivity
  let κ : ℝ := Real.exp (-(4 * α * C / (1 - Real.exp (-2))))
  let L : ℝ := Real.log (4 / κ) / α
  let Rstar : ℝ := max 1 (max (4 * C) (4 * (lam / α + L) / 3))
  have hRstar_nn : 0 ≤ Rstar := le_trans zero_le_one (le_max_left _ _)
  have hLarge := apInfLaw_large_meanLoad_click hα hlam hC
  obtain ⟨T_B2, p_B2, hT_B2, hp_B2, hSmall⟩ := apInfLaw_meanLoad_sublevel_click hα hlam hRstar_nn
  let S : ℝ≥0 := max ((1 / α).toNNReal) T_B2
  have hS_pos : 0 < S := lt_of_lt_of_le hT_B2 (le_max_right _ _)
  let q : ℝ := min (min (κ / 2) p_B2) (1 / 2)
  have hκ_pos : 0 < κ := Real.exp_pos _
  have hq0 : 0 < q := lt_min (lt_min (by positivity) hp_B2) (by norm_num)
  have hq1 : q ≤ 1 := (min_le_right _ _).trans (by norm_num)
  let T : ℝ≥0 := 1 + S
  let p : ℝ := (3 / 4 : ℝ) * q
  have hp_lt1 : p < 1 := by
    have hq_half : q ≤ 1 / 2 := min_le_right _ _
    dsimp only [p]
    linarith
  refine ⟨T, p, lt_of_lt_of_le hS_pos le_add_self, by positivity, hp_lt1, fun x hx h2x => ?_⟩
  obtain ⟨tstar, htstar_le, hgood⟩ := apInfLaw_stageA_product_bound hα hlam.le hx h2x
  let A : Set (ℕ → ℝ) := {y | y 0 * meanLoad y ≤ C}
  have hAm : MeasurableSet A :=
    measurableSet_le ((measurable_pi_apply 0).mul measurable_meanLoad') measurable_const
  have hclickA : ∀ y ∈ infiniteSimplex, FiniteSecondLoad y → y ∈ A →
      ENNReal.ofReal q ≤ apInfLaw α lam y {w' | apInfClickTime w' ≤ (S : ℝ≥0∞)} := by
    intro y hy h2y hyA
    rcases le_total Rstar (meanLoad y) with hge | hle
    · calc ENNReal.ofReal q
          ≤ ENNReal.ofReal (κ / 2) :=
            ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans (min_le_left _ _))
        _ ≤ apInfLaw α lam y {w' | apInfClickTime w' ≤ (((1 / α).toNNReal : ℝ≥0) : ℝ≥0∞)} :=
            hLarge y hy h2y hge hyA
        _ ≤ apInfLaw α lam y {w' | apInfClickTime w' ≤ (S : ℝ≥0∞)} :=
            measure_mono fun _ hw => le_trans hw (ENNReal.coe_le_coe.mpr (le_max_left _ _))
    · calc ENNReal.ofReal q
          ≤ ENNReal.ofReal p_B2 :=
            ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans (min_le_right _ _))
        _ ≤ apInfLaw α lam y {w' | apInfClickTime w' ≤ (T_B2 : ℝ≥0∞)} :=
            hSmall y hy h2y hle
        _ ≤ apInfLaw α lam y {w' | apInfClickTime w' ≤ (S : ℝ≥0∞)} :=
            measure_mono fun _ hw => le_trans hw (ENNReal.coe_le_coe.mpr (le_max_right _ _))
  have hstep := apInfLaw_click_of_good_event_at_time hα.le hlam.le hx h2x hAm
    (by norm_num : (0 : ℝ) ≤ 3 / 4) hq0 hq1 hgood hclickA
  refine hstep.trans (measure_mono fun _ hw => ?_)
  exact le_trans hw (ENNReal.coe_le_coe.mpr (add_le_add htstar_le le_rfl))

theorem apInfLaw_martingale_zeroCoord_contDiff {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam)
    {x0 : ℕ → ℝ} (hx0 : x0 ∈ infiniteSimplex) (h2 : FiniteSecondLoad x0)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (s t : ℝ≥0) (hst : s ≤ t)
    (m : ℕ) (r : Fin m → ℝ≥0) (hr : ∀ j, r j ≤ s) (h : (Fin m → ℕ → ℝ) →ᵇ ℝ) :
    (∫ w, (f (w t 0) - f (w s 0) -
        ∫ u in (s : ℝ)..t, apInfZeroCoordOp α lam f (w u.toNNReal)) *
      h (fun j => w (r j)) ∂apInfLaw α lam x0) = 0 := by
  let P := apInfLaw α lam x0
  have hLaw := apInfLaw_isAPInfiniteSimplexLaw hα hlam hx0 h2
  let _ := hLaw.isProbabilityMeasure
  let E := C(ℝ≥0, ℕ → ℝ)
  have hstR : (s : ℝ) ≤ (t : ℝ) := by exact_mod_cast hst
  let ν : Measure ℝ := volume.restrict (Ioc (s : ℝ) (t : ℝ))
  have hν_fin : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  let μ : Measure (E × ℝ) := P.prod ν
  let M_mean : ℝ := meanLoad x0 + lam * (t : ℝ)
  have hM_nn : 0 ≤ M_mean := add_nonneg (meanLoad_nonneg hx0.1) (mul_nonneg hlam t.coe_nonneg)
  have hMean_int : Integrable (fun p : E × ℝ => meanLoad (p.1 p.2.toNNReal)) μ := by
    have hm : Measurable fun p : E × ℝ => meanLoad (p.1 p.2.toNNReal) :=
      measurable_meanLoad'.comp measurable_eval_uncurry'
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hle : ∫⁻ p, ‖meanLoad (p.1 p.2.toNNReal)‖ₑ ∂μ ≤
        ENNReal.ofReal (M_mean * ((t : ℝ) - s)) := by
      have hcongr : ∫⁻ p, ‖meanLoad (p.1 p.2.toNNReal)‖ₑ ∂μ =
          ∫⁻ p, ENNReal.ofReal (meanLoad (p.1 p.2.toNNReal)) ∂μ := by
        refine lintegral_congr_ae ?_
        have hpm : ∀ᵐ p : E × ℝ ∂μ, ∀ u : ℝ≥0, p.1 u ∈ infiniteSimplex :=
          Measure.quasiMeasurePreserving_fst.ae hLaw.mem_ae
        filter_upwards [hpm] with p hp
        exact Real.enorm_eq_ofReal (meanLoad_nonneg (hp p.2.toNNReal).1)
      rw [hcongr,
        lintegral_prod_symm (fun p : E × ℝ => ENNReal.ofReal (meanLoad (p.1 p.2.toNNReal)))
          (ENNReal.measurable_ofReal.comp hm).aemeasurable]
      calc ∫⁻ u in Ioc (s : ℝ) t, ∫⁻ w, ENNReal.ofReal (meanLoad (w u.toNNReal)) ∂P
          ≤ ∫⁻ _u in Ioc (s : ℝ) t, ENNReal.ofReal M_mean := by
            refine setLIntegral_mono_ae measurable_const.aemeasurable
              (Eventually.of_forall fun u hu => ?_)
            refine (hLaw.meanLoad_bound u.toNNReal).trans (ENNReal.ofReal_le_ofReal ?_)
            have hu0 : 0 ≤ u := le_trans s.coe_nonneg hu.1.le
            have hut : (u.toNNReal : ℝ) ≤ (t : ℝ) := by rw [Real.coe_toNNReal u hu0]; exact hu.2
            dsimp only [M_mean]
            nlinarith
        _ = ENNReal.ofReal M_mean * volume (Ioc (s : ℝ) t) := by rw [setLIntegral_const]
        _ = ENNReal.ofReal (M_mean * ((t : ℝ) - s)) := by
            rw [Real.volume_Ioc, ENNReal.ofReal_mul hM_nn]
    exact hle.trans_lt ENNReal.ofReal_lt_top
  have hMean_w_int : Integrable (fun w : E => ∫ u in (s : ℝ)..t, meanLoad (w u.toNNReal)) P := by
    simpa only [intervalIntegral.integral_of_le hstR] using hMean_int.integral_prod_left
  let H (w : E) : ℝ := h (fun j => w (r j))
  have hHc : Continuous H :=
    h.continuous.comp (continuous_pi fun j => continuous_eval_const (r j))
  have hHb (w : E) : ‖H w‖ ≤ ‖h‖ := h.norm_coe_le_norm _
  let defect (g : ℝ → ℝ) (w : E) : ℝ :=
    (g (w t 0) - g (w s 0) -
      ∫ u in (s : ℝ)..t, apInfZeroCoordOp α lam g (w u.toNNReal)) * H w
  have hOp_int : ∀ {g : ℝ → ℝ}, ContDiff ℝ 2 g →
      Integrable (fun p : E × ℝ => apInfZeroCoordOp α lam g (p.1 p.2.toNNReal)) μ := by
    intro g hg
    have hg1 : ContDiff ℝ 1 (deriv g) :=
      ((contDiff_succ_iff_deriv (n := 1)).mp (show ContDiff ℝ (1 + 1) g from hg)).2.2
    have hg1c : Continuous (deriv g) := hg1.continuous
    have hg2c : Continuous (deriv (deriv g)) := continuous_deriv_deriv_of_contDiff_two hg
    obtain ⟨C1, hC1⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := (1 : ℝ))).exists_bound_of_continuousOn
      hg1c.continuousOn
    obtain ⟨C2, hC2⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := (1 : ℝ))).exists_bound_of_continuousOn
      hg2c.continuousOn
    have hOp_m : Measurable fun p : E × ℝ => apInfZeroCoordOp α lam g (p.1 p.2.toNNReal) := by
      unfold apInfZeroCoordOp
      have hx0m : Measurable fun p : E × ℝ => p.1 p.2.toNNReal 0 :=
        (measurable_pi_apply 0).comp measurable_eval_uncurry'
      exact ((hx0m.mul (measurable_const.sub hx0m)).mul (hg2c.measurable.comp hx0m)).add
        ((((measurable_const.mul (measurable_meanLoad'.comp measurable_eval_uncurry')).mul hx0m).sub
          (measurable_const.mul hx0m)).mul (hg1c.measurable.comp hx0m))
    have hdom : Integrable (fun p : E × ℝ =>
        (|C2| + lam * |C1|) + (α * |C1|) * meanLoad (p.1 p.2.toNNReal)) μ :=
      (integrable_const _).add (hMean_int.const_mul _)
    refine hdom.mono' hOp_m.aestronglyMeasurable ?_
    have hpm : ∀ᵐ p : E × ℝ ∂μ, ∀ u : ℝ≥0, p.1 u ∈ infiniteSimplex :=
      Measure.quasiMeasurePreserving_fst.ae hLaw.mem_ae
    filter_upwards [hpm] with p hp
    have hx := hp p.2.toNNReal
    have h0 : p.1 p.2.toNNReal 0 ∈ Icc (0 : ℝ) 1 := infiniteSimplex_subset_cube hx 0 (mem_univ 0)
    have hd1 : |deriv g (p.1 p.2.toNNReal 0)| ≤ |C1| := by
      have := (hC1 _ h0).trans (le_abs_self C1); rwa [Real.norm_eq_abs] at this
    have hd2 : |deriv (deriv g) (p.1 p.2.toNNReal 0)| ≤ |C2| := by
      have := (hC2 _ h0).trans (le_abs_self C2); rwa [Real.norm_eq_abs] at this
    have hzprod : 0 ≤ p.1 p.2.toNNReal 0 * (1 - p.1 p.2.toNNReal 0) :=
      mul_nonneg h0.1 (sub_nonneg.mpr h0.2)
    have hzprod1 : p.1 p.2.toNNReal 0 * (1 - p.1 p.2.toNNReal 0) ≤ 1 := by
      nlinarith [sq_nonneg (p.1 p.2.toNNReal 0)]
    have hm0 : 0 ≤ meanLoad (p.1 p.2.toNNReal) := meanLoad_nonneg hx.1
    rw [Real.norm_eq_abs]
    unfold apInfZeroCoordOp
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hzprod, abs_mul]
    have ht1 : p.1 p.2.toNNReal 0 * (1 - p.1 p.2.toNNReal 0) *
        |deriv (deriv g) (p.1 p.2.toNNReal 0)| ≤ |C2| := by
      calc p.1 p.2.toNNReal 0 * (1 - p.1 p.2.toNNReal 0) *
            |deriv (deriv g) (p.1 p.2.toNNReal 0)|
          ≤ 1 * |C2| := mul_le_mul hzprod1 hd2 (abs_nonneg _) zero_le_one
        _ = |C2| := one_mul _
    have ht2 : |α * meanLoad (p.1 p.2.toNNReal) * p.1 p.2.toNNReal 0 -
        lam * p.1 p.2.toNNReal 0| ≤ α * meanLoad (p.1 p.2.toNNReal) + lam := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg hα hm0) h0.1),
        abs_of_nonneg (mul_nonneg hlam h0.1)]
      nlinarith [mul_nonneg hα hm0, h0.2]
    have ht3 : |α * meanLoad (p.1 p.2.toNNReal) * p.1 p.2.toNNReal 0 -
        lam * p.1 p.2.toNNReal 0| * |deriv g (p.1 p.2.toNNReal 0)| ≤
        (α * meanLoad (p.1 p.2.toNNReal) + lam) * |C1| :=
      mul_le_mul ht2 hd1 (abs_nonneg _) (by positivity)
    linarith
  have hdefect_int : ∀ {g : ℝ → ℝ}, ContDiff ℝ 2 g → Integrable (defect g) P := by
    intro g hg
    have hg0c : Continuous g := hg.continuous
    obtain ⟨C0, hC0⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := (1 : ℝ))).exists_bound_of_continuousOn
      hg0c.continuousOn
    have hgi (u : ℝ≥0) : Integrable (fun w : E => g (w u 0)) P := by
      refine Integrable.of_bound
        (hg0c.comp ((continuous_apply 0).comp (continuous_eval_const u))).aestronglyMeasurable
        |C0| ?_
      filter_upwards [hLaw.mem_ae] with w hw
      exact (hC0 _ (infiniteSimplex_subset_cube (hw u) 0 (mem_univ 0))).trans (le_abs_self C0)
    have hJi : Integrable (fun w : E =>
        ∫ u in (s : ℝ)..t, apInfZeroCoordOp α lam g (w u.toNNReal)) P := by
      simpa only [intervalIntegral.integral_of_le hstR] using (hOp_int hg).integral_prod_left
    exact (((hgi t).sub (hgi s)).sub hJi).mul_bdd hHc.aestronglyMeasurable (ae_of_all _ hHb)
  have hfd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf1 : ContDiff ℝ 1 (deriv f) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp (show ContDiff ℝ (1 + 1) f from hf)).2.2
  have hf1c : Continuous (deriv f) := hf1.continuous
  have hf1d : Differentiable ℝ (deriv f) := hf1.differentiable (by norm_num)
  have hf2c : Continuous (deriv (deriv f)) := continuous_deriv_deriv_of_contDiff_two hf
  have herror : ∀ (δ : ℝ), 0 ≤ δ → ∀ (v v' : ℝ → ℝ),
      (∀ z, HasDerivAt v (v' z) z) → Continuous v' → v 0 = 0 →
      (∀ z ∈ Icc (0 : ℝ) 1, |v' z| ≤ δ) → ∀ z ∈ Icc (0 : ℝ) 1, |v z| ≤ δ := by
    intro δ hδ v v' hd hc hz hb z hzi
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (0 : ℝ)) (b := z) (fun u _ => hd u) (hc.intervalIntegrable _ _)
    have hn := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := z) (f := v') (C := δ) (fun u hu =>
        hb u ⟨(uIoc_of_le hzi.1 ▸ hu).1.le, (uIoc_of_le hzi.1 ▸ hu).2.trans hzi.2⟩)
    rw [he, hz, sub_zero, Real.norm_eq_abs, sub_zero, abs_of_nonneg hzi.1] at hn
    exact hn.trans (mul_le_of_le_one_right hδ hzi.2)
  have happrox : ∀ eps : ℝ, 0 < eps → ∃ p : ℝ[X],
      (∀ z ∈ Icc (0 : ℝ) 1, |p.eval z - f z| ≤ eps) ∧
      (∀ z ∈ Icc (0 : ℝ) 1, |p.derivative.eval z - deriv f z| ≤ eps) ∧
      (∀ z ∈ Icc (0 : ℝ) 1, |p.derivative.derivative.eval z - deriv (deriv f) z| ≤ eps) := by
    intro eps heps
    obtain ⟨q, hq⟩ := exists_polynomial_near_of_continuousOn 0 1
      (deriv (deriv f)) hf2c.continuousOn eps heps
    let p : ℝ[X] := Polynomial.C (f 0) + Polynomial.C (deriv f 0) * Polynomial.X +
      ∑ j ∈ Finset.range (q.natDegree + 1),
        Polynomial.C (q.coeff j / (((j : ℝ) + 1) * ((j : ℝ) + 2))) * Polynomial.X ^ (j + 2)
    have hp2 : p.derivative.derivative = q := by
      dsimp [p]
      simp only [Polynomial.derivative_add, Polynomial.derivative_C, Polynomial.derivative_C_mul_X,
        zero_add, Polynomial.derivative_sum, Polynomial.derivative_C_mul_X_pow]
      conv_rhs => rw [q.as_sum_range_C_mul_X_pow]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 : (j : ℝ) + 1 ≠ 0 := by positivity
      have h2' : (j : ℝ) + 2 ≠ 0 := by positivity
      simp only [Nat.cast_add, Nat.cast_ofNat]
      congr 2
      field_simp
      simp [Nat.cast_add]
    have hp0 : p.eval 0 = f 0 := by simp [p, Polynomial.eval_finsetSum, pow_succ]
    have hp1 : p.derivative.eval 0 = deriv f 0 := by
      simp [p, Polynomial.eval_finsetSum, pow_succ]
    have hb2 : ∀ z ∈ Icc (0 : ℝ) 1,
        |p.derivative.derivative.eval z - deriv (deriv f) z| ≤ eps := by
      simpa only [hp2] using fun z hz => (hq z hz).le
    have hb1 : ∀ z ∈ Icc (0 : ℝ) 1, |p.derivative.eval z - deriv f z| ≤ eps :=
      herror eps heps.le (fun z => p.derivative.eval z - deriv f z)
        (fun z => p.derivative.derivative.eval z - deriv (deriv f) z)
        (fun z => (p.derivative.hasDerivAt z).sub (hf1d z).hasDerivAt)
        (p.derivative.derivative.continuous.sub hf2c) (sub_eq_zero.mpr hp1) hb2
    refine ⟨p, ?_, hb1, hb2⟩
    exact herror eps heps.le (fun z => p.eval z - f z)
      (fun z => p.derivative.eval z - deriv f z)
      (fun z => (p.hasDerivAt z).sub (hfd z).hasDerivAt)
      (p.derivative.continuous.sub hf1c) (sub_eq_zero.mpr hp0) hb1
  have hpoly_zero : ∀ p : ℝ[X], (∫ w, defect (fun z => p.eval z) w ∂P) = 0 := by
    intro p
    let lift0 (q : ℝ[X]) : MvPolynomial (Fin 1) ℝ :=
      Polynomial.aeval (MvPolynomial.X (0 : Fin 1)) q
    let g : MvPolynomial (Fin 1) ℝ := lift0 p
    have heval (q : ℝ[X]) (y : ℕ → ℝ) :
        MvPolynomial.eval (projFin 0 y) (lift0 q) = q.eval (y 0) := by
      induction q using Polynomial.induction_on' with
      | add q1 q2 ih1 ih2 => simp [lift0, ih1, ih2]
      | monomial n a => simp [lift0, Polynomial.aeval_monomial, projFin]
    have hpderiv1 (q : ℝ[X]) : pderiv (0 : Fin 1) (lift0 q) = lift0 q.derivative := by
      induction q using Polynomial.induction_on with
      | C a =>
        dsimp only [lift0]
        rw [Polynomial.aeval_C, MvPolynomial.algebraMap_eq, pderiv_C, Polynomial.derivative_C,
          map_zero]
      | add q1 q2 ih1 ih2 =>
        have hadd (a b : ℝ[X]) : lift0 (a + b) = lift0 a + lift0 b := map_add _ a b
        rw [hadd, map_add, ih1, ih2, Polynomial.derivative_add, hadd]
      | monomial n a ih =>
        have hmul : Polynomial.C a * Polynomial.X ^ (n + 1) =
            (Polynomial.C a * Polynomial.X ^ n) * Polynomial.X := by
          rw [pow_succ, mul_assoc]
        rw [hmul]
        have h1 : lift0 ((Polynomial.C a * Polynomial.X ^ n) * Polynomial.X) =
            lift0 (Polynomial.C a * Polynomial.X ^ n) * MvPolynomial.X 0 := by
          simp [lift0]
        rw [h1, Derivation.leibniz, ih, pderiv_X_self,
          Polynomial.derivative_mul (f := Polynomial.C a * Polynomial.X ^ n) (g := Polynomial.X),
          Polynomial.derivative_X]
        simp only [lift0, map_add, map_mul, Polynomial.aeval_X, smul_eq_mul, mul_one]
        ring
    have hgen (y : ℕ → ℝ) :
        apInfGenerator α lam g y = apInfZeroCoordOp α lam (fun z => p.eval z) y := by
      have hd1 : deriv (fun z => p.eval z) (y 0) = p.derivative.eval (y 0) := p.deriv
      have hd2 : deriv (deriv (fun z => p.eval z)) (y 0) = p.derivative.derivative.eval (y 0) := by
        have he : deriv (fun z => p.eval z) = fun z => p.derivative.eval z :=
          funext fun z => p.deriv
        rw [he]
        exact p.derivative.deriv
      unfold apInfGenerator apInfDrift apInfZeroCoordOp
      rw [hd1, hd2]
      change (∑ i : Fin 1, ∑ j : Fin 1,
          y i.val * ((if i = j then (1 : ℝ) else 0) - y j.val) *
            MvPolynomial.eval (projFin 0 y) (pderiv i (pderiv j (lift0 p)))) +
        ∑ i : Fin 1,
          (α * (meanLoad y - (i.val : ℝ)) * y i.val +
            lam * ((if i.val = 0 then 0 else y (i.val - 1)) - y i.val)) *
            MvPolynomial.eval (projFin 0 y) (pderiv i (lift0 p)) = _
      simp only [Fin.sum_univ_one, Fin.val_zero, ↓reduceIte, Nat.cast_zero, sub_zero, zero_sub,
        hpderiv1, heval]
      ring
    have hm := hLaw.martingale 0 g s t hst m r hr h
    simpa only [defect, H, g, heval p, hgen] using hm
  let Lconst : ℝ :=
    (2 + ((t : ℝ) - s) * (1 + lam) + α * ∫ w, (∫ u in (s : ℝ)..t, meanLoad (w u.toNNReal)) ∂P) *
      ‖h‖
  have hmain : ∀ eps : ℝ, 0 < eps → |∫ w, defect f w ∂P| ≤ Lconst * eps := by
    intro eps heps
    obtain ⟨p, hp0, hp1, hp2⟩ := happrox eps heps
    have hpC : ContDiff ℝ 2 (fun z => p.eval z) := by
      have h1 : (fun z => p.eval z) = fun z => ∑ j ∈ Finset.range (p.natDegree + 1),
          p.coeff j * z ^ j := by
        ext z; conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
        simp [Polynomial.eval_finsetSum]
      rw [h1]
      exact ContDiff.sum fun j _ => contDiff_const.mul (contDiff_id.pow j)
    have hAerr (y : ℕ → ℝ) (hy : y ∈ infiniteSimplex) :
        |apInfZeroCoordOp α lam (fun z => p.eval z) y - apInfZeroCoordOp α lam f y| ≤
          (1 + lam + α * meanLoad y) * eps := by
      have h0 : y 0 ∈ Icc (0 : ℝ) 1 := infiniteSimplex_subset_cube hy 0 (mem_univ 0)
      have hzprod : 0 ≤ y 0 * (1 - y 0) := mul_nonneg h0.1 (sub_nonneg.mpr h0.2)
      have hzprod1 : y 0 * (1 - y 0) ≤ 1 := by nlinarith [sq_nonneg (y 0)]
      have hm0 : 0 ≤ meanLoad y := meanLoad_nonneg hy.1
      have hd1 : deriv (fun z => p.eval z) (y 0) = p.derivative.eval (y 0) := p.deriv
      have hd2 : deriv (deriv (fun z => p.eval z)) (y 0) = p.derivative.derivative.eval (y 0) := by
        have he : deriv (fun z => p.eval z) = fun z => p.derivative.eval z :=
          funext fun z => p.deriv
        rw [he]
        exact p.derivative.deriv
      unfold apInfZeroCoordOp
      rw [hd1, hd2]
      have hsplit : y 0 * (1 - y 0) * p.derivative.derivative.eval (y 0) +
          (α * meanLoad y * y 0 - lam * y 0) * p.derivative.eval (y 0) -
          (y 0 * (1 - y 0) * deriv (deriv f) (y 0) +
            (α * meanLoad y * y 0 - lam * y 0) * deriv f (y 0)) =
          (y 0 * (1 - y 0)) * (p.derivative.derivative.eval (y 0) - deriv (deriv f) (y 0)) +
          (α * meanLoad y * y 0 - lam * y 0) * (p.derivative.eval (y 0) - deriv f (y 0)) := by
        ring
      rw [hsplit]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul (y 0 * (1 - y 0)) _, abs_of_nonneg hzprod, abs_mul]
      have ht1 := mul_le_mul hzprod1 (hp2 (y 0) h0) (abs_nonneg _) zero_le_one
      have hdrift : |α * meanLoad y * y 0 - lam * y 0| ≤ α * meanLoad y + lam := by
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg (mul_nonneg (mul_nonneg hα hm0) h0.1),
          abs_of_nonneg (mul_nonneg hlam h0.1)]
        nlinarith [mul_nonneg hα hm0, h0.2]
      have ht2 := mul_le_mul hdrift (hp1 (y 0) h0) (abs_nonneg _) (by positivity)
      linarith
    have hpt : ∀ᵐ w ∂P, |defect f w - defect (fun z => p.eval z) w| ≤
        (2 + ((t : ℝ) - s) * (1 + lam) + α * ∫ u in (s : ℝ)..t, meanLoad (w u.toNNReal)) *
          ‖h‖ * eps := by
      filter_upwards [hLaw.mem_ae, (hOp_int hf).prod_right_ae, (hOp_int hpC).prod_right_ae,
        hMean_int.prod_right_ae] with w hw hfi hpi hmi
      have h0t : w t 0 ∈ Icc (0 : ℝ) 1 := infiniteSimplex_subset_cube (hw t) 0 (mem_univ 0)
      have h0s : w s 0 ∈ Icc (0 : ℝ) 1 := infiniteSimplex_subset_cube (hw s) 0 (mem_univ 0)
      have hfi' : IntervalIntegrable (fun u : ℝ => apInfZeroCoordOp α lam f (w u.toNNReal))
          volume s t := (intervalIntegrable_iff_integrableOn_Ioc_of_le hstR).mpr hfi
      have hpi' : IntervalIntegrable
          (fun u : ℝ => apInfZeroCoordOp α lam (fun z => p.eval z) (w u.toNNReal)) volume s t :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hstR).mpr hpi
      have hmi' : IntervalIntegrable (fun u : ℝ => meanLoad (w u.toNNReal)) volume s t :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hstR).mpr hmi
      have hI : |(∫ u in (s : ℝ)..t, apInfZeroCoordOp α lam (fun z => p.eval z) (w u.toNNReal)) -
          ∫ u in (s : ℝ)..t, apInfZeroCoordOp α lam f (w u.toNNReal)| ≤
          (((t : ℝ) - s) * (1 + lam) + α * ∫ u in (s : ℝ)..t, meanLoad (w u.toNNReal)) * eps := by
        rw [← intervalIntegral.integral_sub hpi' hfi']
        have hdom_int : IntervalIntegrable
            (fun u : ℝ => (1 + lam + α * meanLoad (w u.toNNReal)) * eps) volume s t :=
          (intervalIntegrable_const.add (hmi'.const_mul α)).mul_const eps
        calc |∫ u in (s : ℝ)..t, (apInfZeroCoordOp α lam (fun z => p.eval z) (w u.toNNReal) -
              apInfZeroCoordOp α lam f (w u.toNNReal))|
            ≤ ∫ u in (s : ℝ)..t, |apInfZeroCoordOp α lam (fun z => p.eval z) (w u.toNNReal) -
                apInfZeroCoordOp α lam f (w u.toNNReal)| :=
              intervalIntegral.abs_integral_le_integral_abs hstR
          _ ≤ ∫ u in (s : ℝ)..t, (1 + lam + α * meanLoad (w u.toNNReal)) * eps :=
              intervalIntegral.integral_mono_on hstR (hpi'.sub hfi').abs hdom_int
                fun u _ => hAerr (w u.toNNReal) (hw u.toNNReal)
          _ = (((t : ℝ) - s) * (1 + lam) + α * ∫ u in (s : ℝ)..t, meanLoad (w u.toNNReal)) *
                eps := by
              rw [intervalIntegral.integral_mul_const,
                intervalIntegral.integral_add intervalIntegrable_const (hmi'.const_mul α),
                intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul]
      have heq : defect f w - defect (fun z => p.eval z) w =
          ((f (w t 0) - p.eval (w t 0)) - (f (w s 0) - p.eval (w s 0)) +
            ((∫ u in (s : ℝ)..t, apInfZeroCoordOp α lam (fun z => p.eval z) (w u.toNNReal)) -
              ∫ u in (s : ℝ)..t, apInfZeroCoordOp α lam f (w u.toNNReal))) * H w := by
        dsimp only [defect]
        ring
      rw [heq, abs_mul]
      have h1 : |f (w t 0) - p.eval (w t 0)| ≤ eps := by
        rw [abs_sub_comm]; exact hp0 (w t 0) h0t
      have h2' : |f (w s 0) - p.eval (w s 0)| ≤ eps := by
        rw [abs_sub_comm]; exact hp0 (w s 0) h0s
      have hsum : |(f (w t 0) - p.eval (w t 0)) - (f (w s 0) - p.eval (w s 0)) +
          ((∫ u in (s : ℝ)..t, apInfZeroCoordOp α lam (fun z => p.eval z) (w u.toNNReal)) -
            ∫ u in (s : ℝ)..t, apInfZeroCoordOp α lam f (w u.toNNReal))| ≤
          (2 + ((t : ℝ) - s) * (1 + lam) + α * ∫ u in (s : ℝ)..t, meanLoad (w u.toNNReal)) *
            eps := by
        refine (abs_add_le _ _).trans ?_
        have htri := abs_sub (f (w t 0) - p.eval (w t 0)) (f (w s 0) - p.eval (w s 0))
        linarith
      have hH : |H w| ≤ ‖h‖ := by simpa only [Real.norm_eq_abs] using hHb w
      calc _ ≤ ((2 + ((t : ℝ) - s) * (1 + lam) + α * ∫ u in (s : ℝ)..t, meanLoad (w u.toNNReal)) *
              eps) * ‖h‖ := mul_le_mul hsum hH (abs_nonneg _) (by
                have hmi_nn : 0 ≤ ∫ u in (s : ℝ)..t, meanLoad (w u.toNNReal) :=
                  intervalIntegral.integral_nonneg hstR fun u _ =>
                    meanLoad_nonneg (hw u.toNNReal).1
                have : 0 ≤ (t : ℝ) - s := sub_nonneg.mpr hstR
                positivity)
        _ = (2 + ((t : ℝ) - s) * (1 + lam) + α * ∫ u in (s : ℝ)..t, meanLoad (w u.toNNReal)) *
              ‖h‖ * eps := by ring
    have hdiff_int := (hdefect_int hf).sub (hdefect_int hpC)
    have hdom_int : Integrable (fun w : E =>
        (2 + ((t : ℝ) - s) * (1 + lam) + α * ∫ u in (s : ℝ)..t, meanLoad (w u.toNNReal)) *
          ‖h‖ * eps) P :=
      (((integrable_const _).add (hMean_w_int.const_mul α)).mul_const ‖h‖).mul_const eps
    calc |∫ w, defect f w ∂P|
        = |∫ w, (defect f w - defect (fun z => p.eval z) w) ∂P| := by
          rw [integral_sub (hdefect_int hf) (hdefect_int hpC), hpoly_zero p, sub_zero]
      _ ≤ ∫ w, |defect f w - defect (fun z => p.eval z) w| ∂P := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun w => defect f w - defect (fun z => p.eval z) w)
      _ ≤ ∫ w, (2 + ((t : ℝ) - s) * (1 + lam) +
            α * ∫ u in (s : ℝ)..t, meanLoad (w u.toNNReal)) * ‖h‖ * eps ∂P :=
          integral_mono_ae hdiff_int.abs hdom_int hpt
      _ = Lconst * eps := by
          rw [integral_mul_const, integral_mul_const,
            integral_add (integrable_const _) (hMean_w_int.const_mul α),
            integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one,
            one_mul, integral_const_mul]
  have hLnn : 0 ≤ Lconst := by
    have hmi_nn : 0 ≤ ∫ w, (∫ u in (s : ℝ)..t, meanLoad (w u.toNNReal)) ∂P :=
      integral_nonneg_of_ae (hLaw.mem_ae.mono fun w hw =>
        intervalIntegral.integral_nonneg hstR fun u _ => meanLoad_nonneg (hw u.toNNReal).1)
    have : 0 ≤ (t : ℝ) - s := sub_nonneg.mpr hstR
    dsimp only [Lconst]
    positivity
  have hzero : |∫ w, defect f w ∂P| ≤ 0 := by
    by_contra hpos
    push Not at hpos
    let eps : ℝ := |∫ w, defect f w ∂P| / (2 * (Lconst + 1))
    have heps : 0 < eps := div_pos hpos (by linarith)
    have hle := hmain eps heps
    have hlt : Lconst * eps < |∫ w, defect f w ∂P| := by
      dsimp only [eps]
      have hden : 0 < 2 * (Lconst + 1) := by linarith
      rw [mul_div_assoc', div_lt_iff₀ hden]
      nlinarith
    linarith
  exact abs_nonpos_iff.mp hzero

theorem audiffren_pardoux_infinite_simplex_theorem1_and_theorem2 {α lam : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) :
    ∃ T : ℝ≥0, ∃ p : ℝ, 0 < T ∧ 0 < p ∧ p < 1 ∧
      IsAPMarkovFamily α lam (apInfLaw α lam) ∧
      ∀ x0 ∈ infiniteSimplex, FiniteSecondLoad x0 →
        IsAPInfiniteSimplexLaw α lam x0 (apInfLaw α lam x0) ∧
        (∀ n : ℕ,
          apInfLaw α lam x0 {w | ((((n : ℝ≥0) * T : ℝ≥0) : ℝ≥0∞) < apInfClickTime w)} ≤
            ENNReal.ofReal ((1 - p) ^ n)) ∧
        (∀ᵐ w ∂apInfLaw α lam x0, apInfClickTime w < ⊤) ∧
        (∀ᵐ w ∂apInfLaw α lam x0, ∃ τ : ℝ≥0, ∀ t : ℝ≥0, τ ≤ t → w t 0 = 0) ∧
        (∀ η : ℝ, 0 < η → η < -Real.log (1 - p) / (T : ℝ) →
          ∫⁻ w, ENNReal.ofReal (Real.exp (η * (apInfClickTime w).toReal)) ∂apInfLaw α lam x0 ≤
            ENNReal.ofReal (Real.exp (η * (T : ℝ)) /
              (1 - Real.exp (η * (T : ℝ)) * (1 - p)))) := by
  obtain ⟨T, p, hT, hp0, hp1, hunif⟩ := apInfLaw_uniform_click hα hlam
  have hFam : IsAPMarkovFamily α lam (apInfLaw α lam) := apInfLaw_isAPMarkovFamily hα.le hlam.le
  refine ⟨T, p, hT, hp0, hp1, hFam, fun x0 hx0 h2x0 => ?_⟩
  have hLaw := apInfLaw_isAPInfiniteSimplexLaw hα.le hlam.le hx0 h2x0
  obtain ⟨hgeom, hfin, hexp⟩ :=
    hFam.exp_click_moment_of_uniform_click hT hp0 hp1 hunif hx0 h2x0
  have habs_ev : ∀ᵐ w ∂apInfLaw α lam x0, ∃ τ : ℝ≥0, ∀ t : ℝ≥0, τ ≤ t → w t 0 = 0 := by
    filter_upwards [hfin, apInfLaw_zeroCoord_lower_absorbing_ae hα.le hlam.le hx0 h2x0]
      with w hwfin habs
    lift apInfClickTime w to ℝ≥0 using hwfin.ne with τ hτ
    obtain ⟨s, hs, hs0⟩ := (apInfClickTime_le_iff w τ).mp hτ.ge
    exact ⟨τ, fun t ht => habs s t (hs.trans ht) hs0⟩
  exact ⟨hLaw, hgeom, hfin, habs_ev, hexp⟩

end Theorem2Assembly

end Rhone.Diffusion.AudiffrenPardouxInfiniteLaw
