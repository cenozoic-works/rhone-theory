/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.TwoLocus.HillRobertson
public import Rhone.Diffusion.WrightFisher.AbsorptionPolynomial
public import Rhone.Diffusion.WrightFisher.BoundaryAbsorption
public import Mathlib.Analysis.Calculus.ContDiff.Polynomial
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Positive recombination strictly increases Hill–Robertson diffusion fixation

For the four-haplotype additive equal-effect recombining Wright–Fisher diffusion on the
simplex `(x_AB, x_Ab, x_aB, x_ab)` with selection coefficient `σ > 0` and crossover rate
`ρ > 0` (Durrett 2008, §§8.2–8.3):
- The focal allele frequency `p = x_AB + x_aB` has generator drift `σ * G`, where
  `G = x_AB x_Ab + 2 x_AB x_ab + x_aB x_ab = p(1 - p) + D` satisfies `0 ≤ G ≤ 2 p(1 - p)`.
- At complete linkage (`ρ = 0`, `x_AB = 0`), the generator reduces to `hillRobertsonGenerator σ`.
- From full repulsion `x₀ = (0, 1/2, 1/2, 0)`, the zero-recombination formula gives `1/2`,
  while `L G(x₀) = ρ / 4 > 0` pushes `E[G(X_u)] > 0` for small `u > 0`, whence `E[p(X_t)]`
  stays bounded strictly above `1/2`.
- Global `C²` exponential-weighted absorption polynomials prove finite focal boundary hitting
  and nonnegative supermartingales prove focal boundary absorption, yielding
  `P(B fixes) > 1/2 = hillRobertsonFixation σ (1/2) 1`.

This refutes carrying Durrett (2008), eq. (8.12), unchanged to the Wright–Fisher diffusion with
positive recombination.

Source: durrett2008, §8.2, Theorems 8.6–8.7, and §8.3, Theorems 8.14–8.15, eq. (8.12),
pp. 322–336. -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Polynomial Filter Topology Set Rhone.Probability
open scoped NNReal BoundedContinuousFunction

/-- The closed four-haplotype frequency simplex `(x_AB, x_Ab, x_aB, x_ab)`. -/
def hapSimplex : Set (Fin 4 → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i : Fin 4, x i = 1}

/-- Marginal frequency of the focal allele `B`: `p = x_AB + x_aB`. -/
def hapFocalFreq (x : Fin 4 → ℝ) : ℝ := x 0 + x 2

/-- Marginal frequency of the background allele `A`: `a = x_AB + x_Ab`. -/
def hapOtherFreq (x : Fin 4 → ℝ) : ℝ := x 0 + x 1

/-- Linkage disequilibrium `D = x_AB x_ab - x_Ab x_aB`. -/
def hapLD (x : Fin 4 → ℝ) : ℝ := x 0 * x 3 - x 1 * x 2

/-- Coupling polynomial `G = p(1 - p) + D = x_AB x_Ab + 2 x_AB x_ab + x_aB x_ab`. -/
def hapCoupling (x : Fin 4 → ℝ) : ℝ := x 0 * x 1 + 2 * x 0 * x 3 + x 2 * x 3

/-- Additive favoured-allele count per haplotype `(AB, Ab, aB, ab)`. -/
def hapScore : Fin 4 → ℝ := ![2, 1, 1, 0]

/-- Recombination LD sign per haplotype `(AB, Ab, aB, ab)`. -/
def hapSign : Fin 4 → ℝ := ![1, -1, -1, 1]

/-- Drift of haplotype `i` under equal additive selection `σ` and recombination `ρ`. -/
def hapDrift (σ ρ : ℝ) (x : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  σ * x i * (hapScore i - hapOtherFreq x - hapFocalFreq x) - hapSign i * ρ * hapLD x

/-- Full repulsion starting point `(0, 1/2, 1/2, 0)`. -/
noncomputable def fullRepulsionPoint : Fin 4 → ℝ := ![0, 1 / 2, 1 / 2, 0]

/-- Coordinate partial derivative `∂_i f(x)` along basis coordinate `i : Fin 4`. -/
noncomputable def coordDeriv (i : Fin 4) (f : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  deriv (fun u => f (Function.update x i u)) (x i)

/-- Four-haplotype equal-additive-effect recombining Wright–Fisher diffusion generator.
Source: durrett2008, §8.2, Theorem 8.6 and §8.3, eq. (8.11)–(8.13). -/
noncomputable def recombHillRobertsonGenerator (σ ρ : ℝ) (f : (Fin 4 → ℝ) → ℝ)
    (x : Fin 4 → ℝ) : ℝ :=
  (∑ i : Fin 4, ∑ j : Fin 4,
    (if i = j then x i * (1 - x i) else -(x i * x j)) / 2 *
      coordDeriv i (coordDeriv j f) x) +
  ∑ i : Fin 4, hapDrift σ ρ x i * coordDeriv i f x

/-- Martingale-problem law for the four-haplotype recombining Hill–Robertson diffusion. -/
structure IsRecombHillRobertsonDiffusionLaw (σ ρ : ℝ) (x0 : Fin 4 → ℝ)
    (P : Measure C(ℝ≥0, Fin 4 → ℝ)) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure P
  start : ∀ᵐ w ∂P, w 0 = x0
  mem : ∀ᵐ w ∂P, ∀ t : ℝ≥0, w t ∈ hapSimplex
  martingale : ∀ f : (Fin 4 → ℝ) → ℝ, ContDiff ℝ 2 f →
    ∀ s t : ℝ≥0, s ≤ t → ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s) →
      ∀ h : (Fin k → Fin 4 → ℝ) →ᵇ ℝ,
        (∫ w, (f (w t) - f (w s) -
          (∫ u in (s : ℝ)..(t : ℝ), recombHillRobertsonGenerator σ ρ f (w u.toNNReal))) *
            h (fun j => w (r j)) ∂P) = 0

theorem IsRecombHillRobertsonDiffusionLaw.dynkin {σ ρ : ℝ} {x0 : Fin 4 → ℝ}
    {P : Measure C(ℝ≥0, Fin 4 → ℝ)}
    (hP : IsRecombHillRobertsonDiffusionLaw σ ρ x0 P) :
    ∀ f : (Fin 4 → ℝ) → ℝ, ContDiff ℝ 2 f → ∀ t : ℝ≥0,
      (∫ w, f (w t) - f (w 0) -
        (∫ u in (0 : ℝ)..(t : ℝ), recombHillRobertsonGenerator σ ρ f (w u.toNNReal)) ∂P) = 0 := by
  intro f hf t
  simpa only [BoundedContinuousFunction.const_apply, mul_one, NNReal.coe_zero] using
    hP.martingale f hf 0 t bot_le 0 Fin.elim0 (fun i => i.elim0) (.const _ 1)

theorem hapFocalFreq_mem {x : Fin 4 → ℝ} (hx : x ∈ hapSimplex) :
    hapFocalFreq x ∈ Icc (0 : ℝ) 1 := by
  have h0 := hx.1 0
  have h1 := hx.1 1
  have h2 := hx.1 2
  have h3 := hx.1 3
  have hs := hx.2
  rw [Fin.sum_univ_four] at hs
  unfold hapFocalFreq
  constructor <;> linarith

/-- Simplex bounds `0 ≤ G(x) ≤ 2 p(1 - p)` on the coupling polynomial. -/
theorem hapCoupling_bounds {x : Fin 4 → ℝ} (hx : x ∈ hapSimplex) :
    0 ≤ hapCoupling x ∧ hapCoupling x ≤ 2 * (hapFocalFreq x * (1 - hapFocalFreq x)) := by
  have h0 := hx.1 0
  have h1 := hx.1 1
  have h2 := hx.1 2
  have h3 := hx.1 3
  have hs := hx.2
  rw [Fin.sum_univ_four] at hs
  have hsub : 1 - hapFocalFreq x = x 1 + x 3 := by unfold hapFocalFreq; linarith
  unfold hapCoupling
  rw [hsub]
  unfold hapFocalFreq
  constructor
  · nlinarith [mul_nonneg h0 h1, mul_nonneg h0 h3, mul_nonneg h2 h3]
  · nlinarith [mul_nonneg h0 h1, mul_nonneg h1 h2, mul_nonneg h2 h3]

private theorem coordDeriv_scalar_focal {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ)
    (i : Fin 4) (x : Fin 4 → ℝ) :
    coordDeriv i (fun y => φ (hapFocalFreq y)) x =
      if i = 0 ∨ i = 2 then deriv φ (hapFocalFreq x) else 0 := by
  unfold coordDeriv hapFocalFreq
  fin_cases i
  · have hlin : HasDerivAt (fun u => u + x 2) 1 (x 0) := (hasDerivAt_id' (x 0)).add_const (x 2)
    have hcomp : HasDerivAt (fun u => φ (u + x 2)) (deriv φ (x 0 + x 2) * 1) (x 0) :=
      (hφ (x 0 + x 2)).hasDerivAt.comp (x 0) hlin
    simpa [Function.update] using hcomp.deriv
  · simp [Function.update, deriv_const]
  · have hlin : HasDerivAt (fun u => x 0 + u) 1 (x 2) := (hasDerivAt_id' (x 2)).const_add (x 0)
    have hcomp : HasDerivAt (fun u => φ (x 0 + u)) (deriv φ (x 0 + x 2) * 1) (x 2) :=
      (hφ (x 0 + x 2)).hasDerivAt.comp (x 2) hlin
    simpa [Function.update] using hcomp.deriv
  · simp [Function.update, deriv_const]

/-- Action of the four-type recombining generator on any `C²` function of focal frequency `p`. -/
theorem recombHillRobertsonGenerator_scalar_focal (σ ρ : ℝ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) {x : Fin 4 → ℝ} (hx : x ∈ hapSimplex) :
    recombHillRobertsonGenerator σ ρ (fun y => φ (hapFocalFreq y)) x =
      hapFocalFreq x * (1 - hapFocalFreq x) / 2 * deriv (deriv φ) (hapFocalFreq x) +
        σ * hapCoupling x * deriv φ (hapFocalFreq x) := by
  have hφ1 : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hφ2 : Differentiable ℝ (deriv φ) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hφ).2.2.differentiable (by norm_num)
  have hd1 (j : Fin 4) : coordDeriv j (fun y => φ (hapFocalFreq y)) =
      fun y => if j = 0 ∨ j = 2 then deriv φ (hapFocalFreq y) else 0 :=
    funext fun y => coordDeriv_scalar_focal hφ1 j y
  have hd2 (i j : Fin 4) : coordDeriv i (coordDeriv j (fun y => φ (hapFocalFreq y))) x =
      if (i = 0 ∨ i = 2) ∧ (j = 0 ∨ j = 2) then deriv (deriv φ) (hapFocalFreq x) else 0 := by
    rw [hd1 j]
    by_cases hj : j = 0 ∨ j = 2
    · simp only [hj, ↓reduceIte, and_true]
      exact coordDeriv_scalar_focal hφ2 i x
    · simp [hj, coordDeriv, deriv_const]
  have hs := hx.2
  rw [Fin.sum_univ_four] at hs
  have hx3 : x 3 = 1 - x 0 - x 1 - x 2 := by linarith
  unfold recombHillRobertsonGenerator
  simp_rw [hd2, hd1]
  simp only [Fin.sum_univ_four, hapDrift, hapScore, hapSign, hapOtherFreq, hapFocalFreq,
    hapLD, hapCoupling, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hx3]
  norm_num
  ring

/-- The focal frequency `p` has generator image `σ * G`. -/
theorem recombHillRobertsonGenerator_focal (σ ρ : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ hapSimplex) :
    recombHillRobertsonGenerator σ ρ hapFocalFreq x = σ * hapCoupling x := by
  have h := recombHillRobertsonGenerator_scalar_focal σ ρ contDiff_id hx
  have hd1 : deriv (id : ℝ → ℝ) = fun _ => 1 := funext fun y => (hasDerivAt_id y).deriv
  have hd2 : deriv (deriv (id : ℝ → ℝ)) (hapFocalFreq x) = 0 := by rw [hd1, deriv_const]
  simpa [hd1, hd2] using h

private theorem coordDeriv_hapCoupling (j : Fin 4) (x : Fin 4 → ℝ) :
    coordDeriv j hapCoupling x =
      match j with
      | 0 => x 1 + 2 * x 3
      | 1 => x 0
      | 2 => x 3
      | 3 => 2 * x 0 + x 2 := by
  unfold coordDeriv hapCoupling
  fin_cases j
  · have h : HasDerivAt (fun u => u * x 1 + 2 * u * x 3 + x 2 * x 3) (x 1 + 2 * x 3) (x 0) :=
      ((((hasDerivAt_id' (x 0)).mul_const (x 1)).add
        (((hasDerivAt_id' (x 0)).const_mul 2).mul_const (x 3))).add_const
          (x 2 * x 3)).congr_deriv (by ring)
    simpa [Function.update] using h.deriv
  · simp [Function.update]
  · simp [Function.update]
  · have h : HasDerivAt (fun u => x 0 * x 1 + 2 * x 0 * u + x 2 * u) (2 * x 0 + x 2) (x 3) :=
      ((((hasDerivAt_id' (x 3)).const_mul (2 * x 0)).const_add (x 0 * x 1)).add
        ((hasDerivAt_id' (x 3)).const_mul (x 2))).congr_deriv (by ring)
    simpa [Function.update] using h.deriv

private theorem coordDeriv2_hapCoupling (i j : Fin 4) (x : Fin 4 → ℝ) :
    coordDeriv i (coordDeriv j hapCoupling) x =
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1
      else if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) then 2
      else if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then 1
      else 0 := by
  have hd : coordDeriv j hapCoupling = fun y =>
      match j with
      | 0 => y 1 + 2 * y 3
      | 1 => y 0
      | 2 => y 3
      | 3 => 2 * y 0 + y 2 := funext fun y => coordDeriv_hapCoupling j y
  rw [hd]
  unfold coordDeriv
  fin_cases i <;> fin_cases j <;>
    simp [Function.update, deriv_const, deriv_add_const, deriv_const_add, deriv_id'']

/-- Exact closed polynomial formula for `L G` on `Fin 4 → ℝ`, giving continuity and
`L G(x₀) = ρ / 4`. -/
theorem recombHillRobertsonGenerator_coupling_eq (σ ρ : ℝ) (x : Fin 4 → ℝ) :
    recombHillRobertsonGenerator σ ρ hapCoupling x =
      -(x 0 * x 1 + 2 * x 0 * x 3 + x 2 * x 3) +
      hapDrift σ ρ x 0 * (x 1 + 2 * x 3) + hapDrift σ ρ x 1 * x 0 +
      hapDrift σ ρ x 2 * x 3 + hapDrift σ ρ x 3 * (2 * x 0 + x 2) := by
  unfold recombHillRobertsonGenerator
  simp_rw [coordDeriv2_hapCoupling, coordDeriv_hapCoupling]
  simp only [Fin.sum_univ_four]
  norm_num
  ring

/-- At full repulsion `(0, 1/2, 1/2, 0)`, the coupling generator evaluates to `ρ / 4`. -/
theorem recombHillRobertsonGenerator_coupling_fullRepulsion (σ ρ : ℝ) :
    recombHillRobertsonGenerator σ ρ hapCoupling fullRepulsionPoint = ρ / 4 := by
  rw [recombHillRobertsonGenerator_coupling_eq]
  unfold fullRepulsionPoint hapDrift hapScore hapSign hapOtherFreq hapFocalFreq hapLD
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Zero-recombination Hill–Robertson formula (Durrett eq. 8.12) equals `1/2` at full repulsion. -/
theorem hillRobertsonFixation_fullRepulsion (σ : ℝ) :
    hillRobertsonFixation σ (1 / 2) 1 = 1 / 2 := by
  simp [hillRobertsonFixation, kimuraFixationFn_one]

private theorem contDiff_hapCoord (i : Fin 4) : ContDiff ℝ 2 (fun y : Fin 4 → ℝ => y i) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).contDiff

/-- Complete-linkage specialization: at `x_AB = 0`, `ρ = 0`, the four-type generator matches
`Rhone.Diffusion.hillRobertsonGenerator`. -/
theorem recombHillRobertsonGenerator_completeLinkage (σ : ℝ) {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 2 (fun z : ℝ × ℝ => f z.1 z.2))
    {x : Fin 4 → ℝ} (hx : x ∈ hapSimplex) (hx0 : x 0 = 0) :
    recombHillRobertsonGenerator σ 0 (fun y => f (y 2) (y 1 + y 2)) x =
      hillRobertsonGenerator σ f (x 2) (x 1 + x 2) := by
  have hsum := hx.2
  rw [Fin.sum_univ_four, hx0, zero_add] at hsum
  have hx3 : x 3 = 1 - (x 1 + x 2) := by linarith
  have hf_diff : Differentiable ℝ (fun z : ℝ × ℝ => f z.1 z.2) := hf.differentiable (by norm_num)
  have hfq (a b : ℝ) : DifferentiableAt ℝ (f a) b :=
    (hf_diff (a, b)).comp b ((differentiableAt_const a).prodMk differentiableAt_id)
  have hf10 (g : ℝ × ℝ → ℝ) (hg : Differentiable ℝ g) (a b : ℝ) :
      fderiv ℝ g (a, b) (1, 0) = deriv (fun v => g (v, b)) a := by
    have h : HasDerivAt (fun v => g (v, b)) (fderiv ℝ g (a, b) (1, 0)) a :=
      (hg (a, b)).hasFDerivAt.comp_hasDerivAt a
        ((hasDerivAt_id' a).prodMk (hasDerivAt_const a b))
    exact h.deriv.symm
  have hf01 (g : ℝ × ℝ → ℝ) (hg : Differentiable ℝ g) (a b : ℝ) :
      fderiv ℝ g (a, b) (0, 1) = deriv (fun v => g (a, v)) b := by
    have h : HasDerivAt (fun v => g (a, v)) (fderiv ℝ g (a, b) (0, 1)) b :=
      (hg (a, b)).hasFDerivAt.comp_hasDerivAt b
        ((hasDerivAt_const b a).prodMk (hasDerivAt_id' b))
    exact h.deriv.symm
  have hfd_p : ContDiff ℝ 1 (fun z : ℝ × ℝ => deriv (fun v => f v z.2) z.1) := by
    have h1 : (fun z : ℝ × ℝ => deriv (fun v => f v z.2) z.1) =
        fun z => fderiv ℝ (fun w : ℝ × ℝ => f w.1 w.2) z (1, 0) :=
      funext fun ⟨a, b⟩ => (hf10 (fun w => f w.1 w.2) hf_diff a b).symm
    rw [h1]
    exact ((hf.fderiv_right (by norm_num)).clm_apply contDiff_const)
  have hfd_q : ContDiff ℝ 1 (fun z : ℝ × ℝ => deriv (f z.1) z.2) := by
    have h1 : (fun z : ℝ × ℝ => deriv (f z.1) z.2) =
        fun z => fderiv ℝ (fun w : ℝ × ℝ => f w.1 w.2) z (0, 1) :=
      funext fun ⟨a, b⟩ => (hf01 (fun w => f w.1 w.2) hf_diff a b).symm
    rw [h1]
    exact ((hf.fderiv_right (by norm_num)).clm_apply contDiff_const)
  have hd1 (j : Fin 4) (y : Fin 4 → ℝ) :
      coordDeriv j (fun w => f (w 2) (w 1 + w 2)) y =
        match j with
        | 0 => 0
        | 1 => deriv (f (y 2)) (y 1 + y 2)
        | 2 => deriv (fun v => f v (y 1 + y 2)) (y 2) + deriv (f (y 2)) (y 1 + y 2)
        | 3 => 0 := by
    unfold coordDeriv
    fin_cases j
    · simp [Function.update, deriv_const]
    · have hlin : HasDerivAt (fun u => u + y 2) 1 (y 1) := (hasDerivAt_id' (y 1)).add_const (y 2)
      have hcomp : HasDerivAt (fun u => f (y 2) (u + y 2))
          (deriv (f (y 2)) (y 1 + y 2) * 1) (y 1) :=
        (hfq (y 2) (y 1 + y 2)).hasDerivAt.comp (y 1) hlin
      simpa [Function.update] using hcomp.deriv
    · have hlin : HasDerivAt (fun u => (u, y 1 + u)) (1, 1) (y 2) :=
        (hasDerivAt_id' (y 2)).prodMk ((hasDerivAt_id' (y 2)).const_add (y 1))
      have hcomp : HasDerivAt (fun u => f u (y 1 + u))
          (fderiv ℝ (fun w : ℝ × ℝ => f w.1 w.2) (y 2, y 1 + y 2) (1, 1)) (y 2) := by
        simpa only [Function.comp_def] using
          (hf_diff (y 2, y 1 + y 2)).hasFDerivAt.comp_hasDerivAt (y 2) hlin
      have hsum_v : (1, 1) = ((1 : ℝ), (0 : ℝ)) + (0, 1) := by ext <;> norm_num
      have hderiv := hcomp.deriv
      rw [hsum_v, map_add, hf10 _ hf_diff, hf01 _ hf_diff] at hderiv
      simpa [Function.update] using hderiv
    · simp [Function.update, deriv_const]
  have hd_p_diff := hfd_p.differentiable (by norm_num)
  have hd_q_diff := hfd_q.differentiable (by norm_num)
  have hsymm : deriv (fun q => deriv (fun v => f v q) (x 2)) (x 1 + x 2) =
      deriv (fun v => deriv (f v) (x 1 + x 2)) (x 2) := by
    have hsym := hf.contDiffAt.isSymmSndFDerivAt (x := (x 2, x 1 + x 2)) (by simp)
    have heq := hsym (0, 1) (1, 0)
    have h1 : (fun z : ℝ × ℝ => fderiv ℝ (fun w : ℝ × ℝ => f w.1 w.2) z (1, 0)) =
        fun z => deriv (fun v => f v z.2) z.1 :=
      funext fun ⟨a, b⟩ => hf10 (fun w => f w.1 w.2) hf_diff a b
    have h2 : (fun z : ℝ × ℝ => fderiv ℝ (fun w : ℝ × ℝ => f w.1 w.2) z (0, 1)) =
        fun z => deriv (f z.1) z.2 :=
      funext fun ⟨a, b⟩ => hf01 (fun w => f w.1 w.2) hf_diff a b
    have hclm (v w : ℝ × ℝ) :
        fderiv ℝ (fun z : ℝ × ℝ => fderiv ℝ (fun u : ℝ × ℝ => f u.1 u.2) z v)
          (x 2, x 1 + x 2) w =
          fderiv ℝ (fderiv ℝ (fun u : ℝ × ℝ => f u.1 u.2)) (x 2, x 1 + x 2) w v := by
      have hfd := (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
        (x 2, x 1 + x 2)
      have hc := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp (x 2, x 1 + x 2)
        hfd.hasFDerivAt
      simpa [Function.comp_def] using congrFun (congrArg DFunLike.coe hc.fderiv) w
    rw [← hf01 (fun z => deriv (fun v => f v z.2) z.1) hd_p_diff, ← h1, hclm, heq, ← hclm, h2,
      hf10 (fun z => deriv (f z.1) z.2) hd_q_diff]
  have h11 : coordDeriv 1 (coordDeriv 1 (fun w => f (w 2) (w 1 + w 2))) x =
      deriv (deriv (f (x 2))) (x 1 + x 2) := by
    rw [show coordDeriv 1 (fun w => f (w 2) (w 1 + w 2)) =
      fun y => deriv (f (y 2)) (y 1 + y 2) from funext fun y => hd1 1 y]
    unfold coordDeriv
    have hlin : HasDerivAt (fun u => u + x 2) 1 (x 1) := (hasDerivAt_id' (x 1)).add_const (x 2)
    have hq_diff : DifferentiableAt ℝ (deriv (f (x 2))) (x 1 + x 2) :=
      (hd_q_diff (x 2, x 1 + x 2)).comp (x 1 + x 2)
        ((differentiableAt_const (x 2)).prodMk differentiableAt_id)
    have hcomp : HasDerivAt (fun u => deriv (f (x 2)) (u + x 2))
        (deriv (deriv (f (x 2))) (x 1 + x 2) * 1) (x 1) := by
      simpa only [Function.comp_def] using hq_diff.hasDerivAt.comp (x 1) hlin
    simpa [Function.update] using hcomp.deriv
  have h21 : coordDeriv 2 (coordDeriv 1 (fun w => f (w 2) (w 1 + w 2))) x =
      deriv (fun v => deriv (f v) (x 1 + x 2)) (x 2) + deriv (deriv (f (x 2))) (x 1 + x 2) := by
    rw [show coordDeriv 1 (fun w => f (w 2) (w 1 + w 2)) =
      fun y => deriv (f (y 2)) (y 1 + y 2) from funext fun y => hd1 1 y]
    unfold coordDeriv
    have hlin : HasDerivAt (fun u => (u, x 1 + u)) (1, 1) (x 2) :=
      (hasDerivAt_id' (x 2)).prodMk ((hasDerivAt_id' (x 2)).const_add (x 1))
    have hcomp : HasDerivAt (fun u => deriv (f u) (x 1 + u))
        (fderiv ℝ (fun z : ℝ × ℝ => deriv (f z.1) z.2) (x 2, x 1 + x 2) (1, 1)) (x 2) := by
      simpa only [Function.comp_def] using
        (hd_q_diff (x 2, x 1 + x 2)).hasFDerivAt.comp_hasDerivAt (x 2) hlin
    have hsum_v : (1, 1) = ((1 : ℝ), (0 : ℝ)) + (0, 1) := by ext <;> norm_num
    have hderiv := hcomp.deriv
    rw [hsum_v, map_add, hf10 _ hd_q_diff, hf01 _ hd_q_diff] at hderiv
    simpa [Function.update] using hderiv
  have h12 : coordDeriv 1 (coordDeriv 2 (fun w => f (w 2) (w 1 + w 2))) x =
      deriv (fun v => deriv (f v) (x 1 + x 2)) (x 2) + deriv (deriv (f (x 2))) (x 1 + x 2) := by
    rw [show coordDeriv 2 (fun w => f (w 2) (w 1 + w 2)) =
      fun y => deriv (fun v => f v (y 1 + y 2)) (y 2) + deriv (f (y 2)) (y 1 + y 2)
      from funext fun y => hd1 2 y]
    unfold coordDeriv
    have hlin : HasDerivAt (fun u => u + x 2) 1 (x 1) := (hasDerivAt_id' (x 1)).add_const (x 2)
    have hdp_at : DifferentiableAt ℝ (fun q => deriv (fun v => f v q) (x 2)) (x 1 + x 2) :=
      (hd_p_diff (x 2, x 1 + x 2)).comp (x 1 + x 2)
        ((differentiableAt_const (x 2)).prodMk differentiableAt_id)
    have hdq_at : DifferentiableAt ℝ (deriv (f (x 2))) (x 1 + x 2) :=
      (hd_q_diff (x 2, x 1 + x 2)).comp (x 1 + x 2)
        ((differentiableAt_const (x 2)).prodMk differentiableAt_id)
    have hc1 : HasDerivAt (fun u => deriv (fun v => f v (u + x 2)) (x 2))
        (deriv (fun q => deriv (fun v => f v q) (x 2)) (x 1 + x 2) * 1) (x 1) := by
      simpa only [Function.comp_def] using hdp_at.hasDerivAt.comp (x 1) hlin
    have hc2 : HasDerivAt (fun u => deriv (f (x 2)) (u + x 2))
        (deriv (deriv (f (x 2))) (x 1 + x 2) * 1) (x 1) := by
      simpa only [Function.comp_def] using hdq_at.hasDerivAt.comp (x 1) hlin
    have hcomp : HasDerivAt
        (fun u => deriv (fun v => f v (u + x 2)) (x 2) + deriv (f (x 2)) (u + x 2))
        (deriv (fun q => deriv (fun v => f v q) (x 2)) (x 1 + x 2) * 1 +
          deriv (deriv (f (x 2))) (x 1 + x 2) * 1) (x 1) := hc1.add hc2
    simpa [Function.update, hsymm] using hcomp.deriv
  have h22 : coordDeriv 2 (coordDeriv 2 (fun w => f (w 2) (w 1 + w 2))) x =
      deriv (fun v => deriv (fun y => f y (x 1 + x 2)) v) (x 2) +
      2 * deriv (fun v => deriv (f v) (x 1 + x 2)) (x 2) +
      deriv (deriv (f (x 2))) (x 1 + x 2) := by
    rw [show coordDeriv 2 (fun w => f (w 2) (w 1 + w 2)) =
      fun y => deriv (fun v => f v (y 1 + y 2)) (y 2) + deriv (f (y 2)) (y 1 + y 2)
      from funext fun y => hd1 2 y]
    unfold coordDeriv
    have hlin : HasDerivAt (fun u => (u, x 1 + u)) (1, 1) (x 2) :=
      (hasDerivAt_id' (x 2)).prodMk ((hasDerivAt_id' (x 2)).const_add (x 1))
    have hc1 : HasDerivAt (fun u => deriv (fun v => f v (x 1 + u)) u)
        (fderiv ℝ (fun z : ℝ × ℝ => deriv (fun v => f v z.2) z.1)
          (x 2, x 1 + x 2) (1, 1)) (x 2) := by
      simpa only [Function.comp_def] using
        (hd_p_diff (x 2, x 1 + x 2)).hasFDerivAt.comp_hasDerivAt (x 2) hlin
    have hc2 : HasDerivAt (fun u => deriv (f u) (x 1 + u))
        (fderiv ℝ (fun z : ℝ × ℝ => deriv (f z.1) z.2)
          (x 2, x 1 + x 2) (1, 1)) (x 2) := by
      simpa only [Function.comp_def] using
        (hd_q_diff (x 2, x 1 + x 2)).hasFDerivAt.comp_hasDerivAt (x 2) hlin
    have hc12 : HasDerivAt
        (fun u => deriv (fun v => f v (x 1 + u)) u + deriv (f u) (x 1 + u))
        (fderiv ℝ (fun z : ℝ × ℝ => deriv (fun v => f v z.2) z.1) (x 2, x 1 + x 2) (1, 1) +
          fderiv ℝ (fun z : ℝ × ℝ => deriv (f z.1) z.2) (x 2, x 1 + x 2) (1, 1)) (x 2) :=
      hc1.add hc2
    have hsum_v : (1, 1) = ((1 : ℝ), (0 : ℝ)) + (0, 1) := by ext <;> norm_num
    have hderiv := hc12.deriv
    rw [hsum_v, map_add, map_add, hf10 _ hd_p_diff, hf01 _ hd_p_diff,
      hf10 _ hd_q_diff, hf01 _ hd_q_diff, hsymm] at hderiv
    have hfin : deriv (fun u => deriv (fun v => f v (x 1 + u)) u + deriv (f u) (x 1 + u)) (x 2) =
        deriv (fun v => deriv (fun y => f y (x 1 + x 2)) v) (x 2) +
        2 * deriv (fun v => deriv (f v) (x 1 + x 2)) (x 2) +
        deriv (deriv (f (x 2))) (x 1 + x 2) := by
      linarith [hderiv]
    simpa [Function.update] using hfin
  have hzero3 (i : Fin 4) : coordDeriv i (coordDeriv 3 (fun w => f (w 2) (w 1 + w 2))) x = 0 := by
    rw [show coordDeriv 3 (fun w => f (w 2) (w 1 + w 2)) = fun _ => 0 from funext fun y => hd1 3 y]
    simp [coordDeriv, deriv_const]
  have h31 : coordDeriv 3 (coordDeriv 1 (fun w => f (w 2) (w 1 + w 2))) x = 0 := by
    rw [show coordDeriv 1 (fun w => f (w 2) (w 1 + w 2)) =
      fun y => deriv (f (y 2)) (y 1 + y 2) from funext fun y => hd1 1 y]
    simp [coordDeriv, Function.update, deriv_const]
  have h32 : coordDeriv 3 (coordDeriv 2 (fun w => f (w 2) (w 1 + w 2))) x = 0 := by
    rw [show coordDeriv 2 (fun w => f (w 2) (w 1 + w 2)) =
      fun y => deriv (fun v => f v (y 1 + y 2)) (y 2) + deriv (f (y 2)) (y 1 + y 2)
      from funext fun y => hd1 2 y]
    simp [coordDeriv, Function.update, deriv_const]
  unfold recombHillRobertsonGenerator hillRobertsonGenerator
  simp only [Fin.sum_univ_four, hx0, zero_mul, mul_zero, neg_zero, zero_add, add_zero,
    hd1, h11, h12, h21, h22, hzero3, h31, h32, hapDrift, hapScore, hapSign, hapOtherFreq,
    hapFocalFreq, hapLD, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hx3]
  norm_num
  ring

/-! ### Supermartingale boundary absorption at zero -/

private theorem integral_zero_cutoff_le_of_coordinate_supermartingale
    {P : Measure C(ℝ≥0, ℝ)} [IsProbabilityMeasure P]
    (hmem : ∀ᵐ w ∂P, ∀ t : ℝ≥0, w t ∈ Icc (0 : ℝ) 1)
    (hsup : ∀ s t : ℝ≥0, s ≤ t →
      ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s) →
      ∀ h : (Fin k → ℝ) →ᵇ ℝ, (∀ v, 0 ≤ h v) →
        (∫ w, (w t - w s) * h (fun j => w (r j)) ∂P) ≤ 0)
    (T : ℝ≥0) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (∫ w, clampUnit (w T) * max (1 - wfPathMinDist 0 T w / epsilon) 0 ∂P) ≤ epsilon := by
  classical
  let d : ℝ → ℝ := fun z => clampUnit z
  let q : ℝ → ℝ := fun z => max (1 - d z / epsilon) 0
  have hd0 (z : ℝ) : 0 ≤ d z := (clampUnit_mem z).1
  have hd1 (z : ℝ) : d z ≤ 1 := (clampUnit_mem z).2
  have hdc : Continuous d := continuous_clampUnit
  have hqc : Continuous q := (continuous_const.sub (hdc.div_const epsilon)).max continuous_const
  have hq0 (z : ℝ) : 0 ≤ q z := le_max_right _ _
  have hq1 (z : ℝ) : q z ≤ 1 :=
    max_le (sub_le_self _ (div_nonneg (hd0 z) hepsilon.le)) zero_le_one
  have hsoft (z : ℝ) : d z * q z ≤ epsilon * q z := by
    by_cases hz : d z ≤ epsilon
    · exact mul_le_mul_of_nonneg_right hz (hq0 z)
    · have hh : 1 - d z / epsilon ≤ 0 := by
        have hdiv : (1 : ℝ) ≤ d z / epsilon :=
          (le_div_iff₀ hepsilon).2 (by linarith [not_le.mp hz])
        linarith
      have hqz : q z = 0 := max_eq_right hh
      simp only [hqz, mul_zero, le_refl]
  let D : ℝ≥0 → C(ℝ≥0, ℝ) →ᵇ ℝ := fun t =>
    BoundedContinuousFunction.ofNormedAddCommGroup (fun w => d (w t))
      (hdc.comp (continuous_eval_const t)) 1
      (fun w => by rw [Real.norm_eq_abs, abs_of_nonneg (hd0 _)]; exact hd1 _)
  have hfinite (I : Finset ℝ≥0) (hI : ∀ t ∈ I, t ≤ T) :
      (∫ w, d (w T) * (1 - ∏ t ∈ I, (1 - q (w t))) ∂P) ≤ epsilon := by
    let W : (I → ℝ) → I → ℝ := fun v i =>
      q (v i) * ∏ j ∈ Finset.univ.filter (fun j : I => j < i), (1 - q (v j))
    let H : I → C(ℝ≥0, ℝ) → ℝ := fun i w => W (fun j => w j) i
    have hW (v : I → ℝ) (i : I) : W v i ∈ Icc (0 : ℝ) 1 := by
      have hp0 : 0 ≤ ∏ j ∈ Finset.univ.filter (fun j : I => j < i), (1 - q (v j)) :=
        Finset.prod_nonneg fun j _ => sub_nonneg.mpr (hq1 _)
      have hp1 : (∏ j ∈ Finset.univ.filter (fun j : I => j < i), (1 - q (v j))) ≤ 1 :=
        Finset.prod_le_one₀ (fun j _ => sub_nonneg.mpr (hq1 _))
          (fun j _ => sub_le_self _ (hq0 _))
      exact ⟨mul_nonneg (hq0 _) hp0, (mul_le_mul (hq1 _) hp1 hp0 zero_le_one).trans (by norm_num)⟩
    have hWc (i : I) : Continuous (fun v : I → ℝ => W v i) :=
      (hqc.comp (continuous_apply i)).mul
        (continuous_finsetProd _ fun j _ => continuous_const.sub (hqc.comp (continuous_apply j)))
    have hHc (i : I) : Continuous (H i) := by
      change Continuous (fun w : C(ℝ≥0, ℝ) => q (w i) *
        ∏ j ∈ Finset.univ.filter (fun j : I => j < i), (1 - q (w j)))
      apply Continuous.mul
      · exact hqc.comp (continuous_eval_const (i : ℝ≥0))
      · exact continuous_finsetProd _ fun j _ =>
          continuous_const.sub (hqc.comp (continuous_eval_const (j : ℝ≥0)))
    let BH : I → C(ℝ≥0, ℝ) →ᵇ ℝ := fun i =>
      BoundedContinuousFunction.ofNormedAddCommGroup (H i) (hHc i) 1
        (fun w => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hW (fun j => w j) i).1]
          exact (hW (fun j => w j) i).2)
    have hIH (i : I) : Integrable (H i) P := (BH i).integrable P
    have hIDH (i : I) (t : ℝ≥0) : Integrable (fun w => d (w t) * H i w) P :=
      (D t * BH i).integrable P
    have hsum (w : C(ℝ≥0, ℝ)) : ∑ i : I, H i w = 1 - ∏ i : I, (1 - q (w i)) := by
      have hp := Finset.prod_add_ordered' (Finset.univ : Finset I)
        (fun i => 1 - q (w i)) (fun i => q (w i))
      simp only [sub_add_cancel, Finset.prod_const_one, mul_one] at hp
      dsimp only [H, W]
      linarith
    have hsum1 (w : C(ℝ≥0, ℝ)) : (∑ i : I, H i w) ≤ 1 := by
      rw [hsum]
      have hp : 0 ≤ ∏ i : I, (1 - q (w i)) :=
        Finset.prod_nonneg fun i _ => sub_nonneg.mpr (hq1 _)
      linarith
    have hmean (i : I) :
        (∫ w, d (w T) * H i w ∂P) ≤ ∫ w, d (w i) * H i w ∂P := by
      let E := Fintype.equivFin I
      let r : Fin (Fintype.card I) → ℝ≥0 := fun k => min (E.symm k : ℝ≥0) (i : ℝ≥0)
      have hvc : Continuous (fun v : Fin (Fintype.card I) → ℝ => fun j : I => v (E j)) :=
        continuous_pi fun j => continuous_apply (E j)
      let b : (Fin (Fintype.card I) → ℝ) →ᵇ ℝ :=
        BoundedContinuousFunction.ofNormedAddCommGroup
          (fun v => W (fun j => v (E j)) i) ((hWc i).comp hvc) 1
          (fun v => by
            rw [Real.norm_eq_abs, abs_of_nonneg (hW (fun j => v (E j)) i).1]
            exact (hW (fun j => v (E j)) i).2)
      have hr (k : Fin (Fintype.card I)) : r k ≤ (i : ℝ≥0) := min_le_right _ _
      have hb0 (v : Fin (Fintype.card I) → ℝ) : 0 ≤ b v := (hW (fun j => v (E j)) i).1
      have hrep (w : C(ℝ≥0, ℝ)) : b (fun k => w (r k)) = H i w := by
        change W (fun j => w (r (E j))) i = H i w
        have hre (j : I) : r (E j) = min (j : ℝ≥0) (i : ℝ≥0) := by
          dsimp only [r]; rw [E.symm_apply_apply]
        simp_rw [hre]
        dsimp only [W, H]
        rw [min_self]
        congr 1
        refine Finset.prod_congr rfl fun j hj => ?_
        have hji : j < i := (Finset.mem_filter.mp hj).2
        rw [min_eq_left (show (j : ℝ≥0) ≤ i from hji.le)]
      have hm := hsup (i : ℝ≥0) T (hI i i.property) (Fintype.card I) r hr b hb0
      simp_rw [hrep] at hm
      have hdelta : (∫ w, (d (w T) - d (w i)) * H i w ∂P) ≤ 0 := by
        have hcongr : (∫ w, (d (w T) - d (w i)) * H i w ∂P) =
            ∫ w, (w T - w i) * H i w ∂P :=
          integral_congr_ae (hmem.mono fun w hw => by
            dsimp only [d]; rw [clampUnit_of_mem (hw T), clampUnit_of_mem (hw i)])
        rw [hcongr]
        exact hm
      have he (w : C(ℝ≥0, ℝ)) : (d (w T) - d (w i)) * H i w =
          d (w T) * H i w - d (w i) * H i w := by ring
      simp_rw [he] at hdelta
      rw [integral_sub (hIDH i T) (hIDH i i)] at hdelta
      linarith
    have hpt (i : I) (w : C(ℝ≥0, ℝ)) : d (w i) * H i w ≤ epsilon * H i w := by
      have hp0 : 0 ≤ ∏ j ∈ Finset.univ.filter (fun j : I => j < i), (1 - q (w j)) :=
        Finset.prod_nonneg fun j _ => sub_nonneg.mpr (hq1 _)
      dsimp only [H, W]
      calc
        _ = (d (w i) * q (w i)) *
            (∏ j ∈ Finset.univ.filter (fun j : I => j < i), (1 - q (w j))) := by ring
        _ ≤ (epsilon * q (w i)) *
            (∏ j ∈ Finset.univ.filter (fun j : I => j < i), (1 - q (w j))) :=
          mul_le_mul_of_nonneg_right (hsoft _) hp0
        _ = _ := by ring
    have hIsum : Integrable (fun w => ∑ i : I, H i w) P :=
      integrable_finsetSum _ fun i _ => hIH i
    have hsumInt : (∫ w, ∑ i : I, H i w ∂P) ≤ 1 :=
      (integral_mono hIsum (integrable_const _) hsum1).trans (by simp)
    have he (w : C(ℝ≥0, ℝ)) : d (w T) * (1 - ∏ t ∈ I, (1 - q (w t))) =
        ∑ i : I, d (w T) * H i w := by
      rw [← Finset.mul_sum, hsum]
      congr 2
      exact (Finset.prod_attach I fun t => 1 - q (w t)).symm
    simp_rw [he]
    rw [integral_finsetSum _ fun i _ => hIDH i T]
    calc
      _ ≤ ∑ i : I, ∫ w, d (w i) * H i w ∂P := Finset.sum_le_sum fun i _ => hmean i
      _ ≤ ∑ i : I, ∫ w, epsilon * H i w ∂P :=
        Finset.sum_le_sum fun i _ => integral_mono (hIDH i i) ((hIH i).const_mul epsilon) (hpt i)
      _ = epsilon * ∑ i : I, ∫ w, H i w ∂P := by
        simp_rw [integral_const_mul, ← Finset.mul_sum]
      _ = epsilon * ∫ w, ∑ i : I, H i w ∂P := by rw [integral_finsetSum _ fun i _ => hIH i]
      _ ≤ epsilon * 1 := mul_le_mul_of_nonneg_left hsumInt hepsilon.le
      _ = epsilon := mul_one epsilon
  have hpoint (w : C(ℝ≥0, ℝ)) (hw : ∀ t : ℝ≥0, w t ∈ Icc (0 : ℝ) 1) :
      ∃ t ∈ Icc (0 : ℝ≥0) T, wfPathMinDist 0 T w = d (w t) := by
    have hc : Continuous (fun u : ℝ≥0 => |w u - 0|) := (w.continuous.sub continuous_const).abs
    obtain ⟨t, ht, he⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_sInf_image_eq
      ⟨0, le_rfl, bot_le⟩ hc.continuousOn
    refine ⟨t, ht, ?_⟩
    rw [wfPathMinDist, he]
    simp [d, clampUnit_of_mem (hw t), abs_of_nonneg (hw t).1]
  let S (n : ℕ) : Finset ℝ≥0 := (Finset.range (n + 1)).image fun k : ℕ =>
    (k : ℝ≥0) / (n : ℝ≥0) * T
  have hS_le (n : ℕ) (t : ℝ≥0) (ht : t ∈ S n) : t ≤ T := by
    rcases Finset.mem_image.mp ht with ⟨k, hk, rfl⟩
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases hn : n = 0
    · subst hn; simp
    · have hdiv : (k : ℝ≥0) / (n : ℝ≥0) ≤ 1 :=
        (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hn)).2 (by exact_mod_cast hkn)
      simpa using mul_le_mul_of_nonneg_right hdiv T.2
  let G (n : ℕ) (w : C(ℝ≥0, ℝ)) : ℝ := d (w T) * (1 - ∏ t ∈ S n, (1 - q (w t)))
  have hGc (n : ℕ) : Continuous (G n) :=
    (hdc.comp (continuous_eval_const T)).mul
      (continuous_const.sub (continuous_finsetProd _ fun t _ =>
        continuous_const.sub (hqc.comp (continuous_eval_const t))))
  have hGbound (n : ℕ) (w : C(ℝ≥0, ℝ)) : ‖G n w‖ ≤ 1 := by
    have hp0 : 0 ≤ ∏ t ∈ S n, (1 - q (w t)) := Finset.prod_nonneg fun t _ => sub_nonneg.mpr (hq1 _)
    have hp1 : (∏ t ∈ S n, (1 - q (w t))) ≤ 1 :=
      Finset.prod_le_one₀ (fun t _ => sub_nonneg.mpr (hq1 _)) (fun t _ => sub_le_self _ (hq0 _))
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hd0 _) (by linarith))]
    exact (mul_le_mul (hd1 _) (show 1 - ∏ t ∈ S n, (1 - q (w t)) ≤ 1 by linarith)
      (by linarith) zero_le_one).trans (by norm_num)
  have hlim_le : ∀ᵐ w ∂P,
      d (w T) * max (1 - wfPathMinDist 0 T w / epsilon) 0 ≤
        Filter.liminf (fun n => G n w) atTop := by
    filter_upwards [hmem] with w hw
    obtain ⟨t, ht, hmin⟩ := hpoint w hw
    have hq_min : max (1 - wfPathMinDist 0 T w / epsilon) 0 = q (w t) := by rw [hmin]
    rw [hq_min]
    have hcont : ContinuousAt (fun u : ℝ≥0 => q (w u)) t :=
      hqc.continuousAt.comp w.continuous.continuousAt
    have hseq : ∀ n : ℕ, 0 < n → ∃ u ∈ S n, |(u : ℝ) - (t : ℝ)| ≤ (T : ℝ) / n := by
      intro n hn
      by_cases hT : T = 0
      · subst hT
        refine ⟨0, Finset.mem_image.mpr ⟨0, by simp, by simp⟩, ?_⟩
        have ht0 : t = 0 := le_antisymm ht.2 bot_le
        simp [ht0]
      · have hTpos : (0 : ℝ) < T := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hT)
        let k : ℕ := min n ⌊(t : ℝ) / (T : ℝ) * n⌋₊
        have hk_le : k ≤ n := min_le_left _ _
        refine ⟨(k : ℝ≥0) / (n : ℝ≥0) * T,
          Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le), rfl⟩, ?_⟩
        have hratio : (t : ℝ) / (T : ℝ) ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg t.2 hTpos.le, (div_le_one hTpos).2 (by exact_mod_cast ht.2)⟩
        have hmul_le : (t : ℝ) / (T : ℝ) * n ≤ n := by
          simpa using mul_le_mul_of_nonneg_right hratio.2 (Nat.cast_nonneg n)
        have hfl_le : ⌊(t : ℝ) / (T : ℝ) * n⌋₊ ≤ n := Nat.floor_le_of_le hmul_le
        have hk_eq : k = ⌊(t : ℝ) / (T : ℝ) * n⌋₊ := min_eq_right hfl_le
        have hfl1 : (k : ℝ) ≤ (t : ℝ) / (T : ℝ) * n := by
          rw [hk_eq]; exact Nat.floor_le (mul_nonneg hratio.1 (Nat.cast_nonneg n))
        have hfl2 : (t : ℝ) / (T : ℝ) * n < (k : ℝ) + 1 := by
          rw [hk_eq]; exact Nat.lt_floor_add_one _
        have hnR : (0 : ℝ) < n := by exact_mod_cast hn
        have hval : (((k : ℝ≥0) / (n : ℝ≥0) * T : ℝ≥0) : ℝ) = (k : ℝ) / n * T := by
          simp
        rw [hval, abs_le]
        constructor
        · have : ((t : ℝ) / (T : ℝ) * n - 1) / n * T ≤ (k : ℝ) / n * T :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hnR.le) hTpos.le
          have hsimp : ((t : ℝ) / (T : ℝ) * n - 1) / n * T = (t : ℝ) - (T : ℝ) / n := by
            field_simp [hTpos.ne', hnR.ne']
          linarith
        · have : (k : ℝ) / n * T ≤ ((t : ℝ) / (T : ℝ) * n) / n * T :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hfl1 hnR.le) hTpos.le
          have hsimp : ((t : ℝ) / (T : ℝ) * n) / n * T = (t : ℝ) := by
            field_simp [hTpos.ne', hnR.ne']
          linarith [div_pos hTpos hnR]
    have hprod_le : ∀ n : ℕ, 0 < n →
        ∃ u ∈ S n, |(u : ℝ) - (t : ℝ)| ≤ (T : ℝ) / n ∧ d (w T) * q (w u) ≤ G n w := by
      intro n hn
      obtain ⟨u, hu, hdist⟩ := hseq n hn
      refine ⟨u, hu, hdist, ?_⟩
      have hple : (∏ s ∈ S n, (1 - q (w s))) ≤ 1 - q (w u) := by
        rw [← Finset.mul_prod_erase (S n) (fun s => 1 - q (w s)) hu]
        have hrest : (∏ s ∈ (S n).erase u, (1 - q (w s))) ≤ 1 :=
          Finset.prod_le_one₀ (fun s _ => sub_nonneg.mpr (hq1 _))
            (fun s _ => sub_le_self _ (hq0 _))
        exact mul_le_of_le_one_right (sub_nonneg.mpr (hq1 _)) hrest
      exact mul_le_mul_of_nonneg_left (by linarith) (hd0 _)
    let u : ℕ → ℝ≥0 := fun n => if h : 0 < n then (hprod_le n h).choose else 0
    have hu_dist : ∀ n, 0 < n → |(u n : ℝ) - (t : ℝ)| ≤ (T : ℝ) / n := fun n hn => by
      dsimp only [u]; rw [dite_eq_left hn]; exact (hprod_le n hn).choose_spec.2.1
    have hu_le : ∀ n, 0 < n → d (w T) * q (w (u n)) ≤ G n w := fun n hn => by
      dsimp only [u]; rw [dite_eq_left hn]; exact (hprod_le n hn).choose_spec.2.2
    have hu_tend : Tendsto (fun n : ℕ => u n) atTop (𝓝 t) := by
      have hreal : Tendsto (fun n : ℕ => ((u n : ℝ≥0) : ℝ)) atTop (𝓝 (t : ℝ)) := by
        apply tendsto_iff_norm_sub_tendsto_zero.mpr
        refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
          (tendsto_const_div_atTop_nhds_zero_nat (T : ℝ))
        filter_upwards [eventually_gt_atTop 0] with n hn
        simpa [Real.norm_eq_abs] using hu_dist n hn
      exact NNReal.tendsto_coe.mp hreal
    have hq_tend : Tendsto (fun n : ℕ => d (w T) * q (w (u n))) atTop (𝓝 (d (w T) * q (w t))) :=
      (hcont.tendsto.comp hu_tend).const_mul (d (w T))
    have h_ev : ∀ᶠ n : ℕ in atTop, d (w T) * q (w (u n)) ≤ G n w := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      exact hu_le n hn
    have hGcob : IsCoboundedUnder (· ≥ ·) atTop (fun n => G n w) :=
      ⟨1, fun a ha => by
        rcases (Filter.eventually_map.mp ha).exists with ⟨n, hn⟩
        have := hGbound n w; rw [Real.norm_eq_abs] at this
        exact hn.trans (abs_le.mp this).2⟩
    have hle_liminf := Filter.liminf_le_liminf h_ev
      (isBoundedUnder_of ⟨0, fun n => mul_nonneg (hd0 _) (hq0 _)⟩) hGcob
    rwa [hq_tend.liminf_eq] at hle_liminf
  have hGnn (n : ℕ) (w : C(ℝ≥0, ℝ)) : 0 ≤ G n w := by
    have hp1 : (∏ t ∈ S n, (1 - q (w t))) ≤ 1 :=
      Finset.prod_le_one₀ (fun t _ => sub_nonneg.mpr (hq1 _)) (fun t _ => sub_le_self _ (hq0 _))
    exact mul_nonneg (hd0 _) (by linarith)
  have hFatou : ∫⁻ w, ENNReal.ofReal (d (w T) * max (1 - wfPathMinDist 0 T w / epsilon) 0) ∂P ≤
      ENNReal.ofReal epsilon := by
    have hle_ae : (fun w => ENNReal.ofReal (d (w T) * max (1 - wfPathMinDist 0 T w / epsilon) 0))
        ≤ᵐ[P] fun w => Filter.liminf (fun n => ENNReal.ofReal (G n w)) atTop := by
      filter_upwards [hlim_le] with w hw
      have hGcob : IsCoboundedUnder (· ≥ ·) atTop (fun n => G n w) :=
        ⟨1, fun a ha => by
          rcases (Filter.eventually_map.mp ha).exists with ⟨n, hn⟩
          have := hGbound n w; rw [Real.norm_eq_abs] at this
          exact hn.trans (abs_le.mp this).2⟩
      have hconv : ENNReal.ofReal (Filter.liminf (fun n => G n w) atTop) =
          Filter.liminf (fun n => ENNReal.ofReal (G n w)) atTop := by
        simpa only [Function.comp_def] using
          Monotone.map_liminf_of_continuousAt (fun _ _ h => ENNReal.ofReal_le_ofReal h)
            (fun n => G n w) ENNReal.continuous_ofReal.continuousAt
            hGcob (isBoundedUnder_of ⟨0, fun n => hGnn n w⟩)
      rw [← hconv]
      exact ENNReal.ofReal_le_ofReal hw
    calc
      _ ≤ ∫⁻ w, Filter.liminf (fun n => ENNReal.ofReal (G n w)) atTop ∂P :=
        lintegral_mono_ae hle_ae
      _ ≤ Filter.liminf (fun n => ∫⁻ w, ENNReal.ofReal (G n w) ∂P) atTop :=
        lintegral_liminf_le fun n => (ENNReal.continuous_ofReal.comp (hGc n)).measurable
      _ ≤ ENNReal.ofReal epsilon := by
        refine liminf_le_of_frequently_le' (Eventually.of_forall fun n => ?_).frequently
        have hGi : Integrable (G n) P :=
          Integrable.of_bound (hGc n).aestronglyMeasurable 1 (Eventually.of_forall (hGbound n))
        rw [← ofReal_integral_eq_lintegral_ofReal hGi (Eventually.of_forall (hGnn n))]
        exact ENNReal.ofReal_le_ofReal (hfinite (S n) (hS_le n))
  have hFc : Continuous (fun w : C(ℝ≥0, ℝ) =>
      d (w T) * max (1 - wfPathMinDist 0 T w / epsilon) 0) :=
    (hdc.comp (continuous_eval_const T)).mul
      ((continuous_const.sub ((continuous_wfPathMinDist 0 T).div_const epsilon)).max
        continuous_const)
  have hFnn (w : C(ℝ≥0, ℝ)) : 0 ≤ d (w T) * max (1 - wfPathMinDist 0 T w / epsilon) 0 :=
    mul_nonneg (hd0 _) (le_max_right _ _)
  have hFi : Integrable (fun w : C(ℝ≥0, ℝ) =>
      d (w T) * max (1 - wfPathMinDist 0 T w / epsilon) 0) P :=
    Integrable.of_bound hFc.aestronglyMeasurable 1 (Eventually.of_forall fun w => by
      have hmin0 : 0 ≤ wfPathMinDist 0 T w :=
        Real.sInf_nonneg fun _ ⟨_, _, h⟩ => h ▸ abs_nonneg _
      have hc1 : max (1 - wfPathMinDist 0 T w / epsilon) 0 ≤ 1 :=
        max_le (sub_le_self _ (div_nonneg hmin0 hepsilon.le)) zero_le_one
      rw [Real.norm_eq_abs, abs_of_nonneg (hFnn w)]
      exact (mul_le_mul (hd1 _) hc1 (le_max_right _ _) zero_le_one).trans (by norm_num))
  rw [← ofReal_integral_eq_lintegral_ofReal hFi (Eventually.of_forall hFnn)] at hFatou
  exact (ENNReal.ofReal_le_ofReal_iff hepsilon.le).mp hFatou

private theorem zero_absorbing_ae_of_coordinate_supermartingale
    {P : Measure C(ℝ≥0, ℝ)} [IsProbabilityMeasure P]
    (hmem : ∀ᵐ w ∂P, ∀ t : ℝ≥0, w t ∈ Icc (0 : ℝ) 1)
    (hsup : ∀ s t : ℝ≥0, s ≤ t →
      ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s) →
      ∀ h : (Fin k → ℝ) →ᵇ ℝ, (∀ v, 0 ≤ h v) →
        (∫ w, (w t - w s) * h (fun j => w (r j)) ∂P) ≤ 0) :
    ∀ᵐ w ∂P, ∀ s t : ℝ≥0, s ≤ t → w s = 0 → w t = 0 := by
  have hterminal (T : ℝ≥0) : ∀ᵐ w ∂P, w ∈ wfHitsBy 0 T → w T = 0 := by
    let d : C(ℝ≥0, ℝ) → ℝ := fun w => clampUnit (w T)
    let G : C(ℝ≥0, ℝ) → ℝ := (wfHitsBy 0 T).indicator d
    have hdc : Continuous d := continuous_clampUnit.comp (continuous_eval_const T)
    have hd0 (w : C(ℝ≥0, ℝ)) : 0 ≤ d w := (clampUnit_mem _).1
    have hd1 (w : C(ℝ≥0, ℝ)) : d w ≤ 1 := (clampUnit_mem _).2
    have hGI : Integrable G P :=
      (Integrable.of_bound hdc.aestronglyMeasurable 1 (Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hd0 w)]; exact hd1 w)).indicator
        (isClosed_wfHitsBy 0 T).measurableSet
    have hG0 (w : C(ℝ≥0, ℝ)) : 0 ≤ G w := Set.indicator_nonneg (fun w _ => hd0 w) w
    have hle (epsilon : ℝ) (hepsilon : 0 < epsilon) : (∫ w, G w ∂P) ≤ epsilon := by
      let F : C(ℝ≥0, ℝ) → ℝ := fun w => d w * max (1 - wfPathMinDist 0 T w / epsilon) 0
      have hmin0 (w : C(ℝ≥0, ℝ)) : 0 ≤ wfPathMinDist 0 T w :=
        Real.sInf_nonneg fun _ ⟨_, _, h⟩ => h ▸ abs_nonneg _
      have hFc : Continuous F := hdc.mul
        ((continuous_const.sub ((continuous_wfPathMinDist 0 T).div_const epsilon)).max
          continuous_const)
      have hFI : Integrable F P := Integrable.of_bound hFc.aestronglyMeasurable 1
        (Eventually.of_forall fun w => by
          have hc0 : 0 ≤ max (1 - wfPathMinDist 0 T w / epsilon) 0 := le_max_right _ _
          have hc1 : max (1 - wfPathMinDist 0 T w / epsilon) 0 ≤ 1 :=
            max_le (sub_le_self _ (div_nonneg (hmin0 w) hepsilon.le)) zero_le_one
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hd0 w) hc0)]
          exact (mul_le_mul (hd1 w) hc1 hc0 zero_le_one).trans (by norm_num))
      have hGF (w : C(ℝ≥0, ℝ)) : G w ≤ F w := by
        by_cases hw : w ∈ wfHitsBy 0 T
        · have hm := (wfPathMinDist_eq_zero_iff 0 T w).2 hw
          simp only [G, Set.indicator_of_mem hw, F, hm, zero_div, sub_zero,
            max_eq_left zero_le_one, mul_one, le_refl]
        · rw [show G w = 0 from Set.indicator_of_notMem hw d]
          exact mul_nonneg (hd0 _) (le_max_right _ _)
      exact (integral_mono hGI hFI hGF).trans
        (integral_zero_cutoff_le_of_coordinate_supermartingale hmem hsup T hepsilon)
    have hle0 : (∫ w, G w ∂P) ≤ 0 :=
      le_of_forall_pos_le_add fun epsilon hepsilon => by simpa using hle epsilon hepsilon
    have hzero : (∫ w, G w ∂P) = 0 := le_antisymm hle0 (integral_nonneg hG0)
    rw [integral_eq_zero_iff_of_nonneg hG0 hGI] at hzero
    filter_upwards [hzero, hmem] with w hw hws hhit
    have he : G w = d w := Set.indicator_of_mem hhit d
    rw [he] at hw
    change clampUnit (w T) = 0 at hw
    rwa [clampUnit_of_mem (hws T)] at hw
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq ℝ≥0
  filter_upwards [ae_all_iff.2 (fun n => hterminal (u n))] with w hw0
  intro s t hst hs
  have hclosed : IsClosed (Iic s ∪ {v : ℝ≥0 | w v = 0}) :=
    isClosed_Iic.union (isClosed_eq w.continuous continuous_const)
  have hsub : range u ⊆ Iic s ∪ {v : ℝ≥0 | w v = 0} := by
    rintro _ ⟨n, rfl⟩
    by_cases hn : u n ≤ s
    · exact Or.inl hn
    · exact Or.inr (hw0 n ⟨s, (not_le.mp hn).le, hs⟩)
  have ht : t ∈ Iic s ∪ {v : ℝ≥0 | w v = 0} :=
    closure_minimal hsub hclosed (by rw [hu.closure_range]; exact mem_univ t)
  rcases ht with hts | ht
  · have hts' : t = s := le_antisymm hts hst
    rw [hts']; exact hs
  · exact ht

private theorem isCompact_hapSimplex : IsCompact hapSimplex := by
  have hsub : hapSimplex ⊆ Set.pi Set.univ fun _ : Fin 4 => Icc (0 : ℝ) 1 := by
    intro y hy i _
    refine ⟨hy.1 i, ?_⟩
    have hle : y i ≤ ∑ j : Fin 4, y j :=
      Finset.single_le_sum (fun j _ => hy.1 j) (Finset.mem_univ i)
    linarith [hy.2]
  have heq : hapSimplex =
      (⋂ i : Fin 4, {y : Fin 4 → ℝ | (0 : ℝ) ≤ y i}) ∩
        {y : Fin 4 → ℝ | ∑ i : Fin 4, y i = 1} := by
    ext y; simp [hapSimplex]
  have hcl : IsClosed hapSimplex := by
    rw [heq]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hcl hsub

/-- Focal boundary states `p = 0` and `p = 1` are absorbing under the recombining law. -/
theorem IsRecombHillRobertsonDiffusionLaw.focal_boundary_absorbing_ae
    {σ ρ : ℝ} (hσ : 0 < σ) {x0 : Fin 4 → ℝ} {P : Measure C(ℝ≥0, Fin 4 → ℝ)}
    (hP : IsRecombHillRobertsonDiffusionLaw σ ρ x0 P) :
    ∀ᵐ w ∂P, ∀ s t : ℝ≥0, s ≤ t →
      (hapFocalFreq (w s) = 0 ∨ hapFocalFreq (w s) = 1) →
        hapFocalFreq (w t) = hapFocalFreq (w s) := by
  let _ := hP.isProbabilityMeasure
  have hsuper (φ : ℝ → ℝ) (hφ : ContDiff ℝ 2 φ)
      (hφ_mem : ∀ z ∈ Icc (0 : ℝ) 1, φ z ∈ Icc (0 : ℝ) 1)
      (hL : ∀ x ∈ hapSimplex,
        recombHillRobertsonGenerator σ ρ (fun y => φ (hapFocalFreq y)) x ≤ 0) :
      ∀ᵐ w ∂P, ∀ s t : ℝ≥0, s ≤ t → φ (hapFocalFreq (w s)) = 0 →
        φ (hapFocalFreq (w t)) = 0 := by
    let fC : C(Fin 4 → ℝ, ℝ) :=
      ⟨fun y => φ (hapFocalFreq y),
        hφ.continuous.comp ((continuous_apply 0).add (continuous_apply 2))⟩
    let F : C(ℝ≥0, Fin 4 → ℝ) → C(ℝ≥0, ℝ) := fun w => fC.comp w
    have hFc : Continuous F := fC.continuous_postcomp
    let Q := P.map F
    have : IsProbabilityMeasure Q := by dsimp [Q]; infer_instance
    have hQmem : ∀ᵐ v ∂Q, ∀ t : ℝ≥0, v t ∈ Icc (0 : ℝ) 1 := by
      have hs : MeasurableSet {v : C(ℝ≥0, ℝ) | ∀ t, v t ∈ Icc (0 : ℝ) 1} := by
        simp only [ofPred_forall]
        exact (isClosed_iInter fun t =>
          isClosed_Icc.preimage (continuous_eval_const t)).measurableSet
      apply (ae_map_iff hFc.measurable.aemeasurable hs).2
      filter_upwards [hP.mem] with w hw
      intro t
      exact hφ_mem _ (hapFocalFreq_mem (hw t))
    have hQsup : ∀ s t : ℝ≥0, s ≤ t →
        ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s) →
        ∀ h : (Fin k → ℝ) →ᵇ ℝ, (∀ v, 0 ≤ h v) →
          (∫ v, (v t - v s) * h (fun j => v (r j)) ∂Q) ≤ 0 := by
      intro s t hst k r hr h hh0
      let R : C((Fin k → Fin 4 → ℝ), (Fin k → ℝ)) :=
        ⟨fun z j => fC (z j), continuous_pi fun j => fC.continuous.comp (continuous_apply j)⟩
      have hc : Continuous (fun v : C(ℝ≥0, ℝ) => (v t - v s) * h (fun j => v (r j))) :=
        ((continuous_eval_const t).sub (continuous_eval_const s)).mul
          (h.continuous.comp (continuous_pi fun j => continuous_eval_const (r j)))
      rw [show Q = P.map F from rfl,
        integral_map hFc.measurable.aemeasurable hc.aestronglyMeasurable]
      have hf2 : ContDiff ℝ 2 (fun y : Fin 4 → ℝ => φ (hapFocalFreq y)) :=
        hφ.comp ((contDiff_hapCoord 0).add (contDiff_hapCoord 2))
      have hm := hP.martingale (fun y => φ (hapFocalFreq y)) hf2 s t hst k r hr (h.compContinuous R)
      have hsub_le : ∀ᵐ w ∂P,
          (fC (w t) - fC (w s)) * h (fun j => fC (w (r j))) ≤
            (fC (w t) - fC (w s) -
              ∫ u in (s : ℝ)..(t : ℝ),
                recombHillRobertsonGenerator σ ρ (fun y => φ (hapFocalFreq y)) (w u.toNNReal)) *
              h (fun j => fC (w (r j))) := by
        filter_upwards [hP.mem] with w hw
        have hint : (∫ u in (s : ℝ)..(t : ℝ),
            recombHillRobertsonGenerator σ ρ (fun y => φ (hapFocalFreq y)) (w u.toNNReal)) ≤ 0 := by
          have hneg : 0 ≤ ∫ u in (s : ℝ)..(t : ℝ),
              -recombHillRobertsonGenerator σ ρ (fun y => φ (hapFocalFreq y)) (w u.toNNReal) :=
            intervalIntegral.integral_nonneg (by exact_mod_cast hst) fun u _ =>
              neg_nonneg.mpr (hL _ (hw u.toNNReal))
          rw [intervalIntegral.integral_neg] at hneg
          linarith
        have hmul := mul_nonpos_of_nonpos_of_nonneg hint (hh0 (fun j => fC (w (r j))))
        linarith
      have hI1 : Integrable (fun w : C(ℝ≥0, Fin 4 → ℝ) =>
          (fC (w t) - fC (w s)) * h (fun j => fC (w (r j)))) P := by
        have hcont : Continuous (fun w : C(ℝ≥0, Fin 4 → ℝ) =>
            (fC (w t) - fC (w s)) * h (fun j => fC (w (r j)))) :=
          ((fC.continuous.comp (continuous_eval_const t)).sub
            (fC.continuous.comp (continuous_eval_const s))).mul
            ((h.compContinuous R).continuous.comp
              (continuous_pi fun j => continuous_eval_const (r j)))
        refine (integrable_const (2 * ‖h‖)).mono' hcont.aestronglyMeasurable ?_
        filter_upwards [hP.mem] with w hw
        have ht1 := hφ_mem _ (hapFocalFreq_mem (hw t))
        have hs1 := hφ_mem _ (hapFocalFreq_mem (hw s))
        have hdiff : ‖fC (w t) - fC (w s)‖ ≤ 2 := by
          change ‖φ (hapFocalFreq (w t)) - φ (hapFocalFreq (w s))‖ ≤ 2
          rw [Real.norm_eq_abs]
          exact abs_le.mpr ⟨by linarith [ht1.1, hs1.2], by linarith [ht1.2, hs1.1]⟩
        rw [norm_mul]
        exact mul_le_mul hdiff (h.norm_coe_le_norm _) (norm_nonneg _) (by norm_num)
      have hI2 : Integrable (fun w : C(ℝ≥0, Fin 4 → ℝ) =>
          (fC (w t) - fC (w s) -
            ∫ u in (s : ℝ)..(t : ℝ),
              recombHillRobertsonGenerator σ ρ (fun y => φ (hapFocalFreq y)) (w u.toNNReal)) *
            h (fun j => fC (w (r j)))) P := by
        have hLcont : Continuous (fun y : Fin 4 → ℝ =>
            hapFocalFreq y * (1 - hapFocalFreq y) / 2 * deriv (deriv φ) (hapFocalFreq y) +
              σ * hapCoupling y * deriv φ (hapFocalFreq y)) := by
          have hd1c : Continuous (deriv φ) :=
            ((contDiff_succ_iff_deriv (n := 1)).mp hφ).2.2.continuous
          have hd2c : Continuous (deriv (deriv φ)) :=
            ((contDiff_succ_iff_deriv (n := 0)).mp
              ((contDiff_succ_iff_deriv (n := 1)).mp hφ).2.2).2.2.continuous
          have hpc : Continuous hapFocalFreq := (continuous_apply 0).add (continuous_apply 2)
          have hcc : Continuous hapCoupling := by unfold hapCoupling; fun_prop
          exact (((hpc.mul (continuous_const.sub hpc)).div_const 2).mul (hd2c.comp hpc)).add
            ((continuous_const.mul hcc).mul (hd1c.comp hpc))
        obtain ⟨M, hM⟩ := isCompact_hapSimplex.exists_bound_of_continuousOn hLcont.continuousOn
        have hIntCont : Continuous (fun w : C(ℝ≥0, Fin 4 → ℝ) =>
            ∫ u in (s : ℝ)..(t : ℝ),
              (hapFocalFreq (w u.toNNReal) * (1 - hapFocalFreq (w u.toNNReal)) / 2 *
                  deriv (deriv φ) (hapFocalFreq (w u.toNNReal)) +
                σ * hapCoupling (w u.toNNReal) * deriv φ (hapFocalFreq (w u.toNNReal)))) := by
          apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          exact hLcont.comp (continuous_eval.comp (continuous_fst.prodMk
            (continuous_real_toNNReal.comp continuous_snd)))
        have hcongr_int : (fun w : C(ℝ≥0, Fin 4 → ℝ) =>
            (fC (w t) - fC (w s) -
              ∫ u in (s : ℝ)..(t : ℝ),
                recombHillRobertsonGenerator σ ρ (fun y => φ (hapFocalFreq y)) (w u.toNNReal)) *
              h (fun j => fC (w (r j)))) =ᵐ[P]
            fun w =>
              (fC (w t) - fC (w s) -
                ∫ u in (s : ℝ)..(t : ℝ),
                  (hapFocalFreq (w u.toNNReal) * (1 - hapFocalFreq (w u.toNNReal)) / 2 *
                      deriv (deriv φ) (hapFocalFreq (w u.toNNReal)) +
                    σ * hapCoupling (w u.toNNReal) * deriv φ (hapFocalFreq (w u.toNNReal)))) *
                h (fun j => fC (w (r j))) := by
          filter_upwards [hP.mem] with w hw
          congr 2
          refine intervalIntegral.integral_congr fun u _ => ?_
          exact recombHillRobertsonGenerator_scalar_focal σ ρ hφ (hw u.toNNReal)
        refine (Integrable.congr ?_ hcongr_int.symm)
        have hcont2 : Continuous (fun w : C(ℝ≥0, Fin 4 → ℝ) =>
            (fC (w t) - fC (w s) -
              ∫ u in (s : ℝ)..(t : ℝ),
                (hapFocalFreq (w u.toNNReal) * (1 - hapFocalFreq (w u.toNNReal)) / 2 *
                    deriv (deriv φ) (hapFocalFreq (w u.toNNReal)) +
                  σ * hapCoupling (w u.toNNReal) * deriv φ (hapFocalFreq (w u.toNNReal)))) *
              h (fun j => fC (w (r j)))) :=
          (((fC.continuous.comp (continuous_eval_const t)).sub
            (fC.continuous.comp (continuous_eval_const s))).sub hIntCont).mul
            ((h.compContinuous R).continuous.comp
              (continuous_pi fun j => continuous_eval_const (r j)))
        refine (integrable_const ((2 + max M 0 * ((t : ℝ) - s)) * ‖h‖)).mono'
          hcont2.aestronglyMeasurable ?_
        filter_upwards [hP.mem] with w hw
        have ht1 := hφ_mem _ (hapFocalFreq_mem (hw t))
        have hs1 := hφ_mem _ (hapFocalFreq_mem (hw s))
        have hdiff : ‖fC (w t) - fC (w s)‖ ≤ 2 := by
          change ‖φ (hapFocalFreq (w t)) - φ (hapFocalFreq (w s))‖ ≤ 2
          rw [Real.norm_eq_abs]
          exact abs_le.mpr ⟨by linarith [ht1.1, hs1.2], by linarith [ht1.2, hs1.1]⟩
        have hib : ‖∫ u in (s : ℝ)..(t : ℝ),
            (hapFocalFreq (w u.toNNReal) * (1 - hapFocalFreq (w u.toNNReal)) / 2 *
                deriv (deriv φ) (hapFocalFreq (w u.toNNReal)) +
              σ * hapCoupling (w u.toNNReal) * deriv φ (hapFocalFreq (w u.toNNReal)))‖ ≤
            max M 0 * |(t : ℝ) - s| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun u _ =>
            (hM _ (hw u.toNNReal)).trans (le_max_left M 0)
        rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hst))] at hib
        have htri : ‖fC (w t) - fC (w s) -
            ∫ u in (s : ℝ)..(t : ℝ),
              (hapFocalFreq (w u.toNNReal) * (1 - hapFocalFreq (w u.toNNReal)) / 2 *
                  deriv (deriv φ) (hapFocalFreq (w u.toNNReal)) +
                σ * hapCoupling (w u.toNNReal) * deriv φ (hapFocalFreq (w u.toNNReal)))‖ ≤
            2 + max M 0 * ((t : ℝ) - s) :=
          (norm_sub_le _ _).trans (add_le_add hdiff hib)
        rw [norm_mul]
        have hst0 : 0 ≤ (t : ℝ) - s := sub_nonneg.mpr (by exact_mod_cast hst)
        exact mul_le_mul htri (h.norm_coe_le_norm _) (norm_nonneg _)
          (add_nonneg (by norm_num) (mul_nonneg (le_max_right M 0) hst0))
      exact (integral_mono_ae hI1 hI2 hsub_le).trans_eq hm
    exact ae_of_ae_map hFc.measurable.aemeasurable
      (zero_absorbing_ae_of_coordinate_supermartingale hQmem hQsup)
  -- Apply to φ₁(p) = 1 - p (absorption at p = 1)
  have h1 := hsuper (fun z => 1 - z) (contDiff_const.sub contDiff_id)
    (fun z hz => ⟨by linarith [hz.2], by linarith [hz.1]⟩) (fun x hx => by
      rw [recombHillRobertsonGenerator_scalar_focal σ ρ (φ := fun z => 1 - z)
        (contDiff_const.sub contDiff_id) hx]
      have hd1 : deriv (fun z : ℝ => 1 - z) = fun _ => -1 :=
        funext fun z => by simp
      have hd2 : deriv (deriv (fun z : ℝ => 1 - z)) (hapFocalFreq x) = 0 := by rw [hd1, deriv_const]
      rw [hd2, hd1]
      have hc := (hapCoupling_bounds hx).1
      nlinarith)
  -- Apply to φ₀(p) = (1 - exp(-4 σ p)) / (1 - exp(-4 σ)) (absorption at p = 0)
  have hden : 0 < 1 - Real.exp (-(4 * σ)) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  let φ0 : ℝ → ℝ := fun z => (1 - Real.exp (-(4 * σ * z))) / (1 - Real.exp (-(4 * σ)))
  have hφ0_C2 : ContDiff ℝ 2 φ0 := by
    unfold φ0
    fun_prop
  have h0 := hsuper φ0 hφ0_C2 (fun z hz => by
      unfold φ0
      have he1 : Real.exp (-(4 * σ * z)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hz.1])
      have he2 : Real.exp (-(4 * σ)) ≤ Real.exp (-(4 * σ * z)) :=
        Real.exp_le_exp.mpr (by nlinarith [hz.2])
      exact ⟨div_nonneg (by linarith) hden.le, (div_le_one hden).2 (by linarith)⟩) (fun x hx => by
      rw [recombHillRobertsonGenerator_scalar_focal σ ρ hφ0_C2 hx]
      have h1' (z : ℝ) : HasDerivAt φ0
          (4 * σ * Real.exp (-(4 * σ * z)) / (1 - Real.exp (-(4 * σ)))) z := by
        have he : HasDerivAt (fun y => Real.exp (-(4 * σ * y)))
            (-(4 * σ) * Real.exp (-(4 * σ * z))) z := by
          simpa [mul_comm] using (((hasDerivAt_id z).const_mul (-(4 * σ))).exp)
        convert (he.const_sub 1).div_const (1 - Real.exp (-(4 * σ))) using 1
        ring
      have hd1 : deriv φ0 = fun z =>
          4 * σ * Real.exp (-(4 * σ * z)) / (1 - Real.exp (-(4 * σ))) :=
        funext fun z => (h1' z).deriv
      have hd2 (z : ℝ) : deriv (deriv φ0) z =
          -(16 * σ ^ 2 * Real.exp (-(4 * σ * z)) / (1 - Real.exp (-(4 * σ)))) := by
        rw [hd1]
        have he : HasDerivAt (fun y => Real.exp (-(4 * σ * y)))
            (-(4 * σ) * Real.exp (-(4 * σ * z))) z := by
          simpa [mul_comm] using (((hasDerivAt_id z).const_mul (-(4 * σ))).exp)
        have h := (he.const_mul (4 * σ)).div_const (1 - Real.exp (-(4 * σ)))
        convert h.deriv using 1
        ring
      rw [hd2, hd1]
      have hfac : hapFocalFreq x * (1 - hapFocalFreq x) / 2 *
          -(16 * σ ^ 2 * Real.exp (-(4 * σ * hapFocalFreq x)) / (1 - Real.exp (-(4 * σ)))) +
          σ * hapCoupling x *
            (4 * σ * Real.exp (-(4 * σ * hapFocalFreq x)) / (1 - Real.exp (-(4 * σ)))) =
          (4 * σ ^ 2 * Real.exp (-(4 * σ * hapFocalFreq x)) / (1 - Real.exp (-(4 * σ)))) *
            (hapCoupling x - 2 * (hapFocalFreq x * (1 - hapFocalFreq x))) := by ring
      rw [hfac]
      have hpos : 0 ≤ 4 * σ ^ 2 * Real.exp (-(4 * σ * hapFocalFreq x)) /
          (1 - Real.exp (-(4 * σ))) :=
        div_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le) hden.le
      exact mul_nonpos_of_nonneg_of_nonpos hpos (sub_nonpos.mpr (hapCoupling_bounds hx).2))
  filter_upwards [h0, h1] with w hw0 hw1
  intro s t hst hs
  rcases hs with hs0 | hs1
  · have hφs : φ0 (hapFocalFreq (w s)) = 0 := by simp [φ0, hs0]
    have hφt := hw0 s t hst hφs
    simp only [φ0, div_eq_zero_iff, hden.ne', or_false, sub_eq_zero] at hφt
    have heq : -(4 * σ * hapFocalFreq (w t)) = 0 := (Real.exp_eq_one_iff _).mp hφt.symm
    have hft : hapFocalFreq (w t) = 0 := by nlinarith
    rw [hs0, hft]
  · have h1s : 1 - hapFocalFreq (w s) = 0 := by linarith
    have h1t := hw1 s t hst h1s
    linarith

/-! ### Global `C²` test functions for finite focal boundary hitting -/

private noncomputable def absWeight (σ u : ℝ) : ℝ :=
  Real.exp (-(4 * σ * min (u - 1 / 2) 0))

private noncomputable def absTestDeriv (σ : ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  absWeight σ u * (wfAbsorptionPolynomial n).derivative.eval u

private noncomputable def absTest (σ : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∫ u in (1 / 2 : ℝ)..x, absTestDeriv σ n u

private theorem wfAbsorptionPolynomial_deriv_eval (n : ℕ) (u : ℝ) :
    (wfAbsorptionPolynomial n).derivative.eval u =
      ∑ k ∈ Finset.range n,
        (2 / ((k : ℝ) + 1)) * ((1 - u) ^ (k + 1) - u ^ (k + 1)) := by
  unfold wfAbsorptionPolynomial
  rw [map_sum, eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [derivative_mul, derivative_C, zero_mul, zero_add, eval_mul, eval_C]
  have hI : (wfInteriorPolynomial (k + 2)).derivative.eval u =
      ((k : ℝ) + 2) * ((1 - u) ^ (k + 1) - u ^ (k + 1)) := by
    have h1 : HasDerivAt (fun y : ℝ => (wfInteriorPolynomial (k + 2)).eval y)
        (((k : ℝ) + 2) * ((1 - u) ^ (k + 1) - u ^ (k + 1))) u := by
      have ha : HasDerivAt (fun y : ℝ => y ^ (k + 2)) (((k : ℝ) + 2) * u ^ (k + 1)) u := by
        simpa [Nat.cast_add] using hasDerivAt_pow (k + 2) u
      have hb : HasDerivAt (fun y : ℝ => (1 - y) ^ (k + 2))
          (-(((k : ℝ) + 2) * (1 - u) ^ (k + 1))) u := by
        have hcomp : HasDerivAt (fun y : ℝ => (1 - y) ^ (k + 2))
            ((↑(k + 2) : ℝ) * (1 - u) ^ (k + 2 - 1) * -1) u :=
          (hasDerivAt_pow (k + 2) (1 - u)).comp u ((hasDerivAt_id' u).const_sub 1)
        refine hcomp.congr_deriv ?_
        rw [show k + 2 - 1 = k + 1 by omega]
        push_cast
        ring
      have heq : (fun y : ℝ => (wfInteriorPolynomial (k + 2)).eval y) =
          fun y => 1 - y ^ (k + 2) - (1 - y) ^ (k + 2) := by
        funext y; simp [wfInteriorPolynomial]
      rw [heq]
      exact ((ha.const_sub 1).sub hb).congr_deriv (by ring)
    have h2 : HasDerivAt (fun y : ℝ => (wfInteriorPolynomial (k + 2)).eval y)
        ((wfInteriorPolynomial (k + 2)).derivative.eval u) u :=
      (wfInteriorPolynomial (k + 2)).hasDerivAt u
    exact h2.unique h1
  rw [hI]
  have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
  field_simp [hk2]

private theorem wfAbsorptionPolynomial_deriv_half (n : ℕ) :
    (wfAbsorptionPolynomial n).derivative.eval (1 / 2) = 0 := by
  rw [wfAbsorptionPolynomial_deriv_eval]
  refine Finset.sum_eq_zero fun k _ => ?_
  norm_num

private theorem wfAbsorptionPolynomial_deriv_nonneg {n : ℕ} {u : ℝ} (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1 / 2) : 0 ≤ (wfAbsorptionPolynomial n).derivative.eval u := by
  rw [wfAbsorptionPolynomial_deriv_eval]
  refine Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) ?_
  have hle : u ≤ 1 - u := by linarith
  exact sub_nonneg.mpr (pow_le_pow_left₀ hu0 hle (k + 1))

private theorem wfAbsorptionPolynomial_deriv_nonpos {n : ℕ} {u : ℝ} (hu0 : 1 / 2 ≤ u)
    (hu1 : u ≤ 1) : (wfAbsorptionPolynomial n).derivative.eval u ≤ 0 := by
  rw [wfAbsorptionPolynomial_deriv_eval]
  refine Finset.sum_nonpos fun k _ => mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
  have hle : 1 - u ≤ u := by linarith
  exact sub_nonpos.mpr (pow_le_pow_left₀ (sub_nonneg.mpr hu1) hle (k + 1))

private theorem absTest_contDiff (σ : ℝ) (n : ℕ) :
    ContDiff ℝ 2 (absTest σ n) ∧
    (∀ x, deriv (absTest σ n) x = absTestDeriv σ n x) ∧
    (∀ x, deriv (deriv (absTest σ n)) x =
      absWeight σ x * ((wfAbsorptionPolynomial n).derivative.derivative.eval x -
        if x ≤ 1 / 2 then 4 * σ * (wfAbsorptionPolynomial n).derivative.eval x else 0)) := by
  let g : ℝ → ℝ := fun u => (wfAbsorptionPolynomial n).derivative.eval u
  let g' : ℝ → ℝ := fun u => (wfAbsorptionPolynomial n).derivative.derivative.eval u
  let e : ℝ → ℝ := absWeight σ
  have hec : Continuous e := by unfold e absWeight; fun_prop
  have hgc : Continuous g := (wfAbsorptionPolynomial n).derivative.continuous
  have hg'c : Continuous g' := (wfAbsorptionPolynomial n).derivative.derivative.continuous
  have hd1c : Continuous (absTestDeriv σ n) := hec.mul hgc
  have h1 (x : ℝ) : HasDerivAt (absTest σ n) (absTestDeriv σ n x) x :=
    intervalIntegral.integral_hasDerivAt_right (hd1c.intervalIntegrable _ _)
      hd1c.aestronglyMeasurable.stronglyMeasurableAtFilter hd1c.continuousAt
  let w2 : ℝ → ℝ := fun x => e x * (g' x - if x ≤ 1 / 2 then 4 * σ * g x else 0)
  have h2 (x : ℝ) : HasDerivAt (absTestDeriv σ n) (w2 x) x := by
    have hg_at : HasDerivAt g (g' x) x := (wfAbsorptionPolynomial n).derivative.hasDerivAt x
    rcases lt_trichotomy x (1 / 2) with hlt | rfl | hgt
    · have hloc : ∀ᶠ u in 𝓝 x, absTestDeriv σ n u =
          Real.exp (-(4 * σ * (u - 1 / 2))) * g u := by
        filter_upwards [eventually_lt_nhds hlt] with u hu
        unfold absTestDeriv absWeight
        rw [min_eq_left (sub_nonpos.mpr hu.le)]
      have he_at : HasDerivAt (fun u => Real.exp (-(4 * σ * (u - 1 / 2))))
          (-(4 * σ) * Real.exp (-(4 * σ * (x - 1 / 2)))) x := by
        have hl : HasDerivAt (fun u => -(4 * σ * (u - 1 / 2))) (-(4 * σ)) x :=
          ((((hasDerivAt_id' x).sub_const (1 / 2)).const_mul (4 * σ)).neg).congr_deriv (by ring)
        simpa [mul_comm] using hl.exp
      have hprod := (he_at.mul hg_at).congr_of_eventuallyEq hloc
      refine hprod.congr_deriv ?_
      dsimp only [w2, e]
      unfold absWeight
      rw [min_eq_left (sub_nonpos.mpr hlt.le), ite_eq_left hlt.le]
      ring
    · have hg0 : g (1 / 2) = 0 := wfAbsorptionPolynomial_deriv_half n
      have hslope : Tendsto (slope (absTestDeriv σ n) (1 / 2)) (𝓝[≠] (1 / 2))
          (𝓝 (e (1 / 2) * g' (1 / 2))) := by
        have hgs := hasDerivAt_iff_tendsto_slope.mp hg_at
        have hes : Tendsto e (𝓝[≠] (1 / 2)) (𝓝 (e (1 / 2))) :=
          hec.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        refine (hes.mul hgs).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with u _
        rw [slope_def_field, slope_def_field, absTestDeriv, absTestDeriv,
          show (wfAbsorptionPolynomial n).derivative.eval (1 / 2) = 0 from hg0,
          mul_zero, sub_zero, hg0, sub_zero]
        dsimp only [e, g]
        ring
      have hhd := hasDerivAt_iff_tendsto_slope.mpr hslope
      refine hhd.congr_deriv ?_
      dsimp only [w2]
      rw [ite_eq_left le_rfl, hg0, mul_zero, sub_zero]
    · have hloc : ∀ᶠ u in 𝓝 x, absTestDeriv σ n u = g u := by
        filter_upwards [eventually_gt_nhds hgt] with u hu
        unfold absTestDeriv absWeight
        rw [min_eq_right (sub_nonneg.mpr hu.le), mul_zero, neg_zero, Real.exp_zero, one_mul]
      have hhd := hg_at.congr_of_eventuallyEq hloc
      refine hhd.congr_deriv ?_
      dsimp only [w2, e]
      unfold absWeight
      rw [min_eq_right (sub_nonneg.mpr hgt.le), mul_zero, neg_zero, Real.exp_zero, one_mul,
        ite_eq_right (not_le.mpr hgt), sub_zero]
  have hw2c : Continuous w2 := by
    have hpiece : Continuous (fun x : ℝ => if x ≤ 1 / 2 then 4 * σ * g x else 0) := by
      refine continuous_iff_continuousAt.mpr fun x => ?_
      rcases lt_trichotomy x (1 / 2) with hlt | rfl | hgt
      · have hloc : (fun u : ℝ => if u ≤ 1 / 2 then 4 * σ * g u else 0) =ᶠ[𝓝 x]
            fun u => 4 * σ * g u :=
          (eventually_lt_nhds hlt).mono fun u hu => ite_eq_left hu.le
        exact ((continuous_const.mul hgc).continuousAt).congr hloc.symm
      · have hg0 : g (1 / 2) = 0 := wfAbsorptionPolynomial_deriv_half n
        have ht0 : Tendsto (fun u : ℝ => ‖4 * σ * g u‖) (𝓝 (1 / 2)) (𝓝 0) := by
          have hc : Continuous (fun u : ℝ => ‖4 * σ * g u‖) := (continuous_const.mul hgc).norm
          have h1 := (hc.continuousAt (x := (1 / 2 : ℝ))).tendsto
          rwa [hg0, mul_zero, norm_zero] at h1
        rw [ContinuousAt, ite_eq_left le_rfl, hg0, mul_zero]
        refine squeeze_zero_norm (fun u => ?_) ht0
        split_ifs
        · exact le_rfl
        · rw [norm_zero]; exact norm_nonneg _
      · have hloc : (fun u : ℝ => if u ≤ 1 / 2 then 4 * σ * g u else 0) =ᶠ[𝓝 x]
            fun _ => (0 : ℝ) :=
          (eventually_gt_nhds hgt).mono fun u hu => ite_eq_right (not_le.mpr hu)
        exact continuousAt_const.congr hloc.symm
    exact hec.mul (hg'c.sub hpiece)
  have hC2 : ContDiff ℝ 2 (absTest σ n) := by
    apply (contDiff_succ_iff_deriv (n := 1)).mpr
    refine ⟨fun x => (h1 x).differentiableAt, by simp, ?_⟩
    rw [contDiff_one_iff_deriv]
    have hd : deriv (absTest σ n) = absTestDeriv σ n := funext fun x => (h1 x).deriv
    rw [hd]
    refine ⟨fun x => (h2 x).differentiableAt, ?_⟩
    have hdd : deriv (absTestDeriv σ n) = w2 := funext fun x => (h2 x).deriv
    rw [hdd]
    exact hw2c
  refine ⟨hC2, fun x => (h1 x).deriv, fun x => ?_⟩
  rw [show deriv (absTest σ n) = absTestDeriv σ n from funext fun y => (h1 y).deriv, (h2 x).deriv]

private theorem absTest_bound {σ : ℝ} (hσ : 0 ≤ σ) (n : ℕ) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : |absTest σ n x| ≤ 2 * Real.exp (2 * σ) := by
  let g : ℝ → ℝ := fun u => (wfAbsorptionPolynomial n).derivative.eval u
  have hgc : Continuous g := (wfAbsorptionPolynomial n).derivative.continuous
  have hf_b (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) := wfAbsorptionPolynomial_bounds n hz
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have hftc (a b : ℝ) : ∫ u in a..b, g u =
      (wfAbsorptionPolynomial n).eval b - (wfAbsorptionPolynomial n).eval a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ => (wfAbsorptionPolynomial n).hasDerivAt u) (hgc.intervalIntegrable a b)
  rcases le_total x (1 / 2) with hle | hge
  · have hneg : absTest σ n x = -(∫ u in x..(1 / 2 : ℝ), absTestDeriv σ n u) := by
      unfold absTest; exact intervalIntegral.integral_symm x (1 / 2)
    have hnn : ∀ u ∈ Icc x (1 / 2), 0 ≤ absTestDeriv σ n u := fun u hu =>
      mul_nonneg (Real.exp_pos _).le
        (wfAbsorptionPolynomial_deriv_nonneg (hx.1.trans hu.1) hu.2)
    have hub : ∀ u ∈ Icc x (1 / 2), absTestDeriv σ n u ≤ Real.exp (2 * σ) * g u := by
      intro u hu
      refine mul_le_mul_of_nonneg_right ?_
        (wfAbsorptionPolynomial_deriv_nonneg (hx.1.trans hu.1) hu.2)
      unfold absWeight
      rw [min_eq_left (sub_nonpos.mpr hu.2)]
      exact Real.exp_le_exp.mpr (by nlinarith [hx.1.trans hu.1])
    have hi0 : 0 ≤ ∫ u in x..(1 / 2 : ℝ), absTestDeriv σ n u :=
      intervalIntegral.integral_nonneg hle hnn
    have hd_cont : Continuous (absTestDeriv σ n) := by
      unfold absTestDeriv absWeight; fun_prop
    have hi1 : (∫ u in x..(1 / 2 : ℝ), absTestDeriv σ n u) ≤
        Real.exp (2 * σ) * ∫ u in x..(1 / 2 : ℝ), g u := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hle ?_ ?_ hub
      · exact hd_cont.intervalIntegrable _ _
      · exact (continuous_const.mul hgc).intervalIntegrable _ _
    rw [hftc] at hi1
    have hdiff :
        (wfAbsorptionPolynomial n).eval (1 / 2) - (wfAbsorptionPolynomial n).eval x ≤ 2 := by
      linarith [(hf_b (1 / 2) hhalf).2, (hf_b x hx).1]
    rw [hneg, abs_neg, abs_of_nonneg hi0]
    calc
      _ ≤ Real.exp (2 * σ) * 2 :=
        hi1.trans (mul_le_mul_of_nonneg_left hdiff (Real.exp_pos _).le)
      _ = 2 * Real.exp (2 * σ) := by ring
  · have hEq : absTest σ n x = ∫ u in (1 / 2 : ℝ)..x, g u := by
      unfold absTest
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le hge] at hu
      unfold absTestDeriv absWeight
      rw [min_eq_right (sub_nonneg.mpr hu.1), mul_zero, neg_zero, Real.exp_zero, one_mul]
    rw [hEq, hftc]
    have hbd : |(wfAbsorptionPolynomial n).eval x - (wfAbsorptionPolynomial n).eval (1 / 2)| ≤ 2 :=
      abs_le.mpr ⟨by linarith [(hf_b x hx).1, (hf_b (1 / 2) hhalf).2],
        by linarith [(hf_b x hx).2, (hf_b (1 / 2) hhalf).1]⟩
    have he1 : 1 ≤ Real.exp (2 * σ) := Real.one_le_exp_iff.mpr (by linarith)
    nlinarith

private theorem recombGenerator_absTest_le {σ ρ : ℝ} (hσ : 0 ≤ σ) (n : ℕ)
    {x : Fin 4 → ℝ} (hx : x ∈ hapSimplex) :
    recombHillRobertsonGenerator σ ρ (fun y => absTest σ n (hapFocalFreq y)) x ≤
      -((wfInteriorPolynomial (n + 1)).eval (hapFocalFreq x)) := by
  obtain ⟨hC2, hd1, hd2⟩ := absTest_contDiff σ n
  rw [recombHillRobertsonGenerator_scalar_focal σ ρ hC2 hx, hd1, hd2]
  have hp := hapFocalFreq_mem hx
  have hG := hapCoupling_bounds hx
  have hgen := wfGenerator_wfAbsorptionPolynomial n (hapFocalFreq x)
  rw [wfGenerator_eval] at hgen
  have hI_nn : 0 ≤ (wfInteriorPolynomial (n + 1)).eval (hapFocalFreq x) :=
    (wfInteriorPolynomial_bounds (n + 1) (by omega) hp).1
  by_cases hle : hapFocalFreq x ≤ 1 / 2
  · simp only [hle, ↓reduceIte, absTestDeriv]
    have hdg : 0 ≤ (wfAbsorptionPolynomial n).derivative.eval (hapFocalFreq x) :=
      wfAbsorptionPolynomial_deriv_nonneg hp.1 hle
    have hrew : hapFocalFreq x * (1 - hapFocalFreq x) / 2 *
        (absWeight σ (hapFocalFreq x) *
          ((wfAbsorptionPolynomial n).derivative.derivative.eval (hapFocalFreq x) -
            4 * σ * (wfAbsorptionPolynomial n).derivative.eval (hapFocalFreq x))) +
        σ * hapCoupling x *
          (absWeight σ (hapFocalFreq x) *
            (wfAbsorptionPolynomial n).derivative.eval (hapFocalFreq x)) =
        absWeight σ (hapFocalFreq x) *
          (hapFocalFreq x * (1 - hapFocalFreq x) / 2 *
              (wfAbsorptionPolynomial n).derivative.derivative.eval (hapFocalFreq x) +
            σ * (hapCoupling x - 2 * (hapFocalFreq x * (1 - hapFocalFreq x))) *
              (wfAbsorptionPolynomial n).derivative.eval (hapFocalFreq x)) := by ring
    rw [hrew, hgen]
    have hdrift : σ * (hapCoupling x - 2 * (hapFocalFreq x * (1 - hapFocalFreq x))) *
        (wfAbsorptionPolynomial n).derivative.eval (hapFocalFreq x) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hσ (sub_nonpos.mpr hG.2)) hdg
    have hw1 : 1 ≤ absWeight σ (hapFocalFreq x) := by
      unfold absWeight
      rw [min_eq_left (sub_nonpos.mpr hle)]
      exact Real.one_le_exp_iff.mpr (by nlinarith)
    have hstep : absWeight σ (hapFocalFreq x) *
        (-((wfInteriorPolynomial (n + 1)).eval (hapFocalFreq x)) +
          σ * (hapCoupling x - 2 * (hapFocalFreq x * (1 - hapFocalFreq x))) *
            (wfAbsorptionPolynomial n).derivative.eval (hapFocalFreq x)) ≤
        absWeight σ (hapFocalFreq x) *
          (-((wfInteriorPolynomial (n + 1)).eval (hapFocalFreq x))) :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
    exact hstep.trans (by nlinarith)
  · have hgt : 1 / 2 ≤ hapFocalFreq x := (not_le.mp hle).le
    simp only [hle, ↓reduceIte, sub_zero, absTestDeriv]
    have hw1 : absWeight σ (hapFocalFreq x) = 1 := by
      unfold absWeight
      rw [min_eq_right (sub_nonneg.mpr hgt)]
      simp
    rw [hw1, one_mul, one_mul]
    have hdg : (wfAbsorptionPolynomial n).derivative.eval (hapFocalFreq x) ≤ 0 :=
      wfAbsorptionPolynomial_deriv_nonpos hgt hp.2
    have hdrift : σ * hapCoupling x *
        (wfAbsorptionPolynomial n).derivative.eval (hapFocalFreq x) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hσ hG.1) hdg
    have hterm : hapFocalFreq x * (1 - hapFocalFreq x) / 2 *
        (wfAbsorptionPolynomial n).derivative.derivative.eval (hapFocalFreq x) =
        -((wfInteriorPolynomial (n + 1)).eval (hapFocalFreq x)) := by
      linarith [hgen]
    linarith

/-- The focal allele frequency hits `{0, 1}` in finite time almost surely. -/
theorem IsRecombHillRobertsonDiffusionLaw.focal_boundary_hit_ae
    {σ ρ : ℝ} (hσ : 0 ≤ σ) {x0 : Fin 4 → ℝ} {P : Measure C(ℝ≥0, Fin 4 → ℝ)}
    (hP : IsRecombHillRobertsonDiffusionLaw σ ρ x0 P) :
    ∀ᵐ w ∂P, ∃ t : ℝ≥0, hapFocalFreq (w t) = 0 ∨ hapFocalFreq (w t) = 1 := by
  let _ := hP.isProbabilityMeasure
  let E := C(ℝ≥0, Fin 4 → ℝ)
  let pC : C(Fin 4 → ℝ, ℝ) := ⟨hapFocalFreq, (continuous_apply 0).add (continuous_apply 2)⟩
  let proj : E → C(ℝ≥0, ℝ) := fun w => pC.comp w
  let A : Set E := proj ⁻¹' (⋃ n : ℕ, wfHitsBy 0 (n : ℝ≥0) ∪ wfHitsBy 1 (n : ℝ≥0))ᶜ
  have hA : MeasurableSet A :=
    ((MeasurableSet.iUnion fun n : ℕ =>
      (isClosed_wfHitsBy 0 (n : ℝ≥0)).measurableSet.union
        (isClosed_wfHitsBy 1 (n : ℝ≥0)).measurableSet).compl).preimage
      pC.continuous_postcomp.measurable
  have hno (w : E) (hw : w ∈ A) (t : ℝ≥0) : hapFocalFreq (w t) ≠ 0 ∧ hapFocalFreq (w t) ≠ 1 := by
    obtain ⟨n, hn⟩ := exists_nat_ge t
    exact ⟨fun he => hw (mem_iUnion.mpr ⟨n, Or.inl ⟨t, hn, he⟩⟩),
      fun he => hw (mem_iUnion.mpr ⟨n, Or.inr ⟨t, hn, he⟩⟩)⟩
  let B : ℝ := 4 * Real.exp (2 * σ)
  have hfinite (T : ℝ≥0) : (T : ℝ) * P.real A ≤ B := by
    let ν : Measure ℝ := volume.restrict (Ioc (0 : ℝ) T)
    have : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Ioc]⟩
    let U (z : E × ℝ) : Fin 4 → ℝ := z.1 z.2.toNNReal
    have hUc : Continuous U := continuous_eval.comp (continuous_fst.prodMk
      (continuous_real_toNNReal.comp continuous_snd))
    let V (n : ℕ) (x : ℝ) := (wfInteriorPolynomial (n + 1)).eval (clampUnit x)
    have hV (n : ℕ) (x : ℝ) : V n x ∈ Icc (0 : ℝ) 1 :=
      wfInteriorPolynomial_bounds (n + 1) (by omega) (clampUnit_mem x)
    let X (n : ℕ) (z : E × ℝ) := V n (hapFocalFreq (U z))
    have hXc (n : ℕ) : Continuous (X n) :=
      (wfInteriorPolynomial (n + 1)).continuous.comp
        (continuous_clampUnit.comp (pC.continuous.comp hUc))
    have hXi (n : ℕ) : Integrable (X n) (P.prod ν) :=
      Integrable.of_bound (hXc n).aestronglyMeasurable 1 (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hV n _).1]; exact (hV n _).2)
    have hXbound (n : ℕ) : (∫ z, X n z ∂P.prod ν) ≤ B := by
      obtain ⟨hC2, _, _⟩ := absTest_contDiff σ n
      have hf2 : ContDiff ℝ 2 (fun y : Fin 4 → ℝ => absTest σ n (hapFocalFreq y)) :=
        hC2.comp ((contDiff_hapCoord 0).add (contDiff_hapCoord 2))
      let Z (t : ℝ≥0) (w : E) := absTest σ n (hapFocalFreq (w t))
      have hZ_b (t : ℝ≥0) : ∀ᵐ w ∂P, |Z t w| ≤ 2 * Real.exp (2 * σ) :=
        hP.mem.mono fun w hw => absTest_bound hσ n (hapFocalFreq_mem (hw t))
      have hZi (t : ℝ≥0) : Integrable (Z t) P :=
        (integrable_const (2 * Real.exp (2 * σ))).mono'
          (hf2.continuous.comp (continuous_eval_const t)).aestronglyMeasurable
          ((hZ_b t).mono fun w hw => by simpa [Real.norm_eq_abs] using hw)
      let J (w : E) := ∫ u, X n (w, u) ∂ν
      have hJi : Integrable J P := (hXi n).integral_prod_left
      let genInt (w : E) : ℝ := ∫ u in (0 : ℝ)..(T : ℝ),
        recombHillRobertsonGenerator σ ρ (fun y => absTest σ n (hapFocalFreq y)) (w u.toNNReal)
      have hpoint_le : ∀ᵐ w ∂P, genInt w ≤ -J w := by
        filter_upwards [hP.mem] with w hw
        have hgen_eq : genInt w = ∫ u in (0 : ℝ)..(T : ℝ),
            (hapFocalFreq (w u.toNNReal) * (1 - hapFocalFreq (w u.toNNReal)) / 2 *
                deriv (deriv (absTest σ n)) (hapFocalFreq (w u.toNNReal)) +
              σ * hapCoupling (w u.toNNReal) *
                deriv (absTest σ n) (hapFocalFreq (w u.toNNReal))) :=
          intervalIntegral.integral_congr fun u _ =>
            recombHillRobertsonGenerator_scalar_focal σ ρ hC2 (hw u.toNNReal)
        have h1 : genInt w ≤ ∫ u in (0 : ℝ)..(T : ℝ), -(X n (w, u)) := by
          rw [hgen_eq]
          refine intervalIntegral.integral_mono_on (show (0 : ℝ) ≤ T from T.2) ?_ ?_
            fun u _ => ?_
          · have hLcont : Continuous (fun u : ℝ =>
                hapFocalFreq (w u.toNNReal) * (1 - hapFocalFreq (w u.toNNReal)) / 2 *
                  deriv (deriv (absTest σ n)) (hapFocalFreq (w u.toNNReal)) +
                σ * hapCoupling (w u.toNNReal) *
                  deriv (absTest σ n) (hapFocalFreq (w u.toNNReal))) := by
              have hd1c : Continuous (deriv (absTest σ n)) :=
                ((contDiff_succ_iff_deriv (n := 1)).mp hC2).2.2.continuous
              have hd2c : Continuous (deriv (deriv (absTest σ n))) :=
                ((contDiff_succ_iff_deriv (n := 0)).mp
                  ((contDiff_succ_iff_deriv (n := 1)).mp hC2).2.2).2.2.continuous
              have hwt : Continuous (fun u : ℝ => w u.toNNReal) :=
                w.continuous.comp continuous_real_toNNReal
              have hpt : Continuous (fun u : ℝ => hapFocalFreq (w u.toNNReal)) :=
                pC.continuous.comp hwt
              have hct : Continuous (fun u : ℝ => hapCoupling (w u.toNNReal)) := by
                unfold hapCoupling; fun_prop
              exact (((hpt.mul (continuous_const.sub hpt)).div_const 2).mul (hd2c.comp hpt)).add
                ((continuous_const.mul hct).mul (hd1c.comp hpt))
            exact hLcont.intervalIntegrable 0 T
          · exact ((hXc n).comp (continuous_const.prodMk continuous_id)).neg.intervalIntegrable 0 T
          · rw [← recombHillRobertsonGenerator_scalar_focal σ ρ hC2 (hw u.toNNReal)]
            have hmem_u := hapFocalFreq_mem (hw u.toNNReal)
            simpa [X, V, U, clampUnit_of_mem hmem_u] using
              recombGenerator_absTest_le hσ n (hw u.toNNReal)
        rw [intervalIntegral.integral_neg,
          intervalIntegral.integral_of_le (show (0 : ℝ) ≤ T from T.2)] at h1
        exact h1
      have hdyn := hP.dynkin (fun y => absTest σ n (hapFocalFreq y)) hf2 T
      have hInt_L : Integrable genInt P := by
        have hLcont : Continuous (fun y : Fin 4 → ℝ =>
            hapFocalFreq y * (1 - hapFocalFreq y) / 2 *
              deriv (deriv (absTest σ n)) (hapFocalFreq y) +
            σ * hapCoupling y * deriv (absTest σ n) (hapFocalFreq y)) := by
          have hd1c : Continuous (deriv (absTest σ n)) :=
            ((contDiff_succ_iff_deriv (n := 1)).mp hC2).2.2.continuous
          have hd2c : Continuous (deriv (deriv (absTest σ n))) :=
            ((contDiff_succ_iff_deriv (n := 0)).mp
              ((contDiff_succ_iff_deriv (n := 1)).mp hC2).2.2).2.2.continuous
          have hcc : Continuous hapCoupling := by unfold hapCoupling; fun_prop
          exact (((pC.continuous.mul (continuous_const.sub pC.continuous)).div_const 2).mul
            (hd2c.comp pC.continuous)).add
            ((continuous_const.mul hcc).mul (hd1c.comp pC.continuous))
        obtain ⟨M, hM⟩ := isCompact_hapSimplex.exists_bound_of_continuousOn hLcont.continuousOn
        have hIcont : Continuous (fun w : E =>
            ∫ u in (0 : ℝ)..(T : ℝ),
              (hapFocalFreq (w u.toNNReal) * (1 - hapFocalFreq (w u.toNNReal)) / 2 *
                deriv (deriv (absTest σ n)) (hapFocalFreq (w u.toNNReal)) +
              σ * hapCoupling (w u.toNNReal) *
                deriv (absTest σ n) (hapFocalFreq (w u.toNNReal)))) := by
          apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          exact hLcont.comp (continuous_eval.comp (continuous_fst.prodMk
            (continuous_real_toNNReal.comp continuous_snd)))
        have hcongr : genInt =ᵐ[P]
            fun w =>
              ∫ u in (0 : ℝ)..(T : ℝ),
                (hapFocalFreq (w u.toNNReal) * (1 - hapFocalFreq (w u.toNNReal)) / 2 *
                  deriv (deriv (absTest σ n)) (hapFocalFreq (w u.toNNReal)) +
                σ * hapCoupling (w u.toNNReal) *
                  deriv (absTest σ n) (hapFocalFreq (w u.toNNReal))) := by
          filter_upwards [hP.mem] with w hw
          refine intervalIntegral.integral_congr fun u _ =>
            recombHillRobertsonGenerator_scalar_focal σ ρ hC2 (hw u.toNNReal)
        refine Integrable.congr ?_ hcongr.symm
        refine (integrable_const (max M 0 * (T : ℝ))).mono' hIcont.aestronglyMeasurable ?_
        filter_upwards [hP.mem] with w hw
        have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := T)
          fun u _ => (hM _ (hw u.toNNReal)).trans (le_max_left M 0)
        simpa [abs_of_nonneg (show (0 : ℝ) ≤ T from T.2)] using hb
      have hZdiff : Integrable (fun w : E => Z T w - Z 0 w) P := (hZi T).sub (hZi 0)
      change (∫ w, (Z T w - Z 0 w) - genInt w ∂P) = 0 at hdyn
      rw [integral_sub hZdiff hInt_L, integral_sub (hZi T) (hZi 0)] at hdyn
      have hJle : (∫ w, genInt w ∂P) ≤ ∫ w, -J w ∂P :=
        integral_mono_ae hInt_L hJi.neg hpoint_le
      have hlo : -(2 * Real.exp (2 * σ)) ≤ ∫ w, Z T w ∂P := by
        simpa using integral_mono_ae (integrable_const (-(2 * Real.exp (2 * σ)))) (hZi T)
          ((hZ_b T).mono fun _ hw => (abs_le.mp hw).1)
      have hhi : (∫ w, Z 0 w ∂P) ≤ 2 * Real.exp (2 * σ) := by
        simpa using integral_mono_ae (hZi 0) (integrable_const (2 * Real.exp (2 * σ)))
          ((hZ_b 0).mono fun _ hw => (abs_le.mp hw).2)
      rw [integral_prod _ (hXi n)]
      change (∫ w, J w ∂P) ≤ B
      rw [integral_neg] at hJle
      dsimp only [B]
      linarith
    let I (z : E × ℝ) :=
      (Ioo (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) (clampUnit (hapFocalFreq (U z)))
    have hIc : Measurable I := (measurable_const.indicator measurableSet_Ioo).comp
      (continuous_clampUnit.comp (pC.continuous.comp hUc)).measurable
    have hlim := tendsto_integral_of_dominated_convergence (fun _ : E × ℝ => (1 : ℝ))
      (fun n => (hXc n).aestronglyMeasurable) (integrable_const (μ := P.prod ν) (1 : ℝ))
      (fun n => ae_of_all _ fun z => by
        rw [show X n z = V n (hapFocalFreq (U z)) from rfl, Real.norm_eq_abs,
          abs_of_nonneg (hV n _).1]
        exact (hV n _).2)
      (ae_of_all _ fun z => tendsto_wfInteriorPolynomial_eval (clampUnit_mem (hapFocalFreq (U z))))
    have hIbound : (∫ z, I z ∂P.prod ν) ≤ B :=
      le_of_tendsto hlim (Eventually.of_forall hXbound)
    let L (z : E × ℝ) := (A.indicator (fun _ => (1 : ℝ))) z.1
    have hLi : Integrable L (P.prod ν) :=
      (integrable_const (1 : ℝ)).indicator (hA.preimage measurable_fst)
    have hIi : Integrable I (P.prod ν) := (integrable_const (1 : ℝ)).mono' hIc.aestronglyMeasurable
      (ae_of_all _ fun z => by
        by_cases hz : clampUnit (hapFocalFreq (U z)) ∈ Ioo 0 1 <;> simp [I, hz])
    have hp (w : E) (hw : ∀ t, w t ∈ hapSimplex) (u : ℝ) : L (w, u) ≤ I (w, u) := by
      by_cases hwA : w ∈ A
      · have hunit := hapFocalFreq_mem (hw u.toNNReal)
        have hne := hno w hwA u.toNNReal
        have hint : hapFocalFreq (w u.toNNReal) ∈ Ioo 0 1 :=
          ⟨lt_of_le_of_ne hunit.1 hne.1.symm, lt_of_le_of_ne hunit.2 hne.2⟩
        simp only [L, I, U, clampUnit_of_mem hunit, indicator_of_mem hwA, indicator_of_mem hint,
          le_refl]
      · simp only [L, indicator_of_notMem hwA]
        exact indicator_nonneg (fun _ _ => zero_le_one) _
    have hLc : Measurable L := (measurable_const.indicator hA).comp measurable_fst
    have hlo := integral_mono_ae hLi hIi ((Measure.ae_prod_iff_ae_ae (measurableSet_le hLc hIc)).2
      (hP.mem.mono fun w hw => ae_of_all _ fun u => hp w hw u))
    have hmass : (∫ z, L z ∂P.prod ν) = (T : ℝ) * P.real A := by
      rw [integral_prod _ hLi]
      simp only [L, integral_const, smul_eq_mul]
      have hv : ν.real univ = (T : ℝ) := by simp [ν, Measure.real, Real.volume_Ioc]
      rw [hv, integral_const_mul, integral_indicator hA]
      simp [Measure.real]
    rw [hmass] at hlo
    exact hlo.trans hIbound
  have hnull : P A = 0 := (measureReal_eq_zero_iff (measure_ne_top P A)).mp (by
    by_contra h
    have hpos : 0 < P.real A := lt_of_le_of_ne measureReal_nonneg (Ne.symm h)
    let T : ℝ≥0 := ⟨(B + 1) / P.real A, by dsimp [B]; positivity⟩
    have hT := hfinite T
    change (B + 1) / P.real A * P.real A ≤ B at hT
    rw [div_mul_cancel₀ _ hpos.ne'] at hT
    linarith)
  have ha : ∀ᵐ w ∂P, w ∉ A := by simpa [ae_iff] using hnull
  filter_upwards [ha] with w hw
  change proj w ∉ (⋃ n : ℕ, wfHitsBy 0 (n : ℝ≥0) ∪ wfHitsBy 1 (n : ℝ≥0))ᶜ at hw
  obtain ⟨n, hn⟩ := mem_iUnion.mp (not_not.mp hw)
  rcases hn with ⟨t, _, ht⟩ | ⟨t, _, ht⟩
  · exact ⟨t, Or.inl ht⟩
  · exact ⟨t, Or.inr ht⟩

/-! ### Main positive-recombination refutation from full repulsion -/

/-- From full repulsion `(0, 1/2, 1/2, 0)`, any positive recombination `ρ > 0` and selection
`σ > 0` yield focal fixation strictly above `1/2 = hillRobertsonFixation σ (1/2) 1`.

Source: durrett2008, §8.2, Theorems 8.6–8.7, and §8.3, eq. (8.12). -/
theorem IsRecombHillRobertsonDiffusionLaw.fullRepulsion_fixation_gt_half
    {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) {P : Measure C(ℝ≥0, Fin 4 → ℝ)}
    (hP : IsRecombHillRobertsonDiffusionLaw σ ρ fullRepulsionPoint P) :
    (1 / 2 : ℝ) <
      P.real {w | ∃ t : ℝ≥0, hapFocalFreq (w t) = 1 ∧
        ∀ s : ℝ≥0, s ≤ t → hapFocalFreq (w s) ≠ 0} := by
  let _ := hP.isProbabilityMeasure
  let E := C(ℝ≥0, Fin 4 → ℝ)
  let pC : C(Fin 4 → ℝ, ℝ) := ⟨hapFocalFreq, (continuous_apply 0).add (continuous_apply 2)⟩
  let A : Set E :=
    {w | ∃ t : ℝ≥0, hapFocalFreq (w t) = 1 ∧ ∀ s : ℝ≥0, s ≤ t → hapFocalFreq (w s) ≠ 0}
  have hA : MeasurableSet A :=
    measurableSet_wfFirstOneBeforeZero.preimage pC.continuous_postcomp.measurable
  have hLG_cont : Continuous (recombHillRobertsonGenerator σ ρ hapCoupling) := by
    rw [show recombHillRobertsonGenerator σ ρ hapCoupling =
      fun x => -(x 0 * x 1 + 2 * x 0 * x 3 + x 2 * x 3) +
        hapDrift σ ρ x 0 * (x 1 + 2 * x 3) + hapDrift σ ρ x 1 * x 0 +
        hapDrift σ ρ x 2 * x 3 + hapDrift σ ρ x 3 * (2 * x 0 + x 2)
      from funext fun x => recombHillRobertsonGenerator_coupling_eq σ ρ x]
    unfold hapDrift hapOtherFreq hapFocalFreq hapLD
    fun_prop
  obtain ⟨M, hM⟩ := isCompact_hapSimplex.exists_bound_of_continuousOn hLG_cont.continuousOn
  -- Step 1: Continuity at 0 of u ↦ E[L G(w u)] gives E[L G(w u)] ≥ ρ/8 on [0, δ]
  let mLG : ℝ → ℝ := fun u => ∫ w, recombHillRobertsonGenerator σ ρ hapCoupling (w u.toNNReal) ∂P
  have hmLG_cont : Continuous mLG := by
    refine continuous_of_dominated (bound := fun _ => max M 0) ?_ ?_ (integrable_const _) ?_
    · intro u
      exact (hLG_cont.comp (continuous_eval_const u.toNNReal)).aestronglyMeasurable
    · intro u
      filter_upwards [hP.mem] with w hw
      exact (hM _ (hw u.toNNReal)).trans (le_max_left M 0)
    · exact Eventually.of_forall fun w =>
        hLG_cont.comp (w.continuous.comp continuous_real_toNNReal)
  have hmLG_0 : mLG 0 = ρ / 4 := by
    have hae : ∀ᵐ w ∂P,
        recombHillRobertsonGenerator σ ρ hapCoupling (w (0 : ℝ).toNNReal) = ρ / 4 := by
      filter_upwards [hP.start] with w hw
      simp [hw, recombHillRobertsonGenerator_coupling_fullRepulsion]
    have h0 : mLG 0 =
        ∫ w, recombHillRobertsonGenerator σ ρ hapCoupling (w (0 : ℝ).toNNReal) ∂P := rfl
    rw [h0, integral_congr_ae hae]
    simp
  have hnhds : ∀ᶠ u in 𝓝 (0 : ℝ), ρ / 8 < mLG u := by
    have hlt : ρ / 8 < mLG 0 := by rw [hmLG_0]; linarith
    exact hmLG_cont.continuousAt.eventually (Ioi_mem_nhds hlt)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hnhds
  -- Step 2: Dynkin for G gives E[G(w u)] ≥ (ρ/8) * u on [0, δ/2]
  let δ0 : ℝ := δ / 2
  have hδ0 : 0 < δ0 := half_pos hδ_pos
  have hG_C2 : ContDiff ℝ 2 hapCoupling := by
    unfold hapCoupling
    exact ((contDiff_hapCoord 0).mul (contDiff_hapCoord 1)).add
      ((contDiff_const.mul (contDiff_hapCoord 0)).mul (contDiff_hapCoord 3)) |>.add
      ((contDiff_hapCoord 2).mul (contDiff_hapCoord 3))
  have hG_int (t : ℝ≥0) : Integrable (fun w : E => hapCoupling (w t)) P :=
    (integrable_const (1 : ℝ)).mono'
      (hG_C2.continuous.comp (continuous_eval_const t)).aestronglyMeasurable
      (hP.mem.mono fun w hw => by
        have hGb := hapCoupling_bounds (hw t)
        have hq : hapFocalFreq (w t) * (1 - hapFocalFreq (w t)) ≤ 1 / 4 := by
          nlinarith [sq_nonneg (hapFocalFreq (w t) - 1 / 2)]
        rw [Real.norm_eq_abs, abs_of_nonneg hGb.1]
        linarith)
  have hEG_lower {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ δ0) :
      (ρ / 8) * u ≤ ∫ w, hapCoupling (w u.toNNReal) ∂P := by
    let uN : ℝ≥0 := u.toNNReal
    have huN : (uN : ℝ) = u := Real.coe_toNNReal u hu0
    have hdyn := hP.dynkin hapCoupling hG_C2 uN
    let ν : Measure ℝ := volume.restrict (Ioc (0 : ℝ) u)
    have : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Ioc]⟩
    have hProd_int : Integrable (fun z : E × ℝ =>
        recombHillRobertsonGenerator σ ρ hapCoupling (z.1 z.2.toNNReal)) (P.prod ν) := by
      have hc : Continuous (fun z : E × ℝ =>
          recombHillRobertsonGenerator σ ρ hapCoupling (z.1 z.2.toNNReal)) :=
        hLG_cont.comp (continuous_eval.comp (continuous_fst.prodMk
          (continuous_real_toNNReal.comp continuous_snd)))
      refine (integrable_const (max M 0)).mono' hc.aestronglyMeasurable ?_
      exact (Measure.ae_prod_iff_ae_ae
        (isClosed_le hc.norm continuous_const).measurableSet).2
        (hP.mem.mono fun w hw => ae_of_all _ fun v =>
          (hM _ (hw v.toNNReal)).trans (le_max_left M 0))
    have hFub : (∫ w, (∫ v in (0 : ℝ)..(uN : ℝ),
        recombHillRobertsonGenerator σ ρ hapCoupling (w v.toNNReal)) ∂P) =
        ∫ v in (0 : ℝ)..u, mLG v := by
      simp_rw [huN, intervalIntegral.integral_of_le hu0]
      exact (integral_integral_swap hProd_int)
    have hInt_L : Integrable (fun w : E =>
        ∫ v in (0 : ℝ)..(uN : ℝ),
          recombHillRobertsonGenerator σ ρ hapCoupling (w v.toNNReal)) P := by
      simp_rw [huN, intervalIntegral.integral_of_le hu0]
      exact hProd_int.integral_prod_left
    have hG0 : (∫ w, hapCoupling (w 0) ∂P) = 0 := by
      have hae : ∀ᵐ w ∂P, hapCoupling (w 0) = 0 := by
        filter_upwards [hP.start] with w hw
        simp [hw, hapCoupling, fullRepulsionPoint]
      rw [integral_congr_ae hae, integral_zero]
    have hGdiff : Integrable (fun w : E => hapCoupling (w uN) - hapCoupling (w 0)) P :=
      (hG_int uN).sub (hG_int 0)
    rw [integral_sub hGdiff hInt_L, integral_sub (hG_int uN) (hG_int 0),
      hG0, sub_zero, sub_eq_zero, hFub] at hdyn
    rw [hdyn]
    have hle : (∫ _v in (0 : ℝ)..u, ρ / 8) ≤ ∫ v in (0 : ℝ)..u, mLG v := by
      refine intervalIntegral.integral_mono_on hu0 (intervalIntegrable_const)
        (hmLG_cont.intervalIntegrable 0 u) fun v hv => ?_
      have hdist : dist v 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hv.1]
        dsimp only [δ0] at hu1
        linarith [hv.2, hu1, hδ_pos]
      exact (hδ hdist).le
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
    linarith
  -- Step 3: Dynkin for p gives E[p(w n)] ≥ 1/2 + σ * (ρ/16) * δ0^2 for all n ≥ δ0
  have hp_C2 : ContDiff ℝ 2 hapFocalFreq :=
    (contDiff_hapCoord 0).add (contDiff_hapCoord 2)
  have hp_int (t : ℝ≥0) : Integrable (fun w : E => hapFocalFreq (w t)) P :=
    (integrable_const (1 : ℝ)).mono'
      (pC.continuous.comp (continuous_eval_const t)).aestronglyMeasurable
      (hP.mem.mono fun w hw => by
        have hpb := hapFocalFreq_mem (hw t)
        rw [Real.norm_eq_abs, abs_of_nonneg hpb.1]; exact hpb.2)
  have hEp_ge (t : ℝ≥0) (ht : δ0 ≤ (t : ℝ)) :
      1 / 2 + σ * (ρ / 16) * δ0 ^ 2 ≤ ∫ w, hapFocalFreq (w t) ∂P := by
    have hdyn := hP.dynkin hapFocalFreq hp_C2 t
    let ν : Measure ℝ := volume.restrict (Ioc (0 : ℝ) t)
    have : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Ioc]⟩
    have hG_prod : Integrable (fun z : E × ℝ => σ * hapCoupling (z.1 z.2.toNNReal)) (P.prod ν) := by
      have hc : Continuous (fun z : E × ℝ => σ * hapCoupling (z.1 z.2.toNNReal)) :=
        continuous_const.mul (hG_C2.continuous.comp (continuous_eval.comp
          (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd))))
      refine (integrable_const σ).mono' hc.aestronglyMeasurable ?_
      exact (Measure.ae_prod_iff_ae_ae
        (isClosed_le hc.norm continuous_const).measurableSet).2
        (hP.mem.mono fun w hw => ae_of_all _ fun v => by
          have hGb := hapCoupling_bounds (hw v.toNNReal)
          have hq : hapFocalFreq (w v.toNNReal) * (1 - hapFocalFreq (w v.toNNReal)) ≤ 1 / 4 := by
            nlinarith [sq_nonneg (hapFocalFreq (w v.toNNReal) - 1 / 2)]
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hσ.le hGb.1)]
          nlinarith)
    have hcongr_L : (fun w : E => ∫ v in (0 : ℝ)..(t : ℝ),
        recombHillRobertsonGenerator σ ρ hapFocalFreq (w v.toNNReal)) =ᵐ[P]
        fun w => ∫ v in (0 : ℝ)..(t : ℝ), σ * hapCoupling (w v.toNNReal) := by
      filter_upwards [hP.mem] with w hw
      exact intervalIntegral.integral_congr fun v _ =>
        recombHillRobertsonGenerator_focal σ ρ (hw v.toNNReal)
    have hInt_L : Integrable (fun w : E => ∫ v in (0 : ℝ)..(t : ℝ),
        recombHillRobertsonGenerator σ ρ hapFocalFreq (w v.toNNReal)) P := by
      refine Integrable.congr ?_ hcongr_L.symm
      simp_rw [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ t from t.2)]
      exact hG_prod.integral_prod_left
    have hp0 : (∫ w, hapFocalFreq (w 0) ∂P) = 1 / 2 := by
      have hae : ∀ᵐ w ∂P, hapFocalFreq (w 0) = 1 / 2 := by
        filter_upwards [hP.start] with w hw
        simp [hw, hapFocalFreq, fullRepulsionPoint]
      rw [integral_congr_ae hae]
      simp
    have hpdiff : Integrable (fun w : E => hapFocalFreq (w t) - hapFocalFreq (w 0)) P :=
      (hp_int t).sub (hp_int 0)
    rw [integral_sub hpdiff hInt_L, integral_sub (hp_int t) (hp_int 0),
      hp0, sub_eq_zero, integral_congr_ae hcongr_L] at hdyn
    have hFub : (∫ w, (∫ v in (0 : ℝ)..(t : ℝ), σ * hapCoupling (w v.toNNReal)) ∂P) =
        ∫ v in (0 : ℝ)..(t : ℝ), σ * (∫ w, hapCoupling (w v.toNNReal) ∂P) := by
      simp_rw [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ t from t.2),
        ← integral_const_mul]
      exact integral_integral_swap hG_prod
    rw [hFub] at hdyn
    let mG : ℝ → ℝ := fun v => ∫ w, hapCoupling (w v.toNNReal) ∂P
    have hmG_cont : Continuous mG := by
      refine continuous_of_dominated (bound := fun _ => (1 : ℝ)) ?_ ?_ (integrable_const _) ?_
      · intro v
        exact (hG_C2.continuous.comp (continuous_eval_const v.toNNReal)).aestronglyMeasurable
      · intro v
        filter_upwards [hP.mem] with w hw
        have hGb := hapCoupling_bounds (hw v.toNNReal)
        have hq : hapFocalFreq (w v.toNNReal) * (1 - hapFocalFreq (w v.toNNReal)) ≤ 1 / 4 := by
          nlinarith [sq_nonneg (hapFocalFreq (w v.toNNReal) - 1 / 2)]
        rw [Real.norm_eq_abs, abs_of_nonneg hGb.1]; linarith
      · exact Eventually.of_forall fun w =>
          hG_C2.continuous.comp (w.continuous.comp continuous_real_toNNReal)
    have hmG_nn (v : ℝ) : 0 ≤ mG v :=
      integral_nonneg_of_ae (hP.mem.mono fun w hw => (hapCoupling_bounds (hw v.toNNReal)).1)
    have hsplit : (∫ v in (0 : ℝ)..(t : ℝ), σ * mG v) =
        (∫ v in (0 : ℝ)..δ0, σ * mG v) + ∫ v in δ0..(t : ℝ), σ * mG v :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((continuous_const.mul hmG_cont).intervalIntegrable 0 δ0)
        ((continuous_const.mul hmG_cont).intervalIntegrable δ0 t)).symm
    have htail : 0 ≤ ∫ v in δ0..(t : ℝ), σ * mG v :=
      intervalIntegral.integral_nonneg ht fun v _ => mul_nonneg hσ.le (hmG_nn v)
    have hhead : σ * (ρ / 16) * δ0 ^ 2 ≤ ∫ v in (0 : ℝ)..δ0, σ * mG v := by
      have hlin : (∫ v in (0 : ℝ)..δ0, σ * ((ρ / 8) * v)) ≤ ∫ v in (0 : ℝ)..δ0, σ * mG v :=
        intervalIntegral.integral_mono_on hδ0.le
          ((continuous_const.mul (continuous_const.mul continuous_id)).intervalIntegrable 0 δ0)
          ((continuous_const.mul hmG_cont).intervalIntegrable 0 δ0)
          fun v hv => mul_le_mul_of_nonneg_left (hEG_lower hv.1 hv.2) hσ.le
      have hcalc : (∫ v in (0 : ℝ)..δ0, σ * ((ρ / 8) * v)) = σ * (ρ / 16) * δ0 ^ 2 := by
        have hrew : (fun v : ℝ => σ * ((ρ / 8) * v)) = fun v => (σ * (ρ / 8)) * v := by
          funext v; ring
        have hid_int : (∫ v in (0 : ℝ)..δ0, v) = δ0 ^ 2 / 2 := by simp
        rw [hrew, intervalIntegral.integral_const_mul, hid_int]
        ring
      linarith
    have hEq : (∫ w, hapFocalFreq (w t) ∂P) - 1 / 2 = ∫ v in (0 : ℝ)..(t : ℝ), σ * mG v := hdyn
    linarith
  -- Step 4: Dominated convergence to the fixation indicator using boundary hit + absorption
  have hlim : ∀ᵐ w ∂P, Tendsto (fun n : ℕ => hapFocalFreq (w (n : ℝ≥0))) atTop
      (𝓝 (A.indicator (fun _ => (1 : ℝ)) w)) := by
    filter_upwards [hP.focal_boundary_hit_ae hσ.le,
      hP.focal_boundary_absorbing_ae hσ] with w hwh hwa
    obtain ⟨t, ht⟩ := hwh
    have hterminal : ∀ᶠ n : ℕ in atTop, hapFocalFreq (w (n : ℝ≥0)) = hapFocalFreq (w t) := by
      obtain ⟨n, hn⟩ := exists_nat_ge t
      exact (eventually_ge_atTop n).mono fun m hm => hwa t m (hn.trans (by exact_mod_cast hm)) ht
    have hclose : ∀ᶠ n : ℕ in atTop,
        hapFocalFreq (w (n : ℝ≥0)) = A.indicator (fun _ => (1 : ℝ)) w := by
      filter_upwards [hterminal] with n hn
      rcases ht with ht0 | ht1
      · have wh : w ∉ A := by
          rintro ⟨u, hu, hbefore⟩
          rcases le_total t u with htu | hut
          · exact hbefore t htu ht0
          · have hw := hwa u t hut (Or.inr hu)
            rw [ht0, hu] at hw; norm_num at hw
        rw [hn, ht0, indicator_of_notMem wh]
      · have wh : w ∈ A := by
          refine ⟨t, ht1, fun s hs hz => ?_⟩
          have hw := hwa s t hs (Or.inl hz)
          rw [ht1, hz] at hw; norm_num at hw
        rw [hn, ht1, indicator_of_mem wh]
    exact tendsto_const_nhds.congr' (hclose.mono fun _ hn => hn.symm)
  have hconv := tendsto_integral_of_dominated_convergence (fun _ : E => (1 : ℝ))
    (fun n : ℕ => (pC.continuous.comp (continuous_eval_const (n : ℝ≥0))).aestronglyMeasurable)
    (integrable_const _) (fun n => hP.mem.mono fun w hw => by
      change ‖hapFocalFreq (w (n : ℝ≥0))‖ ≤ 1
      have hpb := hapFocalFreq_mem (hw (n : ℝ≥0))
      rw [Real.norm_eq_abs, abs_of_nonneg hpb.1]; exact hpb.2) hlim
  have hreal : (∫ w, A.indicator (fun _ => (1 : ℝ)) w ∂P) = P.real A := by
    rw [integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one]
  rw [hreal] at hconv
  obtain ⟨N0, hN0⟩ := exists_nat_ge δ0
  have hge : 1 / 2 + σ * (ρ / 16) * δ0 ^ 2 ≤ P.real A :=
    ge_of_tendsto hconv ((eventually_ge_atTop N0).mono fun n hn =>
      hEp_ge (n : ℝ≥0) (hN0.trans (by exact_mod_cast hn)))
  have hpos_gap : 0 < σ * (ρ / 16) * δ0 ^ 2 := by positivity
  linarith

/-- Measure-valued refutation of carrying `hillRobertsonFixation` to positive recombination. -/
theorem IsRecombHillRobertsonDiffusionLaw.fullRepulsion_fixation_gt_completeLinkage
    {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) {P : Measure C(ℝ≥0, Fin 4 → ℝ)}
    (hP : IsRecombHillRobertsonDiffusionLaw σ ρ fullRepulsionPoint P) :
    ENNReal.ofReal (hillRobertsonFixation σ (1 / 2) 1) <
      P {w | ∃ t : ℝ≥0, hapFocalFreq (w t) = 1 ∧
        ∀ s : ℝ≥0, s ≤ t → hapFocalFreq (w s) ≠ 0} := by
  let _ := hP.isProbabilityMeasure
  rw [hillRobertsonFixation_fullRepulsion σ]
  have hgt := hP.fullRepulsion_fixation_gt_half hσ hρ
  have hfin : P {w | ∃ t : ℝ≥0, hapFocalFreq (w t) = 1 ∧
      ∀ s : ℝ≥0, s ≤ t → hapFocalFreq (w s) ≠ 0} ≠ ⊤ := measure_ne_top P _
  rw [← ENNReal.ofReal_toReal hfin]
  exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans (by norm_num) hgt)).2 hgt

end Rhone.Diffusion
