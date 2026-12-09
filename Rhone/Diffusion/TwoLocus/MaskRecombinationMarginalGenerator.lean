/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Diffusion.TwoLocus.MarginalGenerator
public import Rhone.MarkovChain.GeiringerPairwiseLD

/-! # The one-locus marginal generator for finite recombination masks -/

@[expose] public section

namespace Rhone.Diffusion

open MvPolynomial Finset
open Rhone.MarkovChain.Geiringer

variable {κ Ω : Type*} [Fintype κ] [DecidableEq κ] [Fintype Ω] [DecidableEq Ω]

/-- The polynomial summing haplotypes with allele `a` at the tagged locus. -/
noncomputable def maskLocusPolynomial (i : κ) (a : Ω) : MvPolynomial (κ → Ω) ℝ :=
  ∑ g ∈ Finset.univ.filter (fun g : κ → Ω => g i = a), X g

/-- The one-locus marginal mass defined by the mask recombination notation. -/
theorem eval_maskLocusPolynomial (x : (κ → Ω) → ℝ) (i : κ) (a : Ω) :
    eval x (maskLocusPolynomial i a) = marginal x {i} (fun _ => a) := by
  classical
  simp [maskLocusPolynomial, marginal, Finset.sum_filter, apply_ite]

/-- Pair-rate-one sampling covariance with the finite-mask recombination drift. -/
noncomputable def maskRecombinationGenerator (r : Finset κ → ℝ) (c : ℝ)
    (f : MvPolynomial (κ → Ω) ℝ) (x : (κ → Ω) → ℝ) : ℝ :=
  (∑ g, ∑ h, x g * ((if g = h then 1 else 0) - x h) *
    eval x (pderiv g (pderiv h f))) / 2 +
  c * ∑ g, (recombination r x g - x g) * eval x (pderiv g f)

/-- Each singleton projection intertwines the full mask generator with neutral Wright–Fisher. -/
theorem maskRecombinationGenerator_locusPolynomial
    (r : Finset κ → ℝ) (c : ℝ) (hr : ∑ B, r B = 1)
    (i : κ) (a : Ω) (x : (κ → Ω) → ℝ) (hx : ∑ g, x g = 1)
    (p : Polynomial ℝ) :
    maskRecombinationGenerator r c (p.eval₂ MvPolynomial.C (maskLocusPolynomial i a)) x =
      wfGenerator (fun z => p.eval z) (eval x (maskLocusPolynomial i a)) := by
  classical
  let S := Finset.univ.filter (fun g : κ → Ω => g i = a)
  have hFilter : (Finset.univ.filter (fun g => g ∈ S)) = S := by
    ext g
    simp
  let q := maskLocusPolynomial i a
  let e (v : Polynomial ℝ) := v.eval₂ MvPolynomial.C q
  let y := eval x q
  have hy : (∑ g ∈ S, x g) = y := by simp [S, y, q, maskLocusPolynomial]
  have hpq (g : κ → Ω) : pderiv g q = if g ∈ S then 1 else 0 := by
    change pderiv g (∑ h ∈ S, X h) = _
    simp [pderiv_X, Pi.single_apply]
  have hp (g : κ → Ω) (v : Polynomial ℝ) :
      pderiv g (e v) = if g ∈ S then e v.derivative else 0 := by
    have h := (pderiv g).map_aeval v q
    have hc : pderiv g (e v) = e v.derivative * pderiv g q := by
      simpa only [e, Polynomial.aeval_def, smul_eq_mul, MvPolynomial.algebraMap_eq] using h
    rw [hc, hpq]
    split_ifs <;> simp
  have hpp (g h : κ → Ω) :
      pderiv g (pderiv h (e p)) =
        if h ∈ S then if g ∈ S then e p.derivative.derivative else 0 else 0 := by
    rw [hp h]
    by_cases hh : h ∈ S
    · simp only [hh, ite_true, hp g]
    · simp only [hh, ite_false, map_zero]
  have he (v : Polynomial ℝ) : eval x (e v) = v.eval y := by
    simp [e, y, Polynomial.eval₂_eq_sum, Polynomial.eval_eq_sum, Polynomial.sum]
  have hc :
      (∑ g, ∑ h, x g * ((if g = h then 1 else 0) - x h) *
        eval x (pderiv g (pderiv h (e p)))) =
      (∑ g ∈ S, ∑ h ∈ S, x g * ((if g = h then 1 else 0) - x h)) *
        p.derivative.derivative.eval y := by
    have hrow (g : κ → Ω) :
        (∑ h, x g * ((if g = h then 1 else 0) - x h) *
          eval x (pderiv g (pderiv h (e p)))) =
        if g ∈ S then
          ∑ h ∈ S, x g * ((if g = h then 1 else 0) - x h) *
            p.derivative.derivative.eval y
        else 0 := by
      by_cases hg : g ∈ S
      · simp only [hpp, hg, ite_true, apply_ite, he, map_zero, mul_zero,
          ← Finset.sum_filter, hFilter]
      · simp [hpp, hg]
    simp only [hrow, ← Finset.sum_filter, hFilter]
    simp_rw [← Finset.sum_mul]
  have hcov :
      (∑ g ∈ S, ∑ h ∈ S, x g * ((if g = h then 1 else 0) - x h)) =
      y * (1 - y) := by
    have hinner (g : κ → Ω) (hg : g ∈ S) :
        (∑ h ∈ S, x g * ((if g = h then 1 else 0) - x h)) =
          x g - x g * y := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq, ite_eq_left hg, ← Finset.mul_sum, hy]
    calc
      _ = ∑ g ∈ S, (x g - x g * y) := Finset.sum_congr rfl hinner
      _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hy]; ring
  have hzero : (∑ g ∈ S, (recombination r x g - x g)) = 0 := by
    rw [Finset.sum_sub_distrib, hy]
    have he' := eval_maskLocusPolynomial (recombination r x) i a
    have hm := marginal_singleton_recombination r x i (fun _ => a) hr hx
    have hxe := eval_maskLocusPolynomial x i a
    rw [← hxe] at hm
    have hev : eval (recombination r x) q = y := he'.trans hm
    rw [← hev]
    simp [q, maskLocusPolynomial, S]
  have hd : (∑ g, (recombination r x g - x g) * eval x (pderiv g (e p))) = 0 := by
    simp only [hp, apply_ite, he, map_zero, mul_zero, ← Finset.sum_filter, hFilter]
    rw [← Finset.sum_mul, hzero, zero_mul]
  change maskRecombinationGenerator r c (e p) x = wfGenerator (fun z => p.eval z) y
  rw [maskRecombinationGenerator, hc, hcov, hd, mul_zero, add_zero, wfGenerator_eval]
  ring

/-- The example three-locus model starts on the first parent and switches independently. -/
noncomputable def threeLocusIndependentSwitchMask (r₁ r₂ : ℝ) (B : Finset (Fin 3)) : ℝ :=
  (if B = Finset.univ then (1 - r₁) * (1 - r₂) else 0) +
  (if B = {0, 1} then (1 - r₁) * r₂ else 0) +
  (if B = {0} then r₁ * (1 - r₂) else 0) +
  (if B = {0, 2} then r₁ * r₂ else 0)

theorem threeLocusIndependentSwitchMask_nonneg {r₁ r₂ : ℝ}
    (h₁ : r₁ ∈ Set.Icc (0 : ℝ) 1) (h₂ : r₂ ∈ Set.Icc (0 : ℝ) 1)
    (B : Finset (Fin 3)) : 0 ≤ threeLocusIndependentSwitchMask r₁ r₂ B := by
  have h₁₀ := h₁.1
  have h₂₀ := h₂.1
  have h₁' : 0 ≤ 1 - r₁ := sub_nonneg.mpr h₁.2
  have h₂' : 0 ≤ 1 - r₂ := sub_nonneg.mpr h₂.2
  unfold threeLocusIndependentSwitchMask
  split_ifs <;> positivity

theorem sum_threeLocusIndependentSwitchMask (r₁ r₂ : ℝ) :
    ∑ B, threeLocusIndependentSwitchMask r₁ r₂ B = 1 := by
  simp [threeLocusIndependentSwitchMask, Finset.sum_add_distrib]
  ring

end Rhone.Diffusion
