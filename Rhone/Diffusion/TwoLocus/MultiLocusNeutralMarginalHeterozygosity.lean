/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.TwoLocus.NeutralMarginalHeterozygosity
public import Rhone.MarkovChain.Geiringer.Marginal

/-! # Neutral marginal heterozygosity on the multilocus Wright–Fisher diffusion clocks

For any finite locus set `κ`, recombination intensity `c`, and Geiringer recombination mask
distribution `ρ : Finset κ → ℝ` summing to `1`, the recombination drift preserves every
one-locus marginal frequency `p_l`. Consequently the half-normalized generator satisfies
`A H_l = -H_l` and the unhalved generator satisfies `A H_l = -2 H_l` for `H_l = 2 p_l (1 - p_l)`.

Any polynomial martingale-problem solution on the haplotype simplex pushes forward at half
speed onto the neutral scalar Wright–Fisher diffusion at locus `l`, yielding
`E[H_l(X_{t/2})] = exp(-t) H_l(x₀)`, `E[H_l(X_t)] = exp(-2t) H_l(x₀)`, and the strict
mismatch `1 - 1 / (2 * N) < exp(-1 / (2 * N))` against the literal finite-census factor.
For `κ = Fin 3` with independent-switch recombination `(r1, r2)`, embedding the two-locus
path-law kernel onto the monomorphic third-locus face proves non-vacuous existence.
-/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory MvPolynomial Finset Filter Topology Set
open Rhone.MarkovChain
open scoped NNReal BoundedContinuousFunction

section GeneralMultiLocus

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Probability simplex of haplotype frequencies on `κ → Bool`. -/
def haplotypeSimplex (κ : Type) [Fintype κ] [DecidableEq κ] : Set ((κ → Bool) → ℝ) :=
  {x | (∀ h, 0 ≤ x h) ∧ ∑ h, x h = 1}

/-- One-locus marginal allele frequency polynomial at locus `l`. -/
noncomputable def focalMarginal (l : κ) : MvPolynomial (κ → Bool) ℝ :=
  ∑ h : κ → Bool, if h l = true then X h else 0

/-- Polynomial realization of the Geiringer recombination map `R_ρ(x)_h`. -/
noncomputable def recombPoly (ρ : Finset κ → ℝ) (h : κ → Bool) :
    MvPolynomial (κ → Bool) ℝ :=
  ∑ mask : Finset κ, C (ρ mask) *
    ∑ p : κ → Bool, ∑ q : κ → Bool,
      if Geiringer.assemble mask p q = h then X p * X q else 0

/-- Unhalved neutral multilocus Wright–Fisher generator with recombination intensity `c`
and recombination mask law `ρ`. -/
noncomputable def multiLocusGenerator (c : ℝ) (ρ : Finset κ → ℝ)
    (f : MvPolynomial (κ → Bool) ℝ) : MvPolynomial (κ → Bool) ℝ :=
  (∑ g : κ → Bool, ∑ h : κ → Bool,
    X g * (C (if g = h then (1 : ℝ) else 0) - X h) * pderiv g (pderiv h f)) +
    ∑ g : κ → Bool, C c * (recombPoly ρ g - X g) * pderiv g f

/-- With-replacement heterozygosity of the focal-locus marginal at locus `l`. -/
noncomputable def multiLocusMarginalHeterozygosity (l : κ) (x : (κ → Bool) → ℝ) : ℝ :=
  let p := eval x (focalMarginal l)
  2 * (p * (1 - p))

theorem recombPoly_eval (ρ : Finset κ → ℝ) (x : (κ → Bool) → ℝ) (h : κ → Bool) :
    eval x (recombPoly ρ h) = Geiringer.recombination ρ x h := by
  simp only [recombPoly, Geiringer.recombination, map_sum, map_mul, eval_C]
  refine sum_congr rfl fun mask _ => ?_
  congr 1
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  by_cases heq : Geiringer.assemble mask p q = h <;> simp [heq]

theorem pderiv_focalMarginal (g : κ → Bool) (l : κ) :
    pderiv g (focalMarginal l) = if g l = true then 1 else 0 := by
  classical
  simp only [focalMarginal, map_sum]
  have hterm (h : κ → Bool) :
      pderiv g (if h l = true then (X h : MvPolynomial (κ → Bool) ℝ) else 0) =
        if h = g then (if g l = true then 1 else 0) else 0 := by
    by_cases hhg : h = g
    · subst hhg
      by_cases hl : h l = true <;> simp [hl]
    · by_cases hl : h l = true
      · simp [hl, hhg, pderiv_X]
      · simp [hl, hhg]
  simp_rw [hterm]
  simp

/-- Any normalized Geiringer recombination mask law preserves every one-locus marginal. -/
theorem sum_recombDrift_focal (ρ : Finset κ → ℝ) (hρ : ∑ mask, ρ mask = 1)
    {x : (κ → Bool) → ℝ} (hx : ∑ h, x h = 1) (l : κ) :
    (∑ g : κ → Bool, if g l = true then Geiringer.recombination ρ x g - x g else 0) = 0 := by
  have hmarg (f : (κ → Bool) → ℝ) :
      (∑ g : κ → Bool, if g l = true then f g else 0) =
        Geiringer.marginal f {l} (fun _ => true) := by
    unfold Geiringer.marginal
    refine sum_congr rfl fun g _ => ?_
    by_cases hl : g l = true <;> simp [hl]
  have hempty : Geiringer.marginal x ∅ (fun _ => true) = 1 := by
    simpa [Geiringer.marginal] using hx
  have hsplit := Geiringer.marginal_recombination_split ρ x {l} (fun _ => true)
  have hpres : Geiringer.marginal (Geiringer.recombination ρ x) {l} (fun _ => true) =
      Geiringer.marginal x {l} (fun _ => true) := by
    rw [hsplit]
    have hterm (mask : Finset κ) :
        ρ mask * Geiringer.marginal x ({l} ∩ mask) (fun _ => true) *
          Geiringer.marginal x ({l} \ mask) (fun _ => true) =
          ρ mask * Geiringer.marginal x {l} (fun _ => true) := by
      by_cases hl : l ∈ mask
      · have hi : ({l} : Finset κ) ∩ mask = {l} := by ext k; simp [hl]
        have hs : ({l} : Finset κ) \ mask = ∅ := by
          ext k
          simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.notMem_empty, iff_false,
            not_and, not_not]
          rintro rfl; exact hl
        rw [hi, hs, hempty, mul_one]
      · have hi : ({l} : Finset κ) ∩ mask = ∅ := by
          ext k
          simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false,
            not_and]
          rintro rfl; exact hl
        have hs : ({l} : Finset κ) \ mask = {l} := by
          ext k
          simp only [Finset.mem_sdiff, Finset.mem_singleton, and_iff_left_iff_imp]
          rintro rfl; exact hl
        rw [hi, hs, hempty, mul_one]
    simp_rw [hterm, ← sum_mul, hρ, one_mul]
  have hsub :
      (∑ g : κ → Bool, if g l = true then Geiringer.recombination ρ x g - x g else 0) =
      (∑ g : κ → Bool, if g l = true then Geiringer.recombination ρ x g else 0) -
        (∑ g : κ → Bool, if g l = true then x g else 0) := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun g _ => by split_ifs <;> ring
  rw [hsub, hmarg, hmarg, hpres, sub_self]

/-- On the simplex, the half-speed multilocus generator acts on any polynomial of the focal
marginal `p_l` as the one-dimensional neutral Wright–Fisher generator. -/
theorem multiLocusGenerator_focalMarginal_half (c : ℝ) (ρ : Finset κ → ℝ)
    (hρ : ∑ mask, ρ mask = 1) (l : κ) {x : (κ → Bool) → ℝ} (hx : ∑ h, x h = 1)
    (p : Polynomial ℝ) :
    eval x (multiLocusGenerator c ρ (p.eval₂ MvPolynomial.C (focalMarginal l))) / 2 =
      wfGenerator (fun z => p.eval z) (eval x (focalMarginal l)) := by
  classical
  let q := focalMarginal l
  let e : Polynomial ℝ → MvPolynomial (κ → Bool) ℝ := fun r => r.eval₂ MvPolynomial.C q
  let y := eval x q
  have hchain (D : Derivation ℝ (MvPolynomial (κ → Bool) ℝ) (MvPolynomial (κ → Bool) ℝ))
      (r : Polynomial ℝ) : D (e r) = e r.derivative * D q := by
    simpa only [e, Polynomial.aeval_def, smul_eq_mul, MvPolynomial.algebraMap_eq]
      using D.map_aeval r q
  have hpart (g : κ → Bool) (r : Polynomial ℝ) :
      pderiv g (e r) = if g l = true then e r.derivative else 0 := by
    rw [hchain, pderiv_focalMarginal]
    split_ifs <;> simp
  have hsecond (g h : κ → Bool) :
      pderiv g (pderiv h (e p)) =
        if h l = true then if g l = true then e p.derivative.derivative else 0 else 0 := by
    rw [hpart]
    by_cases hh : h l = true
    · simp only [hh, ite_true, hpart]
    · rw [ite_eq_right hh, ite_eq_right hh, map_zero]
  have heval (r : Polynomial ℝ) : eval x (e r) = r.eval y := by
    induction r using Polynomial.induction_on with
    | C a => simp [e]
    | add a b ha hb => simp [e, Polynomial.eval₂_add, Polynomial.eval_add] at *; linarith
    | monomial n a _ => simp [e, y]
  have hy : (∑ g : κ → Bool, if g l = true then x g else 0) = y := by
    simp only [y, q, focalMarginal, map_sum]
    exact sum_congr rfl fun g _ => by split_ifs <;> simp
  have hcov : eval x
      (∑ g : κ → Bool, ∑ h : κ → Bool,
        X g * (C (if g = h then (1 : ℝ) else 0) - X h) * pderiv g (pderiv h (e p))) =
      y * (1 - y) * p.derivative.derivative.eval y := by
    have hterm (g h : κ → Bool) :
        eval x (X g * (C (if g = h then (1 : ℝ) else 0) - X h) * pderiv g (pderiv h (e p))) =
        (if g l = true ∧ h l = true then x g * ((if g = h then (1 : ℝ) else 0) - x h) else 0) *
          p.derivative.derivative.eval y := by
      simp only [map_mul, map_sub, eval_X, eval_C, hsecond]
      by_cases hh : h l = true <;> by_cases hg : g l = true <;>
        simp [hh, hg, heval]
    simp only [map_sum]
    simp_rw [hterm, ← sum_mul]
    congr 1
    have hsplit (g h : κ → Bool) :
        (if g l = true ∧ h l = true then x g * ((if g = h then (1 : ℝ) else 0) - x h) else 0) =
        (if g l = true ∧ g = h then x g else 0) -
          (if g l = true then x g else 0) * (if h l = true then x h else 0) := by
      by_cases hg : g l = true <;> by_cases hh : h l = true <;> by_cases heq : g = h
      · subst heq; simp [hg]; ring
      · simp [hg, hh, heq]
      · subst heq; exact absurd hg hh
      · simp [hg, hh, heq]
      · subst heq; exact absurd hh hg
      · simp [hg, hh, heq]
      · subst heq; simp [hg]
      · simp [hg, hh, heq]
    simp_rw [hsplit, sum_sub_distrib]
    have h1 : (∑ g : κ → Bool, ∑ h : κ → Bool, if g l = true ∧ g = h then x g else 0) = y := by
      rw [← hy]
      refine sum_congr rfl fun g _ => ?_
      by_cases hg : g l = true <;> simp [hg]
    have h2 : (∑ g : κ → Bool, ∑ h : κ → Bool,
        (if g l = true then x g else 0) * (if h l = true then x h else 0)) = y * y := by
      simp_rw [← mul_sum, hy, ← sum_mul, hy]
    rw [h1, h2]
    ring
  have hdrift : eval x
      (∑ g : κ → Bool, C c * (recombPoly ρ g - X g) * pderiv g (e p)) = 0 := by
    simp only [map_sum, map_mul, map_sub, eval_C, eval_X, recombPoly_eval, hpart]
    have hterm (g : κ → Bool) :
        c * (Geiringer.recombination ρ x g - x g) *
          eval x (if g l = true then e p.derivative else 0) =
        c * p.derivative.eval y *
          (if g l = true then Geiringer.recombination ρ x g - x g else 0) := by
      by_cases hg : g l = true
      · simp only [hg, ↓reduceIte, heval]; ring
      · simp [hg]
    simp_rw [hterm, ← mul_sum, sum_recombDrift_focal ρ hρ hx l, mul_zero]
  change eval x (multiLocusGenerator c ρ (e p)) / 2 = _
  rw [multiLocusGenerator, map_add, hcov, hdrift, add_zero, wfGenerator_eval]
  ring

/-- Half-clock (`-H`) and unhalved (`-2H`) marginal heterozygosity eigenvalues for any finite
locus set `κ` and normalized recombination mask law `ρ`. -/
theorem multiLocusGenerator_marginalHeterozygosity_half (c : ℝ) (ρ : Finset κ → ℝ)
    (hρ : ∑ mask, ρ mask = 1) (l : κ) {x : (κ → Bool) → ℝ} (hx : x ∈ haplotypeSimplex κ) :
    eval x (multiLocusGenerator c ρ
      ((Polynomial.C 2 * (Polynomial.X - Polynomial.X ^ 2) : Polynomial ℝ).eval₂
        MvPolynomial.C (focalMarginal l))) / 2 = -multiLocusMarginalHeterozygosity l x ∧
    eval x (multiLocusGenerator c ρ
      ((Polynomial.C 2 * (Polynomial.X - Polynomial.X ^ 2) : Polynomial ℝ).eval₂
        MvPolynomial.C (focalMarginal l))) = -2 * multiLocusMarginalHeterozygosity l x := by
  let p : Polynomial ℝ := Polynomial.C 2 * (Polynomial.X - Polynomial.X ^ 2)
  have hhalf : eval x (multiLocusGenerator c ρ (p.eval₂ MvPolynomial.C (focalMarginal l))) / 2 =
      -multiLocusMarginalHeterozygosity l x := by
    rw [multiLocusGenerator_focalMarginal_half c ρ hρ l hx.2 p, wfGenerator_eval]
    simp [p, Polynomial.derivative_mul, multiLocusMarginalHeterozygosity]
    ring
  refine ⟨hhalf, ?_⟩
  linarith

/-- Polynomial martingale problem for the unhalved neutral multilocus Wright–Fisher generator. -/
def IsNeutralMultiLocusPolynomialLaw (c : ℝ) (ρ : Finset κ → ℝ)
    (x0 : (κ → Bool) → ℝ) (P : Measure C(ℝ≥0, (κ → Bool) → ℝ)) : Prop :=
  IsProbabilityMeasure P ∧
    (∀ᵐ w ∂P, w 0 = x0) ∧
    (∀ᵐ w ∂P, ∀ t : ℝ≥0, w t ∈ haplotypeSimplex κ) ∧
    (∀ f : MvPolynomial (κ → Bool) ℝ,
      ∀ s t : ℝ≥0, s ≤ t →
      ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s) →
      ∀ h : (Fin k → (κ → Bool) → ℝ) →ᵇ ℝ,
        (∫ w, (eval (w t) f - eval (w s) f -
          ∫ u in (s : ℝ)..t, eval (w u.toNNReal) (multiLocusGenerator c ρ f)) *
            h (fun j => w (r j)) ∂P) = 0)

/-- Half-speed focal-marginal path map. -/
noncomputable def multiLocusFocalHalfPath (l : κ)
    (w : C(ℝ≥0, (κ → Bool) → ℝ)) : C(ℝ≥0, ℝ) :=
  (⟨fun x => eval x (focalMarginal l), MvPolynomial.continuous_eval (focalMarginal l)⟩ :
      C((κ → Bool) → ℝ, ℝ)).comp
    (w.comp ⟨fun t : ℝ≥0 => (1 / 2 : ℝ≥0) * t, continuous_const.mul continuous_id⟩)

/-- Half-speed pushforward measure of the focal-locus allele frequency. -/
noncomputable def multiLocusFocalHalfLaw (l : κ)
    (P : Measure C(ℝ≥0, (κ → Bool) → ℝ)) : Measure C(ℝ≥0, ℝ) :=
  P.map (multiLocusFocalHalfPath l)

/-- Pushing forward a neutral multilocus diffusion at half speed gives a neutral one-locus
Wright–Fisher diffusion at every focal locus `l`. -/
theorem IsNeutralMultiLocusPolynomialLaw.focalMarginal_half
    {c : ℝ} {ρ : Finset κ → ℝ} (hρ : ∑ mask, ρ mask = 1) (l : κ)
    {x0 : (κ → Bool) → ℝ} {P : Measure C(ℝ≥0, (κ → Bool) → ℝ)}
    (hP : IsNeutralMultiLocusPolynomialLaw c ρ x0 P) :
    IsWrightFisherSelectionMutationDiffusionLaw 0 0 0 (eval x0 (focalMarginal l))
      (multiLocusFocalHalfLaw l P) := by
  classical
  let G := κ → Bool
  let a : ℝ≥0 := 1 / 2
  let Y : (G → ℝ) → ℝ := fun x => eval x (focalMarginal l)
  have hY : Continuous Y := MvPolynomial.continuous_eval _
  have hc : Continuous (multiLocusFocalHalfPath l) :=
    (ContinuousMap.continuous_postcomp ⟨Y, hY⟩).comp
      (ContinuousMap.continuous_precomp ⟨fun t : ℝ≥0 => a * t,
        continuous_const.mul continuous_id⟩)
  have hYmem {x : G → ℝ} (hx : x ∈ haplotypeSimplex κ) : Y x ∈ Icc (0 : ℝ) 1 := by
    have hy : Y x = ∑ h : G, if h l = true then x h else 0 := by
      simp only [Y, focalMarginal, map_sum]
      exact sum_congr rfl fun h _ => by split_ifs <;> simp
    rw [hy]
    refine ⟨sum_nonneg fun h _ => by
      split_ifs
      · exact hx.1 h
      · exact le_rfl, ?_⟩
    calc
      (∑ h : G, if h l = true then x h else 0) ≤ ∑ h : G, x h :=
        sum_le_sum fun h _ => by
          split_ifs
          · exact le_rfl
          · exact hx.1 h
      _ = 1 := hx.2
  let : IsProbabilityMeasure P := hP.1
  have hstart : ∀ᵐ v ∂multiLocusFocalHalfLaw l P, v 0 = Y x0 := by
    apply (ae_map_iff hc.measurable.aemeasurable
      (isClosed_eq (continuous_eval_const 0) continuous_const).measurableSet).2
    filter_upwards [hP.2.1] with w hw
    change Y (w (a * 0)) = Y x0
    simp only [mul_zero, hw]
  have hmem : ∀ᵐ v ∂multiLocusFocalHalfLaw l P, ∀ t, v t ∈ Icc (0 : ℝ) 1 := by
    have hmset : MeasurableSet {v : C(ℝ≥0, ℝ) | ∀ t, v t ∈ Icc (0 : ℝ) 1} := by
      have he : {v : C(ℝ≥0, ℝ) | ∀ t, v t ∈ Icc (0 : ℝ) 1} =
          ⋂ t : ℝ≥0, (fun v : C(ℝ≥0, ℝ) => v t) ⁻¹' Icc (0 : ℝ) 1 := by
        ext v; simp
      rw [he]
      exact (isClosed_iInter fun t : ℝ≥0 =>
        (isClosed_Icc : IsClosed (Icc (0 : ℝ) 1)).preimage
          (continuous_eval_const t)).measurableSet
    apply (ae_map_iff hc.measurable.aemeasurable hmset).2
    filter_upwards [hP.2.2.1] with w hw
    exact fun t => hYmem (hw (a * t))
  refine {
    isProbabilityMeasure := (Measure.isProbabilityMeasure_map_iff
      hc.measurable.aemeasurable).mpr inferInstance
    start := hstart
    mem := hmem
    martingale := ?_ }
  rintro f ⟨p, rfl⟩ s t hst k r hr h
  let q := p.eval₂ MvPolynomial.C (focalMarginal l)
  let A : ℝ → ℝ := wfSelectionMutationGenerator 0 0 0 (fun z => p.eval z)
  have hA : Continuous A := by
    change Continuous (fun z => wfSelectionMutationGenerator 0 0 0 (fun z => p.eval z) z)
    simp only [wfSelectionMutationGenerator, wfGenerator_eval, Polynomial.deriv]
    fun_prop
  let proj : C((Fin k → G → ℝ), (Fin k → ℝ)) :=
    ⟨fun v j => Y (v j), continuous_pi fun j => hY.comp (continuous_apply j)⟩
  have hm := hP.2.2.2 q (a * s) (a * t) (mul_le_mul_of_nonneg_left hst (by positivity))
    k (fun j => a * r j) (fun j => mul_le_mul_of_nonneg_left (hr j) (by positivity))
    (h.compContinuous proj)
  have hp (x : G → ℝ) : eval x q = p.eval (Y x) := by
    simp [q, Y, Polynomial.eval₂_eq_sum, Polynomial.eval_eq_sum, Polynomial.sum]
  have hi (w : C(ℝ≥0, G → ℝ)) (hw : ∀ u, w u ∈ haplotypeSimplex κ) :
      (∫ u in (s : ℝ)..t, A (Y (w (a * u.toNNReal)))) =
      ∫ u in ((a * s : ℝ≥0) : ℝ)..((a * t : ℝ≥0) : ℝ),
        eval (w u.toNNReal) (multiLocusGenerator c ρ q) := by
    let g : ℝ → ℝ := fun u => eval (w u.toNNReal) (multiLocusGenerator c ρ q)
    have he (u : ℝ) : A (Y (w (a * u.toNNReal))) = g ((1 / 2 : ℝ) * u) / 2 := by
      have hg := multiLocusGenerator_focalMarginal_half c ρ hρ l (hw (a * u.toNNReal)).2 p
      have hwf : A (Y (w (a * u.toNNReal))) =
          wfGenerator (fun z => p.eval z) (Y (w (a * u.toNNReal))) := by
        simp [A, wfSelectionMutationGenerator]
      have hn : ((1 / 2 : ℝ) * u).toNNReal = a * u.toNNReal := by
        rw [Real.toNNReal_mul (by norm_num)]
        congr 1
        norm_num [a, Real.toNNReal_div]
      rw [hwf]
      simpa only [g, hn, Y, q] using hg.symm
    simp_rw [he]
    rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_mul_left g (by norm_num)]
    norm_num [a, smul_eq_mul]
    congr 1
  let D : C(ℝ≥0, ℝ) → ℝ := fun v =>
    (p.eval (v t) - p.eval (v s) - ∫ u in (s : ℝ)..t, A (v u.toNNReal)) *
      h (fun j => v (r j))
  have hDc : Continuous D := by
    have hj : Continuous fun z : C(ℝ≥0, ℝ) × ℝ => A (z.1 z.2.toNNReal) :=
      hA.comp (continuous_eval.comp
        (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd)))
    exact (((p.continuous.comp (continuous_eval_const t)).sub
      (p.continuous.comp (continuous_eval_const s))).sub
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hj _ _)).mul
      (h.continuous.comp (continuous_pi fun j => continuous_eval_const (r j)))
  change (∫ v, D v ∂P.map (multiLocusFocalHalfPath l)) = 0
  rw [integral_map hc.measurable.aemeasurable hDc.aestronglyMeasurable]
  calc
    (∫ w, D (multiLocusFocalHalfPath l w) ∂P) =
        ∫ w, (eval (w (a * t)) q - eval (w (a * s)) q -
          ∫ u in ((a * s : ℝ≥0) : ℝ)..((a * t : ℝ≥0) : ℝ),
            eval (w u.toNNReal) (multiLocusGenerator c ρ q)) *
          (h.compContinuous proj) (fun j => w (a * r j)) ∂P := by
      apply integral_congr_ae
      filter_upwards [hP.2.2.1] with w hw
      change (p.eval (Y (w (a * t))) - p.eval (Y (w (a * s))) -
        ∫ u in (s : ℝ)..t, A (Y (w (a * u.toNNReal)))) *
        h (fun j => Y (w (a * r j))) = _
      rw [hi w hw]
      simp only [hp, BoundedContinuousFunction.compContinuous_apply, proj, ContinuousMap.coe_mk]
    _ = 0 := hm

/-- Expected focal heterozygosity on both the half clock (`exp(-t)`) and unhalved clock
(`exp(-2t)`) for any neutral multilocus Wright–Fisher diffusion law. -/
theorem IsNeutralMultiLocusPolynomialLaw.integral_marginalHeterozygosity
    {c : ℝ} {ρ : Finset κ → ℝ} (hρ : ∑ mask, ρ mask = 1) (l : κ)
    {x0 : (κ → Bool) → ℝ} {P : Measure C(ℝ≥0, (κ → Bool) → ℝ)}
    (hP : IsNeutralMultiLocusPolynomialLaw c ρ x0 P) (t : ℝ≥0) :
    (∫ w, multiLocusMarginalHeterozygosity l (w ((1 / 2 : ℝ≥0) * t)) ∂P) =
      Real.exp (-(t : ℝ)) * multiLocusMarginalHeterozygosity l x0 ∧
    (∫ w, multiLocusMarginalHeterozygosity l (w t) ∂P) =
      Real.exp (-2 * (t : ℝ)) * multiLocusMarginalHeterozygosity l x0 := by
  let y : ((κ → Bool) → ℝ) → ℝ := fun x => eval x (focalMarginal l)
  let H : ℝ → ℝ := fun p => 2 * (p * (1 - p))
  have hy : Continuous y := MvPolynomial.continuous_eval _
  have hPath : Continuous (multiLocusFocalHalfPath l) :=
    (ContinuousMap.continuous_postcomp ⟨y, hy⟩).comp
      (ContinuousMap.continuous_precomp ⟨fun s : ℝ≥0 => (1 / 2 : ℝ≥0) * s,
        continuous_const.mul continuous_id⟩)
  have hH : Continuous H := by
    dsimp [H]
    fun_prop
  have hScalar := hP.focalMarginal_half hρ l
  have hHalf (s : ℝ≥0) :
      (∫ w, multiLocusMarginalHeterozygosity l (w ((1 / 2 : ℝ≥0) * s)) ∂P) =
        Real.exp (-(s : ℝ)) * multiLocusMarginalHeterozygosity l x0 := by
    have hMoment : (∫ v, v s * (1 - v s) ∂multiLocusFocalHalfLaw l P) =
        y x0 * (1 - y x0) * Real.exp (-(s : ℝ)) := by
      simpa using hScalar.mutation_diversity le_rfl le_rfl hScalar.start_mem s
    have hMap := integral_map hPath.measurable.aemeasurable
      (hH.comp (continuous_eval_const s)).aestronglyMeasurable (μ := P)
    change (∫ v, H (v s) ∂multiLocusFocalHalfLaw l P) =
      (∫ w, multiLocusMarginalHeterozygosity l (w ((1 / 2 : ℝ≥0) * s)) ∂P) at hMap
    rw [← hMap]
    change (∫ v, 2 * (v s * (1 - v s)) ∂multiLocusFocalHalfLaw l P) =
      Real.exp (-(s : ℝ)) * (2 * (y x0 * (1 - y x0)))
    rw [integral_const_mul, hMoment]
    ring
  refine ⟨hHalf t, ?_⟩
  have h := hHalf (2 * t)
  rw [← mul_assoc, show (1 / 2 : ℝ≥0) * 2 = 1 by norm_num, one_mul] at h
  simpa only [NNReal.coe_mul, NNReal.coe_ofNat, neg_mul] using h

/-- At one matched generation, the literal finite-census factor `1 - 1 / (2 * N)` is strictly
too small for every neutral multilocus diffusion with positive initial heterozygosity. -/
theorem IsNeutralMultiLocusPolynomialLaw.oneGeneration_marginalHeterozygosity_gt_literal
    {c : ℝ} {ρ : Finset κ → ℝ} (hρ : ∑ mask, ρ mask = 1) (l : κ)
    {x0 : (κ → Bool) → ℝ} {P : Measure C(ℝ≥0, (κ → Bool) → ℝ)}
    (hP : IsNeutralMultiLocusPolynomialLaw c ρ x0 P) {N : ℕ} (hN : 0 < N)
    (hH : 0 < multiLocusMarginalHeterozygosity l x0) :
    (1 - 1 / ((2 * N : ℕ) : ℝ)) * multiLocusMarginalHeterozygosity l x0 <
      ∫ w, multiLocusMarginalHeterozygosity l
        (w ((1 / 2 : ℝ≥0) * (1 / ((2 * N : ℕ) : ℝ≥0)))) ∂P := by
  rw [(hP.integral_marginalHeterozygosity hρ l (1 / ((2 * N : ℕ) : ℝ≥0))).1]
  have hM : (0 : ℝ) < ((2 * N : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (by decide : 0 < 2) hN
  have h := Real.one_sub_lt_exp_neg (ne_of_gt (one_div_pos.mpr hM))
  apply mul_lt_mul_of_pos_right _ hH
  simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_natCast] using h

end GeneralMultiLocus

section ThreeLocusSpecialization

/-- Three-locus independent-switch recombination mask distribution with interval switch
probabilities `r1` (between loci 0 and 1) and `r2` (between loci 1 and 2). -/
noncomputable def threeLocusSwitchMask (r1 r2 : ℝ) (B : Finset (Fin 3)) : ℝ :=
  (if B = ({0, 1, 2} : Finset (Fin 3)) then (1 - r1) * (1 - r2) else 0) +
  (if B = ({0, 1} : Finset (Fin 3)) then (1 - r1) * r2 else 0) +
  (if B = ({0} : Finset (Fin 3)) then r1 * (1 - r2) else 0) +
  (if B = ({0, 2} : Finset (Fin 3)) then r1 * r2 else 0)

theorem threeLocusSwitchMask_sum (r1 r2 : ℝ) :
    ∑ B : Finset (Fin 3), threeLocusSwitchMask r1 r2 B = 1 := by
  simp only [threeLocusSwitchMask, sum_add_distrib, sum_ite_eq', Finset.mem_univ, ite_true]
  ring

theorem threeLocusSwitchMask_nonneg {r1 r2 : ℝ}
    (h10 : 0 ≤ r1) (h11 : r1 ≤ 1) (h20 : 0 ≤ r2) (h21 : r2 ≤ 1)
    (B : Finset (Fin 3)) : 0 ≤ threeLocusSwitchMask r1 r2 B := by
  unfold threeLocusSwitchMask
  have h1' : 0 ≤ 1 - r1 := sub_nonneg.mpr h11
  have h2' : 0 ≤ 1 - r2 := sub_nonneg.mpr h21
  have a : 0 ≤ if B = ({0, 1, 2} : Finset (Fin 3)) then (1 - r1) * (1 - r2) else 0 := by
    split_ifs
    · exact mul_nonneg h1' h2'
    · exact le_rfl
  have b : 0 ≤ if B = ({0, 1} : Finset (Fin 3)) then (1 - r1) * r2 else 0 := by
    split_ifs
    · exact mul_nonneg h1' h20
    · exact le_rfl
  have c' : 0 ≤ if B = ({0} : Finset (Fin 3)) then r1 * (1 - r2) else 0 := by
    split_ifs
    · exact mul_nonneg h10 h2'
    · exact le_rfl
  have d : 0 ≤ if B = ({0, 2} : Finset (Fin 3)) then r1 * r2 else 0 := by
    split_ifs
    · exact mul_nonneg h10 h20
    · exact le_rfl
  linarith

/-- Three-locus marginal heterozygosity eigenvalues (`-H` on half clock, `-2H` unhalved) at every
locus `l : Fin 3` for arbitrary recombination intensity `c` and switch probabilities `r1, r2`. -/
theorem threeLocus_marginalHeterozygosity_half (c r1 r2 : ℝ) (l : Fin 3)
    {x : (Fin 3 → Bool) → ℝ} (hx : x ∈ haplotypeSimplex (Fin 3)) :
    eval x (multiLocusGenerator c (threeLocusSwitchMask r1 r2)
      ((Polynomial.C 2 * (Polynomial.X - Polynomial.X ^ 2) : Polynomial ℝ).eval₂
        MvPolynomial.C (focalMarginal l))) / 2 = -multiLocusMarginalHeterozygosity l x ∧
    eval x (multiLocusGenerator c (threeLocusSwitchMask r1 r2)
      ((Polynomial.C 2 * (Polynomial.X - Polynomial.X ^ 2) : Polynomial ℝ).eval₂
        MvPolynomial.C (focalMarginal l))) = -2 * multiLocusMarginalHeterozygosity l x :=
  multiLocusGenerator_marginalHeterozygosity_half c (threeLocusSwitchMask r1 r2)
    (threeLocusSwitchMask_sum r1 r2) l hx

/-- Encode a biallelic `Fin 2` index as a Boolean allele (`0 ↦ true`, `1 ↦ false`). -/
def fin2ToBool (i : Fin 2) : Bool := decide (i = 0)

/-- Decode a Boolean allele to a biallelic `Fin 2` index (`true ↦ 0`, `false ↦ 1`). -/
def boolToFin2 (b : Bool) : Fin 2 := if b then 0 else 1

private theorem boolToFin2_fin2ToBool (i : Fin 2) : boolToFin2 (fin2ToBool i) = i := by
  fin_cases i <;> decide

private theorem fin2ToBool_boolToFin2 (b : Bool) : fin2ToBool (boolToFin2 b) = b := by
  cases b <;> decide

/-- Lift a two-locus gamete `(i, j)` to the three-locus face where locus 2 is `true`. -/
def liftTwoLocus (ij : Fin 2 × Fin 2) : Fin 3 → Bool
  | 0 => fin2ToBool ij.1
  | 1 => fin2ToBool ij.2
  | 2 => true

/-- Embed a two-locus gamete frequency vector onto the monomorphic locus-2 face of the
three-locus haplotype simplex. -/
def embedTwoLocus (x : Fin 2 × Fin 2 → ℝ) (h : Fin 3 → Bool) : ℝ :=
  if h 2 = true then x (boolToFin2 (h 0), boolToFin2 (h 1)) else 0

private theorem liftTwoLocus_injective : Function.Injective liftTwoLocus := by
  intro a b hab
  have h0 : fin2ToBool a.1 = fin2ToBool b.1 := congrFun hab 0
  have h1 : fin2ToBool a.2 = fin2ToBool b.2 := congrFun hab 1
  exact Prod.ext
    (by simpa [boolToFin2_fin2ToBool] using congrArg boolToFin2 h0)
    (by simpa [boolToFin2_fin2ToBool] using congrArg boolToFin2 h1)

private theorem embedTwoLocus_lift (x : Fin 2 × Fin 2 → ℝ) (ij : Fin 2 × Fin 2) :
    embedTwoLocus x (liftTwoLocus ij) = x ij := by
  simp [embedTwoLocus, liftTwoLocus, boolToFin2_fin2ToBool]

private theorem sum_embedTwoLocus {α : Type*} [AddCommMonoid α]
    (F : (Fin 3 → Bool) → α) (hzero : ∀ h : Fin 3 → Bool, h 2 = false → F h = 0) :
    (∑ h : Fin 3 → Bool, F h) = ∑ ij : Fin 2 × Fin 2, F (liftTwoLocus ij) := by
  have hfilt : (∑ h : Fin 3 → Bool, F h) = ∑ h with h 2 = true, F h := by
    rw [Finset.sum_filter]
    refine sum_congr rfl fun h _ => ?_
    cases hh : h 2
    · simp [hzero h hh]
    · simp
  rw [hfilt]
  refine Finset.sum_bij (fun h _ => (boolToFin2 (h 0), boolToFin2 (h 1)))
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro h1 hh1 h2 hh2 heq
    have e0 : h1 0 = h2 0 := by
      simpa [fin2ToBool_boolToFin2] using congrArg fin2ToBool (Prod.mk.inj heq).1
    have e1 : h1 1 = h2 1 := by
      simpa [fin2ToBool_boolToFin2] using congrArg fin2ToBool (Prod.mk.inj heq).2
    have e2 : h1 2 = h2 2 := (mem_filter.mp hh1).2.trans (mem_filter.mp hh2).2.symm
    funext k
    fin_cases k <;> assumption
  · intro ij _
    refine ⟨liftTwoLocus ij, mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, ?_⟩
    simp [liftTwoLocus, boolToFin2_fin2ToBool]
  · intro h hh
    have heq : liftTwoLocus (boolToFin2 (h 0), boolToFin2 (h 1)) = h := by
      funext k
      fin_cases k
      · exact fin2ToBool_boolToFin2 (h 0)
      · exact fin2ToBool_boolToFin2 (h 1)
      · exact (mem_filter.mp hh).2.symm
    rw [heq]

theorem embedTwoLocus_mem_simplex {x : Fin 2 × Fin 2 → ℝ} (hx : x ∈ gameteSimplex 2 2) :
    embedTwoLocus x ∈ haplotypeSimplex (Fin 3) := by
  refine ⟨fun h => ?_, ?_⟩
  · unfold embedTwoLocus
    split_ifs
    · exact hx.1 _
    · exact le_rfl
  · rw [sum_embedTwoLocus (embedTwoLocus x) (fun h hh => by simp [embedTwoLocus, hh])]
    simpa [embedTwoLocus_lift] using hx.2

/-- Algebra homomorphism pulling three-locus polynomials back to the monomorphic locus-2 face. -/
noncomputable def pullbackTwoLocus :
    MvPolynomial (Fin 3 → Bool) ℝ →ₐ[ℝ] MvPolynomial (Fin 2 × Fin 2) ℝ :=
  MvPolynomial.aeval fun h =>
    if h 2 = true then X (boolToFin2 (h 0), boolToFin2 (h 1)) else 0

private theorem eval_embedTwoLocus (x : Fin 2 × Fin 2 → ℝ) (f : MvPolynomial (Fin 3 → Bool) ℝ) :
    eval (embedTwoLocus x) f = eval x (pullbackTwoLocus f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [pullbackTwoLocus]
  | add p q hp hq => simp [hp, hq]
  | mul_X p h hp =>
    simp only [map_mul, hp, eval_X, pullbackTwoLocus, aeval_X]
    unfold embedTwoLocus
    split_ifs <;> simp

private theorem pderiv_pullbackTwoLocus (ij : Fin 2 × Fin 2) (f : MvPolynomial (Fin 3 → Bool) ℝ) :
    pderiv ij (pullbackTwoLocus f) = pullbackTwoLocus (pderiv (liftTwoLocus ij) f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [pullbackTwoLocus]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p h hp =>
    simp only [map_mul, Derivation.leibniz, map_add, smul_eq_mul, hp]
    suffices pderiv ij (pullbackTwoLocus (X h)) =
        pullbackTwoLocus (pderiv (liftTwoLocus ij) (X h)) by rw [this]
    by_cases heq : h = liftTwoLocus ij
    · subst heq
      simp [pullbackTwoLocus, liftTwoLocus, boolToFin2_fin2ToBool, pderiv_X]
    · have hzero : pderiv ij (pullbackTwoLocus (X h)) = 0 := by
        simp only [pullbackTwoLocus, aeval_X]
        by_cases h2 : h 2 = true
        · simp only [h2, ↓reduceIte, pderiv_X]
          have hne : (boolToFin2 (h 0), boolToFin2 (h 1)) ≠ ij := by
            intro hEq
            apply heq
            funext k
            fin_cases k
            · exact (fin2ToBool_boolToFin2 (h 0)).symm.trans
                (congrArg fin2ToBool (Prod.mk.inj hEq).1)
            · exact (fin2ToBool_boolToFin2 (h 1)).symm.trans
                (congrArg fin2ToBool (Prod.mk.inj hEq).2)
            · exact h2
          rw [Pi.single_eq_of_ne hne]
        · simp [h2]
      rw [hzero, pderiv_X, Pi.single_eq_of_ne heq, map_zero]

private theorem eval_embedTwoLocus_recomb (r1 r2 : ℝ) {x : Fin 2 × Fin 2 → ℝ}
    (hx : ∑ g, x g = 1) (h : Fin 3 → Bool) :
    Geiringer.recombination (threeLocusSwitchMask r1 r2) (embedTwoLocus x) h =
      if h 2 = true then
        let ij := (boolToFin2 (h 0), boolToFin2 (h 1))
        (1 - r1) * x ij + r1 * (eval x (margA ij.1) * eval x (margB ij.2))
      else 0 := by
  have hsum_mask (B : Finset (Fin 3)) :
      (∑ p : Fin 3 → Bool, ∑ q : Fin 3 → Bool,
        embedTwoLocus x p * embedTwoLocus x q *
          (if Geiringer.assemble B p q = h then (1 : ℝ) else 0)) =
      ∑ a : Fin 2 × Fin 2, ∑ b : Fin 2 × Fin 2,
        x a * x b * (if Geiringer.assemble B (liftTwoLocus a) (liftTwoLocus b) = h
          then (1 : ℝ) else 0) := by
    rw [sum_embedTwoLocus _ (fun p hp => by simp [embedTwoLocus, hp])]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_embedTwoLocus _ (fun q hq => by simp [embedTwoLocus, hq])]
    refine sum_congr rfl fun b _ => ?_
    simp [embedTwoLocus_lift]
  unfold Geiringer.recombination
  simp_rw [hsum_mask]
  by_cases hh2 : h 2 = true
  · rw [ite_eq_left hh2]
    let ij : Fin 2 × Fin 2 := (boolToFin2 (h 0), boolToFin2 (h 1))
    change _ = (1 - r1) * x ij + r1 * (eval x (margA ij.1) * eval x (margB ij.2))
    have hhlift : h = liftTwoLocus ij := by
      funext k
      fin_cases k
      · exact (fin2ToBool_boolToFin2 (h 0)).symm
      · exact (fin2ToBool_boolToFin2 (h 1)).symm
      · exact hh2
    conv_lhs => rw [hhlift]
    have hB_same (B : Finset (Fin 3)) (h0 : (0 : Fin 3) ∈ B) (h1 : (1 : Fin 3) ∈ B) :
        (∑ a : Fin 2 × Fin 2, ∑ b : Fin 2 × Fin 2,
          x a * x b * (if Geiringer.assemble B (liftTwoLocus a) (liftTwoLocus b) = liftTwoLocus ij
            then (1 : ℝ) else 0)) = x ij := by
      have hiff (a b : Fin 2 × Fin 2) :
          (Geiringer.assemble B (liftTwoLocus a) (liftTwoLocus b) = liftTwoLocus ij) ↔ a = ij := by
        constructor
        · intro heq
          have e0 : fin2ToBool a.1 = fin2ToBool ij.1 := by
            have := congrFun heq 0; simpa [Geiringer.assemble, liftTwoLocus, h0] using this
          have e1 : fin2ToBool a.2 = fin2ToBool ij.2 := by
            have := congrFun heq 1; simpa [Geiringer.assemble, liftTwoLocus, h1] using this
          exact Prod.ext
            (by simpa [boolToFin2_fin2ToBool] using congrArg boolToFin2 e0)
            (by simpa [boolToFin2_fin2ToBool] using congrArg boolToFin2 e1)
        · rintro rfl
          funext k
          fin_cases k
          · simp [Geiringer.assemble, h0]
          · simp [Geiringer.assemble, h1]
          · by_cases h2 : (2 : Fin 3) ∈ B
            · simp [Geiringer.assemble, h2]
            · simp [Geiringer.assemble, liftTwoLocus, h2]
      simp_rw [hiff]
      have ha (a : Fin 2 × Fin 2) :
          (∑ b : Fin 2 × Fin 2, x a * x b * (if a = ij then (1 : ℝ) else 0)) =
            if a = ij then x a else 0 := by
        by_cases hae : a = ij
        · simp [hae, ← mul_sum, hx]
        · simp [hae]
      simp_rw [ha]
      simp
    have hB_split (B : Finset (Fin 3)) (h0 : (0 : Fin 3) ∈ B) (h1 : (1 : Fin 3) ∉ B) :
        (∑ a : Fin 2 × Fin 2, ∑ b : Fin 2 × Fin 2,
          x a * x b * (if Geiringer.assemble B (liftTwoLocus a) (liftTwoLocus b) = liftTwoLocus ij
            then (1 : ℝ) else 0)) = eval x (margA ij.1) * eval x (margB ij.2) := by
      have hiff (a b : Fin 2 × Fin 2) :
          (Geiringer.assemble B (liftTwoLocus a) (liftTwoLocus b) = liftTwoLocus ij) ↔
            (a.1 = ij.1 ∧ b.2 = ij.2) := by
        constructor
        · intro heq
          have e0 : fin2ToBool a.1 = fin2ToBool ij.1 := by
            have := congrFun heq 0; simpa [Geiringer.assemble, liftTwoLocus, h0] using this
          have e1 : fin2ToBool b.2 = fin2ToBool ij.2 := by
            have := congrFun heq 1; simpa [Geiringer.assemble, liftTwoLocus, h1] using this
          exact ⟨by simpa [boolToFin2_fin2ToBool] using congrArg boolToFin2 e0,
            by simpa [boolToFin2_fin2ToBool] using congrArg boolToFin2 e1⟩
        · rintro ⟨e0, e1⟩
          funext k
          fin_cases k
          · simp [Geiringer.assemble, liftTwoLocus, h0, e0]
          · simp [Geiringer.assemble, liftTwoLocus, h1, e1]
          · by_cases h2 : (2 : Fin 3) ∈ B <;> simp [Geiringer.assemble, liftTwoLocus, h2]
      simp_rw [hiff]
      simp only [Fintype.sum_prod_type]
      have h1' : (∑ i1 : Fin 2, ∑ j1 : Fin 2, ∑ i2 : Fin 2, ∑ j2 : Fin 2,
          x (i1, j1) * x (i2, j2) * (if i1 = ij.1 ∧ j2 = ij.2 then (1 : ℝ) else 0)) =
          (∑ j1 : Fin 2, x (ij.1, j1)) * (∑ i2 : Fin 2, x (i2, ij.2)) := by
        have hr (i1 j1 i2 j2 : Fin 2) :
            x (i1, j1) * x (i2, j2) * (if i1 = ij.1 ∧ j2 = ij.2 then (1 : ℝ) else 0) =
              (if i1 = ij.1 then x (i1, j1) else 0) * (if j2 = ij.2 then x (i2, j2) else 0) := by
          by_cases hi1 : i1 = ij.1 <;> by_cases hj2 : j2 = ij.2 <;> simp [hi1, hj2]
        simp_rw [hr, ← mul_sum, ← sum_mul]
        have hleft : (∑ i1 : Fin 2, ∑ j1 : Fin 2, if i1 = ij.1 then x (i1, j1) else 0) =
            ∑ j1 : Fin 2, x (ij.1, j1) := by
          simp [sum_ite_irrel]
        have hright : (∑ i2 : Fin 2, ∑ j2 : Fin 2, if j2 = ij.2 then x (i2, j2) else 0) =
            ∑ i2 : Fin 2, x (i2, ij.2) := by
          simp
        rw [hleft, hright]
      rw [h1']
      simp [margA, margB]
    simp only [threeLocusSwitchMask, add_mul, sum_add_distrib, ite_mul, zero_mul,
      sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hB_same {0, 1, 2} (by decide) (by decide),
      hB_same {0, 1} (by decide) (by decide),
      hB_split {0} (by decide) (by decide),
      hB_split {0, 2} (by decide) (by decide)]
    ring
  · rw [ite_eq_right hh2]
    refine sum_eq_zero fun mask _ => ?_
    have hzero : ∀ a b : Fin 2 × Fin 2,
        Geiringer.assemble mask (liftTwoLocus a) (liftTwoLocus b) ≠ h := by
      intro a b heq
      have h2 := congrFun heq 2
      have : (true : Bool) = h 2 := by
        by_cases hm : (2 : Fin 3) ∈ mask <;> simpa [Geiringer.assemble, liftTwoLocus, hm] using h2
      exact hh2 this.symm
    simp [hzero]

/-- On the monomorphic locus-2 face, the three-locus generator with intensity `c` and switch
probabilities `(r1, r2)` agrees with the neutral two-locus generator at `rho = c * r1`. -/
theorem eval_embedTwoLocus_generator (c r1 r2 : ℝ) (piA piB : Fin 2 → ℝ) (i : Fin 2)
    {x : Fin 2 × Fin 2 → ℝ} (hx : ∑ g, x g = 1) (f : MvPolynomial (Fin 3 → Bool) ℝ) :
    eval (embedTwoLocus x) (multiLocusGenerator c (threeLocusSwitchMask r1 r2) f) =
      eval x (twoLocusGenerator 0 0 (c * r1) piA piB i 0 (pullbackTwoLocus f)) := by
  have hcov :
      eval (embedTwoLocus x)
        (∑ g : Fin 3 → Bool, ∑ h : Fin 3 → Bool,
          X g * (C (if g = h then (1 : ℝ) else 0) - X h) * pderiv g (pderiv h f)) =
      eval x
        (∑ a : Fin 2 × Fin 2, ∑ b : Fin 2 × Fin 2,
          X a * (C (if a = b then (1 : ℝ) else 0) - X b) *
            pderiv a (pderiv b (pullbackTwoLocus f))) := by
    simp only [map_sum, map_mul, map_sub, eval_X, eval_C]
    rw [sum_embedTwoLocus _ (fun g hg => by simp [embedTwoLocus, hg])]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_embedTwoLocus _ (fun h hh => by
      have hne : liftTwoLocus a ≠ h := fun heq => by
        have := congrFun heq 2; simp [liftTwoLocus, hh] at this
      simp [embedTwoLocus, hh, hne])]
    refine sum_congr rfl fun b _ => ?_
    by_cases hab : a = b
    · subst hab
      simp [embedTwoLocus_lift, eval_embedTwoLocus, pderiv_pullbackTwoLocus]
    · have hne : liftTwoLocus a ≠ liftTwoLocus b := fun h => hab (liftTwoLocus_injective h)
      simp [hab, hne, embedTwoLocus_lift, eval_embedTwoLocus, pderiv_pullbackTwoLocus]
  have hdrift :
      eval (embedTwoLocus x)
        (∑ g : Fin 3 → Bool, C c * (recombPoly (threeLocusSwitchMask r1 r2) g - X g) *
          pderiv g f) =
      eval x
        (∑ a : Fin 2 × Fin 2, neutralDrift 0 0 (c * r1) piA piB a *
          pderiv a (pullbackTwoLocus f)) := by
    simp only [map_sum, map_mul, map_sub, eval_C, eval_X, recombPoly_eval]
    rw [sum_embedTwoLocus _ (fun g hg => by
      rw [eval_embedTwoLocus_recomb r1 r2 hx g]
      simp [embedTwoLocus, hg])]
    refine sum_congr rfl fun a _ => ?_
    rw [eval_embedTwoLocus_recomb r1 r2 hx (liftTwoLocus a), embedTwoLocus_lift,
      eval_embedTwoLocus, pderiv_pullbackTwoLocus]
    have hcoeff :
        c * ((if liftTwoLocus a 2 = true then
          let ij := (boolToFin2 (liftTwoLocus a 0), boolToFin2 (liftTwoLocus a 1))
          (1 - r1) * x ij + r1 * (eval x (margA ij.1) * eval x (margB ij.2))
        else 0) - x a) =
        eval x (neutralDrift 0 0 (c * r1) piA piB a) := by
      simp only [liftTwoLocus, ↓reduceIte, boolToFin2_fin2ToBool, Prod.mk.eta,
        neutralDrift, map_add, map_mul, map_sub, eval_C, eval_X]
      ring
    rw [hcoeff]
  rw [multiLocusGenerator, twoLocusGenerator, neutralGenerator, map_add, map_add, map_add,
    map_mul, eval_C, zero_mul, add_zero, hcov, hdrift]

/-- Non-vacuous existence for the three-locus neutral recombining Wright–Fisher diffusion:
for every `0 ≤ c`, `0 ≤ r1`, arbitrary `r2`, and every two-locus initial point `x0`, the
embedded two-locus path law realizes `IsNeutralMultiLocusPolynomialLaw`, both exponential
marginal heterozygosity clock laws (`exp(-t)` and `exp(-2t)`) at all three loci, and the
strict one-generation mismatch against the literal finite-census factor. -/
theorem threeLocus_neutralMarginalHeterozygosity_pathLaw
    {c r1 : ℝ} (hc : 0 ≤ c) (hr1 : 0 ≤ r1) (r2 : ℝ) :
    ∃ K : ProbabilityTheory.Kernel (gameteSimplex 2 2) C(ℝ≥0, (Fin 3 → Bool) → ℝ),
      ∀ x0 : gameteSimplex 2 2,
        IsNeutralMultiLocusPolynomialLaw c (threeLocusSwitchMask r1 r2)
          (embedTwoLocus x0) (K x0) ∧
        ∀ (l : Fin 3) (t : ℝ≥0),
          (∫ w, multiLocusMarginalHeterozygosity l (w ((1 / 2 : ℝ≥0) * t)) ∂K x0) =
            Real.exp (-(t : ℝ)) * multiLocusMarginalHeterozygosity l (embedTwoLocus x0) ∧
          (∫ w, multiLocusMarginalHeterozygosity l (w t) ∂K x0) =
            Real.exp (-2 * (t : ℝ)) * multiLocusMarginalHeterozygosity l (embedTwoLocus x0) := by
  let pi : Fin 2 → ℝ := fun _ => 1 / 2
  have hpi0 : ∀ j : Fin 2, 0 ≤ pi j := fun _ => by norm_num [pi]
  have hpi1 : ∑ j : Fin 2, pi j = 1 := by simp [pi]
  obtain ⟨K2, hK2⟩ := twoLocus_fixedStart_pathLaw_kernel_exists le_rfl le_rfl
    (mul_nonneg hc hr1) hpi0 hpi0 hpi1 hpi1 0 0
  let emb : C(Fin 2 × Fin 2 → ℝ, (Fin 3 → Bool) → ℝ) :=
    ⟨embedTwoLocus, continuous_pi fun h => by
      unfold embedTwoLocus
      split_ifs
      · exact continuous_apply _
      · exact continuous_const⟩
  let embPath : C(ℝ≥0, Fin 2 × Fin 2 → ℝ) → C(ℝ≥0, (Fin 3 → Bool) → ℝ) :=
    fun w => emb.comp w
  have hembPath : Continuous embPath := ContinuousMap.continuous_postcomp emb
  refine ⟨K2.map embPath, fun x0 => ?_⟩
  have h2 := hK2 x0
  let P2 := K2 x0
  let : IsProbabilityMeasure P2 := h2.1
  have hlaw : IsNeutralMultiLocusPolynomialLaw c (threeLocusSwitchMask r1 r2)
      (embedTwoLocus x0) (P2.map embPath) := by
    have hstart : ∀ᵐ v ∂P2.map embPath, v 0 = embedTwoLocus x0 := by
      apply (ae_map_iff hembPath.measurable.aemeasurable
        (isClosed_eq (continuous_eval_const 0) continuous_const).measurableSet).2
      filter_upwards [h2.2.1] with w hw
      change embedTwoLocus (w 0) = embedTwoLocus x0
      rw [hw]
    have hmem : ∀ᵐ v ∂P2.map embPath, ∀ t : ℝ≥0, v t ∈ haplotypeSimplex (Fin 3) := by
      have hclosed : IsClosed (haplotypeSimplex (Fin 3)) := by
        have h1 : IsClosed {x : (Fin 3 → Bool) → ℝ | ∀ h, 0 ≤ x h} := by
          have he : {x : (Fin 3 → Bool) → ℝ | ∀ h, 0 ≤ x h} =
              ⋂ h : Fin 3 → Bool, (fun x : (Fin 3 → Bool) → ℝ => x h) ⁻¹' Ici 0 := by
            ext x; simp
          rw [he]
          exact isClosed_iInter fun h => isClosed_Ici.preimage (continuous_apply h)
        have h2' : IsClosed {x : (Fin 3 → Bool) → ℝ | ∑ h, x h = 1} :=
          isClosed_eq (continuous_finsetSum _ fun h _ => continuous_apply h) continuous_const
        exact h1.inter h2'
      have hmset : MeasurableSet {v : C(ℝ≥0, (Fin 3 → Bool) → ℝ) |
          ∀ t : ℝ≥0, v t ∈ haplotypeSimplex (Fin 3)} := by
        have he : {v : C(ℝ≥0, (Fin 3 → Bool) → ℝ) | ∀ t : ℝ≥0, v t ∈ haplotypeSimplex (Fin 3)} =
            ⋂ t : ℝ≥0, (fun v : C(ℝ≥0, (Fin 3 → Bool) → ℝ) => v t) ⁻¹'
              haplotypeSimplex (Fin 3) := by
          ext v; simp
        rw [he]
        exact (isClosed_iInter fun t : ℝ≥0 =>
          hclosed.preimage (continuous_eval_const t)).measurableSet
      apply (ae_map_iff hembPath.measurable.aemeasurable hmset).2
      filter_upwards [h2.2.2.1] with w hw
      exact fun t => embedTwoLocus_mem_simplex (hw t)
    refine ⟨(Measure.isProbabilityMeasure_map_iff hembPath.measurable.aemeasurable).mpr
      inferInstance, hstart, hmem, ?_⟩
    intro f s t hst k r hr h
    let D : C(ℝ≥0, (Fin 3 → Bool) → ℝ) → ℝ := fun v =>
      (eval (v t) f - eval (v s) f -
        ∫ u in (s : ℝ)..t, eval (v u.toNNReal)
          (multiLocusGenerator c (threeLocusSwitchMask r1 r2) f)) * h (fun j => v (r j))
    have hDc : Continuous D := by
      have hg : Continuous fun x : (Fin 3 → Bool) → ℝ =>
          eval x (multiLocusGenerator c (threeLocusSwitchMask r1 r2) f) :=
        MvPolynomial.continuous_eval _
      have hj : Continuous fun z : C(ℝ≥0, (Fin 3 → Bool) → ℝ) × ℝ =>
          eval (z.1 z.2.toNNReal) (multiLocusGenerator c (threeLocusSwitchMask r1 r2) f) :=
        hg.comp (continuous_eval.comp
          (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd)))
      exact ((((MvPolynomial.continuous_eval f).comp (continuous_eval_const t)).sub
        ((MvPolynomial.continuous_eval f).comp (continuous_eval_const s))).sub
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hj _ _)).mul
        (h.continuous.comp (continuous_pi fun j => continuous_eval_const (r j)))
    change (∫ v, D v ∂P2.map embPath) = 0
    rw [integral_map hembPath.measurable.aemeasurable hDc.aestronglyMeasurable]
    let proj : C((Fin k → Fin 2 × Fin 2 → ℝ), (Fin k → (Fin 3 → Bool) → ℝ)) :=
      ⟨fun v j => embedTwoLocus (v j),
        continuous_pi fun j => emb.continuous.comp (continuous_apply j)⟩
    have hm := h2.2.2.2 (pullbackTwoLocus f) s t hst k r hr (h.compContinuous proj)
    calc
      (∫ w, D (embPath w) ∂P2) =
          ∫ w, (eval (w t) (pullbackTwoLocus f) - eval (w s) (pullbackTwoLocus f) -
            ∫ u in (s : ℝ)..t, eval (w u.toNNReal)
              (twoLocusGenerator 0 0 (c * r1) pi pi 0 0 (pullbackTwoLocus f))) *
            (h.compContinuous proj) (fun j => w (r j)) ∂P2 := by
        apply integral_congr_ae
        filter_upwards [h2.2.2.1] with w hw
        have hint :
            (∫ u in (s : ℝ)..t, eval (embedTwoLocus (w u.toNNReal))
              (multiLocusGenerator c (threeLocusSwitchMask r1 r2) f)) =
            ∫ u in (s : ℝ)..t, eval (w u.toNNReal)
              (twoLocusGenerator 0 0 (c * r1) pi pi 0 0 (pullbackTwoLocus f)) :=
          intervalIntegral.integral_congr fun u _ =>
            eval_embedTwoLocus_generator c r1 r2 pi pi 0 (hw u.toNNReal).2 f
        change (eval (embedTwoLocus (w t)) f - eval (embedTwoLocus (w s)) f -
          ∫ u in (s : ℝ)..t, eval (embedTwoLocus (w u.toNNReal))
            (multiLocusGenerator c (threeLocusSwitchMask r1 r2) f)) *
          h (fun j => embedTwoLocus (w (r j))) = _
        rw [eval_embedTwoLocus, eval_embedTwoLocus, hint]
        rfl
      _ = 0 := hm
  have hmap : (K2.map embPath) x0 = P2.map embPath :=
    ProbabilityTheory.Kernel.map_apply K2 hembPath.measurable x0
  rw [hmap]
  exact ⟨hlaw, fun l t =>
    hlaw.integral_marginalHeterozygosity (threeLocusSwitchMask_sum r1 r2) l t⟩

end ThreeLocusSpecialization

end Rhone.Diffusion
