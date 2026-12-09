/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/

module
public import Rhone.Diffusion.Hitchhiking.TerminalDiversityFrequencyAverage
public import Rhone.Diffusion.TwoLocus.PathLawKernel
public import Mathlib.Probability.Kernel.Composition.MapComap
public import Mathlib.Topology.Order.ProjIcc

/-! # Constructed population-law founder and frequency diversity averages. -/
@[expose] public section
namespace Rhone.Diffusion
open MeasureTheory MvPolynomial Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology BoundedContinuousFunction

/-- Source: maynard_smith_haigh1974, “sec. 3, pp. 28–29”. -/
theorem twoLocus_successful_terminal_diversity_frequency_average_exists
    (p c sigma : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hc : 0 ≤ c) (hSigma : 1 ≤ sigma) :
    ∃ P : Fin 2 → ProbabilityTheory.Kernel ℝ C(ℝ≥0, Fin 2 × Fin 2 → ℝ),
      (∀ i : Fin 2, ProbabilityTheory.IsMarkovKernel (P i)) ∧
      (∀ q : ℝ, q ∈ Set.Icc p (1 - p) →
      let background : Fin 2 → ℝ := fun i =>
        if i = 0 then q / (1 - p) else (1 - q) / (1 - p)
      ∀ i : Fin 2,
      IsProbabilityMeasure (P i q) ∧
      (∀ᵐ w ∂P i q, w 0 = fun g : Fin 2 × Fin 2 =>
        ![![p, 0], ![(1 - p) * (1 - background i), (1 - p) * background i]] g.1 g.2) ∧
      (∀ᵐ w ∂P i q, ∀ t : ℝ≥0, w t ∈ gameteSimplex 2 2) ∧
      (∀ f : MvPolynomial (Fin 2 × Fin 2) ℝ,
        ∀ s t : ℝ≥0, s ≤ t →
        ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s) →
        ∀ h : (Fin k → Fin 2 × Fin 2 → ℝ) →ᵇ ℝ,
          (∫ w, (MvPolynomial.eval (w t) f - MvPolynomial.eval (w s) f -
            ∫ u in (s : ℝ)..t, MvPolynomial.eval (w u.toNNReal)
              (twoLocusGenerator 0 0 (c * sigma)
                (fun _ : Fin 2 => (1 / 2 : ℝ)) (fun _ : Fin 2 => (1 / 2 : ℝ))
                (0 : Fin 2) sigma f)) * h (fun j => w (r j)) ∂P i q) = 0)) ∧
      ∀ T : ℝ≥0,
      let gain : ℝ := 1 - ∫ t in (0 : ℝ)..1,
        Real.rpow (p * (1 - t) / (p + (1 - p) * t)) c
      let B : (Fin 2 × Fin 2 → ℝ) → ℝ := fun z => ∑ i : Fin 2, z (i, 1)
      let tau : C(ℝ≥0, Fin 2 × Fin 2 → ℝ) → ℝ≥0∞ := fun w =>
        wfFirstBoundaryTime (twoLocusFavoredHalfPath (0 : Fin 2) w) / (2 : ℝ≥0∞)
      let Q : Fin 2 → ℝ → Measure C(ℝ≥0, Fin 2 × Fin 2 → ℝ) := fun i q =>
        ProbabilityTheory.cond (P i q)
          ((twoLocusFavoredHalfPath (KB := 2) (0 : Fin 2)) ⁻¹' wfFirstOneBeforeZero)
      let Hterminal := fun w : C(ℝ≥0, Fin 2 × Fin 2 → ℝ) =>
        2 * B (w (tau w).toNNReal) * (1 - B (w (tau w).toNNReal))
      let average : ℝ → ℝ := fun q => (1 - q) * (∫ w, Hterminal w ∂Q 0 q) +
        q * (∫ w, Hterminal w ∂Q 1 q)
      let kappa := kimuraFixationFn (sigma / 2) p
      let L := 1 - p * Real.exp T / (1 - p + p * Real.exp T)
      let M := (T : ℝ) * Real.exp (2 * (9 * c + 5) * T) / sigma
      let lifetime := max (∫ z in (0 : ℝ)..1,
        (2 * kimuraFixationFn (sigma / 2) (min p z) *
          (1 - kimuraFixationFn (sigma / 2) (max p z))) /
        (z * (1 - z) * deriv (kimuraFixationFn (sigma / 2)) z)) 0 / 2
      let meanError := 2 * L + 4 * Real.sqrt M + 2 * (1 - kappa)
      let squareError := 4 * L + 8 * Real.sqrt M + 5 * (1 - kappa) +
        8 * M + 2 * L ^ 2 + (lifetime + (T : ℝ) / sigma) / (2 * kappa)
      StronglyMeasurable average ∧
        IntervalIntegrable average volume p (1 - p) ∧
        |(∫ q in p..(1 - p), average q) -
          gain * (2 - gain) * ((1 : ℝ) / 3 - 2 * p ^ 2 + (4 / 3 : ℝ) * p ^ 3)| ≤
            (1 - 2 * p) * (2 * meanError + 2 * squareError) ∧
        |(∫ q in p..(1 - p), average q) / (1 - 2 * p) -
          gain * (2 - gain) *
            (((1 : ℝ) / 3 - 2 * p ^ 2 + (4 / 3 : ℝ) * p ^ 3) / (1 - 2 * p))| ≤
              2 * meanError + 2 * squareError ∧
        |(∫ q in p..(1 - p), average q) - gain * (2 - gain) / 3| ≤
          (1 - 2 * p) * (2 * meanError + 2 * squareError) + 2 * p ^ 2 := by
  classical
  let G := Fin 2 × Fin 2
  let E := C(ℝ≥0,G → ℝ)
  have hpab : p ≤ 1-p := by linarith [hp.2]
  have hpm : 0 < 1-p := by linarith [hp.2]
  let clamp : ℝ → Icc p (1-p) := projIcc p (1-p) hpab
  let founder0 : ℝ → G → ℝ := fun q g =>
    ![![p,0],![1-p-(clamp q : ℝ),(clamp q : ℝ)]] g.1 g.2
  let founder1 : ℝ → G → ℝ := fun q g =>
    ![![p,0],![(clamp q : ℝ)-p,1-(clamp q : ℝ)]] g.1 g.2
  have hFounder0 (q : ℝ) : founder0 q ∈ gameteSimplex 2 2 := by
    constructor
    · intro g
      fin_cases g <;> simp [founder0] <;>
        linarith [hp.1,(clamp q).property.1,(clamp q).property.2]
    · simp [founder0,Fintype.sum_prod_type,Fin.sum_univ_two]
  have hFounder1 (q : ℝ) : founder1 q ∈ gameteSimplex 2 2 := by
    constructor
    · intro g
      fin_cases g <;> simp [founder1] <;>
        linarith [hp.1,(clamp q).property.1,(clamp q).property.2]
    · simp [founder1,Fintype.sum_prod_type,Fin.sum_univ_two]
  let phi0 : ℝ → gameteSimplex 2 2 := fun q => ⟨founder0 q,hFounder0 q⟩
  let phi1 : ℝ → gameteSimplex 2 2 := fun q => ⟨founder1 q,hFounder1 q⟩
  have hF0 : Continuous founder0 := by
    apply continuous_pi
    intro g
    fin_cases g <;> dsimp only [founder0] <;> fun_prop
  have hF1 : Continuous founder1 := by
    apply continuous_pi
    intro g
    fin_cases g <;> dsimp only [founder1] <;> fun_prop
  have hm0 : Measurable phi0 := hF0.measurable.subtype_mk
  have hm1 : Measurable phi1 := hF1.measurable.subtype_mk
  let phi : Fin 2 → ℝ → gameteSimplex 2 2 := fun i => if i=0 then phi0 else phi1
  have hm (i : Fin 2) : Measurable (phi i) := by
    dsimp only [phi]
    split_ifs
    · exact hm0
    · exact hm1
  obtain ⟨lawKernel,hLaw⟩ := twoLocus_fixedStart_pathLaw_kernel_exists
    (KA := 2) (KB := 2) (thetaA := 0) (thetaB := 0) (rho := c*sigma)
    (by norm_num) (by norm_num) (mul_nonneg hc (zero_lt_one.trans_le hSigma).le)
    (piA := fun _ : Fin 2 => (1/2:ℝ)) (piB := fun _ : Fin 2 => (1/2:ℝ))
    (by intro i; norm_num) (by intro j; norm_num)
    (by norm_num [Fin.sum_univ_two]) (by norm_num [Fin.sum_univ_two]) (0:Fin 2) sigma
  let P : Fin 2 → Kernel ℝ E := fun i => lawKernel.comap (phi i) (hm i)
  have hMarkov (i : Fin 2) : IsMarkovKernel (P i) := by
    refine ⟨fun q => ?_⟩
    change IsProbabilityMeasure (lawKernel (phi i q))
    exact (hLaw (phi i q)).1
  have hInitial (q : ℝ) (hq : q ∈ Icc p (1-p)) (i : Fin 2) :
      (phi i q : G → ℝ) = fun g =>
        ![![p,0],![(1-p)*(1-(if i=0 then q/(1-p) else (1-q)/(1-p))),
          (1-p)*(if i=0 then q/(1-p) else (1-q)/(1-p))]] g.1 g.2 := by
    have hu : (clamp q : ℝ) = q := by
      exact congrArg Subtype.val (projIcc_of_mem hpab hq)
    have h00 : (1-p)*(q/(1-p))=q := by field_simp
    have h01 : (1-p)*(1-q/(1-p))=1-p-q := by field_simp
    have h10 : (1-p)*(1-(1-q)/(1-p))=q-p := by field_simp; ring
    have h11 : (1-p)*((1-q)/(1-p))=1-q := by field_simp
    by_cases hi : i=0
    · simp only [phi,ite_eq_left hi,phi0,founder0,hu,h00,h01]
      rfl
    · simp only [phi,ite_eq_right hi,phi1,founder1,hu,h10,h11]
      rfl
  have hP :
    ∀ q : ℝ, q ∈ Set.Icc p (1 - p) →
          let background : Fin 2 → ℝ := fun i =>
            if i = 0 then q / (1 - p) else (1 - q) / (1 - p)
          ∀ i : Fin 2,
          IsProbabilityMeasure (P i q) ∧
          (∀ᵐ w ∂P i q, w 0 = fun g : Fin 2 × Fin 2 =>
            ![![p, 0], ![(1 - p) * (1 - background i), (1 - p) * background i]] g.1 g.2) ∧
          (∀ᵐ w ∂P i q, ∀ t : ℝ≥0, w t ∈ gameteSimplex 2 2) ∧
          (∀ f : MvPolynomial (Fin 2 × Fin 2) ℝ,
            ∀ s t : ℝ≥0, s ≤ t →
            ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s) →
            ∀ h : (Fin k → Fin 2 × Fin 2 → ℝ) →ᵇ ℝ,
              (∫ w, (MvPolynomial.eval (w t) f - MvPolynomial.eval (w s) f -
                ∫ u in (s : ℝ)..t, MvPolynomial.eval (w u.toNNReal)
                  (twoLocusGenerator 0 0 (c * sigma)
                    (fun _ : Fin 2 => (1 / 2 : ℝ)) (fun _ : Fin 2 => (1 / 2 : ℝ))
                    (0 : Fin 2) sigma f)) * h (fun j => w (r j)) ∂P i q) = 0)
 := by
    intro q hq
    dsimp only
    intro i
    have h := hLaw (phi i q)
    refine ⟨h.1,?_,h.2.2.1,h.2.2.2⟩
    filter_upwards [h.2.1] with w hw
    exact hw.trans (hInitial q hq i)
  refine ⟨P,hMarkov,hP,?_⟩
  intro T
  exact twoLocus_successful_terminal_diversity_frequency_average_error_le
    p c sigma hp hc hSigma P hP T

end Rhone.Diffusion
