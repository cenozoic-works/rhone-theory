/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/

module

public import Rhone.Diffusion.Hitchhiking.TerminalDiversityFrequencyAverageExists
public import Rhone.Diffusion.TwoLocus.RecombinationPathLawKernel
public import Rhone.Diffusion.Hitchhiking.MaynardSmithHaighDiversityLossArea
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Actual stochastic diversity-loss area on finite recombination ranges. -/

@[expose] public section
namespace Rhone.Diffusion
open MeasureTheory ProbabilityTheory Set Filter Topology MvPolynomial
open scoped NNReal BoundedContinuousFunction ENNReal

theorem twoLocus_successful_terminal_diversity_recombination_area_exists
    (p sigma : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hSigma : 1 ≤ sigma) :
    ∃ P : Fin 2 → ProbabilityTheory.Kernel (ℝ × ℝ) C(ℝ≥0, Fin 2 × Fin 2 → ℝ),
      (∀ i : Fin 2, ProbabilityTheory.IsMarkovKernel (P i)) ∧
      (∀ c : ℝ, 0 ≤ c → ∀ q : ℝ, q ∈ Set.Icc p (1 - p) →
      let background : Fin 2 → ℝ := fun i =>
        if i = 0 then q / (1 - p) else (1 - q) / (1 - p)
      ∀ i : Fin 2,
      IsProbabilityMeasure (P i (c, q)) ∧
      (∀ᵐ w ∂P i (c, q), w 0 = fun g : Fin 2 × Fin 2 =>
        ![![p, 0], ![(1 - p) * (1 - background i), (1 - p) * background i]] g.1 g.2) ∧
      (∀ᵐ w ∂P i (c, q), ∀ t : ℝ≥0, w t ∈ gameteSimplex 2 2) ∧
      (∀ f : MvPolynomial (Fin 2 × Fin 2) ℝ,
        ∀ s t : ℝ≥0, s ≤ t →
        ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s) →
        ∀ h : (Fin k → Fin 2 × Fin 2 → ℝ) →ᵇ ℝ,
          (∫ w, (MvPolynomial.eval (w t) f - MvPolynomial.eval (w s) f -
            ∫ u in (s : ℝ)..t, MvPolynomial.eval (w u.toNNReal)
              (twoLocusGenerator 0 0 (c * sigma)
                (fun _ : Fin 2 => (1 / 2 : ℝ)) (fun _ : Fin 2 => (1 / 2 : ℝ))
                (0 : Fin 2) sigma f)) * h (fun j => w (r j)) ∂P i (c, q)) = 0)) ∧
      ∀ T : ℝ≥0, ∀ C : ℝ, 0 ≤ C →
      let I : ℝ → ℝ := fun c => ∫ t in (0 : ℝ)..1,
        Real.rpow (p * (1 - t) / (p + (1 - p) * t)) c
      let D : ℝ := (1 : ℝ) / 3 - 2 * p ^ 2 + (4 / 3 : ℝ) * p ^ 3
      let B : (Fin 2 × Fin 2 → ℝ) → ℝ := fun z => ∑ i : Fin 2, z (i, 1)
      let tau : C(ℝ≥0, Fin 2 × Fin 2 → ℝ) → ℝ≥0∞ := fun w =>
        wfFirstBoundaryTime (twoLocusFavoredHalfPath (0 : Fin 2) w) / (2 : ℝ≥0∞)
      let Q : Fin 2 → ℝ → ℝ → Measure C(ℝ≥0, Fin 2 × Fin 2 → ℝ) := fun i c q =>
        ProbabilityTheory.cond (P i (c, q))
          ((twoLocusFavoredHalfPath (KB := 2) (0 : Fin 2)) ⁻¹' wfFirstOneBeforeZero)
      let Hterminal := fun w : C(ℝ≥0, Fin 2 × Fin 2 → ℝ) =>
        2 * B (w (tau w).toNNReal) * (1 - B (w (tau w).toNNReal))
      let average : ℝ → ℝ → ℝ := fun c q =>
        (1 - q) * (∫ w, Hterminal w ∂Q 0 c q) + q * (∫ w, Hterminal w ∂Q 1 c q)
      let loss : ℝ → ℝ := fun c => D - ∫ q in p..(1 - p), average c q
      let kappa := kimuraFixationFn (sigma / 2) p
      let L := 1 - p * Real.exp T / (1 - p + p * Real.exp T)
      let M := (T : ℝ) * Real.exp (2 * (9 * C + 5) * T) / sigma
      let lifetime := max (∫ z in (0 : ℝ)..1,
        (2 * kimuraFixationFn (sigma / 2) (min p z) *
          (1 - kimuraFixationFn (sigma / 2) (max p z))) /
        (z * (1 - z) * deriv (kimuraFixationFn (sigma / 2)) z)) 0 / 2
      let meanError := 2 * L + 4 * Real.sqrt M + 2 * (1 - kappa)
      let squareError := 4 * L + 8 * Real.sqrt M + 5 * (1 - kappa) +
        8 * M + 2 * L ^ 2 + (lifetime + (T : ℝ) / sigma) / (2 * kappa)
      StronglyMeasurable loss ∧
        IntervalIntegrable loss volume 0 C ∧
        |(∫ c in (0 : ℝ)..C, loss c) - D * (∫ c in (0 : ℝ)..C, (I c) ^ 2)| ≤
          C * (1 - 2 * p) * (2 * meanError + 2 * squareError) := by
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
  obtain ⟨lawKernel, hLaw⟩ := twoLocus_recombination_pathLaw_kernel_exists
    (KA := 2) (KB := 2) (thetaA := 0) (thetaB := 0)
    (by norm_num) (by norm_num)
    (piA := fun _ : Fin 2 => (1/2:ℝ)) (piB := fun _ : Fin 2 => (1/2:ℝ))
    (by intro i; norm_num) (by intro j; norm_num)
    (by norm_num [Fin.sum_univ_two]) (by norm_num [Fin.sum_univ_two]) (0:Fin 2) sigma
  let P : Fin 2 → Kernel (ℝ × ℝ) E := fun i => lawKernel.comap
    (fun a => ((a.1 * sigma).toNNReal, phi i a.2))
    (((measurable_fst.mul_const sigma).real_toNNReal).prodMk ((hm i).comp measurable_snd))
  have hMarkov (i : Fin 2) : IsMarkovKernel (P i) := by
    refine ⟨fun a => ?_⟩
    change IsProbabilityMeasure (lawKernel ((a.1 * sigma).toNNReal, phi i a.2))
    exact (hLaw (a.1 * sigma).toNNReal (phi i a.2)).1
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
  have hP : ∀ c : ℝ, 0 ≤ c → ∀ q : ℝ, q ∈ Set.Icc p (1-p) →
      let background : Fin 2 → ℝ := fun i =>
        if i = 0 then q/(1-p) else (1-q)/(1-p)
      ∀ i : Fin 2,
        IsProbabilityMeasure (P i (c,q)) ∧
        (∀ᵐ w ∂P i (c,q), w 0 = fun g : Fin 2 × Fin 2 =>
          ![![p,0],![(1-p)*(1-background i),(1-p)*background i]] g.1 g.2) ∧
        (∀ᵐ w ∂P i (c,q), ∀ t : ℝ≥0, w t ∈ gameteSimplex 2 2) ∧
        (∀ f : MvPolynomial (Fin 2 × Fin 2) ℝ,
          ∀ s t : ℝ≥0, s ≤ t →
          ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s) →
          ∀ h : (Fin k → Fin 2 × Fin 2 → ℝ) →ᵇ ℝ,
            (∫ w, (eval (w t) f - eval (w s) f -
              ∫ u in (s : ℝ)..t, eval (w u.toNNReal)
                (twoLocusGenerator 0 0 (c*sigma)
                  (fun _ : Fin 2 => (1/2:ℝ)) (fun _ : Fin 2 => (1/2:ℝ)) (0:Fin 2) sigma f)) *
                h (fun j => w (r j)) ∂P i (c,q)) = 0) := by
    intro c hc q hq
    dsimp only
    intro i
    have h := hLaw (c*sigma).toNNReal (phi i q)
    have hRate : ((c*sigma).toNNReal : ℝ) = c*sigma :=
      Real.coe_toNNReal _ (mul_nonneg hc (by linarith))
    refine ⟨h.1, ?_, h.2.2.1, ?_⟩
    · filter_upwards [h.2.1] with w hw
      exact hw.trans (hInitial q hq i)
    · simpa only [P, Kernel.comap_apply, hRate] using h.2.2.2
  refine ⟨P, hMarkov, hP, ?_⟩
  intro T C hC I D B tau Q Hterminal average loss kappa L M lifetime meanError squareError
  let fluid : ℝ → ℝ := fun c => (T:ℝ)*Real.exp (2*(9*c+5)*T)/sigma
  let err : ℝ → ℝ := fun c =>
    2*(2*L+4*Real.sqrt (fluid c)+2*(1-kappa)) +
    2*(4*L+8*Real.sqrt (fluid c)+5*(1-kappa)+8*fluid c+2*L^2+
      (lifetime+(T:ℝ)/sigma)/(2*kappa))
  change StronglyMeasurable loss ∧ IntervalIntegrable loss volume 0 C ∧
    |(∫ c in (0:ℝ)..C, loss c)-D*(∫ c in (0:ℝ)..C, (I c)^2)| ≤ C*(1-2*p)*err C
  have hHalf : Measurable (twoLocusFavoredHalfPath (KA := 2) (KB := 2) (0 : Fin 2)) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    change Measurable (fun w : C(ℝ≥0,Fin 2 × Fin 2 → ℝ) =>
      MvPolynomial.eval (w ((1/2:ℝ≥0)*t)) (margA (KB := 2) (0:Fin 2)))
    exact (MvPolynomial.continuous_eval _).measurable.comp (ContinuousMap.measurable_eval _)
  have hTau : Measurable tau := (measurable_wfFirstBoundaryTime.comp hHalf).div_const 2
  have hBm : Measurable B := by dsimp only [B]; fun_prop
  have hEval : Measurable (fun w : C(ℝ≥0,Fin 2 × Fin 2 → ℝ) => w (tau w).toNNReal) :=
    continuous_eval.measurable.comp (measurable_id.prodMk hTau.ennreal_toNNReal)
  have hH : StronglyMeasurable Hterminal := by
    dsimp only [Hterminal]
    exact ((hBm.comp hEval).const_mul 2 |>.mul
      (measurable_const.sub (hBm.comp hEval))).stronglyMeasurable
  let F : Set C(ℝ≥0,Fin 2 × Fin 2 → ℝ) :=
    (twoLocusFavoredHalfPath (KA := 2) (KB := 2) (0:Fin 2)) ⁻¹' wfFirstOneBeforeZero
  have hF : MeasurableSet F := measurableSet_wfFirstOneBeforeZero.preimage hHalf
  have hConditional (i : Fin 2) : StronglyMeasurable
      (fun a : ℝ × ℝ => ∫ w, Hterminal w ∂Q i a.1 a.2) := by
    have hRestricted : StronglyMeasurable
        (fun a : ℝ × ℝ => ∫ w, Hterminal w ∂(P i).restrict hF a) :=
      hH.integral_kernel
    have hMass := ((P i).measurable_coe hF).inv.ennreal_toReal.stronglyMeasurable
    have hProduct := hMass.mul hRestricted
    convert hProduct using 1
    funext a
    dsimp only [Q]
    rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul]
    rfl
  have hAverage : StronglyMeasurable (fun a : ℝ × ℝ => average a.1 a.2) :=
    ((stronglyMeasurable_const.sub measurable_snd.stronglyMeasurable).mul
      (hConditional 0)).add (measurable_snd.stronglyMeasurable.mul (hConditional 1))
  have hMean : StronglyMeasurable
      (fun c : ℝ => ∫ q in p..(1-p), average c q) := by
    simpa only [intervalIntegral.integral_of_le hpab] using
      (hAverage.integral_prod_right' (ν := volume.restrict (Ioc p (1-p))))
  have hLoss : StronglyMeasurable loss := stronglyMeasurable_const.sub hMean
  let slice (c : ℝ) : Fin 2 → Kernel ℝ E := fun i =>
    (P i).comap (fun q => (c,q)) (measurable_const.prodMk measurable_id)
  have hPoint (c : ℝ) (hc : 0 ≤ c) :
      |loss c-D*(I c)^2| ≤ (1-2*p)*err c := by
    have hBound := twoLocus_successful_terminal_diversity_frequency_average_error_le
      p c sigma hp hc hSigma (slice c) (by intro q hq; exact hP c hc q hq) T
    have hError := hBound.2.2.1
    change |(∫ q in p..(1-p), average c q)-(1-I c)*(2-(1-I c))*D| ≤
      (1-2*p)*err c at hError
    have hEq : loss c-D*(I c)^2 =
        -((∫ q in p..(1-p), average c q)-(1-I c)*(2-(1-I c))*D) := by
      dsimp only [loss]
      ring
    rw [hEq, abs_neg]
    exact hError
  have hFluid (c : ℝ) (hc : c ≤ C) : fluid c ≤ fluid C := by
    apply div_le_div_of_nonneg_right _ (by linarith)
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) T.property
    nlinarith [T.property]
  have hErr (c : ℝ) (hc : c ≤ C) : err c ≤ err C := by
    have hm := hFluid c hc
    have hs := Real.sqrt_le_sqrt hm
    dsimp only [err]
    nlinarith
  have hEnvelope (c : ℝ) (hc : c ∈ Icc (0:ℝ) C) :
      |loss c-D*(I c)^2| ≤ (1-2*p)*err C :=
    (hPoint c hc.1).trans
      (mul_le_mul_of_nonneg_left (hErr c hc.2) (by linarith [hp.2]))
  have hI : IntervalIntegrable (fun c : ℝ => (I c)^2) volume 0 C := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hC).mpr
    exact (maynardSmithHaigh_diversity_loss_area_rare_founder.1 p hp).mono_set
      (fun c hc => hc.1)
  have hProfile : IntervalIntegrable (fun c : ℝ => D*(I c)^2) volume 0 C := hI.const_mul D
  have hDifference : IntervalIntegrable (fun c => loss c-D*(I c)^2) volume 0 C := by
    apply (intervalIntegrable_const (c := (1-2*p)*err C)).mono_fun'
      (hLoss.aestronglyMeasurable.sub hProfile.aestronglyMeasurable_restrict_uIoc)
    rw [uIoc_of_le hC]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with c hc
    rw [Real.norm_eq_abs]
    exact hEnvelope c ⟨hc.1.le, hc.2⟩
  have hLossInt : IntervalIntegrable loss volume 0 C := by
    simpa only [sub_add_cancel] using hDifference.add hProfile
  refine ⟨hLoss, hLossInt, ?_⟩
  have hArea := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0:ℝ)) (b := C) (C := (1-2*p)*err C)
    (f := fun c => loss c-D*(I c)^2) (fun c hc => ?_)
  · rw [intervalIntegral.integral_sub hLossInt hProfile,
      intervalIntegral.integral_const_mul, Real.norm_eq_abs, sub_zero, abs_of_nonneg hC] at hArea
    exact hArea.trans_eq
      ((mul_comm ((1-2*p)*err C) C).trans (mul_assoc C (1-2*p) (err C)).symm)
  · rw [Real.norm_eq_abs]
    rw [uIoc_of_le hC] at hc
    exact hEnvelope c ⟨hc.1.le, hc.2⟩

end Rhone.Diffusion
