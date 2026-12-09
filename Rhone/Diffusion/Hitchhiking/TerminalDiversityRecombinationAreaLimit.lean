/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/

module

public import Rhone.Diffusion.Hitchhiking.TerminalDiversityRecombinationArea
public import Rhone.Diffusion.WrightFisher.Selection.StrongSelectionAbsorptionMean
public import Rhone.Diffusion.WrightFisher.Selection.MutationPathLimit

/-! # Strong-selection limits of actual finite-range diversity-loss areas. -/

@[expose] public section
namespace Rhone.Diffusion
open MeasureTheory ProbabilityTheory Set Filter Topology MvPolynomial
open scoped NNReal BoundedContinuousFunction ENNReal

theorem wrightFisher_green_halfClock_lifetime_tendsto_zero
    (p : ℝ) (hp : p ∈ Set.Ioc (0 : ℝ) 1) :
    Filter.Tendsto (fun sigma : ℝ => max (∫ z in (0 : ℝ)..1,
      (2 * kimuraFixationFn (sigma / 2) (min p z) *
        (1 - kimuraFixationFn (sigma / 2) (max p z))) /
        (z * (1 - z) * deriv (kimuraFixationFn (sigma / 2)) z)) 0 / 2)
      Filter.atTop (nhds (0 : ℝ)) := by
  classical
  choose law hLaw using fun s : ℝ => wrightFisherSelectionMutationDiffusionLaw_exists s
    (theta1 := 0) (theta2 := 0) (by norm_num) (by norm_num) ⟨hp.1.le, hp.2⟩
  have hMean := (wrightFisher_firstBoundaryTime_mean_tendsto_zero_of_strong_selection
    p hp law (fun s _ => hLaw s)).2
  have hGreen (s : ℝ) :
      (∫ w, (wfFirstBoundaryTime w).toReal ∂law s) =
        max (∫ z in (0:ℝ)..1,
          (2*kimuraFixationFn s (min p z)*(1-kimuraFixationFn s (max p z))) /
            (z*(1-z)*deriv (kimuraFixationFn s) z)) 0 := by
    have hFinite : (∫⁻ w, wfFirstBoundaryTime w ∂law s) ≠ ⊤ := by
      rw [(hLaw s).lintegral_firstBoundaryTime_eq_green]
      exact ENNReal.ofReal_ne_top
    rw [integral_toReal measurable_wfFirstBoundaryTime.aemeasurable
      (ae_lt_top measurable_wfFirstBoundaryTime hFinite),
      (hLaw s).lintegral_firstBoundaryTime_eq_green, ENNReal.toReal_ofReal']
  have hScale : Tendsto (fun sigma : ℝ => sigma/2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  have h := (hMean.comp hScale).div_const 2
  simpa only [hGreen, Function.comp_apply, zero_div] using h

theorem twoLocus_successful_terminal_diversity_recombination_area_tendsto
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) (1 / 2))
    :
    ∃ P : ℝ → Fin 2 → ProbabilityTheory.Kernel (ℝ × ℝ) C(ℝ≥0, Fin 2 × Fin 2 → ℝ),
      (∀ sigma : ℝ, ∀ i : Fin 2, ProbabilityTheory.IsMarkovKernel (P sigma i)) ∧
      (∀ sigma : ℝ, 1 ≤ sigma → ∀ c : ℝ, 0 ≤ c → ∀ q : ℝ, q ∈ Set.Icc p (1 - p) →
      let background : Fin 2 → ℝ := fun i =>
        if i = 0 then q / (1 - p) else (1 - q) / (1 - p)
      ∀ i : Fin 2,
      IsProbabilityMeasure (P sigma i (c, q)) ∧
      (∀ᵐ w ∂P sigma i (c, q), w 0 = fun g : Fin 2 × Fin 2 =>
        ![![p, 0], ![(1 - p) * (1 - background i), (1 - p) * background i]] g.1 g.2) ∧
      (∀ᵐ w ∂P sigma i (c, q), ∀ t : ℝ≥0, w t ∈ gameteSimplex 2 2) ∧
      (∀ f : MvPolynomial (Fin 2 × Fin 2) ℝ,
        ∀ s t : ℝ≥0, s ≤ t →
        ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s) →
        ∀ h : (Fin k → Fin 2 × Fin 2 → ℝ) →ᵇ ℝ,
          (∫ w, (MvPolynomial.eval (w t) f - MvPolynomial.eval (w s) f -
            ∫ u in (s : ℝ)..t, MvPolynomial.eval (w u.toNNReal)
              (twoLocusGenerator 0 0 (c * sigma)
                (fun _ : Fin 2 => (1 / 2 : ℝ)) (fun _ : Fin 2 => (1 / 2 : ℝ))
                (0 : Fin 2) sigma f)) * h (fun j => w (r j)) ∂P sigma i (c, q)) = 0)) ∧
      let I : ℝ → ℝ := fun c => ∫ t in (0 : ℝ)..1,
        Real.rpow (p * (1 - t) / (p + (1 - p) * t)) c
      let D : ℝ := (1 : ℝ) / 3 - 2 * p ^ 2 + (4 / 3 : ℝ) * p ^ 3
      let B : (Fin 2 × Fin 2 → ℝ) → ℝ := fun z => ∑ i : Fin 2, z (i, 1)
      let tau : C(ℝ≥0, Fin 2 × Fin 2 → ℝ) → ℝ≥0∞ := fun w =>
        wfFirstBoundaryTime (twoLocusFavoredHalfPath (0 : Fin 2) w) / (2 : ℝ≥0∞)
      let Q : ℝ → Fin 2 → ℝ → ℝ → Measure C(ℝ≥0, Fin 2 × Fin 2 → ℝ) :=
        fun sigma i c q => ProbabilityTheory.cond (P sigma i (c, q))
          ((twoLocusFavoredHalfPath (KB := 2) (0 : Fin 2)) ⁻¹' wfFirstOneBeforeZero)
      let Hterminal := fun w : C(ℝ≥0, Fin 2 × Fin 2 → ℝ) =>
        2 * B (w (tau w).toNNReal) * (1 - B (w (tau w).toNNReal))
      let average : ℝ → ℝ → ℝ → ℝ := fun sigma c q =>
        (1 - q) * (∫ w, Hterminal w ∂Q sigma 0 c q) +
          q * (∫ w, Hterminal w ∂Q sigma 1 c q)
      let loss : ℝ → ℝ → ℝ := fun sigma c =>
        D - ∫ q in p..(1 - p), average sigma c q
      ∀ C : ℝ, 0 ≤ C →
        (∀ sigma : ℝ, 1 ≤ sigma →
          StronglyMeasurable (loss sigma) ∧ IntervalIntegrable (loss sigma) volume 0 C) ∧
        Filter.Tendsto (fun sigma : ℝ => ∫ c in (0 : ℝ)..C, loss sigma c)
          Filter.atTop (nhds (D * (∫ c in (0 : ℝ)..C, (I c) ^ 2))) := by
  classical
  choose P hF using fun sigma : ℝ =>
    twoLocus_successful_terminal_diversity_recombination_area_exists
      p (max sigma 1) hp (le_max_right sigma 1)
  refine ⟨P, (fun sigma i => (hF sigma).1 i), ?_, ?_⟩
  · intro sigma hs
    simpa only [max_eq_left hs] using (hF sigma).2.1
  · intro I D B tau Q Hterminal average loss C hC
    let kappa : ℝ → ℝ := fun sigma => kimuraFixationFn (sigma/2) p
    let tail : ℝ → ℝ := fun T => 1-p*Real.exp T/(1-p+p*Real.exp T)
    let fluid : ℝ → ℝ → ℝ := fun sigma T =>
      T*Real.exp (2*(9*C+5)*T)/sigma
    let lifetime : ℝ → ℝ := fun sigma =>
      max (∫ z in (0:ℝ)..1,
        (2*kimuraFixationFn (sigma/2) (min p z)*
          (1-kimuraFixationFn (sigma/2) (max p z))) /
          (z*(1-z)*deriv (kimuraFixationFn (sigma/2)) z)) 0 / 2
    let err : ℝ → ℝ → ℝ := fun sigma T =>
      2*(2*tail T+4*Real.sqrt (fluid sigma T)+2*(1-kappa sigma)) +
      2*(4*tail T+8*Real.sqrt (fluid sigma T)+5*(1-kappa sigma)+8*fluid sigma T+
        2*(tail T)^2+(lifetime sigma+T/sigma)/(2*kappa sigma))
    have hBound (sigma : ℝ) (hs : 1 ≤ sigma) (T : ℝ≥0) :
        |(∫ c in (0:ℝ)..C, loss sigma c)-D*(∫ c in (0:ℝ)..C, (I c)^2)| ≤
          C*(1-2*p)*err sigma T := by
      have h := ((hF sigma).2.2 T C hC).2.2
      simpa only [max_eq_left hs] using h
    constructor
    · intro sigma hs
      exact ⟨((hF sigma).2.2 0 C hC).1, ((hF sigma).2.2 0 C hC).2.1⟩
    have hConst (a : ℝ) : Tendsto (fun _ : ℝ => a) atTop (𝓝 a) := tendsto_const_nhds
    have hLife : Tendsto lifetime atTop (𝓝 (0:ℝ)) :=
      wrightFisher_green_halfClock_lifetime_tendsto_zero p ⟨hp.1, by linarith [hp.2]⟩
    have hKappa : Tendsto (fun sigma : ℝ => kimuraFixationFn (sigma / 2) p)
        atTop (𝓝 (1 : ℝ)) := by
      have heP : Tendsto (fun sigma : ℝ => Real.exp (-(sigma * p))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const hp.1)
      have hh := (show Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) from
        tendsto_const_nhds).sub heP
      have hd := (show Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) from
        tendsto_const_nhds).sub Real.tendsto_exp_neg_atTop_nhds_zero
      have hr := hh.div hd (by norm_num : (1 : ℝ) - 0 ≠ 0)
      have hr' : Tendsto (fun sigma : ℝ =>
          (1 - Real.exp (-(sigma * p))) / (1 - Real.exp (-sigma))) atTop (𝓝 1) := by
        simpa only [Pi.div_def, sub_zero, div_self (show (1 : ℝ) ≠ 0 by norm_num)] using hr
      apply hr'.congr'
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with sigma hs
      rw [kimuraFixationFn_of_ne
        (div_ne_zero (ne_of_gt (zero_lt_one.trans_le hs)) (by norm_num))]
      dsimp only [kimuraFixation]
      congr 1 <;> ring_nf
    have hKap : Tendsto kappa atTop (𝓝 (1:ℝ)) := hKappa
    have hErrorLimit (T : ℝ) :
        Tendsto (fun sigma : ℝ => C*(1-2*p)*err sigma T) atTop
          (𝓝 (C*(1-2*p)*(12*tail T+4*(tail T)^2))) := by
      have hm : Tendsto (fun sigma : ℝ => fluid sigma T) atTop (𝓝 (0:ℝ)) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have hsqrt := (Real.continuous_sqrt.tendsto (0:ℝ)).comp hm
      simp only [Real.sqrt_zero] at hsqrt
      have ht : Tendsto (fun sigma : ℝ => T/sigma) atTop (𝓝 (0:ℝ)) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have hLifetime := (hLife.add ht).div (hKap.const_mul 2) (by norm_num)
      simp only [zero_add, mul_one, zero_div] at hLifetime
      have hMean := ((hConst (2*tail T)).add (hsqrt.const_mul 4)).add
        (((hConst 1).sub hKap).const_mul 2)
      simp only [mul_zero, sub_self, add_zero] at hMean
      have hSquare := (((((hConst (4*tail T)).add (hsqrt.const_mul 8)).add
        (((hConst 1).sub hKap).const_mul 5)).add (hm.const_mul 8)).add_const
          (2*(tail T)^2)).add hLifetime
      simp only [mul_zero, sub_self, add_zero] at hSquare
      have he := (hMean.const_mul 2).add (hSquare.const_mul 2)
      have hAlgebra : 2*(2*tail T)+2*(4*tail T+2*(tail T)^2) =
          12*tail T+4*(tail T)^2 := by ring
      rw [hAlgebra] at he
      exact he.const_mul (C*(1-2*p))
    have hTail : Tendsto tail atTop (𝓝 (0:ℝ)) := by
      have hDen : Tendsto (fun T : ℝ => 1-p+p*Real.exp T) atTop atTop :=
        tendsto_atTop_add_const_left atTop (1-p)
          (Filter.Tendsto.const_mul_atTop hp.1 Real.tendsto_exp_atTop)
      have hEq (T : ℝ) : tail T = (1-p)/(1-p+p*Real.exp T) := by
        have hd : 1-p+p*Real.exp T ≠ 0 :=
          (add_pos (by linarith [hp.2]) (mul_pos hp.1 (Real.exp_pos T))).ne'
        dsimp only [tail]
        field_simp
        ring
      change Tendsto (fun T => tail T) atTop (𝓝 (0:ℝ))
      simpa only [hEq] using (hConst (1-p)).div_atTop hDen
    let envelope : ℝ → ℝ := fun T => C*(1-2*p)*(12*tail T+4*(tail T)^2)
    have hEnvelope : Tendsto envelope atTop (𝓝 (0:ℝ)) := by
      have h := ((hTail.const_mul 12).add ((hTail.pow 2).const_mul 4)).const_mul (C*(1-2*p))
      simpa only [zero_pow (by norm_num : (2:ℕ) ≠ 0), mul_zero, add_zero] using h
    apply Metric.tendsto_nhds.mpr
    intro epsilon hepsilon
    obtain ⟨T, hT0, hT⟩ := ((eventually_ge_atTop (0:ℝ)).and
      (Metric.tendsto_nhds.mp hEnvelope epsilon hepsilon)).exists
    have hSmall : envelope T < epsilon := by
      have hAbs : |envelope T| < epsilon := by simpa only [Real.dist_eq, sub_zero] using hT
      exact (le_abs_self _).trans_lt hAbs
    filter_upwards [eventually_ge_atTop (1:ℝ),
      (hErrorLimit T).eventually (gt_mem_nhds hSmall)] with sigma hs herr
    rw [Real.dist_eq]
    exact (hBound sigma hs (⟨T,hT0⟩ : ℝ≥0)).trans_lt herr

end Rhone.Diffusion
