/-
Provenance:
  source: https://github.com/abenenson/fisher-information
  commit: 8de630ab33b11f292f224cf5f58d5081f52812d5
  path: FisherInformation/KLIntegral.lean, FisherInformation/KLDivBridge.lean
  license: Apache-2.0
  authors: Adam Benenson
  bib: benenson_fisher_8de630ab33b1
  declarations: Rhone.Probability.Fisher.klDiv_withDensity_ne_top_of_integrable_log <-
    FisherInformation.klIntegralReal_eq_toReal_klDiv_withDensity_of_integral_eq;
    Rhone.Probability.Fisher.klIntegralRegularAt_differentiable <-
    FisherInformation.fisherKLIntegral_eq_fisherScoreIntegral;
    Rhone.Probability.Fisher.fisherScoreIntegral_comp_le <-
    FisherInformation.fisherKLIntegral_eq_fisherScoreIntegral
  changes: Adapt density/Radon-Nikodym and dominated-differentiation arguments from the named proofs
    into two helper statements and a curvature DPI, which also uses Mathlib's KL contraction.

Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/
module

public import Rhone.Probability.Fisher.KLIntegralRegularAt
public import Rhone.Probability.Fisher.KLDivBridge
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
public import Mathlib.Analysis.Calculus.DerivativeTest

/-! # Fisher information under a fixed Markov observation kernel -/

@[expose] public section
namespace Rhone.Probability.Fisher
open MeasureTheory ProbabilityTheory Filter Metric Set
open scoped ENNReal Topology

/-- Source: benenson_fisher_8de630ab33b1, “FisherInformation/KLDivBridge.lean”,
“klIntegralReal_eq_toReal_klDiv_withDensity_of_integral_eq”. -/
theorem klDiv_withDensity_ne_top_of_integrable_log
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [SigmaFinite μ]
    (p q : α → ℝ) (hp : ∀ᵐ x ∂μ, 0 ≤ p x) (hq : ∀ᵐ x ∂μ, 0 ≤ q x)
    (hq0 : ∀ᵐ x ∂μ, q x ≠ 0) (hpint : Integrable p μ) (hqint : Integrable q μ)
    (hlog : Integrable (fun x => p x * Real.log (p x / q x)) μ) :
    InformationTheory.klDiv (μ.withDensity (fun x => ENNReal.ofReal (p x)))
      (μ.withDensity (fun x => ENNReal.ofReal (q x))) ≠ ∞ := by
  let P := μ.withDensity (fun x => ENNReal.ofReal (p x))
  let Q := μ.withDensity (fun x => ENNReal.ofReal (q x))
  let : IsFiniteMeasure P := isFiniteMeasure_withDensity_ofReal hpint.hasFiniteIntegral
  let : IsFiniteMeasure Q := isFiniteMeasure_withDensity_ofReal hqint.hasFiniteIntegral
  have hpE : AEMeasurable (fun x => ENNReal.ofReal (p x)) μ :=
    hpint.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hqE : AEMeasurable (fun x => ENNReal.ofReal (q x)) μ :=
    hqint.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hqE0 : ∀ᵐ x ∂μ, ENNReal.ofReal (q x) ≠ 0 := by
    filter_upwards [hq, hq0] with x hqx hqx0
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (lt_of_le_of_ne hqx hqx0.symm))
  have hQac : μ ≪ Q := withDensity_absolutelyContinuous' hqE hqE0
  have hPac : P ≪ μ := withDensity_absolutelyContinuous _ _
  have hr : P.rnDeriv Q =ᵐ[μ] fun x =>
      (ENNReal.ofReal (q x))⁻¹ * ENNReal.ofReal (p x) := by
    have hright := Measure.rnDeriv_withDensity_right P μ hqE hqE0
      (ae_of_all _ fun _ => ENNReal.ofReal_ne_top)
    have hleft := Measure.rnDeriv_withDensity₀ μ hpE
    filter_upwards [hright, hleft] with x hxr hxl
    rw [hxr, hxl]
  have hllr : llr P Q =ᵐ[μ] fun x => Real.log (p x / q x) := by
    filter_upwards [hr, hp, hq] with x hxr hpx hqx
    simp only [llr, hxr, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal hpx, ENNReal.toReal_ofReal hqx, div_eq_mul_inv, mul_comm]
  have hweight : Integrable (fun x =>
      (ENNReal.ofReal (p x)).toReal • Real.log (p x / q x)) μ := by
    apply hlog.congr
    filter_upwards [hp] with x hpx
    simp only [ENNReal.toReal_ofReal hpx, smul_eq_mul]
  have hint : Integrable (fun x => Real.log (p x / q x)) P :=
    (integrable_withDensity_iff_integrable_smul₀' hpE
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).2 hweight
  have hllrP : llr P Q =ᵐ[P] fun x => Real.log (p x / q x) := hPac hllr
  exact InformationTheory.klDiv_ne_top (hPac.trans hQac)
    (hint.congr (Filter.EventuallyEq.symm hllrP))

/-- Source: benenson_fisher_8de630ab33b1, “FisherInformation/KLIntegral.lean”,
“fisherKLIntegral_eq_fisherScoreIntegral”. -/
theorem klIntegralRegularAt_differentiable
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (p : ℝ → α → ℝ) (θ : ℝ) (h : KLIntegralRegularAt (μ := μ) p θ) :
    (∀ᶠ t in 𝓝 θ, DifferentiableAt ℝ (fun u => klIntegralRealParam (μ := μ) p θ u) t) ∧
    DifferentiableAt ℝ (deriv (fun u => klIntegralRealParam (μ := μ) p θ u)) θ := by
  let g : ℝ → ℝ := fun t => klIntegralRealParam (μ := μ) p θ t
  let g' : ℝ → ℝ := fun t => ∫ x, -(p θ x) * (deriv (fun u => p u x) t / p t x) ∂μ
  have hhalf : 0 < h.ε / 2 := half_pos h.ε_pos
  have hsub : ∀ t ∈ ball θ (h.ε / 2), ∀ u ∈ ball t (h.ε / 2), u ∈ ball θ h.ε := by
    intro t ht u hu
    apply mem_ball.mpr
    have ht' := mem_ball.mp ht
    have hu' := mem_ball.mp hu
    have htriangle := dist_triangle u t θ
    linarith
  have hfirst : ∀ t ∈ ball θ (h.ε / 2), HasDerivAt g (g' t) t := by
    intro t ht
    have htbig : t ∈ ball θ h.ε := by
      apply mem_ball.mpr
      have ht' := mem_ball.mp ht
      linarith [h.ε_pos]
    have hmeas : ∀ᶠ u in 𝓝 t,
        AEStronglyMeasurable (fun x => p θ x * Real.log (p θ x / p u x)) μ :=
      (show ∀ᶠ u in 𝓝 t, u ∈ ball θ h.ε from isOpen_ball.mem_nhds htbig).mono
        fun u hu => h.hKL_meas u hu
    have hdom : ∀ᵐ x ∂μ, ∀ u ∈ ball t (h.ε / 2),
        ‖-(p θ x) * (deriv (fun s => p s x) u / p u x)‖ ≤ h.bound₁ x := by
      filter_upwards [h.h_bound₁] with x hx
      intro u hu
      exact hx u (hsub t ht u hu)
    have hdiff : ∀ᵐ x ∂μ, ∀ u ∈ ball t (h.ε / 2),
        HasDerivAt (fun s => p θ x * Real.log (p θ x / p s x))
          (-(p θ x) * (deriv (fun s => p s x) u / p u x)) u := by
      exact ae_of_all _ fun x u hu => hasDerivAt_klIntegrand_secondArg p θ u x
        (h.hp0 θ x) (h.hp0 u x) (h.hp1 x u (hsub t ht u hu))
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (ball_mem_nhds t hhalf) hmeas (h.hKL_int t htbig)
      (h.hKL'_meas t htbig) hdom h.bound₁_int hdiff).2
  have hbsmall : ∀ᶠ t in 𝓝 θ, t ∈ ball θ (h.ε / 2) := ball_mem_nhds θ hhalf
  have heq : deriv g =ᶠ[𝓝 θ] g' := hbsmall.mono fun t ht => (hfirst t ht).deriv
  have hmeas' : ∀ᶠ t in 𝓝 θ,
      AEStronglyMeasurable (fun x => -(p θ x) * (deriv (fun u => p u x) t / p t x)) μ :=
    (show ∀ᶠ t in 𝓝 θ, t ∈ ball θ h.ε from ball_mem_nhds θ h.ε_pos).mono
      fun t ht => h.hKL'_meas t ht
  have hdiff' : ∀ᵐ x ∂μ, ∀ t ∈ ball θ h.ε,
      HasDerivAt (fun s => -(p θ x) * (deriv (fun u => p u x) s / p s x))
        (-(p θ x) * ((deriv (fun u => deriv (fun s => p s x) u) t * p t x -
          deriv (fun u => p u x) t * deriv (fun u => p u x) t) / (p t x) ^ 2)) t := by
    exact ae_of_all _ fun x t ht => hasDerivAt_scoreIntegrand_secondArg
      (p := p) (θ := θ) (t := t) (x := x) (h.hp0 t x) (h.hp1 x t ht) (h.hp2 x t ht)
  have hsecond := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (ball_mem_nhds θ h.ε_pos) hmeas' h.hKL'_int h.hKL''_meas
    h.h_bound₂ h.bound₂_int hdiff').2
  exact ⟨hbsmall.mono fun t ht => (hfirst t ht).differentiableAt,
    (hsecond.congr_of_eventuallyEq heq).differentiableAt⟩

/--
Source: zamir1998_fisher_dpi, §I eq. (6); benenson_fisher_8de630ab33b1, “KLIntegralRegularAt.lean”
and “KLDivBridge.lean”; mathlib4_c55e6e786f49, “InformationTheory.klDiv_comp_right_le”. -/
theorem fisherScoreIntegral_comp_le
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SigmaFinite μ] [SigmaFinite ν]
    (p : ℝ → α → ℝ) (q : ℝ → β → ℝ) (θ : ℝ)
    (hP : KLIntegralRegularAt (μ := μ) p θ)
    (hQ : KLIntegralRegularAt (μ := ν) q θ)
    (κ : Kernel α β) [IsMarkovKernel κ]
    (hModels : ∀ t ∈ Metric.ball θ (min hP.ε hQ.ε),
      (∀ᵐ x ∂μ, 0 ≤ p t x) ∧
      Integrable (p t) μ ∧ (∫ x, p t x ∂μ) = 1 ∧
      (∀ᵐ y ∂ν, 0 ≤ q t y) ∧
      Integrable (q t) ν ∧ (∫ y, q t y ∂ν) = 1)
    (hObs : ∀ t ∈ Metric.ball θ (min hP.ε hQ.ε),
      ν.withDensity (fun y ↦ ENNReal.ofReal (q t y)) =
        κ ∘ₘ (μ.withDensity (fun x ↦ ENNReal.ofReal (p t x)))) :
    fisherScoreIntegral (μ := ν) q θ ≤ fisherScoreIntegral (μ := μ) p θ := by
  have hε : 0 < min hP.ε hQ.ε := lt_min hP.ε_pos hQ.ε_pos
  have hθ : θ ∈ ball θ (min hP.ε hQ.ε) := mem_ball_self hε
  rcases hModels θ hθ with ⟨hpn0, hpi0, hpm0, hqn0, hqi0, hqm0⟩
  let gP : ℝ → ℝ := fun t => klIntegralRealParam (μ := μ) p θ t
  let gQ : ℝ → ℝ := fun t => klIntegralRealParam (μ := ν) q θ t
  let D : ℝ → ℝ := fun t => gP t - gQ t
  have hcomp : ∀ t ∈ ball θ (min hP.ε hQ.ε), gQ t ≤ gP t := by
    intro t ht
    rcases hModels t ht with ⟨hpn, hpi, hpm, hqn, hqi, hqm⟩
    have htP : t ∈ ball θ hP.ε :=
      mem_ball.mpr ((mem_ball.mp ht).trans_le (min_le_left _ _))
    have htQ : t ∈ ball θ hQ.ε :=
      mem_ball.mpr ((mem_ball.mp ht).trans_le (min_le_right _ _))
    have hpfin := klDiv_withDensity_ne_top_of_integrable_log μ (p θ) (p t)
      hpn0 hpn (ae_of_all _ fun x => hP.hp0 t x) hpi0 hpi (hP.hKL_int t htP)
    have hqfin := klDiv_withDensity_ne_top_of_integrable_log ν (q θ) (q t)
      hqn0 hqn (ae_of_all _ fun x => hQ.hp0 t x) hqi0 hqi (hQ.hKL_int t htQ)
    have hpbridge := klIntegralRealParam_eq_toReal_klDiv_withDensity_of_integral_eq
      (μ := μ) p θ t hpn0 hpn (ae_of_all _ fun x => hP.hp0 t x)
      hpi0 hpi (hP.hKL_int t htP) (hpm0.trans hpm.symm)
      (InformationTheory.klDiv_ne_top_iff.mp hpfin).1
    have hqbridge := klIntegralRealParam_eq_toReal_klDiv_withDensity_of_integral_eq
      (μ := ν) q θ t hqn0 hqn (ae_of_all _ fun x => hQ.hp0 t x)
      hqi0 hqi (hQ.hKL_int t htQ) (hqm0.trans hqm.symm)
      (InformationTheory.klDiv_ne_top_iff.mp hqfin).1
    let : IsFiniteMeasure (μ.withDensity fun x => ENNReal.ofReal (p θ x)) :=
      isFiniteMeasure_withDensity_ofReal hpi0.hasFiniteIntegral
    let : IsFiniteMeasure (μ.withDensity fun x => ENNReal.ofReal (p t x)) :=
      isFiniteMeasure_withDensity_ofReal hpi.hasFiniteIntegral
    have hdp := InformationTheory.klDiv_comp_right_le
      (μ.withDensity fun x => ENNReal.ofReal (p θ x))
      (μ.withDensity fun x => ENNReal.ofReal (p t x)) κ
    rw [← hObs θ hθ, ← hObs t ht] at hdp
    change klIntegralRealParam (μ := ν) q θ t ≤ klIntegralRealParam (μ := μ) p θ t
    rw [hpbridge, hqbridge]
    exact ENNReal.toReal_mono hpfin hdp
  have hzeroP : gP θ = 0 := by
    simp [gP, klIntegralRealParam, klIntegralReal, hP.hp0]
  have hzeroQ : gQ θ = 0 := by
    simp [gQ, klIntegralRealParam, klIntegralReal, hQ.hp0]
  have hmin : IsLocalMin D θ := by
    change ∀ᶠ t in 𝓝 θ, D θ ≤ D t
    filter_upwards [ball_mem_nhds θ hε] with t ht
    dsimp [D]
    rw [hzeroP, hzeroQ, sub_self]
    exact sub_nonneg.mpr (hcomp t ht)
  have hPd := klIntegralRegularAt_differentiable μ p θ hP
  have hQd := klIntegralRegularAt_differentiable ν q θ hQ
  have hderiv : deriv D =ᶠ[𝓝 θ] fun t => deriv gP t - deriv gQ t := by
    filter_upwards [hPd.1, hQd.1] with t hpt hqt
    exact deriv_sub hpt hqt
  have hcurv : deriv (deriv D) θ =
      fisherKLIntegral (μ := μ) p θ - fisherKLIntegral (μ := ν) q θ := by
    rw [hderiv.deriv_eq]
    change deriv (deriv gP - deriv gQ) θ = deriv (deriv gP) θ - deriv (deriv gQ) θ
    exact deriv_sub hPd.2 hQd.2
  have hnonneg : 0 ≤ deriv (deriv D) θ := by
    by_contra hn
    have hmax := isLocalMax_of_deriv_deriv_neg (lt_of_not_ge hn) hmin.deriv_eq_zero
      ((hPd.1.self_of_nhds).sub (hQd.1.self_of_nhds)).continuousAt
    have heq : D =ᶠ[𝓝 θ] fun _ => D θ := by
      filter_upwards [hmin, hmax] with t htmin htmax
      exact le_antisymm htmax htmin
    have hz : deriv (deriv D) θ = 0 := by
      simpa only [deriv_const', deriv_const] using heq.deriv.deriv_eq
    exact hn (by rw [hz])
  rw [hcurv, fisherKLIntegral_eq_fisherScoreIntegral_of_regularAt (μ := μ) p θ hP,
    fisherKLIntegral_eq_fisherScoreIntegral_of_regularAt (μ := ν) q θ hQ] at hnonneg
  exact sub_nonneg.mp hnonneg

end Rhone.Probability.Fisher
