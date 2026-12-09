/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.FixationProbability
public import Rhone.Diffusion.WrightFisher.MeanAbsorptionTime
public import Rhone.Diffusion.PathSpace.NeutralChainPathTightness

/-! # Fixation and mean absorption under a positive Wright–Fisher clock -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Set MarkovChain Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction

/-- The path observed at a constant multiple of standard diffusion time. -/
def wfClockPath (c : ℝ≥0) (w : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) :=
  w.comp ⟨fun t => c * t, continuous_const.mul continuous_id⟩

theorem continuous_wfClockPath (c : ℝ≥0) : Continuous (wfClockPath c) :=
  ContinuousMap.continuous_precomp _

private theorem clockPath_hitsBy (c : ℝ≥0) (hc : 0 < c)
    (w : C(ℝ≥0, ℝ)) (a : ℝ) (T : ℝ≥0) :
    wfClockPath c w ∈ wfHitsBy a T ↔ w ∈ wfHitsBy a (c * T) := by
  constructor
  · rintro ⟨t, hle, ht⟩
    exact ⟨c * t, mul_le_mul_of_nonneg_left hle c.2, ht⟩
  · rintro ⟨t, hle, ht⟩
    refine ⟨t / c, (div_le_iff₀ hc).2 (by simpa only [mul_comm T c] using hle), ?_⟩
    change w (c * (t / c)) = a
    rwa [mul_div_cancel₀ t hc.ne']

theorem wfFirstBoundaryTime_clockPath (c : ℝ≥0) (hc : 0 < c)
    (w : C(ℝ≥0, ℝ)) :
    wfFirstBoundaryTime (wfClockPath c w) = wfFirstBoundaryTime w / (c : ℝ≥0∞) := by
  have hc0 : (c : ℝ≥0∞) ≠ 0 := by exact_mod_cast hc.ne'
  have he (T : ℝ≥0) :
      wfFirstBoundaryTime (wfClockPath c w) ≤ (T : ℝ≥0∞) ↔
        wfFirstBoundaryTime w / (c : ℝ≥0∞) ≤ (T : ℝ≥0∞) := by
    rw [ENNReal.div_le_iff hc0 ENNReal.coe_ne_top, mul_comm (T : ℝ≥0∞) (c : ℝ≥0∞),
      ← ENNReal.coe_mul, wfFirstBoundaryTime_le_iff, wfFirstBoundaryTime_le_iff]
    exact or_congr (clockPath_hitsBy c hc w 0 T) (clockPath_hitsBy c hc w 1 T)
  have hfinite (a b : ℝ≥0∞) (h : ∀ T : ℝ≥0, a ≤ (T : ℝ≥0∞) ↔ b ≤ (T : ℝ≥0∞)) :
      a ≤ b := by
    by_cases htop : b = ⊤
    · simp [htop]
    · lift b to ℝ≥0 using htop with T
      exact (h T).2 le_rfl
  exact le_antisymm (hfinite _ _ he) (hfinite _ _ fun T => (he T).symm)

private theorem clockPath_firstOneBeforeZero (c : ℝ≥0) (hc : 0 < c)
    (w : C(ℝ≥0, ℝ)) :
    wfClockPath c w ∈ wfFirstOneBeforeZero ↔ w ∈ wfFirstOneBeforeZero := by
  constructor
  · rintro ⟨t, ht, hbefore⟩
    refine ⟨c * t, ht, fun u hu hz => hbefore (u / c) ?_ ?_⟩
    · exact (div_le_iff₀ hc).2 (by simpa only [mul_comm t c] using hu)
    · change w (c * (u / c)) = 0
      rwa [mul_div_cancel₀ u hc.ne']
  · rintro ⟨t, ht, hbefore⟩
    refine ⟨t / c, ?_, fun u hu => hbefore (c * u) ?_⟩
    · change w (c * (t / c)) = 1
      rwa [mul_div_cancel₀ t hc.ne']
    · simpa only [mul_div_cancel₀ t hc.ne'] using mul_le_mul_of_nonneg_left hu c.2

theorem IsWrightFisherDiffusionLaw.clocked_fixation_mean
    {x : ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherDiffusionLaw x P) (c : ℝ≥0) (hc : 0 < c) :
    (P.map (wfClockPath c)) wfFirstOneBeforeZero = ENNReal.ofReal x ∧
    (∫ w, (wfFirstBoundaryTime w).toReal ∂(P.map (wfClockPath c))) =
      neutralAbsorptionTime x / (c : ℝ) := by
  have hL := (continuous_wfClockPath c).measurable
  constructor
  · rw [Measure.map_apply hL measurableSet_wfFirstOneBeforeZero,
      show (wfClockPath c) ⁻¹' wfFirstOneBeforeZero = wfFirstOneBeforeZero from
        Set.ext (clockPath_firstOneBeforeZero c hc)]
    exact hP.first_one_before_zero_probability
  · rw [integral_map hL.aemeasurable
        measurable_wfFirstBoundaryTime.ennreal_toReal.aestronglyMeasurable]
    simp_rw [wfFirstBoundaryTime_clockPath c hc, ENNReal.toReal_div, ENNReal.coe_toReal,
      div_eq_mul_inv]
    rw [integral_mul_const, hP.integral_firstBoundaryTime_toReal]

/-- The neutral generator on a clock running at speed `c`. -/
noncomputable def wfClockGenerator (c : ℝ≥0) (f : ℝ → ℝ) (z : ℝ) : ℝ :=
  c * wfGenerator f z

theorem wfClockGenerator_one : wfClockGenerator 1 = wfGenerator := by
  funext f z
  simp [wfClockGenerator]

/-- The clock acts on the full polynomial path martingale problem. -/
theorem martingaleSolution_wfClockPath
    {c d : ℝ≥0} {x : ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsMartingaleSolution (wfClockGenerator d) polynomialFunctions (Icc 0 1) x P) :
    IsMartingaleSolution (wfClockGenerator (c * d)) polynomialFunctions (Icc 0 1) x
      (P.map (wfClockPath c)) := by
  let : IsProbabilityMeasure P := hP.isProbabilityMeasure
  let L := wfClockPath c
  let time (u : ℝ≥0) := c * u
  have htime : Monotone time := fun s t h => mul_le_mul_of_nonneg_left h c.2
  have hL : Measurable L := (continuous_wfClockPath c).measurable
  refine ⟨(Measure.isProbabilityMeasure_map_iff hL.aemeasurable).2 inferInstance, ?_, ?_, ?_⟩
  · apply (ae_map_iff hL.aemeasurable
      ((isClosed_eq (continuous_eval_const (0 : ℝ≥0)) continuous_const).measurableSet)).2
    filter_upwards [hP.start] with w hw
    simpa only [L, wfClockPath, ContinuousMap.comp_apply, ContinuousMap.coe_mk, mul_zero] using hw
  · have hset : MeasurableSet {w : C(ℝ≥0, ℝ) | ∀ t, w t ∈ Icc (0 : ℝ) 1} := by
      rw [Set.ofPred_forall]
      exact (isClosed_iInter fun t => isClosed_Icc.preimage (continuous_eval_const t)).measurableSet
    exact (ae_map_iff hL.aemeasurable hset).2 (hP.mem.mono fun w hw t => hw (time t))
  · rintro f ⟨p, rfl⟩ s t hst k r hr h
    let G := wfClockGenerator d (fun z => p.eval z)
    have hG : Continuous (fun z : ℝ => G z) := by
      simp only [G, wfClockGenerator, wfGenerator_eval]
      fun_prop
    let D (w : C(ℝ≥0, ℝ)) :=
      (p.eval (w t) - p.eval (w s) - ∫ u in (s : ℝ)..t, (c : ℝ) * G (w u.toNNReal)) *
        h (fun j => w (r j))
    have hD : Continuous D :=
      (((p.continuous.comp (continuous_eval_const t)).sub
        (p.continuous.comp (continuous_eval_const s))).sub
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun (w : C(ℝ≥0, ℝ)) (u : ℝ) => (c : ℝ) * G (w u.toNNReal))
          (continuous_const.mul (hG.comp (continuous_eval.comp
            (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd))))) _ _)).mul
        (h.continuous.comp (continuous_pi fun j => continuous_eval_const (r j)))
    simp only [wfClockGenerator, NNReal.coe_mul, mul_assoc]
    change (∫ w, D w ∂P.map L) = 0
    rw [integral_map hL.aemeasurable hD.aestronglyMeasurable]
    have hint (w : C(ℝ≥0, ℝ)) :
        (∫ u in (s : ℝ)..t, (c : ℝ) * G (L w u.toNNReal)) =
          ∫ u in (time s : ℝ)..(time t : ℝ), G (w u.toNNReal) := by
      calc
        _ = ∫ u in (s : ℝ)..t, (c : ℝ) * G (w ((c : ℝ) * u).toNNReal) := by
          apply intervalIntegral.integral_congr
          intro u hu
          rw [uIcc_of_le (show (s : ℝ) ≤ t from hst)] at hu
          have hu0 : 0 ≤ u := s.2.trans hu.1
          have he : time u.toNNReal = ((c : ℝ) * u).toNNReal := by
            apply NNReal.coe_injective
            change (c : ℝ) * (u.toNNReal : ℝ) = ↑(((c : ℝ) * u).toNNReal)
            rw [Real.coe_toNNReal _ hu0]
            exact (Real.coe_toNNReal _ (mul_nonneg c.2 hu0)).symm
          change (c : ℝ) * G (w (time u.toNNReal)) = _
          rw [he]
        _ = _ := by
          rw [intervalIntegral.integral_const_mul]
          simpa only [time, NNReal.coe_mul, smul_eq_mul] using
            (intervalIntegral.smul_integral_comp_mul_left (fun u : ℝ => G (w u.toNNReal))
              (a := (s : ℝ)) (b := (t : ℝ)) (c : ℝ))
    change (∫ w, (p.eval (w (time t)) - p.eval (w (time s)) -
      ∫ u in (s : ℝ)..t, (c : ℝ) * G (L w u.toNNReal)) *
          h (fun j => w (time (r j))) ∂P) = 0
    simp_rw [hint]
    exact hP.martingale _ ⟨p, rfl⟩ _ _ (htime hst) k _ (fun j => htime (hr j)) h


theorem IsWrightFisherDiffusionLaw.clocked_solution
    {x : ℝ} {P : Measure C(ℝ≥0, ℝ)} (hP : IsWrightFisherDiffusionLaw x P) (c : ℝ≥0) :
    IsMartingaleSolution (wfClockGenerator c) polynomialFunctions (Icc 0 1) x
      (P.map (wfClockPath c)) := by
  have hunit : IsMartingaleSolution (wfClockGenerator 1) polynomialFunctions (Icc 0 1) x P := by
    rw [wfClockGenerator_one]
    exact hP
  simpa only [mul_one] using martingaleSolution_wfClockPath (c := c) hunit

/-- The normalization transport also applies to any supplied solution on the
accelerated clock, by applying the inverse time change. -/
theorem wfClockGenerator_fixation_mean
    {c : ℝ≥0} (hc : 0 < c) {x : ℝ} {Q : Measure C(ℝ≥0, ℝ)}
    (hQ : IsMartingaleSolution (wfClockGenerator c) polynomialFunctions (Icc 0 1) x Q) :
    Q wfFirstOneBeforeZero = ENNReal.ofReal x ∧
      (∫ w, (wfFirstBoundaryTime w).toReal ∂Q) = neutralAbsorptionTime x / (c : ℝ) := by
  let P := Q.map (wfClockPath c⁻¹)
  have hP : IsWrightFisherDiffusionLaw x P := by
    have hm := martingaleSolution_wfClockPath (c := c⁻¹) hQ
    rw [inv_mul_cancel₀ hc.ne', wfClockGenerator_one] at hm
    exact hm
  have he : P.map (wfClockPath c) = Q := by
    dsimp only [P]
    rw [Measure.map_map (continuous_wfClockPath c).measurable
      (continuous_wfClockPath c⁻¹).measurable]
    have hcomp : wfClockPath c ∘ wfClockPath c⁻¹ = id := by
      funext w
      apply ContinuousMap.ext
      intro t
      change w (c⁻¹ * (c * t)) = w t
      rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
    rw [hcomp, Measure.map_id]
  simpa only [he] using hP.clocked_fixation_mean c hc

/-- The ordinary neutral Moran path limit uses (M^2/2) events per unit time.
Speeding it up to (M^2) events gives the twice-clocked diffusion law. -/
theorem moranChain_pathLaw_tendsto_wrightFisherOverlapClock
    (i : ∀ M : ℕ, Fin (M + 1)) {x : ℝ}
    (hx : Tendsto (fun M : ℕ => ((i M : ℕ) : ℝ) / M) atTop (𝓝 x))
    {P : Measure C(ℝ≥0, ℝ)} (hP : IsWrightFisherDiffusionLaw x P)
    (F : C(ℝ≥0, ℝ) →ᵇ ℝ) :
    Tendsto (fun M : ℕ => ∫ ω,
      F (rescaledPath ((M : ℝ) ^ 2) fun m => ((ω m : ℕ) : ℝ) / M)
        ∂((moranChain M 1 one_pos).pathLaw (i M))) atTop
      (𝓝 (∫ w, F w ∂(P.map (wfClockPath 2)))) := by
  let L : C(C(ℝ≥0, ℝ), C(ℝ≥0, ℝ)) := ⟨wfClockPath 2, continuous_wfClockPath 2⟩
  rw [integral_map (continuous_wfClockPath 2).measurable.aemeasurable
    F.continuous.aestronglyMeasurable]
  apply (moranChain_pathLaw_tendsto_wrightFisherDiffusion i hx hP (F.compContinuous L)).congr
  intro M
  apply integral_congr_ae
  apply Eventually.of_forall
  intro ω
  change F (wfClockPath 2 (rescaledPath ((M : ℝ) ^ 2 / 2)
    (fun m => ((ω m : ℕ) : ℝ) / M))) =
    F (rescaledPath ((M : ℝ) ^ 2) (fun m => ((ω m : ℕ) : ℝ) / M))
  apply congrArg F
  apply ContinuousMap.ext
  intro t
  let freq (m : ℕ) := ((ω m : ℕ) : ℝ) / M
  change interpolate freq (((M : ℝ) ^ 2 / 2) * ((2 * t : ℝ≥0) : ℝ)) =
    interpolate freq (((M : ℝ) ^ 2) * (t : ℝ))
  rw [NNReal.coe_mul, NNReal.coe_ofNat]
  congr 1
  ring

end Rhone.Diffusion
