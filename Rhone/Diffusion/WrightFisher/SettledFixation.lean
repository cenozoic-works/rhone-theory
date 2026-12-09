/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.ArbitraryInitialLaw
public import Rhone.Diffusion.WrightFisher.Selection.FixationProbability
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Fixation after a changing Wright–Fisher census and selection schedule

Waxman (2011), equations (3)–(4), with settled coefficients. The diffusion uses generations as its time
coordinate. Effective census is in diploid individuals.
-/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Set ProbabilityTheory
open scoped NNReal ENNReal BoundedContinuousFunction

/-- The diploid Wright–Fisher generation-time operator with genic selection and no mutation. -/
noncomputable def wfGenerationGenerator (N selection : ℝ → ℝ) (u : ℝ)
    (f : ℝ → ℝ) (z : ℝ) : ℝ :=
  z * (1 - z) / (4 * N u) * deriv (deriv f) z + selection u * z * (1 - z) * deriv f z

/-- The continuous-path polynomial martingale problem for a supplied generation-time schedule. -/
structure IsWrightFisherGenerationLaw (N selection : ℝ → ℝ)
    (P : Measure C(ℝ≥0, ℝ)) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure P
  positiveCensus : ∀ u ≥ 0, 0 < N u
  mem : ∀ᵐ w ∂P, ∀ t, w t ∈ Icc (0 : ℝ) 1
  intervalIntegrable : ∀ f ∈ polynomialFunctions, ∀ s t : ℝ≥0,
    ∀ᵐ w ∂P, IntervalIntegrable
      (fun u => wfGenerationGenerator N selection u f (w u.toNNReal)) volume s t
  martingale : ∀ f ∈ polynomialFunctions, ∀ s t : ℝ≥0, s ≤ t →
    ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s) →
    ∀ h : (Fin k → ℝ) →ᵇ ℝ,
      (∫ w, (f (w t) - f (w s) -
        ∫ u in (s : ℝ)..t, wfGenerationGenerator N selection u f (w u.toNNReal)) *
          h (fun j => w (r j)) ∂P) = 0

/-- Post-settlement generations are (T + 2 N_e^ast u), where (u) is diffusion time. -/
def wfRescaleTail (T c : ℝ≥0) (w : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) :=
  w.comp ⟨fun u => T + c * u, continuous_const.add (continuous_const.mul continuous_id)⟩

theorem continuous_wfRescaleTail (T c : ℝ≥0) : Continuous (wfRescaleTail T c) :=
  ContinuousMap.continuous_precomp _

theorem IsWrightFisherGenerationLaw.settled_tail
    {N selection : ℝ → ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherGenerationLaw N selection P) (T n : ℝ≥0) (hn : 0 < n) (a : ℝ)
    (hN : ∀ u ≥ (T : ℝ), N u = n) (hselection : ∀ u ≥ (T : ℝ), selection u = a) :
    IsWrightFisherSelectionMutationInitialLaw (2 * n * a) 0 0
      (P.map (fun w => w T)) (P.map (wfRescaleTail T (2 * n))) := by
  let c : ℝ≥0 := 2 * n
  let L := wfRescaleTail T c
  have hL : Measurable L := (continuous_wfRescaleTail T c).measurable
  have hc : (c : ℝ) ≠ 0 := by dsimp [c]; positivity
  let : IsProbabilityMeasure P := hP.isProbabilityMeasure
  refine ⟨Measure.isProbabilityMeasure_map_iff hL.aemeasurable |>.mpr inferInstance, ?_, ?_, ?_⟩
  · rw [Measure.map_map (ContinuousMap.measurable_eval 0) hL]
    congr 1
    funext w
    simp [L, wfRescaleTail]
  · have hm : MeasurableSet {w : C(ℝ≥0, ℝ) | ∀ t, w t ∈ Icc (0 : ℝ) 1} := by
      rw [Set.ofPred_forall]
      exact (isClosed_iInter fun t => isClosed_Icc.preimage (continuous_eval_const t)).measurableSet
    apply (ae_map_iff hL.aemeasurable hm).2
    filter_upwards [hP.mem] with w hw t
    exact hw (T + c * t)
  · rintro f ⟨p, rfl⟩ s t hst k r hr h
    let time (v : ℝ≥0) := T + c * v
    have hmono : Monotone time := fun v w hv => add_le_add_right (mul_le_mul_of_nonneg_left hv c.2) T
    have hm := hP.martingale (fun z => p.eval z) ⟨p, rfl⟩ (time s) (time t)
      (hmono hst) k (fun j => time (r j)) (fun j => hmono (hr j)) h
    let F := wfSelectionMutationGenerator (2 * n * a) 0 0 (fun z => p.eval z)
    have hF : Continuous F := by
      change Continuous (fun z : ℝ =>
        wfSelectionMutationGenerator (2 * n * a) 0 0 (fun z => p.eval z) z)
      simp only [wfSelectionMutationGenerator, wfGenerator_eval, Polynomial.deriv,
        zero_mul, sub_zero, zero_div, add_zero]
      fun_prop
    let D (w : C(ℝ≥0, ℝ)) :=
      (p.eval (w t) - p.eval (w s) - ∫ u in (s : ℝ)..t, F (w u.toNNReal)) *
        h (fun j => w (r j))
    have hD : Continuous D :=
      (((p.continuous.comp (continuous_eval_const t)).sub
        (p.continuous.comp (continuous_eval_const s))).sub
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun (w : C(ℝ≥0, ℝ)) (u : ℝ) => F (w u.toNNReal))
          (hF.comp (continuous_eval.comp
            (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd)))) _ _)).mul
        (h.continuous.comp (continuous_pi fun j => continuous_eval_const (r j)))
    change (∫ w, D w ∂P.map L) = 0
    rw [integral_map hL.aemeasurable hD.aestronglyMeasurable]
    have hgen (u z : ℝ) (hu : (T : ℝ) ≤ u) :
        F z = (c : ℝ) * wfGenerationGenerator N selection u (fun z => p.eval z) z := by
      have hn' : (n : ℝ) ≠ 0 := ne_of_gt hn
      simp only [F, c, wfSelectionMutationGenerator, wfGenerator, wfGenerationGenerator, hN u hu,
        hselection u hu, zero_mul, sub_zero, zero_div, add_zero, NNReal.coe_mul, NNReal.coe_ofNat]
      field_simp
      ring
    have hint (w : C(ℝ≥0, ℝ)) :
        (∫ u in (s : ℝ)..t, F (L w u.toNNReal)) =
          ∫ u in (time s : ℝ)..(time t : ℝ),
            wfGenerationGenerator N selection u (fun z => p.eval z) (w u.toNNReal) := by
      let g (u : ℝ) := wfGenerationGenerator N selection u (fun z => p.eval z) (w u.toNNReal)
      calc
        _ = ∫ u in (s : ℝ)..t, (c : ℝ) * g ((T : ℝ) + (c : ℝ) * u) := by
          apply intervalIntegral.integral_congr
          intro u hu
          rw [uIcc_of_le (show (s : ℝ) ≤ t from hst)] at hu
          have hu0 : 0 ≤ u := s.2.trans hu.1
          have hut : (T : ℝ) ≤ (T : ℝ) + (c : ℝ) * u := le_add_of_nonneg_right (mul_nonneg c.2 hu0)
          have heq : time u.toNNReal = ((T : ℝ) + (c : ℝ) * u).toNNReal := by
            apply NNReal.coe_injective
            simp [time, Real.coe_toNNReal _ hu0, Real.coe_toNNReal _ (T.2.trans hut)]
          change F (w (time u.toNNReal)) = _
          rw [heq, hgen _ _ hut]
        _ = _ := by
          rw [intervalIntegral.integral_const_mul]
          simpa only [time, NNReal.coe_add, NNReal.coe_mul, smul_eq_mul] using
            (intervalIntegral.smul_integral_comp_add_mul g (a := (s : ℝ)) (b := (t : ℝ))
              (c : ℝ) (T : ℝ))
    change (∫ w, (p.eval (w (time t)) - p.eval (w (time s)) -
      ∫ u in (s : ℝ)..t, F (L w u.toNNReal)) * h (fun j => w (time (r j))) ∂P) = 0
    simp_rw [hint]
    exact hm

private theorem wfFirstOneBeforeZero_rescaleTail_iff (T c : ℝ≥0) (hc : 0 < c)
    (w : C(ℝ≥0, ℝ))
    (hzero : ∀ s t : ℝ≥0, s ≤ t → w s = 0 → w t = 0)
    (hone : ∀ s t : ℝ≥0, s ≤ t → w s = 1 → w t = 1) :
    wfRescaleTail T c w ∈ wfFirstOneBeforeZero ↔ w ∈ wfFirstOneBeforeZero := by
  change (∃ t : ℝ≥0, w (T + c * t) = 1 ∧
    ∀ u : ℝ≥0, u ≤ t → w (T + c * u) ≠ 0) ↔
    ∃ t : ℝ≥0, w t = 1 ∧ ∀ u : ℝ≥0, u ≤ t → w u ≠ 0
  constructor
  · rintro ⟨t, ht, _⟩
    refine ⟨T + c * t, ht, fun u hu hz => ?_⟩
    simpa [ht] using hzero u (T + c * t) hu hz
  · rintro ⟨t, ht, _⟩
    have ht' : t ≤ T + c * (t / c) := by
      rw [mul_div_cancel₀ t hc.ne']
      exact le_add_of_nonneg_left T.2
    have hh := hone t _ ht' ht
    refine ⟨t / c, hh, fun u hu hz => ?_⟩
    have hab : T + c * u ≤ T + c * (t / c) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hu c.2) T
    simpa [hh] using hzero _ _ hab hz

/-- For an absorbed generation-time Wright–Fisher diffusion whose size and
selection have settled by (T), ultimate fixation is the Kimura probability
averaged over the actual time-(T) law. -/
theorem IsWrightFisherGenerationLaw.fixation_probability_of_settled
    {N selection : ℝ → ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherGenerationLaw N selection P) (T n : ℝ≥0) (hn : 0 < n) (a : ℝ)
    (hN : ∀ u ≥ (T : ℝ), N u = n) (hselection : ∀ u ≥ (T : ℝ), selection u = a)
    (habs : ∀ᵐ w ∂P,
      (∀ s t : ℝ≥0, s ≤ t → w s = 0 → w t = 0) ∧
      (∀ s t : ℝ≥0, s ≤ t → w s = 1 → w t = 1)) :
    P wfFirstOneBeforeZero =
      ∫⁻ w, ENNReal.ofReal (kimuraFixationFn (2 * n * a) (w T)) ∂P := by
  let c : ℝ≥0 := 2 * n
  let L := wfRescaleTail T c
  let X (w : C(ℝ≥0, ℝ)) := w T
  let μ := P.map X
  let : IsProbabilityMeasure P := hP.isProbabilityMeasure
  have hX : Measurable X := ContinuousMap.measurable_eval _
  have hL : Measurable L := (continuous_wfRescaleTail T c).measurable
  let : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map_iff hX.aemeasurable
    |>.mpr inferInstance
  obtain ⟨κ, hMarkov, hκ⟩ :=
    wrightFisherSelectionMutation_pathKernel_exists (2 * n * a) le_rfl le_rfl
  let : IsMarkovKernel κ := hMarkov
  have hμ : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1 :=
    (ae_map_iff hX.aemeasurable measurableSet_Icc).2 (hP.mem.mono fun w hw => hw T)
  have hκ' : ∀ᵐ x ∂μ, IsWrightFisherSelectionMutationDiffusionLaw (2 * n * a) 0 0 x (κ x) := by
    filter_upwards [hμ] with x hx
    simpa only [Rhone.Probability.clampUnit_of_mem hx] using hκ x
  have hMix : P.map L = κ ∘ₘ μ :=
    (hP.settled_tail T n hn a hN hselection).unique le_rfl le_rfl
      (IsWrightFisherSelectionMutationInitialLaw.of_pathKernel κ hκ')
  calc
    P wfFirstOneBeforeZero = (P.map L) wfFirstOneBeforeZero := by
      rw [Measure.map_apply hL measurableSet_wfFirstOneBeforeZero]
      apply measure_congr
      filter_upwards [habs] with w hw
      exact propext (wfFirstOneBeforeZero_rescaleTail_iff T c (by dsimp [c]; positivity) w hw.1 hw.2).symm
    _ = ∫⁻ x, κ x wfFirstOneBeforeZero ∂μ := by
      rw [hMix, Measure.bind_apply measurableSet_wfFirstOneBeforeZero κ.aemeasurable]
    _ = ∫⁻ x, ENNReal.ofReal (kimuraFixationFn (2 * n * a) x) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hκ'] with x hx
      exact hx.first_one_before_zero_probability
    _ = _ := by
      have hf := (kimuraFixationFn_geometry (2 * n * a)).1.continuous
      exact lintegral_map (hf.measurable.ennreal_ofReal) hX

/-- The exponent convention for the generation-time model. When selection is zero
the continuation function gives the frequency itself. -/
theorem kimuraFixationFn_generation (n : ℝ≥0) (hn : 0 < n) (a x : ℝ) :
    kimuraFixationFn (2 * n * a) x =
      if a = 0 then x else
      (1 - Real.exp (-(4 * n * a * x))) / (1 - Real.exp (-(4 * n * a))) := by
  by_cases ha : a = 0
  · simp [ha, kimuraFixationFn]
  · have hn' : (n : ℝ) ≠ 0 := ne_of_gt hn
    have h : 2 * (n : ℝ) * a ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hn') ha
    have he : 2 * (2 * (n : ℝ) * a) = 4 * n * a := by ring
    simp [kimuraFixationFn, kimuraFixation, h, ha, he]

/-- Real-valued expectation form of the settled-coefficients fixation identity. -/
theorem IsWrightFisherGenerationLaw.fixation_probability_real_of_settled
    {N selection : ℝ → ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherGenerationLaw N selection P) (T n : ℝ≥0) (hn : 0 < n) (a : ℝ)
    (hN : ∀ u ≥ (T : ℝ), N u = n) (hselection : ∀ u ≥ (T : ℝ), selection u = a)
    (habs : ∀ᵐ w ∂P,
      (∀ s t : ℝ≥0, s ≤ t → w s = 0 → w t = 0) ∧
      (∀ s t : ℝ≥0, s ≤ t → w s = 1 → w t = 1)) :
    P.real wfFirstOneBeforeZero =
      ∫ w, (if a = 0 then w T else
        (1 - Real.exp (-(4 * n * a * w T))) / (1 - Real.exp (-(4 * n * a)))) ∂P := by
  obtain ⟨hf, m, _, hm, _, hgeo⟩ := kimuraFixationFn_geometry (2 * n * a)
  have hnonneg : 0 ≤ᵐ[P] fun w : C(ℝ≥0, ℝ) => kimuraFixationFn (2 * n * a) (w T) := by
    filter_upwards [hP.mem] with w hw
    exact (mul_nonneg hm.le (hw T).1).trans (hgeo _ (hw T)).2.2.1
  have hmeas := (hf.continuous.comp (continuous_eval_const T)).aestronglyMeasurable (μ := P)
  rw [Measure.real, hP.fixation_probability_of_settled T n hn a hN hselection habs,
    ← integral_eq_lintegral_of_nonneg_ae hnonneg hmeas]
  simp_rw [kimuraFixationFn_generation n hn]

/-- Running a homogeneous selected diffusion on a positive continuous deterministic
clock gives an absorbed generation-time law, including nonconstant size schedules.
The initial frequency and sign of selection are arbitrary. -/
theorem wrightFisherGenerationLaw_exists_of_rate
    (b : ℝ) {x : ℝ} (hx : x ∈ Icc 0 1)
    (q : ℝ → ℝ) (hq : Continuous q) (hqpos : ∀ u, 0 < q u) :
    ∃ P : Measure C(ℝ≥0, ℝ),
      IsWrightFisherGenerationLaw (fun u => 1 / (2 * q u)) (fun u => b * q u) P ∧
      (∀ᵐ w ∂P, w 0 = x) ∧
      (∀ᵐ w ∂P,
        (∀ s t : ℝ≥0, s ≤ t → w s = 0 → w t = 0) ∧
        (∀ s t : ℝ≥0, s ≤ t → w s = 1 → w t = 1)) := by
  obtain ⟨P, hP⟩ := wrightFisherSelectionMutationDiffusionLaw_exists b le_rfl le_rfl hx
  let : IsProbabilityMeasure P := hP.isProbabilityMeasure
  let A (v : ℝ) := ∫ u in (0 : ℝ)..v, q u
  have hder v : HasDerivAt A (q v) v := (hq.integral_hasStrictDerivAt 0 v).hasDerivAt
  have hAc : Continuous A := Differentiable.continuous (fun v => (hder v).differentiableAt)
  have hAmono : Monotone A := monotone_of_deriv_nonneg (fun v => (hder v).differentiableAt)
    fun v => (hder v).deriv.symm ▸ (hqpos v).le
  have hA0 : A 0 = 0 := intervalIntegral.integral_same
  let clock (v : ℝ≥0) := (A v).toNNReal
  have hclock (v : ℝ≥0) : (clock v : ℝ) = A v := by
    have hp := hAmono v.2
    rw [hA0] at hp
    exact Real.coe_toNNReal _ hp
  have hmono : Monotone clock := fun v w hv => Real.toNNReal_le_toNNReal (hAmono hv)
  have hclock0 : clock 0 = 0 := NNReal.coe_injective (by simpa only [hclock, NNReal.coe_zero] using hA0)
  let L (w : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) :=
    w.comp ⟨clock, continuous_real_toNNReal.comp (hAc.comp continuous_subtype_val)⟩
  have hL : Measurable L := (ContinuousMap.continuous_precomp _ : Continuous L).measurable
  have hLeval (w : C(ℝ≥0, ℝ)) (v : ℝ≥0) : L w v = w (clock v) := rfl
  have hgen (f : ℝ → ℝ) (u z : ℝ) :
      wfGenerationGenerator (fun u => 1 / (2 * q u)) (fun u => b * q u) u f z =
        wfSelectionMutationGenerator b 0 0 f z * q u := by
    have hne : q u ≠ 0 := (hqpos u).ne'
    simp only [wfGenerationGenerator, wfSelectionMutationGenerator, wfGenerator,
      zero_mul, sub_zero, zero_div, add_zero]
    field_simp
    ring
  have hpoly (p : Polynomial ℝ) : Continuous (fun z : ℝ =>
      wfSelectionMutationGenerator b 0 0 (fun y => p.eval y) z) := by
    simp only [wfSelectionMutationGenerator, wfGenerator_eval, Polynomial.deriv,
      zero_mul, sub_zero, zero_div, add_zero]
    fun_prop
  have hset : MeasurableSet {w : C(ℝ≥0, ℝ) | ∀ t, w t ∈ Icc (0 : ℝ) 1} := by
    rw [Set.ofPred_forall]
    exact (isClosed_iInter fun t => isClosed_Icc.preimage (continuous_eval_const t)).measurableSet
  refine ⟨P.map L, ⟨(Measure.isProbabilityMeasure_map_iff hL.aemeasurable).mpr inferInstance,
    fun u _ => one_div_pos.mpr (mul_pos (by norm_num) (hqpos u)), ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact (ae_map_iff hL.aemeasurable hset).2 (hP.mem.mono fun w hw v => hw (clock v))
  · rintro f ⟨p, rfl⟩ s t
    apply Filter.Eventually.of_forall
    intro w
    simp_rw [hgen]
    exact ((((hpoly p).comp (w.continuous.comp continuous_real_toNNReal)).mul hq).intervalIntegrable _ _)
  · rintro f ⟨p, rfl⟩ s t hst k r hr h
    let F := wfSelectionMutationGenerator b 0 0 (fun z => p.eval z)
    let D (w : C(ℝ≥0, ℝ)) :=
      (p.eval (w t) - p.eval (w s) - ∫ u in (s : ℝ)..t, F (w u.toNNReal) * q u) *
        h (fun j => w (r j))
    have hD : Continuous D :=
      (((p.continuous.comp (continuous_eval_const t)).sub
        (p.continuous.comp (continuous_eval_const s))).sub
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun (w : C(ℝ≥0, ℝ)) (u : ℝ) => F (w u.toNNReal) * q u)
          (((hpoly p).comp (continuous_eval.comp
            (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd)))).mul
              (hq.comp continuous_snd)) _ _)).mul
        (h.continuous.comp (continuous_pi fun j => continuous_eval_const (r j)))
    simp_rw [hgen]
    change (∫ w, D w ∂P.map L) = 0
    rw [integral_map hL.aemeasurable hD.aestronglyMeasurable]
    have hintegral (w : C(ℝ≥0, ℝ)) :
        (∫ u in (s : ℝ)..t, F (L w u.toNNReal) * q u) =
          ∫ u in (clock s : ℝ)..(clock t : ℝ), F (w u.toNNReal) := by
      calc
        _ = ∫ u in (s : ℝ)..t, F (w (A u).toNNReal) * q u := by
          apply intervalIntegral.integral_congr
          intro u hu
          rw [uIcc_of_le (show (s : ℝ) ≤ t from hst)] at hu
          change F (L w u.toNNReal) * q u = F (w (A u).toNNReal) * q u
          rw [hLeval]
          simp only [clock, Real.coe_toNNReal _ (s.2.trans hu.1)]
        _ = _ := by
          simp only [hclock]
          exact intervalIntegral.integral_comp_mul_deriv (fun v _ => hder v) hq.continuousOn
            ((hpoly p).comp (w.continuous.comp continuous_real_toNNReal))
    change (∫ w, (p.eval (w (clock t)) - p.eval (w (clock s)) -
      ∫ u in (s : ℝ)..t, F (L w u.toNNReal) * q u) * h (fun j => w (clock (r j))) ∂P) = 0
    simp_rw [hintegral]
    exact hP.martingale _ ⟨p, rfl⟩ _ _ (hmono hst) _ _ (fun j => hmono (hr j)) h
  · apply (ae_map_iff hL.aemeasurable ((ContinuousMap.measurable_eval 0)
      (measurableSet_singleton x))).2
    filter_upwards [hP.start] with w hw
    simpa only [hLeval, hclock0, mem_singleton_iff] using hw
  · have hA (z : ℝ) : MeasurableSet
        {w : C(ℝ≥0, ℝ) | ∀ s t : ℝ≥0, s ≤ t → w s = z → w t = z} := by
      obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq ℝ≥0
      have he : {w : C(ℝ≥0, ℝ) | ∀ s t : ℝ≥0, s ≤ t → w s = z → w t = z} =
          ⋂ j : ℕ, ((wfHitsBy z (u j))ᶜ ∪ {w : C(ℝ≥0, ℝ) | w (u j) = z}) := by
        ext w
        simp only [mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff]
        constructor
        · intro hw j
          by_cases h : w ∈ wfHitsBy z (u j)
          · obtain ⟨s, hs, hsz⟩ := h
            exact Or.inr (hw s _ hs hsz)
          · exact Or.inl h
        · intro hw s t hst hs
          have hclosed : IsClosed (Iic s ∪ {v : ℝ≥0 | w v = z}) :=
            isClosed_Iic.union (isClosed_eq w.continuous continuous_const)
          have hsub : range u ⊆ Iic s ∪ {v : ℝ≥0 | w v = z} := by
            rintro _ ⟨j, rfl⟩
            by_cases hj : u j ≤ s
            · exact Or.inl hj
            · exact Or.inr ((hw j).resolve_left (fun hn => hn ⟨s, (not_le.mp hj).le, hs⟩))
          have ht : t ∈ Iic s ∪ {v : ℝ≥0 | w v = z} :=
            closure_minimal hsub hclosed (by rw [hu.closure_range]; exact mem_univ t)
          rcases ht with hts | ht
          · rw [le_antisymm (show t ≤ s from hts) hst]
            exact hs
          · exact ht
      rw [he]
      exact MeasurableSet.iInter fun j =>
        (isClosed_wfHitsBy z (u j)).measurableSet.compl.union
          (isClosed_eq (continuous_eval_const _) continuous_const).measurableSet
    exact ((ae_map_iff hL.aemeasurable (hA 0)).2 (hP.boundary_absorbing_ae.mono fun w hw s t hst =>
      hw.1 _ _ (hmono hst))).and
      ((ae_map_iff hL.aemeasurable (hA 1)).2 (hP.boundary_absorbing_ae.mono fun w hw s t hst =>
        hw.2 _ _ (hmono hst)))

end Rhone.Diffusion
