/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.Selection.EventualBounds
public import Mathlib.MeasureTheory.Measure.Sub

/-! # Geometric convergence from the selected Wright–Fisher minorization -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Set ProbabilityTheory
open scoped NNReal ENNReal

private theorem stationaryMeasure_absolutelyContinuous_beta (sigma : ℝ) (a b : ℝ) :
    wrightMeasureSel sigma a b ≪ betaMeasure a b :=
  tilted_absolutelyContinuous _ _

theorem exists_neutral_initialLaw_of_absolutelyContinuous_beta
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hac : μ ≪ betaMeasure a b) :
    ∃ P : Measure C(ℝ≥0, ℝ), IsWrightFisherSelectionMutationInitialLaw 0 a b μ P := by
  let : IsProbabilityMeasure (betaMeasure a b) := isProbabilityMeasureBeta ha hb
  obtain ⟨S, hS, _, _⟩ := wrightFisherSelectionMutation_stationaryPathLaw_exists 0 ha hb
  have hzero : wrightMeasureSel 0 a b = betaMeasure a b := by simp [wrightMeasureSel]
  rw [hzero] at hS
  exact ⟨_, hS.withDensity_initial_rnDeriv hac⟩

private theorem selected_marginal_linear_of_stationary_initial_decomposition
    {sigma a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {μ ρ : Measure ℝ} {Q P : Measure C(ℝ≥0, ℝ)}
    (hQ : IsWrightFisherSelectionMutationInitialLaw sigma a b μ Q)
    (hP : IsWrightFisherSelectionMutationInitialLaw sigma a b ρ P)
    (hμac : μ ≪ wrightMeasureSel sigma a b) (hρac : ρ ≪ wrightMeasureSel sigma a b)
    {c d : ℝ≥0∞} (hμ : μ = c • wrightMeasureSel sigma a b + d • ρ) (t : ℝ≥0) :
    Q.map (fun w => w t) = c • wrightMeasureSel sigma a b + d • P.map (fun w => w t) := by
  let π := wrightMeasureSel sigma a b
  let : IsProbabilityMeasure π := isProbabilityMeasure_wrightMeasureSel sigma ha hb
  obtain ⟨S, hS, hmarg, _⟩ := wrightFisherSelectionMutation_stationaryPathLaw_exists sigma ha hb
  let : IsProbabilityMeasure Q := hQ.1
  let : IsProbabilityMeasure P := hP.1
  let X (w : C(ℝ≥0, ℝ)) := w 0
  have hX : Measurable X := ContinuousMap.measurable_eval _
  let : IsProbabilityMeasure μ := hQ.2.1 ▸
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure ρ := hP.2.1 ▸
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
  let g := ρ.rnDeriv π
  have hg : Measurable g := Measure.measurable_rnDeriv _ _
  let f : ℝ → ℝ≥0∞ := (fun _ => c) + (d • g)
  have hf : Measurable f := measurable_const.add (measurable_const.mul hg)
  have hDen : π.withDensity f = μ := by
    change π.withDensity ((fun _ => c) + (d • g)) = μ
    rw [withDensity_add_left measurable_const, withDensity_const, withDensity_smul d hg,
      Measure.withDensity_rnDeriv_eq ρ π hρac]
    exact hμ.symm
  have hRN : μ.rnDeriv π =ᵐ[π] f := by
    rw [← hDen]
    exact Measure.rnDeriv_withDensity π hf
  have hMP : Measure.QuasiMeasurePreserving X S π := ⟨hX, by rw [hmarg 0]⟩
  have hQx : Q = S.withDensity (μ.rnDeriv π ∘ X) :=
    hQ.unique ha.le hb.le (hS.withDensity_initial_rnDeriv hμac)
  have hPx : P = S.withDensity (g ∘ X) :=
    hP.unique ha.le hb.le (hS.withDensity_initial_rnDeriv hρac)
  have hFcomp : f ∘ X = (fun _ => c) + (d • (g ∘ X)) := by
    funext w
    simp only [Function.comp_apply, f, Pi.add_apply, Pi.smul_apply]
  have hMix : Q = c • S + d • P := by
    calc
      Q = S.withDensity (μ.rnDeriv π ∘ X) := hQx
      _ = S.withDensity (f ∘ X) := withDensity_congr_ae (hMP.ae_eq_comp hRN)
      _ = c • S + d • P := by
        rw [hFcomp, withDensity_add_left measurable_const, withDensity_const,
          withDensity_smul d (hg.comp hX), ← hPx]
  have ht : Measurable (fun w : C(ℝ≥0, ℝ) => w t) := ContinuousMap.measurable_eval _
  rw [hMix, Measure.map_add _ _ ht, Measure.map_smul _ ht.aemeasurable,
    Measure.map_smul _ ht.aemeasurable, hmarg t]

private theorem exists_residual_probability_of_lower
    {ν π : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure π]
    (hac : ν ≪ π) {c : ℝ≥0∞} (hc : c < 1) (hLow : c • π ≤ ν) :
    ∃ ρ : Measure ℝ, IsProbabilityMeasure ρ ∧ ρ ≪ π ∧ ν = c • π + (1 - c) • ρ := by
  let A := c • π
  let d : ℝ≥0∞ := 1 - c
  let ρ := d⁻¹ • (ν - A)
  let : IsFiniteMeasure A := isFiniteMeasure_of_le ν hLow
  have hd : d ≠ 0 := (tsub_pos_iff_lt.mpr hc).ne'
  have hdt : d ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  have hA : A univ = c := by
    simp [A, Measure.smul_apply, smul_eq_mul, measure_univ]
  have hρ : IsProbabilityMeasure ρ := by
    constructor
    change (d⁻¹ • (ν - A)) univ = 1
    rw [Measure.smul_apply, smul_eq_mul, Measure.sub_apply MeasurableSet.univ hLow,
      measure_univ, hA]
    exact ENNReal.inv_mul_cancel hd hdt
  have hSub : ν - A ≪ π := (Measure.absolutelyContinuous_of_le Measure.sub_le).trans hac
  have hρac : ρ ≪ π := by
    intro s hs
    change (d⁻¹ • (ν - A)) s = 0
    rw [Measure.smul_apply, hSub hs, smul_zero]
  have hScale : d • ρ = ν - A := by
    change d • (d⁻¹ • (ν - A)) = _
    rw [smul_smul, ENNReal.mul_inv_cancel hd hdt, one_smul]
  refine ⟨ρ, hρ, hρac, ?_⟩
  change ν = A + d • ρ
  rw [hScale, add_comm, Measure.sub_add_cancel_of_le hLow]

private theorem selected_marginal_absolutelyContinuous_of_initial
    {sigma a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {μ : Measure ℝ} {Q : Measure C(ℝ≥0, ℝ)}
    (hQ : IsWrightFisherSelectionMutationInitialLaw sigma a b μ Q)
    (hac : μ ≪ wrightMeasureSel sigma a b) (t : ℝ≥0) :
    Q.map (fun w => w t) ≪ wrightMeasureSel sigma a b :=
  (hQ.marginal_rnDeriv_bounds ha hb hac (m := 0) (M := ∞)
    (ae_of_all _ fun _ => ⟨bot_le, le_top⟩) t).1

private theorem selected_marginal_one_step_lower
    {sigma a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {T : ℝ≥0} {m : ℝ≥0∞}
    (hMinor : ∀ {μ : Measure ℝ} {Q : Measure C(ℝ≥0, ℝ)},
      IsWrightFisherSelectionMutationInitialLaw sigma a b μ Q →
      μ ≪ wrightMeasureSel sigma a b →
      m • wrightMeasureSel sigma a b ≤ Q.map (fun w => w T))
    {μ : Measure ℝ} {Q : Measure C(ℝ≥0, ℝ)}
    (hQ : IsWrightFisherSelectionMutationInitialLaw sigma a b μ Q)
    (hμ : μ ≪ wrightMeasureSel sigma a b)
    {c : ℝ≥0∞} (hc : c < 1) (hL : c • wrightMeasureSel sigma a b ≤ μ) :
    (c + (1 - c) * m) • wrightMeasureSel sigma a b ≤ Q.map (fun w => w T) := by
  let π := wrightMeasureSel sigma a b
  let : IsProbabilityMeasure π := isProbabilityMeasure_wrightMeasureSel sigma ha hb
  let : IsProbabilityMeasure Q := hQ.1
  have h0 : Measurable (fun w : C(ℝ≥0, ℝ) => w (0 : ℝ≥0)) :=
    ContinuousMap.measurable_eval _
  let : IsProbabilityMeasure μ := hQ.2.1 ▸
    (Measure.isProbabilityMeasure_map_iff h0.aemeasurable).2 inferInstance
  obtain ⟨ρ, hρ, hρac, he⟩ := exists_residual_probability_of_lower hμ hc hL
  let : IsProbabilityMeasure ρ := hρ
  obtain ⟨S, hS, _, _⟩ := wrightFisherSelectionMutation_stationaryPathLaw_exists sigma ha hb
  have hP := hS.withDensity_initial_rnDeriv hρac
  rw [selected_marginal_linear_of_stationary_initial_decomposition ha hb hQ hP hμ hρac he]
  have hbnd := hMinor hP hρac
  intro s
  simp only [Measure.smul_apply, Measure.add_apply, smul_eq_mul, add_mul, mul_assoc]
  have hhs := hbnd s
  simp only [Measure.smul_apply, smul_eq_mul] at hhs
  exact add_le_add_right (mul_le_mul_of_nonneg_left hhs bot_le) _

theorem selected_marginal_geometric_lower
    (sigma : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ T : ℝ≥0, 0 < T ∧ ∃ q : ℝ, 0 < q ∧ q < 1 ∧
      ∀ {μ : Measure ℝ} {Q : Measure C(ℝ≥0, ℝ)},
        IsWrightFisherSelectionMutationInitialLaw sigma a b μ Q →
        μ ≪ wrightMeasureSel sigma a b →
        ∀ (n : ℕ) (t : ℝ≥0), n • T ≤ t →
          ENNReal.ofReal (1 - q ^ n) • wrightMeasureSel sigma a b ≤ Q.map (fun w => w t) := by
  obtain ⟨T, hT, m, M, hm, hM, hBounds⟩ :=
    selected_endpoint_eventual_stationary_bounds_of_neutral sigma ha hb
  let cap := min m (ENNReal.ofReal (1 / 2 : ℝ))
  have hCap : cap < ∞ := (min_le_right _ _).trans_lt ENNReal.ofReal_lt_top
  let ε := cap.toReal
  have hε0 : 0 < ε := ENNReal.toReal_pos_iff.mpr
    ⟨lt_min hm (ENNReal.ofReal_pos.2 (by norm_num)), hCap⟩
  have hε1 : ε < 1 := by
    have hhalf : ε ≤ 1 / 2 := by
      have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (min_le_right m (ENNReal.ofReal (1 / 2 : ℝ)))
      simpa only [ε, cap, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)] using hh
    linarith
  have hεm : ENNReal.ofReal ε ≤ m := by rw [ENNReal.ofReal_toReal hCap.ne]; exact min_le_left _ _
  let q := 1 - ε
  have hq0 : 0 < q := sub_pos.mpr hε1
  have hq1 : q < 1 := sub_lt_self _ hε0
  refine ⟨T, hT, q, hq0, hq1, ?_⟩
  let π := wrightMeasureSel sigma a b
  have hMinor {μ : Measure ℝ} {Q : Measure C(ℝ≥0, ℝ)}
      (hQ : IsWrightFisherSelectionMutationInitialLaw sigma a b μ Q)
      (hac : μ ≪ π) : ENNReal.ofReal ε • π ≤ Q.map (fun w => w T) := by
    let : IsProbabilityMeasure Q := hQ.1
    have h0 : Measurable (fun w : C(ℝ≥0, ℝ) => w (0 : ℝ≥0)) :=
      ContinuousMap.measurable_eval _
    let : IsProbabilityMeasure μ := hQ.2.1 ▸
      (Measure.isProbabilityMeasure_map_iff h0.aemeasurable).2 inferInstance
    obtain ⟨PN, hPN⟩ := exists_neutral_initialLaw_of_absolutelyContinuous_beta ha hb
      (hac.trans (stationaryMeasure_absolutelyContinuous_beta sigma a b))
    refine (show ENNReal.ofReal ε • π ≤ m • π from ?_).trans (hBounds hPN hQ T le_rfl).1
    intro s
    simp only [Measure.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right hεm bot_le
  intro μ Q hQ hac n
  induction n with
  | zero =>
    intro t _
    simp only [pow_zero, sub_self, ENNReal.ofReal_zero, zero_smul]
    exact bot_le
  | succ n ih =>
    intro t ht
    have hnt : n • T + T ≤ t := by simpa only [succ_nsmul] using ht
    let s := t - T
    have hs : n • T ≤ s := le_tsub_of_add_le_right hnt
    have hTt : T ≤ t := (le_add_left le_rfl).trans hnt
    have hst : s + T = t := tsub_add_cancel_of_le hTt
    let c := ENNReal.ofReal (1 - q ^ n)
    have hpow : q ^ n ≤ 1 := pow_le_one₀ hq0.le hq1.le
    have hcn : 0 ≤ 1 - q ^ n := sub_nonneg.mpr hpow
    have hc : c < 1 := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 (sub_lt_self _ (pow_pos hq0 _))
    have hAC := selected_marginal_absolutelyContinuous_of_initial ha hb hQ hac s
    have hStep := selected_marginal_one_step_lower ha hb hMinor (hQ.shift s) hAC hc (ih s hs)
    have heval : Measurable (fun w : C(ℝ≥0, ℝ) => w T) := ContinuousMap.measurable_eval _
    have hshift : Continuous (wfSMShiftPath s) :=
      ContinuousMap.continuous_precomp ⟨fun u => s + u, continuous_const.add continuous_id⟩
    rw [Measure.map_map heval hshift.measurable] at hStep
    have hfun : (fun w : C(ℝ≥0, ℝ) => w T) ∘ wfSMShiftPath s = fun w => w t := by
      funext w
      change w (s + T) = w t
      rw [hst]
    rw [hfun] at hStep
    have hd : 1 - c = ENNReal.ofReal (q ^ n) := by
      unfold c
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hcn, sub_sub_cancel]
    have hcoeff : c + (1 - c) * ENNReal.ofReal ε = ENNReal.ofReal (1 - q ^ (n + 1)) := by
      rw [hd, ← ENNReal.ofReal_mul (pow_nonneg hq0.le _)]
      change ENNReal.ofReal (1 - q ^ n) + ENNReal.ofReal (q ^ n * ε) = _
      rw [← ENNReal.ofReal_add hcn (mul_nonneg (pow_nonneg hq0.le _) hε0.le)]
      congr 1
      rw [pow_succ]
      unfold q
      ring
    rwa [hcoeff] at hStep

theorem selected_marginal_geometric_event_distance
    (sigma : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ T : ℝ≥0, 0 < T ∧ ∃ q : ℝ, 0 < q ∧ q < 1 ∧
      ∀ {μ : Measure ℝ} {Q : Measure C(ℝ≥0, ℝ)},
        IsWrightFisherSelectionMutationInitialLaw sigma a b μ Q →
        μ ≪ wrightMeasureSel sigma a b →
        ∀ (n : ℕ) (t : ℝ≥0), n • T ≤ t → ∀ A : Set ℝ, MeasurableSet A →
          |(Q.map (fun w => w t)).real A - (wrightMeasureSel sigma a b).real A| ≤ q ^ n := by
  obtain ⟨T, hT, q, hq0, hq1, hLower⟩ := selected_marginal_geometric_lower sigma ha hb
  refine ⟨T, hT, q, hq0, hq1, ?_⟩
  intro μ Q hQ hac n t ht A hA
  let π := wrightMeasureSel sigma a b
  let ν := Q.map (fun w => w t)
  let : IsProbabilityMeasure π := isProbabilityMeasure_wrightMeasureSel sigma ha hb
  let : IsProbabilityMeasure Q := hQ.1
  let : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff
    (ContinuousMap.measurable_eval t).aemeasurable).2 inferInstance
  have hd : 0 ≤ q ^ n := pow_nonneg hq0.le _
  have hδ : q ^ n ≤ 1 := pow_le_one₀ hq0.le hq1.le
  have hLow (S : Set ℝ) : (1 - q ^ n) * π.real S ≤ ν.real S := by
    have h := ENNReal.toReal_mono (measure_ne_top ν S) (hLower hQ hac n t ht S)
    change ((ENNReal.ofReal (1 - q ^ n) • π) S).toReal ≤ (ν S).toReal at h
    simpa only [Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hδ), measureReal_def] using h
  have hc := hLow Aᶜ
  rw [probReal_compl_eq_one_sub hA, probReal_compl_eq_one_sub hA] at hc
  have hπmax : π.real A ≤ 1 := measureReal_le_one
  have hπmin : 0 ≤ π.real A := measureReal_nonneg
  apply abs_le.mpr
  constructor
  · nlinarith [hLow A, mul_le_mul_of_nonneg_left hπmax hd]
  · nlinarith [mul_nonneg hd hπmin]

end Rhone.Diffusion
