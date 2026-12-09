/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.VariableSizeClock
public import Rhone.Diffusion.WrightFisher.ConditionalFixationTime
public import Rhone.Diffusion.WrightFisher.DiffusionLawExistsUnique
public import Rhone.Diffusion.WrightFisher.NeutralMarkov
public import Rhone.Diffusion.WrightFisher.Selection.MutationReflection
public import Rhone.Diffusion.WrightFisher.FixationProbability

/-! # The inverse neutral drift clock at fixation

Waxman (2012), equations (7)–(8) and appendix A. The homogeneous
diffusion has generator x(1-x)f''/2. Twice Waxman's accumulated diploid
drift time must therefore be supplied to its continuous sample path.
-/

@[expose] public section
noncomputable section

namespace Rhone.Statistics.NeutralFixationDriftClock
open Rhone.Diffusion
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal

abbrev Path := C(ℝ≥0, ℝ)
abbrev Clock := ℝ≥0 ≃o ℝ≥0

/-- The order isomorphism gives canonical diffusion time as a function of calendar time. -/
def timeChange (c : Clock) (w : Path) : Path := w.comp ⟨c, c.continuous⟩

theorem continuous_timeChange (c : Clock) : Continuous (timeChange c) :=
  ContinuousMap.continuous_precomp _

theorem hitsBy_timeChange (c : Clock) (w : Path) (b : ℝ) (t : ℝ≥0) :
    timeChange c w ∈ wfHitsBy b t ↔ w ∈ wfHitsBy b (c t) := by
  constructor
  · rintro ⟨u, h, hb⟩
    exact ⟨c u, c.monotone h, hb⟩
  · rintro ⟨v, h, hb⟩
    refine ⟨c.symm v, (c.symm.monotone h).trans_eq (c.symm_apply_apply t), ?_⟩
    simpa [timeChange] using hb

theorem first_timeChange_le (c : Clock) (w : Path) (t : ℝ≥0) :
    wfFirstBoundaryTime (timeChange c w) ≤ (t : ℝ≥0∞) ↔
      wfFirstBoundaryTime w ≤ (c t : ℝ≥0∞) := by
  simp only [wfFirstBoundaryTime_le_iff, mem_union, hitsBy_timeChange]

theorem fixation_preimage (c : Clock) :
    timeChange c ⁻¹' wfFirstOneBeforeZero = wfFirstOneBeforeZero := by
  ext w
  change (∃ t : ℝ≥0, w (c t) = 1 ∧ ∀ u ≤ t, w (c u) ≠ 0) ↔
    ∃ t : ℝ≥0, w t = 1 ∧ ∀ u ≤ t, w u ≠ 0
  constructor
  · rintro ⟨t, ht, hn⟩
    refine ⟨c t, ht, fun u hu => ?_⟩
    simpa using hn (c.symm u) ((c.symm.monotone hu).trans_eq (c.symm_apply_apply t))
  · rintro ⟨t, ht, hn⟩
    refine ⟨c.symm t, by simpa using ht, fun u hu => hn _ ?_⟩
    simpa using c.monotone hu

theorem first_timeChange (c : Clock) (w : Path) (hf : wfFirstBoundaryTime w ≠ ⊤) :
    wfFirstBoundaryTime (timeChange c w) =
      ((c.symm (wfFirstBoundaryTime w).toNNReal : ℝ≥0) : ℝ≥0∞) := by
  have hupper := (first_timeChange_le c w (c.symm (wfFirstBoundaryTime w).toNNReal)).2
    (by simp [ENNReal.coe_toNNReal hf])
  have hg := ne_top_of_le_ne_top ENNReal.coe_ne_top hupper
  apply le_antisymm hupper
  have hlow := (first_timeChange_le c w (wfFirstBoundaryTime (timeChange c w)).toNNReal).1
    (by rw [ENNReal.coe_toNNReal hg])
  rw [← ENNReal.coe_toNNReal hf] at hlow
  have h := c.symm.monotone (ENNReal.coe_le_coe.mp hlow)
  rw [c.symm_apply_apply] at h
  exact (ENNReal.coe_le_coe.mpr h).trans_eq (ENNReal.coe_toNNReal hg)

/-- The fixation-conditioned distribution F_y in Waxman units. -/
def driftTimeLaw (P : Measure Path) : Measure ℝ≥0 :=
  (cond P wfFirstOneBeforeZero).map (fun w => (wfFirstBoundaryTime w).toNNReal / 2)

/-- Invert Waxman's drift time, accounting for the one-half generator. -/
def calendarFromDrift (c : Clock) (r : ℝ≥0) : ℝ≥0 := c.symm (2*r)

theorem map_cond_fixation (c : Clock) (P : Measure Path) :
    cond (P.map (timeChange c)) wfFirstOneBeforeZero =
      (cond P wfFirstOneBeforeZero).map (timeChange c) := by
  have hm := (continuous_timeChange c).measurable
  ext s hs
  rw [cond_apply' hs, Measure.map_apply hm measurableSet_wfFirstOneBeforeZero,
    Measure.map_apply hm (measurableSet_wfFirstOneBeforeZero.inter hs),
    Measure.map_apply hm hs, cond_apply' (hm hs), preimage_inter, fixation_preimage]

/-- Calendar mean under fixation as the integral of the inverse clock against F_y. -/
theorem fixation_mean_inverse (c : Clock) {y : ℝ} {P : Measure Path}
    (hP : IsWrightFisherDiffusionLaw y P) :
    (∫ w, (wfFirstBoundaryTime w).toReal ∂cond (P.map (timeChange c)) wfFirstOneBeforeZero) =
      ∫ r, (calendarFromDrift c r : ℝ) ∂driftTimeLaw P := by
  have hm : Measurable (fun w : Path => (wfFirstBoundaryTime w).toNNReal / 2) :=
    measurable_wfFirstBoundaryTime.ennreal_toNNReal.div_const _
  have hc : Continuous (fun r => (calendarFromDrift c r : ℝ)) :=
    continuous_subtype_val.comp (c.symm.continuous.comp (continuous_const.mul continuous_id))
  rw [map_cond_fixation, integral_map (continuous_timeChange c).measurable.aemeasurable
      measurable_wfFirstBoundaryTime.ennreal_toReal.aestronglyMeasurable, driftTimeLaw,
    integral_map hm.aemeasurable hc.aestronglyMeasurable]
  have hfinite := ae_lt_top measurable_wfFirstBoundaryTime
    (ne_top_of_le_ne_top (by finiteness) hP.lintegral_firstBoundaryTime_le)
  have hac : cond P wfFirstOneBeforeZero ≪ P := cond_absolutelyContinuous
  apply integral_congr_ae
  filter_upwards [hac.ae_le hfinite] with w hw
  rw [first_timeChange c w hw.ne]
  simp [calendarFromDrift, mul_div_cancel₀]

open Rhone.Coalescent

/-- If the diploid census is bounded by B, diffusion time runs at least
as fast as calendar time divided by 2B. -/
theorem cumulative_lower (N : ℝ → ℝ) {B t : ℝ} (_hB : 0 < B) (ht : 0 ≤ t)
    (hp : ∀ u, 0 ≤ u → 0 < N u) (hb : ∀ u, 0 ≤ u → N u ≤ B)
    (hi : IntervalIntegrable (fun u => (2 * N u)⁻¹) volume 0 t) :
    t / (2*B) ≤ cumIntensity (fun u => 2 * N u) t := by
  have h := intervalIntegral.integral_mono_on (μ := volume) ht
    (intervalIntegrable_const (c := (2*B)⁻¹)) hi
    (fun u hu => inv_anti₀ (mul_pos (by norm_num) (hp u hu.1))
      (mul_le_mul_of_nonneg_left (hb u hu.1) (by norm_num : (0:ℝ) ≤ 2)))
  simpa [cumIntensity, div_eq_mul_inv, mul_left_comm, mul_comm, mul_assoc] using h

/-- Every positive locally reciprocal-integrable census bounded above gives an
onto clock. This includes positive piecewise-constant histories with locally
finite change points. -/
theorem sizeFunction_of_bounded (N : ℝ → ℝ) {B : ℝ} (hB : 0 < B)
    (hp : ∀ u, 0 ≤ u → 0 < N u) (hb : ∀ u, 0 ≤ u → N u ≤ B)
    (hi : ∀ t, 0 ≤ t → IntervalIntegrable (fun u => (2 * N u)⁻¹) volume 0 t) :
    IsSizeFunction (fun u => 2 * N u) where
  pos t ht := mul_pos (by norm_num) (hp t ht)
  intervalIntegrable := hi
  tendsto_atTop := by
    apply tendsto_atTop.2
    intro a
    filter_upwards [eventually_ge_atTop (max 0 (a*(2*B)))] with t ht
    have ht0 : 0 ≤ t := (le_max_left _ _).trans ht
    have hlow := cumulative_lower N hB ht0 hp hb (hi t ht0)
    exact (le_div_iff₀ (by positivity : 0 < 2*B)).2 ((le_max_right _ _).trans ht) |>.trans hlow

def censusClock (N : ℝ → ℝ) (hN : IsSizeFunction (fun u => 2 * N u)) : Clock where
  toFun t := ⟨cumIntensity (fun u => 2 * N u) t, hN.cumIntensity_nonneg t.2⟩
  invFun r := ⟨cumIntensityInv (fun u => 2 * N u) r, cumIntensityInv_nonneg _ _⟩
  left_inv t := Subtype.ext (hN.cumIntensityInv_cumIntensity t.2)
  right_inv r := Subtype.ext (hN.cumIntensity_cumIntensityInv r.2)
  map_rel_iff' := by
    intro x y
    exact hN.strictMonoOn.le_iff_le x.2 y.2

theorem inverse_bound (N : ℝ → ℝ) {B : ℝ} (hB : 0 < B)
    (hN : IsSizeFunction (fun u => 2 * N u))
    (hp : ∀ u, 0 ≤ u → 0 < N u) (hb : ∀ u, 0 ≤ u → N u ≤ B) (r : ℝ≥0) :
    ((censusClock N hN).symm r : ℝ) ≤ (2*B) * r := by
  let t := (censusClock N hN).symm r
  have hlow := cumulative_lower N hB t.2 hp hb (hN.intervalIntegrable t t.2)
  change (t : ℝ) / (2*B) ≤ ((censusClock N hN) t : ℝ) at hlow
  have he : (censusClock N hN) t = r := (censusClock N hN).apply_symm_apply r
  rw [he] at hlow
  simpa [mul_comm] using (div_le_iff₀ (by positivity : 0 < 2*B)).mp hlow

/-- The measure integral uses a finite calendar absorption time. -/
theorem integrable_calendar_boundary (c : Clock) {K y : ℝ} {P : Measure Path}
    (hP : IsWrightFisherDiffusionLaw y P)
    (hb : ∀ r : ℝ≥0, (c.symm r : ℝ) ≤ K*r) :
    Integrable (fun w => (wfFirstBoundaryTime w).toReal) (P.map (timeChange c)) := by
  rw [integrable_map_measure measurable_wfFirstBoundaryTime.ennreal_toReal.aestronglyMeasurable
    (continuous_timeChange c).measurable.aemeasurable]
  have hfinite := ae_lt_top measurable_wfFirstBoundaryTime
    (ne_top_of_le_ne_top (by finiteness) hP.lintegral_firstBoundaryTime_le)
  apply (hP.integrable_firstBoundaryTime_toReal.const_mul K).mono'
    (measurable_wfFirstBoundaryTime.ennreal_toReal.comp
      (continuous_timeChange c).measurable).aestronglyMeasurable
  filter_upwards [hfinite] with w hw
  simp only [Function.comp_apply, first_timeChange c w hw.ne, Real.norm_eq_abs,
    ENNReal.coe_toReal, abs_of_nonneg (NNReal.coe_nonneg _)]
  exact hb _

/-- A neutral law started at the complementary allele frequency. -/
theorem reflected_neutral {y : ℝ} {P : Measure Path} (hP : IsWrightFisherDiffusionLaw y P) :
    IsWrightFisherDiffusionLaw (1-y) (wfSMReflectLaw P) := by
  apply isWrightFisherDiffusionLaw_iff_selectionMutation_zero.mpr
  simpa using (isWrightFisherDiffusionLaw_iff_selectionMutation_zero.mp hP).reflect

theorem reflect_first_time (w : Path) :
    wfFirstBoundaryTime (wfSMReflectPath w) = wfFirstBoundaryTime w := by
  unfold wfFirstBoundaryTime
  congr 2
  ext t
  change (1 - w t = 0 ∨ 1 - w t = 1) ↔ w t = 0 ∨ w t = 1
  constructor <;> rintro (h | h)
  · right; linarith
  · left; linarith
  · right; linarith
  · left; linarith

theorem loss_reflection_event {y : ℝ} {P : Measure Path} (hP : IsWrightFisherDiffusionLaw y P) :
    wfSMReflectPath ⁻¹' wfFirstOneBeforeZero =ᵐ[P] wfFirstOneBeforeZeroᶜ := by
  filter_upwards [hP.boundary_absorbing_ae, hP.boundary_hit_ae] with w hab hhit
  apply propext
  change (∃ t : ℝ≥0, 1-w t = 1 ∧ ∀ u ≤ t, 1-w u ≠ 0) ↔
    ¬ ∃ t : ℝ≥0, w t = 1 ∧ ∀ u ≤ t, w u ≠ 0
  have noTogether (s t : ℝ≥0) (hs : w s = 0) (ht : w t = 1) : False := by
    rcases le_total s t with h | h
    · have := hab.1 s t h hs; linarith
    · have := hab.2 t s h ht; linarith
  constructor
  · rintro ⟨t, ht, _⟩ ⟨s, hs, _⟩
    exact noTogether t s (by linarith) hs
  · intro hn
    obtain ⟨t, ht | ht⟩ := hhit
    · exact ⟨t, by linarith, fun u _ hu => noTogether t u ht (by linarith)⟩
    · exact (hn ⟨t, ht, fun u _ hu => noTogether u t hu ht⟩).elim

private theorem cond_map_event (P : Measure Path) (f : Path → Path) (hf : Measurable f)
    (A B : Set Path) (_hA : MeasurableSet A) (hB : MeasurableSet B)
    (he : f ⁻¹' B =ᵐ[P] A) :
    cond (P.map f) B = (cond P A).map f := by
  ext s hs
  rw [cond_apply' hs, Measure.map_apply hf hB, Measure.map_apply hf (hB.inter hs),
    Measure.map_apply hf hs, cond_apply' (hf hs), preimage_inter,
    measure_congr he, measure_congr (he.inter .rfl)]

/-- Loss times are the fixation times at the reflected initial frequency. -/
theorem loss_mean_inverse (c : Clock) {y : ℝ} {P : Measure Path}
    (hP : IsWrightFisherDiffusionLaw y P) :
    (∫ w, (wfFirstBoundaryTime w).toReal ∂cond (P.map (timeChange c)) wfFirstOneBeforeZeroᶜ) =
      ∫ r, (calendarFromDrift c r : ℝ) ∂driftTimeLaw (wfSMReflectLaw P) := by
  have hc := (continuous_timeChange c).measurable
  have hr := continuous_wfSMReflectPath.measurable
  have hpre : timeChange c ⁻¹' wfFirstOneBeforeZeroᶜ = wfFirstOneBeforeZeroᶜ := by
    rw [preimage_compl, fixation_preimage]
  have hcond := cond_map_event P (timeChange c) hc _ _ measurableSet_wfFirstOneBeforeZero.compl
    measurableSet_wfFirstOneBeforeZero.compl (Filter.EventuallyEq.of_eq hpre)
  have href := cond_map_event P wfSMReflectPath hr _ _ measurableSet_wfFirstOneBeforeZero.compl
    measurableSet_wfFirstOneBeforeZero (loss_reflection_event hP)
  rw [← fixation_mean_inverse c (reflected_neutral hP), hcond, map_cond_fixation,
    wfSMReflectLaw, href]
  have ht := measurable_wfFirstBoundaryTime.ennreal_toReal
  rw [integral_map hc.aemeasurable ht.aestronglyMeasurable,
    integral_map hc.aemeasurable ht.aestronglyMeasurable]
  have htc : Measurable (fun x : Path => (wfFirstBoundaryTime (timeChange c x)).toReal) :=
    ht.comp hc
  rw [integral_map hr.aemeasurable htc.aestronglyMeasurable]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro w
  change _ = (wfFirstBoundaryTime (wfSMReflectPath (timeChange c w))).toReal
  rw [reflect_first_time]

/-- With certain absorption the unconditional expected time is the fixation and
loss mixture, with the original initial allele frequency as its mixing weight. -/
theorem unconditional_partition (c : Clock) {y : ℝ} {P : Measure Path}
    (hP : IsWrightFisherDiffusionLaw y P)
    (hi : Integrable (fun w => (wfFirstBoundaryTime w).toReal) (P.map (timeChange c))) :
    (∫ w, (wfFirstBoundaryTime w).toReal ∂P.map (timeChange c)) =
      y * (∫ r, (calendarFromDrift c r : ℝ) ∂driftTimeLaw P) +
        (1-y) * (∫ r, (calendarFromDrift c r : ℝ) ∂driftTimeLaw (wfSMReflectLaw P)) := by
  let Q := P.map (timeChange c)
  let A := wfFirstOneBeforeZero
  have hA : MeasurableSet A := measurableSet_wfFirstOneBeforeZero
  have : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff
      (continuous_timeChange c).measurable.aemeasurable).mpr hP.isProbabilityMeasure
  have hfix : Q A = ENNReal.ofReal y := by
    dsimp [Q,A]
    rw [Measure.map_apply (continuous_timeChange c).measurable measurableSet_wfFirstOneBeforeZero,
      fixation_preimage]
    exact hP.first_one_before_zero_probability
  have hreal : (Q A).toReal = y := by rw [hfix, ENNReal.toReal_ofReal hP.start_mem.1]
  have hreal' : (Q Aᶜ).toReal = 1-y := by
    change Q.real Aᶜ = _
    rw [measureReal_compl hA, probReal_univ]
    exact congrArg (fun z : ℝ => 1-z) hreal
  have decomp : (Q A) • cond Q A + (Q Aᶜ) • cond Q Aᶜ = Q := by
    ext s hs
    simpa [Measure.add_apply, Measure.smul_apply, smul_eq_mul, mul_comm] using
      cond_add_cond_compl_eq hA Q (t := s)
  have hint : Integrable (fun w => (wfFirstBoundaryTime w).toReal)
      ((Q A) • cond Q A + (Q Aᶜ) • cond Q Aᶜ) := decomp.symm ▸ hi
  let g := fun w => (wfFirstBoundaryTime w).toReal
  change (∫ w, g w ∂Q) = _
  calc
    _ = ∫ w, g w ∂((Q A) • cond Q A + (Q Aᶜ) • cond Q Aᶜ) := by rw [decomp]
    _ = _ := by
      rw [integral_add_measure hint.left_of_add_measure hint.right_of_add_measure,
        integral_smul_measure, integral_smul_measure, hreal, hreal']
      change y * (∫ w, (wfFirstBoundaryTime w).toReal
          ∂cond (P.map (timeChange c)) wfFirstOneBeforeZero) +
        (1 - y) * (∫ w, (wfFirstBoundaryTime w).toReal
          ∂cond (P.map (timeChange c)) wfFirstOneBeforeZeroᶜ) = _
      rw [fixation_mean_inverse c hP, loss_mean_inverse c hP]

/-- Both conditioning events have positive probability at an interior frequency. -/
theorem conditional_laws (c : Clock) {y : ℝ} {P : Measure Path}
    (hP : IsWrightFisherDiffusionLaw y P) (hy : y ∈ Ioo 0 1) :
    let Q := P.map (timeChange c)
    IsProbabilityMeasure (cond Q wfFirstOneBeforeZero) ∧
    IsProbabilityMeasure (cond Q wfFirstOneBeforeZeroᶜ) := by
  let Q := P.map (timeChange c)
  have : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff
      (continuous_timeChange c).measurable.aemeasurable).mpr hP.isProbabilityMeasure
  have hfix : Q wfFirstOneBeforeZero = ENNReal.ofReal y := by
    change (P.map _) _ = _
    rw [Measure.map_apply (continuous_timeChange c).measurable measurableSet_wfFirstOneBeforeZero,
      fixation_preimage]
    exact hP.first_one_before_zero_probability
  refine ⟨cond_isProbabilityMeasure (by rw [hfix]; exact (ENNReal.ofReal_pos.mpr hy.1).ne'), ?_⟩
  apply cond_isProbabilityMeasure
  rw [prob_compl_eq_one_sub measurableSet_wfFirstOneBeforeZero, hfix]
  exact (tsub_pos_of_lt (ENNReal.ofReal_lt_one.mpr hy.2)).ne'

/-- For each interior initial frequency both reported conditional expectations
integrate finite calendar times. -/
theorem integrable_conditioned_calendar (c : Clock) {K y : ℝ} {P : Measure Path}
    (hP : IsWrightFisherDiffusionLaw y P) (hy : y ∈ Ioo 0 1)
    (hb : ∀ r : ℝ≥0, (c.symm r : ℝ) ≤ K*r) :
    let Q := P.map (timeChange c)
    Integrable (fun w => (wfFirstBoundaryTime w).toReal) (cond Q wfFirstOneBeforeZero) ∧
    Integrable (fun w => (wfFirstBoundaryTime w).toReal) (cond Q wfFirstOneBeforeZeroᶜ) := by
  let Q := P.map (timeChange c)
  have : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff
    (continuous_timeChange c).measurable.aemeasurable).mpr hP.isProbabilityMeasure
  have hfix : Q wfFirstOneBeforeZero = ENNReal.ofReal y := by
    change (P.map _) _ = _
    rw [Measure.map_apply (continuous_timeChange c).measurable measurableSet_wfFirstOneBeforeZero,
      fixation_preimage]
    exact hP.first_one_before_zero_probability
  have hpos : Q wfFirstOneBeforeZero ≠ 0 := by
    rw [hfix]
    exact (ENNReal.ofReal_pos.mpr hy.1).ne'
  have hpos' : Q wfFirstOneBeforeZeroᶜ ≠ 0 := by
    rw [prob_compl_eq_one_sub measurableSet_wfFirstOneBeforeZero, hfix]
    exact (tsub_pos_of_lt (ENNReal.ofReal_lt_one.mpr hy.2)).ne'
  have hi := integrable_calendar_boundary c hP hb
  exact ⟨hi.restrict.smul_measure (ENNReal.inv_ne_top.mpr hpos),
    hi.restrict.smul_measure (ENNReal.inv_ne_top.mpr hpos')⟩

/-- The reflected law in the loss formula is the canonical neutral law at the
complementary initial frequency. -/
theorem unique_complementary_law {y : ℝ} {P Q : Measure Path}
    (hP : IsWrightFisherDiffusionLaw y P) (hQ : IsWrightFisherDiffusionLaw (1 - y) Q) :
    Q = wfSMReflectLaw P := hQ.unique (reflected_neutral hP)

/-- Half the census clock is exactly Waxman's integrated inverse diploid census. -/
theorem paper_clock_at (N : ℝ → ℝ) (hN : IsSizeFunction (fun u => 2 * N u)) (t : ℝ≥0) :
    ((censusClock N hN) t : ℝ)/2 = ∫ u in (0 : ℝ)..t, (4*N u)⁻¹ := by
  change (∫ u in (0 : ℝ)..t, (2*N u)⁻¹)/2 = _
  have he : (fun u => (4*N u)⁻¹) = fun u => (2:ℝ)⁻¹ * (2*N u)⁻¹ := by
    funext u
    rw [mul_inv_rev, mul_inv_rev]
    ring
  rw [he, intervalIntegral.integral_const_mul]
  ring

/-- Conditional fixation, reflected conditional loss, and the unconditional
absorption mean on an arbitrary bounded positive census with a local drift
integral. The last factor of two converts diffusion time to Waxman's R. -/
theorem bounded_census_means (N : ℝ → ℝ) {B y : ℝ} {P : Measure Path}
    (hP : IsWrightFisherDiffusionLaw y P) (hB : 0 < B)
    (hp : ∀ u, 0 ≤ u → 0 < N u) (hb : ∀ u, 0 ≤ u → N u ≤ B)
    (hi : ∀ t, 0 ≤ t → IntervalIntegrable (fun u => (2 * N u)⁻¹) volume 0 t) :
    let c := censusClock N (sizeFunction_of_bounded N hB hp hb hi)
    let Q := P.map (timeChange c)
    Integrable (fun w => (wfFirstBoundaryTime w).toReal) Q ∧
    Q wfFirstOneBeforeZero = ENNReal.ofReal y ∧
    (∫ w, (wfFirstBoundaryTime w).toReal ∂cond Q wfFirstOneBeforeZero) =
      ∫ r, (calendarFromDrift c r : ℝ) ∂driftTimeLaw P ∧
    (∫ w, (wfFirstBoundaryTime w).toReal ∂cond Q wfFirstOneBeforeZeroᶜ) =
      ∫ r, (calendarFromDrift c r : ℝ) ∂driftTimeLaw (wfSMReflectLaw P) ∧
    (∫ w, (wfFirstBoundaryTime w).toReal ∂Q) =
      y * (∫ r, (calendarFromDrift c r : ℝ) ∂driftTimeLaw P) +
      (1-y) * (∫ r, (calendarFromDrift c r : ℝ) ∂driftTimeLaw (wfSMReflectLaw P)) := by
  let hN := sizeFunction_of_bounded N hB hp hb hi
  let c := censusClock N hN
  have hfinite := integrable_calendar_boundary c hP (inverse_bound N hB hN hp hb)
  refine ⟨hfinite, ?_, fixation_mean_inverse c hP, loss_mean_inverse c hP,
    unconditional_partition c hP hfinite⟩
  rw [Measure.map_apply (continuous_timeChange c).measurable measurableSet_wfFirstOneBeforeZero,
    fixation_preimage]
  exact hP.first_one_before_zero_probability

end Rhone.Statistics.NeutralFixationDriftClock
