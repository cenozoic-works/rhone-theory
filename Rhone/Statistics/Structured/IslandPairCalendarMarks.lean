/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.SpatialPairDesign.SecondMoments
public import Rhone.Statistics.Structured.IslandPairWatterson
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Probability.Kernel.Composition.Lemmas
public import Mathlib.Probability.Kernel.Composition.Prod

/-! # Clock change and terminal marks in a symmetric island genealogy -/

@[expose] public section

namespace Rhone.Statistics.IslandPairCalendarMarks

open MeasureTheory ProbabilityTheory Set Function
open Rhone.MarkovChain.Identifiability Rhone.Statistics.Identifiability
open scoped Topology
open scoped NNReal
open SpatialPairDesign

noncomputable def calendar (s : ℝ) : ℝ := s - min s 1 / 2

noncomputable def operational (t : ℝ) : ℝ := t + min t (1 / 2)

theorem continuous_calendar : Continuous calendar := by
  unfold calendar
  fun_prop

theorem calendar_inverse (t : ℝ) : calendar (operational t) = t := by
  by_cases ht : t ≤ 1 / 2
  · have h : t + t ≤ 1 := by linarith
    rw [operational, min_eq_left ht, calendar, min_eq_left h]
    ring
  · have h : 1 ≤ t + 1 / 2 := by linarith
    rw [operational, min_eq_right (le_of_not_ge ht), calendar, min_eq_right h]
    ring

theorem strictMono_calendar : StrictMono calendar := by
  intro x y hxy
  unfold calendar
  rcases le_or_gt y 1 with hy | hy
  · rw [min_eq_left hy, min_eq_left (hxy.le.trans hy)]
    linarith
  · rw [min_eq_right hy.le]
    rcases le_or_gt x 1 with hx | hx
    · rw [min_eq_left hx]
      linarith
    · rw [min_eq_right hx.le]
      linarith

noncomputable def chronologicalPairLaw (k : ℕ) (c q : ℝ) (i : Fin 2) : Measure ℝ :=
  (pairLaw k c q i).map calendar

theorem chronological_tail (k : ℕ) (c q : ℝ) (i : Fin 2) (t : ℝ) :
    chronologicalPairLaw k c q i (Ioi t) = pairLaw k c q i (Ioi (operational t)) := by
  rw [chronologicalPairLaw, Measure.map_apply continuous_calendar.measurable measurableSet_Ioi]
  congr 1
  ext s
  change t < calendar s ↔ operational t < s
  simpa only [calendar_inverse] using
    (show calendar (operational t) < calendar s ↔ operational t < s from strictMono_calendar.lt_iff_lt)

theorem pair_tail (k : ℕ) {c q : ℝ} (hc : 0 < c) (hq : 0 < q)
    (i : Fin 2) {s : ℝ} (hs : 0 ≤ s) :
    (pairLaw k c q i (Ioi s)).toReal = flowOutput (pairGenerator k c q) i (fun _ => 1) 0 s := by
  let Q := pairGenerator k c q
  have hQ := pairGenerator_metzler k hq.le (c := c)
  have hr := pair_rows_nonpos k (q := q) hc.le
  have hD (t : ℝ) (ht : s < t) : 0 ≤ flowOutput Q i (exitRate Q) 0 t :=
    firstExit_density_nonneg Q hQ hr i (hs.trans ht.le)
  have hlim := (pair_survival_tendsto_zero k hc hq i).const_sub 1
  have hint := integrableOn_Ioi_deriv_of_nonneg' (a := s)
    (fun t _ => exitCDF_hasDerivAt Q i t) hD hlim
  have hvalue := integral_Ioi_of_hasDerivAt_of_nonneg' (a := s)
    (fun t _ => exitCDF_hasDerivAt Q i t) hD hlim
  unfold pairLaw firstExitLaw
  rw [withDensity_apply _ measurableSet_Ioi, Measure.restrict_restrict_of_subset (Ioi_subset_Ioi hs)]
  rw [← ofReal_integral_eq_lintegral_ofReal hint,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact hD t ht))]
  linarith
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact hD t ht

theorem chronological_flow_tail (k : ℕ) {c q : ℝ} (hc : 0 < c) (hq : 0 < q)
    (i : Fin 2) {t : ℝ} (ht : 0 ≤ t) :
    (chronologicalPairLaw k c q i (Ioi t)).toReal =
      flowOutput (pairGenerator k c q) i (fun _ => 1) 0 (operational t) := by
  rw [chronological_tail]
  apply pair_tail k hc hq i
  exact add_nonneg ht (le_min ht (by norm_num))

noncomputable def countKernel (θ : ℝ≥0) : Kernel ℝ ℕ where
  toFun t := poissonMeasure (θ * Real.toNNReal t)
  measurable' := Rhone.Probability.measurable_poissonMeasure.comp
    (measurable_const.mul continuous_real_toNNReal.measurable)

instance (θ : ℝ≥0) : IsMarkovKernel (countKernel θ) :=
  ⟨fun _ => by change IsProbabilityMeasure (poissonMeasure _); infer_instance⟩

noncomputable def terminalMarks (θ : ℝ≥0) : Kernel ℝ (ℕ × ℕ) :=
  (countKernel (θ / 2)).prod (countKernel (θ / 2))

instance (θ : ℝ≥0) : IsMarkovKernel (terminalMarks θ) := by
  unfold terminalMarks
  infer_instance

theorem terminal_sum (θ : ℝ≥0) :
    (terminalMarks θ).map (fun p => p.1 + p.2) = countKernel θ := by
  ext t : 1
  rw [Kernel.map_apply _ (by fun_prop), terminalMarks, Kernel.prod_apply]
  change ((poissonMeasure ((θ / 2) * Real.toNNReal t)).prod
      (poissonMeasure ((θ / 2) * Real.toNNReal t))).map (fun p => p.1 + p.2) =
      poissonMeasure (θ * Real.toNNReal t)
  let a := (θ / 2) * Real.toNNReal t
  have h : ((poissonMeasure a).prod (poissonMeasure a)).map (fun p : ℕ × ℕ => p.1 + p.2) =
      poissonMeasure (a + a) := poissonMeasure_conv_poissonMeasure a a
  rw [h]
  congr 1
  apply NNReal.eq
  simp [a]
  ring

noncomputable def calendarMarkedPairLaw (k : ℕ) (c q : ℝ) (i : Fin 2) (θ : ℝ≥0) :
    Measure (ℝ × ℕ) := chronologicalPairLaw k c q i ⊗ₘ countKernel θ

theorem pair_count_integral (ρ : Measure ℝ) [SFinite ρ] (θ : ℝ≥0)
    (hpos : ∀ᵐ t ∂ρ, 0 ≤ t) (hi : Integrable id ρ) :
    (∫ z : ℝ × ℕ, (z.2 : ℝ) ∂(ρ ⊗ₘ countKernel θ)) = (θ : ℝ) * ∫ t, t ∂ρ := by
  have hp (t : ℝ) : (∫ n : ℕ, (n : ℝ) ∂countKernel θ t) = (θ : ℝ) * ↑(Real.toNNReal t) := by
    exact Rhone.Probability.poisson_integral_count _
  have hEq : (fun t : ℝ => (θ : ℝ) * ↑(Real.toNNReal t)) =ᵐ[ρ] fun t => (θ : ℝ) * t := by
    filter_upwards [hpos] with t ht
    simp [Real.toNNReal_of_nonneg ht]
  have hprod : Integrable (fun z : ℝ × ℕ => (z.2 : ℝ)) (ρ ⊗ₘ countKernel θ) := by
    apply (Measure.integrable_compProd_iff (by fun_prop)).mpr
    refine ⟨Filter.Eventually.of_forall fun _ => Rhone.Probability.poisson_integrable_count _, ?_⟩
    simp_rw [Real.norm_natCast, hp]
    exact (hi.const_mul _).congr hEq.symm
  rw [Measure.integral_compProd hprod]
  simp_rw [hp]
  rw [integral_congr_ae hEq, integral_const_mul]

noncomputable def calendarTerminalLaw (k : ℕ) (c q : ℝ) (i : Fin 2) (θ : ℝ≥0) :
    Measure (ℝ × (ℕ × ℕ)) := chronologicalPairLaw k c q i ⊗ₘ terminalMarks θ

theorem chronologicalPair_probability (k : ℕ) {c q : ℝ}
    (hc : 0 < c) (hq : 0 < q) (i : Fin 2) : IsProbabilityMeasure (chronologicalPairLaw k c q i) := by
  exact (Measure.isProbabilityMeasure_map_iff continuous_calendar.measurable.aemeasurable).2
    (pair_law_probability k hc hq i)

theorem calendarMarked_eq_terminal_sum (k : ℕ) {c q : ℝ}
    (hc : 0 < c) (hq : 0 < q) (i : Fin 2) (θ : ℝ≥0) :
    (calendarTerminalLaw k c q i θ).map (Prod.map id (fun p => p.1 + p.2)) =
      calendarMarkedPairLaw k c q i θ := by
  let := chronologicalPair_probability k hc hq i
  rw [calendarTerminalLaw, ← Measure.compProd_map (by fun_prop), terminal_sum]
  rfl

private theorem calendar_nonnegative {s : ℝ} (hs : 0 ≤ s) : 0 ≤ calendar s := by
  unfold calendar
  have h := min_le_left s 1
  linarith

theorem chronologicalPair_nonnegative (k : ℕ) (c q : ℝ) (i : Fin 2) :
    ∀ᵐ t ∂chronologicalPairLaw k c q i, 0 ≤ t := by
  unfold chronologicalPairLaw
  apply (ae_map_iff continuous_calendar.measurable.aemeasurable
    (show MeasurableSet {t : ℝ | 0 ≤ t} from measurableSet_le measurable_const measurable_id)).2
  filter_upwards [pair_law_positive_support k c q i] with s hs
  exact calendar_nonnegative hs.le

theorem pair_integrable (k : ℕ) {c q : ℝ} (hc : 0 < c) (hq : 0 < q) (i : Fin 2) :
    Integrable id (pairLaw k c q i) := by
  by_contra h
  have hz : (∫ t, t ∂pairLaw k c q i) = 0 := integral_undef h
  rw [pairLaw_integral k hc hq i] at hz
  have hp : 0 < Identifiability.pairMeanPotential k c q i := by
    fin_cases i <;> simp [Identifiability.pairMeanPotential] <;> positivity
  exact hp.ne' hz

theorem calendar_integrable (k : ℕ) {c q : ℝ} (hc : 0 < c) (hq : 0 < q) (i : Fin 2) :
    Integrable calendar (pairLaw k c q i) := by
  apply (pair_integrable k hc hq i).mono' continuous_calendar.measurable.aestronglyMeasurable
  filter_upwards [pair_law_positive_support k c q i] with s hs
  rw [Real.norm_of_nonneg (calendar_nonnegative hs.le)]
  change calendar s ≤ s
  unfold calendar
  have : 0 ≤ min s 1 := le_min hs.le zero_le_one
  linarith

theorem chronological_integrable (k : ℕ) {c q : ℝ} (hc : 0 < c) (hq : 0 < q) (i : Fin 2) :
    Integrable id (chronologicalPairLaw k c q i) := by
  rw [chronologicalPairLaw, integrable_map_measure measurable_id.aestronglyMeasurable
    continuous_calendar.measurable.aemeasurable]
  exact calendar_integrable k hc hq i

theorem chronological_mean_eq_flow (k : ℕ) {c q : ℝ} (hc : 0 < c) (hq : 0 < q) (i : Fin 2) :
    (∫ s, s ∂chronologicalPairLaw k c q i) =
      ∫ t in Ioi 0, flowOutput (pairGenerator k c q) i (fun _ => 1) 0 (operational t) := by
  calc
    _ = ∫ t in Ioi 0, (chronologicalPairLaw k c q i (Ioi t)).toReal :=
      (chronological_integrable k hc hq i).integral_eq_integral_meas_lt
        (chronologicalPair_nonnegative k c q i)
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      exact chronological_flow_tail k hc hq i ht.le

noncomputable def lengthBeforeMRCA (t : ℝ) : ℝ := t * 2

theorem chronological_length_eq_flow (k : ℕ) {c q : ℝ} (hc : 0 < c) (hq : 0 < q) (i : Fin 2) :
    (∫ t, lengthBeforeMRCA t ∂chronologicalPairLaw k c q i) =
      2 * ∫ t in Ioi 0, flowOutput (pairGenerator k c q) i (fun _ => 1) 0 (operational t) := by
  simp only [lengthBeforeMRCA, integral_mul_const]
  rw [chronological_mean_eq_flow k hc hq i, mul_comm]

theorem homogeneous_length_mean (k : ℕ) {c q : ℝ} (hc : 0 < c) (hq : 0 < q) (i : Fin 2) :
    (∫ t, lengthBeforeMRCA t ∂pairLaw k c q i) = 2 * pairMeanPotential k c q i := by
  simp only [lengthBeforeMRCA, integral_mul_const, pairLaw_integral k hc hq i, mul_comm]

theorem homogeneous_length_variance_same (k : ℕ) {c q : ℝ} (hc : 0 < c) (hq : 0 < q) :
    variance lengthBeforeMRCA (pairLaw k c q 0) =
      4 * (((k : ℝ) + 2) ^ 2 / c ^ 2 + ((k : ℝ) + 1) / (c * q)) := by
  rw [show lengthBeforeMRCA = (fun t : ℝ => 2 * t) by ext t; simp [lengthBeforeMRCA, mul_comm]]
  rw [variance_const_mul, pairLaw_variance_same k hc hq]
  ring

theorem homogeneous_length_variance_different (k : ℕ) {c q : ℝ} (hc : 0 < c) (hq : 0 < q) :
    variance lengthBeforeMRCA (pairLaw k c q 1) =
      4 * (((k : ℝ) + 2) ^ 2 / c ^ 2 + ((k : ℝ) + 1) / (c * q) + 1 / (4 * q ^ 2)) := by
  rw [show lengthBeforeMRCA = (fun t : ℝ => 2 * t) by ext t; simp [lengthBeforeMRCA, mul_comm]]
  rw [variance_const_mul, pairLaw_variance_different k hc hq]
  ring

theorem calendarMarked_mean (k : ℕ) {c q : ℝ} (hc : 0 < c) (hq : 0 < q) (i : Fin 2) (θ : ℝ≥0) :
    (∫ z : ℝ × ℕ, (z.2 : ℝ) ∂calendarMarkedPairLaw k c q i θ) =
      (θ : ℝ) * ∫ s, calendar s ∂pairLaw k c q i := by
  let := chronologicalPair_probability k hc hq i
  unfold calendarMarkedPairLaw
  rw [pair_count_integral _ θ (chronologicalPair_nonnegative k c q i) (chronological_integrable k hc hq i)]
  congr 1
  exact integral_map continuous_calendar.measurable.aemeasurable measurable_id.aestronglyMeasurable

theorem calendar_bounds (k : ℕ) {c q : ℝ} (hc : 0 < c) (hq : 0 < q) (i : Fin 2) :
    Identifiability.pairMeanPotential k c q i - 1 / 2 ≤ (∫ s, calendar s ∂pairLaw k c q i) ∧
      (∫ s, calendar s ∂pairLaw k c q i) < Identifiability.pairMeanPotential k c q i := by
  let ρ := pairLaw k c q i
  let _ : IsProbabilityMeasure ρ := pair_law_probability k hc hq i
  have ht : Integrable (fun s : ℝ => s) ρ := pair_integrable k hc hq i
  have hC := calendar_integrable k hc hq i
  have hmean := pairLaw_integral k hc hq i
  have hbound (s : ℝ) : s - 1 / 2 ≤ calendar s := by
    unfold calendar
    have h := min_le_right s 1
    linarith
  have hl : (∫ s, s - 1 / 2 ∂ρ) ≤ ∫ s, calendar s ∂ρ :=
    integral_mono (ht.sub (integrable_const _)) hC hbound
  have hsub : (∫ s, s - (1 / 2 : ℝ) ∂ρ) = Identifiability.pairMeanPotential k c q i - 1 / 2 := by
    rw [integral_sub ht (integrable_const _), integral_const, probReal_univ, one_smul]
    exact congrArg (fun x : ℝ => x - 1 / 2) hmean
  rw [hsub] at hl
  refine ⟨hl, ?_⟩
  rw [← hmean]
  have hlt : ∀ᵐ s ∂ρ, calendar s < s := by
    filter_upwards [pair_law_positive_support k c q i] with s hs
    unfold calendar
    have h : 0 < min s 1 := lt_min hs zero_lt_one
    linarith
  refine lt_of_le_of_ne (integral_mono_ae hC ht (hlt.mono fun _ h => h.le)) ?_
  intro hEq
  have h := (integral_eq_iff_of_ae_le hC ht (hlt.mono fun _ h => h.le)).mp hEq
  have hf : ∀ᵐ s ∂ρ, False := by
    filter_upwards [hlt, h] with s hsl hse
    exact hsl.ne hse
  have hz := ae_iff.mp hf
  simp at hz

theorem calendar_mean_bounds :
    3 / 2 ≤ (∫ z : ℝ × ℕ, (z.2 : ℝ) ∂calendarMarkedPairLaw 0 1 (1 / 2) 0 1) ∧
      (∫ z : ℝ × ℕ, (z.2 : ℝ) ∂calendarMarkedPairLaw 0 1 (1 / 2) 0 1) < 2 := by
  rw [calendarMarked_mean 0 one_pos (by norm_num)]
  have h := calendar_bounds 0 (c := 1) (q := 1 / 2) one_pos (by norm_num) 0
  norm_num [Identifiability.pairMeanPotential] at h ⊢
  exact ⟨by linarith [h.1], h.2⟩

theorem calendar_pairwise_refutation :
    (∫ z : ℝ × ℕ, (z.2 : ℝ) ∂calendarMarkedPairLaw 0 1 (1 / 2) 0 1) ≠ 1 := by
  have h := calendar_mean_bounds.1
  intro he
  rw [he] at h
  norm_num at h

theorem calendar_watterson_refutation :
    (∫ z : ℝ × ℕ, IslandPairWatterson.pairEstimator z.2
      ∂calendarMarkedPairLaw 0 1 (1 / 2) 0 1) ≠ 1 := by
  simpa only [IslandPairWatterson.pairEstimator_eq] using calendar_pairwise_refutation

theorem operational_marked_mean_eq :
    (∫ z : ℝ × ℕ, (z.2 : ℝ) ∂(pairLaw 0 1 (1 / 2) 0 ⊗ₘ countKernel 1)) = 2 := by
  let := pair_law_probability 0 (c := 1) (q := 1 / 2) one_pos (by norm_num) 0
  rw [pair_count_integral _ _ ((pair_law_positive_support 0 1 (1 / 2) 0).mono fun _ h => h.le)
    (pair_integrable 0 one_pos (by norm_num) 0),
    pairLaw_integral 0 one_pos (by norm_num) 0]
  norm_num [Identifiability.pairMeanPotential]

end Rhone.Statistics.IslandPairCalendarMarks
