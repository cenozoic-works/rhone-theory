/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Rhone.Diffusion.WrightFisher.GreenOccupation
public import Rhone.Diffusion.WrightFisher.Selection.MutationPathLimit
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Algebra.Polynomial.Div

/-!
# Selected stopped occupation entrance intensity

Source: durrett2008, “eq. (7.60), pp. 298–299”. -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Polynomial Filter Topology Set Probability
open scoped NNReal ENNReal BoundedContinuousFunction

/-- Source: durrett2008, “eq. (7.60), pp. 298–299”. -/
theorem wrightFisher_selected_compact_occupation_entrance_identity_exists
    (sigma a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (f : ℝ → ℝ) (hf : Continuous f) (hsupport : Function.support f ⊆ Set.Icc a b) :
    let h : ℝ → ℝ := kimuraFixationFn sigma
    let rho : ℝ → ℝ := fun y =>
      deriv h 0 * (1 - h y) / (y * (1 - y) * deriv h y)
    IntervalIntegrable (fun y => rho y * f y) volume 0 1 ∧
      ∃ P : ℝ → Measure C(ℝ≥0, ℝ),
        ∀ delta : ℝ, delta ∈ Set.Ioo (0 : ℝ) a →
          IsWrightFisherSelectionMutationDiffusionLaw sigma 0 0 delta (P delta) ∧
          Integrable (fun w => ∫ t in (0 : ℝ)..(wfFirstBoundaryTime w).toReal,
            f (w t.toNNReal)) (P delta) ∧
          (deriv h 0 / (2 * h delta)) *
              (∫ w, (∫ t in (0 : ℝ)..(wfFirstBoundaryTime w).toReal,
                f (w t.toNNReal)) ∂P delta) =
            ∫ y in (0 : ℝ)..1, rho y * f y := by
  classical
  dsimp only
  let h : ℝ → ℝ := kimuraFixationFn sigma
  let rho : ℝ → ℝ := fun y =>
    deriv h 0 * (1 - h y) / (y * (1 - y) * deriv h y)
  obtain ⟨hc, m, M, hm, hM, hg⟩ := kimuraFixationFn_geometry sigma
  have hdc : Continuous (deriv h) := (hc.deriv' (n := 1)).continuous
  have hnonzero : ∀ y ∈ Icc a b, y * (1 - y) * deriv h y ≠ 0 := by
    intro y hy
    have hy0 : 0 < y := lt_of_lt_of_le ha hy.1
    have hy1 : y < 1 := lt_of_le_of_lt hy.2 hb
    have hd : 0 < deriv h y := lt_of_lt_of_le hm (hg y ⟨hy0.le, hy1.le⟩).1
    exact (mul_pos (mul_pos hy0 (sub_pos.mpr hy1)) hd).ne'
  have hrhoc : ContinuousOn rho (Icc a b) := by
    exact (continuous_const.mul (continuous_const.sub hc.continuous)).continuousOn.div
      ((continuous_id.mul (continuous_const.sub continuous_id)).mul hdc).continuousOn
      hnonzero
  have hsupport' : Function.support (fun y => rho y * f y) ⊆ Icc a b := by
    intro y hy
    exact hsupport (show f y ≠ 0 from fun hz => hy (by simp [hz]))
  have hi : IntervalIntegrable (fun y => rho y * f y) volume 0 1 :=
    ((integrableOn_iff_integrable_of_support_subset hsupport').mp
      ((hrhoc.mul hf.continuousOn).integrableOn_Icc)).intervalIntegrable
  have hex (delta : ℝ) (hd : delta ∈ Icc (0 : ℝ) 1) :=
    wrightFisherSelectionMutationDiffusionLaw_exists sigma
      (theta1 := 0) (theta2 := 0) (by norm_num) (by norm_num) hd
  let P : ℝ → Measure C(ℝ≥0, ℝ) := fun delta =>
    if hd : delta ∈ Icc (0 : ℝ) 1 then Classical.choose (hex delta hd) else 0
  have hP (delta : ℝ) (hd : delta ∈ Icc (0 : ℝ) 1) :
      IsWrightFisherSelectionMutationDiffusionLaw sigma 0 0 delta (P delta) := by
    dsimp only [P]
    rw [dite_eq_left hd]
    exact Classical.choose_spec (hex delta hd)
  refine ⟨hi, P, ?_⟩
  intro delta hd
  have hd1 : delta < 1 := lt_trans hd.2 (lt_of_le_of_lt hab hb)
  have hLaw := hP delta ⟨hd.1.le, hd1.le⟩
  obtain ⟨hocc, hgreen⟩ := hLaw.integral_firstBoundaryTime_occupation_eq_green f hf
  refine ⟨hLaw, hocc, ?_⟩
  rw [hgreen, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro y hy
  by_cases hf0 : f y = 0
  · simp [hf0]
  · have hyab := hsupport hf0
    have hdy : delta ≤ y := hd.2.le.trans hyab.1
    dsimp only
    rw [min_eq_left hdy, max_eq_right hdy]
    have hdelta : h delta ≠ 0 :=
      (lt_of_lt_of_le (mul_pos hm hd.1) (hg delta ⟨hd.1.le, hd1.le⟩).2.2.1).ne'
    change (deriv h 0 / (2 * h delta)) *
      ((2 * h delta * (1 - h y)) / (y * (1 - y) * deriv h y) * f y) =
      rho y * f y
    dsimp only [rho]
    field_simp [hdelta, hnonzero y hyab]

/-- Source: durrett2008, “eq. (7.60), pp. 298–299”. -/
theorem wrightFisher_selected_compact_occupation_entrance_tendsto_exists
    (sigma a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (f : ℝ → ℝ) (hf : Continuous f) (hsupport : Function.support f ⊆ Set.Icc a b) :
    let h : ℝ → ℝ := kimuraFixationFn sigma
    let rho : ℝ → ℝ := fun y =>
      deriv h 0 * (1 - h y) / (y * (1 - y) * deriv h y)
    IntervalIntegrable (fun y => rho y * f y) volume 0 1 ∧
      ∃ P : ℝ → Measure C(ℝ≥0, ℝ),
        (∀ delta : ℝ, delta ∈ Set.Ioo (0 : ℝ) a →
          IsWrightFisherSelectionMutationDiffusionLaw sigma 0 0 delta (P delta) ∧
          Integrable (fun w => ∫ t in (0 : ℝ)..(wfFirstBoundaryTime w).toReal,
            f (w t.toNNReal)) (P delta)) ∧
        Filter.Tendsto
          (fun delta : ℝ => (deriv h 0 / (2 * h delta)) *
            (∫ w, (∫ t in (0 : ℝ)..(wfFirstBoundaryTime w).toReal,
              f (w t.toNNReal)) ∂P delta))
          (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)))
          (nhds (∫ y in (0 : ℝ)..1, rho y * f y)) := by
  classical
  dsimp only
  obtain ⟨hi, P, hP⟩ :=
    wrightFisher_selected_compact_occupation_entrance_identity_exists sigma a b ha hab hb
      f hf hsupport
  refine ⟨hi, P, ?_, ?_⟩
  · intro delta hd
    exact ⟨(hP delta hd).1, (hP delta hd).2.1⟩
  · apply tendsto_const_nhds.congr'
    have hpos : ∀ᶠ delta : ℝ in nhdsWithin 0 (Ioi 0), 0 < delta :=
      self_mem_nhdsWithin
    have hsmall : ∀ᶠ delta : ℝ in nhdsWithin 0 (Ioi 0), delta < a :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ha)
    filter_upwards [hpos, hsmall] with delta hd0 hda
    exact (hP delta ⟨hd0, hda⟩).2.2.symm

/-- Source: durrett2008, “Examples 7.37–7.38, eq. (7.61), p. 299”. -/
theorem kimura_occupation_entrance_density_eq (sigma y : ℝ)
    (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    let h : ℝ → ℝ := kimuraFixationFn sigma
    deriv h 0 * (1 - h y) / (y * (1 - y) * deriv h y) =
      if sigma = 0 then 1 / y else
        (1 - Real.exp (-2 * sigma * (1 - y))) /
          ((1 - Real.exp (-2 * sigma)) * y * (1 - y)) := by
  dsimp only
  by_cases hs : sigma = 0
  · subst sigma
    rw [ite_eq_left (rfl : (0 : ℝ) = 0)]
    simp only [kimuraFixationFn_zero_left, deriv_id'', one_mul]
    field_simp [hy.1.ne', (sub_pos.mpr hy.2).ne']
  · rw [ite_eq_right hs]
    have hd (z : ℝ) : HasDerivAt (kimuraFixationFn sigma)
        (2 * sigma * Real.exp (-(2 * sigma * z)) /
          (1 - Real.exp (-(2 * sigma)))) z := by
      rw [kimuraFixationFn_of_ne hs]
      unfold kimuraFixation
      have hl : HasDerivAt (fun y : ℝ => -(2 * sigma * y)) (-(2 * sigma)) z := by
        simpa using ((hasDerivAt_id z).const_mul (2 * sigma)).fun_neg
      convert ((hl.exp).const_sub 1).div_const
        (1 - Real.exp (-(2 * sigma))) using 1
      ring_nf
    have hD : 1 - Real.exp (-(2 * sigma)) ≠ 0 := by
      intro hz
      have he : Real.exp (-(2 * sigma)) = 1 := by linarith
      have he0 := (Real.exp_eq_one_iff _).mp he
      exact hs (by linarith)
    have he : Real.exp (-(2 * sigma)) =
        Real.exp (-(2 * sigma * y)) * Real.exp (-2 * sigma * (1 - y)) := by
      rw [← Real.exp_add]
      congr 1
      ring_nf
    rw [(hd 0).deriv, (hd y).deriv, kimuraFixationFn_of_ne hs]
    unfold kimuraFixation
    simp only [mul_zero, neg_zero, Real.exp_zero, mul_one]
    field_simp [hD, hs, (Real.exp_pos (-(2 * sigma * y))).ne', hy.1.ne',
      (sub_pos.mpr hy.2).ne']
    rw [he]
    ring_nf

/-- Source: durrett2008, “eq. (7.60), pp. 298–299”. -/
theorem wrightFisher_selected_polynomial_occupation_entrance_exists (sigma : ℝ) :
    let h : ℝ → ℝ := kimuraFixationFn sigma
    let rho : ℝ → ℝ := fun y =>
      deriv h 0 * (1 - h y) / (y * (1 - y) * deriv h y)
    ∃ P : ℝ → Measure C(ℝ≥0, ℝ),
      (∀ delta : ℝ, delta ∈ Set.Ioo (0 : ℝ) 1 →
        IsWrightFisherSelectionMutationDiffusionLaw sigma 0 0 delta (P delta)) ∧
      ∀ q : Polynomial ℝ, q.eval 0 = 0 →
        IntervalIntegrable (fun y => rho y * q.eval y) volume 0 1 ∧
        (∀ delta : ℝ, delta ∈ Set.Ioo (0 : ℝ) 1 →
          Integrable (fun w => ∫ t in (0 : ℝ)..(wfFirstBoundaryTime w).toReal,
            q.eval (w t.toNNReal)) (P delta)) ∧
        Filter.Tendsto
          (fun delta : ℝ => (deriv h 0 / (2 * h delta)) *
            (∫ w, (∫ t in (0 : ℝ)..(wfFirstBoundaryTime w).toReal,
              q.eval (w t.toNNReal)) ∂P delta))
          (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)))
          (nhds (∫ y in (0 : ℝ)..1, rho y * q.eval y)) := by
  classical
  dsimp only
  let h : ℝ → ℝ := kimuraFixationFn sigma
  let rho : ℝ → ℝ := fun y =>
    deriv h 0 * (1 - h y) / (y * (1 - y) * deriv h y)
  let K : ℝ → ℝ → ℝ := fun delta y =>
    deriv h 0 * h (min delta y) * (1 - h (max delta y)) /
      (h delta * (y * (1 - y) * deriv h y))
  obtain ⟨hc, m, M, hm, hM, hg⟩ := kimuraFixationFn_geometry sigma
  have hdc : Continuous (deriv h) := (hc.deriv' (n := 1)).continuous
  have hd0 : 0 < deriv h 0 := lt_of_lt_of_le hm (hg 0 (by simp)).1
  have hmon : MonotoneOn h (Icc (0 : ℝ) 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hc.continuous.continuousOn
      (hc.differentiable (by norm_num)).differentiableOn
      (fun y hy => hm.le.trans (hg y (interior_subset hy)).1)
  have hrange (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) : h y ∈ Icc (0 : ℝ) 1 := by
    refine ⟨(mul_nonneg hm.le hy.1).trans (hg y hy).2.2.1, ?_⟩
    have ht := (hg y hy).2.2.2.2.1
    have hn : 0 ≤ m * (1 - y) := mul_nonneg hm.le (sub_nonneg.mpr hy.2)
    linarith
  have hhpos (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) : 0 < h y :=
    (mul_pos hm hy.1).trans_le (hg y ⟨hy.1.le, hy.2.le⟩).2.2.1
  have hQpos (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) :
      0 < y * (1 - y) * deriv h y := by
    have hd := hm.trans_le (hg y ⟨hy.1.le, hy.2.le⟩).1
    exact mul_pos (mul_pos hy.1 (sub_pos.mpr hy.2)) hd
  have hrhom : Measurable rho := by
    exact ((measurable_const.mul (measurable_const.sub hc.continuous.measurable)).div
      ((measurable_id.mul (measurable_const.sub measurable_id)).mul hdc.measurable))
  have hKm (delta : ℝ) : Measurable (K delta) := by
    exact ((measurable_const.mul (hc.continuous.measurable.comp
      (measurable_const.min measurable_id))).mul
      (measurable_const.sub (hc.continuous.measurable.comp
        (measurable_const.max measurable_id)))).div
      (measurable_const.mul
        ((measurable_id.mul (measurable_const.sub measurable_id)).mul hdc.measurable))
  have hrhononneg (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) : 0 ≤ rho y :=
    div_nonneg (mul_nonneg hd0.le
      (sub_nonneg.mpr (hrange y ⟨hy.1.le, hy.2.le⟩).2)) (hQpos y hy).le
  have hrhobound (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) :
      rho y * y ≤ M ^ 2 / m := by
    have hyu : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
    have hy1 : 0 < 1 - y := sub_pos.mpr hy.2
    have hd := hm.trans_le (hg y hyu).1
    have hleft : 0 ≤ 1 - h y := sub_nonneg.mpr (hrange y hyu).2
    have hnum : deriv h 0 * (1 - h y) ≤ M ^ 2 * (1 - y) := by
      calc
        _ ≤ M * (M * (1 - y)) :=
          mul_le_mul (hg 0 (by simp)).2.1 (hg y hyu).2.2.2.2.2 hleft hM.le
        _ = _ := by ring
    calc
      rho y * y = deriv h 0 * (1 - h y) / ((1 - y) * deriv h y) := by
        dsimp only [rho]
        field_simp [hy.1.ne']
      _ ≤ (M ^ 2 * (1 - y)) / ((1 - y) * deriv h y) :=
        div_le_div_of_nonneg_right hnum (mul_pos hy1 hd).le
      _ ≤ (M ^ 2 * (1 - y)) / ((1 - y) * m) :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos hy1 hm)
          (mul_le_mul_of_nonneg_left (hg y hyu).1 hy1.le)
      _ = M ^ 2 / m := by field_simp [hy1.ne', hm.ne']
  have hKeq (delta y : ℝ) (hd : delta ∈ Ioo (0 : ℝ) 1)
      (hdy : delta ≤ y) : K delta y = rho y := by
    dsimp only [K, rho]
    rw [min_eq_left hdy, max_eq_right hdy]
    field_simp [(hhpos delta hd).ne']
  have hKbound (delta y : ℝ) (hd : delta ∈ Ioo (0 : ℝ) 1)
      (hy : y ∈ Ioo (0 : ℝ) 1) : K delta y ∈ Icc (0 : ℝ) (rho y) := by
    have hdu : delta ∈ Icc (0 : ℝ) 1 := ⟨hd.1.le, hd.2.le⟩
    have hyu : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
    by_cases hdy : delta ≤ y
    · rw [hKeq delta y hd hdy]
      exact ⟨hrhononneg y hy, le_rfl⟩
    · have hyd : y ≤ delta := (lt_of_not_ge hdy).le
      have hmono := hmon hyu hdu hyd
      dsimp only [K]
      rw [min_eq_right hyd, max_eq_left hyd]
      refine ⟨div_nonneg (by positivity [((hrange y hyu).1),
        (sub_nonneg.mpr (hrange delta hdu).2)])
        (mul_pos (hhpos delta hd) (hQpos y hy)).le, ?_⟩
      dsimp only [rho]
      apply (div_le_div_iff₀ (mul_pos (hhpos delta hd) (hQpos y hy)) (hQpos y hy)).2
      have hn : deriv h 0 * h y * (1 - h delta) ≤
          deriv h 0 * (1 - h y) * h delta := by
        have ht := mul_le_mul_of_nonneg_left hmono hd0.le
        nlinarith
      convert mul_le_mul_of_nonneg_right hn (hQpos y hy).le using 1; ring
  have hex (delta : ℝ) (hd : delta ∈ Icc (0 : ℝ) 1) :=
    wrightFisherSelectionMutationDiffusionLaw_exists sigma
      (theta1 := 0) (theta2 := 0) (by norm_num) (by norm_num) hd
  let P : ℝ → Measure C(ℝ≥0, ℝ) := fun delta =>
    if hd : delta ∈ Icc (0 : ℝ) 1 then Classical.choose (hex delta hd) else 0
  have hP (delta : ℝ) (hd : delta ∈ Ioo (0 : ℝ) 1) :
      IsWrightFisherSelectionMutationDiffusionLaw sigma 0 0 delta (P delta) := by
    dsimp only [P]
    rw [dite_eq_left ⟨hd.1.le, hd.2.le⟩]
    exact Classical.choose_spec (hex delta ⟨hd.1.le, hd.2.le⟩)
  refine ⟨P, hP, ?_⟩
  intro q hq
  obtain ⟨r, hr⟩ := Polynomial.X_dvd_iff.mpr
    (show q.coeff 0 = 0 from (Polynomial.coeff_zero_eq_eval_zero q).trans hq)
  have hfactor (y : ℝ) : q.eval y = y * r.eval y := by rw [hr]; simp
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (r.continuous.continuousOn (s := Icc (0 : ℝ) 1))
  have hqbound (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) : |q.eval y| ≤ |C| * y := by
    rw [hfactor, abs_mul, abs_of_nonneg hy.1, mul_comm]
    exact mul_le_mul_of_nonneg_right
      ((show |r.eval y| ≤ C from by simpa only [Real.norm_eq_abs] using hC y hy).trans
        (le_abs_self C)) hy.1
  let B : ℝ := (M ^ 2 / m) * |C|
  have hrhoqbound (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) :
      ‖rho y * q.eval y‖ ≤ B := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hrhononneg y hy)]
    calc
      _ ≤ rho y * (|C| * y) :=
        mul_le_mul_of_nonneg_left (hqbound y ⟨hy.1.le, hy.2.le⟩) (hrhononneg y hy)
      _ = (rho y * y) * |C| := by ring
      _ ≤ B := mul_le_mul_of_nonneg_right (hrhobound y hy) (abs_nonneg C)
  have hKqbound (delta y : ℝ) (hd : delta ∈ Ioo (0 : ℝ) 1)
      (hy : y ∈ Ioo (0 : ℝ) 1) : ‖K delta y * q.eval y‖ ≤ B := by
    calc
      _ = K delta y * |q.eval y| := by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hKbound delta y hd hy).1]
      _ ≤ rho y * |q.eval y| :=
        mul_le_mul_of_nonneg_right (hKbound delta y hd hy).2 (abs_nonneg _)
      _ = ‖rho y * q.eval y‖ := by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hrhononneg y hy)]
      _ ≤ B := hrhoqbound y hy
  have hi : IntervalIntegrable (fun y => rho y * q.eval y) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    apply Integrable.mono' (integrable_const B)
      (hrhom.mul q.continuous.measurable).aestronglyMeasurable.restrict
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    exact hrhoqbound y hy
  refine ⟨hi, ?_, ?_⟩
  · intro delta hd
    exact ((hP delta hd).integral_firstBoundaryTime_occupation_eq_green q.eval
      q.continuous).1
  · have hpos : ∀ᶠ delta : ℝ in nhdsWithin 0 (Ioi 0), 0 < delta := self_mem_nhdsWithin
    have hsmall : ∀ᶠ delta : ℝ in nhdsWithin 0 (Ioi 0), delta < 1 :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)
    have hlim : Tendsto (fun delta : ℝ =>
        ∫ y in Ioo (0 : ℝ) 1, K delta y * q.eval y)
        (nhdsWithin 0 (Ioi 0)) (nhds (∫ y in Ioo (0 : ℝ) 1, rho y * q.eval y)) := by
      apply tendsto_integral_filter_of_dominated_convergence (fun _ => B)
      · exact Eventually.of_forall fun delta =>
          ((hKm delta).mul q.continuous.measurable).aestronglyMeasurable.restrict
      · filter_upwards [hpos, hsmall] with delta hd0 hd1
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
        exact hKqbound delta y ⟨hd0, hd1⟩ hy
      · exact integrable_const B
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
        apply tendsto_const_nhds.congr'
        have hsmally : ∀ᶠ delta : ℝ in nhdsWithin 0 (Ioi 0), delta < y :=
          mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hy.1)
        filter_upwards [hpos, hsmall, hsmally] with delta hd0 hd1 hdy
        rw [hKeq delta y ⟨hd0, hd1⟩ hdy.le]
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
      at hlim
    apply hlim.congr'
    filter_upwards [hpos, hsmall] with delta hd0 hd1
    have hd : delta ∈ Ioo (0 : ℝ) 1 := ⟨hd0, hd1⟩
    rw [((hP delta hd).integral_firstBoundaryTime_occupation_eq_green q.eval
      q.continuous).2, ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro y hy
    change K delta y * q.eval y =
      (deriv h 0 / (2 * h delta)) *
        ((2 * h (min delta y) * (1 - h (max delta y))) /
          (y * (1 - y) * deriv h y) * q.eval y)
    dsimp only [K]
    field_simp [(hhpos delta hd).ne', (hQpos y hy).ne']

end Rhone.Diffusion
