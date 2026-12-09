/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Semicontinuity.Basic

/-! # Variational tests for finite-measure relative entropy -/

@[expose] public section

namespace Rhone.Probability

open Filter MeasureTheory InformationTheory Topology
open scoped ENNReal

theorem linearExp_le_klFun {r : ℝ} (hr : 0 ≤ r) (a : ℝ) :
    r * a - (Real.exp a - 1) ≤ klFun r := by
  by_cases hz : r = 0
  · subst r
    simp [klFun, show 0 ≤ Real.exp a from Real.exp_nonneg _]
  have hp : 0 < r := lt_of_le_of_ne hr (Ne.symm hz)
  have hl := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos a) hp)
  rw [Real.log_div (Real.exp_ne_zero _) hz, Real.log_exp] at hl
  have h := mul_le_mul_of_nonneg_right hl hr
  simp only [sub_mul, div_mul_cancel₀ _ hz, one_mul] at h
  unfold klFun
  linarith

variable {Ω : Type*} [MeasurableSpace Ω]

noncomputable def klTest (μ ν : Measure Ω) (f : Ω → ℝ) : ℝ :=
  (∫ x, f x ∂μ) - ∫ x, Real.exp (f x) - 1 ∂ν

private theorem integrable_exp_sub_one_of_bound (ν : Measure Ω) [IsFiniteMeasure ν]
    {f : Ω → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    Integrable (fun x => Real.exp (f x) - 1) ν := by
  have he : Measurable (fun x => Real.exp (f x) - 1) := (Real.measurable_exp.comp hf).sub_const _
  refine (integrable_const (Real.exp C + 1)).mono' he.aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  apply (norm_sub_le _ _).trans
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), norm_one]
  exact add_le_add_left (Real.exp_le_exp.mpr (le_abs_self _ |>.trans (hC x))) _

private theorem integrable_rnDeriv_mul_of_bound (μ ν : Measure Ω) [IsFiniteMeasure μ]
    {f : Ω → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    Integrable (fun x => (μ.rnDeriv ν x).toReal * f x) ν := by
  have hr : Integrable (fun x => (μ.rnDeriv ν x).toReal) ν :=
    Measure.integrable_toReal_rnDeriv
  have hprod : Measurable (fun x => (μ.rnDeriv ν x).toReal * f x) :=
    ((Measure.measurable_rnDeriv _ _).ennreal_toReal).mul hf
  refine (hr.mul_const C).mono' hprod.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [norm_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_left (hC x) ENNReal.toReal_nonneg

theorem ofReal_klTest_le_klDiv (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f : Ω → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    ENNReal.ofReal (klTest μ ν f) ≤ klDiv μ ν := by
  by_cases hμν : μ ≪ ν
  swap
  · rw [klDiv_of_not_ac hμν]
    exact le_top
  by_cases hi : Integrable (llr μ ν) μ
  swap
  · rw [klDiv_of_not_integrable hi]
    exact le_top
  rw [klDiv_eq_integral_klFun, ite_eq_left ⟨hμν, hi⟩]
  apply ENNReal.ofReal_le_ofReal
  have hfun := (integrable_klFun_rnDeriv_iff hμν).2 hi
  have hm := integrable_rnDeriv_mul_of_bound μ ν hf hC
  rw [klTest, ← integral_toReal_rnDeriv_mul hμν,
    ← integral_sub hm (integrable_exp_sub_one_of_bound ν hf hC)]
  exact integral_mono (hm.sub (integrable_exp_sub_one_of_bound ν hf hC)) hfun
    (fun _ => linearExp_le_klFun ENNReal.toReal_nonneg _)

theorem absolutelyContinuous_of_bounded_klTests
    (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {B : ℝ≥0∞} (hB : B ≠ ∞)
    (h : ∀ f : Ω → ℝ, Measurable f → (∃ C, ∀ x, ‖f x‖ ≤ C) →
      ENNReal.ofReal (klTest μ ν f) ≤ B) :
    μ ≪ ν := by
  classical
  refine Measure.AbsolutelyContinuous.mk fun s hs hνs => ?_
  by_contra hμs
  have hp : 0 < μ.real s := ENNReal.toReal_pos hμs (measure_ne_top _ _)
  obtain ⟨n, hn⟩ := exists_nat_gt (B.toReal / μ.real s)
  let f : Ω → ℝ := s.indicator (fun _ => (n : ℝ))
  have hf : Measurable f := measurable_const.indicator hs
  have hb : ∀ x, ‖f x‖ ≤ n := by
    intro x
    by_cases hx : x ∈ s <;> simp [f, hx]
  have hνae : ∀ᵐ x ∂ν, x ∉ s := by
    apply ae_iff.2
    simpa only [not_not, Set.ofPred_mem_eq] using hνs
  have he : (∫ x, Real.exp (f x) - 1 ∂ν) = 0 := by
    calc
      _ = ∫ _ : Ω, (0 : ℝ) ∂ν :=
        integral_congr_ae (hνae.mono fun x hx => by simp [f, hx])
      _ = 0 := integral_zero _ _
  have ht : klTest μ ν f = μ.real s * n := by
    rw [klTest, he, sub_zero]
    change (∫ x, s.indicator (fun _ => (n : ℝ)) x ∂μ) = _
    rw [integral_indicator hs, setIntegral_const, smul_eq_mul]
  have hbound := ENNReal.toReal_mono hB (h f hf ⟨n, hb⟩)
  rw [ht, ENNReal.toReal_ofReal (mul_nonneg hp.le (Nat.cast_nonneg n))] at hbound
  exact (not_lt_of_ge hbound) (by
    have hr := (div_lt_iff₀ hp).mp hn
    simpa only [mul_comm] using hr)

private noncomputable def entropyCap (b r : ℝ) : ℝ :=
  max b⁻¹ (min b r)

private theorem entropyCap_bounds {b : ℝ} (hb : 1 ≤ b) (r : ℝ) :
    b⁻¹ ≤ entropyCap b r ∧ entropyCap b r ≤ b := by
  have hpos : 0 < b := zero_lt_one.trans_le hb
  have hi : b⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb
  exact ⟨le_max_left _ _, max_le (hi.trans hb) (min_le_left _ _)⟩

private theorem entropyCap_score_nonneg {b r : ℝ} (hb : 1 ≤ b) :
    0 ≤ r * Real.log (entropyCap b r) - (entropyCap b r - 1) := by
  have hpos : 0 < b := zero_lt_one.trans_le hb
  have hcap : 0 < entropyCap b r := (inv_pos.mpr hpos).trans_le (entropyCap_bounds hb r).1
  have hproduct : 0 ≤ (r - entropyCap b r) * Real.log (entropyCap b r) := by
    by_cases hl : r ≤ b⁻¹
    · have he : entropyCap b r = b⁻¹ := by
        unfold entropyCap
        exact max_eq_left ((min_le_right _ _).trans hl)
      rw [he]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hl)
        (Real.log_nonpos (inv_pos.mpr hpos).le (inv_le_one_of_one_le₀ hb))
    by_cases hu : b ≤ r
    · have he : entropyCap b r = b := by
        unfold entropyCap
        rw [min_eq_left hu, max_eq_right ((inv_le_one_of_one_le₀ hb).trans hb)]
      rw [he]
      exact mul_nonneg (sub_nonneg.mpr hu) (Real.log_nonneg hb)
    · have he : entropyCap b r = r := by
        simp only [entropyCap, min_eq_right (le_of_not_ge hu),
          max_eq_right (le_of_not_ge hl)]
      simp only [he, sub_self, zero_mul, le_refl]
  have hkl := klFun_nonneg hcap.le
  unfold klFun at hkl
  linarith [hproduct, hkl]

private theorem tendsto_entropyCap_score {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun n : ℕ => r * Real.log (entropyCap ((n : ℝ) + 1) r) -
      (entropyCap ((n : ℝ) + 1) r - 1)) atTop (𝓝 (klFun r)) := by
  by_cases hzero : r = 0
  · subst r
    have he (n : ℕ) : entropyCap ((n : ℝ) + 1) 0 = ((n : ℝ) + 1)⁻¹ := by
      unfold entropyCap
      have hn : 0 ≤ (n : ℝ) + 1 := by positivity
      exact max_eq_left ((min_le_right _ _).trans (inv_nonneg.mpr hn))
    simp only [he, zero_mul, zero_sub, klFun, zero_add]
    have ht : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa only [one_div] using (show
        Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) from
          tendsto_one_div_add_atTop_nhds_zero_nat)
    convert (tendsto_const_nhds (x := (1 : ℝ))).sub ht using 1
    funext n
    ring
  have hp : 0 < r := lt_of_le_of_ne hr (Ne.symm hzero)
  have hb : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  apply tendsto_const_nhds.congr'
  filter_upwards [hb.eventually_ge_atTop (max r r⁻¹)] with n hn
  have h₁ : r ≤ (n : ℝ) + 1 := (le_max_left _ _).trans hn
  have h₂ : ((n : ℝ) + 1)⁻¹ ≤ r :=
    (inv_le_comm₀ (by positivity) hp).2 ((le_max_right _ _).trans hn)
  simp only [entropyCap, min_eq_right h₁, max_eq_right h₂, klFun]
  ring

theorem klDiv_le_of_bounded_klTests (μ ν : Measure Ω)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (B : ℝ≥0∞)
    (h : ∀ f : Ω → ℝ, Measurable f → (∃ C, ∀ x, ‖f x‖ ≤ C) →
      ENNReal.ofReal (klTest μ ν f) ≤ B) :
    klDiv μ ν ≤ B := by
  by_cases hB : B = ∞
  · simp [hB]
  have hac := absolutelyContinuous_of_bounded_klTests μ ν hB h
  let r (x : Ω) := (μ.rnDeriv ν x).toReal
  have hr : Measurable r := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  let b (n : ℕ) : ℝ := (n : ℝ) + 1
  have hb (n : ℕ) : 1 ≤ b n := by
    dsimp [b]
    exact le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hpos (n : ℕ) (x : Ω) : 0 < entropyCap (b n) (r x) :=
    (inv_pos.mpr (zero_lt_one.trans_le (hb n))).trans_le (entropyCap_bounds (hb n) _).1
  let f (n : ℕ) (x : Ω) := Real.log (entropyCap (b n) (r x))
  have hf (n : ℕ) : Measurable (f n) :=
    Real.measurable_log.comp (measurable_const.max (measurable_const.min hr))
  have hfB (n : ℕ) (x : Ω) : ‖f n x‖ ≤ Real.log (b n) := by
    rw [Real.norm_eq_abs, abs_le]
    have hlow := Real.log_le_log (inv_pos.mpr (zero_lt_one.trans_le (hb n)))
      (entropyCap_bounds (hb n) (r x)).1
    rw [Real.log_inv] at hlow
    exact ⟨hlow, Real.log_le_log (hpos n x) (entropyCap_bounds (hb n) _).2⟩
  let score (n : ℕ) (x : Ω) := r x * f n x - (Real.exp (f n x) - 1)
  have hs (n : ℕ) : Measurable (score n) :=
    (hr.mul (hf n)).sub ((Real.measurable_exp.comp (hf n)).sub_const _)
  have hscore (n : ℕ) (x : Ω) :
      score n x = r x * Real.log (entropyCap (b n) (r x)) - (entropyCap (b n) (r x) - 1) := by
    simp only [score, f, Real.exp_log (hpos n x)]
  have hn (n : ℕ) (x : Ω) : 0 ≤ score n x := by
    rw [hscore]
    exact entropyCap_score_nonneg (hb n)
  have hl (x : Ω) : Tendsto (fun n => ENNReal.ofReal (score n x)) atTop
      (𝓝 (ENNReal.ofReal (klFun (r x)))) := by
    simp_rw [hscore]
    exact (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_entropyCap_score
      (r := r x) ENNReal.toReal_nonneg)
  have hint (n : ℕ) :
      ∫⁻ x, ENNReal.ofReal (score n x) ∂ν ≤ B := by
    have hi := integrable_rnDeriv_mul_of_bound μ ν (hf n) (hfB n)
    have hj := integrable_exp_sub_one_of_bound ν (hf n) (hfB n)
    have hsI : Integrable (score n) ν := hi.sub hj
    rw [← ofReal_integral_eq_lintegral_ofReal hsI (Eventually.of_forall (hn n))]
    have he : (∫ x, score n x ∂ν) = klTest μ ν (f n) := by
      calc
        _ = (∫ x, (μ.rnDeriv ν x).toReal * f n x ∂ν) -
            ∫ x, Real.exp (f n x) - 1 ∂ν := integral_sub hi hj
        _ = _ := by rw [klTest, integral_toReal_rnDeriv_mul hac]
    rw [he]
    exact h (f n) (hf n) ⟨_, hfB n⟩
  have hFatou := lintegral_liminf_le (μ := ν)
    (f := fun n x => ENNReal.ofReal (score n x)) (u := atTop)
    (fun n => (hs n).ennreal_ofReal)
  simp_rw [(hl _).liminf_eq] at hFatou
  rw [klDiv_eq_lintegral_klFun_of_ac hac]
  exact hFatou.trans (liminf_le_of_frequently_le' (Frequently.of_forall hint))

private theorem norm_exp_sub_le_of_upper {a b C : ℝ} (ha : a ≤ C) (hb : b ≤ C) :
    ‖Real.exp a - Real.exp b‖ ≤ Real.exp C * ‖a - b‖ := by
  have bound (a b : ℝ) (hba : b ≤ a) (ha : a ≤ C) :
      ‖Real.exp a - Real.exp b‖ ≤ Real.exp C * ‖a - b‖ := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (b - a)) (Real.exp_nonneg a)
    rw [mul_add, mul_one, ← Real.exp_add, show a + (b - a) = b by ring] at h
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hba)),
      Real.norm_of_nonneg (sub_nonneg.mpr hba)]
    exact (show Real.exp a - Real.exp b ≤ Real.exp a * (a - b) by linarith).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ha) (sub_nonneg.mpr hba))
  rcases le_total b a with h | h
  · exact bound a b h ha
  · simpa only [norm_sub_rev] using bound b a h hb

section Topology

variable [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]

private theorem exists_continuous_klTest_approx
    (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f : Ω → ℝ} (hf : Measurable f) {C ε : ℝ} (hC₀ : 0 ≤ C)
    (hC : ∀ x, ‖f x‖ ≤ C) (hε : 0 < ε) :
    ∃ g : Ω → ℝ, Continuous g ∧ ‖klTest μ ν f - klTest μ ν g‖ ≤ (1 + Real.exp C) * ε := by
  let κ := μ + ν
  have hint (m : Measure Ω) [IsFiniteMeasure m] {r : Ω → ℝ} (hr : Measurable r)
      (hb : ∀ x, ‖r x‖ ≤ C) : Integrable r m :=
    (integrable_const C).mono' hr.aestronglyMeasurable (.of_forall hb)
  obtain ⟨g₀, happrox, hg₀⟩ :=
    (hint κ hf hC).exists_boundedContinuous_integral_sub_le hε
  let clip (z : ℝ) := max (-C) (min C z)
  have hLip : LipschitzWith 1 clip :=
    ((LipschitzWith.id.const_min C).const_max (-C))
  let g (x : Ω) := clip (g₀ x)
  have hg : Continuous g := hLip.continuous.comp g₀.continuous
  have hfixed (x : Ω) : clip (f x) = f x := by
    have hx := abs_le.mp (show |f x| ≤ C from hC x)
    simp only [clip, min_eq_right hx.2, max_eq_right hx.1]
  have hgC (x : Ω) : ‖g x‖ ≤ C := by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hpoint (x : Ω) : ‖f x - g x‖ ≤ ‖f x - g₀ x‖ := by
    have hp := hLip.dist_le_mul (f x) (g₀ x)
    rw [hfixed x] at hp
    simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using hp
  have hdiffκ : Integrable (fun x => ‖f x - g x‖) κ :=
    ((hint κ hf hC).sub (hint κ hg.measurable hgC)).norm
  have hκ : (∫ x, ‖f x - g x‖ ∂κ) ≤ ε :=
    (integral_mono hdiffκ ((hint κ hf hC).sub hg₀).norm hpoint).trans happrox
  have hμκ : μ ≤ κ := Measure.le_add_right le_rfl
  have hνκ : ν ≤ κ := Measure.le_add_left le_rfl
  have hμ : (∫ x, ‖f x - g x‖ ∂μ) ≤ ε :=
    (integral_mono_measure hμκ (Eventually.of_forall fun _ => norm_nonneg _) hdiffκ).trans hκ
  have hν : (∫ x, ‖f x - g x‖ ∂ν) ≤ ε :=
    (integral_mono_measure hνκ (Eventually.of_forall fun _ => norm_nonneg _) hdiffκ).trans hκ
  have h₁ : ‖(∫ x, f x ∂μ) - ∫ x, g x ∂μ‖ ≤ ε := by
    rw [← integral_sub (hint μ hf hC) (hint μ hg.measurable hgC)]
    exact (norm_integral_le_integral_norm _).trans hμ
  have h₂ : ‖(∫ x, Real.exp (f x) - 1 ∂ν) - ∫ x, Real.exp (g x) - 1 ∂ν‖ ≤
      Real.exp C * ε := by
    rw [← integral_sub (integrable_exp_sub_one_of_bound ν hf hC)
      (integrable_exp_sub_one_of_bound ν hg.measurable hgC)]
    calc
      _ ≤ ∫ x, ‖(Real.exp (f x) - 1) - (Real.exp (g x) - 1)‖ ∂ν :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ x, Real.exp C * ‖f x - g x‖ ∂ν := by
        apply integral_mono
        · exact ((integrable_exp_sub_one_of_bound ν hf hC).sub
            (integrable_exp_sub_one_of_bound ν hg.measurable hgC)).norm
        · exact (((hint ν hf hC).sub (hint ν hg.measurable hgC)).norm).const_mul _
        · intro x
          change ‖(Real.exp (f x) - 1) - (Real.exp (g x) - 1)‖ ≤
            Real.exp C * ‖f x - g x‖
          rw [sub_sub_sub_cancel_right]
          exact norm_exp_sub_le_of_upper ((le_abs_self _).trans (hC x))
            ((le_abs_self _).trans (hgC x))
      _ ≤ _ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left hν (Real.exp_nonneg _)
  refine ⟨g, hg, ?_⟩
  rw [klTest, klTest, sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans (by linarith [h₁, h₂])

theorem klDiv_le_of_continuous_klTests (μ ν : Measure Ω)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (B : ℝ≥0∞)
    (h : ∀ f : Ω → ℝ, Continuous f → ENNReal.ofReal (klTest μ ν f) ≤ B) :
    klDiv μ ν ≤ B := by
  by_cases hB : B = ∞
  · simp [hB]
  apply klDiv_le_of_bounded_klTests μ ν B
  rintro f hf ⟨C, hC⟩
  apply (ENNReal.ofReal_le_iff_le_toReal hB).2
  by_contra! hbad
  let D := max 0 C
  have hD : 0 ≤ D := le_max_left _ _
  have hbound (x : Ω) : ‖f x‖ ≤ D := (hC x).trans (le_max_right _ _)
  let ε := (klTest μ ν f - B.toReal) / (2 * (1 + Real.exp D))
  have hε : 0 < ε := div_pos (sub_pos.mpr hbad) (by positivity)
  obtain ⟨g, hg, hfg⟩ := exists_continuous_klTest_approx μ ν hf hD hbound hε
  have hgood := (ENNReal.ofReal_le_iff_le_toReal hB).1 (h g hg)
  have hsmall : (1 + Real.exp D) * ε = (klTest μ ν f - B.toReal) / 2 := by
    dsimp [ε]
    field_simp
  have hnorm := (le_abs_self (klTest μ ν f - klTest μ ν g)).trans hfg
  rw [hsmall] at hnorm
  linarith

theorem klDiv_eq_iSup_continuous_klTests (μ ν : Measure Ω)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    klDiv μ ν = ⨆ f : ContinuousMap Ω ℝ, ENNReal.ofReal (klTest μ ν f) := by
  apply le_antisymm
  · apply klDiv_le_of_continuous_klTests
    intro f hf
    exact le_iSup (fun g : ContinuousMap Ω ℝ => ENNReal.ofReal (klTest μ ν g)) ⟨f, hf⟩
  · apply iSup_le
    intro f
    let g := BoundedContinuousFunction.mkOfCompact f
    exact ofReal_klTest_le_klDiv μ ν f.continuous.measurable
      (fun x => g.norm_coe_le_norm x)

theorem lowerSemicontinuous_klDiv_probabilityMeasure :
    LowerSemicontinuous
      (fun z : ProbabilityMeasure Ω × ProbabilityMeasure Ω =>
        klDiv z.1.toMeasure z.2.toMeasure) := by
  simp_rw [klDiv_eq_iSup_continuous_klTests]
  apply lowerSemicontinuous_iSup
  intro f
  let f₀ := BoundedContinuousFunction.mkOfCompact f
  let f₁ : BoundedContinuousFunction Ω ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun x => Real.exp (f x) - 1, (Real.continuous_exp.comp f.continuous).sub continuous_const⟩
  have h₀ := ProbabilityMeasure.continuous_integral_boundedContinuousFunction f₀
  have h₁ := ProbabilityMeasure.continuous_integral_boundedContinuousFunction f₁
  have h : Continuous
      (fun z : ProbabilityMeasure Ω × ProbabilityMeasure Ω =>
        klTest z.1.toMeasure z.2.toMeasure f) :=
    (h₀.comp continuous_fst).sub (h₁.comp continuous_snd)
  exact (ENNReal.continuous_ofReal.comp h).lowerSemicontinuous

theorem klDiv_le_of_tendsto_probabilityMeasures {ι : Type*} {L : Filter ι} [L.NeBot]
    (μ ν : ι → ProbabilityMeasure Ω) (P Q : ProbabilityMeasure Ω)
    (hμ : Tendsto μ L (𝓝 P)) (hν : Tendsto ν L (𝓝 Q)) (B : ℝ≥0∞)
    (hB : ∀ᶠ i in L, klDiv (μ i).toMeasure (ν i).toMeasure ≤ B) :
    klDiv P.toMeasure Q.toMeasure ≤ B := by
  apply klDiv_le_of_continuous_klTests P.toMeasure Q.toMeasure B
  intro f hf
  let f₀ : BoundedContinuousFunction Ω ℝ := BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩
  let f₁ : BoundedContinuousFunction Ω ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun x => Real.exp (f x) - 1, (Real.continuous_exp.comp hf).sub continuous_const⟩
  have h₀ := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hμ) f₀
  have h₁ := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hν) f₁
  have ht : Tendsto (fun i => klTest (μ i).toMeasure (ν i).toMeasure f) L
      (𝓝 (klTest P.toMeasure Q.toMeasure f)) := h₀.sub h₁
  apply le_of_tendsto ((ENNReal.continuous_ofReal.tendsto _).comp ht)
  filter_upwards [hB] with i hi
  exact (ofReal_klTest_le_klDiv (μ i).toMeasure (ν i).toMeasure hf.measurable
    (fun x => f₀.norm_coe_le_norm x)).trans hi

end Topology

end Rhone.Probability
