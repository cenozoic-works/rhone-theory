/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Topology.Order.WithTop
public import Mathlib.Probability.Distributions.Exponential

/-! # Scaling limits of geometric holding times -/

@[expose] public section

namespace Rhone.MarkovChain

open Filter Topology

variable {ι : Type*} {l : Filter ι} {c q : ι → ℝ} {r : ℝ}

/-- Source: mohle_sagitov1999_preprint, Thm. 2.1, p. 5. -/
theorem tendsto_scaled_neg_log_no_exit (hc : ∀ᶠ n in l, 0 < c n)
    (hc0 : Tendsto c l (𝓝 0)) (hq : Tendsto q l (𝓝 r)) :
    Tendsto (fun n => -Real.log (1 - c n * q n) / c n) l (𝓝 r) := by
  have hx : Tendsto (fun n => 1 - c n * q n) l (𝓝 1) := by
    simpa only [zero_mul, sub_zero] using tendsto_const_nhds.sub (hc0.mul hq)
  have hd := Real.hasDerivAt_log (x := (1 : ℝ)) one_ne_zero
  have hs : Tendsto (fun n => dslope Real.log 1 (1 - c n * q n)) l (𝓝 1) := by
    have hcont := continuousAt_dslope_same.mpr hd.differentiableAt
    simpa only [Function.comp_def, dslope_same, hd.deriv, inv_one] using hcont.tendsto.comp hx
  have hlim := hq.mul hs
  have hlim' : Tendsto (fun n => q n * dslope Real.log 1 (1 - c n * q n)) l (𝓝 r) := by
    simpa only [mul_one] using hlim
  refine hlim'.congr' ?_
  filter_upwards [hc] with n hcn
  symm
  apply (div_eq_iff hcn.ne').2
  have h := sub_smul_dslope Real.log (1 : ℝ) (1 - c n * q n)
  simp only [smul_eq_mul, Real.log_one, sub_zero] at h
  calc
    -Real.log (1 - c n * q n) = -((1 - c n * q n - 1) * dslope Real.log 1 (1 - c n * q n)) :=
      congrArg Neg.neg h.symm
    _ = (q n * dslope Real.log 1 (1 - c n * q n)) * c n := by ring

/-- Source: mohle_sagitov1999_preprint, Thm. 2.1, p. 5. -/
theorem tendsto_geometric_holding_survival (hc : ∀ᶠ n in l, 0 < c n)
    (hc0 : Tendsto c l (𝓝 0)) (hq : Tendsto q l (𝓝 r)) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n => (1 - c n * q n) ^ ⌊t / c n⌋₊) l (𝓝 (Real.exp (-(r * t)))) := by
  have hfloor : Tendsto (fun n => (⌊t / c n⌋₊ : ℝ) * c n) l (𝓝 t) := by
    have hl : Tendsto (fun n => t - c n) l (𝓝 t) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hc0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
    · filter_upwards [hc] with n hcn
      have h := (div_lt_iff₀ hcn).1 (Nat.lt_floor_add_one (t / c n))
      linarith
    · filter_upwards [hc] with n hcn
      exact (le_div_iff₀ hcn).1 (Nat.floor_le (div_nonneg ht hcn.le))
  have hx : Tendsto (fun n => 1 - c n * q n) l (𝓝 1) := by
    simpa only [zero_mul, sub_zero] using tendsto_const_nhds.sub (hc0.mul hq)
  have hh := ((tendsto_scaled_neg_log_no_exit hc hc0 hq).mul hfloor).neg
  refine ((Real.continuous_exp.tendsto _).comp hh).congr' ?_
  filter_upwards [hc, hx.eventually_const_lt zero_lt_one] with n hcn hpos
  simp only [Function.comp_apply]
  rw [← Real.exp_log hpos, ← Real.exp_nat_mul]
  congr 1
  rw [Real.log_exp]
  field_simp

/-- Source: mohle_sagitov1999_preprint, Thm. 2.1, p. 5. -/
theorem tendsto_geometric_holding_survival_zero (hc : ∀ᶠ n in l, 0 < c n)
    (hc0 : Tendsto c l (𝓝 0)) (hq : Tendsto q l (𝓝 0)) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n => (1 - c n * q n) ^ ⌊t / c n⌋₊) l (𝓝 1) := by
  simpa only [zero_mul, neg_zero, Real.exp_zero] using
    tendsto_geometric_holding_survival hc hc0 hq ht

/-- Source: mohle_sagitov1999_preprint, Thm. 2.1, p. 5. -/
theorem tendsto_scaled_geometric_quantile (hc : ∀ᶠ n in l, 0 < c n)
    (hc0 : Tendsto c l (𝓝 0)) (hq : Tendsto q l (𝓝 r)) (hr : 0 < r)
    {e : ℝ} (he : 0 ≤ e) :
    Tendsto (fun n =>
      (⌊e / -Real.log (1 - c n * q n)⌋₊ + 1 : ℕ) * c n) l (𝓝 (e / r)) := by
  have hlog := tendsto_scaled_neg_log_no_exit hc hc0 hq
  have hdiv : Tendsto (fun n => e / (-Real.log (1 - c n * q n) / c n)) l (𝓝 (e / r)) :=
    tendsto_const_nhds.div hlog hr.ne'
  have hupper : Tendsto (fun n => e / (-Real.log (1 - c n * q n) / c n) + c n)
      l (𝓝 (e / r)) := by
    simpa only [add_zero] using hdiv.add hc0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hdiv hupper ?_ ?_
  · filter_upwards [hc] with n hcn
    have h := (mul_lt_mul_of_pos_right (Nat.lt_floor_add_one
      (e / -Real.log (1 - c n * q n))) hcn).le
    simpa only [div_div_eq_mul_div, div_mul_eq_mul_div, Nat.cast_add, Nat.cast_one] using h
  · filter_upwards [hc, hlog.eventually_const_lt hr] with n hcn hrate
    have hlogpos : 0 < -Real.log (1 - c n * q n) := (div_pos_iff_of_pos_right hcn).1 hrate
    have h := mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg he hlogpos.le)) hcn.le
    simpa only [div_div_eq_mul_div, div_mul_eq_mul_div, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul] using add_le_add_left h (c n)

/-- Source: mohle_sagitov1999_preprint, Thm. 2.1, p. 5. -/
theorem lt_geometric_quantile_iff {p e : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (he : 0 ≤ e) (k : ℕ) :
    k < ⌊e / -Real.log (1 - p)⌋₊ + 1 ↔ (k : ℝ) * -Real.log (1 - p) ≤ e := by
  have hlog : 0 < -Real.log (1 - p) :=
    neg_pos.mpr (Real.log_neg (sub_pos.mpr hp1) (by linarith))
  rw [Nat.lt_succ_iff, Nat.le_floor_iff (div_nonneg he hlog.le), le_div_iff₀ hlog]

open MeasureTheory ProbabilityTheory Set in
/-- Source: mohle_sagitov1999_preprint, Thm. 2.1, p. 5. -/
theorem expMeasure_geometric_quantile_survival {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (k : ℕ) :
    (expMeasure 1).real {e | 0 ≤ e ∧ k < ⌊e / -Real.log (1 - p)⌋₊ + 1} = (1 - p) ^ k := by
  let a := (k : ℝ) * -Real.log (1 - p)
  have ha : 0 ≤ a :=
    mul_nonneg (Nat.cast_nonneg _) (neg_nonneg.mpr (Real.log_neg (sub_pos.mpr hp1)
      (by linarith)).le)
  have hevent : {e | 0 ≤ e ∧ k < ⌊e / -Real.log (1 - p)⌋₊ + 1} = Ici a := by
    ext e
    change (0 ≤ e ∧ k < ⌊e / -Real.log (1 - p)⌋₊ + 1) ↔ a ≤ e
    exact ⟨fun h => (lt_geometric_quantile_iff hp hp1 h.1 k).mp h.2,
      fun h => ⟨ha.trans h, (lt_geometric_quantile_iff hp hp1 (ha.trans h) k).mpr h⟩⟩
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hnull : expMeasure 1 {a} = 0 := by
    unfold expMeasure gammaMeasure
    exact withDensity_absolutelyContinuous _ _ (measure_singleton a)
  rw [hevent, measureReal_congr (Ioi_ae_eq_Ici' hnull).symm, ← compl_Iic,
    measureReal_compl measurableSet_Iic, probReal_univ, ← cdf_eq_real,
    cdf_expMeasure_eq one_pos, ite_eq_left ha, sub_sub_cancel, one_mul]
  dsimp only [a]
  rw [mul_neg, neg_neg, Real.exp_nat_mul, Real.exp_log (sub_pos.mpr hp1)]

/-- Source: mohle_sagitov1999_preprint, Thm. 2.1, p. 5. -/
theorem tendsto_scaled_geometric_quantile_zero (hc : ∀ᶠ n in l, 0 < c n)
    (hc0 : Tendsto c l (𝓝 0)) (hq : Tendsto q l (𝓝 0))
    (hqn : ∀ᶠ n in l, 0 ≤ q n) {e : ℝ} (he : 0 < e) :
    Tendsto (fun n => if q n = 0 then (⊤ : WithTop ℝ) else
      ((((⌊e / -Real.log (1 - c n * q n)⌋₊ + 1 : ℕ) : ℝ) * c n : ℝ) : WithTop ℝ))
      l (𝓝 ⊤) := by
  rw [WithTop.tendsto_nhds_top_iff]
  intro b
  have hb : 0 < |b| + 1 := by positivity
  have hlog := tendsto_scaled_neg_log_no_exit hc hc0 hq
  have hx : Tendsto (fun n => 1 - c n * q n) l (𝓝 1) := by
    simpa only [mul_zero, sub_zero] using tendsto_const_nhds.sub (hc0.mul hq)
  filter_upwards [hc, hqn, hlog.eventually_lt_const (div_pos he hb),
    hx.eventually_const_lt zero_lt_one] with n hcn hqnon hsmall hbase
  by_cases hzero : q n = 0
  · simp [hzero]
  rw [ite_eq_right hzero, WithTop.coe_lt_coe]
  have hqpos : 0 < q n := lt_of_le_of_ne hqnon (Ne.symm hzero)
  have hlogpos : 0 < -Real.log (1 - c n * q n) :=
    neg_pos.mpr (Real.log_neg hbase (sub_lt_self _ (mul_pos hcn hqpos)))
  have hrate : 0 < -Real.log (1 - c n * q n) / c n := div_pos hlogpos hcn
  have hbound : b < e / (-Real.log (1 - c n * q n) / c n) := by
    apply (lt_div_iff₀ hrate).2
    calc
      b * (-Real.log (1 - c n * q n) / c n)
          ≤ (|b| + 1) * (-Real.log (1 - c n * q n) / c n) :=
            mul_le_mul_of_nonneg_right (by linarith [le_abs_self b]) hrate.le
      _ < e := by linarith [(lt_div_iff₀ hb).1 hsmall]
  have h := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one
    (e / -Real.log (1 - c n * q n))) hcn
  have hsteps : e / (-Real.log (1 - c n * q n) / c n) <
      ((⌊e / -Real.log (1 - c n * q n)⌋₊ + 1 : ℕ) : ℝ) * c n := by
    simpa only [div_div_eq_mul_div, div_mul_eq_mul_div, Nat.cast_add, Nat.cast_one] using h
  exact hbound.trans hsteps

end Rhone.MarkovChain
