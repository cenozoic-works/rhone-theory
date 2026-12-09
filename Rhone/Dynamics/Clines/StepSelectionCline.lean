/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Dynamics.Clines.SymmetricUnderdominanceCline
public import Mathlib.Analysis.SpecialFunctions.Artanh

/-!
# A spatial cline under symmetric genic step selection

Source: felsenstein_teg2019, §IV.11, eq. (IV-61), 63)–(IV-71, pp. 205–207. -/

@[expose] public section

open Filter Set
open scoped Topology

namespace Rhone.Dynamics

private theorem tanh_eq_logistic (x : ℝ) :
    Real.tanh x = 2 * underdominanceCline 2 0 x - 1 := by
  rw [Real.tanh_eq, underdominanceCline, sub_zero,
    show -(2 : ℝ) * x = -x - x by ring, Real.exp_sub]
  have hExp : 0 < Real.exp x := Real.exp_pos x
  have hSum : 0 < Real.exp x + Real.exp (-x) := by positivity
  have hDen : 0 < 1 + Real.exp (-x) / Real.exp x := by positivity
  field_simp
  ring

private theorem hasDerivAt_tanh (x : ℝ) :
    HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  rw [show Real.tanh = fun y ↦ 2 * underdominanceCline 2 0 y - 1 from funext tanh_eq_logistic]
  convert ((hasDerivAt_underdominanceCline 2 0 x).const_mul 2).sub_const 1 using 1
  ring

private theorem tendsto_tanh_atTop : Tendsto Real.tanh atTop (𝓝 1) := by
  rw [show Real.tanh = fun y ↦ 2 * underdominanceCline 2 0 y - 1 from funext tanh_eq_logistic]
  convert ((underdominanceCline_tendsto_atTop (k := 2) (by norm_num) 0).const_mul 2).sub_const 1
    using 1
  norm_num

private theorem tanh_strictMono : StrictMono Real.tanh := by
  intro x y h
  rw [tanh_eq_logistic, tanh_eq_logistic]
  have := underdominanceCline_strictMono (k := 2) (by norm_num) 0 h
  linarith

noncomputable def stepSelectionTanh (k x : ℝ) : ℝ :=
  Real.tanh (k * x + Real.artanh (Real.sqrt (2 / 3)))

private theorem stepSelectionTanh_zero (k : ℝ) : stepSelectionTanh k 0 = Real.sqrt (2 / 3) := by
  unfold stepSelectionTanh
  rw [mul_zero, zero_add, Real.tanh_artanh]
  have hSq : (Real.sqrt (2 / 3)) ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  have hNonneg : 0 ≤ Real.sqrt (2 / 3) := Real.sqrt_nonneg _
  constructor <;> nlinarith

private theorem hasDerivAt_stepSelectionTanh (k x : ℝ) :
    HasDerivAt (stepSelectionTanh k) (k * (1 - stepSelectionTanh k x ^ 2)) x := by
  have ha : HasDerivAt (fun y : ℝ ↦ k * y + Real.artanh (Real.sqrt (2 / 3))) k x := by
    simpa using ((hasDerivAt_id x).const_mul k).add_const (Real.artanh (Real.sqrt (2 / 3)))
  unfold stepSelectionTanh
  convert (hasDerivAt_tanh (k * x + Real.artanh (Real.sqrt (2 / 3)))).comp x ha using 1
  · rfl
  · ring

private theorem tendsto_stepSelectionTanh_atTop {k : ℝ} (hk : 0 < k) :
    Tendsto (stepSelectionTanh k) atTop (𝓝 1) := by
  exact tendsto_tanh_atTop.comp ((tendsto_id.const_mul_atTop hk).atTop_add
    (tendsto_const_nhds (x := Real.artanh (Real.sqrt (2 / 3)))))

noncomputable def stepSelectionRight (k x : ℝ) : ℝ :=
  -1 / 2 + 3 / 2 * stepSelectionTanh k x ^ 2

noncomputable def stepSelectionSlope (k x : ℝ) : ℝ :=
  3 * k * stepSelectionTanh k x * (1 - stepSelectionTanh k x ^ 2)

theorem stepSelectionRight_zero (k : ℝ) : stepSelectionRight k 0 = 1 / 2 := by
  rw [stepSelectionRight, stepSelectionTanh_zero, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 3)]
  norm_num

theorem hasDerivAt_stepSelectionRight (k x : ℝ) :
    HasDerivAt (stepSelectionRight k) (stepSelectionSlope k x) x := by
  unfold stepSelectionRight stepSelectionSlope
  have h := (((hasDerivAt_stepSelectionTanh k x).pow 2).const_mul (3 / 2)).const_add (-1 / 2)
  exact h.congr_deriv (by norm_num; ring)

private theorem hasDerivAt_stepSelectionSlope (k x : ℝ) :
    HasDerivAt (stepSelectionSlope k)
      (3 * k ^ 2 * (1 - stepSelectionTanh k x ^ 2) * (1 - 3 * stepSelectionTanh k x ^ 2)) x := by
  have ht := hasDerivAt_stepSelectionTanh k x
  unfold stepSelectionSlope
  exact ((ht.const_mul (3 * k)).mul ((ht.pow 2).const_sub 1)).congr_deriv
    (by norm_num [Pi.pow_apply]; ring)

private theorem stepSelectionRight_tendsto_atTop {k : ℝ} (hk : 0 < k) :
    Tendsto (stepSelectionRight k) atTop (𝓝 1) := by
  unfold stepSelectionRight
  have h := (((tendsto_stepSelectionTanh_atTop hk).pow 2).const_mul (3 / 2)).const_add (-1 / 2)
  rw [show -(1 : ℝ) / 2 + 3 / 2 * 1 ^ 2 = 1 by norm_num] at h
  exact h

private theorem stepSelectionSlope_tendsto_atTop {k : ℝ} (hk : 0 < k) :
    Tendsto (stepSelectionSlope k) atTop (𝓝 0) := by
  let ht := tendsto_stepSelectionTanh_atTop hk
  unfold stepSelectionSlope
  simpa using (ht.const_mul (3 * k)).mul ((ht.pow 2).const_sub 1)

noncomputable def stepSelectionProfile (k x : ℝ) : ℝ :=
  if 0 ≤ x then stepSelectionRight k x else 1 - stepSelectionRight k (-x)

theorem stepSelectionProfile_eq_right (k : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    stepSelectionProfile k x = stepSelectionRight k x := by
  simp [stepSelectionProfile, hx]

theorem stepSelectionProfile_eq_left (k : ℝ) {x : ℝ} (hx : x ≤ 0) :
    stepSelectionProfile k x = 1 - stepSelectionRight k (-x) := by
  rcases hx.lt_or_eq with h | h
  · simp [stepSelectionProfile, not_le.mpr h]
  · subst x
    norm_num [stepSelectionProfile, stepSelectionRight_zero]

private theorem hasDerivAt_stepSelectionLeft (k x : ℝ) :
    HasDerivAt (fun y ↦ 1 - stepSelectionRight k (-y)) (stepSelectionSlope k (-x)) x := by
  exact (((hasDerivAt_stepSelectionRight k (-x)).comp x (hasDerivAt_neg x)).const_sub 1).congr_deriv
    (by ring)

theorem hasDerivAt_stepSelectionProfile (k x : ℝ) :
    HasDerivAt (stepSelectionProfile k) (stepSelectionSlope k |x|) x := by
  rcases lt_trichotomy x 0 with h | h | h
  · rw [abs_of_neg h]
    apply (hasDerivAt_stepSelectionLeft k x).congr_of_eventuallyEq
    exact (gt_mem_nhds h).mono fun y hy ↦ stepSelectionProfile_eq_left k hy.le
  · subst x
    rw [abs_zero, ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (0 : ℝ))]
    have hl : HasDerivWithinAt (stepSelectionProfile k) (stepSelectionSlope k 0) (Iic 0) 0 :=
      ((hasDerivAt_stepSelectionLeft k 0).hasDerivWithinAt.congr_of_mem
        (fun _ hy ↦ stepSelectionProfile_eq_left k (mem_Iic.mp hy)) (by simp)).congr_deriv (by simp)
    have hr : HasDerivWithinAt (stepSelectionProfile k) (stepSelectionSlope k 0) (Ici 0) 0 :=
      (hasDerivAt_stepSelectionRight k 0).hasDerivWithinAt.congr_of_mem
        (fun _ hy ↦ stepSelectionProfile_eq_right k (mem_Ici.mp hy)) (by simp)
    exact hl.union hr
  · rw [abs_of_pos h]
    apply (hasDerivAt_stepSelectionRight k x).congr_of_eventuallyEq
    exact (lt_mem_nhds h).mono fun y hy ↦ stepSelectionProfile_eq_right k hy.le

theorem deriv_stepSelectionProfile (k x : ℝ) :
    deriv (stepSelectionProfile k) x = stepSelectionSlope k |x| :=
  (hasDerivAt_stepSelectionProfile k x).deriv

theorem continuous_deriv_stepSelectionProfile (k : ℝ) :
    Continuous (deriv (stepSelectionProfile k)) := by
  rw [show deriv (stepSelectionProfile k) = fun x ↦ stepSelectionSlope k |x| from
    funext (deriv_stepSelectionProfile k)]
  have hSlope : Continuous (stepSelectionSlope k) :=
    continuous_iff_continuousAt.2 fun x ↦ (hasDerivAt_stepSelectionSlope k x).continuousAt
  exact hSlope.comp continuous_abs

private theorem stepSelectionTanh_ge_center {k y : ℝ} (hk : 0 ≤ k) (hy : 0 ≤ y) :
    Real.sqrt (2 / 3) ≤ stepSelectionTanh k y := by
  rw [← stepSelectionTanh_zero k]
  unfold stepSelectionTanh
  exact tanh_strictMono.monotone (by simpa using mul_nonneg hk hy)

theorem stepSelectionProfile_strictMono {k : ℝ} (hk : 0 < k) :
    StrictMono (stepSelectionProfile k) := by
  apply strictMono_of_deriv_pos
  intro x
  rw [deriv_stepSelectionProfile, stepSelectionSlope]
  have ht := stepSelectionTanh_ge_center hk.le (abs_nonneg x)
  have htPos : 0 < stepSelectionTanh k |x| := (Real.sqrt_pos.2 (by norm_num)).trans_le ht
  have hq : 0 < 1 - stepSelectionTanh k |x| ^ 2 :=
    sub_pos.mpr (Real.tanh_sq_lt_one _)
  positivity

theorem stepSelectionProfile_mem {k : ℝ} (hk : 0 ≤ k) (x : ℝ) :
    stepSelectionProfile k x ∈ Ioo 0 1 := by
  have hRight (y : ℝ) (hy : 0 ≤ y) : stepSelectionRight k y ∈ Ioo 0 1 := by
    have ht := stepSelectionTanh_ge_center hk hy
    have hSq := Real.sq_sqrt (show (0 : ℝ) ≤ 2 / 3 by norm_num)
    have hLower : (Real.sqrt (2 / 3)) ^ 2 ≤ stepSelectionTanh k y ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) ht 2
    have hUpper : stepSelectionTanh k y ^ 2 < 1 := Real.tanh_sq_lt_one _
    unfold stepSelectionRight
    constructor <;> linarith
  by_cases hx : 0 ≤ x
  · rw [stepSelectionProfile_eq_right k hx]
    exact hRight x hx
  · rw [stepSelectionProfile_eq_left k (le_of_not_ge hx)]
    have ⟨h₀, h₁⟩ := hRight (-x) (by linarith)
    constructor <;> linarith

theorem stepSelectionProfile_tendsto_atTop {k : ℝ} (hk : 0 < k) :
    Tendsto (stepSelectionProfile k) atTop (𝓝 1) := by
  apply (stepSelectionRight_tendsto_atTop hk).congr'
  exact (eventually_ge_atTop 0).mono fun x hx ↦ (stepSelectionProfile_eq_right k hx).symm

theorem stepSelectionProfile_tendsto_atBot {k : ℝ} (hk : 0 < k) :
    Tendsto (stepSelectionProfile k) atBot (𝓝 0) := by
  have h := ((stepSelectionRight_tendsto_atTop hk).comp tendsto_neg_atBot_atTop).const_sub 1
  rw [sub_self] at h
  apply h.congr'
  exact (eventually_le_atBot 0).mono fun x hx ↦ (stepSelectionProfile_eq_left k hx).symm

theorem deriv_stepSelectionProfile_tendsto_atTop {k : ℝ} (hk : 0 < k) :
    Tendsto (deriv (stepSelectionProfile k)) atTop (𝓝 0) := by
  apply (stepSelectionSlope_tendsto_atTop hk).congr'
  exact (eventually_ge_atTop 0).mono fun x hx ↦ by rw [deriv_stepSelectionProfile, abs_of_nonneg hx]

theorem deriv_stepSelectionProfile_tendsto_atBot {k : ℝ} (hk : 0 < k) :
    Tendsto (deriv (stepSelectionProfile k)) atBot (𝓝 0) := by
  apply ((stepSelectionSlope_tendsto_atTop hk).comp tendsto_neg_atBot_atTop).congr'
  exact (eventually_le_atBot 0).mono fun x hx ↦ by rw [deriv_stepSelectionProfile, abs_of_nonpos hx]; rfl

private theorem hasDerivAt_deriv_stepSelectionProfile_right (k : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv (stepSelectionProfile k))
      (3 * k ^ 2 * (1 - stepSelectionTanh k x ^ 2) * (1 - 3 * stepSelectionTanh k x ^ 2)) x := by
  apply (hasDerivAt_stepSelectionSlope k x).congr_of_eventuallyEq
  exact (lt_mem_nhds hx).mono fun y hy ↦ by rw [deriv_stepSelectionProfile, abs_of_pos hy]

private theorem hasDerivAt_deriv_stepSelectionProfile_left (k : ℝ) {x : ℝ} (hx : x < 0) :
    HasDerivAt (deriv (stepSelectionProfile k))
      (-(3 * k ^ 2 * (1 - stepSelectionTanh k (-x) ^ 2) * (1 - 3 * stepSelectionTanh k (-x) ^ 2))) x := by
  have h := (hasDerivAt_stepSelectionSlope k (-x)).comp x (hasDerivAt_neg x)
  apply (h.congr_deriv (by ring)).congr_of_eventuallyEq
  exact (gt_mem_nhds hx).mono fun y hy ↦ by rw [deriv_stepSelectionProfile, abs_of_neg hy]; rfl

def IsStationaryGenicStepCline (m s : ℝ) (p : ℝ → ℝ) : Prop :=
  (∀ x, p x ∈ Icc 0 1 ∧ DifferentiableAt ℝ p x) ∧
  Continuous (deriv p) ∧
  (∀ x < 0, DifferentiableAt ℝ (deriv p) x ∧
    (m / 2) * deriv (deriv p) x - s * p x * (1 - p x) = 0) ∧
  (∀ x > 0, DifferentiableAt ℝ (deriv p) x ∧
    (m / 2) * deriv (deriv p) x + s * p x * (1 - p x) = 0) ∧
  Tendsto p atBot (𝓝 0) ∧ Tendsto p atTop (𝓝 1)

theorem stepSelectionProfile_stationary {m s : ℝ} (hm : 0 < m) (hs : 0 < s) :
    IsStationaryGenicStepCline m s (stepSelectionProfile (Real.sqrt (s / (2 * m)))) := by
  set k := Real.sqrt (s / (2 * m))
  have hk : 0 < k := Real.sqrt_pos.2 (by positivity)
  have hkSq : k ^ 2 = s / (2 * m) := Real.sq_sqrt (by positivity)
  have hScale : m / 2 * (3 * k ^ 2) = 3 / 4 * s := by
    rw [hkSq]
    field_simp
    ring
  refine ⟨fun x ↦ ⟨Ioo_subset_Icc_self (stepSelectionProfile_mem hk.le x),
    (hasDerivAt_stepSelectionProfile k x).differentiableAt⟩,
    continuous_deriv_stepSelectionProfile k, ?_, ?_,
    stepSelectionProfile_tendsto_atBot hk, stepSelectionProfile_tendsto_atTop hk⟩
  · intro x hx
    have h := hasDerivAt_deriv_stepSelectionProfile_left k hx
    refine ⟨h.differentiableAt, ?_⟩
    rw [h.deriv, stepSelectionProfile_eq_left k hx.le, stepSelectionRight]
    linear_combination -(1 - stepSelectionTanh k (-x) ^ 2) * (1 - 3 * stepSelectionTanh k (-x) ^ 2) * hScale
  · intro x hx
    have h := hasDerivAt_deriv_stepSelectionProfile_right k hx
    refine ⟨h.differentiableAt, ?_⟩
    rw [h.deriv, stepSelectionProfile_eq_right k hx.le, stepSelectionRight]
    linear_combination (1 - stepSelectionTanh k x ^ 2) * (1 - 3 * stepSelectionTanh k x ^ 2) * hScale

theorem stepSelectionProfile_center {m s : ℝ} (hm : 0 < m) (hs : 0 < s) :
    let p := stepSelectionProfile (Real.sqrt (s / (2 * m)))
    p 0 = 1 / 2 ∧ HasDerivAt p (Real.sqrt (s / (3 * m))) 0 := by
  intro p
  refine ⟨by simp [p, stepSelectionProfile, stepSelectionRight_zero], ?_⟩
  apply (hasDerivAt_stepSelectionProfile _ 0).congr_deriv
  rw [abs_zero, stepSelectionSlope, stepSelectionTanh_zero, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 3)]
  calc
    _ = Real.sqrt (s / (2 * m)) * Real.sqrt (2 / 3) := by ring
    _ = _ := by
      rw [← Real.sqrt_mul (by positivity : 0 ≤ s / (2 * m))]
      congr 1
      field_simp

end Rhone.Dynamics
