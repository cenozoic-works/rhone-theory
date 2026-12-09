/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Rhone.Dynamics.DiploidSelection

/-!
# The one-dimensional cline maintained by symmetric underdominance

Source: barton1979_hybrid_zones, §§2–2, pp. 342–344; barton_hewitt1981_hybrid_inviability, p. 374.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Rhone.Dynamics

noncomputable def underdominanceReaction (s p : ℝ) : ℝ :=
  p * (1 - p) * selBracket 1 (1 - s) 1 p

theorem underdominanceReaction_eq (s p : ℝ) :
    underdominanceReaction s p = s * p * (1 - p) * (2 * p - 1) := by
  simp only [underdominanceReaction, selBracket]
  ring

theorem underdominance_selStep_sub (s p : ℝ) (h : meanFit 1 (1 - s) 1 p ≠ 0) :
    selStep 1 (1 - s) 1 p - p = underdominanceReaction s p / meanFit 1 (1 - s) 1 p :=
  selStep_sub 1 (1 - s) 1 p h

def IsStationaryUnderdominanceCline (m s : ℝ) (p : ℝ → ℝ) : Prop :=
  (∀ x, p x ∈ Set.Icc 0 1 ∧ DifferentiableAt ℝ p x ∧ DifferentiableAt ℝ (deriv p) x ∧
    (m / 2) * deriv (deriv p) x + underdominanceReaction s (p x) = 0) ∧
  Tendsto p atBot (𝓝 0) ∧ Tendsto p atTop (𝓝 1)

noncomputable def underdominanceCline (k center x : ℝ) : ℝ :=
  (1 + Real.exp (-k * (x - center)))⁻¹

theorem underdominanceCline_mem (k center x : ℝ) :
    underdominanceCline k center x ∈ Set.Ioo 0 1 := by
  unfold underdominanceCline
  constructor
  · positivity
  · rw [inv_eq_one_div, div_lt_iff₀ (by positivity)]
    have := Real.exp_pos (-k * (x - center))
    linarith

@[simp] theorem underdominanceCline_center (k center : ℝ) :
    underdominanceCline k center center = 1 / 2 := by
  norm_num [underdominanceCline]

theorem hasDerivAt_underdominanceCline (k center x : ℝ) :
    HasDerivAt (underdominanceCline k center)
      (k * underdominanceCline k center x * (1 - underdominanceCline k center x)) x := by
  have hAffine : HasDerivAt (fun y : ℝ ↦ -k * (y - center)) (-k) x := by
    simpa using ((hasDerivAt_id x).sub_const center).const_mul (-k)
  have hDen : 1 + Real.exp (-k * (x - center)) ≠ 0 := by positivity
  unfold underdominanceCline
  convert (hAffine.exp.const_add 1).inv hDen using 1
  field_simp
  ring

theorem deriv_underdominanceCline (k center x : ℝ) :
    deriv (underdominanceCline k center) x =
      k * underdominanceCline k center x * (1 - underdominanceCline k center x) :=
  (hasDerivAt_underdominanceCline k center x).deriv

theorem hasDerivAt_deriv_underdominanceCline (k center x : ℝ) :
    HasDerivAt (deriv (underdominanceCline k center))
      (k ^ 2 * underdominanceCline k center x * (1 - underdominanceCline k center x) *
        (1 - 2 * underdominanceCline k center x)) x := by
  have hp := hasDerivAt_underdominanceCline k center x
  rw [show deriv (underdominanceCline k center) = fun y ↦
      k * underdominanceCline k center y * (1 - underdominanceCline k center y) from
    funext (deriv_underdominanceCline k center)]
  convert (hp.const_mul k).mul (hp.const_sub 1) using 1
  ring

theorem underdominanceCline_strictMono {k : ℝ} (hk : 0 < k) (center : ℝ) :
    StrictMono (underdominanceCline k center) := by
  apply strictMono_of_deriv_pos
  intro x
  rw [deriv_underdominanceCline]
  obtain ⟨hp, hq⟩ := underdominanceCline_mem k center x
  exact mul_pos (mul_pos hk hp) (sub_pos.mpr hq)

theorem underdominanceCline_tendsto_atBot {k : ℝ} (hk : 0 < k) (center : ℝ) :
    Tendsto (underdominanceCline k center) atBot (𝓝 0) := by
  have hSpace : Tendsto (fun x : ℝ ↦ x - center) atBot atBot := by
    simpa only [sub_eq_add_neg, id_eq] using tendsto_id.atBot_add
      (tendsto_const_nhds (x := -center))
  have hExp := Real.tendsto_exp_atTop.comp (hSpace.const_mul_atBot_of_neg (neg_neg_of_pos hk))
  have hDen := hExp.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))
  unfold underdominanceCline
  simpa only [Function.comp_def, add_comm] using
    tendsto_inv_atTop_zero.comp hDen

theorem underdominanceCline_tendsto_atTop {k : ℝ} (hk : 0 < k) (center : ℝ) :
    Tendsto (underdominanceCline k center) atTop (𝓝 1) := by
  have hSpace : Tendsto (fun x : ℝ ↦ x - center) atTop atTop := by
    simpa only [sub_eq_add_neg, id_eq] using tendsto_id.atTop_add
      (tendsto_const_nhds (x := -center))
  have hExp := Real.tendsto_exp_atBot.comp (hSpace.const_mul_atTop_of_neg (neg_neg_of_pos hk))
  have hDen := (tendsto_const_nhds (x := (1 : ℝ))).add hExp
  unfold underdominanceCline
  simpa [Function.comp_def] using hDen.inv₀ (by norm_num)

theorem underdominanceCline_stationary {m s : ℝ} (hm : 0 < m) (hs : 0 < s) (center : ℝ) :
    IsStationaryUnderdominanceCline m s (underdominanceCline (Real.sqrt (2 * s / m)) center) := by
  set k := Real.sqrt (2 * s / m)
  have hk : 0 < k := Real.sqrt_pos.2 (by positivity)
  have hkSq : k ^ 2 = 2 * s / m := Real.sq_sqrt (by positivity)
  refine ⟨?_, underdominanceCline_tendsto_atBot hk center,
    underdominanceCline_tendsto_atTop hk center⟩
  intro x
  have hp := hasDerivAt_underdominanceCline k center x
  have hpp := hasDerivAt_deriv_underdominanceCline k center x
  refine ⟨Set.Ioo_subset_Icc_self (underdominanceCline_mem k center x),
    hp.differentiableAt, hpp.differentiableAt, ?_⟩
  rw [hpp.deriv, underdominanceReaction_eq]
  have hScale : m / 2 * k ^ 2 = s := by rw [hkSq]; field_simp
  linear_combination
    (underdominanceCline k center x * (1 - underdominanceCline k center x) *
      (1 - 2 * underdominanceCline k center x)) * hScale

theorem deriv_underdominanceCline_le_center {k : ℝ} (hk : 0 ≤ k) (center x : ℝ) :
    deriv (underdominanceCline k center) x ≤ deriv (underdominanceCline k center) center := by
  rw [deriv_underdominanceCline, deriv_underdominanceCline, underdominanceCline_center]
  have hSquare := sq_nonneg (underdominanceCline k center x - 1 / 2)
  have h : underdominanceCline k center x * (1 - underdominanceCline k center x) ≤
      1 / 2 * (1 - 1 / 2) := by nlinarith
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h hk

theorem underdominanceCline_width {m s : ℝ} (hm : 0 < m) (hs : 0 < s) (center : ℝ) :
    (deriv (underdominanceCline (Real.sqrt (2 * s / m)) center) center)⁻¹ =
      Real.sqrt (8 * m / s) := by
  set k := Real.sqrt (2 * s / m)
  have hk : 0 < k := Real.sqrt_pos.2 (by positivity)
  have hkSq : k ^ 2 = 2 * s / m := Real.sq_sqrt (by positivity)
  rw [deriv_underdominanceCline, underdominanceCline_center]
  have hWidth : (k * (1 / 2) * (1 - 1 / 2))⁻¹ = 4 / k := by
    field_simp
    ring
  rw [hWidth, ← Real.sqrt_sq (show 0 ≤ 4 / k by positivity)]
  congr 1
  rw [div_pow, hkSq]
  field_simp
  norm_num

end Rhone.Dynamics
