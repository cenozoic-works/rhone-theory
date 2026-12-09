/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.LinkedSelection.MutatingParent

/-! # Identifying mutation and recombination from background-switch rates -/

@[expose] public section

namespace Rhone.Statistics.LinkedNeutralMutationRates

noncomputable def highSwitch (x v ρ : ℝ) := (1-x)*v/x + ρ*(1-x)
noncomputable def lowSwitch (x u ρ : ℝ) := x*u/(1-x) + ρ*x

theorem scaled_highSwitch {x : ℝ} (hx : 0 < x) (hx' : x < 1) (v ρ : ℝ) :
    x*(highSwitch x v ρ/(1-x)) = v+x*ρ := by
  unfold highSwitch
  field_simp [hx.ne',sub_ne_zero.mpr hx'.ne']

theorem scaled_lowSwitch {x : ℝ} (hx : 0 < x) (hx' : x < 1) (u ρ : ℝ) :
    (1-x)*(lowSwitch x u ρ/x) = u+(1-x)*ρ := by
  unfold lowSwitch
  field_simp [hx.ne',sub_ne_zero.mpr hx'.ne']

theorem single_frequency_feasible_iff {x H L ρ : ℝ} (hx : 0 < x) (hx' : x < 1) :
    (∃ u v, 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ ρ ∧ highSwitch x v ρ = H ∧ lowSwitch x u ρ = L) ↔
      0 ≤ ρ ∧ ρ ≤ min (H/(1-x)) (L/x) := by
  have hy := sub_pos.mpr hx'
  constructor
  · rintro ⟨u,v,hu,hv,hρ,hH,hL⟩
    have ha := scaled_highSwitch hx hx' v ρ
    have hb := scaled_lowSwitch hx hx' u ρ
    rw [hH] at ha
    rw [hL] at hb
    exact ⟨hρ,le_min (by nlinarith) (by nlinarith)⟩
  · rintro ⟨hρ,hh⟩
    obtain ⟨hH,hL⟩ := le_min_iff.mp hh
    refine ⟨(1-x)*(L/x-ρ),x*(H/(1-x)-ρ),mul_nonneg hy.le (sub_nonneg.mpr hL),
      mul_nonneg hx.le (sub_nonneg.mpr hH),hρ,?_,?_⟩
    · unfold highSwitch
      field_simp [hx.ne',hy.ne']
      ring
    · unfold lowSwitch
      field_simp [hx.ne',hy.ne']
      ring

theorem two_frequency_inverse {x y : ℝ} (hx : 0 < x) (hx' : x < 1)
    (hy : 0 < y) (hy' : y < 1) (hne : x ≠ y) (u v ρ : ℝ) :
    (x*(highSwitch x v ρ/(1-x))-y*(highSwitch y v ρ/(1-y)))/(x-y) = ρ ∧
    x*(highSwitch x v ρ/(1-x))-x*ρ = v ∧
    (1-x)*(lowSwitch x u ρ/x)-(1-x)*ρ = u := by
  rw [scaled_highSwitch hx hx',scaled_highSwitch hy hy',scaled_lowSwitch hx hx']
  exact ⟨(div_eq_iff (sub_ne_zero.mpr hne)).mpr (by ring),by ring,by ring⟩

theorem same_frequency_counterexample :
    highSwitch (1/2) 1 1 = highSwitch (1/2) (3/4) (3/2) ∧
    lowSwitch (1/2) 2 1 = lowSwitch (1/2) (7/4) (3/2) := by norm_num [highSwitch,lowSwitch]

end Rhone.Statistics.LinkedNeutralMutationRates
