/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module
public import Rhone.Statistics.SelectionInference.DeadlineIndicatorFisher
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Topology.Order.IntermediateValue
/-! # Exact optimal deadline for a Boolean first-jump observation -/

@[expose] public section
namespace Rhone.Statistics.DeadlineOptimalFisher
open Rhone.Statistics.DeadlineIndicatorFisher
open scoped BigOperators NNReal

noncomputable def deadlineEfficiency (x : ℝ) : ℝ := x ^ 2 / (Real.exp x - 1)

theorem existsUnique_optimalExposure
    :
    ∃! β : ℝ, β ∈ Set.Ioo (Real.log 2) 2 ∧ β = 2 * (1 - Real.exp (-β)) := by
  let g : ℝ → ℝ := fun x => 2 * (1 - Real.exp (-x)) - x
  have hgcont : Continuous g := by dsimp [g]; fun_prop
  have hgderiv (x : ℝ) : HasDerivAt g (2 * Real.exp (-x) - 1) x := by
    simpa [g] using! ((((hasDerivAt_id x).neg.exp).const_sub 1).const_mul 2).sub
      (hasDerivAt_id x)
  have hlogpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have helog : Real.exp (-Real.log 2) = (1 / 2 : ℝ) := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hgdec : StrictAntiOn g (Set.Ici (Real.log 2)) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _) hgcont.continuousOn
    intro x hx
    have hxl : Real.log 2 < x := by simpa only [interior_Ici, Set.mem_Ioi] using hx
    have hsmall := Real.exp_lt_exp.2 (neg_lt_neg hxl)
    rw [helog] at hsmall
    rw [(hgderiv x).deriv]
    linarith
  have hlogone : Real.log 2 < 1 := by
    have hh := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (2 : ℝ) ≠ 1)
    linarith
  have hgl : 0 < g (Real.log 2) := by dsimp [g]; rw [helog]; linarith
  have hgu : g 2 < 0 := by dsimp [g]; linarith [Real.exp_pos (-2)]
  obtain ⟨β, hβ, hz⟩ := intermediate_value_Icc' (by linarith : Real.log 2 ≤ 2)
    hgcont.continuousOn (show (0 : ℝ) ∈ Set.Icc (g 2) (g (Real.log 2)) from
      ⟨hgu.le, hgl.le⟩)
  have hlo : Real.log 2 < β := by
    by_contra hn
    have heq : β = Real.log 2 := le_antisymm (le_of_not_gt hn) hβ.1
    rw [heq] at hz
    linarith
  have hhi : β < 2 := by
    by_contra hn
    have heq : β = 2 := le_antisymm hβ.2 (le_of_not_gt hn)
    rw [heq] at hz
    linarith
  refine ⟨β, ⟨⟨hlo, hhi⟩, ?_⟩, ?_⟩
  · dsimp [g] at hz
    linarith
  · intro β' hβ'
    apply hgdec.injOn (show β' ∈ Set.Ici (Real.log 2) from hβ'.1.1.le)
      (show β ∈ Set.Ici (Real.log 2) from hβ.1)
    dsimp [g] at hz ⊢
    linarith [hβ'.2]

theorem deadlineEfficiency_at_stationary
    {β : ℝ} (hβ : β ∈ Set.Ioo (Real.log 2) 2)
    (hroot : β = 2 * (1 - Real.exp (-β))) :
    deadlineEfficiency β = β * (2 - β) := by
  have hpos : 0 < β := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).trans hβ.1
  have hden : Real.exp β - 1 ≠ 0 := sub_ne_zero.2
    (ne_of_gt (Real.one_lt_exp_iff.2 hpos))
  have heq : (Real.exp β - 1) * (2 - β) = β := by
    rw [Real.exp_neg] at hroot
    field_simp [Real.exp_ne_zero] at hroot
    nlinarith
  unfold deadlineEfficiency
  apply (div_eq_iff hden).2
  nlinarith [congrArg (fun z : ℝ => β * z) heq]

theorem deadlineEfficiency_strictMono
    {β : ℝ} (hβ : β ∈ Set.Ioo (Real.log 2) 2)
    (hroot : β = 2 * (1 - Real.exp (-β))) :
    StrictMonoOn deadlineEfficiency (Set.Icc 0 β) := by
  let g : ℝ → ℝ := fun x => 2 * (1 - Real.exp (-x)) - x
  have hgcont : Continuous g := by dsimp [g]; fun_prop
  have hgderiv (x : ℝ) : HasDerivAt g (2 * Real.exp (-x) - 1) x := by
    simpa [g] using! ((((hasDerivAt_id x).neg.exp).const_sub 1).const_mul 2).sub
      (hasDerivAt_id x)
  have hlogpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have helog : Real.exp (-Real.log 2) = (1 / 2 : ℝ) := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hgdec : StrictAntiOn g (Set.Ici (Real.log 2)) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _) hgcont.continuousOn
    intro x hx
    have hxl : Real.log 2 < x := by simpa only [interior_Ici, Set.mem_Ioi] using hx
    have hsmall := Real.exp_lt_exp.2 (neg_lt_neg hxl)
    rw [helog] at hsmall
    rw [(hgderiv x).deriv]
    linarith
  have hβpos : 0 < β := hlogpos.trans hβ.1
  have hgβ : g β = 0 := by dsimp [g]; linarith [hroot]
  have hfderiv (x : ℝ) (hx : 0 < x) : HasDerivAt deadlineEfficiency
      (x * Real.exp x * g x / (Real.exp x - 1) ^ 2) x := by
    have hden : Real.exp x - 1 ≠ 0 := sub_ne_zero.2 (ne_of_gt (Real.one_lt_exp_iff.2 hx))
    have hfraw : HasDerivAt deadlineEfficiency
        ((2 * x * (Real.exp x - 1) - x ^ 2 * Real.exp x) / (Real.exp x - 1) ^ 2) x := by
      simpa [deadlineEfficiency] using!
        ((hasDerivAt_id x).pow 2).div ((Real.hasDerivAt_exp x).sub_const 1) hden
    convert hfraw using 1
    dsimp [g]
    rw [Real.exp_neg]
    field_simp [hden, Real.exp_ne_zero]
  have hginc : StrictMonoOn g (Set.Icc 0 (Real.log 2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hgcont.continuousOn
    intro x hx
    have hxi : x ∈ Set.Ioo 0 (Real.log 2) := by simpa only [interior_Icc] using hx
    have hxl : x < Real.log 2 := hxi.2
    have hlarge := Real.exp_lt_exp.2 (neg_lt_neg hxl)
    rw [helog] at hlarge
    rw [(hgderiv x).deriv]
    linarith
  have hgpos (x : ℝ) (hx : 0 < x) (hxβ : x < β) : 0 < g x := by
    by_cases hxl : x ≤ Real.log 2
    · have hh := hginc (show (0 : ℝ) ∈ Set.Icc 0 (Real.log 2) from ⟨le_rfl, hlogpos.le⟩)
        (show x ∈ Set.Icc 0 (Real.log 2) from ⟨hx.le, hxl⟩) hx
      simpa [g] using hh
    · have hh := hgdec (show x ∈ Set.Ici (Real.log 2) from (lt_of_not_ge hxl).le)
        (show β ∈ Set.Ici (Real.log 2) from hβ.1.le) hxβ
      simpa only [hgβ] using hh
  have hfcont : ContinuousOn deadlineEfficiency (Set.Ioc 0 β) := by
    intro x hx
    have hden : Real.exp x - 1 ≠ 0 := sub_ne_zero.2 (ne_of_gt (Real.one_lt_exp_iff.2 hx.1))
    exact ((continuousAt_id.pow 2).div
      (Real.continuous_exp.continuousAt.sub continuousAt_const) hden).continuousWithinAt
  have hm : StrictMonoOn deadlineEfficiency (Set.Ioc 0 β) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioc _ _) hfcont
    intro x hx
    have hxi : x ∈ Set.Ioo 0 β := by simpa only [interior_Ioc] using hx
    rw [(hfderiv x hxi.1).deriv]
    apply div_pos (mul_pos (mul_pos hxi.1 (Real.exp_pos _)) (hgpos x hxi.1 hxi.2))
    exact sq_pos_of_ne_zero (sub_ne_zero.2 (ne_of_gt (Real.one_lt_exp_iff.2 hxi.1)))
  intro x hx y hy hxy
  by_cases hz : x = 0
  · subst x
    simpa [deadlineEfficiency] using
      (div_pos (sq_pos_of_pos hxy) (sub_pos.2 (Real.one_lt_exp_iff.2 hxy)))
  · have hxp : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hz)
    exact hm ⟨hxp, hx.2⟩ ⟨hxp.trans hxy, hy.2⟩ hxy

theorem deadlineEfficiency_strictAnti
    {β : ℝ} (hβ : β ∈ Set.Ioo (Real.log 2) 2)
    (hroot : β = 2 * (1 - Real.exp (-β))) :
    StrictAntiOn deadlineEfficiency (Set.Ici β) := by
  let g : ℝ → ℝ := fun x => 2 * (1 - Real.exp (-x)) - x
  have hgcont : Continuous g := by dsimp [g]; fun_prop
  have hgderiv (x : ℝ) : HasDerivAt g (2 * Real.exp (-x) - 1) x := by
    simpa [g] using! ((((hasDerivAt_id x).neg.exp).const_sub 1).const_mul 2).sub
      (hasDerivAt_id x)
  have hlogpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have helog : Real.exp (-Real.log 2) = (1 / 2 : ℝ) := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hgdec : StrictAntiOn g (Set.Ici (Real.log 2)) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _) hgcont.continuousOn
    intro x hx
    have hxl : Real.log 2 < x := by simpa only [interior_Ici, Set.mem_Ioi] using hx
    have hsmall := Real.exp_lt_exp.2 (neg_lt_neg hxl)
    rw [helog] at hsmall
    rw [(hgderiv x).deriv]
    linarith
  have hβpos : 0 < β := hlogpos.trans hβ.1
  have hgβ : g β = 0 := by dsimp [g]; linarith [hroot]
  have hfderiv (x : ℝ) (hx : 0 < x) : HasDerivAt deadlineEfficiency
      (x * Real.exp x * g x / (Real.exp x - 1) ^ 2) x := by
    have hden : Real.exp x - 1 ≠ 0 := sub_ne_zero.2 (ne_of_gt (Real.one_lt_exp_iff.2 hx))
    have hfraw : HasDerivAt deadlineEfficiency
        ((2 * x * (Real.exp x - 1) - x ^ 2 * Real.exp x) / (Real.exp x - 1) ^ 2) x := by
      simpa [deadlineEfficiency] using!
        ((hasDerivAt_id x).pow 2).div ((Real.hasDerivAt_exp x).sub_const 1) hden
    convert hfraw using 1
    dsimp [g]
    rw [Real.exp_neg]
    field_simp [hden, Real.exp_ne_zero]
  have hfcont : ContinuousOn deadlineEfficiency (Set.Ici β) := by
    intro x hx
    have hxp : 0 < x := hβpos.trans_le hx
    have hden : Real.exp x - 1 ≠ 0 := sub_ne_zero.2 (ne_of_gt (Real.one_lt_exp_iff.2 hxp))
    exact ((continuousAt_id.pow 2).div
      (Real.continuous_exp.continuousAt.sub continuousAt_const) hden).continuousWithinAt
  apply strictAntiOn_of_deriv_neg (convex_Ici _) hfcont
  intro x hx
  have hxb : β < x := by simpa only [interior_Ici, Set.mem_Ioi] using hx
  have hxp : 0 < x := hβpos.trans hxb
  have hgn : g x < 0 := by
    have hh := hgdec (show β ∈ Set.Ici (Real.log 2) from hβ.1.le)
      (show x ∈ Set.Ici (Real.log 2) from hβ.1.le.trans hxb.le) hxb
    simpa only [hgβ] using hh
  rw [(hfderiv x hxp).deriv]
  apply div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos hxp (Real.exp_pos _)) hgn)
  exact sq_pos_of_ne_zero (sub_ne_zero.2 (ne_of_gt (Real.one_lt_exp_iff.2 hxp)))

theorem deadlineEfficiency_le_optimal
    {β : ℝ} (hβ : β ∈ Set.Ioo (Real.log 2) 2)
    (hroot : β = 2 * (1 - Real.exp (-β))) {x : ℝ} (hx : 0 ≤ x) :
    deadlineEfficiency x ≤ β * (2 - β) := by
  have hβpos : 0 < β := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).trans hβ.1
  rw [← deadlineEfficiency_at_stationary hβ hroot]
  rcases le_total x β with hxb | hbx
  · exact (deadlineEfficiency_strictMono hβ hroot).monotoneOn
      (show x ∈ Set.Icc 0 β from ⟨hx, hxb⟩)
      (show β ∈ Set.Icc 0 β from ⟨hβpos.le, le_rfl⟩) hxb
  · exact (deadlineEfficiency_strictAnti hβ hroot).antitoneOn
      (show β ∈ Set.Ici β from le_rfl) (show x ∈ Set.Ici β from hbx) hbx

theorem deadlineEfficiency_eq_optimal_iff
    {β : ℝ} (hβ : β ∈ Set.Ioo (Real.log 2) 2)
    (hroot : β = 2 * (1 - Real.exp (-β))) {x : ℝ} (hx : 0 ≤ x) :
    deadlineEfficiency x = β * (2 - β) ↔ x = β := by
  have hβpos : 0 < β := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).trans hβ.1
  constructor
  · intro he
    by_contra hn
    rcases lt_or_gt_of_ne hn with hxb | hbx
    · have hh := deadlineEfficiency_strictMono hβ hroot
        (show x ∈ Set.Icc 0 β from ⟨hx, hxb.le⟩)
        (show β ∈ Set.Icc 0 β from ⟨hβpos.le, le_rfl⟩) hxb
      rw [deadlineEfficiency_at_stationary hβ hroot] at hh
      linarith
    · have hh := deadlineEfficiency_strictAnti hβ hroot
        (show β ∈ Set.Ici β from le_rfl) (show x ∈ Set.Ici β from hbx.le) hbx
      rw [deadlineEfficiency_at_stationary hβ hroot] at hh
      linarith
  · rintro rfl
    exact deadlineEfficiency_at_stationary hβ hroot

theorem deadlineIndicatorInformation_eq_efficiency
    {rate : ℝ → ℝ≥0} {dr θ : ℝ}
    (hr : 0 < (rate θ : ℝ)) (hd : HasDerivAt (fun s => (rate s : ℝ)) dr θ) (H : ℝ≥0) :
    deadlineIndicatorInformation rate θ H =
      (dr / (rate θ : ℝ)) ^ 2 * deadlineEfficiency ((rate θ : ℝ) * (H : ℝ)) := by
  by_cases hH : H = 0
  · subst H
    simp [deadlineIndicatorInformation_zero, deadlineEfficiency]
  have hx : 0 < (rate θ : ℝ) * (H : ℝ) :=
    mul_pos hr (by exact_mod_cast (pos_iff_ne_zero.2 hH : 0 < H))
  have hden : Real.exp ((rate θ : ℝ) * (H : ℝ)) - 1 ≠ 0 :=
    sub_ne_zero.2 (ne_of_gt (Real.one_lt_exp_iff.2 hx))
  rw [deadlineIndicatorInformation_eq hr hd H]
  unfold deadlineEfficiency
  rw [Real.exp_neg]
  field_simp [hr.ne', hden, Real.exp_ne_zero]

theorem deadlineIndicatorInformation_le_optimal
    {rate : ℝ → ℝ≥0} {dr θ : ℝ}
    (hr : 0 < (rate θ : ℝ)) (hd : HasDerivAt (fun s => (rate s : ℝ)) dr θ)
    {β : ℝ} (hβ : β ∈ Set.Ioo (Real.log 2) 2)
    (hroot : β = 2 * (1 - Real.exp (-β))) (H : ℝ≥0) :
    deadlineIndicatorInformation rate θ H ≤ (dr / (rate θ : ℝ)) ^ 2 * (β * (2 - β)) := by
  rw [deadlineIndicatorInformation_eq_efficiency hr hd H]
  exact mul_le_mul_of_nonneg_left
    (deadlineEfficiency_le_optimal hβ hroot (mul_nonneg hr.le H.coe_nonneg)) (sq_nonneg _)

theorem deadlineIndicatorInformation_eq_optimal_iff
    {rate : ℝ → ℝ≥0} {dr θ : ℝ}
    (hr : 0 < (rate θ : ℝ)) (hd : HasDerivAt (fun s => (rate s : ℝ)) dr θ)
    {β : ℝ} (hβ : β ∈ Set.Ioo (Real.log 2) 2)
    (hroot : β = 2 * (1 - Real.exp (-β))) (H : ℝ≥0) :
    deadlineIndicatorInformation rate θ H = (dr / (rate θ : ℝ)) ^ 2 * (β * (2 - β)) ↔
      dr = 0 ∨ (H : ℝ) = β / (rate θ : ℝ) := by
  rw [deadlineIndicatorInformation_eq_efficiency hr hd H]
  constructor
  · intro he
    by_cases hdr : dr = 0
    · exact Or.inl hdr
    · right
      have hg : (dr / (rate θ : ℝ)) ^ 2 ≠ 0 := pow_ne_zero 2 (div_ne_zero hdr hr.ne')
      have heff : deadlineEfficiency ((rate θ : ℝ) * (H : ℝ)) = β * (2 - β) :=
        mul_left_cancel₀ hg he
      have hexposure : (rate θ : ℝ) * (H : ℝ) = β :=
        (deadlineEfficiency_eq_optimal_iff hβ hroot (mul_nonneg hr.le H.coe_nonneg)).1 heff
      exact (eq_div_iff hr.ne').2 (by nlinarith [hexposure])
  · rintro (hdr | hH)
    · simp [hdr]
    · rw [hH]
      have hexposure : (rate θ : ℝ) * (β / (rate θ : ℝ)) = β := by field_simp
      rw [hexposure, deadlineEfficiency_at_stationary hβ hroot]

theorem exists_optimalDeadline
    {rate : ℝ → ℝ≥0} {dr θ : ℝ}
    (hr : 0 < (rate θ : ℝ)) (hd : HasDerivAt (fun s => (rate s : ℝ)) dr θ)
    {β : ℝ} (hβ : β ∈ Set.Ioo (Real.log 2) 2)
    (hroot : β = 2 * (1 - Real.exp (-β))) :
    ∃ H : ℝ≥0, (H : ℝ) = β / (rate θ : ℝ) ∧
      deadlineIndicatorInformation rate θ H = (dr / (rate θ : ℝ)) ^ 2 * (β * (2 - β)) := by
  have hβpos : 0 < β := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).trans hβ.1
  let H : ℝ≥0 := ⟨β / (rate θ : ℝ), div_nonneg hβpos.le hr.le⟩
  refine ⟨H, rfl, ?_⟩
  exact (deadlineIndicatorInformation_eq_optimal_iff hr hd hβ hroot H).2 (Or.inr rfl)

end Rhone.Statistics.DeadlineOptimalFisher
