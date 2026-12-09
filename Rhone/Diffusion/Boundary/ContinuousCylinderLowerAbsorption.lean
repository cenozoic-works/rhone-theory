/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Rhone.Diffusion.Boundary.ContinuousCylinderLowerCutoff

/-!
# Absorption of bounded nonnegative coordinate supermartingales -/

@[expose] public section
namespace Rhone.Diffusion
open MeasureTheory Polynomial Filter Topology Set Rhone.Probability
open scoped NNReal BoundedContinuousFunction

theorem lower_absorbing_ae_of_coordinate_supermartingale
    {P : Measure C(ℝ≥0, ℝ)} [IsProbabilityMeasure P]
    (hmem : ∀ᵐ w ∂P, ∀ t : ℝ≥0, w t ∈ Set.Icc (0 : ℝ) 1)
    (hSuper : ∀ s t : ℝ≥0, s ≤ t →
      ∀ k : ℕ, ∀ r : Fin k → ℝ≥0, (∀ j, r j ≤ s) →
      ∀ h : (Fin k → ℝ) →ᵇ ℝ, (∀ z, 0 ≤ h z) →
        (∫ w, (w t-w s)*h (fun j => w (r j)) ∂P) ≤ 0) :
    ∀ᵐ w ∂P, ∀ s t : ℝ≥0, s ≤ t → w s = 0 → w t = 0 := by
  classical
  have hterminal (T : ℝ≥0) :
      ∀ᵐ w ∂P, w ∈ wfHitsBy 0 T → w T = 0 := by
    let d : C(ℝ≥0, ℝ) → ℝ := fun w => clampUnit (w T)
    have hd0 (w : C(ℝ≥0, ℝ)) : 0 ≤ d w := (clampUnit_mem (w T)).1
    have hd1 (w : C(ℝ≥0, ℝ)) : d w ≤ 1 := (clampUnit_mem (w T)).2
    have hdc : Continuous d := continuous_clampUnit.comp (continuous_eval_const T)
    have hdI : Integrable d P := Integrable.of_bound hdc.aestronglyMeasurable 1
      (Eventually.of_forall fun w => by rw [Real.norm_eq_abs, abs_of_nonneg (hd0 w)]; exact hd1 w)
    let G := (wfHitsBy 0 T).indicator d
    have hGI : Integrable G P := hdI.indicator (isClosed_wfHitsBy 0 T).measurableSet
    have hG0 (w : C(ℝ≥0, ℝ)) : 0 ≤ G w := Set.indicator_nonneg (fun w _ => hd0 w) _
    have hle (epsilon : ℝ) (hepsilon : 0 < epsilon) : (∫ w, G w ∂P) ≤ epsilon := by
      let F : C(ℝ≥0, ℝ) → ℝ := fun w =>
        d w * max (1 - wfPathMinDist 0 T w / epsilon) 0
      have hmin0 (w : C(ℝ≥0, ℝ)) : 0 ≤ wfPathMinDist 0 T w := by
        have hne : (Icc (0 : ℝ≥0) T).Nonempty := ⟨0, bot_le, bot_le⟩
        change 0 ≤ sInf ((fun u : ℝ≥0 => |w u - (0 : ℝ)|) '' Icc 0 T)
        apply le_csInf (hne.image _)
        rintro _ ⟨t, ht, rfl⟩
        exact abs_nonneg _
      have hFc : Continuous F := hdc.mul
        ((continuous_const.sub ((continuous_wfPathMinDist 0 T).div_const epsilon)).max
          continuous_const)
      have hFI : Integrable F P := Integrable.of_bound hFc.aestronglyMeasurable 1
        (Eventually.of_forall fun w => by
          have hcut0 : 0 ≤ max (1 - wfPathMinDist 0 T w / epsilon) 0 := le_max_right _ _
          have hcut1 : max (1 - wfPathMinDist 0 T w / epsilon) 0 ≤ 1 :=
            max_le (sub_le_self _ (div_nonneg (hmin0 w) hepsilon.le)) zero_le_one
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hd0 w) hcut0)]
          calc F w ≤ 1 * 1 := mul_le_mul (hd1 w) hcut1 hcut0 zero_le_one
               _ = 1 := one_mul 1)
      have hGF (w : C(ℝ≥0, ℝ)) : G w ≤ F w := by
        by_cases hw : w ∈ wfHitsBy 0 T
        · have hm := (wfPathMinDist_eq_zero_iff 0 T w).2 hw
          simp only [G, Set.indicator_of_mem hw, F, hm, zero_div, sub_zero,
            max_eq_left zero_le_one, mul_one, le_refl]
        · rw [show G w = 0 from Set.indicator_of_notMem hw d]
          exact mul_nonneg (hd0 _) (le_max_right _ _)
      exact (integral_mono hGI hFI hGF).trans
        (integral_lower_boundary_cutoff_le_of_coordinate_supermartingale hmem hSuper T hepsilon)
    have hle0 : (∫ w, G w ∂P) ≤ 0 :=
      le_of_forall_pos_le_add fun epsilon hepsilon => by simpa using hle epsilon hepsilon
    have hzero : (∫ w, G w ∂P) = 0 := le_antisymm hle0 (integral_nonneg hG0)
    rw [integral_eq_zero_iff_of_nonneg hG0 hGI] at hzero
    filter_upwards [hzero, hmem] with w hw hws hhit
    have he : G w = d w := Set.indicator_of_mem hhit d
    rw [he] at hw
    change clampUnit (w T) = 0 at hw
    rw [clampUnit_of_mem (hws T)] at hw
    exact hw
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq ℝ≥0
  filter_upwards [ae_all_iff.2 (fun n => hterminal (u n))] with w hw0
  intro s t hst hs
  have hclosed : IsClosed (Iic s ∪ {v : ℝ≥0 | w v = (0 : ℝ)}) :=
    isClosed_Iic.union (isClosed_eq w.continuous continuous_const)
  have hsub : range u ⊆ Iic s ∪ {v : ℝ≥0 | w v = (0 : ℝ)} := by
    rintro _ ⟨n, rfl⟩
    by_cases hn : u n ≤ s
    · exact Or.inl hn
    · exact Or.inr (hw0 n ⟨s, (not_le.mp hn).le, hs⟩)
  have ht : t ∈ Iic s ∪ {v : ℝ≥0 | w v = (0 : ℝ)} :=
    closure_minimal hsub hclosed (by rw [hu.closure_range]; exact mem_univ t)
  rcases ht with hts | ht
  · have hts' : t = s := le_antisymm hts hst
    simpa only [hts'] using hs
  · exact ht

end Rhone.Diffusion
