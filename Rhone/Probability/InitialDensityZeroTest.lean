/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Extension of bounded continuous zero tests to initial densities -/

@[expose] public section

namespace Rhone.Probability

open MeasureTheory
open scoped ENNReal BoundedContinuousFunction

theorem integral_initialDensity_eq_zero_of_boundedContinuous {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {X : Ω → ℝ} (hX : Measurable X) {D : Ω → ℝ}
    (hD : AEStronglyMeasurable D P) (C : ℝ) (hbound : ∀ᵐ w ∂P, ‖D w‖ ≤ C)
    (hzero : ∀ g : ℝ →ᵇ ℝ, (∫ w, D w * g (X w) ∂P) = 0)
    (density : ℝ → ℝ≥0∞) (hd : Measurable density)
    [IsFiniteMeasure (P.withDensity (density ∘ X))] :
    ∫ w, D w ∂P.withDensity (density ∘ X) = 0 := by
  let Q := P.withDensity (density ∘ X)
  let pos : Ω → ℝ := fun w => max (D w) 0
  let neg : Ω → ℝ := fun w => max (-D w) 0
  have hDi : Integrable D P := Integrable.of_bound hD C hbound
  have hp : Integrable pos P := hDi.pos_part
  have hn : Integrable neg P := hDi.neg_part
  have hp0 (w : Ω) : 0 ≤ pos w := le_max_right _ _
  have hn0 (w : Ω) : 0 ≤ neg w := le_max_right _ _
  have hparts (w : Ω) : pos w - neg w = D w := by
    by_cases h : 0 ≤ D w
    · simp [pos, neg, max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    · have h' : D w ≤ 0 := (lt_of_not_ge h).le
      simp [pos, neg, max_eq_right h', max_eq_left (neg_nonneg.mpr h')]
  let μp := P.withDensity (fun w => ENNReal.ofReal (pos w))
  let μn := P.withDensity (fun w => ENNReal.ofReal (neg w))
  have : IsFiniteMeasure μp := isFiniteMeasure_withDensity
    ((lintegral_ofReal_ne_top_iff_integrable hp.aestronglyMeasurable
      (ae_of_all _ hp0)).2 hp)
  have : IsFiniteMeasure μn := isFiniteMeasure_withDensity
    ((lintegral_ofReal_ne_top_iff_integrable hn.aestronglyMeasurable
      (ae_of_all _ hn0)).2 hn)
  have hpos (g : Ω → ℝ) : (∫ w, g w ∂μp) = ∫ w, pos w * g w ∂P := by
    rw [integral_withDensity_eq_integral_toReal_smul₀
      hp.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (hp0 _)]
  have hneg (g : Ω → ℝ) : (∫ w, g w ∂μn) = ∫ w, neg w * g w ∂P := by
    rw [integral_withDensity_eq_integral_toReal_smul₀
      hn.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (hn0 _)]
  have hequal : μp.map X = μn.map X := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro g
    have hg : Measurable (fun w => g (X w)) := g.continuous.measurable.comp hX
    have hb : ∀ᵐ w ∂P, ‖g (X w)‖ ≤ ‖g‖ := ae_of_all _ fun w => g.norm_coe_le_norm (X w)
    have hi₁ := hp.mul_bdd hg.aestronglyMeasurable hb
    have hi₂ := hn.mul_bdd hg.aestronglyMeasurable hb
    rw [integral_map hX.aemeasurable g.continuous.aestronglyMeasurable,
      integral_map hX.aemeasurable g.continuous.aestronglyMeasurable, hpos, hneg]
    apply sub_eq_zero.mp
    rw [← integral_sub hi₁ hi₂, ← hzero g]
    apply integral_congr_ae
    filter_upwards [] with w
    rw [← sub_mul, hparts]
  have hQfin := measure_ne_top Q Set.univ
  change P.withDensity (density ∘ X) Set.univ ≠ ∞ at hQfin
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hQfin
  have hlt := ae_lt_top (hd.comp hX) hQfin
  have hnormPos : ∀ᵐ w ∂P, ‖pos w‖ ≤ C := by
    filter_upwards [hbound] with w hw
    rw [Real.norm_eq_abs] at hw
    rw [Real.norm_eq_abs, abs_of_nonneg (hp0 w)]
    exact max_le ((le_abs_self _).trans hw) ((abs_nonneg _).trans hw)
  have hnormNeg : ∀ᵐ w ∂P, ‖neg w‖ ≤ C := by
    filter_upwards [hbound] with w hw
    rw [Real.norm_eq_abs] at hw
    rw [Real.norm_eq_abs, abs_of_nonneg (hn0 w)]
    exact max_le ((neg_le_abs _).trans hw) ((abs_nonneg _).trans hw)
  have hQp : Integrable pos Q := Integrable.of_bound
    (hp.aestronglyMeasurable.mono_ac (withDensity_absolutelyContinuous P _)) C
    ((withDensity_absolutelyContinuous P _).ae_le hnormPos)
  have hQn : Integrable neg Q := Integrable.of_bound
    (hn.aestronglyMeasurable.mono_ac (withDensity_absolutelyContinuous P _)) C
    ((withDensity_absolutelyContinuous P _).ae_le hnormNeg)
  have hreal : Measurable (fun y => (density y).toReal) := hd.ennreal_toReal
  have hprod (g : Ω → ℝ) : (∫ w, g w ∂Q) = ∫ w, (density (X w)).toReal * g w ∂P := by
    rw [integral_withDensity_eq_integral_toReal_smul (hd.comp hX) hlt]
    rfl
  have hsame : (∫ w, pos w ∂Q) = ∫ w, neg w ∂Q := by
    rw [hprod, hprod]
    simp_rw [mul_comm ((density (X _)).toReal)]
    rw [← hpos, ← hneg, ← integral_map hX.aemeasurable hreal.aestronglyMeasurable,
      ← integral_map hX.aemeasurable hreal.aestronglyMeasurable, hequal]
  change ∫ w, D w ∂Q = 0
  simp_rw [← hparts]
  rw [integral_sub hQp hQn, hsame, sub_self]

end Rhone.Probability
