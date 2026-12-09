/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Probability.Process.Filtration
public import Mathlib.Probability.Process.FiniteDimensionalLaws
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Conditional expectation from bounded continuous cylinder tests -/

@[expose] public section

namespace Rhone.Probability

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BoundedContinuousFunction

theorem setIntegral_zero_of_integral_mul_cylinder_eq_zero
    {T Ω X : Type*} [Preorder T] [MeasurableSpace Ω]
    [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (Y : T → Ω → X) (hY : ∀ j, StronglyMeasurable (Y j))
    {μ : Measure Ω} {D : Ω → ℝ} (hD : Integrable D μ) (s : T)
    (h : ∀ (k : ℕ) (r : Fin k → T), (∀ j, r j ≤ s) →
      ∀ H : (Fin k → X) →ᵇ ℝ,
        (∫ w, D w * H (fun j => Y (r j) w) ∂μ) = 0)
    (A : Set Ω) (hA : MeasurableSet[Filtration.natural Y hY s] A) :
    (∫ w in A, D w ∂μ) = 0 := by
  classical
  let Yₛ : Ω → Iic s → X := fun w j => Y j w
  have hy : Measurable Yₛ := Measurable.of_eval fun j => (hY j).measurable
  let density : Bool → Ω → ℝ := fun b w => max (if b then D w else -D w) 0
  have hdi (b : Bool) : Integrable (density b) μ := by
    cases b
    · simpa [density] using hD.neg_part
    · simpa [density] using hD.pos_part
  have hd0 (b : Bool) (w : Ω) : 0 ≤ density b w := le_max_right _ _
  have hsub (w : Ω) : density true w - density false w = D w := by
    by_cases hw : 0 ≤ D w
    · simp [density, max_eq_left hw, max_eq_right (neg_nonpos.mpr hw)]
    · have hw' := le_of_not_ge hw
      simp [density, max_eq_right hw', max_eq_left (neg_nonneg.mpr hw')]
  let ν (b : Bool) := μ.withDensity fun w => ENNReal.ofReal (density b w)
  have hfinite (b : Bool) : IsFiniteMeasure (ν b) :=
    isFiniteMeasure_withDensity ((lintegral_ofReal_ne_top_iff_integrable
      (hdi b).aestronglyMeasurable (ae_of_all _ (hd0 b))).2 (hdi b))
  have hν (b : Bool) (g : Ω → ℝ) :
      (∫ w, g w ∂ν b) = ∫ w, density b w * g w ∂μ := by
    rw [integral_withDensity_eq_integral_toReal_smul₀
      (hdi b).aestronglyMeasurable.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (hd0 b _)]
  have hνdiff (g : Ω → ℝ) (hgm : Measurable g) (B : ℝ) (hgb : ∀ w, ‖g w‖ ≤ B) :
      (∫ w, g w ∂ν true) - (∫ w, g w ∂ν false) = ∫ w, D w * g w ∂μ := by
    simp only [hν]
    have hi (b : Bool) : Integrable (fun w => density b w * g w) μ :=
      (hdi b).mul_bdd hgm.aestronglyMeasurable (ae_of_all _ hgb)
    rw [← integral_sub (hi true) (hi false)]
    congr 1
    funext w
    rw [← sub_mul, hsub]
  have hrest (I : Finset (Iic s)) :
      (ν true).map (fun w => I.restrict (Yₛ w)) =
        (ν false).map (fun w => I.restrict (Yₛ w)) := by
    have : IsFiniteMeasure (ν true) := hfinite true
    have : IsFiniteMeasure (ν false) := hfinite false
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro H
    have hrm : Measurable (fun w => I.restrict (Yₛ w)) := (I.measurable_restrict).comp hy
    rw [integral_map hrm.aemeasurable H.continuous.aestronglyMeasurable,
      integral_map hrm.aemeasurable H.continuous.aestronglyMeasurable]
    apply sub_eq_zero.mp
    rw [hνdiff (fun w => H (I.restrict (Yₛ w))) (H.continuous.measurable.comp hrm)
      ‖H‖ (fun _ => H.norm_coe_le_norm _)]
    let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
    let r : Fin (Fintype.card I) → T := fun j => (e.symm j).val.val
    let K : (Fin (Fintype.card I) → X) →ᵇ ℝ :=
      H.compContinuous ⟨fun z i => z (e i), continuous_pi fun i => continuous_apply (e i)⟩
    have he (w : Ω) : K (fun j => Y (r j) w) = H (I.restrict (Yₛ w)) := by
      simp only [K, BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk]
      congr 1
      funext j
      simp [r, Yₛ]
    simpa only [he] using h (Fintype.card I) r (fun j => (e.symm j).val.property) K
  have hmap : (ν true).map Yₛ = (ν false).map Yₛ := by
    have : IsFiniteMeasure (ν true) := hfinite true
    have : IsFiniteMeasure (ν false) := hfinite false
    have h₁ := isProjectiveLimit_map (X := fun (j : Iic s) w => Y j w)
      (P := ν true) hy.aemeasurable
    have h₂ := isProjectiveLimit_map (X := fun (j : Iic s) w => Y j w)
      (P := ν false) hy.aemeasurable
    change IsProjectiveLimit ((ν true).map Yₛ)
      (fun I => (ν true).map (fun w => I.restrict (Yₛ w))) at h₁
    rw [funext hrest] at h₁
    exact h₁.unique h₂
  have hAm : MeasurableSet A := (Filtration.natural Y hY).le s A hA
  rw [Filtration.natural_eq_comap] at hA
  obtain ⟨U, hU, hpre⟩ := hA
  let g : (Iic s → X) → ℝ := U.indicator fun _ => 1
  have hgm : Measurable g := measurable_const.indicator hU
  have hg (w : Ω) : (A.indicator D) w = D w * g (Yₛ w) := by
    have hw : w ∈ A ↔ Yₛ w ∈ U := hpre.symm ▸ Iff.rfl
    by_cases hwA : w ∈ A
    · simp [hwA, g, hw.mp hwA]
    · simp [hwA, g, mt hw.mpr hwA]
  rw [← integral_indicator hAm, show A.indicator D = fun w => D w * g (Yₛ w) from funext hg,
    ← hνdiff (fun w => g (Yₛ w)) (hgm.comp hy) 1 (fun w => by
      by_cases hw : Yₛ w ∈ U <;> simp [g, hw]),
    ← integral_map hy.aemeasurable hgm.aestronglyMeasurable,
    ← integral_map hy.aemeasurable hgm.aestronglyMeasurable, hmap, sub_self]

theorem condExp_natural_eq_of_integral_mul_cylinder_eq
    {T Ω X : Type*} [Preorder T] [MeasurableSpace Ω]
    [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (Y : T → Ω → X) (hY : ∀ j, StronglyMeasurable (Y j))
    {μ : Measure Ω} [IsFiniteMeasure μ] {f g : Ω → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (s : T)
    (hgm : AEStronglyMeasurable[Filtration.natural Y hY s] g μ)
    (h : ∀ (k : ℕ) (r : Fin k → T), (∀ j, r j ≤ s) →
      ∀ H : (Fin k → X) →ᵇ ℝ,
        (∫ w, f w * H (fun j => Y (r j) w) ∂μ) =
          ∫ w, g w * H (fun j => Y (r j) w) ∂μ) :
    μ[f | Filtration.natural Y hY s] =ᵐ[μ] g := by
  apply (ae_eq_condExp_of_forall_setIntegral_eq ((Filtration.natural Y hY).le s) hf
    (fun _ _ _ => hg.integrableOn) ?_ hgm).symm
  intro A hA _
  have hz := setIntegral_zero_of_integral_mul_cylinder_eq_zero Y hY (hf.sub hg) s
    (fun k r hr H => by
      have hH : Measurable (fun w => H (fun j => Y (r j) w)) :=
        H.continuous.measurable.comp (Measurable.of_eval fun j => (hY (r j)).measurable)
      have hHb : ∀ᵐ w ∂μ, ‖H (fun j => Y (r j) w)‖ ≤ ‖H‖ :=
        ae_of_all _ fun _ => H.norm_coe_le_norm _
      simp only [Pi.sub_apply, sub_mul]
      rw [integral_sub (hf.mul_bdd hH.aestronglyMeasurable hHb)
        (hg.mul_bdd hH.aestronglyMeasurable hHb), h k r hr H, sub_self]) A hA
  change (∫ w in A, f w - g w ∂μ) = 0 at hz
  rw [integral_sub hf.integrableOn hg.integrableOn] at hz
  exact (sub_eq_zero.mp hz).symm

end Rhone.Probability
