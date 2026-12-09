/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Rhone.Diffusion.TwoLocus.LDRecombinationBound

/-! # Actual polynomial expectation bounds from the neutral generator. -/

@[expose] public section
namespace Rhone.Diffusion
open MeasureTheory MvPolynomial Filter Topology Set Finset
open scoped NNReal BoundedContinuousFunction Matrix

theorem twoLocus_polynomial_expectation_le_of_generator_le
    {rho : ℝ} {piA piB : Fin 2 → ℝ} (i0 : Fin 2)
    {z0 : gameteSimplex 2 2} {P : Measure C(ℝ≥0, Fin 2 × Fin 2 → ℝ)}
    (hP : IsProbabilityMeasure P ∧
      (∀ᵐ w ∂P, w 0 = (z0 : Fin 2 × Fin 2 → ℝ)) ∧
      (∀ᵐ w ∂P, ∀ u : ℝ≥0, w u ∈ gameteSimplex 2 2) ∧
      (∀ f : MvPolynomial (Fin 2 × Fin 2) ℝ,
        ∀ s t : ℝ≥0, s ≤ t →
        ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ l, r l ≤ s) →
        ∀ h : (Fin k → Fin 2 × Fin 2 → ℝ) →ᵇ ℝ,
          (∫ w, (MvPolynomial.eval (w t) f - MvPolynomial.eval (w s) f -
            ∫ u in (s : ℝ)..t, MvPolynomial.eval (w u.toNNReal)
              (twoLocusGenerator 0 0 rho piA piB i0 0 f)) *
              h (fun l => w (r l)) ∂P) = 0))
    (p : MvPolynomial (Fin 2 × Fin 2) ℝ) (C : ℝ)
    (hBound : ∀ z ∈ gameteSimplex 2 2,
      MvPolynomial.eval z (twoLocusGenerator 0 0 rho piA piB i0 0 p) ≤ C)
    (t : ℝ≥0) :
    Integrable (fun w => MvPolynomial.eval (w t) p) P ∧
      (∫ w, MvPolynomial.eval (w t) p ∂P) ≤
        MvPolynomial.eval (z0 : Fin 2 × Fin 2 → ℝ) p + C * (t : ℝ) := by
  classical
  let G := Fin 2 × Fin 2
  let E := C(ℝ≥0, G → ℝ)
  let A : MvPolynomial G ℝ → MvPolynomial G ℝ :=
    twoLocusGenerator 0 0 rho piA piB i0 0
  have : IsProbabilityMeasure P := hP.1
  have hIntFun (f : (G → ℝ) → ℝ) (hf : Continuous f) (t : ℝ≥0) :
      Integrable (fun w : E => f (w t)) P := by
    obtain ⟨B, hB⟩ := isCompact_gameteSimplex.exists_bound_of_continuousOn hf.continuousOn
    apply Integrable.of_bound (hf.comp (continuous_eval_const t)).aestronglyMeasurable |B|
    filter_upwards [hP.2.2.1] with w hw
    exact (hB _ (hw t)).trans (le_abs_self B)
  have hInt (p : MvPolynomial G ℝ) (t : ℝ≥0) :
      Integrable (fun w : E => MvPolynomial.eval (w t) p) P :=
    hIntFun _ (MvPolynomial.continuous_eval p) t
  have hCont (p : MvPolynomial G ℝ) :
      Continuous (fun t : ℝ => ∫ w : E, MvPolynomial.eval (w t.toNNReal) p ∂P) := by
    obtain ⟨B, hB⟩ := isCompact_gameteSimplex.exists_bound_of_continuousOn
      (MvPolynomial.continuous_eval p).continuousOn
    apply continuous_of_dominated (bound := fun _ => |B|)
    · intro t
      exact ((MvPolynomial.continuous_eval p).comp
        (continuous_eval_const t.toNNReal)).aestronglyMeasurable
    · intro t
      filter_upwards [hP.2.2.1] with w hw
      exact (hB _ (hw _)).trans (le_abs_self B)
    · exact integrable_const |B|
    · exact Eventually.of_forall fun w => (MvPolynomial.continuous_eval p).comp
        (w.continuous.comp continuous_real_toNNReal)
  have hStart (p : MvPolynomial G ℝ) :
      (∫ w : E, MvPolynomial.eval (w 0) p ∂P) = MvPolynomial.eval (z0 : G → ℝ) p := by
    have he : (fun w : E => MvPolynomial.eval (w 0) p) =ᵐ[P]
        fun _ => MvPolynomial.eval (z0 : G → ℝ) p := by
      filter_upwards [hP.2.1] with w hw
      rw [hw]
    rw [integral_congr_ae he]
    simp
  have hDynkin (p : MvPolynomial G ℝ) (t : ℝ≥0) :
      (∫ w : E, MvPolynomial.eval (w t) p ∂P) = MvPolynomial.eval (z0 : G → ℝ) p +
        ∫ u in (0 : ℝ)..t, (∫ w : E, MvPolynomial.eval (w u.toNNReal) (A p) ∂P) := by
    let F : ℝ → E → ℝ := fun u w => MvPolynomial.eval (w u.toNNReal) (A p)
    have hFc : Continuous (Function.uncurry F) := by
      dsimp only [Function.uncurry, F]
      exact (MvPolynomial.continuous_eval (A p)).comp (continuous_eval.comp
        (continuous_snd.prodMk (continuous_real_toNNReal.comp continuous_fst)))
    obtain ⟨B, hB⟩ := isCompact_gameteSimplex.exists_bound_of_continuousOn
      (MvPolynomial.continuous_eval (A p)).continuousOn
    have hBound (u : ℝ) : ∀ᵐ w : E ∂P, ‖F u w‖ ≤ |B| := by
      filter_upwards [hP.2.2.1] with w hw
      exact (hB _ (hw _)).trans (le_abs_self B)
    have hprod : Integrable (Function.uncurry F)
        ((volume.restrict (uIoc (0 : ℝ) t)).prod P) := by
      have : IsFiniteMeasure (volume.restrict (uIoc (0 : ℝ) t)) := by
        rw [uIoc_of_le t.coe_nonneg]
        infer_instance
      apply Integrable.of_bound hFc.aestronglyMeasurable |B|
      exact (Measure.ae_prod_iff_ae_ae
        (isClosed_le hFc.norm continuous_const).measurableSet).2
        (Eventually.of_forall hBound)
    have hswap : (∫ u in (0 : ℝ)..t, (∫ w : E, F u w ∂P)) =
        ∫ w : E, (∫ u in (0 : ℝ)..t, F u w) ∂P := intervalIntegral_integral_swap hprod
    have hJi : Integrable (fun w : E => ∫ u in (0 : ℝ)..t, F u w) P := by
      simp_rw [intervalIntegral.integral_of_le t.coe_nonneg]
      simpa only [uIoc_of_le t.coe_nonneg, Function.uncurry] using hprod.integral_prod_right
    have hh := hP.2.2.2 p 0 t (by positivity) 0 Fin.elim0
      (fun l => l.elim0) (BoundedContinuousFunction.const _ 1)
    have hh' : (∫ w : E, MvPolynomial.eval (w t) p - MvPolynomial.eval (w 0) p -
        (∫ u in (0 : ℝ)..t, F u w) ∂P) = 0 := by
      simpa only [F, A, NNReal.coe_zero, BoundedContinuousFunction.const_apply, mul_one] using hh
    have hs1 := integral_sub ((hInt p t).sub (hInt p 0)) hJi
    have hs2 := integral_sub (hInt p t) (hInt p 0)
    change (∫ w : E, MvPolynomial.eval (w t) p - MvPolynomial.eval (w 0) p -
        (∫ u in (0 : ℝ)..t, F u w) ∂P) =
      (∫ w : E, MvPolynomial.eval (w t) p - MvPolynomial.eval (w 0) p ∂P) -
        ∫ w : E, (∫ u in (0 : ℝ)..t, F u w) ∂P at hs1
    change (∫ w : E, MvPolynomial.eval (w t) p - MvPolynomial.eval (w 0) p ∂P) =
      (∫ w : E, MvPolynomial.eval (w t) p ∂P) -
        ∫ w : E, MvPolynomial.eval (w 0) p ∂P at hs2
    rw [hs1, hs2, hStart, ← hswap] at hh'
    change (∫ w : E, MvPolynomial.eval (w t) p ∂P) -
      MvPolynomial.eval (z0 : G → ℝ) p -
        (∫ u in (0 : ℝ)..t, (∫ w : E, MvPolynomial.eval (w u.toNNReal) (A p) ∂P)) = 0 at hh'
    linarith
  have hExpected (p : MvPolynomial G ℝ) (C : ℝ)
      (hb : ∀ z ∈ gameteSimplex 2 2, MvPolynomial.eval z (A p) ≤ C) (t : ℝ≥0) :
      (∫ w : E, MvPolynomial.eval (w t) p ∂P) ≤
        MvPolynomial.eval (z0 : G → ℝ) p + C * (t : ℝ) := by
    have hmean (u : ℝ) : (∫ w : E, MvPolynomial.eval (w u.toNNReal) (A p) ∂P) ≤ C := by
      have hi := integral_mono_ae (hInt (A p) u.toNNReal) (integrable_const C) (by
        filter_upwards [hP.2.2.1] with w hw
        exact hb _ (hw _))
      simpa using hi
    have hi := intervalIntegral.integral_mono_on (μ := volume) t.coe_nonneg
      ((hCont (A p)).intervalIntegrable (μ := volume) 0 (t : ℝ)) intervalIntegrable_const
      (fun u _ => hmean u)
    rw [hDynkin]
    have he : (∫ u in (0 : ℝ)..t, (C : ℝ)) = C * (t : ℝ) := by
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      ring
    rw [he] at hi
    exact add_le_add le_rfl hi
  exact ⟨hInt p t, hExpected p C hBound t⟩

end Rhone.Diffusion
