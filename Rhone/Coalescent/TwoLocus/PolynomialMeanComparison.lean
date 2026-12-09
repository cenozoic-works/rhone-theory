/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.TwoLocus.ProcessEntropy
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Generator comparison for expected two-locus polynomial observables -/

@[expose] public section

namespace Rhone.Coalescent

open MeasureTheory MvPolynomial Diffusion Set Filter
open scoped NNReal BoundedContinuousFunction

variable {KA KB : ℕ} {θA θB ρ : ℝ} {πA : Fin KA → ℝ} {πB : Fin KB → ℝ}
variable {i₀ : Fin KA} {σ : ℝ} {ν : Measure (gameteSimplex KA KB)}
variable {P : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ)}

noncomputable def twoLocusPolynomialMean
    (P : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ))
    (f : MvPolynomial (Fin KA × Fin KB) ℝ) (t : ℝ) : ℝ :=
  ∫ w, eval (w t.toNNReal) f ∂P

private theorem polynomial_integrable_path (hmem : ∀ᵐ w ∂P, ∀ t, w t ∈ gameteSimplex KA KB)
    [IsProbabilityMeasure P] (f : MvPolynomial (Fin KA × Fin KB) ℝ) (t : ℝ) :
    Integrable (fun w : C(ℝ≥0, Fin KA × Fin KB → ℝ) => eval (w t.toNNReal) f) P := by
  obtain ⟨B, hB⟩ := exists_bound_eval_gameteSimplex f
  refine Integrable.of_bound
    ((MvPolynomial.continuous_eval f).comp (continuous_eval_const t.toNNReal)).aestronglyMeasurable
    B ?_
  filter_upwards [hmem] with w hw
  exact hB _ (hw _)

theorem IsTwoLocusProcessLaw.continuous_polynomialMean
    (hP : IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ ν P)
    (f : MvPolynomial (Fin KA × Fin KB) ℝ) : Continuous (twoLocusPolynomialMean P f) := by
  let : IsProbabilityMeasure P := hP.isProbabilityMeasure
  obtain ⟨B, hB⟩ := exists_bound_eval_gameteSimplex f
  apply continuous_of_dominated (bound := fun _ => B)
  · exact fun t => ((MvPolynomial.continuous_eval f).comp
      (continuous_eval_const t.toNNReal)).aestronglyMeasurable
  · intro t
    filter_upwards [hP.mem] with w hw
    exact hB _ (hw _)
  · exact integrable_const _
  · apply Eventually.of_forall
    intro w
    exact (MvPolynomial.continuous_eval f).comp
      (w.continuous.comp continuous_real_toNNReal)

theorem IsTwoLocusProcessLaw.polynomialMean_eq_initial_add_integral
    (hP : IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ ν P)
    (f : MvPolynomial (Fin KA × Fin KB) ℝ) {t : ℝ} (ht : 0 ≤ t) :
    twoLocusPolynomialMean P f t = twoLocusPolynomialMean P f 0 +
      ∫ u in (0 : ℝ)..t, twoLocusPolynomialMean P
        (twoLocusGenerator θA θB ρ πA πB i₀ σ f) u := by
  let : IsProbabilityMeasure P := hP.isProbabilityMeasure
  let G := Fin KA × Fin KB
  let E := C(ℝ≥0, G → ℝ)
  let g := twoLocusGenerator θA θB ρ πA πB i₀ σ f
  let b (u : ℝ) (w : E) := eval (w u.toNNReal) g
  let F (w : E) := ∫ u in (0 : ℝ)..t, b u w
  have hjoint : Continuous (Function.uncurry b) := by
    apply (MvPolynomial.continuous_eval g).comp
    exact continuous_eval.comp
      (continuous_snd.prodMk (continuous_real_toNNReal.comp continuous_fst))
  obtain ⟨B, hB⟩ := exists_bound_eval_gameteSimplex g
  have hprod : Integrable (Function.uncurry b) ((volume.restrict (uIoc (0 : ℝ) t)).prod P) := by
    have : IsFiniteMeasure (volume.restrict (uIoc (0 : ℝ) t)) := by
      rw [uIoc_of_le ht]
      infer_instance
    apply Integrable.of_bound hjoint.aestronglyMeasurable B
    exact (Measure.ae_prod_iff_ae_ae
      (isClosed_le hjoint.norm continuous_const).measurableSet).2
      (Eventually.of_forall fun u => hP.mem.mono fun w hw => hB _ (hw _))
  have hSwap : (∫ u in (0 : ℝ)..t, twoLocusPolynomialMean P g u) = ∫ w, F w ∂P :=
    intervalIntegral_integral_swap hprod
  have hF : Integrable F P := by
    dsimp only [F]
    simp_rw [intervalIntegral.integral_of_le ht]
    simpa only [uIoc_of_le ht, Function.uncurry] using hprod.integral_prod_right
  have hmp := hP.martingale f 0 t.toNNReal (by positivity) 0 Fin.elim0 (fun j => j.elim0)
    (BoundedContinuousFunction.const _ 1)
  simp only [BoundedContinuousFunction.const_apply, mul_one, NNReal.coe_zero,
    Real.coe_toNNReal _ ht] at hmp
  have hh : (∫ w : E, (eval (w t.toNNReal) f - eval (w (0 : ℝ).toNNReal) f) - F w ∂P) = 0 := by
    simpa only [F, b, g, Real.toNNReal_zero] using hmp
  have hh1 := integral_sub ((polynomial_integrable_path hP.mem f t).sub
      (polynomial_integrable_path hP.mem f 0)) hF
  have hh2 := integral_sub (polynomial_integrable_path hP.mem f t)
      (polynomial_integrable_path hP.mem f 0)
  simp only [Pi.sub_apply] at hh1 hh2
  rw [hh1, hh2, ← hSwap] at hh
  change twoLocusPolynomialMean P f t - twoLocusPolynomialMean P f 0 -
    (∫ u in (0 : ℝ)..t, twoLocusPolynomialMean P g u) = 0 at hh
  linarith

theorem IsTwoLocusProcessLaw.hasDerivWithinAt_polynomialMean
    (hP : IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ ν P)
    (f : MvPolynomial (Fin KA × Fin KB) ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (twoLocusPolynomialMean P f)
      (twoLocusPolynomialMean P (twoLocusGenerator θA θB ρ πA πB i₀ σ f) t) (Ici 0) t := by
  let g := twoLocusGenerator θA θB ρ πA πB i₀ σ f
  have hc := hP.continuous_polynomialMean g
  have hd := ((hc.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add
    (twoLocusPolynomialMean P f 0)).hasDerivWithinAt (s := Ici 0)
  exact hd.congr_of_mem (fun _ hu => hP.polynomialMean_eq_initial_add_integral f hu) ht

theorem IsTwoLocusProcessLaw.polynomialMean_exp_bounds
    (hP : IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ ν P)
    (f : MvPolynomial (Fin KA × Fin KB) ℝ) (a b : ℝ)
    (hgen : ∀ x : gameteSimplex KA KB, a * eval x.val f ≤
      eval x.val (twoLocusGenerator θA θB ρ πA πB i₀ σ f) ∧
      eval x.val (twoLocusGenerator θA θB ρ πA πB i₀ σ f) ≤ b * eval x.val f)
    {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (a * t) * twoLocusPolynomialMean P f 0 ≤ twoLocusPolynomialMean P f t ∧
    twoLocusPolynomialMean P f t ≤ Real.exp (b * t) * twoLocusPolynomialMean P f 0 := by
  let : IsProbabilityMeasure P := hP.isProbabilityMeasure
  let m := twoLocusPolynomialMean P f
  let g := twoLocusGenerator θA θB ρ πA πB i₀ σ f
  let d := twoLocusPolynomialMean P g
  have hInt (u : ℝ) (k : ℝ) : Integrable (fun w : C(ℝ≥0, Fin KA × Fin KB → ℝ) =>
      k * eval (w u.toNNReal) f) P := (polynomial_integrable_path hP.mem f u).const_mul k
  have hbnd (u : ℝ) : a * m u ≤ d u ∧ d u ≤ b * m u := by
    have hLower := integral_mono_ae (hInt u a) (polynomial_integrable_path hP.mem g u) (by
      filter_upwards [hP.mem] with w hw
      exact (hgen ⟨w u.toNNReal, hw _⟩).1)
    have hUpper := integral_mono_ae (polynomial_integrable_path hP.mem g u) (hInt u b) (by
      filter_upwards [hP.mem] with w hw
      exact (hgen ⟨w u.toNNReal, hw _⟩).2)
    simpa only [m, d, twoLocusPolynomialMean, integral_const_mul] using And.intro hLower hUpper
  let W (k u : ℝ) := Real.exp (-k * u) * m u
  let D (k u : ℝ) := Real.exp (-k * u) * (d u - k * m u)
  have hW (k : ℝ) : Continuous (W k) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (hP.continuous_polynomialMean f)
  have hderiv (k u : ℝ) (hu : u ∈ interior (Ici (0 : ℝ))) :
      HasDerivWithinAt (W k) (D k u) (interior (Ici (0 : ℝ))) u := by
    have h0 : 0 ≤ u := interior_subset hu
    have hd := (((hasDerivAt_id u).const_mul (-k)).exp.hasDerivWithinAt (s := Ici 0)).mul
      (hP.hasDerivWithinAt_polynomialMean f h0)
    have ht' := hd.mono (s := interior (Ici (0 : ℝ))) interior_subset
    change HasDerivWithinAt (W k) _ _ u at ht'
    convert ht' using 1
    simp only [D, m, d, id_eq, mul_one]
    ring
  have hm : MonotoneOn (W a) (Ici 0) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (hW a).continuousOn (hderiv a) fun u _ =>
      mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (hbnd u).1)
  have hM : AntitoneOn (W b) (Ici 0) := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (hW b).continuousOn (hderiv b) fun u _ =>
      mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (hbnd u).2)
  have hlo := hm (show (0 : ℝ) ∈ Ici 0 from le_rfl) ht ht
  have hhi := hM (show (0 : ℝ) ∈ Ici 0 from le_rfl) ht ht
  simp only [W, mul_zero, Real.exp_zero, inv_one, one_mul, neg_mul, Real.exp_neg] at hlo hhi
  exact ⟨(le_inv_mul_iff₀ (Real.exp_pos _)).1 hlo,
    (inv_mul_le_iff₀ (Real.exp_pos _)).1 hhi⟩

end Rhone.Coalescent
