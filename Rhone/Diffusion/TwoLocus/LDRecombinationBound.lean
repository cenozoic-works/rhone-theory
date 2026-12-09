/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Rhone.Diffusion.TwoLocus.LDFluctuationGenerator
public import Rhone.Diffusion.TwoLocus.LDRelaxation
public import Mathlib.Analysis.ODE.Gronwall

/-! # Actual strong-recombination linkage disequilibrium concentration. -/

@[expose] public section
namespace Rhone.Diffusion
open MeasureTheory MvPolynomial Filter Topology Set Finset
open scoped NNReal BoundedContinuousFunction Matrix

/-- Source: durrett2008, Thm 8.9, eq. (8.9), pp. 326–327. -/
theorem twoLocus_ld_secondMoment_recombination_bound
    {rho : ℝ} (hRho : 0 ≤ rho) {piA piB : Fin 2 → ℝ} (i0 : Fin 2)
    {z0 : gameteSimplex 2 2} {P : Measure C(ℝ≥0, Fin 2 × Fin 2 → ℝ)}
    (hP : (IsProbabilityMeasure P ∧
      (∀ᵐ w ∂P, w 0 = (z0 : Fin 2 × Fin 2 → ℝ)) ∧
      (∀ᵐ w ∂P, ∀ u : ℝ≥0, w u ∈ gameteSimplex 2 2) ∧
      (∀ f : MvPolynomial (Fin 2 × Fin 2) ℝ,
        ∀ s t : ℝ≥0, s ≤ t →
        ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ l, r l ≤ s) →
        ∀ h : (Fin k → Fin 2 × Fin 2 → ℝ) →ᵇ ℝ,
          (∫ w, (MvPolynomial.eval (w t) f - MvPolynomial.eval (w s) f -
            ∫ u in (s : ℝ)..t, MvPolynomial.eval (w u.toNNReal)
              (twoLocusGenerator 0 0 rho piA piB i0 0 f)) *
              h (fun l => w (r l)) ∂P) = 0))) (t : ℝ≥0) :
    let D : (Fin 2 × Fin 2 → ℝ) → ℝ := fun z => z (0, 0) - (∑ b, z (0, b)) * (∑ a, z (a, 0))
    Integrable (fun w => D (w t) ^ 2) P ∧
      (∫ w, D (w t) ^ 2 ∂P) ≤
        Real.exp (-(6 + 2 * rho) * (t : ℝ)) * D (z0 : Fin 2 × Fin 2 → ℝ) ^ 2 +
          ((5 / 8 : ℝ) / (6 + 2 * rho)) *
            (1 - Real.exp (-(6 + 2 * rho) * (t : ℝ))) := by
  classical
  let G := Fin 2 × Fin 2
  let E := C(ℝ≥0, G → ℝ)
  let D : (G → ℝ) → ℝ := fun z => z (0, 0) - (∑ b, z (0, b)) * (∑ a, z (a, 0))
  let q := twoLocusLDFluctuationPolynomial (2 : Fin 3)
  let A := twoLocusGenerator 0 0 rho piA piB i0 0 q
  let lam : ℝ := 6 + 2 * rho
  have hlam : 0 < lam := by dsimp [lam]; linarith
  have heval (z : G → ℝ) : MvPolynomial.eval z q = D z ^ 2 := by
    norm_num [q, D, twoLocusLDFluctuationPolynomial, margA, margB]
  have hDc : Continuous D := by dsimp [D]; fun_prop
  have hAc : Continuous (fun z : G → ℝ => MvPolynomial.eval z A) :=
    MvPolynomial.continuous_eval A
  have hpoint (z : G → ℝ) (hz : z ∈ gameteSimplex 2 2) :
      MvPolynomial.eval z A ≤ (5 / 8 : ℝ) - lam * D z ^ 2 := by
    have hsum : z (0, 0) + z (0, 1) + z (1, 0) + z (1, 1) = 1 := by
      simpa only [Fintype.sum_prod_type, Fin.sum_univ_two, add_assoc] using hz.2
    have h00 := hz.1 (0, 0)
    have h01 := hz.1 (0, 1)
    have h10 := hz.1 (1, 0)
    have h11 := hz.1 (1, 1)
    let x : ℝ := z (0, 0) + z (0, 1)
    let y : ℝ := z (0, 0) + z (1, 0)
    have hx : x ∈ Icc (0 : ℝ) 1 := by dsimp [x]; constructor <;> linarith
    have hy : y ∈ Icc (0 : ℝ) 1 := by dsimp [y]; constructor <;> linarith
    have hdet : D z = z (0, 0) * z (1, 1) - z (0, 1) * z (1, 0) := by
      have hh : z (1, 1) = 1 - z (0, 0) - z (0, 1) - z (1, 0) := by linarith
      dsimp [D]
      simp only [Fin.sum_univ_two]
      rw [hh]
      ring
    have hprod1 : z (0, 0) * z (1, 1) ≤ (1 / 4 : ℝ) := by
      have hh : 0 ≤ (1 - (z (0, 0) + z (1, 1))) *
          (1 + (z (0, 0) + z (1, 1))) := mul_nonneg (by linarith) (by linarith)
      nlinarith [sq_nonneg (z (0, 0) - z (1, 1))]
    have hprod2 : z (0, 1) * z (1, 0) ≤ (1 / 4 : ℝ) := by
      have hh : 0 ≤ (1 - (z (0, 1) + z (1, 0))) *
          (1 + (z (0, 1) + z (1, 0))) := mul_nonneg (by linarith) (by linarith)
      nlinarith [sq_nonneg (z (0, 1) - z (1, 0))]
    have hD : |D z| ≤ (1 / 4 : ℝ) := by
      rw [hdet, abs_le]
      constructor <;> nlinarith [mul_nonneg h00 h11, mul_nonneg h01 h10]
    have hux : 0 ≤ x * (1 - x) := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
    have huy : 0 ≤ y * (1 - y) := mul_nonneg hy.1 (sub_nonneg.mpr hy.2)
    have hux' : x * (1 - x) ≤ (1 / 4 : ℝ) := by nlinarith [sq_nonneg (x - 1 / 2)]
    have huy' : y * (1 - y) ≤ (1 / 4 : ℝ) := by nlinarith [sq_nonneg (y - 1 / 2)]
    have hu : x * (1 - x) * y * (1 - y) ≤ (1 / 16 : ℝ) := by
      have hh := mul_le_mul hux' huy' huy (by norm_num : 0 ≤ (1 / 4 : ℝ))
      nlinarith
    have hfx : |1 - 2 * x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hfy : |1 - 2 * y| ≤ 1 := abs_le.mpr ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have hv : D z * (1 - 2 * x) * (1 - 2 * y) ≤ (1 / 4 : ℝ) := by
      calc
        _ ≤ |D z * (1 - 2 * x) * (1 - 2 * y)| := le_abs_self _
        _ = |D z| * |1 - 2 * x| * |1 - 2 * y| := by rw [abs_mul, abs_mul]
        _ ≤ (1 / 4 : ℝ) * 1 * 1 :=
          mul_le_mul (mul_le_mul hD hfx (abs_nonneg _) (by norm_num)) hfy
            (abs_nonneg _) (by norm_num)
        _ = 1 / 4 := by norm_num
    have hg := twoLocusGenerator_ld_fluctuation rho piA piB i0 hz.2 (2 : Fin 3)
    have hg' : MvPolynomial.eval z A =
        2 * (x * (1 - x) * y * (1 - y)) +
          2 * (D z * (1 - 2 * x) * (1 - 2 * y)) - lam * D z ^ 2 := by
      convert hg using 1
      norm_num [A, q, D, x, y, lam, twoLocusLDFluctuationMatrix,
          twoLocusLDFluctuationPolynomial, margA, margB, Fin.sum_univ_succ]
      ring1
    rw [hg']
    linarith
  let : IsProbabilityMeasure P := hP.1
  let Y : ℝ → E → ℝ := fun u w => D (w u.toNNReal) ^ 2
  let F : ℝ → E → ℝ := fun u w => MvPolynomial.eval (w u.toNNReal) A
  let m : ℝ → ℝ := fun u => ∫ w, Y u w ∂P
  let b : ℝ → ℝ := fun u => ∫ w, F u w ∂P
  have hYjoint : Continuous (Function.uncurry Y) := by
    dsimp only [Function.uncurry, Y]
    exact (hDc.comp (continuous_eval.comp
      (continuous_snd.prodMk (continuous_real_toNNReal.comp continuous_fst)))).pow 2
  have hFjoint : Continuous (Function.uncurry F) := by
    dsimp only [Function.uncurry, F]
    exact hAc.comp (continuous_eval.comp
      (continuous_snd.prodMk (continuous_real_toNNReal.comp continuous_fst)))
  have hYc (u : ℝ) : Continuous (Y u) := by
    exact (hDc.comp (continuous_eval_const u.toNNReal)).pow 2
  have hFc (u : ℝ) : Continuous (F u) := hAc.comp (continuous_eval_const u.toNNReal)
  have hYtime (w : E) : Continuous (fun u => Y u w) :=
    (hDc.comp (w.continuous.comp continuous_real_toNNReal)).pow 2
  have hFtime (w : E) : Continuous (fun u => F u w) :=
    hAc.comp (w.continuous.comp continuous_real_toNNReal)
  obtain ⟨B, hB⟩ := isCompact_gameteSimplex.exists_bound_of_continuousOn
    (hDc.pow 2).continuousOn
  obtain ⟨C, hC⟩ := isCompact_gameteSimplex.exists_bound_of_continuousOn hAc.continuousOn
  have hYbound (u : ℝ) : ∀ᵐ w ∂P, ‖Y u w‖ ≤ |B| := by
    filter_upwards [hP.2.2.1] with w hw
    exact (hB _ (hw _)).trans (le_abs_self B)
  have hFbound (u : ℝ) : ∀ᵐ w ∂P, ‖F u w‖ ≤ |C| := by
    filter_upwards [hP.2.2.1] with w hw
    exact (hC _ (hw _)).trans (le_abs_self C)
  have hYi (u : ℝ) : Integrable (Y u) P :=
    Integrable.of_bound (hYc u).aestronglyMeasurable |B| (hYbound u)
  have hFi (u : ℝ) : Integrable (F u) P :=
    Integrable.of_bound (hFc u).aestronglyMeasurable |C| (hFbound u)
  have hmc : Continuous m := continuous_of_dominated
    (fun u => (hYc u).aestronglyMeasurable) hYbound (integrable_const |B|)
      (Eventually.of_forall hYtime)
  have hbc : Continuous b := continuous_of_dominated
    (fun u => (hFc u).aestronglyMeasurable) hFbound (integrable_const |C|)
      (Eventually.of_forall hFtime)
  have hm0 : m 0 = D (z0 : G → ℝ) ^ 2 := by
    have he : Y 0 =ᵐ[P] fun _ => D (z0 : G → ℝ) ^ 2 := by
      filter_upwards [hP.2.1] with w hw
      simp only [Y, Real.toNNReal_zero, hw]
    rw [show m 0 = ∫ w, Y 0 w ∂P from rfl, integral_congr_ae he]
    simp
  have hmEq (u : ℝ) (hu : 0 ≤ u) : m u = m 0 + ∫ v in (0 : ℝ)..u, b v := by
    have hprod : Integrable (Function.uncurry F)
        ((volume.restrict (uIoc (0 : ℝ) u)).prod P) := by
      have : IsFiniteMeasure (volume.restrict (uIoc (0 : ℝ) u)) := by
        rw [uIoc_of_le hu]
        infer_instance
      apply Integrable.of_bound hFjoint.aestronglyMeasurable |C|
      exact (Measure.ae_prod_iff_ae_ae
        (isClosed_le hFjoint.norm continuous_const).measurableSet).2
        (Eventually.of_forall hFbound)
    have hswap : (∫ v in (0 : ℝ)..u, b v) = ∫ w, (∫ v in (0 : ℝ)..u, F v w) ∂P :=
      intervalIntegral_integral_swap hprod
    have hJint : Integrable (fun w => ∫ v in (0 : ℝ)..u, F v w) P := by
      simp_rw [intervalIntegral.integral_of_le hu]
      simpa only [uIoc_of_le hu, Function.uncurry] using hprod.integral_prod_right
    have hmp := hP.2.2.2 q 0 u.toNNReal (by positivity) 0 Fin.elim0
      (fun l => l.elim0) (BoundedContinuousFunction.const _ 1)
    have hmp' : (∫ w, Y u w - Y 0 w - (∫ v in (0 : ℝ)..u, F v w) ∂P) = 0 := by
      simpa only [heval, Real.coe_toNNReal _ hu, BoundedContinuousFunction.const_apply,
        mul_one, Y, F, A, NNReal.coe_zero, Real.toNNReal_zero] using hmp
    have hs1 := integral_sub ((hYi u).sub (hYi 0)) hJint
    have hs2 := integral_sub (hYi u) (hYi 0)
    change (∫ w, Y u w - Y 0 w - (∫ v in (0 : ℝ)..u, F v w) ∂P) =
      (∫ w, Y u w - Y 0 w ∂P) - ∫ w, (∫ v in (0 : ℝ)..u, F v w) ∂P at hs1
    change (∫ w, Y u w - Y 0 w ∂P) = m u - m 0 at hs2
    rw [hs1, hs2] at hmp'
    change m u - m 0 - ∫ w, (∫ v in (0 : ℝ)..u, F v w) ∂P = 0 at hmp'
    rw [← hswap] at hmp'
    linarith
  have hd (u : ℝ) (hu : 0 ≤ u) : HasDerivWithinAt m (b u) (Ici u) u := by
    have hh := (hbc.integral_hasStrictDerivAt 0 u).hasDerivAt
      |>.hasDerivWithinAt (s := Ici u)
    exact (hh.const_add (m 0)).congr_of_mem (fun z hz => hmEq z (hu.trans hz)) self_mem_Ici
  have hb (u : ℝ) : b u ≤ -lam * m u + 5 / 8 := by
    have hi := integral_mono_ae (hFi u)
      ((integrable_const (5 / 8 : ℝ)).sub ((hYi u).const_mul lam)) (by
        filter_upwards [hP.2.2.1] with w hw
        exact hpoint _ (hw _))
    change (∫ w, F u w ∂P) ≤ ∫ w, (5 / 8 : ℝ) - lam * Y u w ∂P at hi
    rw [integral_sub (integrable_const _) ((hYi u).const_mul lam), integral_const_mul] at hi
    simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul, m, b, sub_eq_add_neg,
      neg_mul, add_comm] using hi
  have hbound := le_gronwallBound_of_liminf_deriv_right_le
    (f := m) (f' := b) (δ := m 0) (K := -lam) (ε := 5 / 8)
    (a := 0) (b := (t : ℝ)) hmc.continuousOn
    (fun u hu _ hr => (hd u hu.1).liminf_right_slope_le hr) le_rfl (fun u _ => hb u)
    (t : ℝ) ⟨t.coe_nonneg, le_rfl⟩
  rw [gronwallBound_of_K_ne_0 (neg_ne_zero.mpr hlam.ne'), sub_zero, hm0] at hbound
  refine ⟨?_, ?_⟩
  · simpa only [Y, Real.toNNReal_coe] using hYi (t : ℝ)
  · have he : D (z0 : G → ℝ) ^ 2 * Real.exp (-lam * (t : ℝ)) +
        (5 / 8 : ℝ) / -lam * (Real.exp (-lam * (t : ℝ)) - 1) =
      Real.exp (-lam * (t : ℝ)) * D (z0 : G → ℝ) ^ 2 +
        ((5 / 8 : ℝ) / lam) * (1 - Real.exp (-lam * (t : ℝ))) := by rw [div_neg]; ring
    change m t ≤ D (z0 : G → ℝ) ^ 2 * Real.exp (-lam * (t : ℝ)) +
      (5 / 8 : ℝ) / -lam * (Real.exp (-lam * (t : ℝ)) - 1) at hbound
    rw [he] at hbound
    simpa only [m, Y, D, lam, Real.toNNReal_coe] using hbound

end Rhone.Diffusion
