/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Rhone.Diffusion.TwoLocusGenerator
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Complete linkage and a founder marker background -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory MvPolynomial Filter Topology Set
open scoped NNReal BoundedContinuousFunction

theorem twoLocus_completeLinkage_founder_background
    {KA KB : ℕ} {sigma : ℝ}
    {piA : Fin KA → ℝ} {piB : Fin KB → ℝ}
    {i0 : Fin KA} {j0 : Fin KB}
    {x0 : gameteSimplex KA KB}
    {P : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ)}
    (hP : IsProbabilityMeasure P ∧
      (∀ᵐ w ∂P, w 0 = (x0 : Fin KA × Fin KB → ℝ)) ∧
      (∀ᵐ w ∂P, ∀ t : ℝ≥0, w t ∈ gameteSimplex KA KB) ∧
      (∀ f : MvPolynomial (Fin KA × Fin KB) ℝ,
        ∀ s t : ℝ≥0, s ≤ t →
        ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s) →
        ∀ h : (Fin k → Fin KA × Fin KB → ℝ) →ᵇ ℝ,
          (∫ w, (MvPolynomial.eval (w t) f - MvPolynomial.eval (w s) f -
            ∫ u in (s : ℝ)..t, MvPolynomial.eval (w u.toNNReal)
              (twoLocusGenerator 0 0 0 piA piB i0 sigma f)) *
              h (fun j => w (r j)) ∂P) = 0))
    (hFounder : ∀ j : Fin KB, j ≠ j0 →
      (x0 : Fin KA × Fin KB → ℝ) (i0, j) = 0) :
    ∀ᵐ w ∂P,
      (∀ t : ℝ≥0, ∀ j : Fin KB, j ≠ j0 → w t (i0, j) = 0) ∧
      (∀ t : ℝ≥0, (∑ j : Fin KB, w t (i0, j)) = 1 →
        (∀ g : Fin KA × Fin KB, w t g = if g = (i0, j0) then 1 else 0) ∧
        1 - ∑ j : Fin KB, (∑ i : Fin KA, w t (i, j)) ^ 2 = 0) := by
  classical
  let G := Fin KA × Fin KB
  let E := C(ℝ≥0, G → ℝ)
  let : IsProbabilityMeasure P := hP.1
  have hcoord {x : G → ℝ} (hx : x ∈ gameteSimplex KA KB) (g : G) :
      x g ∈ Icc (0 : ℝ) 1 :=
    ⟨hx.1 g, hx.2 ▸ Finset.single_le_sum (fun a _ => hx.1 a) (Finset.mem_univ g)⟩
  have hrow {x : G → ℝ} (hx : x ∈ gameteSimplex KA KB) :
      (∑ j, x (i0, j)) ∈ Icc (0 : ℝ) 1 := by
    refine ⟨Finset.sum_nonneg fun j _ => hx.1 _, ?_⟩
    calc
      ∑ j, x (i0, j) ≤ ∑ i, ∑ j, x (i, j) :=
        Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => hx.1 _)
          (Finset.mem_univ i0)
      _ = 1 := by simpa only [Fintype.sum_prod_type] using hx.2
  have hfixed (j : Fin KB) (hj : j ≠ j0) (T : ℝ≥0) :
      ∀ᵐ w ∂P, w T (i0, j) = 0 := by
    let y : ℝ → E → ℝ := fun t w => w t.toNNReal (i0, j)
    let d : ℝ → E → ℝ := fun t w =>
      sigma * y t w * (1 - ∑ l, w t.toNNReal (i0, l))
    have hyc (t : ℝ) : Continuous (y t) :=
      (continuous_apply (i0, j)).comp (continuous_eval_const t.toNNReal)
    have hytime (w : E) : Continuous (fun t => y t w) :=
      (continuous_apply (i0, j)).comp (w.continuous.comp continuous_real_toNNReal)
    have hdc (t : ℝ) : Continuous (d t) := by
      dsimp only [d]
      fun_prop
    have hdtime (w : E) : Continuous (fun t => d t w) := by
      dsimp only [d, y]
      fun_prop
    have hybound (t : ℝ) : ∀ᵐ w ∂P, ‖y t w‖ ≤ 1 := by
      filter_upwards [hP.2.2.1] with w hw
      have hc := hcoord (hw t.toNNReal) (i0, j)
      simpa only [y, Real.norm_eq_abs, abs_of_nonneg hc.1] using hc.2
    have hdbound (t : ℝ) : ∀ᵐ w ∂P, ‖d t w‖ ≤ |sigma| := by
      filter_upwards [hP.2.2.1] with w hw
      have hc := hcoord (hw t.toNNReal) (i0, j)
      have hr := hrow (hw t.toNNReal)
      dsimp only [d, y]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hc.1,
        abs_of_nonneg (sub_nonneg.mpr hr.2)]
      calc
        _ ≤ |sigma| * w t.toNNReal (i0, j) * 1 :=
          mul_le_mul_of_nonneg_left (by linarith [hr.1])
            (mul_nonneg (abs_nonneg sigma) hc.1)
        _ ≤ |sigma| := by
          simpa only [mul_one] using
            mul_le_mul_of_nonneg_left hc.2 (abs_nonneg sigma)
    have hyint (t : ℝ) : Integrable (y t) P :=
      Integrable.of_bound (hyc t).aestronglyMeasurable 1 (hybound t)
    have hdint (t : ℝ) : Integrable (d t) P :=
      Integrable.of_bound (hdc t).aestronglyMeasurable |sigma| (hdbound t)
    let m : ℝ → ℝ := fun t => ∫ w, y t w ∂P
    let D : ℝ → ℝ := fun t => ∫ w, d t w ∂P
    have hmc : Continuous m := continuous_of_dominated
      (fun t => (hyc t).aestronglyMeasurable) hybound (integrable_const 1)
      (Eventually.of_forall hytime)
    have hDc : Continuous D := continuous_of_dominated
      (fun t => (hdc t).aestronglyMeasurable) hdbound (integrable_const |sigma|)
      (Eventually.of_forall hdtime)
    have hm0 : m 0 = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hP.2.1] with w hw
      change y 0 w = 0
      simpa only [y, Real.toNNReal_zero, hw] using hFounder j hj
    have hgen (x : G → ℝ) :
        MvPolynomial.eval x (twoLocusGenerator 0 0 0 piA piB i0 sigma (X (i0, j))) =
        sigma * x (i0, j) * (1 - ∑ l, x (i0, l)) := by
      simp [twoLocusGenerator, neutralGenerator, neutralDrift, selDrift_X, margA,
        Pi.single_apply, apply_ite]
      ring
    have hmEq (t : ℝ) (ht : 0 ≤ t) : m t = ∫ u in (0 : ℝ)..t, D u := by
      let F : E → ℝ := fun w => ∫ u in (0 : ℝ)..t, d u w
      have hdjoint : Continuous (Function.uncurry d) := by
        dsimp only [Function.uncurry, d, y]
        fun_prop
      have hprod : Integrable (Function.uncurry d)
          ((volume.restrict (uIoc (0 : ℝ) t)).prod P) := by
        have : IsFiniteMeasure (volume.restrict (uIoc (0 : ℝ) t)) := by
          rw [uIoc_of_le ht]
          infer_instance
        apply Integrable.of_bound hdjoint.aestronglyMeasurable |sigma|
        exact (Measure.ae_prod_iff_ae_ae
          (isClosed_le hdjoint.norm continuous_const).measurableSet).2
          (Eventually.of_forall fun u => hdbound u)
      have hswap : (∫ u in (0 : ℝ)..t, D u) = ∫ w, F w ∂P :=
        intervalIntegral_integral_swap hprod
      have hFint : Integrable F P := by
        dsimp only [F]
        simp_rw [intervalIntegral.integral_of_le ht]
        simpa only [uIoc_of_le ht, Function.uncurry] using hprod.integral_prod_right
      have hmp := hP.2.2.2 (X (i0, j)) 0 t.toNNReal (by positivity) 0
        Fin.elim0 (fun z => z.elim0) (BoundedContinuousFunction.const _ 1)
      simp only [eval_X, hgen, BoundedContinuousFunction.const_apply, mul_one,
        NNReal.coe_zero, Real.coe_toNNReal _ ht] at hmp
      have hmp' : (∫ w, (y t w - y 0 w) - F w ∂P) = 0 := by
        simpa only [y, F, d, Real.toNNReal_zero] using hmp
      have hs1 := integral_sub ((hyint t).sub (hyint 0)) hFint
      have hs2 := integral_sub (hyint t) (hyint 0)
      change (∫ w, y t w - y 0 w - F w ∂P) =
        (∫ w, y t w - y 0 w ∂P) - ∫ w, F w ∂P at hs1
      change (∫ w, y t w - y 0 w ∂P) = m t - m 0 at hs2
      rw [hs1, hs2] at hmp'
      change m t - m 0 - ∫ w, F w ∂P = 0 at hmp'
      rw [hm0, ← hswap] at hmp'
      linarith
    have hderiv (u : ℝ) (hu : 0 ≤ u) : HasDerivWithinAt m (D u) (Ici u) u := by
      have hd := (hDc.integral_hasStrictDerivAt 0 u).hasDerivAt.hasDerivWithinAt
        (s := Ici u)
      exact hd.congr_of_mem (fun z hz => hmEq z (hu.trans hz)) self_mem_Ici
    have hDle (u : ℝ) : ‖D u‖ ≤ |sigma| * ‖m u‖ := by
      have hmnon : 0 ≤ m u := integral_nonneg_of_ae (by
        filter_upwards [hP.2.2.1] with w hw
        exact (hcoord (hw u.toNNReal) (i0, j)).1)
      have hmn : ‖m u‖ = m u := by rw [Real.norm_eq_abs, abs_of_nonneg hmnon]
      rw [hmn]
      calc
        ‖D u‖ ≤ ∫ w, ‖d u w‖ ∂P := norm_integral_le_integral_norm _
        _ ≤ ∫ w, |sigma| * y u w ∂P := by
          apply integral_mono_ae (hdint u).norm ((hyint u).const_mul |sigma|)
          filter_upwards [hP.2.2.1] with w hw
          have hc := hcoord (hw u.toNNReal) (i0, j)
          have hr := hrow (hw u.toNNReal)
          dsimp only [d, y]
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hc.1,
            abs_of_nonneg (sub_nonneg.mpr hr.2)]
          calc
            _ ≤ |sigma| * w u.toNNReal (i0, j) * 1 :=
              mul_le_mul_of_nonneg_left (by linarith [hr.1])
                (mul_nonneg (abs_nonneg sigma) hc.1)
            _ = _ := mul_one _
        _ = |sigma| * m u := integral_const_mul _ _
    have hz := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
      hmc.continuousOn (fun u hu => hderiv u hu.1) hm0
      (fun u _ => hDle u) (T : ℝ) ⟨T.coe_nonneg, le_rfl⟩
    have hyzero : ∫ w, y T w ∂P = 0 := hz
    have ha := (integral_eq_zero_iff_of_nonneg_ae (by
      filter_upwards [hP.2.2.1] with w hw
      exact (hcoord (hw (T : ℝ).toNNReal) (i0, j)).1) (hyint T)).1 hyzero
    filter_upwards [ha] with w hw
    change y T w = 0 at hw
    simpa only [y, Real.toNNReal_coe] using hw
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq ℝ≥0
  have habsent : ∀ᵐ w ∂P, ∀ t : ℝ≥0, ∀ j : Fin KB, j ≠ j0 → w t (i0, j) = 0 := by
    have hseq : ∀ᵐ w ∂P, ∀ n : ℕ, ∀ j : Fin KB, j ≠ j0 → w (u n) (i0, j) = 0 :=
      ae_all_iff.2 fun n => ae_all_iff.2 fun j => by
        by_cases hj : j = j0
        · exact Eventually.of_forall fun _ h => (h hj).elim
        · exact (hfixed j hj (u n)).mono fun w hw _ => hw
    filter_upwards [hseq] with w hw
    intro t j hj
    have hcl : IsClosed {v : ℝ≥0 | w v (i0, j) = 0} :=
      isClosed_eq ((continuous_apply (i0, j)).comp w.continuous) continuous_const
    have hsub : range u ⊆ {v : ℝ≥0 | w v (i0, j) = 0} := by
      rintro _ ⟨n, rfl⟩
      exact hw n j hj
    exact closure_minimal hsub hcl
      (by rw [hu.closure_range]; exact mem_univ t)
  filter_upwards [hP.2.2.1, habsent] with w hw ha
  refine ⟨ha, ?_⟩
  intro t ht
  have hvertex : w t (i0, j0) = 1 := by
    rw [Finset.sum_eq_single j0] at ht
    · exact ht
    · intro j _ hj
      exact ha t j hj
    · intro hj
      exact (hj (Finset.mem_univ j0)).elim
  have hall (g : G) : w t g = if g = (i0, j0) then 1 else 0 := by
    by_cases hg : g = (i0, j0)
    · simpa only [hg, ite_true] using hvertex
    · rw [ite_eq_right (by intro h; exact (hg h).elim)]
      have hsum := (hw t).2
      have hle : w t g + w t (i0, j0) ≤ ∑ z : G, w t z :=
        Finset.add_le_sum (fun z _ => (hw t).1 z) (Finset.mem_univ g)
          (Finset.mem_univ (i0, j0)) hg
      have hn := (hw t).1 g
      linarith
  refine ⟨hall, ?_⟩
  have hcol (j : Fin KB) : (∑ i : Fin KA, w t (i, j)) =
      if j = j0 then 1 else 0 := by
    have he (i : Fin KA) : ((i, j) : G) = (i0, j0) ↔ i = i0 ∧ j = j0 :=
      by
        constructor
        · intro h
          exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
        · rintro ⟨rfl, rfl⟩
          rfl
    simp only [hall, he]
    by_cases hj : j = j0
    · simp [hj]
    · simp [hj]
  simp only [hcol]
  simp

end Rhone.Diffusion
