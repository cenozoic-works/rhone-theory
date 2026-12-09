/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.MartingaleProblem
public import Rhone.Probability.ContinuousPathMoments
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Integral paths and uniqueness for pure drift martingale laws -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Polynomial Filter Topology Set Probability
open scoped NNReal BoundedContinuousFunction

theorem IsMartingaleSolution.ae_integral_eq_of_pure_drift
    {b : ℝ → ℝ} (hb : Continuous b) {x : ℝ}
    {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsMartingaleSolution (fun f y => b y * deriv f y)
      polynomialFunctions (Set.Icc (0 : ℝ) 1) x P) :
    ∀ᵐ w ∂P, ∀ t : ℝ≥0,
      w t = x + ∫ u in (0 : ℝ)..(t : ℝ), b (w u.toNNReal) := by
  have := hP.isProbabilityMeasure
  let E := C(ℝ≥0, ℝ)
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hb.continuousOn (s := Icc (0 : ℝ) 1))
  let B := |B₀|
  let C := 1 + |x|
  have hB : 0 ≤ B := abs_nonneg _
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let X : E → ℝ → ℝ := fun w u => clampUnit (w u.toNNReal)
  let Y : E → ℝ → ℝ := fun w u => X w u - x
  let v : E → ℝ → ℝ := fun w u => b (X w u)
  let I : E → ℝ → ℝ := fun w t => ∫ u in (0 : ℝ)..t, v w u
  let J : E → ℝ → ℝ := fun w t => ∫ u in (0 : ℝ)..t, Y w u * v w u
  have hXc : Continuous X.uncurry :=
    continuous_clampUnit.comp (continuous_eval.comp
      (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd)))
  have hYc : Continuous Y.uncurry := hXc.sub continuous_const
  have hvc : Continuous v.uncurry := hb.comp hXc
  have hIc : Continuous I.uncurry :=
    intervalIntegral.continuous_parametric_primitive_of_continuous hvc
  have hJc : Continuous J.uncurry :=
    intervalIntegral.continuous_parametric_primitive_of_continuous
      (f := fun (w : E) (u : ℝ) => Y w u * v w u) (hYc.mul hvc)
  have hXb : ∀ w u, |X w u| ≤ 1 := by
    intro w u
    rw [abs_of_nonneg (clampUnit_mem _).1]
    exact (clampUnit_mem _).2
  have hYb : ∀ w u, |Y w u| ≤ C := by
    intro w u
    exact (abs_sub _ _).trans (by dsimp [C]; linarith [hXb w u])
  have hvb : ∀ w u, |v w u| ≤ B := by
    intro w u
    have hh : |b (clampUnit (w u.toNNReal))| ≤ B₀ := by
      simpa [Real.norm_eq_abs] using hB₀ _ (clampUnit_mem (w u.toNNReal))
    exact hh.trans (le_abs_self B₀)
  have hIb : ∀ w t, |I w t| ≤ B * |t| := by
    intro w t
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := t) (f := v w) (C := B)
      (fun u _ => by simpa [Real.norm_eq_abs] using hvb w u)
    simpa [I, Real.norm_eq_abs] using hh
  have hJb : ∀ w t, |J w t| ≤ C * B * |t| := by
    intro w t
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := t) (f := fun u => Y w u * v w u) (C := C * B)
      (fun u _ => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hYb w u) (hvb w u) (abs_nonneg _) hC)
    simpa [J, Real.norm_eq_abs] using hh
  have hfix {F : E → ℝ → ℝ} (hF : Continuous F.uncurry) (t : ℝ) :
      Continuous fun w => F w t := hF.comp (continuous_id.prodMk continuous_const)
  have htime {F : E → ℝ → ℝ} (hF : Continuous F.uncurry) (w : E) :
      Continuous (F w) := hF.comp (continuous_const.prodMk continuous_id)
  have hint {F : E → ℝ} {D : ℝ} (hF : Continuous F) (hD : ∀ w, |F w| ≤ D) :
      Integrable F P :=
    Integrable.of_bound hF.aestronglyMeasurable D
      (Eventually.of_forall fun w => by simpa [Real.norm_eq_abs] using hD w)
  have hmul {F G : E → ℝ} {D L : ℝ} (hF : Continuous F) (hG : Continuous G)
      (hD : ∀ w, |F w| ≤ D) (hL : ∀ w, |G w| ≤ L) :
      Integrable (fun w => F w * G w) P := by
    refine hint (F := fun w => F w * G w) (D := D * L) (hF.mul hG) ?_
    intro w
    rw [abs_mul]
    exact mul_le_mul (hD w) (hL w) (abs_nonneg _) ((abs_nonneg _).trans (hD w))
  have hI0 : ∀ w, I w 0 = 0 := by intro w; simp [I]
  have hIsub : ∀ w s t, I w t - I w s = ∫ u in s..t, v w u := by
    intro w s t
    exact intervalIntegral.integral_interval_sub_left
      ((htime hvc w).intervalIntegrable _ _) ((htime hvc w).intervalIntegrable _ _)
  have hsquare : ∀ w t, (∫ u in (0 : ℝ)..t, v w u * (I w t - I w u)) =
      I w t ^ 2 / 2 := by
    intro w t
    have hder (u : ℝ) : HasDerivAt (fun a => (I w t - I w a) ^ 2)
        (-2 * (v w u * (I w t - I w u))) u := by
      have hi : HasDerivAt (I w) (v w u) u :=
        intervalIntegral.integral_hasDerivAt_right
          ((htime hvc w).intervalIntegrable _ _)
          (htime hvc w).aestronglyMeasurable.stronglyMeasurableAtFilter
          (htime hvc w).continuousAt
      convert ((hasDerivAt_const u (I w t)).sub hi).pow 2 using 1
      simp only [Pi.sub_apply]
      ring
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u (_ : u ∈ uIcc (0 : ℝ) t) => hder u)
      (((htime hvc w).mul (continuous_const.sub (htime hIc w))).const_mul (-2)
        |>.intervalIntegrable 0 t)
    rw [intervalIntegral.integral_const_mul] at hh
    simp only [sub_self, zero_pow (by decide : 2 ≠ 0), hI0, sub_zero, zero_sub] at hh
    linarith
  have hswap (t : ℝ) (ht : 0 ≤ t) (F : E → ℝ → ℝ) (hF : Continuous F.uncurry)
      (D : ℝ) (hD : ∀ w u, u ∈ Icc (0 : ℝ) t → |F w u| ≤ D) :
      (∫ w, (∫ u in (0 : ℝ)..t, F w u) ∂P) =
        ∫ u in (0 : ℝ)..t, ∫ w, F w u ∂P := by
    let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) t)
    have hprod : Integrable (Function.uncurry F) (P.prod μ) := by
      refine Integrable.of_bound hF.aestronglyMeasurable D ?_
      have hae : ∀ᵐ z ∂(P.prod μ), z.2 ∈ Ioc (0 : ℝ) t :=
        (Measure.quasiMeasurePreserving_snd (μ := P) (ν := μ)).ae
          (ae_restrict_mem measurableSet_Ioc)
      filter_upwards [hae] with z hz
      change ‖F z.1 z.2‖ ≤ D
      rw [Real.norm_eq_abs]
      exact hD z.1 z.2 ⟨hz.1.le, hz.2⟩
    simp_rw [intervalIntegral.integral_of_le ht]
    exact integral_integral_swap hprod
  have htpoint : ∀ t : ℝ≥0, ∀ᵐ w ∂P, X w (t : ℝ) = x + I w (t : ℝ) := by
    intro t
    let T : ℝ := t
    have hT : 0 ≤ T := t.2
    have hTt : T.toNNReal = t := Real.toNNReal_coe
    have hY2 : Integrable (fun w => Y w T ^ 2) P := by
      refine hint (F := fun w => Y w T ^ 2) (D := C ^ 2)
        ((hfix hYc T).pow 2) ?_
      intro w
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hYb w T) 2
    have hI2 : Integrable (fun w => I w T ^ 2) P := by
      refine hint (F := fun w => I w T ^ 2) (D := (B * |T|) ^ 2)
        ((hfix hIc T).pow 2) ?_
      intro w
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hIb w T) 2
    have hJI : Integrable (fun w => J w T) P := hint (hfix hJc T) (fun w => hJb w T)
    have hYI : Integrable (fun w => Y w T * I w T) P :=
      hmul (hfix hYc T) (hfix hIc T) (fun w => hYb w T) (fun w => hIb w T)
    have hquad : (∫ w, Y w T ^ 2 ∂P) = 2 * ∫ w, J w T ∂P := by
      have hm := hP.martingale (fun y => (y - x) ^ 2)
        ⟨(Polynomial.X - Polynomial.C x) ^ 2, by ext y; simp⟩
        0 t zero_le 0 Fin.elim0 (fun j => j.elim0)
        (BoundedContinuousFunction.const _ 1)
      simp only [BoundedContinuousFunction.const_apply, mul_one] at hm
      have hd (y : ℝ) : deriv (fun z => (z - x) ^ 2) y = 2 * (y - x) := by
        simp
      have he : (∫ w, Y w T ^ 2 - 2 * J w T ∂P) = 0 := by
        calc
          _ = ∫ w, ((w t - x) ^ 2 - (w 0 - x) ^ 2 -
            ∫ u in (0 : ℝ)..T, b (w u.toNNReal) *
              deriv (fun z => (z - x) ^ 2) (w u.toNNReal)) ∂P := by
            apply integral_congr_ae
            filter_upwards [hP.start, hP.mem] with w hw0 hw
            have hc : ∀ u : ℝ≥0, clampUnit (w u) = w u :=
              fun u => clampUnit_of_mem (hw u)
            simp only [J, ← intervalIntegral.integral_const_mul, Y, X, v,
              hTt, hc, hw0, sub_self, zero_pow (by decide : 2 ≠ 0), sub_zero]
            congr 1
            apply intervalIntegral.integral_congr
            intro u _
            change 2 * ((w u.toNNReal - x) * b (w u.toNNReal)) =
              b (w u.toNNReal) * deriv (fun z => (z - x) ^ 2) (w u.toNNReal)
            rw [hd]
            ring
          _ = 0 := hm
      have hh := integral_sub hY2 (hJI.const_mul 2)
      rw [hh, integral_const_mul] at he
      linarith
    have hweighted (u : ℝ) (hu : u ∈ Icc (0 : ℝ) T) :
        (∫ w, (Y w T - Y w u - (I w T - I w u)) * v w u ∂P) = 0 := by
      let H : (Fin 1 → ℝ) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
        (fun z => b (clampUnit (z 0)))
        (hb.comp (continuous_clampUnit.comp (continuous_apply 0))) B
        (fun z => by
          rw [Real.norm_eq_abs]
          have hh : |b (clampUnit (z 0))| ≤ B₀ := by
            simpa [Real.norm_eq_abs] using hB₀ _ (clampUnit_mem (z 0))
          exact hh.trans (le_abs_self B₀))
      have hut : u.toNNReal ≤ t := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hu.1]
        exact hu.2
      have hm := hP.martingale (fun y => y)
        ⟨Polynomial.X, by ext y; simp⟩ u.toNNReal t hut 1 (fun _ => u.toNNReal)
        (fun _ => le_rfl) H
      simp only [deriv_id'', mul_one] at hm
      change (∫ w, (w t - w u.toNNReal -
        ∫ a in (u.toNNReal : ℝ)..T, b (w a.toNNReal)) * v w u ∂P) = 0 at hm
      rw [Real.coe_toNNReal _ hu.1] at hm
      calc
        _ = ∫ w, (w t - w u.toNNReal -
          ∫ a in u..T, b (w a.toNNReal)) * v w u ∂P := by
          apply integral_congr_ae
          filter_upwards [hP.mem] with w hw
          have hc : ∀ a : ℝ≥0, clampUnit (w a) = w a :=
            fun a => clampUnit_of_mem (hw a)
          rw [hIsub]
          simp only [Y, X, v, hTt, hc]
          ring
        _ = 0 := hm
    have hcond (u : ℝ) (hu : u ∈ Icc (0 : ℝ) T) :
        (∫ w, Y w T * v w u ∂P) =
          ∫ w, Y w u * v w u + v w u * (I w T - I w u) ∂P := by
      have hi1 := hmul (hfix hYc T) (hfix hvc u) (fun w => hYb w T) (fun w => hvb w u)
      have hi2 := hmul (hfix hYc u) (hfix hvc u) (fun w => hYb w u) (fun w => hvb w u)
      have hi3 := hmul (hfix hvc u) ((hfix hIc T).sub (hfix hIc u))
        (fun w => hvb w u)
        (fun w => (abs_sub _ _).trans (add_le_add (hIb w T) (hIb w u)))
      have hh := hweighted u hu
      have he : (fun w => (Y w T - Y w u - (I w T - I w u)) * v w u) =
          fun w => Y w T * v w u -
            (Y w u * v w u + v w u * (I w T - I w u)) := by funext w; ring
      change Integrable (fun w => v w u * (I w T - I w u)) P at hi3
      have hs := integral_sub hi1 (hi2.add hi3)
      simp only [Pi.add_apply] at hs
      rw [he, hs] at hh
      linarith
    have hcross : (∫ w, Y w T * I w T ∂P) =
        (∫ w, J w T ∂P) + (∫ w, I w T ^ 2 ∂P) / 2 := by
      have hG : Continuous (Function.uncurry fun w u =>
          Y w u * v w u + v w u * (I w T - I w u)) :=
        (hYc.mul hvc).add (hvc.mul (((hfix hIc T).comp continuous_fst).sub hIc))
      have hGb : ∀ w u, u ∈ Icc (0 : ℝ) T →
          |Y w u * v w u + v w u * (I w T - I w u)| ≤ C * B + 2 * B ^ 2 * T := by
        intro w u hu
        calc _ ≤ |Y w u * v w u| + |v w u * (I w T - I w u)| := abs_add_le _ _
          _ ≤ C * B + B * (B * |T| + B * |u|) := by
            simp only [abs_mul]
            exact add_le_add
              (mul_le_mul (hYb w u) (hvb w u) (abs_nonneg _) hC)
              (mul_le_mul (hvb w u)
                ((abs_sub _ _).trans (add_le_add (hIb w T) (hIb w u)))
                (abs_nonneg _) hB)
          _ ≤ C * B + 2 * B ^ 2 * T := by
            rw [abs_of_nonneg hT, abs_of_nonneg hu.1]
            nlinarith [mul_nonneg (sq_nonneg B) (sub_nonneg.mpr hu.2)]
      calc
        _ = ∫ w, (∫ u in (0 : ℝ)..T, Y w T * v w u) ∂P := by
            apply integral_congr_ae
            exact Eventually.of_forall fun w =>
              (intervalIntegral.integral_const_mul _ _).symm
        _ = ∫ u in (0 : ℝ)..T, ∫ w, Y w T * v w u ∂P :=
          hswap T hT _ (((hfix hYc T).comp continuous_fst).mul hvc) (C * B)
            (fun w u _ => by
              rw [abs_mul]
              exact mul_le_mul (hYb w T) (hvb w u) (abs_nonneg _) hC)
        _ = ∫ u in (0 : ℝ)..T,
            ∫ w, Y w u * v w u + v w u * (I w T - I w u) ∂P := by
          apply intervalIntegral.integral_congr
          intro u hu
          exact hcond u (by simpa [uIcc_of_le hT] using hu)
        _ = ∫ w, (∫ u in (0 : ℝ)..T,
            Y w u * v w u + v w u * (I w T - I w u)) ∂P :=
          (hswap T hT _ hG _ hGb).symm
        _ = ∫ w, J w T + I w T ^ 2 / 2 ∂P := by
          apply integral_congr_ae
          refine Eventually.of_forall fun w => ?_
          change (∫ u in (0 : ℝ)..T,
            Y w u * v w u + v w u * (I w T - I w u)) = J w T + I w T ^ 2 / 2
          have hi1 : IntervalIntegrable (fun u => Y w u * v w u) volume 0 T :=
            ((htime hYc w).mul (htime hvc w)).intervalIntegrable _ _
          have hi2 : IntervalIntegrable (fun u => v w u * (I w T - I w u)) volume 0 T :=
            ((htime hvc w).mul
              ((continuous_const : Continuous fun _ : ℝ => I w T).sub
                (htime hIc w))).intervalIntegrable _ _
          have hh : (∫ u in (0 : ℝ)..T, Y w u * v w u + v w u * (I w T - I w u)) =
              (∫ u in (0 : ℝ)..T, Y w u * v w u) +
                (∫ u in (0 : ℝ)..T, v w u * (I w T - I w u)) :=
            intervalIntegral.integral_add hi1 hi2
          rw [hh, hsquare]
        _ = _ := by
          have hh := integral_add hJI (hI2.div_const 2)
          rw [hh, integral_div]
    have hR : Integrable (fun w => (Y w T - I w T) ^ 2) P := by
      refine hint (F := fun w => (Y w T - I w T) ^ 2)
        (D := (C + B * |T|) ^ 2) (((hfix hYc T).sub (hfix hIc T)).pow 2) ?_
      intro w
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((abs_sub _ _).trans (add_le_add (hYb w T) (hIb w T))) 2
    have hz : (∫ w, (Y w T - I w T) ^ 2 ∂P) = 0 := by
      calc
        _ = ∫ w, (Y w T ^ 2 - 2 * (Y w T * I w T)) + I w T ^ 2 ∂P := by
            apply integral_congr_ae
            exact Eventually.of_forall fun w => by ring
        _ = _ := by
          have hh1 := integral_add (hY2.sub (hYI.const_mul 2)) hI2
          have hh2 := integral_sub hY2 (hYI.const_mul 2)
          simp only [Pi.sub_apply] at hh1 hh2
          rw [hh1, hh2, integral_const_mul, hquad, hcross]
          ring
    have ha := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hR).1 hz
    filter_upwards [ha] with w hw
    have he := sq_eq_zero_iff.mp hw
    dsimp [Y] at he
    linarith
  obtain ⟨r, hr⟩ := TopologicalSpace.exists_dense_seq ℝ≥0
  have hall : ∀ᵐ w ∂P, ∀ t : ℝ≥0, X w (t : ℝ) = x + I w (t : ℝ) := by
    filter_upwards [ae_all_iff.2 fun n => htpoint (r n)] with w hw t
    have hcl : IsClosed {u : ℝ≥0 | X w (u : ℝ) = x + I w (u : ℝ)} :=
      isClosed_eq ((htime hXc w).comp NNReal.continuous_coe)
        (continuous_const.add ((htime hIc w).comp NNReal.continuous_coe))
    have hs := closure_minimal (range_subset_iff.2 hw) hcl
    exact hs (by rw [hr.closure_range]; exact mem_univ t)
  filter_upwards [hall, hP.mem] with w hw hmem t
  have hc : ∀ u : ℝ≥0, clampUnit (w u) = w u :=
    fun u => clampUnit_of_mem (hmem u)
  simpa only [X, I, v, Real.toNNReal_coe, hc] using hw t

theorem IsMartingaleSolution.unique_of_pure_drift
    {b : ℝ → ℝ} (hb : Continuous b) {x : ℝ}
    {P Q : Measure C(ℝ≥0, ℝ)}
    (K : ℝ≥0) (hLip : LipschitzOnWith K b (Set.Icc (0 : ℝ) 1))
    (hP : IsMartingaleSolution (fun f y => b y * deriv f y)
      polynomialFunctions (Set.Icc (0 : ℝ) 1) x P)
    (hQ : IsMartingaleSolution (fun f y => b y * deriv f y)
      polynomialFunctions (Set.Icc (0 : ℝ) 1) x Q) :
    P = Q := by
  have := hP.isProbabilityMeasure
  have := hQ.isProbabilityMeasure
  obtain ⟨γ, hγ, hγmem⟩ := ((hP.ae_integral_eq_of_pure_drift hb).and hP.mem).exists
  have hder (w : C(ℝ≥0, ℝ))
      (hw : ∀ t : ℝ≥0, w t = x + ∫ u in (0 : ℝ)..(t : ℝ), b (w u.toNNReal))
      (u : ℝ) (hu : 0 ≤ u) :
      HasDerivWithinAt (fun v => w v.toNNReal) (b (w u.toNNReal)) (Ici u) u := by
    have hc : Continuous fun v : ℝ => b (w v.toNNReal) :=
      hb.comp (w.continuous.comp continuous_real_toNNReal)
    have hi := (intervalIntegral.integral_hasDerivAt_right
      (hc.intervalIntegrable (0 : ℝ) u)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add x
    refine hi.hasDerivWithinAt.congr_of_mem (fun v hv => ?_) le_rfl
    have hv0 : 0 ≤ v := hu.trans hv
    simpa only [Real.coe_toNNReal _ hv0] using hw v.toNNReal
  have heq (w : C(ℝ≥0, ℝ))
      (hw : ∀ t : ℝ≥0, w t = x + ∫ u in (0 : ℝ)..(t : ℝ), b (w u.toNNReal))
      (hwmem : ∀ t, w t ∈ Icc (0 : ℝ) 1) : w = γ := by
    ext t
    have hw0 : w 0 = x := by simpa using hw 0
    have hγ0 : γ 0 = x := by simpa using hγ 0
    have hh := dist_le_of_trajectories_ODE_of_mem
      (v := fun (_ : ℝ) (z : ℝ) => b z) (s := fun _ => Icc (0 : ℝ) 1)
      (f := fun v : ℝ => w v.toNNReal) (g := fun v : ℝ => γ v.toNNReal)
      (a := (0 : ℝ)) (b := (t : ℝ)) (K := K) (δ := (0 : ℝ))
      (fun _ _ => hLip) (w.continuous.comp continuous_real_toNNReal).continuousOn
      (fun u hu => hder w hw u hu.1) (fun _ _ => hwmem _)
      (γ.continuous.comp continuous_real_toNNReal).continuousOn
      (fun u hu => hder γ hγ u hu.1) (fun _ _ => hγmem _)
      (by simp [hw0, hγ0]) (t : ℝ) ⟨t.2, le_rfl⟩
    exact dist_le_zero.mp (by simpa using hh)
  have hPae : ∀ᵐ w ∂P, w = γ := by
    filter_upwards [hP.ae_integral_eq_of_pure_drift hb, hP.mem] with w hw hm
    exact heq w hw hm
  have hQae : ∀ᵐ w ∂Q, w = γ := by
    filter_upwards [hQ.ae_integral_eq_of_pure_drift hb, hQ.mem] with w hw hm
    exact heq w hw hm
  have hp : P = Measure.dirac γ := by
    calc
      P = P.map (fun w => w) := Measure.map_id'.symm
      _ = P.map (fun _ => γ) := Measure.map_congr hPae
      _ = Measure.dirac γ := by simp
  have hq : Q = Measure.dirac γ := by
    calc
      Q = Q.map (fun w => w) := Measure.map_id'.symm
      _ = Q.map (fun _ => γ) := Measure.map_congr hQae
      _ = Measure.dirac γ := by simp
  exact hp.trans hq.symm

end Rhone.Diffusion
