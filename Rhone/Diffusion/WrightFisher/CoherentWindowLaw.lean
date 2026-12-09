/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.GroundWeightWindow
public import Mathlib.Analysis.Calculus.ContDiff.Polynomial

/-! # Selected Wright–Fisher martingale laws on finite windows -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Polynomial Filter Set Rhone.Probability
open scoped NNReal BoundedContinuousFunction ENNReal Topology

def IsWrightFisherSelectionMutationWindowLaw (sigma theta1 theta2 : ℝ) (T : ℝ≥0)
    (μ : Measure ℝ) (P : Measure C(ℝ≥0, ℝ)) : Prop :=
  IsProbabilityMeasure P ∧ P.map (fun w => w (0 : ℝ≥0)) = μ ∧
    (∀ᵐ w ∂P, ∀ t, w t ∈ Icc (0 : ℝ) 1) ∧
    ∀ f ∈ polynomialFunctions, ∀ s t : ℝ≥0, s ≤ t → t ≤ T →
      ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s) →
      ∀ h : (Fin k → ℝ) →ᵇ ℝ,
        (∫ w, (f (w t) - f (w s) -
          ∫ u in (s : ℝ)..t,
            wfSelectionMutationGenerator sigma theta1 theta2 f (w u.toNNReal)) *
              h (fun j => w (r j)) ∂P) = 0

theorem IsWrightFisherSelectionMutationInitialLaw.windowLaw
    {sigma theta1 theta2 : ℝ} {μ : Measure ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationInitialLaw sigma theta1 theta2 μ P) (T : ℝ≥0) :
    IsWrightFisherSelectionMutationWindowLaw sigma theta1 theta2 T μ P :=
  ⟨hP.1, hP.2.1, hP.2.2.1, fun f hf s t hst _ => hP.2.2.2 f hf s t hst⟩

theorem IsWrightFisherSelectionMutationInitialLaw.groundTransition_windowLaw
    {rho theta1 theta2 : ℝ} {μ : Measure ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationInitialLaw rho theta1 theta2 μ P)
    (sigma : ℝ) (h1 : 0 ≤ theta1) (h2 : 0 ≤ theta2) (T : ℝ≥0) :
    IsWrightFisherSelectionMutationWindowLaw (rho + sigma) theta1 theta2 T μ
      (P.withDensity (fun w =>
        ENNReal.ofReal (wfGroundTransitionWeight rho sigma theta1 theta2 T w))) := by
  refine ⟨hP.isProbabilityMeasure_groundTransition_tilt sigma h1 h2 T,
    hP.groundTransition_tilt_initial_marginal sigma h1 h2 T,
    (withDensity_absolutelyContinuous P _).ae_le hP.2.2.1, ?_⟩
  rintro f ⟨p, rfl⟩ s t hst htT k r hr h
  have hp : ContDiff ℝ 2 (fun x : ℝ => p.eval x) := by
    simpa using Polynomial.contDiff_aeval (𝕜 := ℝ) p 2
  let H (w : C(ℝ≥0, ℝ)) := h (fun j => w (r j))
  have hH : Continuous H :=
    h.continuous.comp (continuous_pi fun j => continuous_eval_const (r j))
  have hHstop (w : C(ℝ≥0, ℝ)) : H (stopContinuousPath s w) = h (fun j => w (r j)) := by
    apply congrArg h
    funext j
    exact congrArg w (min_eq_left (hr j))
  simpa only [hHstop] using hP.groundTransition_tilt_martingale_on_window sigma h1 h2 hp hst htT
    H hH (fun w => h.norm_coe_le_norm (fun j => w (r j)))

theorem IsWrightFisherSelectionMutationInitialLaw.groundWeight_windowLaw
    {theta1 theta2 : ℝ} {μ : Measure ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationInitialLaw 0 theta1 theta2 μ P)
    (sigma : ℝ) (h1 : 0 ≤ theta1) (h2 : 0 ≤ theta2) (T : ℝ≥0) :
    IsWrightFisherSelectionMutationWindowLaw sigma theta1 theta2 T μ
      (P.withDensity (fun w =>
        ENNReal.ofReal (wfSelectionGroundWeight sigma theta1 theta2 T w))) := by
  simpa only [wfGroundTransitionWeight_zero_source, zero_add] using
    hP.groundTransition_windowLaw sigma h1 h2 T

theorem wfHistMoment_integral_eq_windowLaw
    {sigma theta1 theta2 : ℝ} {mu : Measure ℝ} {P : Measure C(ℝ≥0, ℝ)} {T : ℝ≥0}
    (hP : IsWrightFisherSelectionMutationWindowLaw sigma theta1 theta2 T mu P)
    (S : Finset ℝ≥0) (e : ℝ≥0 → ℕ) {u0 : ℝ≥0}
    (hS : ∀ u ∈ S, u ≤ u0) (n : ℕ) {t : ℝ}
    (ht : (u0 : ℝ) ≤ t) (htT : t ≤ (T : ℝ)) :
    wfHistMoment P S e n t = wfHistMoment P S e n u0 +
      ∫ u in (u0 : ℝ)..t,
        (wfMomentRate n + (n : ℝ) * theta1 / 2) *
            (wfHistMoment P S e (n - 1) u - wfHistMoment P S e n u) +
          (-sigma) * (n : ℝ) *
            (wfHistMoment P S e (n + 1) u - wfHistMoment P S e n u) -
          (n : ℝ) * theta2 / 2 * wfHistMoment P S e n u := by
  have hst := ht
  have := hP.1
  have ht0 : 0 ≤ t := le_trans u0.2 hst
  set t' : ℝ≥0 := t.toNNReal with ht'
  have ht't : (t' : ℝ) = t := Real.coe_toNNReal _ ht0
  have hst' : u0 ≤ t' := by rw [← NNReal.coe_le_coe, ht't]; exact hst
  set k := S.card
  let r : Fin k → ℝ≥0 := fun j => (S.equivFin.symm j : ℝ≥0)
  have hr : ∀ j, r j ≤ u0 := fun j => hS _ (S.equivFin.symm j).2
  set H : C(ℝ≥0, ℝ) → ℝ := fun w => ∏ t ∈ S, clampUnit (w t) ^ e t with hHdef
  have hH : ∀ w : C(ℝ≥0, ℝ), clampProd (fun j => e (r j)) (fun j => w (r j)) = H w := by
    intro w
    simp only [clampProd, BoundedContinuousFunction.mkOfBound, BoundedContinuousFunction.coe_mk,
      hHdef, r]
    rw [← Finset.prod_coe_sort S]
    exact Equiv.prod_comp S.equivFin.symm (fun i : S => clampUnit (w i) ^ e i)
  have hT' : t' ≤ T := by rw [← NNReal.coe_le_coe, ht't]; exact htT
  have hm := hP.2.2.2 _ ⟨X ^ n, rfl⟩ u0 t' hst' hT' k r hr (clampProd fun j => e (r j))
  let A : ℝ := wfMomentRate n + (n : ℝ) * theta1 / 2
  let B : ℝ := (-sigma) * (n : ℝ)
  let C : ℝ := (n : ℝ) * theta2 / 2
  let L : ℝ := |A| * 2 + |B| * 2 + |C|
  have hL : 0 ≤ L := by dsimp [L]; positivity
  let F : C(ℝ≥0, ℝ) → ℝ → ℝ := fun w u =>
    A * (clampUnit (w u.toNNReal) ^ (n - 1) - clampUnit (w u.toNNReal) ^ n) +
      B * (clampUnit (w u.toNNReal) ^ (n + 1) - clampUnit (w u.toNNReal) ^ n) -
      C * clampUnit (w u.toNNReal) ^ n
  have hFc : Continuous (Function.uncurry F) :=
    ((continuous_const.mul ((continuous_clampPath (n - 1)).sub (continuous_clampPath n))).add
      (continuous_const.mul ((continuous_clampPath (n + 1)).sub (continuous_clampPath n)))).sub
        (continuous_const.mul (continuous_clampPath n))
  have hFb : ∀ w u, |F w u| ≤ L := by
    intro w u
    have hp (m : ℕ) : clampUnit (w u.toNNReal) ^ m ∈ Icc (0 : ℝ) 1 :=
      ⟨pow_nonneg (clampUnit_mem _).1 _,
        pow_le_one₀ (clampUnit_mem _).1 (clampUnit_mem _).2⟩
    have hd (m : ℕ) : |clampUnit (w u.toNNReal) ^ m - clampUnit (w u.toNNReal) ^ n| ≤ 2 := by
      rw [abs_le]
      constructor <;> linarith [(hp m).1, (hp m).2, (hp n).1, (hp n).2]
    have hn : |clampUnit (w u.toNNReal) ^ n| ≤ 1 := by
      rw [abs_of_nonneg (hp n).1]
      exact (hp n).2
    have hA := mul_le_mul_of_nonneg_left (hd (n - 1)) (abs_nonneg A)
    have hB := mul_le_mul_of_nonneg_left (hd (n + 1)) (abs_nonneg B)
    have hC := mul_le_mul_of_nonneg_left hn (abs_nonneg C)
    have htri : |F w u| ≤
        |A * (clampUnit (w u.toNNReal) ^ (n - 1) - clampUnit (w u.toNNReal) ^ n)| +
        |B * (clampUnit (w u.toNNReal) ^ (n + 1) - clampUnit (w u.toNNReal) ^ n)| +
        |C * clampUnit (w u.toNNReal) ^ n| := by
      dsimp only [F]
      calc _ ≤ |A * (clampUnit (w u.toNNReal) ^ (n - 1) - clampUnit (w u.toNNReal) ^ n) +
          B * (clampUnit (w u.toNNReal) ^ (n + 1) - clampUnit (w u.toNNReal) ^ n)| +
          |C * clampUnit (w u.toNNReal) ^ n| := by
            simpa using abs_sub_le
              (A * (clampUnit (w u.toNNReal) ^ (n - 1) - clampUnit (w u.toNNReal) ^ n) +
                B * (clampUnit (w u.toNNReal) ^ (n + 1) - clampUnit (w u.toNNReal) ^ n)) 0
              (C * clampUnit (w u.toNNReal) ^ n)
           _ ≤ _ := add_le_add (abs_add_le _ _) le_rfl
    simp only [abs_mul] at htri
    dsimp only [L]
    linarith
  have hae : ∀ᵐ w ∂P,
      ((fun y => (X ^ n : ℝ[X]).eval y) (w t') - (fun y => (X ^ n : ℝ[X]).eval y) (w u0) -
          ∫ u in (u0 : ℝ)..t', wfSelectionMutationGenerator sigma theta1 theta2
            (fun y => (X ^ n : ℝ[X]).eval y) (w u.toNNReal)) *
          clampProd (fun j => e (r j)) (fun j => w (r j)) =
        clampUnit (w t') ^ n * H w - clampUnit (w u0) ^ n * H w -
          (∫ u in (u0 : ℝ)..t, F w u) * H w := by
    filter_upwards [hP.2.2.1] with w hw
    rw [hH w, ht't]
    have hint : (∫ u in (u0 : ℝ)..t, wfSelectionMutationGenerator sigma theta1 theta2
        (fun y => (X ^ n : ℝ[X]).eval y) (w u.toNNReal)) =
        ∫ u in (u0 : ℝ)..t, F w u := by
      refine intervalIntegral.integral_congr fun u _ => ?_
      simp only [F, A, B, C, wfSelectionMutationGenerator_monomial, clampUnit_of_mem (hw _)]
    rw [hint]
    simp only [eval_pow, eval_X, clampUnit_of_mem (hw _)]
    ring
  rw [integral_congr_ae hae] at hm
  have hHb : ∀ w, |H w| ≤ 1 := fun w => abs_prod_clampUnit_pow_le S (fun t => w t) e
  have hHc : Continuous H := continuous_histProd S e
  have hint_pow : ∀ (m : ℕ) (u : ℝ≥0),
      Integrable (fun w : C(ℝ≥0, ℝ) => clampUnit (w u) ^ m * H w) P := by
    intro m u
    refine Integrable.of_bound (C := 1)
      (((continuous_clampUnit.comp (continuous_eval_const u)).pow m).mul
        hHc).aestronglyMeasurable (Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |clampUnit (w u) ^ m| ≤ 1 := by
      simpa using abs_prod_clampUnit_pow_le {()} (fun _ => w u) (fun _ => m)
    calc |clampUnit (w u) ^ m| * |H w| ≤ 1 * 1 := mul_le_mul h1 (hHb w) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hIc : Continuous fun w => ∫ u in (u0 : ℝ)..t, F w u :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hFc _ _
  have hint_drift : Integrable (fun w => (∫ u in (u0 : ℝ)..t, F w u) * H w) P := by
    refine Integrable.of_bound (C := L * |t - u0| * 1)
      (hIc.mul hHc).aestronglyMeasurable (Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul ?_ (hHb w) (abs_nonneg _) (by positivity)
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (u0 : ℝ)) (b := t)
      (f := F w) (C := L) (fun u _ => by rw [Real.norm_eq_abs]; exact hFb w u)
    simpa [Real.norm_eq_abs] using this
  rw [integral_sub (f := fun w => clampUnit (w t') ^ n * H w - clampUnit (w u0) ^ n * H w)
      ((hint_pow n t').sub (hint_pow n u0)) hint_drift,
    integral_sub (hint_pow n t') (hint_pow n u0)] at hm
  have hswap : ∫ w, (∫ u in (u0 : ℝ)..t, F w u) * H w ∂P =
      ∫ u in (u0 : ℝ)..t,
        (wfMomentRate n + (n : ℝ) * theta1 / 2) *
            (wfHistMoment P S e (n - 1) u - wfHistMoment P S e n u) +
          (-sigma) * (n : ℝ) *
            (wfHistMoment P S e (n + 1) u - wfHistMoment P S e n u) -
          (n : ℝ) * theta2 / 2 * wfHistMoment P S e n u := by
    simp_rw [← intervalIntegral.integral_mul_const]
    simp_rw [intervalIntegral.integral_of_le hst]
    rw [integral_integral_swap]
    · refine setIntegral_congr_fun measurableSet_Ioc fun u _ => ?_
      let U (m : ℕ) : C(ℝ≥0, ℝ) → ℝ := fun w => clampUnit (w u.toNNReal) ^ m * H w
      have hU (m : ℕ) : Integrable (U m) P := hint_pow m u.toNNReal
      have ef : (fun w => F w u * H w) =
          fun w => A * (U (n - 1) w - U n w) + B * (U (n + 1) w - U n w) - C * U n w := by
        funext w
        dsimp [F, U]
        ring
      change (∫ w, F w u * H w ∂P) =
        A * ((∫ w, U (n - 1) w ∂P) - ∫ w, U n w ∂P) +
          B * ((∫ w, U (n + 1) w ∂P) - ∫ w, U n w ∂P) - C * ∫ w, U n w ∂P
      have hAint : Integrable (fun w => A * (U (n - 1) w - U n w)) P :=
        ((hU (n - 1)).sub (hU n)).const_mul A
      have hBint : Integrable (fun w => B * (U (n + 1) w - U n w)) P :=
        ((hU (n + 1)).sub (hU n)).const_mul B
      have hCint : Integrable (fun w => C * U n w) P := (hU n).const_mul C
      rw [ef, integral_sub
        (f := fun w => A * (U (n - 1) w - U n w) + B * (U (n + 1) w - U n w))
        (g := fun w => C * U n w) (hAint.add hBint) hCint,
        integral_add hAint hBint,
        integral_const_mul, integral_const_mul, integral_const_mul,
        integral_sub (hU (n - 1)) (hU n), integral_sub (hU (n + 1)) (hU n)]
    · refine Integrable.of_bound (C := L * 1)
        ((hFc.mul (hHc.comp continuous_fst)).aestronglyMeasurable) (Eventually.of_forall ?_)
      rintro ⟨w, u⟩
      simp only [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hFb w u) (hHb w) (abs_nonneg _) (by positivity)
  rw [hswap] at hm
  have hts : t.toNNReal = t' := rfl
  have hss : ((u0 : ℝ)).toNNReal = u0 := Real.toNNReal_coe
  have e1 : wfHistMoment P S e n t = ∫ w, clampUnit (w t') ^ n * H w ∂P := rfl
  have e2 : wfHistMoment P S e n u0 = ∫ w, clampUnit (w u0) ^ n * H w ∂P := by
    unfold wfHistMoment; rw [hss]
  rw [e1, e2]
  linarith

theorem IsWrightFisherSelectionMutationWindowLaw.reflect
    {s theta1 theta2 : ℝ} {μ : Measure ℝ} {P : Measure C(ℝ≥0, ℝ)} {T : ℝ≥0}
    (hP : IsWrightFisherSelectionMutationWindowLaw s theta1 theta2 T μ P) :
    IsWrightFisherSelectionMutationWindowLaw (-s) theta2 theta1 T
      (μ.map (fun z => 1 - z)) (wfSMReflectLaw P) := by
  let e : C(ℝ≥0, ℝ) ≃ᵐ C(ℝ≥0, ℝ) :=
    { toFun := wfSMReflectPath
      invFun := wfSMReflectPath
      left_inv := wfSMReflectPath_involutive
      right_inv := wfSMReflectPath_involutive
      measurable_toFun := continuous_wfSMReflectPath.measurable
      measurable_invFun := continuous_wfSMReflectPath.measurable }
  have : IsProbabilityMeasure P := hP.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Measure.isProbabilityMeasure_map_iff continuous_wfSMReflectPath.measurable.aemeasurable
      |>.mpr inferInstance
  · change (P.map wfSMReflectPath).map (fun w => w (0 : ℝ≥0)) =
      μ.map (fun z => 1 - z)
    rw [Measure.map_map (continuous_eval_const (0 : ℝ≥0)).measurable
      continuous_wfSMReflectPath.measurable, ← hP.2.1,
      Measure.map_map (g := fun z : ℝ => 1 - z)
        (continuous_const.sub continuous_id).measurable
        (continuous_eval_const (0 : ℝ≥0)).measurable]
    rfl
  · change ∀ᵐ w ∂P.map e, ∀ t, w t ∈ Set.Icc (0 : ℝ) 1
    rw [e.measurableEmbedding.ae_map_iff]
    filter_upwards [hP.2.2.1] with w hw
    intro t
    change 0 ≤ 1 - w t ∧ 1 - w t ≤ 1
    constructor <;> linarith [(hw t).1, (hw t).2]
  · rintro f ⟨p, rfl⟩ a b hab hbT k r hr h
    let q : Polynomial ℝ := p.comp (1 - Polynomial.X)
    let c : C((Fin k → ℝ), (Fin k → ℝ)) :=
      ⟨fun v j => 1 - v j, continuous_pi fun j => continuous_const.sub (continuous_apply j)⟩
    have hm := hP.2.2.2 (fun z => q.eval z) ⟨q, rfl⟩ a b hab hbT k r hr
      (h.compContinuous c)
    have hfun (z : ℝ) : q.eval z = p.eval (1 - z) := by simp [q]
    have hgen (z : ℝ) : wfSelectionMutationGenerator s theta1 theta2 (fun z => q.eval z) z =
        wfSelectionMutationGenerator (-s) theta2 theta1 (fun z => p.eval z) (1 - z) := by
      simpa only [hfun] using wfSelectionMutationGenerator_reflect s theta1 theta2 p z
    simp only [hgen] at hm
    change (∫ w, (p.eval (w b) - p.eval (w a) -
      ∫ u in (a : ℝ)..b, wfSelectionMutationGenerator (-s) theta2 theta1
        (fun z => p.eval z) (w u.toNNReal)) * h (fun j => w (r j)) ∂P.map e) = 0
    rw [integral_map_equiv e]
    change (∫ w, (p.eval (1 - w b) - p.eval (1 - w a) -
      ∫ u in (a : ℝ)..b, wfSelectionMutationGenerator (-s) theta2 theta1
        (fun z => p.eval z) (1 - w u.toNNReal)) * h (fun j => 1 - w (r j)) ∂P) = 0
    simpa only [BoundedContinuousFunction.compContinuous_apply, c,
      ContinuousMap.coe_mk, hfun] using hm

private theorem wfHistMoment_eq_of_stopped_eq
    {P Q : Measure C(ℝ≥0, ℝ)} {T : ℝ≥0} (hPQ : P.map (stopContinuousPath T) =
      Q.map (stopContinuousPath T))
    (S : Finset ℝ≥0) (e : ℝ≥0 → ℕ) (hS : ∀ u ∈ S, u ≤ T)
    (n : ℕ) (v : ℝ) (hv : v.toNNReal ≤ T) :
    wfHistMoment P S e n v = wfHistMoment Q S e n v := by
  let F (w : C(ℝ≥0, ℝ)) := clampUnit (w v.toNNReal) ^ n *
    ∏ u ∈ S, clampUnit (w u) ^ e u
  have hF : Continuous F := ((continuous_clampUnit.comp
    (continuous_eval_const v.toNNReal)).pow n).mul (continuous_histProd S e)
  have hStop (w : C(ℝ≥0, ℝ)) : F (stopContinuousPath T w) = F w := by
    change clampUnit (w (min v.toNNReal T)) ^ n *
      (∏ u ∈ S, clampUnit (w (min u T)) ^ e u) = _
    rw [min_eq_left hv]
    congr 1
    exact Finset.prod_congr rfl fun u hu => by rw [min_eq_left (hS u hu)]
  have hm := congrArg (fun M => ∫ w, F w ∂M) hPQ
  simp only [integral_map (continuous_stopContinuousPath T).measurable.aemeasurable
    hF.aestronglyMeasurable, hStop] at hm
  exact hm

private noncomputable def coherentHistMoment
    (P : ℝ≥0 → Measure C(ℝ≥0, ℝ)) (s : ℝ≥0) (S : Finset ℝ≥0)
    (e : ℝ≥0 → ℕ) (n : ℕ) (v : ℝ) : ℝ :=
  wfHistMoment (P (max s v.toNNReal)) S e n v

private theorem coherentHistMoment_eq_fixed
    {P : ℝ≥0 → Measure C(ℝ≥0, ℝ)}
    (hP : ∀ {s t : ℝ≥0}, s ≤ t → (P t).map (stopContinuousPath s) =
      (P s).map (stopContinuousPath s))
    {s T : ℝ≥0} (hs : s ≤ T) (S : Finset ℝ≥0) (e : ℝ≥0 → ℕ)
    (hS : ∀ u ∈ S, u ≤ s) (n : ℕ) (v : ℝ) (hv : v.toNNReal ≤ T) :
    coherentHistMoment P s S e n v = wfHistMoment (P T) S e n v := by
  exact (wfHistMoment_eq_of_stopped_eq (hP (max_le hs hv)) S e
    (fun u hu => (hS u hu).trans (le_max_left ..)) n v (le_max_right ..)).symm

private theorem continuous_coherentHistMoment
    {P : ℝ≥0 → Measure C(ℝ≥0, ℝ)} [∀ u, IsFiniteMeasure (P u)]
    (hP : ∀ {s t : ℝ≥0}, s ≤ t → (P t).map (stopContinuousPath s) =
      (P s).map (stopContinuousPath s))
    {s : ℝ≥0} (S : Finset ℝ≥0) (e : ℝ≥0 → ℕ) (hS : ∀ u ∈ S, u ≤ s) (n : ℕ) :
    Continuous (coherentHistMoment P s S e n) := by
  apply continuous_iff_continuousAt.2
  intro v
  let T : ℝ≥0 := max s (v + 1).toNNReal
  apply (continuous_wfHistMoment (P T) S e n).continuousAt.congr_of_eventuallyEq
  filter_upwards [eventually_lt_nhds (show v < v + 1 by linarith)] with u hu
  exact coherentHistMoment_eq_fixed hP (le_max_left ..) S e hS n u
    ((Real.toNNReal_le_toNNReal hu.le).trans (le_max_right ..))

private theorem abs_coherentHistMoment_le
    {P : ℝ≥0 → Measure C(ℝ≥0, ℝ)} [∀ u, IsProbabilityMeasure (P u)]
    (s : ℝ≥0) (S : Finset ℝ≥0) (e : ℝ≥0 → ℕ) (n : ℕ) (u : ℝ) :
    |coherentHistMoment P s S e n u| ≤ 1 := by
  have h := norm_integral_le_of_norm_le_const (μ := P (max s u.toNNReal)) (C := 1)
    (f := fun w => clampUnit (w u.toNNReal) ^ n * ∏ v ∈ S, clampUnit (w v) ^ e v)
    (Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs, abs_mul]
      have h1 : |clampUnit (w u.toNNReal) ^ n| ≤ 1 := by
        simpa using abs_prod_clampUnit_pow_le {()} (fun _ => w u.toNNReal) (fun _ => n)
      exact (mul_le_mul h1 (abs_prod_clampUnit_pow_le S (fun v => w v) e)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
  simpa only [coherentHistMoment, wfHistMoment, Real.norm_eq_abs, probReal_univ, mul_one] using h

private theorem coherentHistMoment_integral_eq
    {sigma theta1 theta2 : ℝ} {μ : Measure ℝ} {P : ℝ≥0 → Measure C(ℝ≥0, ℝ)}
    (hP : ∀ T, IsWrightFisherSelectionMutationWindowLaw sigma theta1 theta2 T μ (P T))
    (hCoherent : ∀ {s t : ℝ≥0}, s ≤ t → (P t).map (stopContinuousPath s) =
      (P s).map (stopContinuousPath s))
    {s : ℝ≥0} (S : Finset ℝ≥0) (e : ℝ≥0 → ℕ) (hS : ∀ u ∈ S, u ≤ s) (n : ℕ)
    {t : ℝ} (ht : (s : ℝ) ≤ t) :
    let M := coherentHistMoment P s S e
    M n t = M n s + ∫ u in (s : ℝ)..t,
      (wfMomentRate n + (n : ℝ) * theta1 / 2) * (M (n - 1) u - M n u) +
        (-sigma) * (n : ℝ) * (M (n + 1) u - M n u) - (n : ℝ) * theta2 / 2 * M n u := by
  intro M
  let T := t.toNNReal
  have hs : s ≤ T := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (s.coe_nonneg.trans ht)]
    exact ht
  have htT : t ≤ (T : ℝ) := by rw [Real.coe_toNNReal _ (s.coe_nonneg.trans ht)]
  have hMt := coherentHistMoment_eq_fixed hCoherent hs S e hS n t le_rfl
  have hMs := coherentHistMoment_eq_fixed hCoherent hs S e hS n (s : ℝ)
    (by simpa only [Real.toNNReal_coe] using hs)
  change M n t = _ at hMt
  change M n (s : ℝ) = _ at hMs
  rw [hMt, hMs, wfHistMoment_integral_eq_windowLaw (hP T) S e hS n ht htT]
  congr 1
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le ht] at hu
  have hM (m : ℕ) : M m u = wfHistMoment (P T) S e m u :=
    coherentHistMoment_eq_fixed hCoherent hs S e hS m u (Real.toNNReal_le_toNNReal hu.2)
  simp only [hM]

private theorem coherentWindow_pathMoment_eq_of_nonpos_selection
    {sigma theta1 theta2 : ℝ} (hsigma : sigma ≤ 0) (h1 : 0 ≤ theta1) (h2 : 0 ≤ theta2)
    {μ : Measure ℝ} {P Q : ℝ≥0 → Measure C(ℝ≥0, ℝ)}
    (hP : ∀ T, IsWrightFisherSelectionMutationWindowLaw sigma theta1 theta2 T μ (P T))
    (hQ : ∀ T, IsWrightFisherSelectionMutationWindowLaw sigma theta1 theta2 T μ (Q T))
    (hPc : ∀ {s t : ℝ≥0}, s ≤ t → (P t).map (stopContinuousPath s) =
      (P s).map (stopContinuousPath s))
    (hQc : ∀ {s t : ℝ≥0}, s ≤ t → (Q t).map (stopContinuousPath s) =
      (Q s).map (stopContinuousPath s)) :
    ∀ (I : Finset ℝ≥0) (e : ℝ≥0 → ℕ) (T : ℝ≥0), (∀ u ∈ I, u ≤ T) →
      pathMoment (P T) I e = pathMoment (Q T) I e := by
  classical
  let (T : ℝ≥0) : IsProbabilityMeasure (P T) := (hP T).1
  let (T : ℝ≥0) : IsProbabilityMeasure (Q T) := (hQ T).1
  intro I
  induction I using Finset.induction_on_max with
  | empty => intro e T _; simp [pathMoment]
  | insert a S hlt ih =>
    intro e T hT
    have haS : a ∉ S := fun h => lt_irrefl a (hlt a h)
    let s0 : ℝ≥0 := if hS : S.Nonempty then S.max' hS else 0
    have hS0 : ∀ u ∈ S, u ≤ s0 := by
      intro u hu
      have hne : S.Nonempty := ⟨u, hu⟩
      simp only [s0, hne, ↓reduceDIte]
      exact S.le_max' u hu
    have hs0a : s0 ≤ a := by
      by_cases hne : S.Nonempty
      · simp only [s0, hne, ↓reduceDIte]; exact (hlt _ (S.max'_mem hne)).le
      · simp only [s0, hne, ↓reduceDIte]; exact zero_le
    have hbase (m : ℕ) : wfHistMoment (P s0) S e m s0 = wfHistMoment (Q s0) S e m s0 := by
      by_cases hne : S.Nonempty
      · have hs0S : s0 ∈ S := by simp only [s0, hne, ↓reduceDIte, Finset.max'_mem]
        have hRewrite (M : Measure C(ℝ≥0, ℝ)) :
            wfHistMoment M S e m s0 = pathMoment M S (e + Pi.single s0 m) := by
          simp only [wfHistMoment, pathMoment, Real.toNNReal_coe]
          refine integral_congr_ae (Eventually.of_forall fun w => ?_)
          have hs : ∏ u ∈ S, clampUnit (w u) ^ (Pi.single s0 m : ℝ≥0 → ℕ) u =
              clampUnit (w s0) ^ m := by
            rw [Finset.prod_eq_single_of_mem s0 hs0S]
            · simp
            · intro b _ hb; simp [hb]
          simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, hs]
          ring
        rw [hRewrite, hRewrite, ih _ s0 hS0]
      · have hSe : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        have hs00 : s0 = 0 := by simp only [s0, hne, ↓reduceDIte]
        have hRewrite (M : Measure C(ℝ≥0, ℝ))
            (hM : M.map (fun w => w (0 : ℝ≥0)) = μ) :
            wfHistMoment M S e m s0 = ∫ z, clampUnit z ^ m ∂μ := by
          simp only [wfHistMoment, hSe, Finset.prod_empty, mul_one, hs00, NNReal.coe_zero,
            Real.toNNReal_zero]
          rw [← hM, integral_map (f := fun z : ℝ => clampUnit z ^ m)
            (continuous_eval_const (0 : ℝ≥0)).aemeasurable
            (continuous_clampUnit.pow m).aestronglyMeasurable]
        rw [hRewrite _ (hP s0).2.1, hRewrite _ (hQ s0).2.1]
    let MP := coherentHistMoment P s0 S e
    let MQ := coherentHistMoment Q s0 S e
    have hMP (m : ℕ) : Continuous (MP m) :=
      continuous_coherentHistMoment hPc S e hS0 m
    have hMQ (m : ℕ) : Continuous (MQ m) :=
      continuous_coherentHistMoment hQc S e hS0 m
    let f (m : ℕ) (u : ℝ) := MP m ((s0 : ℝ) + u) - MQ m ((s0 : ℝ) + u)
    have hf (m : ℕ) : Continuous (f m) :=
      ((hMP m).comp (continuous_const.add continuous_id)).sub
        ((hMQ m).comp (continuous_const.add continuous_id))
    have hzero (m : ℕ) : f m 0 = 0 := by
      simp only [f, MP, MQ, add_zero, coherentHistMoment, Real.toNNReal_coe, max_self,
        hbase m, sub_self]
    have hb (m : ℕ) (u : ℝ) (_ : 0 ≤ u) : |f m u| ≤ 2 := by
      have hP' := abs_coherentHistMoment_le (P := P) s0 S e m ((s0 : ℝ) + u)
      have hQ' := abs_coherentHistMoment_le (P := Q) s0 S e m ((s0 : ℝ) + u)
      exact (abs_sub _ _).trans (by linarith [add_le_add hP' hQ'])
    have hDeriv {M : ℝ≥0 → Measure C(ℝ≥0, ℝ)}
        (hM : ∀ U, IsWrightFisherSelectionMutationWindowLaw sigma theta1 theta2 U μ (M U))
        (hMc : ∀ {s t : ℝ≥0}, s ≤ t → (M t).map (stopContinuousPath s) =
          (M s).map (stopContinuousPath s))
        (m : ℕ) (u : ℝ) (hu : 0 ≤ u) :
        let N := coherentHistMoment M s0 S e
        let v := (s0 : ℝ) + u
        HasDerivWithinAt (fun z => N m ((s0 : ℝ) + z))
          ((wfMomentRate m + (m : ℝ) * theta1 / 2) * (N (m - 1) v - N m v) +
            (-sigma) * (m : ℝ) * (N (m + 1) v - N m v) -
            (m : ℝ) * theta2 / 2 * N m v) (Ici u) u := by
      let (U : ℝ≥0) : IsProbabilityMeasure (M U) := (hM U).1
      intro N v
      have hNc (k : ℕ) : Continuous (N k) := continuous_coherentHistMoment hMc S e hS0 k
      let G (z : ℝ) :=
        (wfMomentRate m + (m : ℝ) * theta1 / 2) * (N (m - 1) z - N m z) +
          (-sigma) * (m : ℝ) * (N (m + 1) z - N m z) - (m : ℝ) * theta2 / 2 * N m z
      have hGc : Continuous G := by unfold G; fun_prop
      have hshift : Continuous (fun z : ℝ => G ((s0 : ℝ) + z)) :=
        hGc.comp (continuous_const.add continuous_id)
      change HasDerivWithinAt _ (G v) _ _
      have hD : HasDerivWithinAt
          (fun z => N m s0 + ∫ x in (0 : ℝ)..z, G ((s0 : ℝ) + x)) (G v) (Ici u) u :=
        (((hshift.integral_hasStrictDerivAt 0 u).hasDerivAt).const_add (N m s0)).hasDerivWithinAt
      refine hD.congr_of_mem (fun z hz => ?_) self_mem_Ici
      have hsz : (s0 : ℝ) ≤ (s0 : ℝ) + z := by linarith [hu.trans hz]
      have hN : N m ((s0 : ℝ) + z) = N m s0 + ∫ x in (s0 : ℝ)..(s0 : ℝ) + z, G x :=
        coherentHistMoment_integral_eq hM hMc S e hS0 m hsz
      rw [hN]
      change N m s0 + (∫ x in (s0 : ℝ)..(s0 : ℝ) + z, G x) =
        N m s0 + ∫ x in (0 : ℝ)..z, G ((s0 : ℝ) + x)
      congr 1
      simpa only [add_zero] using
        (intervalIntegral.integral_comp_add_left G (a := (0 : ℝ)) (b := z) (s0 : ℝ)).symm
    have hDf (m : ℕ) (u : ℝ) (hu : 0 ≤ u) :
        HasDerivWithinAt (f m)
          ((wfMomentRate m + (m : ℝ) * theta1 / 2) * (f (m - 1) u - f m u) +
            (-sigma) * (m : ℝ) * (f (m + 1) u - f m u) -
            (m : ℝ) * theta2 / 2 * f m u) (Ici u) u := by
      convert (hDeriv hP hPc m u hu).sub (hDeriv hQ hQc m u hu) using 1
      dsimp only [f, MP, MQ]
      ring
    have hz := wfMomentSystem_eq_zero (-sigma) theta1 theta2
      (neg_nonneg.mpr hsigma) h1 h2 f hf hzero hb hDf (e a) ((a : ℝ) - s0)
        (sub_nonneg.mpr (show (s0 : ℝ) ≤ (a : ℝ) from hs0a))
    have hsum : (s0 : ℝ) + ((a : ℝ) - s0) = a := by ring
    have hcoh : MP (e a) a = MQ (e a) a := sub_eq_zero.mp (by simpa only [f, hsum] using hz)
    have haT : a ≤ T := hT a (Finset.mem_insert_self a S)
    have hsa : s0 ≤ T := hs0a.trans haT
    have hEqP : MP (e a) a = wfHistMoment (P T) S e (e a) a :=
      coherentHistMoment_eq_fixed hPc hsa S e hS0 (e a) a
        (by simpa only [Real.toNNReal_coe] using haT)
    have hEqQ : MQ (e a) a = wfHistMoment (Q T) S e (e a) a :=
      coherentHistMoment_eq_fixed hQc hsa S e hS0 (e a) a
        (by simpa only [Real.toNNReal_coe] using haT)
    have hRewrite (M : Measure C(ℝ≥0, ℝ)) :
        pathMoment M (insert a S) e = wfHistMoment M S e (e a) a := by
      simp only [pathMoment, wfHistMoment, Finset.prod_insert haS, Real.toNNReal_coe]
    rw [hRewrite, hRewrite, ← hEqP, ← hEqQ, hcoh]

private theorem stopped_eq_of_window_pathMoments
    {P Q : Measure C(ℝ≥0, ℝ)} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : ∀ᵐ w ∂P, ∀ u, w u ∈ Icc (0 : ℝ) 1)
    (hQ : ∀ᵐ w ∂Q, ∀ u, w u ∈ Icc (0 : ℝ) 1) (T : ℝ≥0)
    (h : ∀ (I : Finset ℝ≥0) (e : ℝ≥0 → ℕ), (∀ u ∈ I, u ≤ T) →
      pathMoment P I e = pathMoment Q I e) :
    P.map (stopContinuousPath T) = Q.map (stopContinuousPath T) := by
  classical
  have hS := (continuous_stopContinuousPath T).measurable
  have hclosed : MeasurableSet {w : C(ℝ≥0, ℝ) | ∀ u, w u ∈ Icc (0 : ℝ) 1} := by
    have hc : IsClosed (⋂ u : ℝ≥0, {w : C(ℝ≥0, ℝ) | w u ∈ Icc (0 : ℝ) 1}) :=
      isClosed_iInter fun u => isClosed_Icc.preimage (continuous_eval_const u)
    simpa only [Set.ofPred_forall] using hc.measurableSet
  have hmem {M : Measure C(ℝ≥0, ℝ)} (hm : ∀ᵐ w ∂M, ∀ u, w u ∈ Icc (0 : ℝ) 1) :
      ∀ᵐ w ∂M.map (stopContinuousPath T), ∀ u, w u ∈ Icc (0 : ℝ) 1 :=
    (ae_map_iff hS.aemeasurable hclosed).2 (hm.mono fun w hw u => hw (min u T))
  apply eq_of_pathMoment_eq (hmem hP) (hmem hQ)
  intro I e
  let k (u : ℝ≥0) := min u T
  let J := I.image k
  let d (v : ℝ≥0) := ∑ u ∈ I.filter (fun u => k u = v), e u
  have hJ : ∀ v ∈ J, v ≤ T := by
    intro v hv
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hv
    exact min_le_right u T
  have hRewrite (M : Measure C(ℝ≥0, ℝ)) :
      pathMoment (M.map (stopContinuousPath T)) I e = pathMoment M J d := by
    rw [pathMoment, integral_map hS.aemeasurable (continuous_histProd I e).aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [] with w
    change (∏ u ∈ I, clampUnit (w (k u)) ^ e u) = ∏ v ∈ J, clampUnit (w v) ^ d v
    calc
      _ = ∏ v ∈ J, ∏ u ∈ I.filter (fun u => k u = v), clampUnit (w (k u)) ^ e u :=
        (Finset.prod_fiberwise_of_maps_to (fun u hu => Finset.mem_image_of_mem k hu) _).symm
      _ = _ := by
        apply Finset.prod_congr rfl
        intro v hv
        rw [show d v = _ from rfl, ← Finset.prod_pow_eq_pow_sum]
        apply Finset.prod_congr rfl
        intro u hu
        rw [(Finset.mem_filter.mp hu).2]
  rw [hRewrite, hRewrite, h J d hJ]

theorem coherent_window_laws_stopped_eq
    {sigma theta1 theta2 : ℝ} (h1 : 0 ≤ theta1) (h2 : 0 ≤ theta2)
    {μ : Measure ℝ} {P Q : ℝ≥0 → Measure C(ℝ≥0, ℝ)}
    (hP : ∀ T, IsWrightFisherSelectionMutationWindowLaw sigma theta1 theta2 T μ (P T))
    (hQ : ∀ T, IsWrightFisherSelectionMutationWindowLaw sigma theta1 theta2 T μ (Q T))
    (hPc : ∀ {s t : ℝ≥0}, s ≤ t → (P t).map (stopContinuousPath s) =
      (P s).map (stopContinuousPath s))
    (hQc : ∀ {s t : ℝ≥0}, s ≤ t → (Q t).map (stopContinuousPath s) =
      (Q s).map (stopContinuousPath s)) (T : ℝ≥0) :
    (P T).map (stopContinuousPath T) = (Q T).map (stopContinuousPath T) := by
  by_cases hsigma : sigma ≤ 0
  · let : IsProbabilityMeasure (P T) := (hP T).1
    let : IsProbabilityMeasure (Q T) := (hQ T).1
    exact stopped_eq_of_window_pathMoments (hP T).2.2.1 (hQ T).2.2.1 T
      (fun I e hI => coherentWindow_pathMoment_eq_of_nonpos_selection hsigma h1 h2
        hP hQ hPc hQc I e T hI)
  · let Pr (u : ℝ≥0) := wfSMReflectLaw (P u)
    let Qr (u : ℝ≥0) := wfSMReflectLaw (Q u)
    have hComm (s : ℝ≥0) (M : Measure C(ℝ≥0, ℝ)) :
        (wfSMReflectLaw M).map (stopContinuousPath s) =
          wfSMReflectLaw (M.map (stopContinuousPath s)) := by
      have hS := (continuous_stopContinuousPath s).measurable
      have hR := continuous_wfSMReflectPath.measurable
      rw [wfSMReflectLaw, wfSMReflectLaw, Measure.map_map hS hR, Measure.map_map hR hS]
      rfl
    have hPr (u : ℝ≥0) : IsWrightFisherSelectionMutationWindowLaw (-sigma) theta2 theta1 u
        (μ.map (fun x => 1 - x)) (Pr u) := (hP u).reflect
    have hQr (u : ℝ≥0) : IsWrightFisherSelectionMutationWindowLaw (-sigma) theta2 theta1 u
        (μ.map (fun x => 1 - x)) (Qr u) := (hQ u).reflect
    have hPrc {s t : ℝ≥0} (hst : s ≤ t) : (Pr t).map (stopContinuousPath s) =
        (Pr s).map (stopContinuousPath s) := by
      simp only [Pr, hComm, hPc hst]
    have hQrc {s t : ℝ≥0} (hst : s ≤ t) : (Qr t).map (stopContinuousPath s) =
        (Qr s).map (stopContinuousPath s) := by
      simp only [Qr, hComm, hQc hst]
    let : IsProbabilityMeasure (Pr T) := (hPr T).1
    let : IsProbabilityMeasure (Qr T) := (hQr T).1
    have hh := stopped_eq_of_window_pathMoments (hPr T).2.2.1 (hQr T).2.2.1 T
      (fun I e hI => coherentWindow_pathMoment_eq_of_nonpos_selection
        (neg_nonpos.mpr (le_of_not_ge hsigma)) h2 h1 hPr hQr hPrc hQrc I e T hI)
    change (wfSMReflectLaw (P T)).map (stopContinuousPath T) =
      (wfSMReflectLaw (Q T)).map (stopContinuousPath T) at hh
    rw [hComm, hComm] at hh
    have he := congrArg wfSMReflectLaw hh
    simpa only [wfSMReflectLaw_involutive ((P T).map (stopContinuousPath T)),
      wfSMReflectLaw_involutive ((Q T).map (stopContinuousPath T))] using he

theorem IsWrightFisherSelectionMutationInitialLaw.groundWeight_tilt_stopped_eq_selected
    {sigma theta1 theta2 : ℝ} {μ : Measure ℝ} {P Q : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationInitialLaw 0 theta1 theta2 μ P)
    (hQ : IsWrightFisherSelectionMutationInitialLaw sigma theta1 theta2 μ Q)
    (h1 : 0 ≤ theta1) (h2 : 0 ≤ theta2) (T : ℝ≥0) :
    (P.withDensity (fun w => ENNReal.ofReal (wfSelectionGroundWeight sigma theta1 theta2 T w))).map
      (stopContinuousPath T) = Q.map (stopContinuousPath T) :=
  coherent_window_laws_stopped_eq h1 h2 (hP.groundWeight_windowLaw sigma h1 h2)
    hQ.windowLaw (fun {_ _} hst => hP.neutral_groundWeight_stopped_projective sigma h1 h2 _ _ hst)
    (fun {_ _} _ => rfl) T

theorem IsWrightFisherSelectionMutationInitialLaw.groundWeight_tilt_eval_eq_selected
    {sigma theta1 theta2 : ℝ} {μ : Measure ℝ} {P Q : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationInitialLaw 0 theta1 theta2 μ P)
    (hQ : IsWrightFisherSelectionMutationInitialLaw sigma theta1 theta2 μ Q)
    (h1 : 0 ≤ theta1) (h2 : 0 ≤ theta2) (T : ℝ≥0) :
    (P.withDensity (fun w => ENNReal.ofReal (wfSelectionGroundWeight sigma theta1 theta2 T w))).map
      (fun w => w T) = Q.map (fun w => w T) := by
  let E : C(ℝ≥0, ℝ) → ℝ := fun w => w T
  have hE : Measurable E := ContinuousMap.measurable_eval _
  have hS := (continuous_stopContinuousPath T).measurable
  have hStop : E ∘ stopContinuousPath T = E := by
    funext w
    exact congrArg w (min_self T)
  have h := congrArg (Measure.map E) (hP.groundWeight_tilt_stopped_eq_selected hQ h1 h2 T)
  simpa only [Measure.map_map hE hS, hStop] using h

theorem IsWrightFisherSelectionMutationInitialLaw.selected_eval_between_neutral_smul
    {sigma theta1 theta2 : ℝ} {μ : Measure ℝ} {P Q : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationInitialLaw 0 theta1 theta2 μ P)
    (hQ : IsWrightFisherSelectionMutationInitialLaw sigma theta1 theta2 μ Q)
    (h1 : 0 ≤ theta1) (h2 : 0 ≤ theta2) (T : ℝ≥0) :
    let radius := |sigma| + (sigma ^ 2 / 8 + |sigma| * max theta1 theta2 / 2) * (T : ℝ)
    ENNReal.ofReal (Real.exp (-radius)) • P.map (fun w => w T) ≤ Q.map (fun w => w T) ∧
      Q.map (fun w => w T) ≤ ENNReal.ofReal (Real.exp radius) • P.map (fun w => w T) := by
  have h := hP.neutral_groundWeight_tilt_marginal_bounds sigma h1 h2 T
  dsimp only at h
  rwa [hP.groundWeight_tilt_eval_eq_selected hQ h1 h2 T] at h

end Rhone.Diffusion
