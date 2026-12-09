/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.Selection.MutationDuality

/-!
# History-weighted moments under selection and mutation -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Polynomial Filter Topology Set Probability
open scoped NNReal BoundedContinuousFunction

theorem wfHistMoment_integral_eq_selectionMutation
    {sigma theta1 theta2 x : ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationDiffusionLaw sigma theta1 theta2 x P)
    (S : Finset ℝ≥0) (e : ℝ≥0 → ℕ) {u0 : ℝ≥0}
    (hS : ∀ u ∈ S, u ≤ u0) (n : ℕ) {t : ℝ}
    (ht : (u0 : ℝ) ≤ t) :
    wfHistMoment P S e n t = wfHistMoment P S e n u0 +
      ∫ u in (u0 : ℝ)..t,
        (wfMomentRate n + (n : ℝ) * theta1 / 2) *
            (wfHistMoment P S e (n - 1) u - wfHistMoment P S e n u) +
          (-sigma) * (n : ℝ) *
            (wfHistMoment P S e (n + 1) u - wfHistMoment P S e n u) -
          (n : ℝ) * theta2 / 2 * wfHistMoment P S e n u := by
  have hst := ht
  have := hP.isProbabilityMeasure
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
  have hm := hP.martingale _ ⟨X ^ n, rfl⟩ u0 t' hst' k r hr (clampProd fun j => e (r j))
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
    filter_upwards [hP.mem] with w hw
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

end Rhone.Diffusion
