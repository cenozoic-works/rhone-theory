/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Rhone.Diffusion.WrightFisher.Selection.MutationLaw
public import Rhone.Diffusion.WrightFisher.Selection.Stationary
public import Rhone.Diffusion.WrightFisher.Selection.MutationMarkov

/-!
# Whole-path stationarity with selection and mutation -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Polynomial Filter Topology Set Probability
open scoped NNReal BoundedContinuousFunction

def IsWrightFisherSelectionMutationInitialLaw (sigma theta1 theta2 : ℝ)
    (mu : Measure ℝ) (P : Measure C(ℝ≥0, ℝ)) : Prop :=
  IsProbabilityMeasure P ∧ P.map (fun w => w (0 : ℝ≥0)) = mu ∧
    (∀ᵐ w ∂P, ∀ t, w t ∈ Set.Icc (0 : ℝ) 1) ∧
    ∀ f ∈ polynomialFunctions, ∀ s t : ℝ≥0, s ≤ t →
      ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s) →
      ∀ h : (Fin k → ℝ) →ᵇ ℝ,
        (∫ w, (f (w t) - f (w s) -
          ∫ u in (s : ℝ)..t,
            wfSelectionMutationGenerator sigma theta1 theta2 f (w u.toNNReal)) *
              h (fun j => w (r j)) ∂P) = 0

theorem IsWrightFisherSelectionMutationInitialLaw.condIndep_stoppedPast_future_eval
    {sigma theta1 theta2 : ℝ} {μ : Measure ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationInitialLaw sigma theta1 theta2 μ P)
    (s t : ℝ≥0) (hst : s ≤ t) :
    letI : IsProbabilityMeasure P := hP.1
    ProbabilityTheory.CondIndepFun
      (MeasurableSpace.comap (fun w : C(ℝ≥0, ℝ) => w s) inferInstance)
      (ContinuousMap.measurable_eval s).comap_le
      (fun w : C(ℝ≥0, ℝ) =>
        (⟨fun u : ℝ≥0 => w (min u s),
          w.continuous.comp (continuous_id.min continuous_const)⟩ : C(ℝ≥0, ℝ)))
      (fun w : C(ℝ≥0, ℝ) => w t)
      P :=
  wfSelectionMutation_condIndep_stoppedPast_future_eval hP.1 hP.2.2.1 hP.2.2.2 s t hst

noncomputable def wfSMShiftPath (a : ℝ≥0) (w : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) :=
  w.comp ⟨fun u : ℝ≥0 => a + u, continuous_const.add continuous_id⟩

theorem wfHistMoment_integral_eq_initialLaw
    {sigma theta1 theta2 : ℝ} {mu : Measure ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationInitialLaw sigma theta1 theta2 mu P)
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
  have hm := hP.2.2.2 _ ⟨X ^ n, rfl⟩ u0 t' hst' k r hr (clampProd fun j => e (r j))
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

theorem IsWrightFisherSelectionMutationInitialLaw.unique
    {sigma theta1 theta2 : ℝ} (h1 : 0 ≤ theta1) (h2 : 0 ≤ theta2)
    {mu : Measure ℝ} {P Q : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationInitialLaw sigma theta1 theta2 mu P)
    (hQ : IsWrightFisherSelectionMutationInitialLaw sigma theta1 theta2 mu Q) :
    P = Q := by
  have hnonpos : ∀ {sigma theta1 theta2 : ℝ} {mu : Measure ℝ},
      sigma ≤ 0 → 0 ≤ theta1 → 0 ≤ theta2 →
      ∀ {P Q : Measure C(ℝ≥0, ℝ)},
      IsWrightFisherSelectionMutationInitialLaw sigma theta1 theta2 mu P →
      IsWrightFisherSelectionMutationInitialLaw sigma theta1 theta2 mu Q → P = Q := by
    intro sigma theta1 theta2 mu hsigma htheta1 htheta2 P Q hP hQ
    have := hP.1
    have := hQ.1
    have hMbnd : ∀ (M : Measure C(ℝ≥0, ℝ)),
        IsWrightFisherSelectionMutationInitialLaw sigma theta1 theta2 mu M →
        ∀ (S : Finset ℝ≥0) (e : ℝ≥0 → ℕ) (m : ℕ) (u : ℝ),
          |wfHistMoment M S e m u| ≤ 1 := by
      intro M hM S e m u
      have := hM.1
      have hh := norm_integral_le_of_norm_le_const (μ := M) (C := 1)
        (f := fun w => clampUnit (w u.toNNReal) ^ m * ∏ t ∈ S, clampUnit (w t) ^ e t)
        (Eventually.of_forall fun w => by
          rw [Real.norm_eq_abs, abs_mul]
          have h1 : |clampUnit (w u.toNNReal) ^ m| ≤ 1 := by
            simpa using abs_prod_clampUnit_pow_le {()} (fun _ => w u.toNNReal) (fun _ => m)
          have h2 := abs_prod_clampUnit_pow_le S (fun t => w t) e
          calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
               _ = 1 := by ring)
      simpa only [wfHistMoment, Real.norm_eq_abs, probReal_univ, mul_one] using hh
    have hpath : ∀ (I : Finset ℝ≥0) (e : ℝ≥0 → ℕ), pathMoment P I e = pathMoment Q I e := by
      intro I e
      classical
      induction I using Finset.induction_on_max generalizing e with
      | empty => simp [pathMoment]
      | insert a S hlt ih =>
        have haS : a ∉ S := fun h => lt_irrefl a (hlt a h)
        let s0 : ℝ≥0 := if hS : S.Nonempty then S.max' hS else 0
        have hS0 : ∀ t ∈ S, t ≤ s0 := by
          intro t ht
          have hne : S.Nonempty := ⟨t, ht⟩
          simp only [s0, hne, ↓reduceDIte]
          exact S.le_max' t ht
        have hs0a : s0 ≤ a := by
          by_cases hne : S.Nonempty
          · simp only [s0, hne, ↓reduceDIte]; exact (hlt _ (S.max'_mem hne)).le
          · simp only [s0, hne, ↓reduceDIte]; exact zero_le
        have hbase : ∀ m : ℕ, wfHistMoment P S e m s0 = wfHistMoment Q S e m s0 := by
          intro m
          by_cases hne : S.Nonempty
          · have hs0S : s0 ∈ S := by simp only [s0, hne, ↓reduceDIte]; exact S.max'_mem hne
            have hrw : ∀ (M : Measure C(ℝ≥0, ℝ)), wfHistMoment M S e m s0 =
                pathMoment M S (e + Pi.single s0 m) := by
              intro M
              simp only [wfHistMoment, pathMoment, Real.toNNReal_coe]
              refine integral_congr_ae (Eventually.of_forall fun w => ?_)
              have hsingle : ∏ t ∈ S, clampUnit (w t) ^ (Pi.single s0 m : ℝ≥0 → ℕ) t =
                  clampUnit (w s0) ^ m := by
                rw [Finset.prod_eq_single_of_mem s0 hs0S]
                · simp
                · intro b _ hb; simp [hb]
              simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, hsingle]
              ring
            rw [hrw, hrw, ih]
          · have hSe : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
            have hs00 : s0 = 0 := by simp only [s0, hne, ↓reduceDIte]
            have hrw : ∀ (M : Measure C(ℝ≥0, ℝ)),
                IsWrightFisherSelectionMutationInitialLaw sigma theta1 theta2 mu M →
                wfHistMoment M S e m s0 = ∫ z, clampUnit z ^ m ∂mu := by
              intro M hM
              have := hM.1
              simp only [wfHistMoment, hSe, Finset.prod_empty, mul_one, hs00, NNReal.coe_zero,
                Real.toNNReal_zero]
              rw [← hM.2.1, integral_map (f := fun z : ℝ => clampUnit z ^ m)
                (continuous_eval_const (0 : ℝ≥0)).aemeasurable
                (continuous_clampUnit.pow m).aestronglyMeasurable]
            rw [hrw P hP, hrw Q hQ]
        have hall : ∀ m : ℕ, ∀ t : ℝ, (s0 : ℝ) ≤ t →
            wfHistMoment P S e m t = wfHistMoment Q S e m t := by
          let f : ℕ → ℝ → ℝ := fun m u =>
            wfHistMoment P S e m ((s0 : ℝ) + u) - wfHistMoment Q S e m ((s0 : ℝ) + u)
          have hf (m : ℕ) : Continuous (f m) :=
            ((continuous_wfHistMoment P S e m).comp (continuous_const.add continuous_id)).sub
              ((continuous_wfHistMoment Q S e m).comp (continuous_const.add continuous_id))
          have hzero (m : ℕ) : f m 0 = 0 := by simp only [f, add_zero, hbase m, sub_self]
          have hbound (m : ℕ) (u : ℝ) (_hu : 0 ≤ u) : |f m u| ≤ 2 := by
            have hPbound := hMbnd P hP S e m ((s0 : ℝ) + u)
            have hQbound := hMbnd Q hQ S e m ((s0 : ℝ) + u)
            have hh : |f m u| ≤ |wfHistMoment P S e m ((s0 : ℝ) + u)| +
                |wfHistMoment Q S e m ((s0 : ℝ) + u)| := by
              dsimp only [f]
              simpa using abs_sub_le (wfHistMoment P S e m ((s0 : ℝ) + u)) 0
                (wfHistMoment Q S e m ((s0 : ℝ) + u))
            linarith
          have hRderiv (M : Measure C(ℝ≥0, ℝ))
              (hM : IsWrightFisherSelectionMutationInitialLaw sigma theta1 theta2 mu M)
              (m : ℕ) (u : ℝ) (hu : 0 ≤ u) :
              HasDerivWithinAt (fun z => wfHistMoment M S e m ((s0 : ℝ) + z))
                ((wfMomentRate m + (m : ℝ) * theta1 / 2) *
                    (wfHistMoment M S e (m - 1) ((s0 : ℝ) + u) -
                      wfHistMoment M S e m ((s0 : ℝ) + u)) +
                  (-sigma) * (m : ℝ) *
                    (wfHistMoment M S e (m + 1) ((s0 : ℝ) + u) -
                      wfHistMoment M S e m ((s0 : ℝ) + u)) -
                  (m : ℝ) * theta2 / 2 * wfHistMoment M S e m ((s0 : ℝ) + u))
                (Ici u) u := by
            have := hM.1
            let G : ℝ → ℝ := fun v =>
              (wfMomentRate m + (m : ℝ) * theta1 / 2) *
                  (wfHistMoment M S e (m - 1) v - wfHistMoment M S e m v) +
                (-sigma) * (m : ℝ) *
                  (wfHistMoment M S e (m + 1) v - wfHistMoment M S e m v) -
                (m : ℝ) * theta2 / 2 * wfHistMoment M S e m v
            have hGc : Continuous G :=
              ((continuous_const.mul ((continuous_wfHistMoment M S e (m - 1)).sub
                (continuous_wfHistMoment M S e m))).add
                (continuous_const.mul ((continuous_wfHistMoment M S e (m + 1)).sub
                  (continuous_wfHistMoment M S e m)))).sub
                (continuous_const.mul (continuous_wfHistMoment M S e m))
            have hshiftc : Continuous (fun z : ℝ => G ((s0 : ℝ) + z)) :=
              hGc.comp (continuous_const.add continuous_id)
            have hG : HasDerivWithinAt
                (fun z => wfHistMoment M S e m s0 + ∫ q in (0 : ℝ)..z, G ((s0 : ℝ) + q))
                (G ((s0 : ℝ) + u)) (Ici u) u :=
              (((hshiftc.integral_hasStrictDerivAt 0 u).hasDerivAt).const_add
                (wfHistMoment M S e m s0)).hasDerivWithinAt
            refine hG.congr_of_mem (fun z hz => ?_) self_mem_Ici
            have hz0 : 0 ≤ z := hu.trans hz
            have hsz : (s0 : ℝ) ≤ (s0 : ℝ) + z := by linarith
            rw [wfHistMoment_integral_eq_initialLaw hM S e hS0 m hsz]
            change wfHistMoment M S e m s0 + (∫ q in (s0 : ℝ)..(s0 : ℝ) + z, G q) =
              wfHistMoment M S e m s0 + ∫ q in (0 : ℝ)..z, G ((s0 : ℝ) + q)
            congr 1
            simpa only [add_zero] using
              (intervalIntegral.integral_comp_add_left G (a := (0 : ℝ)) (b := z) (s0 : ℝ)).symm
          have hderiv (m : ℕ) (u : ℝ) (hu : 0 ≤ u) :
              HasDerivWithinAt (f m)
                ((wfMomentRate m + (m : ℝ) * theta1 / 2) * (f (m - 1) u - f m u) +
                  (-sigma) * (m : ℝ) * (f (m + 1) u - f m u) -
                  (m : ℝ) * theta2 / 2 * f m u) (Ici u) u := by
            convert (hRderiv P hP m u hu).sub (hRderiv Q hQ m u hu) using 1
            dsimp only [f]
            ring
          have heq := wfMomentSystem_eq_zero (-sigma) theta1 theta2
            (neg_nonneg.mpr hsigma) htheta1 htheta2 f hf hzero hbound hderiv
          intro m t ht
          have hz := heq m (t - s0) (sub_nonneg.mpr ht)
          have het : (s0 : ℝ) + (t - s0) = t := by ring
          have hz' : wfHistMoment P S e m t - wfHistMoment Q S e m t = 0 := by
            simpa only [f, het] using hz
          exact sub_eq_zero.mp hz'
        have hrw : ∀ (M : Measure C(ℝ≥0, ℝ)),
            pathMoment M (insert a S) e = wfHistMoment M S e (e a) a := by
          intro M
          simp only [pathMoment, wfHistMoment, Finset.prod_insert haS, Real.toNNReal_coe]
        rw [hrw, hrw]
        exact hall (e a) a (NNReal.coe_le_coe.mpr hs0a)
    exact eq_of_pathMoment_eq hP.2.2.1 hQ.2.2.1 hpath
  have hreflect : ∀ {s theta1 theta2 : ℝ} {mu : Measure ℝ}
      {P : Measure C(ℝ≥0, ℝ)},
      IsWrightFisherSelectionMutationInitialLaw s theta1 theta2 mu P →
      IsWrightFisherSelectionMutationInitialLaw (-s) theta2 theta1
        (mu.map (fun z => 1 - z)) (wfSMReflectLaw P) := by
    intro s theta1 theta2 mu P hP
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
        mu.map (fun z => 1 - z)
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
    · rintro f ⟨p, rfl⟩ a b hab k r hr h
      let q : Polynomial ℝ := p.comp (1 - Polynomial.X)
      let c : C((Fin k → ℝ), (Fin k → ℝ)) :=
        ⟨fun v j => 1 - v j, continuous_pi fun j => continuous_const.sub (continuous_apply j)⟩
      have hm := hP.2.2.2 (fun z => q.eval z) ⟨q, rfl⟩ a b hab k r hr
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
  rcases le_total sigma 0 with hs | hs
  · exact hnonpos hs h1 h2 hP hQ
  · have href : wfSMReflectLaw P = wfSMReflectLaw Q :=
      hnonpos (neg_nonpos.mpr hs) h2 h1 (hreflect hP) (hreflect hQ)
    have htwice := congrArg wfSMReflectLaw href
    simpa only [wfSMReflectLaw_involutive P, wfSMReflectLaw_involutive Q] using htwice

theorem IsWrightFisherSelectionMutationInitialLaw.shift
    {sigma theta1 theta2 : ℝ} {mu : Measure ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationInitialLaw sigma theta1 theta2 mu P)
    (a : ℝ≥0) :
    IsWrightFisherSelectionMutationInitialLaw sigma theta1 theta2
      (P.map (fun w => w a)) (P.map (wfSMShiftPath a)) := by
  have hshift : Continuous (wfSMShiftPath a) :=
    ContinuousMap.continuous_precomp
      ⟨fun u : ℝ≥0 => a + u, continuous_const.add continuous_id⟩
  have : IsProbabilityMeasure P := hP.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Measure.isProbabilityMeasure_map_iff hshift.measurable.aemeasurable
      |>.mpr inferInstance
  · rw [Measure.map_map (continuous_eval_const (0 : ℝ≥0)).measurable hshift.measurable]
    congr 1
    funext w
    simp [wfSMShiftPath]
  · rw [ae_map_iff hshift.measurable.aemeasurable]
    · filter_upwards [hP.2.2.1] with w hw
      exact fun t => hw (a + t)
    · have hc := (isClosed_iInter fun t : ℝ≥0 => (isClosed_Icc (a := (0 : ℝ)) (b := 1)).preimage
        (continuous_eval_const t : Continuous (fun w : C(ℝ≥0, ℝ) => w t))).measurableSet
      convert hc using 1
      ext w
      simp
  · rintro f ⟨p, rfl⟩ s t hst k r hr h
    have hm := hP.2.2.2 (fun z => p.eval z) ⟨p, rfl⟩ (a + s) (a + t)
      (add_le_add le_rfl hst) k (fun j => a + r j)
      (fun j => add_le_add le_rfl (hr j)) h
    let G : ℝ → ℝ := wfSelectionMutationGenerator sigma theta1 theta2 (fun z => p.eval z)
    have hGc : Continuous G := by
      have hp : G = fun z => z * (1 - z) / 2 * p.derivative.derivative.eval z +
          (sigma * z * (1 - z) + (theta1 * (1 - z) - theta2 * z) / 2) *
            p.derivative.eval z :=
        funext fun z => by dsimp [G]; rw [wfSelectionMutationGenerator,
          wfGenerator_eval, Polynomial.deriv]
      rw [hp]
      fun_prop
    have hc : Continuous (fun w : C(ℝ≥0, ℝ) =>
        (p.eval (w t) - p.eval (w s) - ∫ u in (s : ℝ)..t, G (w u.toNNReal)) *
          h (fun j => w (r j))) := by
      apply Continuous.mul
      · apply Continuous.sub
        · exact (p.continuous.comp (continuous_eval_const t)).sub
            (p.continuous.comp (continuous_eval_const s))
        · exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (f := fun w : C(ℝ≥0, ℝ) => fun u : ℝ => G (w u.toNNReal))
            (hGc.comp (continuous_eval.comp
              (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd)))) _ _
      · exact h.continuous.comp (continuous_pi fun j => continuous_eval_const (r j))
    rw [integral_map hshift.measurable.aemeasurable hc.aestronglyMeasurable]
    have hint (w : C(ℝ≥0, ℝ)) :
        (∫ u in (s : ℝ)..t, G ((wfSMShiftPath a w) u.toNNReal)) =
          ∫ u in ((a + s : ℝ≥0) : ℝ)..(a + t : ℝ≥0), G (w u.toNNReal) := by
      calc
        _ = ∫ u in (s : ℝ)..t, G (w (((a : ℝ) + u).toNNReal)) := by
          apply intervalIntegral.integral_congr
          intro u hu
          have hsu : (s : ℝ) ≤ u := by
            have hh := hu.1
            rw [min_eq_left (NNReal.coe_le_coe.mpr hst)] at hh
            exact hh
          have hu0 : 0 ≤ u := s.2.trans hsu
          have heq : a + u.toNNReal = ((a : ℝ) + u).toNNReal := by
            apply NNReal.coe_injective
            rw [NNReal.coe_add, Real.coe_toNNReal _ hu0]
            exact (Real.coe_toNNReal ((a : ℝ) + u) (add_nonneg a.2 hu0)).symm
          change G (w (a + u.toNNReal)) = _
          rw [heq]
        _ = _ := by
          simpa only [NNReal.coe_add] using
            (intervalIntegral.integral_comp_add_left (fun u : ℝ => G (w u.toNNReal))
              (a := (s : ℝ)) (b := (t : ℝ)) (a : ℝ))
    change (∫ w, (p.eval (wfSMShiftPath a w t) - p.eval (wfSMShiftPath a w s) -
      ∫ u in (s : ℝ)..t, G ((wfSMShiftPath a w) u.toNNReal)) *
        h (fun j => wfSMShiftPath a w (r j)) ∂P) = 0
    simp_rw [hint]
    exact hm

theorem wrightFisherSelectionMutation_stationaryPathLaw_exists
    (sigma : ℝ) {theta1 theta2 : ℝ} (h1 : 0 < theta1) (h2 : 0 < theta2) :
    ∃ P : Measure C(ℝ≥0, ℝ),
      IsWrightFisherSelectionMutationInitialLaw sigma theta1 theta2
        (wrightMeasureSel sigma theta1 theta2) P ∧
      (∀ t : ℝ≥0, P.map (fun w => w t) = wrightMeasureSel sigma theta1 theta2) ∧
      ∀ a : ℝ≥0, P.map (wfSMShiftPath a) = P := by
  obtain ⟨P, hprob, hmem, hmart, hmarg⟩ :=
    wrightFisherSelectionMutation_stationaryMarginalLaw_exists sigma h1 h2
  have hP : IsWrightFisherSelectionMutationInitialLaw sigma theta1 theta2
      (wrightMeasureSel sigma theta1 theta2) P := by
    refine ⟨hprob, hmarg 0, hmem, ?_⟩
    rintro f ⟨p, rfl⟩ s t hst k r hr h
    exact hmart p s t hst k r hr h
  refine ⟨P, hP, hmarg, ?_⟩
  intro a
  have hshift := hP.shift a
  rw [hmarg a] at hshift
  exact IsWrightFisherSelectionMutationInitialLaw.unique h1.le h2.le hshift hP

end Rhone.Diffusion
