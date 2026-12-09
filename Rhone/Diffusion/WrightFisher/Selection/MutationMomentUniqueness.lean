/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.Selection.MutationMoments
public import Rhone.Diffusion.WrightFisher.Selection.MutationUniqueness

/-!
# Path-law uniqueness for nonpositive selection -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Polynomial Filter Topology Set Probability
open scoped NNReal BoundedContinuousFunction

theorem IsWrightFisherSelectionMutationDiffusionLaw.unique_of_nonpos_selection
    {sigma theta1 theta2 x : ℝ} (hsigma : sigma ≤ 0)
    (htheta1 : 0 ≤ theta1) (htheta2 : 0 ≤ theta2)
    {P Q : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationDiffusionLaw sigma theta1 theta2 x P)
    (hQ : IsWrightFisherSelectionMutationDiffusionLaw sigma theta1 theta2 x Q) : P = Q := by
  have := hP.isProbabilityMeasure
  have := hQ.isProbabilityMeasure
  have hMbnd : ∀ (M : Measure C(ℝ≥0, ℝ)),
      IsWrightFisherSelectionMutationDiffusionLaw sigma theta1 theta2 x M →
      ∀ (S : Finset ℝ≥0) (e : ℝ≥0 → ℕ) (m : ℕ) (u : ℝ),
        |wfHistMoment M S e m u| ≤ 1 := by
    intro M hM S e m u
    have := hM.isProbabilityMeasure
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
              IsWrightFisherSelectionMutationDiffusionLaw sigma theta1 theta2 x M →
              wfHistMoment M S e m s0 = clampUnit x ^ m := by
            intro M hM
            have := hM.isProbabilityMeasure
            simp only [wfHistMoment, hSe, Finset.prod_empty, mul_one, hs00, NNReal.coe_zero,
              Real.toNNReal_zero]
            rw [integral_congr_ae (g := fun _ => clampUnit x ^ m)
              (hM.start.mono fun w hw => by simp only [hw])]
            simp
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
            (hM : IsWrightFisherSelectionMutationDiffusionLaw sigma theta1 theta2 x M)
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
          have := hM.isProbabilityMeasure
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
          rw [wfHistMoment_integral_eq_selectionMutation hM S e hS0 m hsz]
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
  exact eq_of_pathMoment_eq hP.mem hQ.mem hpath

end Rhone.Diffusion
