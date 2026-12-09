/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/

module

public import Rhone.Diffusion.WrightFisher.Selection.MutationMoments
public import Rhone.Diffusion.Polynomial.SimplexPolynomialMomentUniqueness
public import Rhone.Probability.ContinuousPathMoments
public import Mathlib.Probability.Independence.Conditional
public import Mathlib.Probability.Process.Filtration
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.UniformSpace.CompactConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Deterministic-time Markov property for supplied scalar Wright–Fisher laws -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Filter Topology Set Probability Polynomial
open scoped NNReal ENNReal BoundedContinuousFunction MeasureTheory

theorem wfSelectionMutation_condIndep_stoppedPast_future_eval
    {sigma theta1 theta2 : ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hprob : IsProbabilityMeasure P)
    (hpath : ∀ᵐ w ∂P, ∀ t, w t ∈ Set.Icc (0 : ℝ) 1)
    (hmart : ∀ f ∈ polynomialFunctions, ∀ s t : ℝ≥0, s ≤ t →
      ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s) →
      ∀ h : (Fin k → ℝ) →ᵇ ℝ,
        (∫ w, (f (w t) - f (w s) -
          ∫ u in (s : ℝ)..t,
            wfSelectionMutationGenerator sigma theta1 theta2 f (w u.toNNReal)) *
              h (fun j => w (r j)) ∂P) = 0)
    (s t : ℝ≥0) (hst : s ≤ t) :
    letI : IsProbabilityMeasure P := hprob
    ProbabilityTheory.CondIndepFun
      (MeasurableSpace.comap (fun w : C(ℝ≥0, ℝ) => w s) inferInstance)
      (ContinuousMap.measurable_eval s).comap_le
      (fun w : C(ℝ≥0, ℝ) =>
        (⟨fun u : ℝ≥0 => w (min u s),
          w.continuous.comp (continuous_id.min continuous_const)⟩ : C(ℝ≥0, ℝ)))
      (fun w : C(ℝ≥0, ℝ) => w t)
      P := by
  classical
  let : IsProbabilityMeasure P := hprob
  let E := C(ℝ≥0, ℝ)
  let F := Filtration.natural (fun (u : ℝ≥0) (w : E) => w u)
    (fun u => (ContinuousMap.measurable_eval u).stronglyMeasurable)
  let m : MeasurableSpace E := MeasurableSpace.comap (fun w : E => w s) inferInstance
  let : MeasurableSpace E := ContinuousMap.measurableSpace
  have hFm : F s ≤ (ContinuousMap.measurableSpace : MeasurableSpace E) := F.le s
  have hmm : m ≤ (ContinuousMap.measurableSpace : MeasurableSpace E) :=
    (ContinuousMap.measurable_eval s).comap_le
  have hmF : m ≤ F s := by
    change MeasurableSpace.comap (fun w : E => w s) inferInstance ≤
      ⨆ u ≤ s, MeasurableSpace.comap (fun w : E => w u) inferInstance
    exact le_iSup_of_le s (le_iSup_of_le le_rfl le_rfl)
  have hCEpair (m' : MeasurableSpace E)
      (hm' : m' ≤ (ContinuousMap.measurableSpace : MeasurableSpace E))
      (U V : E → ℝ) (hU : Integrable U P)
      (hUV : Integrable (fun w => U w * V w) P)
      (hV : AEStronglyMeasurable[m'] V P) :
      (∫ w, U w * V w ∂P) = ∫ w, P[U | m'] w * V w ∂P := by
    calc
      _ = ∫ w, P[(fun w => U w * V w) | m'] w ∂P := (integral_condExp hm').symm
      _ = _ := integral_congr_ae
        (condExp_mul_of_aestronglyMeasurable_right hV hUV hU)
  have hCEzeroPair (m' : MeasurableSpace E)
      (hm' : m' ≤ (ContinuousMap.measurableSpace : MeasurableSpace E))
      (U V : E → ℝ) (hU : Integrable U P)
      (hUV : Integrable (fun w => U w * V w) P)
      (hV : AEStronglyMeasurable[m'] V P)
      (hzero : P[U | m'] =ᵐ[P] fun _ => (0 : ℝ)) :
      (∫ w, U w * V w ∂P) = 0 := by
    rw [hCEpair m' hm' U V hU hUV hV]
    have hz : (fun w => P[U | m'] w * V w) =ᵐ[P] fun _ => (0 : ℝ) := by
      filter_upwards [hzero] with w hw
      rw [hw, zero_mul]
    rw [integral_congr_ae hz, integral_zero]
  let R : (E → ℝ) → ℕ → ℝ → ℝ :=
    fun H n u => ∫ w, clampUnit (w u.toNNReal) ^ n * H w ∂P
  have hpow (n : ℕ) (z : ℝ) : |clampUnit z ^ n| ≤ 1 := by
    rw [abs_of_nonneg (pow_nonneg (clampUnit_mem z).1 n)]
    exact pow_le_one₀ (clampUnit_mem z).1 (clampUnit_mem z).2
  have hRi (H : E → ℝ) (hH : AEStronglyMeasurable H P)
      (C : ℝ) (hC : ∀ᵐ w ∂P, ‖H w‖ ≤ C) (n : ℕ) (u : ℝ) :
      Integrable (fun w => clampUnit (w u.toNNReal) ^ n * H w) P := by
    have hc : Continuous (fun w : E => clampUnit (w u.toNNReal) ^ n) :=
      (continuous_clampUnit.comp (continuous_eval_const u.toNNReal)).pow n
    refine Integrable.of_bound (hc.aestronglyMeasurable.mul hH) C ?_
    filter_upwards [hC] with w hw
    change ‖H w‖ ≤ C at hw
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (hpow n _) (by simpa only [Real.norm_eq_abs] using hw)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul C)
  have hRc (H : E → ℝ) (hH : AEStronglyMeasurable H P)
      (C : ℝ) (hC : ∀ᵐ w ∂P, ‖H w‖ ≤ C) (n : ℕ) : Continuous (R H n) := by
    refine continuous_of_dominated (fun u => (hRi H hH C hC n u).aestronglyMeasurable)
      (fun u => ?_) (integrable_const C) (Eventually.of_forall fun w => ?_)
    · filter_upwards [hC] with w hw
      change ‖H w‖ ≤ C at hw
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (hpow n _) (by simpa only [Real.norm_eq_abs] using hw)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul C)
    · exact (((continuous_clampUnit.comp
        (w.continuous.comp continuous_real_toNNReal)).pow n).mul continuous_const)
  let L : (ℕ → ℝ) → ℕ → ℝ := fun z n =>
    (wfMomentRate n + (n : ℝ) * theta1 / 2) * (z (n - 1) - z n) +
      (-sigma) * (n : ℝ) * (z (n + 1) - z n) - (n : ℝ) * theta2 / 2 * z n
  let g : ℕ → ℝ → ℝ := fun n z =>
    (wfMomentRate n + (n : ℝ) * theta1 / 2) * (z ^ (n - 1) - z ^ n) +
      (-sigma) * (n : ℝ) * (z ^ (n + 1) - z ^ n) - (n : ℝ) * theta2 / 2 * z ^ n
  have hgc (n : ℕ) : Continuous (g n) := by dsimp [g]; fun_prop
  have hgb (n : ℕ) : ∃ C : ℝ, ∀ z, ‖g n (clampUnit z)‖ ≤ C := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((hgc n).continuousOn (s := Icc (0 : ℝ) 1))
    exact ⟨C, fun z => hC _ (clampUnit_mem z)⟩
  let BProp : Prop := ∀ (D : E → ℝ), Integrable D P →
    (∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s) →
      ∀ h : (Fin k → ℝ) →ᵇ ℝ, (∫ w, D w * h (fun j => w (r j)) ∂P) = 0) →
    P[D | F s] =ᵐ[P] fun _ => (0 : ℝ)
  have hDynkin : BProp → ∀ (H : E → ℝ), AEStronglyMeasurable[F s] H P →
      ∀ (C : ℝ), (∀ᵐ w ∂P, ‖H w‖ ≤ C) →
      ∀ (n : ℕ) (T : ℝ≥0), s ≤ T →
        R H n T = R H n s + ∫ u in (s : ℝ)..T, L (fun j => R H j u) n := by
    intro hB H hH C hC n T hsT
    have hHa := AEStronglyMeasurable.mono hFm hH
    obtain ⟨K, hK⟩ := hgb n
    have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
    have hFc : Continuous (fun z : E × ℝ => g n (clampUnit (z.1 z.2.toNNReal))) :=
      (hgc n).comp (continuous_clampUnit.comp (continuous_eval.comp
        (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd))))
    have hIc : Continuous (fun w : E => ∫ u in (s : ℝ)..T,
        g n (clampUnit (w u.toNNReal))) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hFc _ _
    let D : E → ℝ := fun w => clampUnit (w T) ^ n - clampUnit (w s) ^ n -
      ∫ u in (s : ℝ)..T, g n (clampUnit (w u.toNNReal))
    have hDi : Integrable D P := by
      have hDc : Continuous D :=
        (((continuous_clampUnit.comp (continuous_eval_const T)).pow n).sub
          ((continuous_clampUnit.comp (continuous_eval_const s)).pow n)).sub hIc
      refine Integrable.of_bound (C := 2 + K * |(T : ℝ) - s|)
        hDc.aestronglyMeasurable (Eventually.of_forall fun w => ?_)
      dsimp only [D]
      calc
        _ ≤ ‖clampUnit (w T) ^ n - clampUnit (w s) ^ n‖ +
            ‖∫ u in (s : ℝ)..T, g n (clampUnit (w u.toNNReal))‖ := norm_sub_le _ _
        _ ≤ 2 + K * |(T : ℝ) - s| := add_le_add
          ((norm_sub_le _ _).trans (by
            simpa only [Real.norm_eq_abs, one_add_one_eq_two] using
              add_le_add (hpow n (w T)) (hpow n (w s))))
          (intervalIntegral.norm_integral_le_of_norm_le_const fun u _ => hK _)
    have hDz : P[D | F s] =ᵐ[P] fun _ => (0 : ℝ) := by
      apply hB D hDi
      intro k r hr h
      have hm := hmart _ ⟨X ^ n, rfl⟩ s T hsT k r hr h
      refine (integral_congr_ae ?_).trans hm
      filter_upwards [hpath] with w hw
      have he : ∀ u : ℝ≥0, clampUnit (w u) = w u :=
        fun u => clampUnit_of_mem (hw u)
      have hei : (∫ u in (s : ℝ)..T, g n (clampUnit (w u.toNNReal))) =
          ∫ u in (s : ℝ)..T, wfSelectionMutationGenerator sigma theta1 theta2
            (fun z => (X ^ n : ℝ[X]).eval z) (w u.toNNReal) := by
        refine intervalIntegral.integral_congr fun u _ => ?_
        simp only [g, he, wfSelectionMutationGenerator_monomial]
      dsimp only [D]
      rw [hei]
      simp only [he, eval_pow, eval_X]
    have hDH : Integrable (fun w => D w * H w) P := hDi.mul_bdd hHa hC
    have hz := hCEzeroPair (F s) hFm D H hDi hDH hH hDz
    have hIi : Integrable (fun w => (∫ u in (s : ℝ)..T,
        g n (clampUnit (w u.toNNReal))) * H w) P := by
      refine Integrable.of_bound (C := K * |(T : ℝ) - s| * C)
        (hIc.aestronglyMeasurable.mul hHa) ?_
      filter_upwards [hC] with w hw
      change ‖H w‖ ≤ C at hw
      rw [norm_mul]
      exact mul_le_mul
        (intervalIntegral.norm_integral_le_of_norm_le_const fun u _ => hK _)
        hw (norm_nonneg _) (mul_nonneg hK0 (abs_nonneg _))
    have hex : (fun w => D w * H w) = fun w =>
        clampUnit (w T) ^ n * H w - clampUnit (w s) ^ n * H w -
          (∫ u in (s : ℝ)..T, g n (clampUnit (w u.toNNReal))) * H w := by
      funext w; dsimp only [D]; ring
    have hiT := hRi H hHa C hC n T
    have his := hRi H hHa C hC n s
    simp only [Real.toNNReal_coe] at hiT his
    rw [hex] at hz
    rw [integral_sub
        (f := fun w => clampUnit (w T) ^ n * H w - clampUnit (w s) ^ n * H w)
        (g := fun w => (∫ u in (s : ℝ)..T, g n (clampUnit (w u.toNNReal))) * H w)
        (hiT.sub his) hIi,
      integral_sub (f := fun w => clampUnit (w T) ^ n * H w)
        (g := fun w => clampUnit (w s) ^ n * H w) hiT his] at hz
    have hswap : (∫ w, (∫ u in (s : ℝ)..T,
        g n (clampUnit (w u.toNNReal))) * H w ∂P) =
        ∫ u in (s : ℝ)..T, ∫ w, g n (clampUnit (w u.toNNReal)) * H w ∂P := by
      simp_rw [← intervalIntegral.integral_mul_const,
        intervalIntegral.integral_of_le (show (s : ℝ) ≤ T from hsT)]
      apply integral_integral_swap
      refine Integrable.of_bound (C := K * C)
        (hFc.aestronglyMeasurable.mul
          (hHa.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)) ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hC] with z hz
      change ‖g n (clampUnit (z.1 z.2.toNNReal)) * H z.1‖ ≤ K * C
      rw [norm_mul]
      exact mul_le_mul (hK _) hz (norm_nonneg _) hK0
    have hL (u : ℝ) : (∫ w, g n (clampUnit (w u.toNNReal)) * H w ∂P) =
        L (fun j => R H j u) n := by
      let U : ℕ → E → ℝ := fun j w => clampUnit (w u.toNNReal) ^ j * H w
      have hUi (j : ℕ) : Integrable (U j) P := hRi H hHa C hC j u
      have he : (fun w => g n (clampUnit (w u.toNNReal)) * H w) = fun w =>
          (wfMomentRate n + (n : ℝ) * theta1 / 2) * (U (n - 1) w - U n w) +
            (-sigma) * (n : ℝ) * (U (n + 1) w - U n w) -
              (n : ℝ) * theta2 / 2 * U n w := by
        funext w; dsimp [g, U]; ring
      have hAi : Integrable (fun w =>
          (wfMomentRate n + (n : ℝ) * theta1 / 2) * (U (n - 1) w - U n w)) P :=
        ((hUi (n - 1)).sub (hUi n)).const_mul _
      have hBi : Integrable (fun w =>
          (-sigma) * (n : ℝ) * (U (n + 1) w - U n w)) P :=
        ((hUi (n + 1)).sub (hUi n)).const_mul _
      have hCi : Integrable (fun w => (n : ℝ) * theta2 / 2 * U n w) P :=
        (hUi n).const_mul _
      rw [he, integral_sub
        (f := fun w => (wfMomentRate n + (n : ℝ) * theta1 / 2) *
          (U (n - 1) w - U n w) + (-sigma) * (n : ℝ) * (U (n + 1) w - U n w))
        (g := fun w => (n : ℝ) * theta2 / 2 * U n w) (hAi.add hBi) hCi,
        integral_add
          (f := fun w => (wfMomentRate n + (n : ℝ) * theta1 / 2) *
            (U (n - 1) w - U n w))
          (g := fun w => (-sigma) * (n : ℝ) * (U (n + 1) w - U n w)) hAi hBi]
      simp only [integral_const_mul, integral_sub (hUi (n - 1)) (hUi n),
        integral_sub (hUi (n + 1)) (hUi n)]
      rfl
    rw [hswap] at hz
    simp_rw [hL] at hz
    change R H n T = R H n s + ∫ u in (s : ℝ)..T, L (fun j => R H j u) n
    simpa only [R, Real.toNNReal_coe] using (show
      (∫ w, clampUnit (w T) ^ n * H w ∂P) =
        (∫ w, clampUnit (w s) ^ n * H w ∂P) +
          ∫ u in (s : ℝ)..T, L (fun j => R H j u) n from by linarith)
  have hD : BProp → ∀ (H : E → ℝ), AEStronglyMeasurable[F s] H P →
      ∀ (C : ℝ), (∀ᵐ w ∂P, ‖H w‖ ≤ C) → ∀ (n : ℕ) (u : ℝ), 0 < u →
        HasDerivAt (fun z => R H n ((s : ℝ) + z))
          (L (fun j => R H j ((s : ℝ) + u)) n) u := by
    intro hB H hH C hC n u hu
    have hHa := AEStronglyMeasurable.mono hFm hH
    let G : ℝ → ℝ := fun v => L (fun j => R H j v) n
    have hGc : Continuous G := by
      dsimp only [G, L]
      exact ((continuous_const.mul ((hRc H hHa C hC (n - 1)).sub
        (hRc H hHa C hC n))).add
        (continuous_const.mul ((hRc H hHa C hC (n + 1)).sub
          (hRc H hHa C hC n)))).sub (continuous_const.mul (hRc H hHa C hC n))
    have hshift : Continuous (fun z : ℝ => G ((s : ℝ) + z)) :=
      hGc.comp (continuous_const.add continuous_id)
    have hd := ((hshift.integral_hasStrictDerivAt 0 u).hasDerivAt).const_add (R H n s)
    have he : (fun z => R H n s + ∫ v in (0 : ℝ)..z, G ((s : ℝ) + v)) =ᶠ[𝓝 u]
        (fun z => R H n ((s : ℝ) + z)) := by
      filter_upwards [eventually_gt_nhds hu] with z hz
      have hsz : (s : ℝ) ≤ (s : ℝ) + z := by linarith
      have ht0 : 0 ≤ (s : ℝ) + z := le_trans s.2 hsz
      let v : ℝ≥0 := ((s : ℝ) + z).toNNReal
      have hv : (v : ℝ) = (s : ℝ) + z := Real.coe_toNNReal _ ht0
      have hsv : s ≤ v := by rw [← NNReal.coe_le_coe, hv]; exact hsz
      have heq := hDynkin hB H hH C hC n v hsv
      rw [hv] at heq
      rw [heq]
      congr 1
      simpa only [G, add_zero] using
        intervalIntegral.integral_comp_add_left (fun v => L (fun j => R H j v) n)
          (a := (0 : ℝ)) (b := z) (s : ℝ)
    exact hd.congr_of_eventuallyEq he.symm
  have hFactor : ∀ (P : Measure C(ℝ≥0, ℝ)) [IsProbabilityMeasure P] (s t : ℝ≥0),
      let F := Filtration.natural (fun (u : ℝ≥0) (w : C(ℝ≥0, ℝ)) => w u)
        (fun u => (ContinuousMap.measurable_eval u).stronglyMeasurable)
      (∀ (f : ℝ → ℝ), Measurable f → ∀ B : ℝ, (∀ z, |f z| ≤ B) →
        P[(fun w => f (w t)) | F s] =ᵐ[P]
          P[(fun w => f (w t)) |
            MeasurableSpace.comap (fun w : C(ℝ≥0, ℝ) => w s) inferInstance]) →
      ProbabilityTheory.CondIndepFun
        (MeasurableSpace.comap (fun w : C(ℝ≥0, ℝ) => w s) inferInstance)
        (ContinuousMap.measurable_eval s).comap_le
        (fun w : C(ℝ≥0, ℝ) =>
          (⟨fun u : ℝ≥0 => w (min u s),
            w.continuous.comp (continuous_id.min continuous_const)⟩ : C(ℝ≥0, ℝ)))
        (fun w : C(ℝ≥0, ℝ) => w t) P := by
    intro P _ s t F hCE
    classical
    let E := C(ℝ≥0, ℝ)
    let m : MeasurableSpace E :=
      MeasurableSpace.comap (fun w : E => w s) inferInstance
    let : MeasurableSpace E := ContinuousMap.measurableSpace
    let past : E → E := fun w =>
      ⟨fun u : ℝ≥0 => w (min u s),
        w.continuous.comp (continuous_id.min continuous_const)⟩
    have hFs : F s ≤ (ContinuousMap.measurableSpace : MeasurableSpace E) := (F.le s)
    have heval (r : ℝ≥0) (hrs : r ≤ s) :
        @Measurable E ℝ (F s) _ (fun w => w r) := by
      apply measurable_iff_comap_le.mpr
      exact le_iSup_of_le r (le_iSup_of_le hrs le_rfl)
    have hmFs : m ≤ F s := by
      exact (heval s le_rfl).comap_le
    have hm : m ≤ (ContinuousMap.measurableSpace : MeasurableSpace E) :=
      (ContinuousMap.measurable_eval s).comap_le
    have hpast : @Measurable E E (F s)
        ContinuousMap.measurableSpace past := by
      apply measurable_iff_comap_le.mpr
      conv_lhs =>
        rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval, MeasurableSpace.comap_iSup]
      apply iSup_le
      intro u
      simpa only [MeasurableSpace.comap_comp, Function.comp_def, past,
        ContinuousMap.coe_mk] using
        (heval (min u s) (min_le_right u s)).comap_le
    have hpast0 : Measurable past := hpast.mono hFs le_rfl
    apply (ProbabilityTheory.condIndepFun_iff_condExp_inter_preimage_eq_mul
      (hm' := hm) hpast0 (ContinuousMap.measurable_eval t)).mpr
    intro A B hA hB
    let a : E → ℝ := (past ⁻¹' A).indicator (fun _ => 1)
    let b : E → ℝ := (fun w : E => w t) ⁻¹' B |>.indicator (fun _ => 1)
    have ha : StronglyMeasurable[F s] a :=
      stronglyMeasurable_const.indicator (hpast hA)
    have ha0 : StronglyMeasurable a := ha.mono hFs
    have hb0 : StronglyMeasurable b :=
      stronglyMeasurable_const.indicator ((ContinuousMap.measurable_eval t) hB)
    have habound (w : E) : ‖a w‖ ≤ 1 := by
      dsimp only [a, Set.indicator]
      split_ifs <;> norm_num
    have hbbound (w : E) : ‖b w‖ ≤ 1 := by
      dsimp only [b, Set.indicator]
      split_ifs <;> norm_num
    have hai : Integrable a P := Integrable.of_bound ha0.aestronglyMeasurable 1
      (Eventually.of_forall habound)
    have hbi : Integrable b P := Integrable.of_bound hb0.aestronglyMeasurable 1
      (Eventually.of_forall hbbound)
    have habi : Integrable (a * b) P :=
      hbi.bdd_mul ha0.aestronglyMeasurable (Eventually.of_forall habound)
    have hbCE : P[b | F s] =ᵐ[P] P[b | m] := by
      exact hCE (B.indicator fun _ => 1)
        (measurable_const.indicator hB) 1 (fun z => by
          dsimp only [Set.indicator]
          split_ifs <;> norm_num)
    have hprod : P[a * b | F s] =ᵐ[P] a * P[b | m] := by
      refine (condExp_mul_of_stronglyMeasurable_left ha habi hbi).trans ?_
      filter_upwards [hbCE] with w hw
      exact congrArg (a w * ·) hw
    have hbm : StronglyMeasurable[m] (P[b | m]) := stronglyMeasurable_condExp
    have hprodmi : Integrable (a * P[b | m]) P :=
      integrable_condExp.bdd_mul ha0.aestronglyMeasurable
        (Eventually.of_forall habound)
    have hresult : P[a * b | m] =ᵐ[P] P[a | m] * P[b | m] := by
      refine (condExp_condExp_of_le hmFs hFs (f := a * b)).symm.trans ?_
      refine (condExp_congr_ae hprod).trans ?_
      exact condExp_mul_of_stronglyMeasurable_right hbm hprodmi hai
    have heq : (past ⁻¹' A ∩ (fun w : E => w t) ⁻¹' B).indicator
        (fun _ => (1 : ℝ)) = a * b := by
      funext w
      simp only [a, b, Pi.mul_apply, Set.indicator_apply]
      split_ifs <;> simp_all
    change P[(past ⁻¹' A ∩ (fun w : E => w t) ⁻¹' B).indicator
        (fun _ => (1 : ℝ)) | m] =ᵐ[P] fun w => P[a | m] w * P[b | m] w
    rw [heq]
    exact hresult
  have hCEall :
      (∀ (H : E → ℝ), AEStronglyMeasurable[F s] H P →
        ∀ C : ℝ, (∀ᵐ w ∂P, ‖H w‖ ≤ C) → (∀ n, R H n s = 0) →
        ∀ (f : ℝ → ℝ), Measurable f → ∀ B : ℝ, (∀ z, |f z| ≤ B) →
          (∫ w, H w * f (w t) ∂P) = 0) →
      ∀ (f : ℝ → ℝ), Measurable f → ∀ B : ℝ, (∀ z, |f z| ≤ B) →
        P[(fun w => f (w t)) | F s] =ᵐ[P] P[(fun w => f (w t)) | m] := by
    intro hTest f hf B hB
    let U : E → ℝ := fun w => f (w t)
    have hUi : Integrable U P := Integrable.of_bound
      (hf.comp (ContinuousMap.measurable_eval t)).aestronglyMeasurable B
      (Eventually.of_forall fun w => by simpa only [Real.norm_eq_abs] using hB (w t))
    let K : E → ℝ := P[U | m]
    have hKi : Integrable K P := integrable_condExp
    have hKm : StronglyMeasurable[m] K := stronglyMeasurable_condExp
    have hKF : AEStronglyMeasurable[F s] K P :=
      (hKm.mono hmF).aestronglyMeasurable
    apply (ae_eq_condExp_of_forall_setIntegral_eq hFm hUi
      (fun A _ _ => hKi.integrableOn) ?_ hKF).symm
    intro A hA _
    let H : E → ℝ := A.indicator (fun _ => 1)
    have hHF : StronglyMeasurable[F s] H := stronglyMeasurable_const.indicator hA
    have hH0 : StronglyMeasurable H := hHF.mono hFm
    have hHb (w : E) : ‖H w‖ ≤ 1 := by
      dsimp only [H, Set.indicator]
      split_ifs <;> norm_num
    have hHi : Integrable H P := Integrable.of_bound hH0.aestronglyMeasurable 1
      (Eventually.of_forall hHb)
    let J : E → ℝ := P[H | m]
    have hJm : StronglyMeasurable[m] J := stronglyMeasurable_condExp
    have hJF : AEStronglyMeasurable[F s] J P :=
      (hJm.mono hmF).aestronglyMeasurable
    have hJb : ∀ᵐ w ∂P, ‖J w‖ ≤ 1 := by
      simpa only [Real.norm_eq_abs] using
        (ae_bdd_abs_condExp_of_ae_bdd_abs (m := m)
          (Eventually.of_forall fun w => by simpa only [Real.norm_eq_abs] using hHb w))
    let V : E → ℝ := fun w => H w - J w
    have hVF : AEStronglyMeasurable[F s] V P := hHF.aestronglyMeasurable.sub hJF
    have hV0 : AEStronglyMeasurable V P := AEStronglyMeasurable.mono hFm hVF
    have hVi : Integrable V P := hHi.sub integrable_condExp
    have hVb : ∀ᵐ w ∂P, ‖V w‖ ≤ 2 := by
      filter_upwards [hJb] with w hw
      exact (norm_sub_le _ _).trans (by linarith [hHb w])
    have hVm : P[V | m] =ᵐ[P] fun _ => (0 : ℝ) := by
      have hc := condExp_sub hHi (show Integrable J P from integrable_condExp) m
      have hj : P[J | m] = J :=
        condExp_of_stronglyMeasurable hmm hJm integrable_condExp
      filter_upwards [hc] with w hw
      change P[V | m] w = P[H | m] w - P[J | m] w at hw
      rw [hw, hj]
      exact sub_self _
    have hbase (n : ℕ) : R V n s = 0 := by
      have hev : @Measurable E ℝ m _ (fun w => w s) :=
        measurable_iff_comap_le.mpr le_rfl
      have hpowm : AEStronglyMeasurable[m] (fun w => clampUnit (w s) ^ n) P :=
        (((continuous_clampUnit.measurable.comp hev).pow_const n).stronglyMeasurable)
          |>.aestronglyMeasurable
      have hpVi : Integrable (fun w => V w * clampUnit (w s) ^ n) P := by
        simpa only [mul_comm, Real.toNNReal_coe] using hRi V hV0 2 hVb n s
      have hz := hCEzeroPair m hmm V (fun w => clampUnit (w s) ^ n)
        hVi hpVi hpowm hVm
      simpa only [R, Real.toNNReal_coe, mul_comm] using hz
    have hz := hTest V hVF 2 hVb hbase f hf B hB
    have hUJ : Integrable (fun w => U w * J w) P :=
      hUi.mul_bdd (hJm.mono hmm).aestronglyMeasurable hJb
    have hUH : Integrable (fun w => U w * H w) P :=
      hUi.mul_bdd hH0.aestronglyMeasurable (Eventually.of_forall hHb)
    have hKH : Integrable (fun w => K w * H w) P :=
      hKi.mul_bdd hH0.aestronglyMeasurable (Eventually.of_forall hHb)
    have hJH : (∫ w, U w * H w ∂P) = ∫ w, U w * J w ∂P := by
      have he : (fun w => V w * f (w t)) =
          fun w => U w * H w - U w * J w := by
        funext w; dsimp only [V, U]; ring
      rw [he, integral_sub hUH hUJ] at hz
      exact sub_eq_zero.mp hz
    have hUKJ := hCEpair m hmm U J hUi hUJ hJm.aestronglyMeasurable
    have hHK : (∫ w, H w * K w ∂P) = ∫ w, J w * K w ∂P := by
      exact hCEpair m hmm H K hHi (by simpa only [mul_comm] using hKH)
        hKm.aestronglyMeasurable
    have heq : (∫ w, K w * H w ∂P) = ∫ w, U w * H w ∂P := by
      calc
        _ = ∫ w, H w * K w ∂P := by simp only [mul_comm]
        _ = ∫ w, J w * K w ∂P := hHK
        _ = ∫ w, K w * J w ∂P := by simp only [mul_comm]
        _ = ∫ w, U w * J w ∂P := hUKJ.symm
        _ = ∫ w, U w * H w ∂P := hJH.symm
    have heK : (fun w => K w * H w) = A.indicator K := by
      funext w; dsimp only [H, Set.indicator]; split_ifs <;> simp
    have heU : (fun w => U w * H w) = A.indicator U := by
      funext w; dsimp only [H, Set.indicator]; split_ifs <;> simp
    rw [heK, heU, integral_indicator (hFm A hA), integral_indicator (hFm A hA)] at heq
    exact heq
  have hWeighted (D : E → ℝ) (hD : Integrable D P) :
      ∀ (T : E → E), Measurable T →
      (∀ᵐ w ∂P, ∀ u, T w u ∈ Icc (0 : ℝ) 1) →
      (∀ (I : Finset ℝ≥0) (e : ℝ≥0 → ℕ),
        (∫ w, D w * ∏ u ∈ I, clampUnit (T w u) ^ e u ∂P) = 0) →
      ∀ (g : E → ℝ), Measurable g → ∀ C : ℝ, (∀ w, |g w| ≤ C) →
        (∫ w, D w * g (T w) ∂P) = 0 := by
    let fp : E → ℝ := fun w => max (D w) 0
    let fn : E → ℝ := fun w => max (-D w) 0
    have hp : Integrable fp P := hD.pos_part
    have hn : Integrable fn P := hD.neg_part
    have hp0 (w : E) : 0 ≤ fp w := le_max_right _ _
    have hn0 (w : E) : 0 ≤ fn w := le_max_right _ _
    have hsplit (w : E) : fp w - fn w = D w := by
      by_cases h : 0 ≤ D w
      · simp [fp, fn, max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
      · have h' : D w ≤ 0 := (lt_of_not_ge h).le
        simp [fp, fn, max_eq_right h', max_eq_left (neg_nonneg.mpr h')]
    let μp := P.withDensity (fun w => ENNReal.ofReal (fp w))
    let μn := P.withDensity (fun w => ENNReal.ofReal (fn w))
    have : IsFiniteMeasure μp := isFiniteMeasure_withDensity
      ((lintegral_ofReal_ne_top_iff_integrable hp.aestronglyMeasurable
        (ae_of_all _ hp0)).2 hp)
    have : IsFiniteMeasure μn := isFiniteMeasure_withDensity
      ((lintegral_ofReal_ne_top_iff_integrable hn.aestronglyMeasurable
        (ae_of_all _ hn0)).2 hn)
    have hdp (g : E → ℝ) : (∫ w, g w ∂μp) = ∫ w, fp w * g w ∂P := by
      rw [integral_withDensity_eq_integral_toReal_smul₀
        hp.aestronglyMeasurable.aemeasurable.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      simp only [smul_eq_mul, ENNReal.toReal_ofReal (hp0 _)]
      rfl
    have hdn (g : E → ℝ) : (∫ w, g w ∂μn) = ∫ w, fn w * g w ∂P := by
      rw [integral_withDensity_eq_integral_toReal_smul₀
        hn.aestronglyMeasurable.aemeasurable.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      simp only [smul_eq_mul, ENNReal.toReal_ofReal (hn0 _)]
      rfl
    let c : ℝ →ᵇ ℝ := (BoundedContinuousFunction.mkOfCompact
      ⟨fun y : Icc (0 : ℝ) 1 => (y : ℝ), continuous_subtype_val⟩).compContinuous
        ⟨Set.projIcc (0 : ℝ) 1 zero_le_one, continuous_projIcc⟩
    have hc (y : ℝ) : c y = Rhone.Probability.clampUnit y := rfl
    have hsupport : MeasurableSet {w : E | ∀ u, w u ∈ Icc (0 : ℝ) 1} := by
      have hclosed : IsClosed (⋂ u : ℝ≥0, {w : E | w u ∈ Icc (0 : ℝ) 1}) :=
        isClosed_iInter fun u => isClosed_Icc.preimage (continuous_eval_const u)
      simpa only [ofPred_forall] using hclosed.measurableSet
    have hweighted (T : E → E) (hT : Measurable T)
        (hTmem : ∀ᵐ w ∂P, ∀ u, T w u ∈ Icc (0 : ℝ) 1)
        (hmom : ∀ (I : Finset ℝ≥0) (e : ℝ≥0 → ℕ),
          (∫ w, D w * ∏ u ∈ I, Rhone.Probability.clampUnit (T w u) ^ e u ∂P) = 0) :
        ∀ (g : E → ℝ), Measurable g → ∀ C : ℝ, (∀ w, |g w| ≤ C) →
          (∫ w, D w * g (T w) ∂P) = 0 := by
      have hpmem : ∀ᵐ w ∂μp.map T, ∀ u, w u ∈ Icc (0 : ℝ) 1 :=
        (ae_map_iff hT.aemeasurable hsupport).2
          ((withDensity_absolutelyContinuous P _).ae_le hTmem)
      have hnmem : ∀ᵐ w ∂μn.map T, ∀ u, w u ∈ Icc (0 : ℝ) 1 :=
        (ae_map_iff hT.aemeasurable hsupport).2
          ((withDensity_absolutelyContinuous P _).ae_le hTmem)
      have heq : μp.map T = μn.map T := by
        apply Rhone.Probability.eq_of_pathMoment_eq hpmem hnmem
        intro I e
        let B : E →ᵇ ℝ := ∏ u ∈ I,
          (c.compContinuous ⟨fun w : E => w u, continuous_eval_const u⟩) ^ e u
        have hB (w : E) : B w = ∏ u ∈ I, Rhone.Probability.clampUnit (w u) ^ e u := by
          simp [B, hc, BoundedContinuousFunction.prod_apply]
        have hBm : Measurable (fun w => B (T w)) := B.continuous.measurable.comp hT
        have hBb : ∀ᵐ w ∂P, ‖B (T w)‖ ≤ ‖B‖ := ae_of_all _ fun w => B.norm_coe_le_norm _
        have hpi := hp.mul_bdd hBm.aestronglyMeasurable hBb
        have hni := hn.mul_bdd hBm.aestronglyMeasurable hBb
        have hzero : (∫ w, D w * B (T w) ∂P) = 0 := by
          simpa only [hB] using hmom I e
        have hdiff : (∫ w, fp w * B (T w) ∂P) - ∫ w, fn w * B (T w) ∂P = 0 := by
          rw [← integral_sub hpi hni]
          calc
            _ = ∫ w, D w * B (T w) ∂P := integral_congr_ae (ae_of_all _ fun w => by
              change fp w * B (T w) - fn w * B (T w) = D w * B (T w)
              rw [← hsplit w]
              ring)
            _ = 0 := hzero
        change (∫ w, (∏ u ∈ I, Rhone.Probability.clampUnit (w u) ^ e u) ∂μp.map T) =
          ∫ w, (∏ u ∈ I, Rhone.Probability.clampUnit (w u) ^ e u) ∂μn.map T
        simp_rw [← hB]
        rw [integral_map hT.aemeasurable B.continuous.aestronglyMeasurable,
          integral_map hT.aemeasurable B.continuous.aestronglyMeasurable, hdp, hdn]
        exact sub_eq_zero.mp hdiff
      intro g hg C hC
      have hgm : Measurable (fun w => g (T w)) := hg.comp hT
      have hgb : ∀ᵐ w ∂P, ‖g (T w)‖ ≤ C := ae_of_all _ fun w => hC _
      have hpi := hp.mul_bdd hgm.aestronglyMeasurable hgb
      have hni := hn.mul_bdd hgm.aestronglyMeasurable hgb
      have hsame : (∫ w, fp w * g (T w) ∂P) = ∫ w, fn w * g (T w) ∂P := by
        rw [← hdp, ← hdn, ← integral_map hT.aemeasurable hg.aestronglyMeasurable,
          ← integral_map hT.aemeasurable hg.aestronglyMeasurable, heq]
      calc
        _ = ∫ w, fp w * g (T w) - fn w * g (T w) ∂P :=
          integral_congr_ae (ae_of_all _ fun w => by rw [← hsplit w]; ring)
        _ = (∫ w, fp w * g (T w) ∂P) - ∫ w, fn w * g (T w) ∂P := integral_sub hpi hni
        _ = 0 := sub_eq_zero.mpr hsame
    exact hweighted
  have hB : BProp := by
    intro D hD hCyl
    have hmem := hpath
    let c : ℝ →ᵇ ℝ := (BoundedContinuousFunction.mkOfCompact
      ⟨fun y : Icc (0 : ℝ) 1 => (y : ℝ), continuous_subtype_val⟩).compContinuous
        ⟨Set.projIcc (0 : ℝ) 1 zero_le_one, continuous_projIcc⟩
    have hc (y : ℝ) : c y = Rhone.Probability.clampUnit y := rfl
    have hweighted := hWeighted D hD
    let T : E → E := fun w =>
      ⟨fun u => w (min u s), w.continuous.comp (continuous_id.min continuous_const)⟩
    have hTc : Continuous T := ContinuousMap.continuous_precomp
      ⟨fun u : ℝ≥0 => min u s, continuous_id.min continuous_const⟩
    have hTm : Measurable T := hTc.measurable
    have hTmem : ∀ᵐ w ∂P, ∀ u, T w u ∈ Icc (0 : ℝ) 1 :=
      hmem.mono fun w hw u => hw (min u s)
    have hmom : ∀ (I : Finset ℝ≥0) (e : ℝ≥0 → ℕ),
        (∫ w, D w * ∏ u ∈ I, Rhone.Probability.clampUnit (T w u) ^ e u ∂P) = 0 := by
      intro I e
      let k := Fintype.card I
      let eqv : Fin k ≃ I := (Fintype.equivFin I).symm
      let r : Fin k → ℝ≥0 := fun j => min (eqv j : ℝ≥0) s
      let H : (Fin k → ℝ) →ᵇ ℝ := ∏ j : Fin k,
        (c.compContinuous ⟨fun z => z j, continuous_apply j⟩) ^ e (eqv j)
      have he (w : E) : H (fun j => w (r j)) =
          ∏ u ∈ I, Rhone.Probability.clampUnit (T w u) ^ e u := by
        simp only [H, BoundedContinuousFunction.prod_apply, BoundedContinuousFunction.pow_apply,
          BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk, hc]
        rw [← Finset.prod_coe_sort I]
        exact Fintype.prod_equiv eqv _ _ (fun _ => rfl)
      have hh := hCyl k r (fun j => min_le_right _ _) H
      simpa only [he] using hh
    let F := Filtration.natural
      (fun (u : ℝ≥0) (w : E) => w u)
      (fun u => (ContinuousMap.measurable_eval u).stronglyMeasurable)
    have hFs : F s = MeasurableSpace.comap T inferInstance := by
      change (⨆ u ≤ s, MeasurableSpace.comap (fun w : E => w u) inferInstance) = _
      rw [Rhone.Probability.measurableSpace_eq_comap_coeFn, MeasurableSpace.comap_comp,
        MeasurableSpace.pi, MeasurableSpace.comap_iSup]
      simp only [MeasurableSpace.comap_comp]
      change (⨆ u ≤ s, MeasurableSpace.comap (fun w : E => w u) inferInstance) =
        ⨆ u : ℝ≥0, MeasurableSpace.comap (fun w : E => w (min u s)) inferInstance
      apply le_antisymm
      · refine iSup₂_le fun u hu => ?_
        exact le_iSup_of_le u (by simpa only [min_eq_left hu] using le_rfl)
      · refine iSup_le fun u => ?_
        exact le_iSup₂_of_le (min u s) (min_le_right _ _) le_rfl
    have hzero (A : Set E) (hA : MeasurableSet[F s] A) : ∫ w in A, D w ∂P = 0 := by
      have hAm : MeasurableSet A := F.le s A hA
      rw [hFs] at hA
      obtain ⟨U, hU, hUA⟩ := hA
      have hh := hweighted T hTm hTmem hmom
        (U.indicator fun _ => (1 : ℝ)) (measurable_const.indicator hU) 1 (fun w => by
          by_cases hw : w ∈ U <;> simp [hw])
      calc
        _ = ∫ w, D w * U.indicator (fun _ => (1 : ℝ)) (T w) ∂P := by
          rw [← integral_indicator hAm]
          apply integral_congr_ae
          exact ae_of_all _ fun w => by
            by_cases hw : T w ∈ U
            · have hwA : w ∈ A := hUA ▸ hw
              simp [hw, hwA]
            · have hwA : w ∉ A := by simpa only [← hUA, mem_preimage] using hw
              simp [hw, hwA]
        _ = 0 := hh
    exact (ae_eq_condExp_of_forall_setIntegral_eq (F.le s) hD
      (fun A _ _ => integrableOn_zero) (fun A hA _ => by
        simpa only [integral_zero] using (hzero A hA).symm)
      aestronglyMeasurable_const).symm
  have hFuture :
      (∀ (H : E → ℝ), AEStronglyMeasurable[F s] H P →
        ∀ C : ℝ, (∀ᵐ w ∂P, ‖H w‖ ≤ C) → (∀ n, R H n s = 0) →
          ∀ n, R H n t = 0) →
      ∀ (H : E → ℝ), AEStronglyMeasurable[F s] H P →
        ∀ C : ℝ, (∀ᵐ w ∂P, ‖H w‖ ≤ C) → (∀ n, R H n s = 0) →
        ∀ (f : ℝ → ℝ), Measurable f → ∀ B : ℝ, (∀ z, |f z| ≤ B) →
          (∫ w, H w * f (w t) ∂P) = 0 := by
    intro hMom H hH C hC hbase f hf B hBf
    have hHi : Integrable H P := Integrable.of_bound (AEStronglyMeasurable.mono hFm hH) C hC
    let T : E → E := fun w => ContinuousMap.const ℝ≥0 (clampUnit (w t))
    have hTe (w : E) (u : ℝ≥0) : T w u = clampUnit (w t) := rfl
    have hTc : Continuous T := ContinuousMap.continuous_const'.comp
      (continuous_clampUnit.comp (continuous_eval_const t))
    have hTm : Measurable T := hTc.measurable
    have hTmem : ∀ᵐ w ∂P, ∀ u, T w u ∈ Icc (0 : ℝ) 1 :=
      Eventually.of_forall fun w _ => clampUnit_mem (w t)
    have hmon (I : Finset ℝ≥0) (e : ℝ≥0 → ℕ) :
        (∫ w, H w * ∏ u ∈ I, clampUnit (T w u) ^ e u ∂P) = 0 := by
      have hp := hMom H hH C hC hbase (∑ u ∈ I, e u)
      simpa only [R, Real.toNNReal_coe, hTe, clampUnit_of_mem (clampUnit_mem _),
        Finset.prod_pow_eq_pow_sum, mul_comm] using hp
    have hg : Measurable (fun w : E => f (w 0)) :=
      hf.comp (ContinuousMap.measurable_eval (0 : ℝ≥0))
    have hz := hWeighted H hHi T hTm hTmem hmon (fun w => f (w 0)) hg B
      (fun w => hBf (w 0))
    refine (integral_congr_ae ?_).trans hz
    filter_upwards [hpath] with w hw
    rw [hTe, clampUnit_of_mem (hw t)]
  have hProp :
      (∀ (f : ℕ → ℝ → ℝ), (∀ n, Continuous (f n)) → (∀ n, f n 0 = 0) →
        ∀ B : ℝ, (∀ n u, 0 ≤ u → |f n u| ≤ B) →
        (∀ n u, 0 < u → HasDerivAt (f n) (2 * L (fun j => f j u) n) u) →
          ∀ n u, 0 ≤ u → f n u = 0) →
      ∀ (H : E → ℝ), AEStronglyMeasurable[F s] H P →
        ∀ C : ℝ, (∀ᵐ w ∂P, ‖H w‖ ≤ C) → (∀ n, R H n s = 0) →
          ∀ n, R H n t = 0 := by
    intro hNat H hH C hC hbase
    have hHa := AEStronglyMeasurable.mono hFm hH
    let f : ℕ → ℝ → ℝ := fun n u => R H n ((s : ℝ) + 2 * u)
    have hfc (n : ℕ) : Continuous (f n) := (hRc H hHa C hC n).comp
      (continuous_const.add (continuous_const.mul continuous_id))
    have hfzero (n : ℕ) : f n 0 = 0 := by simpa only [f, mul_zero, add_zero] using hbase n
    have hfb (n : ℕ) (u : ℝ) (_hu : 0 ≤ u) : |f n u| ≤ C := by
      have hb := norm_integral_le_of_norm_le_const (μ := P) (C := C)
        (f := fun w => clampUnit (w (((s : ℝ) + 2 * u).toNNReal)) ^ n * H w) (by
          filter_upwards [hC] with w hw
          change ‖H w‖ ≤ C at hw
          rw [Real.norm_eq_abs, abs_mul]
          exact (mul_le_mul (hpow n _) (by simpa only [Real.norm_eq_abs] using hw)
            (abs_nonneg _) zero_le_one).trans_eq (one_mul C))
      simpa only [f, R, Real.norm_eq_abs, probReal_univ, mul_one] using hb
    have hfd (n : ℕ) (u : ℝ) (hu : 0 < u) :
        HasDerivAt (f n) (2 * L (fun j => f j u) n) u := by
      have hd := (hD hB H hH C hC n (2 * u) (by linarith)).comp u
        ((hasDerivAt_id u).const_mul 2)
      have hd' : HasDerivAt (f n) (L (fun j => f j u) n * 2) u := by
        simpa only [f, Function.comp_def, mul_one] using hd
      convert hd' using 1
      ring
    have heq := hNat f hfc hfzero C hfb hfd
    intro n
    have hu : 0 ≤ ((t : ℝ) - s) / 2 := by exact div_nonneg (sub_nonneg.mpr hst) (by norm_num)
    have hn := heq n (((t : ℝ) - s) / 2) hu
    have ht : (s : ℝ) + 2 * (((t : ℝ) - s) / 2) = t := by ring
    simpa only [f, ht] using hn
  apply hFactor P s t
  apply hCEall
  apply hFuture
  apply hProp
  intro f hf hzero B hbound hderiv
  classical
  let b : Unit → MvPolynomial Unit ℝ := fun _ =>
    MvPolynomial.C theta1 +
      MvPolynomial.C (2 * sigma - theta1 - theta2) * MvPolynomial.X () -
        MvPolynomial.C (2 * sigma) * MvPolynomial.X () ^ 2
  let F : (Unit →₀ ℕ) → ℝ → ℝ := fun alpha t => f (alpha ()) t
  have hdegree (alpha : Unit →₀ ℕ) : alpha.sum (fun _ n => n) = alpha () := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    simp
  let T (m : ℕ) (t : ℝ) : MvPolynomial Unit ℝ →ₗ[ℝ] ℝ :=
    (Finsupp.linearCombination ℝ (fun beta : Unit →₀ ℕ => f (m + beta ()) t)).comp
      (AddMonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap
  have hT (m : ℕ) (t : ℝ) (p : MvPolynomial Unit ℝ) :
      T m t p = ∑ beta ∈ p.support, p.coeff beta * f (m + beta ()) t := by
    rfl
  have hmono (m : ℕ) (t : ℝ) (beta : Unit →₀ ℕ) (c : ℝ) :
      T m t (MvPolynomial.monomial beta c) = c * f (m + beta ()) t := by
    change Finsupp.linearCombination ℝ (fun gamma : Unit →₀ ℕ => f (m + gamma ()) t)
      (Finsupp.single beta c) = _
    rw [Finsupp.linearCombination_single]
    rfl
  have hb : b () = MvPolynomial.monomial 0 theta1 +
      MvPolynomial.monomial (Finsupp.single () 1) (2 * sigma - theta1 - theta2) -
        MvPolynomial.monomial (Finsupp.single () 2) (2 * sigma) := by
    dsimp only [b]
    rw [MvPolynomial.C_mul_X_eq_monomial, MvPolynomial.C_mul_X_pow_eq_monomial]
    rfl
  have hpoly (m : ℕ) (t : ℝ) :
      (∑ beta ∈ (b ()).support, (b ()).coeff beta * f (m + beta ()) t) =
        theta1 * f m t + (2 * sigma - theta1 - theta2) * f (m + 1) t -
          (2 * sigma) * f (m + 2) t := by
    rw [← hT, hb, map_sub, map_add, hmono, hmono, hmono]
    simp only [Finsupp.single_eq_same, Finsupp.zero_apply, Nat.add_zero]
  have hFderiv (alpha : Unit →₀ ℕ) (t : ℝ) (ht : 0 < t) :
      HasDerivAt (F alpha)
        ((∑ i, ((alpha i * (alpha i - 1) : ℕ) : ℝ) *
            F (alpha - Finsupp.single i 1) t) -
          (((alpha.sum (fun _ n => n)) *
            ((alpha.sum (fun _ n => n)) - 1) : ℕ) : ℝ) * F alpha t +
          ∑ i, (alpha i : ℝ) *
            ∑ beta ∈ (b i).support,
              (b i).coeff beta * F (alpha - Finsupp.single i 1 + beta) t) t := by
    have he := hderiv (alpha ()) t ht
    dsimp only [L] at he
    convert he using 1
    simp only [F, hdegree, Fintype.sum_unique, Finsupp.add_apply,
      Finsupp.tsub_apply, Finsupp.single_eq_same]
    rw [hpoly]
    cases hn : alpha () with
    | zero => simp [wfMomentRate]
    | succ n =>
      simp only [Nat.succ_sub_one, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        wfMomentRate, Nat.add_assoc, Nat.reduceAdd]
      ring
  have hFzero := simplexPolynomialMomentSystem_eq_zero b F
    (fun alpha => hf (alpha ())) (fun alpha => hzero (alpha ())) B
    (fun alpha t ht => hbound (alpha ()) t ht) hFderiv
  intro n t ht
  simpa only [F, Finsupp.single_eq_same] using hFzero (Finsupp.single () n) t ht

theorem IsWrightFisherSelectionMutationDiffusionLaw.condIndep_stoppedPast_future_eval
    {sigma theta1 theta2 x : ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationDiffusionLaw sigma theta1 theta2 x P)
    (s t : ℝ≥0) (hst : s ≤ t) :
    letI : IsProbabilityMeasure P := hP.isProbabilityMeasure
    ProbabilityTheory.CondIndepFun
      (MeasurableSpace.comap (fun w : C(ℝ≥0, ℝ) => w s) inferInstance)
      (ContinuousMap.measurable_eval s).comap_le
      (fun w : C(ℝ≥0, ℝ) =>
        (⟨fun u : ℝ≥0 => w (min u s),
          w.continuous.comp (continuous_id.min continuous_const)⟩ : C(ℝ≥0, ℝ)))
      (fun w : C(ℝ≥0, ℝ) => w t)
      P :=
  wfSelectionMutation_condIndep_stoppedPast_future_eval
    hP.isProbabilityMeasure hP.mem hP.martingale s t hst

end Rhone.Diffusion
