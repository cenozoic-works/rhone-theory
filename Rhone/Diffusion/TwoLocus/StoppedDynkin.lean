/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Rhone.Diffusion.Boundary.ContinuousCylinderPathScoreBoundaryExpectation
public import Rhone.Diffusion.TwoLocusMaximumPrinciple
public import Rhone.Diffusion.TwoLocus.MarginalLaw
public import Rhone.Diffusion.WrightFisher.Selection.AbsorptionMeanBound
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Bounded stopped Dynkin for supplied two-locus laws -/

@[expose] public section
namespace Rhone.Diffusion
open MeasureTheory MvPolynomial Filter Topology Set
open scoped NNReal ENNReal BoundedContinuousFunction

theorem twoLocus_integral_bounded_stopped_dynkin
    {KA KB : ℕ} {sigma rho : ℝ}
    {piA : Fin KA → ℝ} {piB : Fin KB → ℝ}
    {i0 : Fin KA} {x0 : gameteSimplex KA KB}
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
              (twoLocusGenerator 0 0 rho piA piB i0 sigma f)) *
              h (fun j => w (r j)) ∂P) = 0))
    (f g : (Fin KA × Fin KB → ℝ) → ℝ)
    (hf : Continuous f) (hg : Continuous g)
    (hDynkin : ∀ s t : ℝ≥0, s ≤ t →
      ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s) →
      ∀ h : (Fin k → Fin KA × Fin KB → ℝ) →ᵇ ℝ,
        (∫ w, (f (w t) - f (w s) -
          ∫ u in (s : ℝ)..t, g (w u.toNNReal)) *
            h (fun j => w (r j)) ∂P) = 0)
    (T : ℝ≥0) :
    let tauT : C(ℝ≥0, Fin KA × Fin KB → ℝ) → ℝ≥0 := fun w =>
      (min (wfFirstBoundaryTime (twoLocusFavoredHalfPath i0 w) / (2 : ℝ≥0∞))
        (T : ℝ≥0∞)).toNNReal
    Integrable (fun w => f (w (tauT w))) P ∧
      Integrable (fun w => ∫ u in (0 : ℝ)..(tauT w : ℝ),
        g (w u.toNNReal)) P ∧
      (∫ w, f (w (tauT w)) ∂P) = f (x0 : Fin KA × Fin KB → ℝ) +
        ∫ w, (∫ u in (0 : ℝ)..(tauT w : ℝ), g (w u.toNNReal)) ∂P := by
  classical
  obtain ⟨K, hK, hMean⟩ := selected_firstBoundaryTime_bound (sigma / 2)
  let G := Fin KA × Fin KB
  let E := C(ℝ≥0, G → ℝ)
  have := hP.1
  let Y : (G → ℝ) → ℝ := fun x => MvPolynomial.eval x (margA (KB := KB) i0)
  have hYc : Continuous Y := MvPolynomial.continuous_eval _
  let V : E → C(ℝ≥0, ℝ) := twoLocusFavoredHalfPath i0
  have hVc : Continuous V :=
    (ContinuousMap.continuous_postcomp ⟨Y, hYc⟩).comp
      (ContinuousMap.continuous_precomp ⟨fun u : ℝ≥0 => (1 / 2 : ℝ≥0) * u,
        continuous_const.mul continuous_id⟩)
  have hNE : Nonempty (Fin KB) := by
    by_contra hn
    have : IsEmpty (Fin KB) := not_nonempty_iff.mp hn
    have hs := x0.property.2
    simp at hs
  let j0 : Fin KB := Classical.choice hNE
  let nu : Fin KB → ℝ := fun j => if j = j0 then 1 else 0
  have hnu : ∑ j, nu j = 1 := by simp [nu]
  have hgen (q : MvPolynomial G ℝ) :
      twoLocusGenerator 0 0 rho piA piB i0 sigma q =
        twoLocusGenerator 0 0 rho piA nu i0 sigma q := by
    simp [twoLocusGenerator, neutralGenerator, neutralDrift]
  have hscalar : IsWrightFisherSelectionMutationDiffusionLaw (sigma / 2) 0 0
      (Y x0) (P.map V) := by
    have hh := twoLocus_favoredMarginal_half (thetaA := 0) (thetaB := 0)
      (rho := rho) (sigma := sigma) (piA := piA) (i0 := i0) (x0 := (x0 : G → ℝ))
      (P := P) hnu (by
        refine ⟨hP.1, hP.2.1, hP.2.2.1, ?_⟩
        intro q s t hst k r hr h
        have hm := hP.2.2.2 q s t hst k r hr h
        simpa only [hgen] using hm)
    simpa only [zero_mul, twoLocusFavoredHalfLaw] using hh
  let theta : E → ℝ≥0∞ := fun w => wfFirstBoundaryTime (V w)
  let tau : E → ℝ≥0∞ := fun w => theta w / 2
  have hthetam : Measurable theta := measurable_wfFirstBoundaryTime.comp hVc.measurable
  have htaum : Measurable tau := hthetam.div_const 2
  have hfinite : ∀ᵐ w ∂P, theta w ≠ ⊤ :=
    ae_of_ae_map hVc.measurable.aemeasurable
      ((ae_lt_top measurable_wfFirstBoundaryTime
        (ne_top_of_le_ne_top (by finiteness) (hMean hscalar))).mono fun _ h => h.ne)
  have htauf : ∀ᵐ w ∂P, tau w ≠ ⊤ := hfinite.mono fun w hw => by
    exact ENNReal.div_ne_top hw (by norm_num)
  have hclock (w : E) : (tau w).toNNReal = (1 / 2 : ℝ≥0) * (theta w).toNNReal := by
    dsimp [tau]
    rw [ENNReal.toNNReal_div, ENNReal.toNNReal_ofNat]
    ring
  let U : E → C(ℝ≥0, ℝ) := fun w => (⟨Y,hYc⟩ : C(G → ℝ,ℝ)).comp w
  have hUc : Continuous U := ContinuousMap.continuous_postcomp ⟨Y,hYc⟩
  have hVraw (w : E) (t : ℝ≥0) : V w (2*t) = Y (w t) := by
    change Y (w ((1/2 : ℝ≥0)*(2*t))) = Y (w t)
    have he : (1/2 : ℝ≥0)*(2*t)=t := by ring
    rw [he]
  have hRawClock (w : E) : wfFirstBoundaryTime (U w) = tau w := by
    apply ENNReal.eq_of_forall_le_nnreal_iff
    intro T
    change wfFirstBoundaryTime (U w) ≤ (T : ℝ≥0∞) ↔
      wfFirstBoundaryTime (V w)/2 ≤ (T : ℝ≥0∞)
    rw [ENNReal.div_le_iff (by norm_num) (by norm_num)]
    have ht : (T : ℝ≥0∞)*2 = ((2*T : ℝ≥0) : ℝ≥0∞) := by
      simp only [ENNReal.coe_mul, ENNReal.coe_ofNat]
      ring
    rw [ht,wfFirstBoundaryTime_le_iff,wfFirstBoundaryTime_le_iff]
    constructor
    · rintro (⟨u,hu,hu0⟩ | ⟨u,hu,hu1⟩)
      · exact Or.inl ⟨2*u,mul_le_mul_of_nonneg_left hu (by norm_num),by
          rw [hVraw]; exact hu0⟩
      · exact Or.inr ⟨2*u,mul_le_mul_of_nonneg_left hu (by norm_num),by
          rw [hVraw]; exact hu1⟩
    · rintro (⟨u,hu,hu0⟩ | ⟨u,hu,hu1⟩)
      · refine Or.inl ⟨(1/2 : ℝ≥0)*u,?_,hu0⟩
        calc
          _ ≤ (1/2 : ℝ≥0)*(2*T) := mul_le_mul_of_nonneg_left hu (by norm_num)
          _ = T := by ring
      · refine Or.inr ⟨(1/2 : ℝ≥0)*u,?_,hu1⟩
        calc
          _ ≤ (1/2 : ℝ≥0)*(2*T) := mul_le_mul_of_nonneg_left hu (by norm_num)
          _ = T := by ring
  have hRawFinite : ∀ᵐ w ∂P, wfFirstBoundaryTime (U w) ≠ ⊤ := by
    simpa only [hRawClock] using htauf
  have hAbsorbScalar : ∀ᵐ w ∂P,
      (∀ s t : ℝ≥0,s≤t → V w s=0 → V w t=0) ∧
      (∀ s t : ℝ≥0,s≤t → V w s=1 → V w t=1) :=
    ae_of_ae_map hVc.measurable.aemeasurable hscalar.boundary_absorbing_ae
  have hRawAbsorb : ∀ᵐ w ∂P, ∀ t : ℝ≥0,
      (wfFirstBoundaryTime (U w)).toNNReal ≤ t → Y (w t)=0 ∨ Y (w t)=1 := by
    filter_upwards [hfinite,hAbsorbScalar] with w hw ha
    intro t ht
    rw [hRawClock] at ht
    have hle : theta w ≤ ((theta w).toNNReal : ℝ≥0∞) :=
      le_of_eq (ENNReal.coe_toNNReal hw).symm
    have hh := (wfFirstBoundaryTime_le_iff (V w) (theta w).toNNReal).mp hle
    have h2 : (theta w).toNNReal ≤ 2*t := by
      have he : (theta w).toNNReal = 2*(tau w).toNNReal := by rw [hclock]; ring
      rw [he]
      exact mul_le_mul_of_nonneg_left ht (by norm_num)
    rcases hh with ⟨s,hs,hs0⟩ | ⟨s,hs,hs1⟩
    · have he := ha.1 s (2*t) (hs.trans h2) hs0
      exact Or.inl (by simpa only [hVraw] using he)
    · have he := ha.2 s (2*t) (hs.trans h2) hs1
      exact Or.inr (by simpa only [hVraw] using he)
  let tauT : E → ℝ≥0 := fun w => (min (tau w) (T : ℝ≥0∞)).toNNReal
  have htauTm : Measurable tauT := (htaum.min measurable_const).ennreal_toNNReal
  have htauTle (w : E) : tauT w ≤ T := by
    apply ENNReal.coe_le_coe.mp
    have hnf : min (tau w) (T : ℝ≥0∞) ≠ ⊤ :=
      ne_top_of_le_ne_top (by finiteness) (min_le_right _ _)
    change ((min (tau w) (T : ℝ≥0∞)).toNNReal : ℝ≥0∞) ≤ (T : ℝ≥0∞)
    rw [ENNReal.coe_toNNReal hnf]
    exact min_le_right _ _
  have hclip : ∀ᵐ w ∂P,
      tauT w = min (wfFirstBoundaryTime (U w)).toNNReal T := by
    filter_upwards [hRawFinite] with w hw
    have hcoe : ((wfFirstBoundaryTime (U w)).toNNReal : ℝ≥0∞) =
        wfFirstBoundaryTime (U w) := ENNReal.coe_toNNReal hw
    change (min (tau w) (T : ℝ≥0∞)).toNNReal = _
    rw [← hRawClock w]
    by_cases ht : (wfFirstBoundaryTime (U w)).toNNReal ≤ T
    · have he : wfFirstBoundaryTime (U w) ≤ (T : ℝ≥0∞) := by
        rw [← hcoe]
        exact_mod_cast ht
      rw [min_eq_left he, min_eq_left ht]
    · have ht' : T ≤ (wfFirstBoundaryTime (U w)).toNNReal := (lt_of_not_ge ht).le
      have he : (T : ℝ≥0∞) ≤ wfFirstBoundaryTime (U w) := by
        rw [← hcoe]
        exact_mod_cast ht'
      rw [min_eq_right he, min_eq_right ht']
      simp
  obtain ⟨Cf, hCf⟩ := (isCompact_gameteSimplex (KA := KA) (KB := KB)).exists_bound_of_continuousOn
    hf.continuousOn
  obtain ⟨Cg, hCg⟩ := (isCompact_gameteSimplex (KA := KA) (KB := KB)).exists_bound_of_continuousOn
    hg.continuousOn
  let J : E → ℝ≥0 → ℝ := fun w t => ∫ u in (0 : ℝ)..(t : ℝ), g (w u.toNNReal)
  have hJc : Continuous (Function.uncurry J) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun p : E × ℝ≥0 => fun u : ℝ => g (p.1 u.toNNReal))
    · exact hg.comp (continuous_eval.comp
        (continuous_fst.fst.prodMk (continuous_real_toNNReal.comp continuous_snd)))
    · fun_prop
  have hJb (w : E) (hw : ∀ u, w u ∈ gameteSimplex KA KB)
      (t : ℝ≥0) (ht : t ≤ T) : |J w t| ≤ (T : ℝ) * |Cg| := by
    calc
      _ ≤ |Cg| * |(t : ℝ) - 0| := by
        simpa only [J, Real.norm_eq_abs] using
          (intervalIntegral.norm_integral_le_of_norm_le_const
            (f := fun u : ℝ => g (w u.toNNReal)) (a := (0 : ℝ)) (b := (t : ℝ))
            (C := |Cg|) (fun u _ => (hCg _ (hw _)).trans (le_abs_self Cg)))
      _ ≤ |Cg| * (T : ℝ) := by
        rw [sub_zero, abs_of_nonneg t.coe_nonneg]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast ht) (abs_nonneg Cg)
      _ = _ := mul_comm _ _
  let M : E → ℝ≥0 → ℝ := fun w t =>
    f (w (min t T)) - f (x0 : G → ℝ) - J w (min t T)
  have hMc : Continuous (Function.uncurry M) := by
    exact ((hf.comp (continuous_eval.comp
      (continuous_fst.prodMk (continuous_snd.min continuous_const)))).sub continuous_const).sub
        (hJc.comp (continuous_fst.prodMk (continuous_snd.min continuous_const)))
  let C : ℝ := 2 * |Cf| + (T : ℝ) * |Cg|
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hMb : ∀ᵐ w ∂P, ∀ t : ℝ≥0, |M w t| ≤ C := by
    filter_upwards [hP.2.2.1] with w hw
    intro t
    have h1 : |f (w (min t T))| ≤ |Cf| := (hCf _ (hw _)).trans (le_abs_self Cf)
    have h0 : |f (x0 : G → ℝ)| ≤ |Cf| := (hCf _ x0.property).trans (le_abs_self Cf)
    have hj := hJb w hw (min t T) (min_le_right _ _)
    calc
      _ ≤ |Cf| + |Cf| + (T : ℝ) * |Cg| :=
        (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h1 h0)) hj)
      _ = C := by dsimp [C]; ring
  have hM0 : ∀ᵐ w ∂P, M w 0 = 0 := by
    filter_upwards [hP.2.1] with w hw
    change w 0 = (x0 : G → ℝ) at hw
    simp [M, J, hw]
  have hMmart : ∀ s t : ℝ≥0, s ≤ t →
      ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s) →
      ∀ h : (Fin k → G → ℝ) →ᵇ ℝ,
        (∫ w, (M w t - M w s) * h (fun j => w (r j)) ∂P) = 0 := by
    intro s t hst k r hr h
    by_cases hs : s < T
    · have hms : min s T = s := min_eq_left hs.le
      have hsm : s ≤ min t T := le_min hst hs.le
      have hm := hDynkin s (min t T) hsm k r hr h
      have hsplit (w : E) : J w (min t T) - J w s =
          ∫ u in (s : ℝ)..(min t T : ℝ), g (w u.toNNReal) := by
        have hc : Continuous (fun u : ℝ => g (w u.toNNReal)) :=
          hg.comp (w.continuous.comp continuous_real_toNNReal)
        have he := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (hc.intervalIntegrable (0 : ℝ) (s : ℝ))
          (hc.intervalIntegrable (s : ℝ) (min t T : ℝ))
        dsimp only [J]
        simp only [NNReal.coe_min] at *
        linarith only [he]
      calc
        _ = ∫ w, (f (w (min t T)) - f (w s) -
            ∫ u in (s : ℝ)..(min t T : ℝ), g (w u.toNNReal)) *
              h (fun j => w (r j)) ∂P := by
          apply integral_congr_ae
          exact ae_of_all _ fun w => by
            dsimp only [M]
            rw [hms]
            linear_combination -h (fun j => w (r j)) * hsplit w
        _ = 0 := hm
    · have hTs : T ≤ s := le_of_not_gt hs
      have hTt : T ≤ t := hTs.trans hst
      simp only [M, min_eq_right hTs, min_eq_right hTt, sub_self, zero_mul, integral_zero]
  have hfe : Integrable (fun w : E => f (w (tauT w))) P := by
    apply Integrable.of_bound (hf.measurable.comp
      (continuous_eval.measurable.comp (measurable_id.prodMk htauTm))).aestronglyMeasurable |Cf|
    filter_upwards [hP.2.2.1] with w hw
    exact (hCf _ (hw _)).trans (le_abs_self Cf)
  have hJe : Integrable (fun w : E => J w (tauT w)) P := by
    apply Integrable.of_bound (hJc.measurable.comp
      (measurable_id.prodMk htauTm)).aestronglyMeasurable ((T : ℝ) * |Cg|)
    filter_upwards [hP.2.2.1] with w hw
    change ‖J w (tauT w)‖ ≤ (T : ℝ) * |Cg|
    exact hJb w hw (tauT w) (htauTle w)
  let L : E → ℝ := fun w => f (w (tauT w)) - f (x0 : G → ℝ) - J w (tauT w)
  have hLi : Integrable L P := ((hfe.sub (integrable_const _)).sub hJe)
  have hML : ∀ᵐ w ∂P, M w (wfFirstBoundaryTime (U w)).toNNReal = L w := by
    filter_upwards [hclip] with w hw
    dsimp only [M, L]
    rw [← hw]
  have hsign (e : ℝ) (he : |e| ≤ 1) : e * (∫ w, L w ∂P) ≤ 0 := by
    let S : E → ℝ≥0 → ℝ := fun w t => C + e * M w t
    have hSc : Continuous (Function.uncurry S) := continuous_const.add (continuous_const.mul hMc)
    have hSb : ∀ᵐ w ∂P, ∀ t : ℝ≥0, S w t ∈ Icc (0 : ℝ) (2*C) := by
      filter_upwards [hMb] with w hw
      intro t
      have hm : |e * M w t| ≤ C := by
        rw [abs_mul]
        exact (mul_le_mul he (hw t) (abs_nonneg _) (by norm_num)).trans_eq (one_mul C)
      dsimp only [S]
      constructor <;> linarith only [(abs_le.mp hm).1, (abs_le.mp hm).2]
    have hS0 : ∀ᵐ w ∂P, S w 0 = C := hM0.mono fun w hw => by simp [S, hw]
    have hSs : ∀ s t : ℝ≥0, s ≤ t →
        ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s) →
        ∀ h : (Fin k → G → ℝ) →ᵇ ℝ, (∀ z, 0 ≤ h z) →
          (∫ w, (S w t - S w s) * h (fun j => w (r j)) ∂P) ≤ 0 := by
      intro s t hst k r hr h _
      have hh := hMmart s t hst k r hr h
      calc
        _ = ∫ w, e * ((M w t - M w s) * h (fun j => w (r j))) ∂P :=
          integral_congr_ae (ae_of_all _ fun w => by dsimp [S]; ring)
        _ = e * ∫ w, (M w t - M w s) * h (fun j => w (r j)) ∂P := integral_const_mul _ _
        _ ≤ 0 := by rw [hh, mul_zero]
    have hstop := cylinder_pathScore_supermartingale_integral_firstBoundaryTime_le
      hP.1 S Y hSc hYc C (2*C) hSb hS0 hSs hRawFinite hRawAbsorb
    have heval : (∫ w, S w (wfFirstBoundaryTime (U w)).toNNReal ∂P) =
        C + e * ∫ w, L w ∂P := by
      calc
        _ = ∫ w, C + e * L w ∂P := integral_congr_ae (hML.mono fun w hw => by
          dsimp only [S]
          rw [hw])
        _ = _ := by
          rw [integral_add (integrable_const C) (hLi.const_mul e), integral_const_mul]
          simp only [integral_const, probReal_univ, smul_eq_mul, one_mul,
            add_right_inj, mul_eq_mul_left_iff]
          left
          rfl
    have hh := hstop.2
    change (∫ w, S w (wfFirstBoundaryTime (U w)).toNNReal ∂P) ≤ C at hh
    rw [heval] at hh
    linarith
  have hz : (∫ w, L w ∂P) = 0 := by
    have hpos := hsign 1 (by norm_num)
    have hneg := hsign (-1) (by norm_num)
    linarith
  change Integrable (fun w : E => f (w (tauT w))) P ∧
    Integrable (fun w : E => J w (tauT w)) P ∧
    (∫ w, f (w (tauT w)) ∂P) = f (x0 : G → ℝ) + ∫ w, J w (tauT w) ∂P
  refine ⟨hfe, hJe, ?_⟩
  have he : (∫ w, L w ∂P) = (∫ w, f (w (tauT w)) ∂P) -
      f (x0 : G → ℝ) - ∫ w, J w (tauT w) ∂P := by
    change (∫ w : E, f (w (tauT w)) - f (x0 : G → ℝ) - J w (tauT w) ∂P) =
      (∫ w : E, f (w (tauT w)) ∂P) - f (x0 : G → ℝ) - ∫ w : E, J w (tauT w) ∂P
    have hc : Integrable (fun _ : E => f (x0 : G → ℝ)) P := integrable_const _
    calc
      _ = (∫ w : E, f (w (tauT w)) - f (x0 : G → ℝ) ∂P) -
          ∫ w : E, J w (tauT w) ∂P := integral_sub (hfe.sub hc) hJe
      _ = ((∫ w : E, f (w (tauT w)) ∂P) -
          ∫ _ : E, f (x0 : G → ℝ) ∂P) - ∫ w : E, J w (tauT w) ∂P :=
        congrArg (fun z : ℝ => z - ∫ w : E, J w (tauT w) ∂P) (integral_sub hfe hc)
      _ = _ := by rw [integral_const]; simp
  linarith

end Rhone.Diffusion
