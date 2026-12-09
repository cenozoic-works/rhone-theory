/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Rhone.Diffusion.Hitchhiking.TerminalMarkerMean
public import Rhone.Diffusion.Hitchhiking.KimuraSuccessfulCostPotential
public import Rhone.Diffusion.Hitchhiking.SuccessfulCostScore
public import Rhone.Diffusion.Boundary.FirstBoundaryTime
public import Rhone.Diffusion.Boundary.ContinuousCylinderBoundaryExpectation
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Strong-selection actual successful terminal marker mean -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory MvPolynomial Filter Topology Set
open scoped NNReal ENNReal BoundedContinuousFunction

theorem twoLocus_successful_terminal_marker_mean_le_strong_selection
    (sigma : ℝ) (hSigma : 1 ≤ sigma)
    {KA KB : ℕ} {rho : ℝ} (hRho : 0 ≤ rho)
    {piA : Fin KA → ℝ} {piB : Fin KB → ℝ}
    {i0 : Fin KA} {j0 : Fin KB} {x0 : gameteSimplex KA KB}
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
    (hFounder : ∀ j : Fin KB, j ≠ j0 →
      (x0 : Fin KA × Fin KB → ℝ) (i0, j) = 0)
    (hp0 : 0 < MvPolynomial.eval (x0 : Fin KA × Fin KB → ℝ)
      (margA (KB := KB) i0)) :
    Integrable (fun w => 1 - ∑ j : Fin KB,
      (∑ i : Fin KA,
        w ((wfFirstBoundaryTime (twoLocusFavoredHalfPath i0 w) /
          (2 : ℝ≥0∞)).toNNReal) (i, j)) ^ 2)
      (ProbabilityTheory.cond P
        ((twoLocusFavoredHalfPath (KB := KB) i0) ⁻¹' wfFirstOneBeforeZero)) ∧
      (∫ w, 1 - ∑ j : Fin KB,
        (∑ i : Fin KA,
          w ((wfFirstBoundaryTime (twoLocusFavoredHalfPath i0 w) /
            (2 : ℝ≥0∞)).toNNReal) (i, j)) ^ 2
        ∂ProbabilityTheory.cond P
          ((twoLocusFavoredHalfPath (KB := KB) i0) ⁻¹' wfFirstOneBeforeZero)) ≤
        min (rho * (1 - MvPolynomial.eval (x0 : Fin KA × Fin KB → ℝ)
          (margA (KB := KB) i0))) (4 * rho * (1 + Real.log sigma) / sigma) := by
  classical
  have hOld := twoLocus_successful_terminal_marker_mean_le_recombination
    sigma hRho hP hFounder hp0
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
  let F : Set E := V ⁻¹' wfFirstOneBeforeZero
  have hF : MeasurableSet F := measurableSet_wfFirstOneBeforeZero.preimage hVc.measurable
  let p := kimuraFixationFn (sigma / 2) (Y x0)
  have hmass : P F = ENNReal.ofReal p := by
    have he := hscalar.first_one_before_zero_probability
    change (P.map V) wfFirstOneBeforeZero = ENNReal.ofReal p at he
    rw [Measure.map_apply hVc.measurable measurableSet_wfFirstOneBeforeZero] at he
    exact he
  obtain ⟨_hκ, m, M, hm, _, hgeometry⟩ := kimuraFixationFn_geometry (sigma / 2)
  have hp : 0 < p :=
    (mul_pos hm hp0).trans_le (hgeometry (Y x0) hscalar.start_mem).2.2.1
  have hmasspos : P F ≠ 0 := by
    rw [hmass]
    exact (ENNReal.ofReal_pos.mpr hp).ne'
  have : IsProbabilityMeasure (ProbabilityTheory.cond P F) :=
    ProbabilityTheory.cond_isProbabilityMeasure hmasspos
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
  let H : (G → ℝ) → ℝ := fun x => 1 - ∑ j : Fin KB, (∑ i : Fin KA, x (i, j)) ^ 2
  have hHc : Continuous H := by dsimp [H]; fun_prop
  have hevalm : Measurable (fun w : E => w (tau w).toNNReal) :=
    continuous_eval.measurable.comp (measurable_id.prodMk htaum.ennreal_toNNReal)
  have hsuccess : ∀ᵐ w ∂P, w ∈ F → Y (w (tau w).toNNReal) = 1 := by
    filter_upwards [hfinite] with w hw
    intro hFw
    have hFw' := hFw
    obtain ⟨t1, ht1, hbefore⟩ := hFw'
    have hle : theta w ≤ ((theta w).toNNReal : ℝ≥0∞) :=
      le_of_eq (ENNReal.coe_toNNReal hw).symm
    have hh := (wfFirstBoundaryTime_le_iff (V w) (theta w).toNNReal).mp hle
    have hfirst := (wfFirstBoundaryTime_le_iff (V w) t1).mpr (Or.inr ⟨t1, le_rfl, ht1⟩)
    change theta w ≤ (t1 : ℝ≥0∞) at hfirst
    rw [← ENNReal.coe_toNNReal hw] at hfirst
    have hqt : (theta w).toNNReal ≤ t1 := by exact_mod_cast hfirst
    have hhit : V w (theta w).toNNReal = 1 := by
      rcases hh with ⟨s, hs, hs0⟩ | ⟨s, hs, hs1⟩
      · exact (hbefore s (hs.trans hqt) hs0).elim
      · have hl := (wfFirstBoundaryTime_le_iff (V w) s).mpr (Or.inr ⟨s, le_rfl, hs1⟩)
        change theta w ≤ (s : ℝ≥0∞) at hl
        rw [← ENNReal.coe_toNNReal hw] at hl
        have hls : (theta w).toNNReal ≤ s := by exact_mod_cast hl
        have heq : s = (theta w).toNNReal := le_antisymm hs hls
        exact heq ▸ hs1
    change Y (w ((1 / 2 : ℝ≥0) * (theta w).toNNReal)) = 1 at hhit
    rw [← hclock] at hhit
    exact hhit
  let Z : (G → ℝ) → ℝ := fun x => ∑ j ∈ Finset.univ.erase j0, x (i0, j)
  have hterminal (x : G → ℝ) (hx : x ∈ gameteSimplex KA KB) (hy : Y x = 1) :
      H x ≤ 2 * Z x := by
    have he := Finset.sum_erase_add Finset.univ (fun j => x (i0, j)) (Finset.mem_univ j0)
    have hYe : Y x = ∑ j, x (i0, j) := by simp [Y, margA]
    change Z x + x (i0, j0) = ∑ j, x (i0, j) at he
    rw [← hYe, hy] at he
    have hxx : x (i0, j0) = 1 - Z x := by linarith only [he]
    have hcol : x (i0, j0) ≤ ∑ i : Fin KA, x (i, j0) :=
      Finset.single_le_sum (fun i _ => hx.1 (i, j0)) (Finset.mem_univ i0)
    have hsquare := pow_le_pow_left₀ (hx.1 (i0, j0)) hcol 2
    rw [hxx] at hsquare
    have hsum : (∑ i : Fin KA, x (i, j0)) ^ 2 ≤
        ∑ j : Fin KB, (∑ i : Fin KA, x (i, j)) ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (∑ i : Fin KA, x (i, j)))
        (Finset.mem_univ j0)
    dsimp [H]
    nlinarith only [hsquare, hsum, sq_nonneg (Z x)]
  obtain ⟨d, hd, hfactor⟩ := kimuraFixationFn_exists_contDiff_factor (sigma / 2)
  obtain ⟨v, hv, hv0, hv1, hode, hvbound⟩ :=
    kimura_successful_cost_potential_exists sigma hSigma d hd hfactor
  let S : (G → ℝ) → ℝ := fun z => Z z * d (Y z) + rho * v (Y z)
  have hScore := twoLocus_successful_cost_score_supermartingale
    (j0 := j0) hRho hP d v hd hv hfactor hode hv0 hv1
    (fun y hy => ⟨(hvbound y hy).1, (hvbound y hy).2.1⟩)
  have hbounded : ∀ z ∈ gameteSimplex KA KB,
      S z ∈ Set.Icc (0 : ℝ) (1 + rho / 2) := hScore.1
  have hdc : Continuous d := hd.continuous
  have hvc : Continuous v := hv.continuous
  have hSc : Continuous S := by dsimp [S, Z]; fun_prop
  have hZ0 : Z (x0 : G → ℝ) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    exact hFounder j (Finset.mem_erase.mp hj).1
  let a : ℝ := rho * v (Y (x0 : G → ℝ))
  have hStart : ∀ᵐ w ∂P, S (w 0) = a := by
    filter_upwards [hP.2.1] with w hw
    rw [hw]
    simp only [S, hZ0, zero_mul, zero_add, a]
  let Q := ProbabilityTheory.cond P F
  let J : E → ℝ := fun w => H (w (tau w).toNNReal)
  have hJm : Measurable J := hHc.measurable.comp hevalm
  obtain ⟨B,hB⟩ := (isCompact_gameteSimplex (KA := KA) (KB := KB)).exists_bound_of_continuousOn
    hHc.continuousOn
  have hJi (mu : Measure E) [IsProbabilityMeasure mu]
      (hmem : ∀ᵐ w ∂mu,∀ t : ℝ≥0,w t∈gameteSimplex KA KB) : Integrable J mu := by
    apply Integrable.of_bound hJm.aestronglyMeasurable |B|
    filter_upwards [hmem] with w hw
    exact (hB _ (hw _)).trans (le_abs_self B)
  have hJP : Integrable J P := hJi P hP.2.2.1
  have hQmem : ∀ᵐ w ∂Q,∀ t : ℝ≥0,w t∈gameteSimplex KA KB :=
    ProbabilityTheory.cond_absolutelyContinuous.ae_le hP.2.2.1
  have hJQ : Integrable J Q := hJi Q hQmem
  have hd1 : d 1=1 := by
    simpa only [one_mul,kimuraFixationFn_one] using hfactor 1
  have hBound : ∀ᵐ w ∂P,∀ t : ℝ≥0,S (w t)∈Icc (0:ℝ) (1+rho/2) :=
    hP.2.2.1.mono fun w hw t => hbounded _ (hw t)
  have hfinish (hStop : Integrable (fun w : E => S (w (tau w).toNNReal)) P ∧
      (∫ w : E,S (w (tau w).toNNReal) ∂P) ≤ a) :
      Integrable J Q ∧ (∫ w,J w ∂Q) ≤ 4 * rho * (1 + Real.log sigma) / sigma := by
    refine ⟨hJQ,?_⟩
    have hindI : Integrable (F.indicator J) P := hJP.indicator hF
    have hpoint : (F.indicator J) ≤ᵐ[P] (fun w : E => 2*S (w (tau w).toNNReal)) := by
      filter_upwards [hP.2.2.1,hsuccess] with w hw hs
      by_cases hFw : w∈F
      · rw [Set.indicator_of_mem hFw]
        have he : S (w (tau w).toNNReal)=Z (w (tau w).toNNReal) := by
          simp only [S, hs hFw, hd1, hv1, mul_one, mul_zero, add_zero]
        change H (w (tau w).toNNReal) ≤ _
        rw [he]
        exact hterminal _ (hw _) (hs hFw)
      · rw [Set.indicator_of_notMem hFw]
        exact mul_nonneg (by norm_num) (hbounded _ (hw _)).1
    have hnum : (∫ w,F.indicator J w ∂P) ≤ 2*a := by
      calc
        _ ≤ ∫ w : E,2*S (w (tau w).toNNReal) ∂P :=
          integral_mono_ae hindI (hStop.1.const_mul 2) hpoint
        _ = 2*(∫ w : E,S (w (tau w).toNNReal) ∂P) := integral_const_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left hStop.2 (by norm_num)
    have hcond : (∫ w,J w ∂Q) = (∫ w,F.indicator J w ∂P)/p := by
      change (∫ w,J w ∂(P F)⁻¹ • P.restrict F) = _
      rw [integral_smul_measure,hmass,ENNReal.toReal_inv,ENNReal.toReal_ofReal hp.le,
        smul_eq_mul,integral_indicator hF]
      ring
    rw [hcond]
    apply (div_le_iff₀ hp).mpr
    calc
      _ ≤ 2*a := hnum
      _ ≤ (4 * rho * (1 + Real.log sigma) / sigma) * p := by
        have hb := (hvbound (Y x0) hscalar.start_mem).2.2
        calc
          2 * a = rho * (2 * v (Y x0)) := by dsimp [a]; ring
          _ ≤ rho * ((4 * (1 + Real.log sigma) / sigma) *
              kimuraFixationFn (sigma / 2) (Y x0)) :=
            mul_le_mul_of_nonneg_left hb hRho
          _ = _ := by dsimp [p]; ring
  have hStopRaw := cylinder_supermartingale_integral_firstBoundaryTime_le hP.1 S Y hSc hYc
    a (1+rho/2) hBound hStart hScore.2 hRawFinite hRawAbsorb
  change Integrable (fun w : E => S (w (wfFirstBoundaryTime (U w)).toNNReal)) P ∧
    (∫ w : E,S (w (wfFirstBoundaryTime (U w)).toNNReal) ∂P) ≤ a at hStopRaw
  have hStop : Integrable (fun w : E => S (w (tau w).toNNReal)) P ∧
      (∫ w : E,S (w (tau w).toNNReal) ∂P) ≤ a := by
    simpa only [hRawClock] using hStopRaw
  exact ⟨hOld.1, le_min hOld.2 (hfinish hStop).2⟩

end Rhone.Diffusion
