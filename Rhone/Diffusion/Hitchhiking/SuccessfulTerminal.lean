/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Rhone.Diffusion.Hitchhiking.RunningLeakage
public import Rhone.Diffusion.TwoLocus.MarginalLaw
public import Rhone.Diffusion.WrightFisher.Selection.AbsorptionMeanBound
public import Rhone.Diffusion.WrightFisher.Selection.FixationProbability
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Actual successful-sweep terminal marker probability -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory MvPolynomial Filter Topology Set
open scoped NNReal ENNReal BoundedContinuousFunction

theorem twoLocus_successful_terminal_marker_probability_bound (sigma : ℝ) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {KA KB : ℕ} {rho : ℝ} (_hRho : 0 ≤ rho)
        {piA : Fin KA → ℝ} {piB : Fin KB → ℝ}
        {i0 : Fin KA} {j0 : Fin KB} {x0 : gameteSimplex KA KB}
        {P : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ)}
        (_hP : IsProbabilityMeasure P ∧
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
        (_hFounder : ∀ j : Fin KB, j ≠ j0 →
          (x0 : Fin KA × Fin KB → ℝ) (i0, j) = 0)
        (_hp0 : 0 < MvPolynomial.eval (x0 : Fin KA × Fin KB → ℝ)
          (margA (KB := KB) i0))
        (T : ℝ≥0) (_hT : 0 < T) {eta : ℝ} (_hEta : 0 < eta),
        (ProbabilityTheory.cond P
          ((twoLocusFavoredHalfPath (KB := KB) i0) ⁻¹' wfFirstOneBeforeZero))
          {w | eta < 1 - ∑ j : Fin KB,
            (∑ i : Fin KA,
              w ((wfFirstBoundaryTime (twoLocusFavoredHalfPath i0 w) /
                (2 : ℝ≥0∞)).toNNReal) (i, j)) ^ 2} ≤
          ENNReal.ofReal
            ((rho * (T : ℝ) * Real.exp ((2 * |sigma| + rho) * (T : ℝ)) /
                (2 * eta) + K / (2 * (T : ℝ))) /
              kimuraFixationFn (sigma / 2)
                (MvPolynomial.eval (x0 : Fin KA × Fin KB → ℝ)
                  (margA (KB := KB) i0))) := by
  classical
  obtain ⟨K, hK, hMean⟩ := selected_firstBoundaryTime_bound (sigma / 2)
  refine ⟨K, hK, ?_⟩
  intro KA KB rho hRho piA piB i0 j0 x0 P hP hFounder hp0 T hT eta hEta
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
  obtain ⟨_, m, M, hm, _, hgeometry⟩ := kimuraFixationFn_geometry (sigma / 2)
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
  have hfiniteCond : ∀ᵐ w ∂ProbabilityTheory.cond P F, tau w ≠ ⊤ :=
    ProbabilityTheory.cond_absolutelyContinuous.ae_le htauf
  have hclock (w : E) : (tau w).toNNReal = (1 / 2 : ℝ≥0) * (theta w).toNNReal := by
    dsimp [tau]
    rw [ENNReal.toNNReal_div, ENNReal.toNNReal_ofNat]
    ring
  let H : (G → ℝ) → ℝ := fun x => 1 - ∑ j : Fin KB, (∑ i : Fin KA, x (i, j)) ^ 2
  have hHc : Continuous H := by dsimp [H]; fun_prop
  have hevalm : Measurable (fun w : E => w (tau w).toNNReal) :=
    continuous_eval.measurable.comp (measurable_id.prodMk htaum.ennreal_toNNReal)
  let B : Set E := {w | eta < H (w (tau w).toNNReal)}
  have hB : MeasurableSet B := measurableSet_lt measurable_const (hHc.measurable.comp hevalm)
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
  let eps : ℝ≥0∞ := ((2 * T : ℝ≥0) : ℝ≥0∞)
  have heps0 : eps ≠ 0 := by
    change ((2 * T : ℝ≥0) : ℝ≥0∞) ≠ 0
    exact_mod_cast (ne_of_gt (mul_pos (by norm_num : (0 : ℝ≥0) < 2) hT))
  have hepst : eps ≠ ⊤ := ENNReal.coe_ne_top
  let C : Set E := {w | eps ≤ theta w}
  have hC : MeasurableSet C := measurableSet_le measurable_const hthetam
  have htail : P C ≤ ENNReal.ofReal (K / (2 * (T : ℝ))) := by
    have hm := meas_ge_le_lintegral_div (μ := P.map V)
      measurable_wfFirstBoundaryTime.aemeasurable heps0 hepst
    have he : (P.map V) {v | eps ≤ wfFirstBoundaryTime v} = P C := by
      rw [Measure.map_apply hVc.measurable (measurableSet_le measurable_const
        measurable_wfFirstBoundaryTime)]
      rfl
    rw [he] at hm
    calc
      _ ≤ (∫⁻ v, wfFirstBoundaryTime v ∂P.map V) / eps := hm
      _ ≤ ENNReal.ofReal K / eps := by gcongr; exact hMean hscalar
      _ = ENNReal.ofReal (K / (2 * (T : ℝ))) := by
        rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast
          (mul_pos (by norm_num : (0 : ℝ≥0) < 2) hT))]
        congr 1
        simp [eps]
  let A : Set E := {w | ∃ s : ℝ≥0, s ≤ T ∧ eta / 2 < Z (w s)}
  have hrun : P A ≤ ENNReal.ofReal
      (rho * (T : ℝ) * Real.exp ((2 * |sigma| + rho) * (T : ℝ)) / (2 * eta)) := by
    have hh := twoLocus_founder_running_leakage_probability_le hRho hP hFounder T
      (show 0 < eta / 2 by positivity)
    have he : (4 : ℝ) * (eta / 2) = 2 * eta := by ring
    simpa only [he] using hh
  have hsub : (F ∩ B) ≤ᵐ[P] (A ∪ C) := by
    filter_upwards [hP.2.2.1, hfinite, hsuccess] with w hw hf hs
    rintro ⟨hFw, hBw⟩
    by_cases ht : (tau w).toNNReal ≤ T
    · have hHle := hterminal (w (tau w).toNNReal) (hw _) (hs hFw)
      have hz : eta / 2 < Z (w (tau w).toNNReal) := by
        change eta < H (w (tau w).toNNReal) at hBw
        linarith only [hBw, hHle]
      exact Or.inl ⟨(tau w).toNNReal, ht, hz⟩
    · apply Or.inr
      change eps ≤ theta w
      have hn : T < (tau w).toNNReal := lt_of_not_ge ht
      rw [hclock] at hn
      have hnt : 2 * T ≤ (theta w).toNNReal := by nlinarith only [hn]
      rw [← ENNReal.coe_toNNReal hf]
      exact ENNReal.coe_le_coe.mpr hnt
  have hnum : P (F ∩ B) ≤ ENNReal.ofReal
      (rho * (T : ℝ) * Real.exp ((2 * |sigma| + rho) * (T : ℝ)) / (2 * eta) +
        K / (2 * (T : ℝ))) := by
    calc
      _ ≤ P (A ∪ C) := measure_mono_ae hsub
      _ ≤ P A + P C := measure_union_le _ _
      _ ≤ _ := add_le_add hrun htail
      _ = _ := (ENNReal.ofReal_add (by positivity) (by positivity)).symm
  change (ProbabilityTheory.cond P F) B ≤ _
  rw [ProbabilityTheory.cond_apply hF, hmass]
  calc
    _ ≤ (ENNReal.ofReal p)⁻¹ * ENNReal.ofReal
        (rho * (T : ℝ) * Real.exp ((2 * |sigma| + rho) * (T : ℝ)) / (2 * eta) +
          K / (2 * (T : ℝ))) := by gcongr
    _ = _ := by
      rw [← ENNReal.div_eq_inv_mul, ENNReal.ofReal_div_of_pos hp]

end Rhone.Diffusion
