/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Rhone.Diffusion.Hitchhiking.SuccessfulTerminal
public import Rhone.Diffusion.KimuraScaleFactor
public import Rhone.Diffusion.Hitchhiking.FounderScore
public import Rhone.Diffusion.Boundary.ContinuousCylinderMaximal

/-!
# Uniform successful terminal marker bound from recombination -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory MvPolynomial Filter Topology Set
open scoped NNReal ENNReal BoundedContinuousFunction

theorem twoLocus_successful_terminal_marker_probability_le_recombination
    (sigma : ℝ)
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
      (margA (KB := KB) i0))
    {eta : ℝ} (hEta : 0 < eta) :
    (ProbabilityTheory.cond P
      ((twoLocusFavoredHalfPath (KB := KB) i0) ⁻¹' wfFirstOneBeforeZero))
      {w | eta < 1 - ∑ j : Fin KB,
        (∑ i : Fin KA,
          w ((wfFirstBoundaryTime (twoLocusFavoredHalfPath i0 w) /
            (2 : ℝ≥0∞)).toNNReal) (i, j)) ^ 2} ≤
      ENNReal.ofReal
        (rho * (1 - MvPolynomial.eval (x0 : Fin KA × Fin KB → ℝ)
          (margA (KB := KB) i0)) / eta) := by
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
  obtain ⟨hκ, m, M, hm, _, hgeometry⟩ := kimuraFixationFn_geometry (sigma / 2)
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
  obtain ⟨d, hd, hfactor⟩ := kimuraFixationFn_exists_contDiff_factor (sigma / 2)
  let S : (G → ℝ) → ℝ := fun z =>
    Z z * d (Y z) + (rho / 2) * kimuraFixationFn (sigma / 2) (Y z) * (1 - Y z)
  have hScore := twoLocus_normalized_leakage_score_supermartingale
    (j0 := j0) hRho hP d hd hfactor
  have hbounded : ∀ z ∈ gameteSimplex KA KB,
      S z ∈ Set.Icc (0 : ℝ) (1 + rho / 2) := hScore.1
  have hκc := hκ.continuous
  have hdc : Continuous d := hd.continuous
  have hSc : Continuous S := by dsimp [S, Z]; fun_prop
  have hNonneg : ∀ᵐ w ∂P, ∀ t : ℝ≥0, 0 ≤ S (w t) :=
    hP.2.2.1.mono fun w hw t => (hbounded (w t) (hw t)).1
  have hInt : ∀ t : ℝ≥0, Integrable (fun w : E => S (w t)) P := by
    intro t
    apply Integrable.mono' (integrable_const (1 + rho / 2))
      (hSc.comp (continuous_eval_const t)).aestronglyMeasurable
    filter_upwards [hP.2.2.1] with w hw
    have hb := hbounded (w t) (hw t)
    change ‖S (w t)‖ ≤ 1 + rho / 2
    rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
    exact hb.2
  have hZ0 : Z (x0 : G → ℝ) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    exact hFounder j (Finset.mem_erase.mp hj).1
  let a : ℝ := (rho / 2) * p * (1 - Y (x0 : G → ℝ))
  have hStart : ∀ᵐ w ∂P, S (w 0) = a := by
    filter_upwards [hP.2.1] with w hw
    rw [hw]
    simp only [S, hZ0, zero_mul, zero_add, a, p]
  let A : Set E := {w | ∃ t : ℝ≥0, eta / 2 < S (w t)}
  have hrun : P A ≤ ENNReal.ofReal
      (rho * p * (1 - Y (x0 : G → ℝ)) / eta) := by
    have hm := cylinder_supermartingale_crossing_probability_le hP.1 S hSc a
      hNonneg hStart hInt hScore.2 (eta / 2) (by positivity)
    convert hm using 1
    congr 1
    dsimp [a]
    field_simp [ne_of_gt hp, ne_of_gt hEta]
  have hd1 : d 1 = 1 := by
    simpa only [one_mul, kimuraFixationFn_one] using hfactor 1
  have hsub : (F ∩ B) ≤ᵐ[P] A := by
    filter_upwards [hP.2.2.1, hsuccess] with w hw hs
    rintro ⟨hFw, hBw⟩
    refine ⟨(tau w).toNNReal, ?_⟩
    have he : S (w (tau w).toNNReal) = Z (w (tau w).toNNReal) := by
      simp only [S, hs hFw, kimuraFixationFn_one, hd1, mul_one, sub_self,
        mul_zero, add_zero]
    rw [he]
    have hHle := hterminal (w (tau w).toNNReal) (hw _) (hs hFw)
    change eta < H (w (tau w).toNNReal) at hBw
    linarith only [hHle, hBw]
  have hnum : P (F ∩ B) ≤ ENNReal.ofReal
      (rho * p * (1 - Y (x0 : G → ℝ)) / eta) :=
    (measure_mono_ae hsub).trans hrun
  change (ProbabilityTheory.cond P F) B ≤ _
  rw [ProbabilityTheory.cond_apply hF, hmass]
  calc
    _ ≤ (ENNReal.ofReal p)⁻¹ *
        ENNReal.ofReal (rho * p * (1 - Y (x0 : G → ℝ)) / eta) := by gcongr
    _ = ENNReal.ofReal ((rho * p * (1 - Y (x0 : G → ℝ)) / eta) / p) := by
      rw [← ENNReal.div_eq_inv_mul, ENNReal.ofReal_div_of_pos hp]
    _ = _ := by
      congr 1
      field_simp [ne_of_gt hp, ne_of_gt hEta]
      ring

end Rhone.Diffusion
