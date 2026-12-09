/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/

module

public import Rhone.Diffusion.Hitchhiking.TerminalMarkerRareFounder
public import Rhone.Diffusion.PathSpace.TerminalObservableWeakConvergence

/-! # Actual terminal-marker law under a simultaneous rare-founder scaling. -/

@[expose] public section
namespace Rhone.Diffusion
open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped NNReal ENNReal BoundedContinuousFunction

theorem twoLocus_successful_terminal_marker_weak_rare_founder :
    let sigma : ℝ → ℝ := fun p => (p ^ 64)⁻¹
    ∃ P : ℝ → Fin 2 → ProbabilityTheory.Kernel (ℝ × ℝ)
        C(ℝ≥0, Fin 2 × Fin 2 → ℝ),
      (∀ p : ℝ, p ∈ Set.Ioo (0 : ℝ) (1 / 2) →
      (∀ i : Fin 2, ProbabilityTheory.IsMarkovKernel (P p i)) ∧
      (∀ c : ℝ, 0 ≤ c → ∀ q : ℝ, q ∈ Set.Icc p (1 - p) →
      let background : Fin 2 → ℝ := fun i =>
        if i = 0 then q / (1 - p) else (1 - q) / (1 - p)
      ∀ i : Fin 2,
      IsProbabilityMeasure (P p i (c, q)) ∧
      (∀ᵐ w ∂P p i (c, q), w 0 = fun g : Fin 2 × Fin 2 =>
        ![![p, 0], ![(1 - p) * (1 - background i), (1 - p) * background i]] g.1 g.2) ∧
      (∀ᵐ w ∂P p i (c, q), ∀ t : ℝ≥0, w t ∈ gameteSimplex 2 2) ∧
      (∀ f : MvPolynomial (Fin 2 × Fin 2) ℝ,
        ∀ s t : ℝ≥0, s ≤ t →
        ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s) →
        ∀ h : (Fin k → Fin 2 × Fin 2 → ℝ) →ᵇ ℝ,
          (∫ w, (MvPolynomial.eval (w t) f - MvPolynomial.eval (w s) f -
            ∫ u in (s : ℝ)..t, MvPolynomial.eval (w u.toNNReal)
              (twoLocusGenerator 0 0 (c * sigma p)
                (fun _ : Fin 2 => (1 / 2 : ℝ)) (fun _ : Fin 2 => (1 / 2 : ℝ))
                (0 : Fin 2) (sigma p) f)) * h (fun j => w (r j)) ∂P p i (c, q)) = 0))) ∧
      let B : (Fin 2 × Fin 2 → ℝ) → ℝ := fun z => ∑ a : Fin 2, z (a, 1)
      let tau : C(ℝ≥0, Fin 2 × Fin 2 → ℝ) → ℝ≥0∞ := fun w =>
        wfFirstBoundaryTime (twoLocusFavoredHalfPath (0 : Fin 2) w) / (2 : ℝ≥0∞)
      let Q : ℝ → Fin 2 → ℝ → ℝ → Measure C(ℝ≥0, Fin 2 × Fin 2 → ℝ) :=
        fun p i c q => ProbabilityTheory.cond (P p i (c, q))
          ((twoLocusFavoredHalfPath (KB := 2) (0 : Fin 2)) ⁻¹' wfFirstOneBeforeZero)
      let X : Fin 2 → C(ℝ≥0, Fin 2 × Fin 2 → ℝ) → ℝ := fun i w =>
        if i = 0 then B (w (tau w).toNNReal) else 1 - B (w (tau w).toNNReal)
      let target : Fin 2 → ℝ → ℝ → ℝ := fun i u q =>
        if i = 0 then q * (1 - Real.exp (-u)) else q + (1 - q) * Real.exp (-u)
      ∀ u : ℝ, 0 ≤ u → ∀ q : ℝ, q ∈ Set.Ioo (0 : ℝ) 1 → ∀ i : Fin 2,
        (∀ p : ℝ, p ∈ Set.Ioo (0 : ℝ) (1 / 2) → q ∈ Set.Icc p (1 - p) →
          IsProbabilityMeasure (Q p i (u / Real.log (1 / p)) q)) ∧
        ∀ f : ℝ →ᵇ ℝ,
          (∀ p : ℝ, p ∈ Set.Ioo (0 : ℝ) (1 / 2) → q ∈ Set.Icc p (1 - p) →
            Integrable (fun w => f (X i w)) (Q p i (u / Real.log (1 / p)) q)) ∧
          Filter.Tendsto
            (fun p : ℝ => ∫ w, f (X i w) ∂Q p i (u / Real.log (1 / p)) q)
            (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) (nhds (f (target i u q))) := by
  intro sigma
  classical
  let P := twoLocus_successful_terminal_marker_L2_rare_founder.choose
  have hTL := twoLocus_successful_terminal_marker_L2_rare_founder.choose_spec
  refine ⟨P,hTL.1,?_⟩
  intro B tau Q X target u hu q hq i
  have hConcentration := hTL.2 u hu q hq i
  let V : C(ℝ≥0,Fin 2 × Fin 2 → ℝ) → C(ℝ≥0,ℝ) :=
    twoLocusFavoredHalfPath (0 : Fin 2)
  have hVm : Measurable V := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    exact (MvPolynomial.continuous_eval (margA (KB := 2) (0 : Fin 2))).measurable.comp
      (ContinuousMap.measurable_eval ((1/2 : ℝ≥0)*t))
  have hTau : Measurable tau := (measurable_wfFirstBoundaryTime.comp hVm).div_const 2
  have hBm : Measurable B := by dsimp only [B]; fun_prop
  have hZm : Measurable (fun w : C(ℝ≥0,Fin 2 × Fin 2 → ℝ) => B (w (tau w).toNNReal)) :=
    hBm.comp (continuous_eval.measurable.comp (measurable_id.prodMk hTau.ennreal_toNNReal))
  have hXm : Measurable (X i) := by
    by_cases hi : i = 0
    · simpa only [X,ite_eq_left hi] using hZm
    · simp only [X,ite_eq_right hi]
      convert measurable_const.sub hZm using 1
  refine ⟨fun p hp hqp => (hConcentration.1 p hp hqp).1,?_⟩
  intro f
  refine ⟨?_,?_⟩
  · intro p hp hqp
    let : IsProbabilityMeasure (Q p i (u/Real.log (1/p)) q) :=
      (hConcentration.1 p hp hqp).1
    exact Integrable.of_bound (f.continuous.comp_aestronglyMeasurable hXm.aestronglyMeasurable)
      ‖f‖ (Eventually.of_forall fun w => f.norm_coe_le_norm (X i w))
  · let l := nhdsWithin (0 : ℝ) (Ioi (0 : ℝ))
    have hP : Tendsto (fun p : ℝ => p) l (nhds (0 : ℝ)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have h0 : ∀ᶠ p : ℝ in l, 0 < p := self_mem_nhdsWithin
    have hHalf : ∀ᶠ p : ℝ in l, p < 1/2 := hP.eventually (gt_mem_nhds (by norm_num))
    have hLeft : ∀ᶠ p : ℝ in l, p < q := hP.eventually (gt_mem_nhds hq.1)
    have hRight : ∀ᶠ p : ℝ in l, p < 1-q :=
      hP.eventually (gt_mem_nhds (sub_pos.mpr hq.2))
    apply integral_boundedContinuous_tendsto_of_L2_concentration ℝ
      C(ℝ≥0,Fin 2 × Fin 2 → ℝ) l
      (fun p => Q p i (u/Real.log (1/p)) q) (fun _ => X i) (target i u q) _
      hConcentration.2 f
    filter_upwards [h0,hHalf,hLeft,hRight] with p hp0 hpHalf hpq hpq'
    have h := hConcentration.1 p ⟨hp0,hpHalf⟩ ⟨hpq.le,by linarith⟩
    exact ⟨h.1,hXm.aestronglyMeasurable,h.2⟩

end Rhone.Diffusion
