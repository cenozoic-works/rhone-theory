/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.Selection.GenicPathLimit
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Observations at convergent times in a Wright–Fisher frequency path -/

@[expose] public section
namespace Rhone.Diffusion

open MeasureTheory Filter Topology MarkovChain
open scoped NNReal BoundedContinuousFunction

theorem integral_eval_at_moving_times {P : ProbabilityMeasure C(ℝ≥0,ℝ)}
    (Ps : ℕ → ProbabilityMeasure C(ℝ≥0,ℝ)) (hp : Tendsto Ps atTop (𝓝 P))
    (t : ℕ → ℝ≥0) {u : ℝ≥0} (ht : Tendsto t atTop (𝓝 u)) (f : ℝ →ᵇ ℝ) :
    Tendsto (fun n => ∫ w, f (w (t n)) ∂(Ps n : Measure C(ℝ≥0,ℝ))) atTop
      (𝓝 (∫ w, f (w u) ∂(P:Measure C(ℝ≥0,ℝ)))) := by
  let F : (C(ℝ≥0,ℝ) × ℝ≥0) →ᵇ ℝ :=
    ⟨⟨fun p => f (p.1 p.2), f.continuous.comp continuous_eval⟩,
      ⟨f.map_bounded'.choose, fun _ _ => f.map_bounded'.choose_spec _ _⟩⟩
  have h (Q : ProbabilityMeasure C(ℝ≥0,ℝ)) (v : ℝ≥0) :
      (∫ p, F p ∂(Q.prod (diracProba v) : Measure _)) = ∫ w, f (w v) ∂(Q : Measure C(ℝ≥0,ℝ)) := by
    change (∫ p, F p ∂(Q : Measure _).prod (Measure.dirac v)) = _
    rw [Measure.prod_dirac]
    exact integral_map measurable_prodMk_right.aemeasurable F.continuous.measurable.aestronglyMeasurable
  have hQ := (ProbabilityMeasure.continuous_prod.tendsto (P,diracProba u)).comp
    (hp.prodMk_nhds ((continuous_diracProba.tendsto u).comp ht))
  have hF := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hQ) F
  simp only [Function.comp_apply] at hF
  simpa only [h] using hF

theorem wfGenic_generation_observation_tendsto (σ : ℝ) (i : ∀ N : ℕ, Fin (N+1)) {x : ℝ}
    (hi : Tendsto (fun N => wfGridShare (i N)) atTop (𝓝 x))
    {P : ProbabilityMeasure C(ℝ≥0,ℝ)} (hP : IsWrightFisherSelectionMutationDiffusionLaw σ 0 0 x P)
    (m : ℕ → ℕ) {u : ℝ≥0} (ht : Tendsto (fun N : ℕ => (m N : ℝ≥0)/N) atTop (𝓝 u))
    (f : ℝ →ᵇ ℝ) :
    Tendsto (fun N => (wfSelectedChain N (σ/N)).expectN (m N) (fun j => f (wfGridShare j)) (i N))
      atTop (𝓝 (∫ w, f (w u) ∂(P:Measure C(ℝ≥0,ℝ)))) := by
  let Ps N := chainPathLaw (wfSelectedChain N (σ/N)) (fun j => wfGridShare j) (N:ℝ) (i N)
  have h := integral_eval_at_moving_times Ps (wfGenic_interpolatedPathLaw_tendsto σ i hi hP) _ ht f
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  let v : ℝ≥0 := (m N : ℝ≥0)/N
  let F (w : C(ℝ≥0,ℝ)) := f (w v)
  have hF : Continuous F := f.continuous.comp (continuous_eval_const v)
  have he := integral_chainPathLaw (wfSelectedChain N (σ/N)) (fun j => wfGridShare j) (N:ℝ) (i N) hF
  change (∫ w, F w ∂(Ps N : Measure _)) = _
  rw [he,← (wfSelectedChain N (σ/N)).integral_eval (m N) (fun j => f (wfGridShare j)) (i N)]
  apply integral_congr_ae
  filter_upwards with ω
  dsimp only [F]
  rw [rescaledPath_apply]
  have hn : (N:ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  have hv : (N:ℝ)*(v:ℝ) = m N := by
    simp only [v,NNReal.coe_div,NNReal.coe_natCast]
    field_simp
  rw [hv,interpolate_natCast]

end Rhone.Diffusion
