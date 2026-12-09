/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Weak convergence through measurable path approximations -/

@[expose] public section

namespace Rhone.MarkovChain

open Filter MeasureTheory Topology

variable {Ω Y : Type*} [MeasurableSpace Ω] [MetricSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] [Nonempty Y]

theorem tendsto_map_probabilityMeasure_of_approximation
    (μ : ℕ → ProbabilityMeasure Ω) (ν : ProbabilityMeasure Ω)
    (F : Ω → Y) (G : ℕ → Ω → Y) (hF : Measurable F) (hG : ∀ j, Measurable (G j))
    (hGconv : ∀ j, Tendsto (fun N => (μ N).map (G j)) atTop (𝓝 (ν.map (G j))))
    (hD : ∀ j, Tendsto (fun N => ∫ x, dist (F x) (G j x) ∂(μ N).toMeasure) atTop
      (𝓝 (∫ x, dist (F x) (G j x) ∂ν.toMeasure)))
    (hDint : ∀ j N, Integrable (fun x => dist (F x) (G j x)) (μ N).toMeasure)
    (hDνint : ∀ j, Integrable (fun x => dist (F x) (G j x)) ν.toMeasure)
    (hDlim : Tendsto (fun j => ∫ x, dist (F x) (G j x) ∂ν.toMeasure) atTop (𝓝 0)) :
    Tendsto (fun N => (μ N).map F) atTop (𝓝 (ν.map F)) := by
  apply tendsto_iff_forall_lipschitz_integral_tendsto.2
  rintro f ⟨C, hC⟩ ⟨L, hL⟩
  have hf : Measurable f := hL.continuous.measurable
  let d (j : ℕ) (p : ProbabilityMeasure Ω) := ∫ x, dist (F x) (G j x) ∂p.toMeasure
  let e (H : Ω → Y) (p : ProbabilityMeasure Ω) := ∫ x, f (H x) ∂p.toMeasure
  have hmaps (p : ProbabilityMeasure Ω) (H : Ω → Y) (hH : Measurable H) :
      (∫ y, f y ∂(p.map H).toMeasure) = e H p :=
    integral_map hH.aemeasurable hf.aestronglyMeasurable
  simp_rw [hmaps _ _ hF]
  have hint (p : ProbabilityMeasure Ω) (H : Ω → Y) (hH : Measurable H) :
      Integrable (fun x => f (H x)) p.toMeasure := by
    let y₀ : Y := Classical.choice inferInstance
    refine Integrable.mono' (integrable_const (C + ‖f y₀‖))
      (hf.comp hH).aestronglyMeasurable <| Eventually.of_forall fun x => ?_
    calc
      ‖f (H x)‖ ≤ dist (f (H x)) (f y₀) + ‖f y₀‖ := by
        simpa only [dist_zero_right] using dist_triangle (f (H x)) (f y₀) 0
      _ ≤ C + ‖f y₀‖ := by linarith [hC (H x) y₀]
  have hnear (p : ProbabilityMeasure Ω) (j : ℕ)
      (hdi : Integrable (fun x => dist (F x) (G j x)) p.toMeasure) :
      dist (e F p) (e (G j) p) ≤ (L : ℝ) * d j p := by
    simp only [dist_eq_norm, e, d, ← integral_sub (hint p F hF) (hint p (G j) (hG j)),
      ← integral_const_mul]
    exact norm_integral_le_of_norm_le (hdi.const_mul _) (Eventually.of_forall fun x =>
      by simpa only [dist_eq_norm] using hL.dist_le_mul (F x) (G j x))
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  let l := (L : ℝ) + 1
  have hl : 0 < l := by dsimp [l]; positivity
  let δ := ε / (8 * l)
  have hδ : 0 < δ := div_pos hε (mul_pos (by norm_num) hl)
  obtain ⟨j, hj⟩ := (hDlim.eventually_lt_const hδ).exists
  have hdN : ∀ᶠ N in atTop, d j (μ N) < 2 * δ := by
    apply (hD j).eventually_lt_const
    exact hj.trans (by linarith)
  have heN := ((tendsto_iff_forall_lipschitz_integral_tendsto.1 (hGconv j))
    f ⟨C, hC⟩ ⟨L, hL⟩)
  simp_rw [hmaps _ _ (hG j)] at heN
  filter_upwards [hdN, (Metric.tendsto_nhds.1 heN) (ε / 2) (half_pos hε)] with N hn he
  have h1 : dist (e F (μ N)) (e (G j) (μ N)) ≤ l * (2 * δ) :=
    (hnear (μ N) j (hDint j N)).trans (mul_le_mul (by dsimp [l]; linarith)
      hn.le (integral_nonneg fun _ => dist_nonneg) hl.le)
  have h2 : dist (e (G j) ν) (e F ν) ≤ l * δ := by
    rw [dist_comm]
    exact (hnear ν j (hDνint j)).trans (mul_le_mul (by dsimp [l]; linarith)
      hj.le (integral_nonneg fun _ => dist_nonneg) hl.le)
  have hεl : l * δ = ε / 8 := by dsimp [δ]; field_simp
  calc
    _ ≤ dist (e F (μ N)) (e (G j) (μ N)) + dist (e (G j) (μ N)) (e F ν) := dist_triangle _ _ _
    _ ≤ dist (e F (μ N)) (e (G j) (μ N)) +
        (dist (e (G j) (μ N)) (e (G j) ν) + dist (e (G j) ν) (e F ν)) := by
      gcongr
      exact dist_triangle _ _ _
    _ < ε := by linarith

end Rhone.MarkovChain
