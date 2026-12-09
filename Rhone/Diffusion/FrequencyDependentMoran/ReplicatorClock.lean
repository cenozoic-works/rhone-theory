/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.FrequencyDependentMoran.PayoffDrift
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.MonotoneContinuity

/-! # A positive global clock for the payoff Moran limit -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Filter Topology Set Probability
open scoped NNReal

/-- Source: traulsen2005, “dynamic-rescaling paragraph after eq. (11)”; traulsen2005, p. 2. -/
theorem moranAdjustedODE_exists_standardClock
    {w a b c d : ℝ} (h : moranPayoffAdmissible w a b c d)
    (γ : C(ℝ≥0, ℝ))
    (hγmem : ∀ t : ℝ≥0, γ t ∈ Icc (0 : ℝ) 1)
    (hγ : ∀ t : ℝ≥0,
      γ t = γ 0 + ∫ u in (0 : ℝ)..(t : ℝ),
        moranAdjustedDrift w a b c d (γ u.toNNReal)) :
    ∃ α : ℝ≥0 ≃o ℝ≥0,
      α 0 = 0 ∧
      (∀ t : ℝ≥0,
        (α t : ℝ) = ∫ u in (0 : ℝ)..(t : ℝ),
          w / moranMeanFitness w a b c d (γ u.toNNReal)) ∧
      (∃ z : C(ℝ≥0, ℝ),
        (∀ v : ℝ≥0, z v = γ (α.symm v)) ∧
        (∀ v : ℝ≥0, z v ∈ Icc (0 : ℝ) 1) ∧
        (∀ v : ℝ≥0,
          z v = γ 0 + ∫ u in (0 : ℝ)..(v : ℝ),
            moranReplicatorField a b c d (z u.toNNReal))) := by
  classical
  have hw : 0 < w := h.1
  have hFpos : ∀ y ∈ Icc (0 : ℝ) 1, 0 < moranMeanFitness w a b c d y := by
    intro y hy
    have hid : moranMeanFitness w a b c d y =
        (1 - w + w * a) * y ^ 2 +
        ((1 - w + w * b) + (1 - w + w * c)) * (y * (1 - y)) +
        (1 - w + w * d) * (1 - y) ^ 2 := by unfold moranMeanFitness; ring
    rw [hid]
    have hcross := mul_nonneg (add_nonneg h.2.2.2.1 h.2.2.2.2)
      (mul_nonneg hy.1 (sub_nonneg.mpr hy.2))
    by_cases hz : y = 0
    · simpa [hz] using h.2.2.1
    · have hp := mul_pos h.2.1 (sq_pos_of_ne_zero hz)
      have hn := mul_nonneg h.2.2.1.le (sq_nonneg (1 - y))
      linarith
  have hFc : Continuous (moranMeanFitness w a b c d) := by
    unfold moranMeanFitness
    fun_prop
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hFc.continuousOn (s := Icc (0 : ℝ) 1))
  let rate : ℝ → ℝ := fun u => w / moranMeanFitness w a b c d (γ u.toNNReal)
  have hratepos : ∀ u, 0 < rate u := fun u => div_pos hw (hFpos _ (hγmem _))
  have hratec : Continuous rate :=
    continuous_const.div (hFc.comp (γ.continuous.comp continuous_real_toNNReal))
      (fun u => (hFpos _ (hγmem _)).ne')
  let c₀ : ℝ := w / (|B| + 1)
  have hc₀ : 0 < c₀ := div_pos hw (by positivity)
  have hratelb : ∀ u, c₀ ≤ rate u := by
    intro u
    apply div_le_div_of_nonneg_left hw.le (hFpos _ (hγmem _))
    have hb := hB _ (hγmem u.toNNReal)
    exact (le_abs_self _).trans (hb.trans ((le_abs_self B).trans (by linarith)))
  let clock : ℝ → ℝ := fun t => ∫ u in (0 : ℝ)..t, rate u
  have hclock0 : clock 0 = 0 := by simp [clock]
  have hclockd : ∀ v, HasDerivAt clock (rate v) v := fun v =>
    intervalIntegral.integral_hasDerivAt_right (hratec.intervalIntegrable _ _)
      hratec.aestronglyMeasurable.stronglyMeasurableAtFilter hratec.continuousAt
  have hclockc : Continuous clock := continuous_iff_continuousAt.mpr
    (fun v => (hclockd v).continuousAt)
  have hclockmono : StrictMono clock := strictMono_of_hasDerivAt_pos hclockd hratepos
  have hclockNN : ∀ t : ℝ≥0, 0 ≤ clock t := fun t =>
    hclock0 ▸ hclockmono.monotone (show (0 : ℝ) ≤ t from t.2)
  have hclocklb : ∀ t : ℝ, 0 ≤ t → c₀ * t ≤ clock t := by
    intro t ht
    calc
      c₀ * t = ∫ _u in (0 : ℝ)..t, c₀ := by simp [mul_comm]
      _ ≤ clock t := intervalIntegral.integral_mono_on ht intervalIntegrable_const
        (hratec.intervalIntegrable _ _) (fun u _ => hratelb u)
  let ac : ℝ≥0 → ℝ≥0 := fun t => ⟨clock t, hclockNN t⟩
  have hacmono : StrictMono ac := fun s t hst => hclockmono hst
  have hacsurj : Function.Surjective ac := by
    intro v
    let T : ℝ := (v : ℝ) / c₀
    have hT : 0 ≤ T := div_nonneg v.2 hc₀.le
    have hvT : (v : ℝ) ≤ clock T := by
      have he : c₀ * T = v := by dsimp [T]; field_simp
      rw [← he]
      exact hclocklb T hT
    obtain ⟨u, hu, huf⟩ := intermediate_value_Icc hT hclockc.continuousOn
      (show (v : ℝ) ∈ Icc (clock 0) (clock T) from ⟨by simp [hclock0], hvT⟩)
    refine ⟨⟨u, hu.1⟩, ?_⟩
    apply Subtype.ext
    exact huf
  let α : ℝ≥0 ≃o ℝ≥0 := StrictMono.orderIsoOfSurjective ac hacmono hacsurj
  have hα : ∀ t : ℝ≥0, (α t : ℝ) = clock t := fun t => rfl
  have hα0 : α 0 = 0 := Subtype.ext hclock0
  let z : C(ℝ≥0, ℝ) := ⟨fun v => γ (α.symm v), γ.continuous.comp α.symm.continuous⟩
  have hzinv : ∀ u : ℝ≥0, z (α u) = γ u := fun u => by simp [z]
  have hcomp : ∀ u : ℝ, 0 ≤ u → z ((clock u).toNNReal) = γ u.toNNReal := by
    intro u hu
    have hu' : (α u.toNNReal : ℝ) = clock u := by simpa [Real.coe_toNNReal _ hu] using hα u.toNNReal
    have he : (clock u).toNNReal = α u.toNNReal := by rw [← hu']; simp
    rw [he, hzinv]
  refine ⟨α, hα0, hα, z, (fun _ => rfl), (fun v => hγmem _), ?_⟩
  intro v
  let T : ℝ≥0 := α.symm v
  have hsub := intervalIntegral.integral_comp_mul_deriv
    (a := (0 : ℝ)) (b := (T : ℝ)) (f := clock) (f' := rate)
    (g := fun u : ℝ => moranReplicatorField a b c d (z u.toNNReal))
    (fun u _ => hclockd u) hratec.continuousOn
    (by unfold moranReplicatorField; fun_prop)
  have hCT : clock T = v := by
    rw [← hα T]
    exact congrArg NNReal.toReal (α.apply_symm_apply v)
  rw [hclock0, hCT] at hsub
  have hInt : (∫ u in (0 : ℝ)..(T : ℝ), moranAdjustedDrift w a b c d (γ u.toNNReal)) =
      ∫ u in (0 : ℝ)..(T : ℝ),
        (moranReplicatorField a b c d (z (clock u).toNNReal)) * rate u := by
    apply intervalIntegral.integral_congr
    intro u hu
    have hu0 : 0 ≤ u := (uIcc_of_le T.2 ▸ hu).1
    change moranAdjustedDrift w a b c d (γ u.toNNReal) =
      moranReplicatorField a b c d (z (clock u).toNNReal) * rate u
    rw [hcomp u hu0]
    unfold moranAdjustedDrift rate
    rw [clampUnit_of_mem (hγmem u.toNNReal)]
    ring
  have heq := hγ T
  rw [hInt] at heq
  change γ T = γ 0 + _
  rw [← hsub]
  exact heq

end Rhone.Diffusion
