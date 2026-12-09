/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.SpatialLambdaFlemingViot.ContinuumAllRegional

/-! # The impact–ball-volume criterion on the compact torus -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace Rhone.Probability.SpatialLambda

private theorem measure_ball_eq_origin {X : Type*} [NormedAddCommGroup X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] (μ : Measure X) [IsAddLeftInvariant μ]
    (x : X) (r : ℝ) : μ (Metric.ball x r) = μ (Metric.ball 0 r) := by
  have hh : (fun z : X ↦ x + z) ⁻¹' Metric.ball x r = Metric.ball 0 r := by
    ext z
    simp [Metric.mem_ball, dist_eq_norm]
  rw [← hh, measure_preimage_add]

theorem lintegral_hit_torusEventLaw (d : ℕ) (T : ℝ) [Fact (0 < T)]
    (marks : Measure (Set.Ioi (0 : ℝ) × Set.Icc (0 : ℝ) 1)) [SigmaFinite marks]
    (x : Torus d T) :
    (∫⁻ e, ENNReal.ofReal (hit e x) ∂torusEventLaw d T marks) =
      ∫⁻ q, ENNReal.ofReal q.2.val * torusCenterLaw d T (Metric.ball 0 q.1.val) ∂marks := by
  have hm : Measurable (fun e : EventSpec (Torus d T) ↦ ENNReal.ofReal (hit e x)) :=
    (measurable_hit_comp measurable_id measurable_const).ennreal_ofReal
  rw [torusEventLaw, lintegral_prod_symm' _ hm]
  apply lintegral_congr
  intro q
  have hf : (fun c : Torus d T ↦ ENNReal.ofReal (hit (c,q) x)) =
      (Metric.ball x q.1.val).indicator (fun _ ↦ ENNReal.ofReal q.2.val) := by
    funext c
    have hc : x ∈ eventBall (c,q) ↔ c ∈ Metric.ball x q.1.val := by
      change dist x c < q.1.val ↔ dist c x < q.1.val
      rw [dist_comm]
    by_cases h : c ∈ Metric.ball x q.1.val
    · simp [hit, h, hc.mpr h]
    · have hx : x ∉ eventBall (c,q) := fun hc0 ↦ h (hc.mp hc0)
      simp [hit, h, hx]
  rw [hf, lintegral_indicator_const Metric.isOpen_ball.measurableSet]
  have hvol : torusCenterLaw d T (Metric.ball x q.1.val) =
      torusCenterLaw d T (Metric.ball 0 q.1.val) := by
    unfold torusCenterLaw
    rw [Measure.smul_apply, Measure.smul_apply, measure_ball_eq_origin]
  rw [hvol]

instance torusEventLaw_sigmaFinite (d : ℕ) (T : ℝ) [Fact (0 < T)]
    (marks : Measure (Set.Ioi (0 : ℝ) × Set.Icc (0 : ℝ) 1)) [SigmaFinite marks] :
    SigmaFinite (torusEventLaw d T marks) := by
  unfold torusEventLaw
  infer_instance

set_option maxHeartbeats 400000 in
theorem exists_torusAllRegional_cylindricalLimit (d : ℕ) (T : ℝ) [Fact (0 < T)]
    (marks : Measure (Set.Ioi (0 : ℝ) × Set.Icc (0 : ℝ) 1)) [SigmaFinite marks] (hm : marks ≠ 0)
    (himpact : (∫⁻ q, ENNReal.ofReal q.2.val * torusCenterLaw d T (Metric.ball 0 q.1.val) ∂marks) < ∞)
    (p : Torus d T → ℝ) (hp : Measurable p) (hp01 : ∀ x, p x ∈ Set.Icc 0 1) :
    ∃! L : ProbabilityMeasure
        (PhysicalRegionalCube (RegionalObservation (Torus d T)) (Torus d T) (torusHaar d T)),
      ∀ J : Finset (RegionalObservation (Torus d T)), Tendsto
        (fun n : ℕ ↦ physicalNamedRegionalGrid (torusHaar d T)
          (finiteSpatialIntensityRestriction (torusEventLaw d T marks) n)
          (physicalProfileOfDensity (torusHaar d T) p hp hp01) J) atTop (𝓝 (L.map J.restrict)) := by
  have hν : torusEventLaw d T marks ≠ 0 := by
    intro h
    apply hm
    apply Measure.measure_univ_eq_zero.mp
    have hu : torusEventLaw d T marks Set.univ = marks Set.univ := by
      have he : (Set.univ : Set (EventSpec (Torus d T))) = Set.univ ×ˢ Set.univ :=
        Set.univ_prod_univ.symm
      rw [he, torusEventLaw, Measure.prod_prod, measure_univ, one_mul]
    rw [← hu, h]
    simp
  have _ : Nonempty (EventSpec (Torus d T)) :=
    ⟨(0,⟨1,zero_lt_one⟩,⟨0,le_rfl,zero_le_one⟩)⟩
  exact exists_physicalAllRegional_cylindricalLimit (torusHaar d T) (torusEventLaw d T marks)
    hν _ himpact (fun x ↦ (lintegral_hit_torusEventLaw d T marks x).le) p hp hp01

end Rhone.Probability.SpatialLambda
