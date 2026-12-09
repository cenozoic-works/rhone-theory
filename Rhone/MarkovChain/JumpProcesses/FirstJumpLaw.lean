/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.JumpProcesses.FirstJumpEvent
public import Rhone.MarkovChain.JumpProcesses.FirstJumpClockBridge
public import Rhone.MarkovChain.JumpProcesses.QuietSetTrace

/-! # Exact first-destination probabilities of compact rate-chain paths -/

@[expose] public section

namespace Rhone.MarkovChain.RateChain

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Filter Finset
open External.RandomTrees.Skorokhod
open scoped ENNReal

variable {S : Type*} [Fintype S] [DecidableEq S]
  [MeasurableSpace S] [DiscreteMeasurableSpace S]

local notation "Ω" => (ℕ → S) × (ℕ → ℝ)

private theorem ae_jumpHoldLaw_start (R : RateChain S) (x : S) :
    ∀ᵐ p ∂R.jumpHoldLaw x, p.1 0 = x := by
  have h : ∀ᵐ p ∂R.jumpChain.pathLaw x, p 0 = x := by
    have hf : Measurable (fun p : ℕ → S => p 0) := measurable_pi_apply 0
    apply (ae_map_iff hf.aemeasurable (measurableSet_singleton x)).1
    change ∀ᵐ z ∂(R.jumpChain.toProcess.pathLaw x).map (fun p => p 0), z ∈ ({x} : Set S)
    rw [R.jumpChain.toProcess.map_eval_zero]
    exact (ae_dirac_iff (measurableSet_singleton _)).2 rfl
  exact quasiMeasurePreserving_fst.ae h

omit [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S] in
private theorem holdArrival_one (R : RateChain S) (p : Ω) :
    R.holdArrival p 1 = exponentialHold (R.rate (p.1 0)) (p.2 0) := by
  simp [holdArrival, clockArrival]

omit [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S] in
private theorem offdiag_zero_of_rate_zero (R : RateChain S) {x y : S} (hxy : x ≠ y)
    (hr : R.rate x = 0) : R.Q x y = 0 := by
  classical
  have h : R.Q x y ≤ R.rate x := by
    rw [R.rate_eq_sum]
    exact single_le_sum (fun z hz => R.off_diag_nonneg _ _ (ne_of_mem_erase hz).symm)
      (mem_erase.2 ⟨hxy.symm, mem_univ _⟩)
  exact le_antisymm (h.trans_eq hr) (R.off_diag_nonneg x y hxy)

theorem jumpHoldLaw_real_firstJumpMark (R : RateChain S) (x y : S) (hxy : x ≠ y)
    {T : ℝ} (hT : 0 ≤ T) :
    (R.jumpHoldLaw x).real {p | p.1 1 = y ∧ R.holdArrival p 1 ≤ (T : WithTop ℝ)} =
      R.Q x y * ∫ u in (0 : ℝ)..T, Real.exp (-(R.rate x * u)) := by
  let U : Set (ℕ → S) := (fun s => s 1) ⁻¹' {y}
  let V : Set ℝ := {e | exponentialHold (R.rate x) e ≤ (T : WithTop ℝ)}
  let W : Set (ℕ → ℝ) := (fun s => s 0) ⁻¹' V
  have hV : MeasurableSet V :=
    measurableSet_le (measurable_exponentialHold (R.rate x)) measurable_const
  have hSet : {p : Ω | p.1 1 = y ∧ R.holdArrival p 1 ≤ (T : WithTop ℝ)} =ᵐ[R.jumpHoldLaw x]
      U ×ˢ W := by
    filter_upwards [R.ae_jumpHoldLaw_start x] with p hp
    simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_preimage, Set.mem_singleton_iff, U, W,
      V, holdArrival_one, hp, Set.mem_ofPred_eq]
  have hMeasure : (R.jumpHoldLaw x).real {p | p.1 1 = y ∧
      R.holdArrival p 1 ≤ (T : WithTop ℝ)} = (R.jumpHoldLaw x).real (U ×ˢ W) :=
    congrArg ENNReal.toReal (measure_congr hSet)
  rw [hMeasure, jumpHoldLaw, measureReal_prod_prod]
  have hU : (R.jumpChain.pathLaw x).real U = R.jumpChain.P x y := by
    change (R.jumpChain.toProcess.pathLaw x).real ((fun p : ℕ → S => p 1) ⁻¹' {y}) = _
    rw [R.jumpChain.toProcess.pathLaw_real_eval_one_preimage x (measurableSet_singleton y)]
    exact R.jumpChain.kernel_real_singleton x y
  have hW : clockLaw.real W = (expMeasure 1).real V := by
    change clockLaw.real ((fun s : ℕ → ℝ => s 0) ⁻¹' V) = _
    rw [← map_measureReal_apply (measurable_pi_apply 0) hV]
    rw [clockLaw, Measure.infinitePi_map_eval]
  have hHold : (expMeasure 1).real V =
      R.rate x * ∫ u in (0 : ℝ)..T, Real.exp (-(R.rate x * u)) := by
    have h := integral_exponentialHold_before (R.rate_nonneg x) hT (fun _ => (1 : ℝ))
      measurable_const
    change (∫ _ in V, (1 : ℝ) ∂expMeasure 1) =
      ∫ u in (0 : ℝ)..T, (R.rate x * Real.exp (-(R.rate x * u))) * 1 at h
    simp only [mul_one, intervalIntegral.integral_const_mul] at h
    simpa only [setIntegral_const, smul_eq_mul, mul_one] using h
  rw [hU, hW, hHold]
  by_cases hr : R.rate x = 0
  · rw [hr, zero_mul, mul_zero, R.offdiag_zero_of_rate_zero hxy hr, zero_mul]
  · rw [R.jumpChain_P_of_ne hr hxy, ← mul_assoc, div_mul_cancel₀ _ hr]

variable [MetricSpace S] {T : ℝ}
  [MeasurableSpace (D T S)] [BorelSpace (D T S)]

theorem pathProbabilityMeasure_real_firstDestination (R : RateChain S)
    (x y : S) (hxy : x ≠ y) (hT : 0 < T) :
    (R.pathProbabilityMeasure x hT : Measure (D T S)).real (firstDestinationEvent hT x y) =
      R.Q x y * ∫ u in (0 : ℝ)..T, Real.exp (-(R.rate x * u)) := by
  change ((R.jumpHoldLaw x).map (R.uncappedJumpHoldPath hT id)).real
    (firstDestinationEvent hT x y) = _
  rw [map_measureReal_apply (R.measurable_uncappedJumpHoldPath hT id)
    (measurableSet_firstDestinationEvent hT x y)]
  rw [← R.jumpHoldLaw_real_firstJumpMark x y hxy hT.le]
  apply congrArg ENNReal.toReal
  apply measure_congr
  have hpos : ∀ᵐ p ∂R.jumpHoldLaw x, ∀ i, 0 < p.2 i := by
    unfold jumpHoldLaw
    exact quasiMeasurePreserving_snd.ae ae_clockLaw_pos
  have hStep : ∀ᵐ p ∂R.jumpHoldLaw x, ∀ k,
      R.jumpChain.P (p.1 k) (p.1 (k + 1)) ≠ 0 :=
    quasiMeasurePreserving_fst.ae (R.jumpChain.ae_pathLaw_step_ne_zero x)
  filter_upwards [R.ae_jumpHoldLaw_start x, hpos, hStep,
    R.ae_uncappedJumpHoldPath_observation x hT id] with p hstart hp hstep hobs
  change (R.uncappedJumpHoldPath hT id p ∈ firstDestinationEvent hT x y) =
    (p.1 1 = y ∧ R.holdArrival p 1 ≤ (T : WithTop ℝ))
  apply propext
  apply mem_firstDestinationEvent_iff_of_initial_intervals hT hxy _ _
      (R.holdArrival p 2)
  · exact (clockArrival_succ_pos (fun i => exponentialHold_pos (R.rate_nonneg _) (hp i)) 0).le
  · intro h₁
    by_cases h₂ : R.holdArrival p 2 = ⊤
    · exact h₂.symm ▸ lt_top_iff_ne_top.mpr h₁
    · exact clockArrival_strict_before_top
        (fun i => exponentialHold_pos (R.rate_nonneg _) (hp i)) (by decide : 1 < 2) h₂
  · intro h₁ hEq
    have hr : R.rate x ≠ 0 := by
      intro he
      apply h₁
      rw [R.holdArrival_one, hstart, exponentialHold, ite_eq_left he]
    exact hstep 0 (by simp [hEq, hstart, jumpChain_P, jumpMatrix, hr])
  · intro t ht
    obtain ⟨_, _, h⟩ := hobs t
    exact h x ⟨0, WithTop.coe_le_coe.mpr t.property.1, ht, hstart⟩
  · intro t h₁ h₂
    obtain ⟨_, _, h⟩ := hobs t
    exact h (p.1 1) ⟨1, h₁, h₂, rfl⟩

end Rhone.MarkovChain.RateChain
