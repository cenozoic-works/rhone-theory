/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.FlemingViot.SampledMartingale
public import Rhone.Coalescent.FlemingViot.StochasticContinuity
public import Rhone.Probability.Skorokhod.DenseCadlagIntervalModification
public import Rhone.Probability.Skorokhod.DyadicObservationGrids
public import Rhone.Probability.Skorokhod.OrderedUpcrossingEstimate

/-! # Càdlàg realizations of the neutral Λ-Fleming–Viot coordinate law -/

@[expose] public section

namespace Rhone.Coalescent

open MeasureTheory ProbabilityTheory Rhone.Probability Rhone.MarkovChain Filter Topology
open scoped NNReal ENNReal

local notation "I" => Set.Icc (0 : ℝ) 1

variable {Λ : Measure ℝ} (hΛ : Λ I ≠ ⊤) (x : I)

set_option maxHeartbeats 1200000 in
private theorem lambdaFV_dyadicCrossingTail {a b : ℝ} (hab : a < b) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ j k : ℕ,
      lambdaFVCoordinateLaw hΛ x {ω | ∃ w,
        OrderedUpcrossings (fun t => (ω t : ℝ)) (Set.range (dyadicObservationTime j)) a b w ∧
          k ≤ w.length} ≤ C * (k : ℝ≥0∞)⁻¹ := by
  let L := lambdaFVCoordinateLaw hΛ x
  let V := ENNReal.ofReal (max (1 - a) 0)
  let D := ENNReal.ofReal (b - a)
  let C := V / D + 1
  have hD₀ : D ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr hab)
  have hC₀ : C ≠ 0 := by
    have h₁ : (1 : ℝ≥0∞) ≤ C := le_add_of_nonneg_left zero_le
    exact ne_of_gt (zero_lt_one.trans_le h₁)
  have hC : C ≠ ⊤ := by
    unfold C D V
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.div_ne_top ENNReal.ofReal_ne_top hD₀, ENNReal.one_ne_top⟩
  refine ⟨C, hC, fun j k => ?_⟩
  let Y := sampleLambdaFV (dyadicObservationTime j)
  let U := upcrossings a b Y
  have hY := (martingale_sampleLambdaFV hΛ x (dyadicObservationTime j)
    (strictMono_dyadicObservationTime j)).submartingale
  have hM : Measurable U := hY.stronglyAdapted.measurable_upcrossings hab
  have hU : ∫⁻ ω, U ω ∂L ≤ C := by
    have h := hY.mul_lintegral_upcrossings_le_lintegral_pos_part a b
    have h' : (⨆ N, ∫⁻ ω, ENNReal.ofReal (posPart (Y N ω - a)) ∂L) ≤ V := by
      refine iSup_le fun N => ?_
      calc
        _ ≤ ∫⁻ _ω, V ∂L := by
          apply lintegral_mono
          intro ω
          apply ENNReal.ofReal_le_ofReal
          exact max_le_max (sub_le_sub_right (ω (dyadicObservationTime j N)).property.2 a) le_rfl
        _ = V := by simp
    have hDV : ∫⁻ ω, U ω ∂L ≤ V / D := by
      apply (ENNReal.le_div_iff_mul_le (Or.inl hD₀) (Or.inl ENNReal.ofReal_ne_top)).mpr
      rw [mul_comm]
      exact h.trans h'
    exact hDV.trans (le_add_of_nonneg_right zero_le)
  by_cases hk : k = 0
  · subst k
    simp [hC₀]
  have hk' : (k : ℝ≥0∞) ≠ 0 := by exact_mod_cast hk
  calc
    _ ≤ L {ω | (k : ℝ≥0∞) ≤ U ω} := by
      apply measure_mono
      rintro ω ⟨w, hw, hlen⟩
      exact (Nat.cast_le.mpr hlen).trans
        (le_upcrossings_of_orderedUpcrossings_in_range _ (strictMono_dyadicObservationTime j)
          (fun t ω => (ω t : ℝ)) ω hab hw)
    _ ≤ (∫⁻ ω, U ω ∂L) / (k : ℝ≥0∞) :=
      meas_ge_le_lintegral_div hM.aemeasurable hk' (ENNReal.natCast_ne_top k)
    _ ≤ C * (k : ℝ≥0∞)⁻¹ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hU (show 0 ≤ ((k : ℝ≥0∞)⁻¹) from zero_le)

private theorem ae_lambdaFV_bounded_dyadicUpcrossings :
    ∀ᵐ ω ∂lambdaFVCoordinateLaw hΛ x, ∀ a b : ℚ, a < b → ∃ n,
      ∀ w, OrderedUpcrossings (fun t => (ω t : ℝ)) dyadicObservationSet (a : ℝ) (b : ℝ) w →
        w.length < n := by
  rw [ae_all_iff]
  intro a
  rw [ae_all_iff]
  intro b
  by_cases hab : a < b
  · have hab' : (a : ℝ) < b := by exact_mod_cast hab
    obtain ⟨C, hC, hbound⟩ := lambdaFV_dyadicCrossingTail hΛ x hab'
    exact (ae_bounded_orderedUpcrossings_of_grid_bounds (lambdaFVCoordinateLaw hΛ x)
      (fun ω t => (ω t : ℝ)) monotone_dyadicObservationRange hC
      (fun _ _ hw => hw.exists_stage_of_iUnion monotone_dyadicObservationRange) hbound).mono
        fun _ hw _ => hw
  · exact Eventually.of_forall fun _ ha => (hab ha).elim

theorem exists_lambdaFVCadlagLaw :
    ∃ ν : Measure {g : ℝ≥0 → I // IsCadlag g}, IsProbabilityMeasure ν ∧
      ν.map Subtype.val = lambdaFVCoordinateLaw hΛ x := by
  have h := exists_law_on_cadlag_subtype dense_dyadicObservationSet dyadicObservationRight
    (id : (ℝ≥0 → I) → (ℝ≥0 → I)) (lambdaFVCoordinateLaw hΛ x) measurable_id
    tendsto_dyadicObservationRight (ae_lambdaFV_bounded_dyadicUpcrossings hΛ x)
    (fun t ε hε => (lambdaFVCoordinateLaw_right_stochasticallyContinuous hΛ x t ε hε).comp
      ((tendsto_dyadicObservationRight t).mono_right (nhdsWithin_mono _ Set.inter_subset_left)))
  simpa only [Measure.map_id] using h

/-- Source: bertoin_le_gall2003, §5.1, p. 278, §5.3, p. 283. -/
theorem existsUnique_lambdaFVCadlagLaw :
    ∃! ν : Measure {g : ℝ≥0 → I // IsCadlag g}, IsProbabilityMeasure ν ∧
      ν.map Subtype.val = lambdaFVCoordinateLaw hΛ x := by
  obtain ⟨ν, hν, hmap⟩ := exists_lambdaFVCadlagLaw hΛ x
  refine ⟨ν, ⟨hν, hmap⟩, ?_⟩
  intro μ hμ
  ext A hA
  obtain ⟨B, hB, rfl⟩ : ∃ B : Set (ℝ≥0 → I), MeasurableSet B ∧ Subtype.val ⁻¹' B = A := hA
  rw [← Measure.map_apply measurable_subtype_coe hB, hμ.2,
    ← Measure.map_apply measurable_subtype_coe hB, hmap]

end Rhone.Coalescent
