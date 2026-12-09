/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Statistics.SiteFrequencySpectrum.StructuredCalendarSpectrum
public import Rhone.MarkovChain.JumpProcesses.TwoEpochClockComparison

/-!
# Refutation of the unadjusted Hobolth SFS identity under varying structured census

For any finite labelled structured Kingman coalescent with positive migration and
within-deme coalescence rates, accelerating the recent demographic epoch (`a > 1`, `τ > 0`)
with constant calendar-time mutation rate `θ / 2` per lineage strictly lowers the expected
singleton count below the time-homogeneous fundamental-matrix value
`(θ / 2) * ((-S)⁻¹ *ᵥ r₁)(x)`. This refutes the calendar-time form of the infinite-sites
spectrum for structured populations of varying size, with two-deme island witnesses at `n = 2`
(samples `(0, 0)`) and `n = 3` (samples `(0, 0, 1)`).

Source: hobolth_siri_jegousse_bladt2018, sec. 3, eq. (8), pp. 15–16;
spence_kamm_song2016, Thm. 2.1, p. 3; durrett2008, sec. 4.2, Thm. 4.6. -/

@[expose] public section

namespace Rhone.Statistics.StructuredCalendarSfsRefutation

open Coalescent.Structured MarkovChain StructuredMarkedSpectrum
  StructuredCalendarReward StructuredCalendarSpectrum
open MeasureTheory Finset
open scoped NNReal ENNReal Matrix

theorem binReward_one_sampleStart {n d : ℕ} (deme : Fin n → Fin d) :
    binReward 1 (sampleStart deme) = (n : ℝ) := by
  have hFam :
      Family (sampleStart deme) =
        Finset.univ.image (fun j : Fin n => ({j} : Finset (Fin n))) := by
    unfold Family
    have hfilt :
        (Finset.univ.filter fun j : Fin n => (sampleStart deme j).isRight = true) =
          Finset.univ := by
      ext j
      simp [sampleStart]
    rw [hfilt]
    ext B
    simp [clade_start]
  have hFilt :
      (Family (sampleStart deme)).filter (fun B => B.card = 1) =
        Family (sampleStart deme) := by
    rw [hFam]
    ext B
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
      and_iff_left_iff_imp]
    rintro ⟨j, rfl⟩
    exact Finset.card_singleton j
  unfold binReward
  rw [hFilt, hFam, Finset.card_image_of_injective _ Finset.singleton_injective,
    Finset.card_univ, Fintype.card_fin]

/-- Source: hobolth_siri_jegousse_bladt2018, sec. 3, eq. (8), pp. 15–16;
spence_kamm_song2016, Thm. 2.1, p. 3. -/
theorem calendar_singleton_mean_lt_operational {n d : ℕ} (hn : 2 ≤ n)
    (M : Fin d → Fin d → ℝ) (c : Fin d → ℝ)
    (hM : ∀ a b, a ≠ b → 0 < M a b) (hc : ∀ a, 0 < c a)
    (deme : Fin n → Fin d) {a τ : ℝ} (ha : 1 < a) (hτ : 0 < τ)
    (θ : ℝ≥0) (hθ : 0 < θ) :
    let R := genealogy M c hM hc n
    let A := single n d
    let x : FinChain.Transient A := ⟨sampleStart deme, start_transient hn deme⟩
    (∫ z : Observation n d, spectrumCount 1 z.2
      ∂calendarMarkedLaw M c hM hc deme (twoEpochClock a τ)
        (twoEpochClock_measurable a τ) θ) <
      (θ : ℝ) / 2 *
        ((-R.transientGenerator A)⁻¹ *ᵥ
          fun y : FinChain.Transient A => binReward 1 y.val) x := by
  dsimp only
  let R := genealogy M c hM hc n
  let A := single n d
  let x : FinChain.Transient A := ⟨sampleStart deme, start_transient hn deme⟩
  have ha0 : 0 < a := zero_lt_one.trans ha
  rw [calendar_marked_mean M c hM hc deme (twoEpochClock a τ)
    (twoEpochClock_measurable a τ) (lt_min one_pos ha0)
    (twoEpochClock_lower ha0 hτ.le) θ 1]
  have hcx : 0 < binReward 1 (sampleStart deme) := by
    rw [binReward_one_sampleStart deme]
    exact_mod_cast (show 0 < n by omega)
  have hlt :
      (∫⁻ p, calendarBinExposure M c hM hc (twoEpochClock a τ) p 1
        ∂R.jumpHoldLaw x.val) <
        ENNReal.ofReal
          (((-R.transientGenerator A)⁻¹ *ᵥ
            fun y : FinChain.Transient A => binReward 1 y.val) x) :=
    R.lintegral_timeChangedCost_twoEpoch_lt_inverse
      (closed_single M c hM hc n) (reaches M c hM hc n) (rate_ne_zero M c hM hc)
      (binReward_nonneg 1) ha hτ x hcx
  have hnonneg :
      0 ≤ ((-R.transientGenerator A)⁻¹ *ᵥ
        fun y : FinChain.Transient A => binReward 1 y.val) x := by
    rw [← congrFun
      (R.expectedCost_eq_inverse_transientGenerator_of_closed
        (closed_single M c hM hc n) (reaches M c hM hc n) (rate_ne_zero M c hM hc)
        (binReward 1)) x]
    exact R.expectedCost_nonneg A (binReward_nonneg 1) x.val
  have hlt_real :
      (∫⁻ p, calendarBinExposure M c hM hc (twoEpochClock a τ) p 1
        ∂R.jumpHoldLaw x.val).toReal <
        ((-R.transientGenerator A)⁻¹ *ᵥ
          fun y : FinChain.Transient A => binReward 1 y.val) x := by
    rw [← ENNReal.toReal_ofReal hnonneg]
    exact (ENNReal.toReal_lt_toReal
      (hlt.trans ENNReal.ofReal_lt_top).ne ENNReal.ofReal_ne_top).mpr hlt
  have hθ2 : 0 < (θ : ℝ) / 2 := div_pos hθ two_pos
  exact mul_lt_mul_of_pos_left hlt_real hθ2

/-- Source: hobolth_siri_jegousse_bladt2018, sec. 3, eq. (8), pp. 15–16. -/
theorem calendar_singleton_mean_ne_operational {n d : ℕ} (hn : 2 ≤ n)
    (M : Fin d → Fin d → ℝ) (c : Fin d → ℝ)
    (hM : ∀ a b, a ≠ b → 0 < M a b) (hc : ∀ a, 0 < c a)
    (deme : Fin n → Fin d) {a τ : ℝ} (ha : 1 < a) (hτ : 0 < τ)
    (θ : ℝ≥0) (hθ : 0 < θ) :
    let R := genealogy M c hM hc n
    let A := single n d
    let x : FinChain.Transient A := ⟨sampleStart deme, start_transient hn deme⟩
    (∫ z : Observation n d, spectrumCount 1 z.2
      ∂calendarMarkedLaw M c hM hc deme (twoEpochClock a τ)
        (twoEpochClock_measurable a τ) θ) ≠
      (θ : ℝ) / 2 *
        ((-R.transientGenerator A)⁻¹ *ᵥ
          fun y : FinChain.Transient A => binReward 1 y.val) x :=
  (calendar_singleton_mean_lt_operational hn M c hM hc deme ha hτ θ hθ).ne

/-- Counterexample witness: two-deme symmetric island (`m = 1`, `c = 1`),
`n = 2`, same-deme sample `(0, 0)`, Schedule A (`a = 2` on `[0, 1/2)`, then `1`), `i = 1`.

Source: hobolth_siri_jegousse_bladt2018, sec. 3, eq. (8), pp. 15–16;
spence_kamm_song2016, Thm. 2.1, p. 3. -/
theorem island2_scheduleA_n2_same_deme_refutation (θ : ℝ≥0) (hθ : 0 < θ) :
    let deme : Fin 2 → Fin 2 := fun _ => 0
    let R := islandGenealogy 2 2 (by decide) 1 one_pos
    let A := single 2 2
    let x : FinChain.Transient A := ⟨sampleStart deme, start_transient (by decide) deme⟩
    (∫ z : Observation 2 2, spectrumCount 1 z.2
      ∂calendarMarkedLaw (islandM 2 1) (fun _ => 1)
        (fun a b _ => islandM_pos (by decide) one_pos a b) (fun _ => one_pos)
        deme (twoEpochClock 2 (1 / 2)) (twoEpochClock_measurable 2 (1 / 2)) θ) ≠
      (θ : ℝ) / 2 *
        ((-R.transientGenerator A)⁻¹ *ᵥ
          fun y : FinChain.Transient A => binReward 1 y.val) x :=
  calendar_singleton_mean_ne_operational (by decide) (islandM 2 1) (fun _ => 1)
    (fun a b _ => islandM_pos (by decide) one_pos a b) (fun _ => one_pos)
    (fun _ => 0) (by norm_num) (by norm_num) θ hθ

/-- Counterexample witness: two-deme symmetric island (`m = 1`, `c = 1`),
`n = 3`, mixed sample `(0, 0, 1)`, Schedule A (`a = 2` on `[0, 1/2)`, then `1`), `i = 1`.

Source: hobolth_siri_jegousse_bladt2018, sec. 3, eq. (8), pp. 15–16;
spence_kamm_song2016, Thm. 2.1, p. 3. -/
theorem island2_scheduleA_n3_mixed_deme_refutation (θ : ℝ≥0) (hθ : 0 < θ) :
    let deme : Fin 3 → Fin 2 := fun k => if k.val < 2 then 0 else 1
    let R := islandGenealogy 3 2 (by decide) 1 one_pos
    let A := single 3 2
    let x : FinChain.Transient A := ⟨sampleStart deme, start_transient (by decide) deme⟩
    (∫ z : Observation 3 2, spectrumCount 1 z.2
      ∂calendarMarkedLaw (islandM 2 1) (fun _ => 1)
        (fun a b _ => islandM_pos (by decide) one_pos a b) (fun _ => one_pos)
        deme (twoEpochClock 2 (1 / 2)) (twoEpochClock_measurable 2 (1 / 2)) θ) ≠
      (θ : ℝ) / 2 *
        ((-R.transientGenerator A)⁻¹ *ᵥ
          fun y : FinChain.Transient A => binReward 1 y.val) x :=
  calendar_singleton_mean_ne_operational (by decide) (islandM 2 1) (fun _ => 1)
    (fun a b _ => islandM_pos (by decide) one_pos a b) (fun _ => one_pos)
    (fun k => if k.val < 2 then 0 else 1) (by norm_num) (by norm_num) θ hθ

end Rhone.Statistics.StructuredCalendarSfsRefutation
