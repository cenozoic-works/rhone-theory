/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.JumpProcesses.TimeChangedReward
public import Rhone.Statistics.SiteFrequencySpectrum.StructuredMarkedSpectrum

/-! # Height and branch length under a common structured-coalescent clock -/

@[expose] public section

namespace Rhone.Statistics.StructuredCalendarReward

open Coalescent.Structured MarkovChain StructuredMarkedSpectrum MeasureTheory
open scoped NNReal ENNReal

variable {n d : ℕ}

noncomputable def heightRate (x : State n d) : ℝ≥0∞ :=
  if x ∈ single n d then 0 else 1

noncomputable def lengthRate (x : State n d) : ℝ≥0∞ :=
  if x ∈ single n d then 0 else (lineages x : ℝ≥0∞)

variable (M : Fin d → Fin d → ℝ) (c : Fin d → ℝ)
variable (hM : ∀ a b, a ≠ b → 0 < M a b) (hc : ∀ a, 0 < c a)

noncomputable def calHeight (clock : ℝ → ℝ≥0) (p : History n d) : ℝ≥0∞ :=
  (genealogy M c hM hc n).timeChangedCost clock heightRate p

noncomputable def calLength (clock : ℝ → ℝ≥0) (p : History n d) : ℝ≥0∞ :=
  (genealogy M c hM hc n).timeChangedCost clock lengthRate p

theorem calHeight_mean (hn : 2 ≤ n) (deme : Fin n → Fin d)
    (clock : ℝ → ℝ≥0) (hclock : Measurable clock) :
    let R := genealogy M c hM hc n
    let B := single n d
    let x : FinChain.Transient B := ⟨sampleStart deme, start_transient hn deme⟩
    (∫⁻ p, calHeight M c hM hc clock p ∂R.jumpHoldLaw x) =
      ∫⁻ t in Set.Ioi 0, ∑ y : FinChain.Transient B,
        ENNReal.ofReal (NormedSpace.exp ((clock t : ℝ) • R.transientGenerator B) x y) := by
  have h := (genealogy M c hM hc n).lintegral_timeChangedCost_active
    (closed_single M c hM hc n) ⟨sampleStart deme, start_transient hn deme⟩
    clock hclock heightRate (fun y hy => by simp [heightRate, hy])
  have hOne (y : FinChain.Transient (single n d)) : heightRate y.val = 1 := by
    simp [heightRate, y.property]
  simpa only [calHeight, hOne, one_mul] using h

theorem calLength_mean (hn : 2 ≤ n) (deme : Fin n → Fin d)
    (clock : ℝ → ℝ≥0) (hclock : Measurable clock) :
    let R := genealogy M c hM hc n
    let B := single n d
    let x : FinChain.Transient B := ⟨sampleStart deme, start_transient hn deme⟩
    (∫⁻ p, calLength M c hM hc clock p ∂R.jumpHoldLaw x) =
      ∫⁻ t in Set.Ioi 0, ∑ y : FinChain.Transient B,
        (lineages y.val : ℝ≥0∞) * ENNReal.ofReal (NormedSpace.exp ((clock t : ℝ) • R.transientGenerator B) x y) := by
  have h := (genealogy M c hM hc n).lintegral_timeChangedCost_active
    (closed_single M c hM hc n) ⟨sampleStart deme, start_transient hn deme⟩
    clock hclock lengthRate (fun y hy => by simp [lengthRate, hy])
  have hSize (y : FinChain.Transient (single n d)) : lengthRate y.val = lineages y.val := by
    simp [lengthRate, y.property]
  simpa only [calLength, hSize] using h

noncomputable def twoEpochClock (a τ t : ℝ) : ℝ≥0 :=
  Real.toNNReal (t + (a - 1) * min t τ)

theorem twoEpochClock_measurable (a τ : ℝ) : Measurable (twoEpochClock a τ) := by
  apply continuous_real_toNNReal.measurable.comp
  exact (continuous_id.add (continuous_const.mul (continuous_id.min continuous_const))).measurable

theorem twoEpochClock_lower {a τ : ℝ} (ha : 0 < a) (hτ : 0 ≤ τ) (t : ℝ) (ht : 0 < t) :
    min 1 a * t ≤ (twoEpochClock a τ t : ℝ) := by
  have h : min 1 a * t ≤ t + (a - 1) * min t τ := by
    by_cases hA : a ≤ 1
    · rw [min_eq_right hA]
      have hM := mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr (min_le_left t τ))
      nlinarith only [hM]
    · rw [min_eq_left (le_of_not_ge hA), one_mul]
      have hM := mul_nonneg (sub_nonneg.mpr (le_of_not_ge hA)) (le_min ht.le hτ)
      linarith
  have hp : 0 ≤ t + (a - 1) * min t τ :=
    (mul_nonneg (le_min zero_le_one ha.le) ht.le).trans h
  unfold twoEpochClock
  rwa [Real.toNNReal_of_nonneg hp]

theorem calHeight_finite (deme : Fin n → Fin d) (clock : ℝ → ℝ≥0)
    {δ : ℝ} (hδ : 0 < δ) (hclock : ∀ t > 0, δ * t ≤ (clock t : ℝ)) :
    (∫⁻ p, calHeight M c hM hc clock p ∂(genealogy M c hM hc n).jumpHoldLaw (sampleStart deme)) < ⊤ := by
  apply (genealogy M c hM hc n).lintegral_timeChangedCost_lt_top
    (closed_single M c hM hc n) (reaches M c hM hc n) (rate_ne_zero M c hM hc)
    (sampleStart deme) clock hδ hclock heightRate
    (fun y hy => by simp [heightRate, hy]) 1
  · intro y
    unfold heightRate
    split_ifs <;> simp
  · simp

theorem calLength_finite (deme : Fin n → Fin d) (clock : ℝ → ℝ≥0)
    {δ : ℝ} (hδ : 0 < δ) (hclock : ∀ t > 0, δ * t ≤ (clock t : ℝ)) :
    (∫⁻ p, calLength M c hM hc clock p ∂(genealogy M c hM hc n).jumpHoldLaw (sampleStart deme)) < ⊤ := by
  apply (genealogy M c hM hc n).lintegral_timeChangedCost_lt_top
    (closed_single M c hM hc n) (reaches M c hM hc n) (rate_ne_zero M c hM hc)
    (sampleStart deme) clock hδ hclock lengthRate
    (fun y hy => by simp [lengthRate, hy]) n
  · intro y
    unfold lengthRate
    split_ifs
    · simp
    · unfold lineages
      have h : (Finset.univ.filter fun k => (y k).isRight = true).card ≤ n := by
        simpa using Finset.card_le_univ (s := Finset.univ.filter fun k => (y k).isRight = true)
      exact_mod_cast h
  · simp

theorem twoEpoch_finite (deme : Fin n → Fin d) {a τ : ℝ} (ha : 0 < a) (hτ : 0 ≤ τ) :
    (∫⁻ p, calHeight M c hM hc (twoEpochClock a τ) p
      ∂(genealogy M c hM hc n).jumpHoldLaw (sampleStart deme)) < ⊤ ∧
    (∫⁻ p, calLength M c hM hc (twoEpochClock a τ) p
      ∂(genealogy M c hM hc n).jumpHoldLaw (sampleStart deme)) < ⊤ :=
  ⟨calHeight_finite M c hM hc deme _ (lt_min one_pos ha) (twoEpochClock_lower ha hτ),
    calLength_finite M c hM hc deme _ (lt_min one_pos ha) (twoEpochClock_lower ha hτ)⟩

end Rhone.Statistics.StructuredCalendarReward
