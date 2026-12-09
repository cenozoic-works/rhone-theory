/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.ClosedForms.Block22

/-! # Three active states of the selected two-pair clock -/

@[expose] public section

namespace Rhone.Coalescent.IntervalCounts

open Rhone.MarkovChain.ClosedForms

def SelectedPairClockSystem (a b ρ : ℝ) (v₀ v₁ v₂ : ℝ) : Prop :=
  (a + b + 6) * v₀ = 4 * v₁ + (1 + a)⁻¹ + (1 + b)⁻¹ ∧
  (a + b + 3 + ρ / 2) * v₁ = (ρ / 2) * v₀ + v₂ + (1 + a)⁻¹ + (1 + b)⁻¹ ∧
  (a + b + 1 + ρ) * v₂ = ρ * v₁ + 1

theorem selectedPairClockSystem_unique {a b ρ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hρ : 0 ≤ ρ) {u₀ u₁ u₂ v₀ v₁ v₂ : ℝ}
    (hu : SelectedPairClockSystem a b ρ u₀ u₁ u₂)
    (hv : SelectedPairClockSystem a b ρ v₀ v₁ v₂) :
    u₀ = v₀ ∧ u₁ = v₁ ∧ u₂ = v₂ := by
  obtain ⟨hu₀, hu₁, hu₂⟩ := hu
  obtain ⟨hv₀, hv₁, hv₂⟩ := hv
  have hdet : Eblock a b ρ / 2 * (u₁ - v₁) = 0 := by
    unfold Eblock
    linear_combination (ρ / 2 * (a + b + 1 + ρ)) * (hu₀ - hv₀) +
      ((a + b + 6) * (a + b + 1 + ρ)) * (hu₁ - hv₁) + (a + b + 6) * (hu₂ - hv₂)
  have hpos : 0 < Eblock a b ρ / 2 := by unfold Eblock; positivity
  have h₁ : u₁ = v₁ := sub_eq_zero.mp ((mul_eq_zero.mp hdet).resolve_left hpos.ne')
  rw [h₁] at hu₀ hu₂
  have d₀ : (a + b + 6) * (u₀ - v₀) = 0 := by linear_combination hu₀ - hv₀
  have d₂ : (a + b + 1 + ρ) * (u₂ - v₂) = 0 := by linear_combination hu₂ - hv₂
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp d₀).resolve_left (by positivity)), h₁,
    sub_eq_zero.mp ((mul_eq_zero.mp d₂).resolve_left (by positivity))⟩

inductive SelectedPairClockState
  | disjoint
  | oneShared
  | twoShared
  | leftOnly
  | rightOnly
  | done

open SelectedPairClockState in
noncomputable def selectedPairClockGenerator (ρ : ℝ) (f : SelectedPairClockState → ℝ) :
    SelectedPairClockState → ℝ
  | disjoint => 4 * (f oneShared - f disjoint) +
      (f leftOnly - f disjoint) + (f rightOnly - f disjoint)
  | oneShared => ρ / 2 * (f disjoint - f oneShared) + (f twoShared - f oneShared) +
      (f leftOnly - f oneShared) + (f rightOnly - f oneShared)
  | twoShared => ρ * (f oneShared - f twoShared) + (f done - f twoShared)
  | leftOnly => f done - f leftOnly
  | rightOnly => f done - f rightOnly
  | done => 0

open SelectedPairClockState in
def selectedPairClockCost (a b : ℝ) : SelectedPairClockState → ℝ
  | disjoint | oneShared | twoShared => a + b
  | leftOnly => a
  | rightOnly => b
  | done => 0

open SelectedPairClockState in
theorem selectedPairClockSystem_iff_generator {a b ρ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (f : SelectedPairClockState → ℝ)
    (hA : f leftOnly = (1 + a)⁻¹) (hB : f rightOnly = (1 + b)⁻¹) (hD : f done = 1) :
    SelectedPairClockSystem a b ρ (f disjoint) (f oneShared) (f twoShared) ↔
      ∀ s, selectedPairClockCost a b s * f s = selectedPairClockGenerator ρ f s := by
  constructor
  · rintro ⟨h₀, h₁, h₂⟩ s
    cases s
    · simp only [selectedPairClockCost, selectedPairClockGenerator, hA, hB]
      linear_combination h₀
    · simp only [selectedPairClockCost, selectedPairClockGenerator, hA, hB]
      linear_combination h₁
    · simp only [selectedPairClockCost, selectedPairClockGenerator, hD]
      linear_combination h₂
    · simp only [selectedPairClockCost, selectedPairClockGenerator, hA, hD]
      field_simp
      ring
    · simp only [selectedPairClockCost, selectedPairClockGenerator, hB, hD]
      field_simp
      ring
    · simp [selectedPairClockCost, selectedPairClockGenerator]
  · intro h
    have h₀ := h disjoint
    have h₁ := h oneShared
    have h₂ := h twoShared
    simp only [selectedPairClockCost, selectedPairClockGenerator, hA, hB, hD] at h₀ h₁ h₂
    refine ⟨?_, ?_, ?_⟩
    · linear_combination h₀
    · linear_combination h₁
    · linear_combination h₂

end Rhone.Coalescent.IntervalCounts
