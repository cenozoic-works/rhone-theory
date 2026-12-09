/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Cannings.MutationStationary

/-! # Stationary frequency atoms after selection in a finite Cannings population -/

@[expose] public section
noncomputable section

namespace Rhone.Coalescent

open Finset Matrix MeasureTheory Rhone.MarkovChain
open scoped ENNReal

variable {S : Type*} [Fintype S]

theorem viabilityWeightSum_pos (C : FinChain S) (w : S → S → ℝ)
    (hw : ∀ g z, 0 < w g z) (g : S) : 0 < ∑ z, C.P g z * w g z := by
  have h : 0 < ∑ z, C.P g z := by rw [C.row_sum]; exact zero_lt_one
  obtain ⟨z, hz, hp⟩ := (sum_pos_iff_of_nonneg (fun z _ => C.nonneg g z)).mp h
  exact (sum_pos_iff_of_nonneg (fun z _ => mul_nonneg (C.nonneg g z) (hw g z).le)).mpr
    ⟨z, hz, mul_pos hp (hw g z)⟩

def viabilityWeightedChain (C : FinChain S) (w : S → S → ℝ) (hw : ∀ g z, 0 < w g z) :
    FinChain S where
  P g z := C.P g z * w g z / ∑ x, C.P g x * w g x
  nonneg g z := div_nonneg (mul_nonneg (C.nonneg g z) (hw g z).le)
    (viabilityWeightSum_pos C w hw g).le
  row_sum g := by rw [← sum_div]; exact div_self (viabilityWeightSum_pos C w hw g).ne'

theorem viabilityWeightedChain_odds (C : FinChain S) (w : S → S → ℝ) (hw : ∀ g z, 0 < w g z)
    (g x y : S) (hy : 0 < C.P g y) :
    (viabilityWeightedChain C w hw).P g x / (viabilityWeightedChain C w hw).P g y =
      (C.P g x / C.P g y) * (w g x / w g y) := by
  change (_ / _) / (_ / _) = _
  field_simp [ne_of_gt (viabilityWeightSum_pos C w hw g), hy.ne', (hw g y).ne']

theorem selectedCanningsMutation_frequency_atoms {N : ℕ} {Ω : Type*} [Fintype Ω]
    (hN : 0 < N) (M : CanningsModel N Ω) (U : Matrix Bool Bool ℝ) (hU : ∀ a b, 0 < U a b)
    (h₁ : ∀ a, ∑ b, U a b = 1) (w : (Fin N → Bool) → (Fin N → Bool) → ℝ)
    (hw : ∀ g z, 0 < w g z) :
    let C := viabilityWeightedChain
      (canningsFiniteMutationChain M U (fun a b => (hU a b).le) h₁) w hw
    ∃! π : (Fin N → Bool) → ℝ, (∀ g, 0 < π g) ∧ (∑ g, π g = 1) ∧ π ᵥ* C.P = π ∧
      0 < canningsFiniteFrequencyLaw π {0} ∧ 0 < canningsFiniteFrequencyLaw π {1} ∧
      ¬ canningsFiniteFrequencyLaw π ≪ volume := by
  intro C
  have hP (g z : Fin N → Bool) : 0 < C.P g z :=
    div_pos (mul_pos (canningsFiniteMutationChain_P_pos M U hU h₁ g z) (hw g z))
      (viabilityWeightSum_pos _ w hw g)
  have eigen (π : (Fin N → Bool) → ℝ) (hn : ∀ g, 0 ≤ π g) (hs : ∑ g, π g = 1)
      (he : π ᵥ* C.P = π) : IsPositiveMatrixEigenlaw C.P 1 π := by
    apply isPositiveMatrixEigenlaw_of_nonneg hP hn hs
    intro j
    simpa only [vecMul, dotProduct, one_mul] using congrFun he j
  obtain ⟨π, hn, hs, he⟩ := C.exists_stationary_probability
  have e := eigen π hn hs he
  have pos := e.2.1
  have atoms := canningsFiniteFrequencyLaw_endpoints hN π pos
  refine ⟨π, ⟨pos, hs, he, atoms.1, atoms.2,
    canningsFiniteFrequencyLaw_not_absolutelyContinuous hN π pos⟩, ?_⟩
  intro q hq
  exact (isPositiveMatrixEigenlaw_unique hP (eigen q (fun g => (hq.1 g).le) hq.2.1 hq.2.2.1) e).2

end Rhone.Coalescent
