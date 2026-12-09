/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.KingmanChain
public import Rhone.MarkovChain.BiallelicReset
public import Rhone.MarkovChain.JumpHoldLaplace

/-! # Two-way mutation along the branches of a Kingman genealogy -/

@[expose] public section

namespace Rhone.Coalescent

open Finset MeasureTheory Rhone.MarkovChain Biallelic BiallelicReset
open Rhone.Dynamics.MutationModels
open scoped ENNReal

theorem kingman_branch_redraw_generator (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (∀ j, 0 ≤ equilibrium u v j) ∧ (∑ j, equilibrium u v j = 1) ∧
    IsPIM (2 * (u + v)) (equilibrium u v) (rate2 u v) ∧
    ∀ i j, HasDerivAt (fun t : ℝ =>
      pimTransition (1 - Real.exp (-(u + v) * t)) (equilibrium u v) i j) (rate2 u v i j) 0 := by
  obtain ⟨hpos, hsum⟩ := equilibrium_probability u v hu hv
  have hgen := rate_is_reset u v hu hv
  refine ⟨hpos, hsum, hgen, fun i j => ?_⟩
  rw [show rate2 u v i j = pimGen (2 * (u + v)) (equilibrium u v) i j from
    congrFun (congrFun hgen i) j]
  exact poisson_redraw_generator _ _ _ _

theorem kingman_branch_zero_redraw (π : Fin 2 → ℝ) (t : ℝ) (i j : Fin 2) :
    IsPIM 0 π (rate2 0 0) ∧
      pimTransition (1 - Real.exp (-(0 : ℝ) * t)) π i j = (if i = j then 1 else 0) := by
  constructor
  · funext a b
    fin_cases a <;> fin_cases b <;> simp [rate2, pimGen]
  · simp [pimTransition]

theorem kingman_no_redraw_holding_intervals (n m : ℕ) (ω : ℕ → Fin (n + 1))
    (hactive : ∀ i ∈ range m, 2 ≤ (ω i).val) (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ∫⁻ e, (blockChain n).discountUpTo (fun k => (k.val : ℝ) * (u + v)) (ω, e) m ∂clockLaw =
      ∏ i ∈ range m, ENNReal.ofReal ((coalRate (ω i) : ℝ) /
        ((coalRate (ω i) : ℝ) + (ω i).val * (u + v))) := by
  rw [(blockChain n).lintegral_clockLaw_discountUpTo
    (c := fun k => (k.val : ℝ) * (u + v)) (fun k => mul_nonneg (by positivity) (add_nonneg hu hv))]
  refine prod_congr rfl fun i hi => ?_
  have hrate : 0 < (coalRate (ω i) : ℝ) := by exact_mod_cast coalRate_pos (hactive i hi)
  have hsum : 0 < (↑(coalRate (ω i)) : ℝ) + (ω i).val * (u + v) :=
    add_pos_of_pos_of_nonneg hrate (mul_nonneg (by positivity) (add_nonneg hu hv))
  unfold RateChain.holdFactor
  rw [blockChain_rate]
  congr 1
  field_simp

end Rhone.Coalescent
