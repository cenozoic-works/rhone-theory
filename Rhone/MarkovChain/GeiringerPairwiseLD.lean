/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.Geiringer.Marginal

/-!
# Exact pairwise linkage disequilibrium in finite-mask multilocus recombination

Source: geiringer1944, eq. (26)–(31), pp. 38–39. -/

@[expose] public section

namespace Rhone.MarkovChain.Geiringer
open Finset
open scoped Function

variable {κ Ω : Type*} [Fintype κ] [DecidableEq κ] [Fintype Ω] [DecidableEq Ω]

noncomputable def pairwiseLD (p : (κ → Ω) → ℝ) (i j : κ) (h : κ → Ω) : ℝ :=
  marginal p {i, j} h - marginal p {i} h * marginal p {j} h

private theorem marginal_empty_of_mass_one (p : (κ → Ω) → ℝ) (h : κ → Ω)
    (hp : ∑ x, p x = 1) : marginal p ∅ h = 1 := by
  simp [marginal, hp]

theorem marginal_singleton_recombination
    (ρ : Finset κ → ℝ) (p : (κ → Ω) → ℝ) (i : κ) (h : κ → Ω)
    (hρ : ∑ mask, ρ mask = 1) (hp : ∑ x, p x = 1) :
    marginal (recombination ρ p) {i} h = marginal p {i} h := by
  rw [marginal_recombination_split]
  calc
    _ = ∑ mask, ρ mask * marginal p {i} h := by
      apply sum_congr rfl
      intro mask _
      by_cases hi : i ∈ mask
      · have hs : ({i} : Finset κ) \ mask = ∅ := by ext l; simp_all
        simp [singleton_inter_of_mem hi, hs, marginal_empty_of_mass_one p h hp]
      · have hs : ({i} : Finset κ) \ mask = {i} := by ext l; simp_all
        simp [singleton_inter_of_notMem hi, hs, marginal_empty_of_mass_one p h hp]
    _ = _ := by rw [← sum_mul, hρ, one_mul]

theorem marginal_pair_recombination
    (ρ : Finset κ → ℝ) (p : (κ → Ω) → ℝ) (i j : κ) (h : κ → Ω)
    (hρ : ∑ mask, ρ mask = 1) (hp : ∑ x, p x = 1) :
    marginal (recombination ρ p) {i, j} h =
      marginal p {i, j} h - separationProbability ρ i j * pairwiseLD p i j h := by
  rw [marginal_recombination_split]
  have he := marginal_empty_of_mass_one p h hp
  calc
    _ = ∑ mask, ρ mask * (marginal p {i, j} h -
        (if (i ∈ mask ∧ j ∉ mask) ∨ (i ∉ mask ∧ j ∈ mask) then 1 else 0) *
          pairwiseLD p i j h) := by
      apply sum_congr rfl
      intro mask _
      by_cases hi : i ∈ mask <;> by_cases hj : j ∈ mask
      · have hleft : ({i, j} : Finset κ) ∩ mask = {i, j} := by ext l; simp_all
        have hright : ({i, j} : Finset κ) \ mask = ∅ := by ext l; simp_all; grind
        simp [hi, hj, hleft, hright, he]
      · have hleft : ({i, j} : Finset κ) ∩ mask = {i} := by ext l; simp_all
        have hright : ({i, j} : Finset κ) \ mask = {j} := by ext l; simp_all; grind
        simp [hi, hj, hleft, hright, pairwiseLD, mul_assoc]
      · have hleft : ({i, j} : Finset κ) ∩ mask = {j} := by ext l; simp_all
        have hright : ({i, j} : Finset κ) \ mask = {i} := by ext l; simp_all; grind
        simp [hi, hj, hleft, hright, pairwiseLD]
        ring
      · have hleft : ({i, j} : Finset κ) ∩ mask = ∅ := by ext l; simp_all
        have hright : ({i, j} : Finset κ) \ mask = {i, j} := by ext l; simp_all; grind
        simp [hi, hj, hleft, hright, he]
    _ = _ := by
      simp_rw [mul_sub, ← mul_assoc]
      rw [sum_sub_distrib, ← sum_mul, ← sum_mul, hρ, one_mul, separationProbability]

theorem pairwiseLD_recombination
    (ρ : Finset κ → ℝ) (p : (κ → Ω) → ℝ) (i j : κ) (h : κ → Ω)
    (hρ : ∑ mask, ρ mask = 1) (hp : ∑ x, p x = 1) :
    pairwiseLD (recombination ρ p) i j h =
      (1 - separationProbability ρ i j) * pairwiseLD p i j h := by
  unfold pairwiseLD at ⊢
  rw [marginal_pair_recombination ρ p i j h hρ hp,
    marginal_singleton_recombination ρ p i h hρ hp,
    marginal_singleton_recombination ρ p j h hρ hp]
  unfold pairwiseLD
  ring

theorem pairwiseLD_recombination_iterate
    (ρ : Finset κ → ℝ) (p : (κ → Ω) → ℝ) (i j : κ) (h : κ → Ω)
    (hρ0 : ∀ mask, 0 ≤ ρ mask) (hρ : ∑ mask, ρ mask = 1)
    (hp0 : ∀ x, 0 ≤ p x) (hp : ∑ x, p x = 1) (t : ℕ) :
    pairwiseLD ((recombination ρ)^[t] p) i j h =
      (1 - separationProbability ρ i j) ^ t * pairwiseLD p i j h := by
  have hm (n : ℕ) : (∀ x, 0 ≤ (recombination ρ)^[n] p x) ∧
      ∑ x, (recombination ρ)^[n] p x = 1 := by
    induction n with
    | zero => exact ⟨hp0, hp⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact recombination_preserves_distribution ρ _ hρ0 hρ ih.1 ih.2
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', pairwiseLD_recombination ρ _ i j h hρ (hm t).2, ih]
    rw [pow_succ']
    ring

end Rhone.MarkovChain.Geiringer
