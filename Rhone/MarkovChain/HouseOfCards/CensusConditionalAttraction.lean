/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.HouseOfCards.CensusQuasiStationary
public import Rhone.MarkovChain.PerronFrobenius.PositiveMatrixConditionalAttraction

/-! # Conditional attraction of the live finite census law -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain.HouseOfCards

open Finset Matrix Filter
open scoped Topology

variable {A : Type*} [Fintype A] [DecidableEq A] {N : ℕ}
variable (ν a : A → ℝ) (S u : ℝ) (hN : 0 < N)
  (hν₀ : ∀ i, 0 ≤ ν i) (hν : ∑ i, ν i = 1) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)

local notation "C" => censusChain ν a S u hN hν₀ hν hu₀ hu₁
local notation "K" => censusKilledMatrix ν a S u hN hν₀ hν hu₀ hu₁

theorem censusKilledMatrix_pow_eq_stepN (t : ℕ) (x y : LiveCensus N A) :
    ((K) ^ t) x y = (C).stepN t x.val y.val := by
  classical
  have hclosed := census_optimumFree_closed ν a S u hN hν₀ hν hu₀ hu₁
  induction t generalizing x with
  | zero =>
    simp only [pow_zero, FinChain.stepN_zero, Matrix.one_apply, Subtype.ext_iff]
  | succ t ih =>
    rw [pow_succ', FinChain.stepN_succ, Matrix.mul_apply, Matrix.mul_apply]
    have hzero : ∑ z ∈ optimumFree N A, (C).P x.val z * (C).stepN t z y.val = 0 := by
      apply sum_eq_zero
      intro z hz
      rw [hclosed.stepN_eq_zero t hz (mem_compl.1 y.property), mul_zero]
    rw [← sum_add_sum_compl (optimumFree N A), hzero, zero_add]
    rw [Finset.sum_subtype (optimumFree N A)ᶜ (fun _ => Iff.rfl)
      (fun z : CensusRoster N A => (C).P x.val z * (C).stepN t z y.val)]
    apply sum_congr rfl
    intro z _
    rw [ih]
    rfl

def censusConditionalLiveLaw (t : ℕ) (μ : LiveCensus N A → ℝ) (y : LiveCensus N A) : ℝ :=
  (∑ x : LiveCensus N A, μ x * (C).stepN t x.val y.val) /
    (∑ z : LiveCensus N A, ∑ x : LiveCensus N A, μ x * (C).stepN t x.val z.val)

theorem censusConditionalLiveLaw_eq (t : ℕ) (μ : LiveCensus N A → ℝ) :
    censusConditionalLiveLaw ν a S u hN hν₀ hν hu₀ hu₁ t μ =
      normalizedPositiveMatrixStep ((K) ^ t) μ := by
  funext y
  unfold censusConditionalLiveLaw normalizedPositiveMatrixStep
  simp_rw [censusKilledMatrix_pow_eq_stepN]

theorem censusConditionalLiveLaw_sum_abs_sub_le (hS : 0 < S)
    {r : ℝ} {p : LiveCensus N A → ℝ} (hp : IsPositiveMatrixEigenlaw (K) r p)
    (η : ℝ) (hη : 0 < η) (hopt : η ≤ (1 - u) / (N : ℝ)) (heffect : ∀ i, η ≤ u * ν i)
    (μ : LiveCensus N A → ℝ) (hμ₀ : ∀ x, 0 ≤ μ x) (hμ : ∑ x, μ x = 1)
    (t : ℕ) (ht : 0 < t) :
    ∑ y, |censusConditionalLiveLaw ν a S u hN hν₀ hν hu₀ hu₁ t μ y - p y| ≤
      (1 - η ^ N) ^ t / (η ^ N) ^ 2 := by
  simp only [censusConditionalLiveLaw_eq]
  have hr := census_quasiStationary_rate_le ν a S u hN hν₀ hν hu₀ hu₁ hp
  exact normalizedPositiveMatrixPower_sum_abs_sub_le (K) hp
    (hr.trans (sub_le_self 1 (pow_nonneg hu₀ _))) (pow_pos hη N)
    (censusKilledMatrix_ge_pow ν a S u hN hν₀ hν hu₀ hu₁ hS η hη.le hopt heffect)
    μ hμ₀ hμ t ht

theorem tendsto_censusConditionalLiveLaw (hu : 0 < u) (hu' : u < 1)
    (hνpos : ∀ i, 0 < ν i)
    {r : ℝ} {p : LiveCensus N A → ℝ} (hp : IsPositiveMatrixEigenlaw (K) r p)
    (μ : LiveCensus N A → ℝ) (hμ₀ : ∀ x, 0 ≤ μ x) (hμ : ∑ x, μ x = 1) :
    Tendsto (fun t => censusConditionalLiveLaw ν a S u hN hν₀ hν hu₀ hu₁ t μ)
      atTop (𝓝 p) := by
  classical
  let x₀ : LiveCensus N A := ⟨fun _ => none, allOptimum_mem_liveCensus hN⟩
  let f (xy : LiveCensus N A × LiveCensus N A) := (K) xy.1 xy.2
  obtain ⟨z, _, hz⟩ := Finset.exists_min_image univ f ⟨(x₀, x₀), mem_univ _⟩
  let d := min (1 / 2 : ℝ) (f z)
  have hd : 0 < d := lt_min (by norm_num)
    (censusKilledMatrix_pos ν a S u hN hν₀ hν hu₀ hu₁ hu hu' hνpos z.1 z.2)
  have hd₁ : d < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hfloor (x y : LiveCensus N A) : d ≤ (K) x y :=
    (min_le_right _ _).trans (hz (x, y) (mem_univ _))
  have hr := census_quasiStationary_rate_le ν a S u hN hν₀ hν hu₀ hu₁ hp
  simpa only [censusConditionalLiveLaw_eq] using tendsto_normalizedPositiveMatrixPower
    (K) hp (hr.trans (sub_le_self 1 (pow_nonneg hu₀ _))) hd hd₁ hfloor μ hμ₀ hμ

end Rhone.MarkovChain.HouseOfCards
