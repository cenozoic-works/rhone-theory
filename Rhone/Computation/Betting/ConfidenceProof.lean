/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Computation.Betting.ProductProof

/-! # Anytime confidence inversion and equivalence decisions -/

@[expose] public section
open MeasureTheory Finset Filter
open scoped NNReal ENNReal
namespace Rhone.Computation.Betting

noncomputable def confidenceAt {Ω : Type*} (plus minus : ℝ → ℕ → Ω → ℝ)
    (threshold : ℝ) (n : ℕ) (ω : Ω) : Set ℝ :=
  {mean | 0 ≤ mean ∧ mean ≤ 1 ∧ ∀ k ≤ n,
    plus mean k ω < threshold ∧ minus mean k ω < threshold}

theorem reached_mem_crossing {Ω : Type*} (process : ℕ → Ω → ℝ) {threshold : ℝ}
    (n : ℕ) (ω : Ω) (h : threshold ≤ process n ω) : ω ∈ crossingAt process threshold n := by
  exact h.trans (le_sup' (fun k => process k ω) (mem_range.mpr (Nat.lt_succ_self n)))

theorem confidence_failure_subset {Ω : Type*} (plus minus : ℝ → ℕ → Ω → ℝ)
    (threshold : ℝ) {mean : ℝ} (hm : 0 ≤ mean ∧ mean ≤ 1) :
    {ω | ∃ n, mean ∉ confidenceAt plus minus threshold n ω} ⊆
      (⋃ n, crossingAt (plus mean) threshold n) ∪
        (⋃ n, crossingAt (minus mean) threshold n) := by
  rintro ω ⟨n, hn⟩
  have hnot : ¬ ∀ k ≤ n, plus mean k ω < threshold ∧ minus mean k ω < threshold := by
    intro h
    exact hn ⟨hm.1, hm.2, h⟩
  push Not at hnot
  obtain ⟨k, _, h⟩ := hnot
  by_cases hp : threshold ≤ plus mean k ω
  · exact Or.inl (Set.mem_iUnion.mpr ⟨k, reached_mem_crossing (plus mean) k ω hp⟩)
  · exact Or.inr (Set.mem_iUnion.mpr
      ⟨k, reached_mem_crossing (minus mean) k ω (h (lt_of_not_ge hp))⟩)

theorem confidence_error_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {filtration : Filtration ℕ ‹MeasurableSpace Ω›}
    (plus minus : ℝ → ℕ → Ω → ℝ) {mean : ℝ} (hm : 0 ≤ mean ∧ mean ≤ 1)
    (hp : Martingale (plus mean) filtration μ) (hn : Martingale (minus mean) filtration μ)
    (hp0 : 0 ≤ plus mean) (hn0 : 0 ≤ minus mean)
    (hp1 : ∀ ω, plus mean 0 ω = 1) (hn1 : ∀ ω, minus mean 0 ω = 1)
    (threshold : ℝ≥0) :
    μ {ω | ∃ n, mean ∉ confidenceAt plus minus threshold n ω} ≤
      (threshold : ENNReal)⁻¹ + (threshold : ENNReal)⁻¹ := by
  calc
    _ ≤ μ ((⋃ n, crossingAt (plus mean) threshold n) ∪
        (⋃ n, crossingAt (minus mean) threshold n)) :=
      measure_mono (confidence_failure_subset plus minus threshold hm)
    _ ≤ μ (⋃ n, crossingAt (plus mean) threshold n) +
        μ (⋃ n, crossingAt (minus mean) threshold n) := measure_union_le _ _
    _ ≤ _ := add_le_add (anytime_crossing_bound hp hp0 hp1 threshold)
      (anytime_crossing_bound hn hn0 hn1 threshold)

theorem split_threshold_inverse (alpha : ℝ≥0) (ha : 0 < alpha) :
    (((2 / alpha : ℝ≥0) : ENNReal)⁻¹) + (((2 / alpha : ℝ≥0) : ENNReal)⁻¹) = alpha := by
  rw [ENNReal.coe_div (ne_of_gt ha), ENNReal.coe_two,
    ENNReal.inv_div (Or.inr ENNReal.ofNat_ne_top) (Or.inr two_ne_zero)]
  exact ENNReal.add_halves _

theorem confidence_error_alpha {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {filtration : Filtration ℕ ‹MeasurableSpace Ω›}
    (plus minus : ℝ → ℕ → Ω → ℝ) {mean : ℝ} (hm : 0 ≤ mean ∧ mean ≤ 1)
    (hp : Martingale (plus mean) filtration μ) (hn : Martingale (minus mean) filtration μ)
    (hp0 : 0 ≤ plus mean) (hn0 : 0 ≤ minus mean)
    (hp1 : ∀ ω, plus mean 0 ω = 1) (hn1 : ∀ ω, minus mean 0 ω = 1)
    (alpha : ℝ≥0) (ha : 0 < alpha) :
    μ {ω | ∃ n, mean ∉ confidenceAt plus minus (2 / alpha : ℝ≥0) n ω} ≤ alpha := by
  exact (confidence_error_bound plus minus hm hp hn hp0 hn0 hp1 hn1 (2 / alpha)).trans_eq
    (split_threshold_inverse alpha ha)

theorem confidence_subset_band {Ω : Type*} (plus minus : ℝ → ℕ → Ω → ℝ)
    {threshold low high : ℝ} {n : ℕ} {ω : Ω}
    (hp : ∀ k ≤ n, AntitoneOn (fun mean => plus mean k ω) (Set.Icc 0 1))
    (hm : ∀ k ≤ n, MonotoneOn (fun mean => minus mean k ω) (Set.Icc 0 1))
    (hlow : low ≤ 0 ∨ (low ∈ Set.Icc 0 1 ∧ ∃ k ≤ n, threshold ≤ plus low k ω))
    (hhigh : 1 ≤ high ∨ (high ∈ Set.Icc 0 1 ∧ ∃ k ≤ n, threshold ≤ minus high k ω)) :
    confidenceAt plus minus threshold n ω ⊆ Set.Icc low high := by
  rintro mean ⟨hmean0, hmean1, hpath⟩
  have hmean : mean ∈ Set.Icc (0 : ℝ) 1 := ⟨hmean0, hmean1⟩
  constructor
  · rcases hlow with hlow | ⟨hlow, k, hk, hcross⟩
    · exact hlow.trans hmean0
    · by_contra h
      have hle := hp k hk hmean hlow (le_of_not_ge h)
      exact (not_lt_of_ge (hcross.trans hle)) (hpath k hk).1
  · rcases hhigh with hhigh | ⟨hhigh, k, hk, hcross⟩
    · exact hmean1.trans hhigh
    · by_contra h
      have hle := hm k hk hhigh hmean (le_of_not_ge h)
      exact (not_lt_of_ge (hcross.trans hle)) (hpath k hk).2

theorem confidence_disjoint_band {Ω : Type*} (plus minus : ℝ → ℕ → Ω → ℝ)
    {threshold low high : ℝ} {n : ℕ} {ω : Ω}
    (hp : ∀ k ≤ n, AntitoneOn (fun mean => plus mean k ω) (Set.Icc 0 1))
    (hm : ∀ k ≤ n, MonotoneOn (fun mean => minus mean k ω) (Set.Icc 0 1))
    (hcross : (high ∈ Set.Icc 0 1 ∧ ∃ k ≤ n, threshold ≤ plus high k ω) ∨
      (low ∈ Set.Icc 0 1 ∧ ∃ k ≤ n, threshold ≤ minus low k ω)) :
    Disjoint (confidenceAt plus minus threshold n ω) (Set.Icc low high) := by
  apply Set.disjoint_left.mpr
  rintro mean ⟨hmean0, hmean1, hpath⟩ ⟨hlo, hhi⟩
  have hmean : mean ∈ Set.Icc (0 : ℝ) 1 := ⟨hmean0, hmean1⟩
  rcases hcross with ⟨hhigh, k, hk, hcross⟩ | ⟨hlow, k, hk, hcross⟩
  · exact (not_lt_of_ge (hcross.trans (hp k hk hmean hhigh hhi))) (hpath k hk).1
  · exact (not_lt_of_ge (hcross.trans (hm k hk hlow hmean hlo))) (hpath k hk).2

theorem confidence_family_error {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {filtration : Filtration ℕ ‹MeasurableSpace Ω›}
    (plus minus : ι → ℝ → ℕ → Ω → ℝ) (means : ι → ℝ)
    (hmean : ∀ i, 0 ≤ means i ∧ means i ≤ 1)
    (hp : ∀ i, Martingale (plus i (means i)) filtration μ)
    (hm : ∀ i, Martingale (minus i (means i)) filtration μ)
    (hp0 : ∀ i, 0 ≤ plus i (means i)) (hm0 : ∀ i, 0 ≤ minus i (means i))
    (hp1 : ∀ i ω, plus i (means i) 0 ω = 1)
    (hm1 : ∀ i ω, minus i (means i) 0 ω = 1)
    (alphas : ι → ℝ≥0) (ha : ∀ i, 0 < alphas i) :
    μ {ω | ∃ i n, means i ∉ confidenceAt (plus i) (minus i)
      (2 / alphas i : ℝ≥0) n ω} ≤ ∑ i, (alphas i : ENNReal) := by
  have heq : {ω | ∃ i n, means i ∉ confidenceAt (plus i) (minus i)
      (2 / alphas i : ℝ≥0) n ω} =
      ⋃ i, {ω | ∃ n, means i ∉ confidenceAt (plus i) (minus i)
        (2 / alphas i : ℝ≥0) n ω} := by ext ω; simp
  rw [heq]
  exact (measure_iUnion_fintype_le μ _).trans (sum_le_sum fun i _ =>
    confidence_error_alpha (plus i) (minus i) (hmean i) (hp i) (hm i)
      (hp0 i) (hm0 i) (hp1 i) (hm1 i) (alphas i) (ha i))

end Rhone.Computation.Betting
