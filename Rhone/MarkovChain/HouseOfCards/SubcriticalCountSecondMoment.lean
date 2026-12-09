/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.SamplingLaws.FiniteIIDWeightedCountSecondMoment
public import Rhone.MarkovChain.HouseOfCards.CensusQuasiStationaryTracking
public import Rhone.MarkovChain.HouseOfCards.RareOptimumPoisson
public import Rhone.MarkovChain.HouseOfCards.SubcriticalSurvivalLimit

/-! # Uniform second moments of strictly subcritical live optimum counts -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain.HouseOfCards

open Finset Filter
open scoped Topology

variable {A : Type*} [Fintype A] [DecidableEq A] {N : ℕ}
variable (ν a : A → ℝ) (S u : ℝ)
  (hν₀ : ∀ i, 0 ≤ ν i) (hν : ∑ i, ν i = 1) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)

local notation "M" => optimumEffectMatrix (1 - u) (fun j => u * ν j) (effectFaceMatrix ν a S u)

theorem census_weightedOptimumCount_secondMoment_le (hN : 0 < N)
    (h : Option A → ℝ) (b : ℝ) (hb : 0 < b) (hl : ∀ j, b ≤ h j) (hu : ∀ j, h j ≤ h none)
    {r : ℝ} (hr : 0 < r) (heig : ∀ i, (∑ j, (M) i j * h j) = r * h i)
    (x : CensusRoster N A) :
    let m := (1 - u) / r
    let f (y : CensusRoster N A) := (N : ℝ) * weightedOptimumFrequency h y
    (censusChain ν a S u hN hν₀ hν hu₀ hu₁).expect (fun y => f y ^ 2) x ≤
      m ^ 2 * f x ^ 2 + (m / b) * f x := by
  let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let q := mutationSelection ν a S u (censusFrequency x)
  let C := censusChain ν a S u hN hν₀ hν hu₀ hu₁
  let f (y : CensusRoster N A) := weightedOptimumFrequency h y
  let m := (1 - u) / r
  have hq := mutationSelection_prob ν a S u _ hν₀ hν hu₀ hu₁
    (censusFrequency_nonneg x) (censusFrequency_sum hN x)
  have hchild : q none / (∑ j, q j * h j) = m * f x :=
    child_weightedOptimum_exact ν a S u hN h (fun j => hb.trans_le (hl j)) hr heig x
  have hs : C.expect (fun y => f y ^ 2) x ≤ (m * f x) ^ 2 + (m * f x) / ((N : ℝ) * b) := by
    have hh := iidExpect_weighted_count_sq_le (I := Fin N) q h none hq.1 hq.2 b hb hl hu
    dsimp at hh
    rw [Fintype.card_fin, hchild] at hh
    simp_rw [← weightedOptimumFrequency_eq_count_ratio hN] at hh
    exact hh
  change C.expect (fun y => ((N : ℝ) * f y) ^ 2) x ≤ m ^ 2 * ((N : ℝ) * f x) ^ 2 +
    (m / b) * ((N : ℝ) * f x)
  have hscale : C.expect (fun y => ((N : ℝ) * f y) ^ 2) x =
      (N : ℝ) ^ 2 * C.expect (fun y => f y ^ 2) x := by
    simp only [FinChain.expect_apply, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [hscale]
  apply (mul_le_mul_of_nonneg_left hs (sq_nonneg _)).trans_eq
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  field_simp [hN', hb.ne']

theorem census_quasiStationary_optimum_count_sq_le (hN : 0 < N)
    (h : Option A → ℝ) (b : ℝ) (hb : 0 < b) (hl : ∀ j, b ≤ h j) (hu : ∀ j, h j ≤ h none)
    {r ρ : ℝ} (hr : 0 < r) (heig : ∀ i, (∑ j, (M) i j * h j) = r * h i)
    {π : LiveCensus N A → ℝ} (hπ : IsPositiveMatrixEigenlaw
      (censusKilledMatrix ν a S u hN hν₀ hν hu₀ hu₁) ρ π)
    (hgap : ((1 - u) / r) ^ 2 < ρ) :
    (∑ x : LiveCensus N A, π x * (censusCount x.val none : ℝ) ^ 2) ≤
      (h none * (((1 - u) / r) / b) / (ρ - ((1 - u) / r) ^ 2)) ^ 2 := by
  let m := (1 - u) / r
  let Δ := ρ - m ^ 2
  have hΔ : 0 < Δ := sub_pos.mpr hgap
  have hm : 0 ≤ m := div_nonneg (sub_nonneg.mpr hu₁) hr.le
  let f (y : CensusRoster N A) := (N : ℝ) * weightedOptimumFrequency h y
  let P := ∑ x : LiveCensus N A, π x * f x.val
  let Q := ∑ x : LiveCensus N A, π x * (f x.val) ^ 2
  have hf (x : CensusRoster N A) : 0 ≤ f x :=
    mul_nonneg (Nat.cast_nonneg _) (div_nonneg (censusFrequency_nonneg x none)
      (sum_nonneg fun j _ => mul_nonneg (censusFrequency_nonneg x j) (hb.le.trans (hl j))))
  have hP : 0 ≤ P := sum_nonneg fun x _ => mul_nonneg (hπ.2.1 x).le (hf x.val)
  have hQ : 0 ≤ Q := sum_nonneg fun x _ => mul_nonneg (hπ.2.1 x).le (sq_nonneg _)
  let C := censusChain ν a S u hN hν₀ hν hu₀ hu₁
  have htraj := census_quasiStationary_expectN_ge_alive ν a S u hN hν₀ hν hu₀ hu₁ hπ 1
    (fun y => f y ^ 2) (fun _ => sq_nonneg _)
  rw [pow_one, FinChain.expectN_one] at htraj
  have hQup : ρ * Q ≤ m ^ 2 * Q + (m / b) * P := calc
    _ ≤ ∑ x : LiveCensus N A, π x * C.expect (fun y => f y ^ 2) x.val := htraj
    _ ≤ ∑ x : LiveCensus N A, π x * (m ^ 2 * (f x.val) ^ 2 + (m / b) * f x.val) :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
        (census_weightedOptimumCount_secondMoment_le ν a S u hν₀ hν hu₀ hu₁ hN
          h b hb hl hu hr heig x.val) (hπ.2.1 x).le
    _ = _ := by
      unfold P Q
      simp_rw [mul_add, sum_add_distrib, mul_left_comm (π _), ← mul_sum]
  have hdom : Δ * Q ≤ (m / b) * P := by dsimp [Δ]; nlinarith [hQup]
  have hcs : P ^ 2 ≤ Q := by
    unfold P Q
    have hcs := sum_sq_le_sum_mul_sum_of_sq_le_mul univ
      (r := fun x : LiveCensus N A => π x * f x.val) (f := π) (g := fun x => π x * (f x.val) ^ 2)
      (fun x _ => (hπ.2.1 x).le) (fun x _ => mul_nonneg (hπ.2.1 x).le (sq_nonneg _))
      (fun x _ => by rw [mul_pow, pow_two (π x), mul_assoc])
    rw [hπ.2.2.1, one_mul] at hcs
    exact hcs
  have hQbound : Q ≤ ((m / b)/Δ) ^ 2 := by
    obtain hz | hpos := hQ.eq_or_lt
    · rw [← hz]
      exact sq_nonneg _
    · have hsq : (Δ * Q) ^ 2 ≤ ((m / b) * P) ^ 2 :=
        (sq_le_sq₀ (mul_nonneg hΔ.le hQ) (mul_nonneg (div_nonneg hm hb.le) hP)).2 hdom
      have hh : Δ ^ 2 * (Q * Q) ≤ (m / b) ^ 2 * Q := calc
        _ = (Δ * Q) ^ 2 := by ring
        _ ≤ ((m / b) * P) ^ 2 := hsq
        _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      have he : Δ ^ 2 * Q ≤ (m / b) ^ 2 := by
        rw [← mul_assoc] at hh
        exact le_of_mul_le_mul_right hh hpos
      rw [div_pow]
      exact (le_div_iff₀ (pow_pos hΔ _)).2 (by simpa only [mul_comm Q] using he)
  have hcompare (x : CensusRoster N A) : (censusCount x none : ℝ) ≤ h none * f x := by
    let H := ∑ j, censusFrequency x j * h j
    have hH : 0 < H := meanFitness_pos h _ (fun j => hb.trans_le (hl j))
      (censusFrequency_nonneg x) (censusFrequency_sum hN x)
    have htop : H ≤ h none := calc
      _ ≤ ∑ j, censusFrequency x j * h none := sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hu j) (censusFrequency_nonneg x j)
      _ = _ := by rw [← sum_mul, censusFrequency_sum hN x, one_mul]
    have hmatch : H * f x = (censusCount x none : ℝ) := by
      unfold f weightedOptimumFrequency
      rw [censusFrequency_eq_count]
      change H * ((N : ℝ) * (((censusCount x none : ℝ) / N) / H)) = _
      field_simp [hH.ne', Nat.cast_ne_zero.2 hN.ne']
    rw [← hmatch]
    exact mul_le_mul_of_nonneg_right htop (hf x)
  calc
    _ ≤ ∑ x : LiveCensus N A, π x * (h none * f x.val) ^ 2 := sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (hcompare x.val) _)
        (hπ.2.1 x).le
    _ = (h none) ^ 2 * Q := by unfold Q; simp_rw [mul_pow, mul_left_comm (π _), ← mul_sum]
    _ ≤ (h none) ^ 2 * ((m / b)/Δ) ^ 2 := mul_le_mul_of_nonneg_left hQbound (sq_nonneg _)
    _ = _ := by unfold m Δ; ring

theorem exists_subcritical_census_quasiStationary_optimum_count_sq_bound
    (hS : 0 < S) (hu : 0 < u) (hu' : u < 1) (hνpos : ∀ i, 0 < ν i)
    (ha : ∀ i, a i ≠ 0) {r : ℝ} {p : A → ℝ}
    (hp : IsPositiveMatrixEigenlaw (effectFaceMatrix ν a S u) r p) (hcr : 1 - u < r)
    (ρ : ℕ → ℝ) (π : ∀ n : ℕ, LiveCensus (n+1) A → ℝ)
    (hπ : ∀ n, IsPositiveMatrixEigenlaw
      (censusKilledMatrix ν a S u (Nat.zero_lt_succ n) hν₀ hν hu₀ hu₁) (ρ n) (π n)) :
    ∃ C : ℝ, ∀ n, (∑ x : LiveCensus (n+1) A, π n x * (censusCount x.val none : ℝ) ^ 2) ≤ C := by
  classical
  have hne : (univ : Finset A).Nonempty := by
    by_contra hz
    rw [not_nonempty_iff_eq_empty.mp hz, sum_empty] at hν
    norm_num at hν
  obtain ⟨i, _⟩ := hne
  let : Nonempty A := ⟨i⟩
  obtain ⟨h, hpos, hmax, heig⟩ := exists_subcritical_right_weight ν a S u
    hS hu hu' hν hνpos ha hp hcr
  obtain ⟨i₀, _, hb⟩ := exists_min_image univ h ⟨none, mem_univ _⟩
  let b := h i₀
  have hb₀ : 0 < b := hpos _
  have hmin (j : Option A) : b ≤ h j := hb j (mem_univ j)
  have hupp (j : Option A) : h j ≤ h none := by
    cases j with
    | none => exact le_rfl
    | some i => exact (hmax i).le
  let m := (1 - u) / r
  have hm : 0 < m := div_pos (sub_pos.mpr hu') hp.1
  have hm₁ : m < 1 := (div_lt_one hp.1).2 hcr
  have hm₂ : m ^ 2 < m := by
    rw [pow_two]
    exact mul_lt_of_lt_one_right hm hm₁
  have hlim : Tendsto ρ atTop (𝓝 m) :=
    (census_subcritical_survival_envelope_and_limit ν a S u hν₀ hν hu₀ hu₁
      hS hu hu' hνpos ha hp hcr ρ π hπ).2
  let e := (m - m ^ 2) / 2
  have he : 0 < e := half_pos (sub_pos.mpr hm₂)
  have hmₑ : m ^ 2 + e < m := by dsimp [e]; linarith
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hlim.eventually_const_lt hmₑ)
  let B := h none * (m / b)
  have hB : 0 ≤ B := mul_nonneg (hpos _).le (div_nonneg hm.le hb₀.le)
  refine ⟨max ((B / e) ^ 2) (((n₀ + 1 : ℕ) : ℝ) ^ 2), ?_⟩
  intro n
  by_cases hn : n₀ ≤ n
  · have hlarge := hn₀ n hn
    have hg : m ^ 2 < ρ n := by linarith
    have hbound := census_quasiStationary_optimum_count_sq_le ν a S u hν₀ hν hu₀ hu₁
      (Nat.zero_lt_succ n) h b hb₀ hmin hupp hp.1 heig (hπ n) hg
    apply hbound.trans
    have hv : B / (ρ n - m ^ 2) ≤ B / e :=
      div_le_div_of_nonneg_left hB he (by linarith)
    exact (pow_le_pow_left₀ (div_nonneg hB (sub_pos.mpr hg).le) hv 2).trans
      (le_max_left _ _)
  · have hN : ((n + 1 : ℕ) : ℝ) ≤ ((n₀ + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_succ (le_of_not_ge hn)
    calc
      _ ≤ ∑ x : LiveCensus (n+1) A, π n x * ((n₀ + 1 : ℕ) : ℝ) ^ 2 :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Nat.cast_nonneg _)
            ((by exact_mod_cast censusCount_le x.val none : (censusCount x.val none : ℝ) ≤
              ((n + 1 : ℕ) : ℝ)).trans hN) 2) ((hπ n).2.1 x).le
      _ = ((n₀ + 1 : ℕ) : ℝ) ^ 2 := by rw [← sum_mul, (hπ n).2.2.1, one_mul]
      _ ≤ _ := le_max_right _ _

end Rhone.MarkovChain.HouseOfCards
