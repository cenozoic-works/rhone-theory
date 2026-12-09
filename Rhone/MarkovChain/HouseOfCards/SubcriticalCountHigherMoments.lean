/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.SamplingLaws.FiniteIIDWeightedFactorialMoments
public import Rhone.MarkovChain.HouseOfCards.OptimumCountCovariance
public import Rhone.MarkovChain.HouseOfCards.SubcriticalCountSecondMoment

/-! # Uniform integer moments of the strictly subcritical live census count -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain.HouseOfCards

open Finset Filter
open scoped Topology

variable {A : Type*} [Fintype A] [DecidableEq A] {N : ℕ}
variable (ν a : A → ℝ) (S u : ℝ)
  (hν₀ : ∀ i, 0 ≤ ν i) (hν : ∑ i, ν i = 1) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)

local notation "M" => optimumEffectMatrix (1 - u) (fun j => u * ν j) (effectFaceMatrix ν a S u)

theorem census_weightedOptimumCount_pow_le (hN : 0 < N)
    (h : Option A → ℝ) (b : ℝ) (hb : 0 < b) (hl : ∀ j, b ≤ h j)
    (htop : ∀ j, h j ≤ h none)
    {r : ℝ} (hr : 0 < r) (heig : ∀ i, (∑ j, (M) i j * h j) = r * h i)
    (x : CensusRoster N A) (p : ℕ) :
    let m := (1 - u) / r
    let F (y : CensusRoster N A) := (N : ℝ) * weightedOptimumFrequency h y
    let C := censusChain ν a S u hN hν₀ hν hu₀ hu₁
    C.expect (fun y => F y ^ p) x ≤
      ∑ j ∈ range (p + 1), (Nat.stirlingSecond p j : ℝ) * ((m * F x) ^ j / b ^ (p - j)) := by
  let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let q := mutationSelection ν a S u (censusFrequency x)
  let C := censusChain ν a S u hN hν₀ hν hu₀ hu₁
  let f (y : CensusRoster N A) := weightedOptimumFrequency h y
  let F (y : CensusRoster N A) := (N : ℝ) * f y
  let m := (1 - u) / r
  let Q := q none / ∑ j, q j * h j
  have hq := mutationSelection_prob ν a S u _ hν₀ hν hu₀ hu₁
    (censusFrequency_nonneg x) (censusFrequency_sum hN x)
  have hchild : Q = m * f x :=
    child_weightedOptimum_exact ν a S u hN h (fun j => hb.trans_le (hl j)) hr heig x
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hs : (N : ℝ) * Q = m * F x := by rw [hchild]; unfold F; ring
  have hc (y : CensusRoster N A) : (iidCount none y : ℝ) =
      ∑ i : Fin N, if y i = none then (1 : ℝ) else 0 := by
    unfold iidCount
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have hrow : C.expect (fun y => f y ^ p) x ≤
      ∑ j ∈ range (p + 1), (Nat.stirlingSecond p j : ℝ) *
        (Q ^ j / ((N : ℝ) * b) ^ (p - j)) := by
    have hh := iidExpect_weighted_count_pow_le (I := Fin N) q h none hq.1 hq.2 b hb hl htop p
    dsimp at hh
    rw [Fintype.card_fin] at hh
    simp_rw [hc, ← weightedOptimumFrequency_eq_count_ratio hN] at hh
    exact hh
  have hscale : C.expect (fun y => F y ^ p) x =
      (N : ℝ) ^ p * C.expect (fun y => f y ^ p) x := by
    simp only [FinChain.expect_apply, mul_sum]
    exact sum_congr rfl fun _ _ => by unfold F; rw [mul_pow]; ring
  change C.expect (fun y => F y ^ p) x ≤
    ∑ j ∈ range (p + 1), (Nat.stirlingSecond p j : ℝ) * ((m * F x) ^ j / b ^ (p - j))
  rw [hscale]
  apply (mul_le_mul_of_nonneg_left hrow (pow_nonneg (Nat.cast_nonneg N) _)).trans_eq
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  have hjp : j ≤ p := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hp : (N : ℝ) ^ p = (N : ℝ) ^ j * (N : ℝ) ^ (p - j) :=
    (congrArg (fun k : ℕ => (N : ℝ) ^ k) (by omega : p = j + (p - j))).trans (pow_add _ _ _)
  rw [hp, ← hs, mul_pow (N : ℝ) b, mul_pow (N : ℝ) Q]
  field_simp [hN', hb.ne']

theorem exists_subcritical_census_quasiStationary_optimum_count_pow_bound
    (hS : 0 < S) (hu : 0 < u) (hu' : u < 1) (hνpos : ∀ i, 0 < ν i)
    (ha : ∀ i, a i ≠ 0) {r : ℝ} {p : A → ℝ}
    (hp : IsPositiveMatrixEigenlaw (effectFaceMatrix ν a S u) r p) (hcr : 1 - u < r)
    (ρ : ℕ → ℝ) (π : ∀ n : ℕ, LiveCensus (n + 1) A → ℝ)
    (hπ : ∀ n, IsPositiveMatrixEigenlaw
      (censusKilledMatrix ν a S u (Nat.zero_lt_succ n) hν₀ hν hu₀ hu₁) (ρ n) (π n)) :
    ∀ k : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ n,
      (∑ x : LiveCensus (n + 1) A, π n x * (censusCount x.val none : ℝ) ^ k) ≤ B := by
  classical
  have hne : (univ : Finset A).Nonempty := by
    by_contra hz
    rw [not_nonempty_iff_eq_empty.mp hz, sum_empty] at hν
    norm_num at hν
  obtain ⟨i, _⟩ := hne
  let : Nonempty A := ⟨i⟩
  obtain ⟨h, hpos, hmax, heig⟩ := exists_subcritical_right_weight ν a S u
    hS hu hu' hν hνpos ha hp hcr
  obtain ⟨i₀, _, hi₀⟩ := exists_min_image univ h ⟨none, mem_univ _⟩
  let b := h i₀
  have hb : 0 < b := hpos i₀
  have hl (j : Option A) : b ≤ h j := hi₀ j (mem_univ _)
  have htop (j : Option A) : h j ≤ h none := by
    cases j with
    | none => exact le_rfl
    | some j => exact (hmax j).le
  let m := (1 - u) / r
  have hm : 0 < m := div_pos (sub_pos.mpr hu') hp.1
  have hm₁ : m < 1 := (div_lt_one hp.1).2 hcr
  have hm₂ : m ^ 2 < m := by rw [pow_two]; exact mul_lt_of_lt_one_right hm hm₁
  have hlim : Tendsto ρ atTop (𝓝 m) :=
    (census_subcritical_survival_envelope_and_limit ν a S u hν₀ hν hu₀ hu₁
      hS hu hu' hνpos ha hp hcr ρ π hπ).2
  let ε := (m - m ^ 2) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr hm₂)
  have hlow : m ^ 2 + ε < m := by dsimp [ε]; linarith
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hlim.eventually_const_lt hlow)
  obtain ⟨B₂, hB₂⟩ := exists_subcritical_census_quasiStationary_optimum_count_sq_bound
    ν a S u hν₀ hν hu₀ hu₁ hS hu hu' hνpos ha hp hcr ρ π hπ
  let F (n : ℕ) (y : CensusRoster (n + 1) A) :=
    ((n + 1 : ℕ) : ℝ) * weightedOptimumFrequency h y
  let P (k n : ℕ) := ∑ x : LiveCensus (n + 1) A, π n x * (F n x.val) ^ k
  let c (k j : ℕ) := (Nat.stirlingSecond k j : ℝ) * m ^ j / b ^ (k - j)
  have hc (k j : ℕ) : 0 ≤ c k j := by unfold c; positivity
  have hF (n : ℕ) (y : CensusRoster (n + 1) A) :
      0 ≤ F n y ∧ (censusCount y none : ℝ) / h none ≤ F n y ∧
        F n y ≤ (censusCount y none : ℝ) / b := by
    let : Nonempty (Fin (n + 1)) := ⟨⟨0, Nat.zero_lt_succ n⟩⟩
    simpa only [F, weightedDrawCount_none_eq (Nat.zero_lt_succ n), drawCount_none_eq_censusCount]
      using weightedDrawCount_bounds h none b hb hl htop y
  have hP (k n : ℕ) : 0 ≤ P k n := sum_nonneg fun x _ =>
    mul_nonneg ((hπ n).2.1 x).le (pow_nonneg (hF n x.val).1 _)
  have hrec (k n : ℕ) : (ρ n - m ^ k) * P k n ≤ ∑ j ∈ range k, c k j * P j n := by
    let C := censusChain ν a S u (Nat.zero_lt_succ n) hν₀ hν hu₀ hu₁
    have hp' := census_quasiStationary_expectN_ge_alive ν a S u (Nat.zero_lt_succ n)
      hν₀ hν hu₀ hu₁ (hπ n) 1 (fun y => (F n y) ^ k) (fun y => pow_nonneg (hF n y).1 _)
    rw [pow_one, FinChain.expectN_one] at hp'
    have hrow (x : LiveCensus (n + 1) A) :
        C.expect (fun y => (F n y) ^ k) x.val ≤
          ∑ j ∈ range (k + 1), c k j * (F n x.val) ^ j := by
      refine (census_weightedOptimumCount_pow_le ν a S u hν₀ hν hu₀ hu₁
        (Nat.zero_lt_succ n) h b hb hl htop hp.1 heig x.val k).trans_eq ?_
      apply sum_congr rfl
      intro j _
      unfold c
      rw [mul_pow]
      ring
    have hsum : ρ n * P k n ≤ ∑ j ∈ range (k + 1), c k j * P j n := calc
      _ ≤ ∑ x : LiveCensus (n + 1) A, π n x * C.expect (fun y => (F n y) ^ k) x.val := hp'
      _ ≤ ∑ x : LiveCensus (n + 1) A,
          π n x * ∑ j ∈ range (k + 1), c k j * (F n x.val) ^ j :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hrow x) ((hπ n).2.1 x).le
      _ = _ := by
        unfold P
        simp_rw [mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro j _
        exact sum_congr rfl fun x _ => by ring
    rw [sum_range_succ] at hsum
    have hcself : c k k = m ^ k := by simp [c, Nat.stirlingSecond_self]
    rw [hcself] at hsum
    linarith only [hsum]
  have hbound (k : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ n, P k n ≤ B := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases hk : k < 2
      · interval_cases k
        · exact ⟨1, one_pos.le, fun n => by
            simpa only [P, pow_zero, mul_one] using (hπ n).2.2.1.le⟩
        · refine ⟨1 + max 0 B₂ / b ^ 2, by positivity, fun n => ?_⟩
          have hquad : P 2 n ≤ B₂ / b ^ 2 := calc
            _ ≤ ∑ x : LiveCensus (n + 1) A, π n x * ((censusCount x.val none : ℝ) / b) ^ 2 :=
              sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (hF n x.val).1 (hF n x.val).2.2 2) ((hπ n).2.1 x).le
            _ = (∑ x : LiveCensus (n + 1) A,
                π n x * (censusCount x.val none : ℝ) ^ 2) / b ^ 2 := by
              simp_rw [div_pow, ← mul_div_assoc, ← sum_div]
            _ ≤ _ := div_le_div_of_nonneg_right (hB₂ n) (sq_nonneg _)
          calc
            _ ≤ 1 + P 2 n := by
              unfold P
              rw [← (hπ n).2.2.1, ← sum_add_distrib]
              exact sum_le_sum fun x _ => by
                simpa only [pow_one] using (show π n x * F n x.val ≤
                    π n x + π n x * F n x.val ^ 2 from by
                  calc
                    _ ≤ π n x * (1 + F n x.val ^ 2) :=
                      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (F n x.val - 1)])
                        ((hπ n).2.1 x).le
                    _ = _ := by rw [mul_add, mul_one])
            _ ≤ _ := add_le_add le_rfl
              (hquad.trans (div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg _)))
      · have hmₖ : m ^ k ≤ m ^ 2 := pow_le_pow_of_le_one hm.le hm₁.le (le_of_not_gt hk)
        have hgap (n : ℕ) (hn : n₀ ≤ n) : ε ≤ ρ n - m ^ k := by
          linarith only [hn₀ n hn, hmₖ]
        have hex (j : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ (j < k → ∀ n, P j n ≤ B) := by
          by_cases hj : j < k
          · obtain ⟨B, hB, hh⟩ := ih j hj
            exact ⟨B, hB, fun _ => hh⟩
          · exact ⟨0, le_rfl, fun hf => (hj hf).elim⟩
        choose B hB hBn using hex
        let Q := ∑ j ∈ range k, c k j * B j
        let V := (((n₀ + 1 : ℕ) : ℝ) / b) ^ k
        have hQ : 0 ≤ Q := sum_nonneg fun j _ => mul_nonneg (hc k j) (hB j)
        refine ⟨max (Q / ε) V, (div_nonneg hQ hε.le).trans (le_max_left _ _), fun n => ?_⟩
        by_cases hn : n₀ ≤ n
        · apply le_trans _ (le_max_left _ _)
          apply (le_div_iff₀ hε).2
          rw [mul_comm]
          exact ((mul_le_mul_of_nonneg_right (hgap n hn) (hP k n)).trans (hrec k n)).trans
            (sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
              (hBn j (mem_range.mp hj) n) (hc k j))
        · refine le_trans ?_ (le_max_right _ _)
          have hN : ((n + 1 : ℕ) : ℝ) ≤ ((n₀ + 1 : ℕ) : ℝ) := by
            exact_mod_cast Nat.succ_le_succ (le_of_not_ge hn)
          calc
            _ ≤ ∑ x : LiveCensus (n + 1) A, π n x * V := by
              unfold P
              apply sum_le_sum
              intro x _
              apply mul_le_mul_of_nonneg_left _ ((hπ n).2.1 x).le
              apply pow_le_pow_left₀ (hF n x.val).1
              exact (hF n x.val).2.2.trans (div_le_div_of_nonneg_right
                ((by exact_mod_cast censusCount_le x.val none : (censusCount x.val none : ℝ) ≤
                  ((n + 1 : ℕ) : ℝ)).trans hN) hb.le)
            _ = _ := by rw [← sum_mul, (hπ n).2.2.1, one_mul]
  intro k
  obtain ⟨B, hB, hBk⟩ := hbound k
  refine ⟨(h none) ^ k * B, mul_nonneg (pow_nonneg (hpos none).le _) hB, fun n => ?_⟩
  calc
    _ ≤ ∑ x : LiveCensus (n + 1) A, π n x * (h none * F n x.val) ^ k := by
      apply sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ ((hπ n).2.1 x).le
      apply pow_le_pow_left₀ (Nat.cast_nonneg _)
      rw [mul_comm]
      exact (div_le_iff₀ (hpos none)).mp (hF n x.val).2.1
    _ = (h none) ^ k * P k n := by unfold P; simp_rw [mul_pow, mul_left_comm (π n _), ← mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hBk n) (pow_nonneg (hpos none).le _)

end Rhone.MarkovChain.HouseOfCards
