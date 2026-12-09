/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.SamplingLaws.FiniteIIDWeightedCountExponential
public import Rhone.MarkovChain.HouseOfCards.SubcriticalCountHigherMoments

/-! # A uniform exponential moment of the strictly subcritical live count -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain.HouseOfCards

open Finset

variable {A : Type*} [Fintype A] [DecidableEq A] {N : ℕ}
variable (ν a : A → ℝ) (S u : ℝ)
  (hν₀ : ∀ i, 0 ≤ ν i) (hν : ∑ i, ν i = 1) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)

local notation "M" => optimumEffectMatrix (1 - u) (fun j => u * ν j) (effectFaceMatrix ν a S u)

theorem census_weightedOptimumCount_exp_le (hN : 0 < N)
    (h : Option A → ℝ) (b : ℝ) (hb : 0 < b) (hl : ∀ j, b ≤ h j) (htop : ∀ j, h j ≤ h none)
    {r : ℝ} (hr : 0 < r) (heig : ∀ i, (∑ j, (M) i j * h j) = r * h i)
    (x : CensusRoster N A) {t : ℝ} (ht : 0 ≤ t) :
    let m := (1 - u) / r
    let F (y : CensusRoster N A) := (N : ℝ) * weightedOptimumFrequency h y
    let C := censusChain ν a S u hN hν₀ hν hu₀ hu₁
    C.expect (fun y => Real.exp (t * F y)) x ≤
      Real.exp (b * m * (Real.exp (t / b) - 1) * F x) := by
  let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let q := mutationSelection ν a S u (censusFrequency x)
  have hq := mutationSelection_prob ν a S u _ hν₀ hν hu₀ hu₁
    (censusFrequency_nonneg x) (censusFrequency_sum hN x)
  have hh := iidExpect_exp_weightedDrawCount_le (I := Fin N) q h none hq.1 hq.2
    b hb hl htop ht
  dsimp only at hh ⊢
  rw [Fintype.card_fin] at hh
  simp_rw [weightedDrawCount_none_eq hN] at hh
  rw [child_weightedOptimum_exact ν a S u hN h (fun j => hb.trans_le (hl j))
    hr heig x] at hh
  refine hh.trans_eq ?_
  congr 1
  ring

private theorem exp_rate_lt (m b : ℝ) (hm : 0 < m) (hm' : m < 1) (hb : 0 < b) :
    let t := b * ((1 - m) / 2)
    b * m * (Real.exp (t / b) - 1) ≤ ((1 + m) / 2) * t := by
  let x := (1 - m) / 2
  have hx : 0 ≤ x := by unfold x; linarith
  have hx' : x ≤ 1 := by unfold x; linarith
  have hh := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le ((abs_of_nonneg hx).trans_le hx'))).2
  change b * m * (Real.exp (b * x / b) - 1) ≤ (1 + m) / 2 * (b * x)
  rw [mul_div_cancel_left₀ _ hb.ne']
  have h₁ : m * (1 + x) ≤ (1 + m) / 2 := by
    unfold x
    nlinarith [sq_nonneg (1 - m)]
  calc
    _ ≤ b * m * (x + x ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith only [hh]) (mul_nonneg hb.le hm.le)
    _ = (b * x) * (m * (1 + x)) := by ring
    _ ≤ (b * x) * ((1 + m) / 2) := mul_le_mul_of_nonneg_left h₁ (mul_nonneg hb.le hx)
    _ = _ := mul_comm _ _

private theorem exp_smaller_rate_le (t κ α : ℝ) (ht : 0 < t) (hκ : 0 ≤ κ)
    (hκ' : κ < 1) (hα : 0 < α) :
    ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ, 0 ≤ x → Real.exp (κ * t * x) ≤ α * Real.exp (t * x) + B := by
  let d := (1 - κ) * t
  have hd : 0 < d := mul_pos (sub_pos.mpr hκ') ht
  let L := (1 / α) / d
  have hL : 0 < L := div_pos (div_pos one_pos hα) hd
  refine ⟨Real.exp (κ * t * L), Real.exp_pos _, fun x _ => ?_⟩
  by_cases hx : x ≤ L
  · have h := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx (mul_nonneg hκ ht.le))
    exact h.trans (le_add_of_nonneg_left (mul_nonneg hα.le (Real.exp_pos _).le))
  · have hhigh : 1 / α ≤ d * x := by
      have h := (div_le_iff₀ hd).mp (le_of_not_ge hx)
      simpa only [mul_comm d x] using h
    have hA : 1 / α ≤ Real.exp (d * x) := hhigh.trans
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
    have heA : Real.exp (-(d * x)) ≤ α := by
      rw [Real.exp_neg]
      apply (inv_le_comm₀ (Real.exp_pos _) hα).2
      simpa only [one_div] using hA
    calc
      _ = Real.exp (-(d * x)) * Real.exp (t * x) := by
        rw [← Real.exp_add]
        congr 1
        unfold d
        ring
      _ ≤ α * Real.exp (t * x) := mul_le_mul_of_nonneg_right heA (Real.exp_pos _).le
      _ ≤ _ := le_add_of_nonneg_right (Real.exp_pos _).le

theorem exists_subcritical_census_quasiStationary_optimum_count_exp_bound
    (hS : 0 < S) (hu : 0 < u) (hu' : u < 1) (hνpos : ∀ i, 0 < ν i)
    (ha : ∀ i, a i ≠ 0) {r : ℝ} {p : A → ℝ}
    (hp : IsPositiveMatrixEigenlaw (effectFaceMatrix ν a S u) r p) (hcr : 1 - u < r)
    (ρ : ℕ → ℝ) (π : ∀ n : ℕ, LiveCensus (n + 1) A → ℝ)
    (hπ : ∀ n, IsPositiveMatrixEigenlaw
      (censusKilledMatrix ν a S u (Nat.zero_lt_succ n) hν₀ hν hu₀ hu₁) (ρ n) (π n)) :
    ∃ t C : ℝ, 0 < t ∧ 0 < C ∧ ∀ n,
      (∑ x : LiveCensus (n + 1) A, π n x * Real.exp (t * (censusCount x.val none : ℝ))) ≤ C := by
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
  have hm' : m < 1 := (div_lt_one hp.1).2 hcr
  obtain ⟨D, hD, hρ⟩ := (census_subcritical_survival_envelope_and_limit ν a S u
    hν₀ hν hu₀ hu₁ hS hu hu' hνpos ha hp hcr ρ π hπ).1
  let α := m / (2 * (1 + D))
  have hα : 0 < α := div_pos hm (mul_pos (by norm_num) (by linarith))
  have hρlo (n : ℕ) : 2 * α ≤ ρ n := by
    have hN : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    calc
      _ = m / (1 + D) := by
        unfold α
        field_simp [show 1 + D ≠ 0 by positivity]
      _ ≤ m / (1 + D / ((n + 1 : ℕ) : ℝ)) :=
        div_le_div_of_nonneg_left hm.le (by positivity)
          (add_le_add le_rfl (div_le_self hD hN))
      _ ≤ _ := (hρ n).1
  let t := b * ((1 - m) / 2)
  let κ := (1 + m) / 2
  have ht : 0 < t := mul_pos hb (half_pos (sub_pos.mpr hm'))
  have hκ : 0 ≤ κ := by unfold κ; positivity
  have hκ' : κ < 1 := by unfold κ; linarith
  obtain ⟨B, hB, hbound⟩ := exp_smaller_rate_le t κ α ht hκ hκ' hα
  refine ⟨t / h none, (B + 1) / α, div_pos ht (hpos _),
    div_pos (add_pos hB one_pos) hα, fun n => ?_⟩
  let : Nonempty (Fin (n + 1)) := ⟨⟨0, Nat.zero_lt_succ n⟩⟩
  let C := censusChain ν a S u (Nat.zero_lt_succ n) hν₀ hν hu₀ hu₁
  let F (y : CensusRoster (n + 1) A) :=
    ((n + 1 : ℕ) : ℝ) * weightedOptimumFrequency h y
  let g (y : CensusRoster (n + 1) A) := Real.exp (t * F y) - 1
  let E := ∑ x : LiveCensus (n + 1) A, π n x * Real.exp (t * F x.val)
  have hF (y : CensusRoster (n + 1) A) :
      0 ≤ F y ∧ (censusCount y none : ℝ) / h none ≤ F y := by
    dsimp only [F]
    rw [← weightedDrawCount_none_eq (Nat.zero_lt_succ n), ← drawCount_none_eq_censusCount]
    exact ⟨(weightedDrawCount_bounds h none b hb hl htop y).1,
      (weightedDrawCount_bounds h none b hb hl htop y).2.1⟩
  have hrow (x : CensusRoster (n + 1) A) :
      C.expect g x ≤ α * Real.exp (t * F x) + B := by
    have hrow := census_weightedOptimumCount_exp_le ν a S u hν₀ hν hu₀ hu₁ (Nat.zero_lt_succ n)
      h b hb hl htop hp.1 heig x ht.le
    have hstep : C.expect (fun y => Real.exp (t * F y)) x ≤ Real.exp (κ * t * F x) :=
      hrow.trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (exp_rate_lt m b hm hm' hb) (hF x).1))
    have hg (y : CensusRoster (n + 1) A) : g y ≤ Real.exp (t * F y) :=
      sub_le_self _ one_pos.le
    have hm : C.expect g x ≤ C.expect (fun y => Real.exp (t * F y)) x :=
      sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hg y) (C.nonneg x y)
    exact hm.trans (hstep.trans (hbound _ (hF x).1))
  have hg₀ (x : CensusRoster (n + 1) A) : 0 ≤ g x :=
    sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg ht.le (hF x).1))
  have htraj := census_quasiStationary_expectN_ge_alive ν a S u (Nat.zero_lt_succ n)
    hν₀ hν hu₀ hu₁ (hπ n) 1 g hg₀
  rw [pow_one, FinChain.expectN_one] at htraj
  have hsum : (∑ x : LiveCensus (n + 1) A, π n x * g x.val) = E - 1 := by
    unfold g E
    simp_rw [mul_sub, mul_one, sum_sub_distrib, (hπ n).2.2.1]
  rw [hsum] at htraj
  have hE : 0 ≤ E := sum_nonneg fun x _ =>
    mul_nonneg ((hπ n).2.1 x).le (Real.exp_pos _).le
  have hE' : ρ n * (E - 1) ≤ α * E + B := calc
    _ ≤ ∑ x : LiveCensus (n + 1) A, π n x * C.expect g x.val := htraj
    _ ≤ ∑ x : LiveCensus (n + 1) A, π n x * (α * Real.exp (t * F x.val) + B) :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hrow x.val) ((hπ n).2.1 x).le
    _ = _ := by
      unfold E
      simp_rw [mul_add, sum_add_distrib, mul_left_comm (π n _) α, ← mul_sum,
        ← sum_mul, (hπ n).2.2.1, one_mul]
  have hlimit : E ≤ (B + 1) / α := by
    apply (le_div_iff₀ hα).mpr
    have h := mul_le_mul_of_nonneg_right (hρlo n) hE
    nlinarith only [hE', h, (hρ n).2.trans hm'.le]
  apply le_trans _ hlimit
  unfold E
  apply sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left _ ((hπ n).2.1 x).le
  apply Real.exp_le_exp.mpr
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hF x.val).2 ht.le

end Rhone.MarkovChain.HouseOfCards
