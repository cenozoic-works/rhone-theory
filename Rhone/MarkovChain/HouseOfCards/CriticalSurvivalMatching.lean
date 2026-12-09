/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.HouseOfCards.CriticalReciprocalDeficit
public import Rhone.MarkovChain.HouseOfCards.OptimumCountCovariance
public import Rhone.MarkovChain.HouseOfCards.CriticalSurvival

/-! # A matching lower critical survival deficit from the reciprocal test -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain.HouseOfCards

open Finset

variable {A : Type*} [Fintype A] [DecidableEq A] {N : ℕ}
variable (ν a : A → ℝ) (S u : ℝ)
  (hν₀ : ∀ i, 0 ≤ ν i) (hν : ∑ i, ν i = 1) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)
variable (hN : 0 < N)

local notation "C" => censusChain ν a S u hN hν₀ hν hu₀ hu₁
local notation "K" => censusKilledMatrix ν a S u hN hν₀ hν hu₀ hu₁
local notation "M" => optimumEffectMatrix (1 - u) (fun j => u * ν j) (effectFaceMatrix ν a S u)

theorem census_critical_reciprocalCutoff_expect_le (hu : 0 < u) (hu' : u < 1)
    (h : Option A → ℝ) (b : ℝ) (hb : 0 < b) (hl : ∀ j, b ≤ h j) (htop : ∀ j, h j ≤ h none)
    (heig : ∀ i : Option A, (∑ j, (M) i j * h j) =
      (1 - u) * h i + if i = none then 1 - u else 0)
    (x : CensusRoster N A) :
    let L := Real.sqrt (N : ℝ)
    let δ := b / (h none) ^ 2
    let B := 1 + (h none + 1) / b
    let ε := min (1 / 3 : ℝ) (δ ^ 2 * (b * u) / (4 * B))
    let F (y : CensusRoster N A) := (N : ℝ) * weightedOptimumFrequency h y
    (C).expect (fun y => reciprocalCutoff L (F y)) x ≤
      (1 - ε / L) * reciprocalCutoff L (F x) := by
  let : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  let L := Real.sqrt (N : ℝ)
  let δ := b / (h none)^2
  let B := 1 + (h none + 1) / b
  let ε := min (1 / 3 : ℝ) (δ^2 * (b*u)/(4*B))
  let F (y : CensusRoster N A) := (N : ℝ) * weightedOptimumFrequency h y
  let s := F x / (1 + F x / (N : ℝ))
  let μ := (C).expect F x
  let p := mutationSelection ν a S u (censusFrequency x) none
  let m := (N : ℝ) * p
  let v := m * (1-p)
  let D (y : CensusRoster N A) := (censusCount y none : ℝ) - m
  let g := reciprocalCutoff L
  have hN₀ : 0 < (N : ℝ) := by exact_mod_cast hN
  have hL : 1 ≤ L := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hN)
  have hLp : 0 < L := one_pos.trans_le hL
  have hL₂ : L^2 = N := Real.sq_sqrt hN₀.le
  have hh : 0 < h none := hb.trans_le (hl none)
  have hδ : 0 ≤ δ := div_nonneg hb.le (sq_nonneg _)
  have hB : 0 < B := by unfold B; positivity
  have hε : ε ≤ 1/3 := min_le_left _ _
  have hε₂ : ε ≤ δ^2*(b*u)/(4*B) := min_le_right _ _
  have hsmall : 0 ≤ 1 - ε/L := by
    apply sub_nonneg.mpr
    apply (div_le_one hLp).2
    exact hε.trans ((by norm_num : (1/3:ℝ) ≤ 1).trans hL)
  have hbounds (y : CensusRoster N A) :
      0 ≤ F y ∧ (censusCount y none : ℝ) / h none ≤ F y ∧
        F y ≤ (censusCount y none : ℝ) / b := by
    simpa only [weightedDrawCount_none_eq hN, drawCount_none_eq_censusCount] using
      weightedDrawCount_bounds h none b hb hl htop y
  have hμ : 0 ≤ μ := sum_nonneg fun y _ => mul_nonneg ((C).nonneg _ _) (hbounds y).1
  have hμs : μ ≤ s := (census_critical_weightedCount_moments ν a S u hν₀ hν hu₀ hu₁ hN hu'
    h b hb hl htop heig x).2.1
  have hs : s ≤ F x := div_le_self (hbounds x).1
    (le_add_of_nonneg_right (div_nonneg (hbounds x).1 hN₀.le))
  have hμF := hμs.trans hs
  change (C).expect (fun y => g (F y)) x ≤ (1 - ε/L) * g (F x)
  by_cases hhigh : L ≤ F x
  · have hG : (C).expect (fun y => g (F y)) x ≤ g μ :=
      FinChain.reciprocalCutoff_expect_le (C) L hLp F (fun y => (hbounds y).1) x
    have hgS : g μ ≤ g s := reciprocalCutoff_monoOn hLp hμ (hμ.trans hμs) hμs
    have hS : g s ≤ (1 - (1/3:ℝ)/L) * g (F x) := by
      unfold s g
      rw [← hL₂]
      exact reciprocalCutoff_criticalDrift_le hL hhigh
    have hg : 0 ≤ g (F x) := div_nonneg (mul_nonneg hLp.le (hbounds x).1)
      (add_pos_of_pos_of_nonneg hLp (hbounds x).1).le
    exact hG.trans (hgS.trans (hS.trans (mul_le_mul_of_nonneg_right
      (sub_le_sub_left (div_le_div_of_nonneg_right hε hLp.le) _) hg)))
  · have ha : μ ≤ L := hμF.trans (le_of_not_ge hhigh)
    have hcnt : (C).expect (fun y => (censusCount y none : ℝ)) x = m := by
      rw [censusCount_expect_eq_binom ν a S u hN hν₀ hν hu₀ hu₁ x none
        (fun k : ℕ => (k : ℝ)), sum_binomRow_mul]
    have hcntLo : b*μ ≤ m := by
      rw [← hcnt, FinChain.expect_apply]
      unfold μ
      rw [FinChain.expect_apply, mul_sum]
      apply sum_le_sum
      intro y _
      have he := (le_div_iff₀ hb).1 (hbounds y).2.2
      nlinarith [mul_le_mul_of_nonneg_left he ((C).nonneg x y)]
    have hcntHi : m ≤ h none * μ := by
      rw [← hcnt, FinChain.expect_apply]
      unfold μ
      rw [FinChain.expect_apply, mul_sum]
      apply sum_le_sum
      intro y _
      have he := (div_le_iff₀ hh).1 (hbounds y).2.1
      nlinarith [mul_le_mul_of_nonneg_left he ((C).nonneg x y)]
    have hp₀ : 0 ≤ p := (mutationSelection_prob ν a S u _ hν₀ hν hu₀ hu₁
      (censusFrequency_nonneg x) (censusFrequency_sum hN x)).1 _
    have hp₁ : p ≤ 1-u := censusChild_optimum_le ν a S u hN hu₁ x
    have hm₀ : 0 ≤ m := mul_nonneg hN₀.le hp₀
    have hv : 0 ≤ v := mul_nonneg hm₀ (by linarith)
    have hvmean : (b*u)*μ ≤ v := calc
      _ = u*(b*μ) := by ring
      _ ≤ u*m := mul_le_mul_of_nonneg_left hcntLo hu.le
      _ ≤ _ := by rw [mul_comm u]; exact mul_le_mul_of_nonneg_left (by linarith) hm₀
    have hc := census_weightedOptimumCount_covariance_ge ν a S u hν₀ hν hu₀ hu₁ hN
      h b hb hl htop x
    have hcov : δ*v ≤ (C).expect (fun y => (F y-μ)*D y) x := hc
    have he₁ : (C).expect (fun y => (D y)^2) x = v := by
      unfold D
      rw [censusCount_expect_eq_binom ν a S u hN hν₀ hν hu₀ hu₁ x none
        (fun k : ℕ => ((k : ℝ)-m)^2)]
      exact sum_binomRow_centered_sq N p
    have he₂ : (C).expect (fun y => (censusCount y none : ℝ)*(D y)^2) x = (m+1-2*p)*v := by
      unfold D
      rw [censusCount_expect_eq_binom ν a S u hN hν₀ hν hu₀ hu₁ x none
        (fun k : ℕ => (k : ℝ)*((k : ℝ)-m)^2)]
      exact sum_binomRow_count_mul_centered_sq N p
    have hden₀ : (C).expect (fun y => (L+F y)*(D y)^2) x ≤ (L+(m+1)/b)*v := by
      calc
        _ ≤ (C).expect (fun y => (L+(censusCount y none : ℝ)/b)*(D y)^2) x := by
          simp only [FinChain.expect_apply]
          exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (add_le_add le_rfl (hbounds y).2.2) (sq_nonneg _))
            ((C).nonneg x y)
        _ = L*v + (1/b)*((m+1-2*p)*v) := by
          rw [← he₂, ← he₁]
          simp only [FinChain.expect_apply, mul_sum]
          rw [← sum_add_distrib]
          exact sum_congr rfl fun _ _ => by ring
        _ ≤ _ := calc
          _ ≤ L*v + (1/b)*((m+1)*v) := add_le_add le_rfl (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (sub_le_self _ (mul_nonneg (by norm_num) hp₀)) hv)
            (div_nonneg one_pos.le hb.le))
          _ = _ := by ring
    have hcntBound : m ≤ h none * L := hcntHi.trans (mul_le_mul_of_nonneg_left ha hh.le)
    have hden : (C).expect (fun y => (L+F y)*(D y)^2) x ≤ (B*L)*v := by
      apply hden₀.trans
      apply mul_le_mul_of_nonneg_right _ hv
      unfold B
      have hh' : m+1 ≤ (h none + 1)*L := calc
        _ ≤ h none * L + L := add_le_add hcntBound hL
        _ = _ := by ring
      calc
        _ ≤ L + ((h none + 1)*L)/b :=
          add_le_add le_rfl (div_le_div_of_nonneg_right hh' hb.le)
        _ = _ := by ring
    have he := FinChain.reciprocalCutoff_expect_le_of_cov_small (C) L hLp F D
      (fun y => (hbounds y).1) x δ v B (b*u) hδ hv hB (mul_nonneg hb.le hu.le)
      ha hvmean hcov hden
    have hg : 0 ≤ g μ := div_nonneg (mul_nonneg hLp.le hμ)
      (add_pos_of_pos_of_nonneg hLp hμ).le
    exact he.trans ((mul_le_mul_of_nonneg_right
      (sub_le_sub_left (div_le_div_of_nonneg_right hε₂ hLp.le) _) hg).trans
        (mul_le_mul_of_nonneg_left (reciprocalCutoff_monoOn hLp hμ (hbounds x).1 hμF) hsmall))

theorem census_critical_quasiStationary_survival_deficit_ge (hu : 0 < u) (hu' : u < 1)
    (h : Option A → ℝ) (b : ℝ) (hb : 0 < b) (hl : ∀ j, b ≤ h j) (htop : ∀ j, h j ≤ h none)
    (heig : ∀ i : Option A, (∑ j, (M) i j * h j) =
      (1 - u) * h i + if i = none then 1 - u else 0)
    {ρ : ℝ} {π : LiveCensus N A → ℝ} (hπ : IsPositiveMatrixEigenlaw (K) ρ π) :
    let δ := b / (h none) ^ 2
    let B := 1 + (h none + 1) / b
    let ε := min (1 / 3 : ℝ) (δ ^ 2 * (b * u) / (4 * B))
    ε / Real.sqrt (N : ℝ) ≤ 1 - ρ := by
  let L := Real.sqrt (N : ℝ)
  let δ := b / (h none)^2
  let B := 1 + (h none + 1) / b
  let ε := min (1 / 3 : ℝ) (δ^2 * (b*u)/(4*B))
  let F (y : CensusRoster N A) := (N : ℝ) * weightedOptimumFrequency h y
  let g (y : CensusRoster N A) := reciprocalCutoff L (F y)
  have hN₀ : 0 < (N : ℝ) := by exact_mod_cast hN
  have hL : 0 < L := Real.sqrt_pos.2 hN₀
  have hgp (x : LiveCensus N A) : 0 < g x.val := by
    apply reciprocalCutoff_pos hL
    have hh (i : Option A) : 0 < h i := hb.trans_le (hl i)
    have hden := meanFitness_pos h (censusFrequency x.val) hh
      (censusFrequency_nonneg x.val) (censusFrequency_sum hN x.val)
    exact mul_pos hN₀ (div_pos (censusFrequency_optimum_pos_of_live hN x) hden)
  let y₀ : LiveCensus N A := ⟨fun _ => none, allOptimum_mem_liveCensus hN⟩
  let G := ∑ x : LiveCensus N A, π x * g x.val
  have hG : 0 < G := sum_pos' (fun x _ => mul_nonneg (hπ.2.1 x).le (hgp x).le)
    ⟨y₀, mem_univ _, mul_pos (hπ.2.1 y₀) (hgp y₀)⟩
  have hzero (y : CensusRoster N A) (hy : y ∈ optimumFree N A) : g y = 0 := by
    unfold g F weightedOptimumFrequency
    rw [censusFrequency_none_of_mem_optimumFree hy, zero_div, mul_zero, reciprocalCutoff_zero]
  have hcmp : ρ * G ≤ (1 - ε / L) * G := calc
    _ = ∑ x : LiveCensus N A, π x * (C).expect g x.val :=
      (census_quasiStationary_expect_eq_of_zero_extinct ν a S u hν₀ hν hu₀ hu₁ hN g hzero hπ).symm
    _ ≤ ∑ x : LiveCensus N A, π x * ((1 - ε / L) * g x.val) :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
        (census_critical_reciprocalCutoff_expect_le ν a S u hν₀ hν hu₀ hu₁ hN hu hu'
          h b hb hl htop heig x.val) (hπ.2.1 x).le
    _ = _ := by
      unfold G
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
  change ε / L ≤ 1 - ρ
  linarith [le_of_mul_le_mul_right hcmp hG]

theorem exists_critical_census_quasiStationary_survival_lower_envelope
    (hS : 0 < S) (hu : 0 < u) (hu' : u < 1)
    (ha : ∀ i, a i ≠ 0) (hα : optimumMass ν a S u = 0)
    (ρ : ℕ → ℝ) (π : ∀ n : ℕ, LiveCensus (n + 1) A → ℝ)
    (hπ : ∀ n, IsPositiveMatrixEigenlaw
      (censusKilledMatrix ν a S u (Nat.zero_lt_succ n) hν₀ hν hu₀ hu₁) (ρ n) (π n)) :
    ∃ c : ℝ, 0 < c ∧ ∀ n, c / Real.sqrt (((n + 1 : ℕ) : ℝ)) ≤ 1 - ρ n := by
  classical
  obtain ⟨h, hpos, htop, heig⟩ := exists_critical_right_weight ν a S u hS hν ha hα
  obtain ⟨i, _, hi⟩ := exists_min_image univ h ⟨none, mem_univ _⟩
  let b := h i
  have hb : 0 < b := hpos i
  have hl (j : Option A) : b ≤ h j := hi j (mem_univ _)
  let δ := b / (h none) ^ 2
  let B := 1 + (h none + 1) / b
  have hδ : 0 < δ := div_pos hb (sq_pos_of_pos (hpos none))
  have hB : 0 < B := add_pos one_pos (div_pos (add_pos (hpos none) one_pos) hb)
  refine ⟨min (1 / 3 : ℝ) (δ ^ 2 * (b * u) / (4 * B)), lt_min (by norm_num) ?_, ?_⟩
  · exact div_pos (mul_pos (pow_pos hδ _) (mul_pos hb hu)) (mul_pos (by norm_num) hB)
  · intro n
    exact census_critical_quasiStationary_survival_deficit_ge ν a S u hν₀ hν hu₀ hu₁
      (Nat.zero_lt_succ n) hu hu' h b hb hl htop heig (hπ n)

end Rhone.MarkovChain.HouseOfCards
