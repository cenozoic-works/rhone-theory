/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.KingmanRateScaling
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # Background selection in the zero-recombination mutation-class coalescent

In the equal-effect mutation-class coalescent approximation without recombination, deleterious
load classes at deterministic balance follow `Poisson(u / (2 * s * h))`, backward mutation loss
occurs at rate `k * s * h` from class `k` to `k - 1`, and lineages in the mutation-free class
follow a neutral Kingman coalescent with effective size `N * exp (-u / (2 * s * h))`.

Source: durrett2008, sec. 6.3, Theorem 6.7, p. 211 and eq. (6.19), p. 212. -/

@[expose] public section

namespace Rhone.Coalescent

open Filter Finset MarkovChain MeasureTheory
open scoped ENNReal Topology

/-- Equilibrium frequency of deleterious load class `k` under `Poisson(lam)`. -/
noncomputable def gameteLoadWeight (lam : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-lam) * lam ^ k / (k.factorial : ℝ)

/-- Mutation-free class frequency `f₀ = exp (-u / (2 * s * h))` in Durrett eq. (6.19). -/
theorem gameteMutationFree_eq (u s h : ℝ) :
    gameteLoadWeight (u / (2 * s * h)) 0 = Real.exp (-(u / (2 * s * h))) := by
  simp [gameteLoadWeight]

/-- Exact backward mutation-loss rate from load class `k + 1` to load class `k` at
`Poisson(u / (2 * s * h))` balance equals `(k + 1) * s * h`. -/
theorem gameteBackwardRate_eq {u s h : ℝ} (hu : u ≠ 0) (hs : s ≠ 0) (hh : h ≠ 0) (k : ℕ) :
    (u / 2) * gameteLoadWeight (u / (2 * s * h)) k /
        gameteLoadWeight (u / (2 * s * h)) (k + 1) =
      ((k + 1 : ℕ) : ℝ) * (s * h) := by
  unfold gameteLoadWeight
  have hexp : Real.exp (-(u / (2 * s * h))) ≠ 0 := (Real.exp_pos _).ne'
  have hkf : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hlam : u / (2 * s * h) ≠ 0 := by
    apply div_ne_zero hu
    exact mul_ne_zero (mul_ne_zero two_ne_zero hs) hh
  have hpow : (u / (2 * s * h)) ^ k ≠ 0 := pow_ne_zero k hlam
  rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]
  field_simp [hexp, hkf, hk1, hpow, hs, hh]

/-- Class-0 `n`-lineage coalescent under background selection with effective size
`N * exp (-u / (2 * s * h))` (pair coalescence rate `exp (u / (2 * s * h))`). -/
noncomputable def bgsClassZeroChain (n : ℕ) (u s h : ℝ) : RateChain (Fin (n + 1)) :=
  blockChainAtRate n (Real.exp (u / (2 * s * h))) (Real.exp_pos _)

/-- The class-0 background-selection genealogy has the exact neutral Kingman jump chain. -/
theorem bgsClassZeroChain_jumpChain (n : ℕ) (u s h : ℝ) :
    (bgsClassZeroChain n u s h).jumpChain = (blockChain n).jumpChain :=
  (blockChain n).scaled_jumpChain _ (Real.exp_pos _)

/-- Coalescence rate from `k` lineages in the mutation-free class. -/
theorem bgsClassZeroChain_rate (n : ℕ) (u s h : ℝ) (k : Fin (n + 1)) :
    (bgsClassZeroChain n u s h).rate k =
      Real.exp (u / (2 * s * h)) * ((Nat.choose (k : ℕ) 2 : ℚ) : ℝ) :=
  blockChainAtRate_rate n (Real.exp (u / (2 * s * h))) (Real.exp_pos _) k

/-- Expected TMRCA of `n` lineages in the mutation-free class equals
`exp (-u / (2 * s * h)) * E[TMRCA_Kingman]`. -/
theorem bgsClassZero_lintegral_tmrca (n : ℕ) (u s h : ℝ) :
    ∫⁻ p, tmrcaAtRate n (Real.exp (u / (2 * s * h))) (Real.exp_pos _) p
        ∂(bgsClassZeroChain n u s h).jumpHoldLaw (Fin.last n) =
      ENNReal.ofReal (Real.exp (-(u / (2 * s * h))) * (expTMRCA n : ℝ)) := by
  rw [bgsClassZeroChain, lintegral_tmrcaAtRate]
  congr 1
  rw [Real.exp_neg, div_eq_mul_inv, mul_comm]

/-- Explicit TMRCA mean `exp (-u / (2 * s * h)) * 2 * (1 - 1 / n)` for `n ≥ 1`. -/
theorem bgsClassZero_lintegral_tmrca_eq {n : ℕ} (hn : 1 ≤ n) (u s h : ℝ) :
    ∫⁻ p, tmrcaAtRate n (Real.exp (u / (2 * s * h))) (Real.exp_pos _) p
        ∂(bgsClassZeroChain n u s h).jumpHoldLaw (Fin.last n) =
      ENNReal.ofReal (Real.exp (-(u / (2 * s * h))) * (2 * (1 - 1 / (n : ℝ)))) := by
  rw [bgsClassZero_lintegral_tmrca, expTMRCA_eq hn]
  push_cast
  rfl

/-- Expected total tree length of `n` lineages in the mutation-free class equals
`exp (-u / (2 * s * h)) * 2 * H_{n - 1}`. -/
theorem bgsClassZero_lintegral_treeLength (n : ℕ) (u s h : ℝ) :
    ∫⁻ p, treeLengthAtRate n (Real.exp (u / (2 * s * h))) (Real.exp_pos _) p
        ∂(bgsClassZeroChain n u s h).jumpHoldLaw (Fin.last n) =
      ENNReal.ofReal (Real.exp (-(u / (2 * s * h))) * (2 * (harmonic (n - 1) : ℝ))) := by
  rw [bgsClassZeroChain, lintegral_treeLengthAtRate, expLength_eq]
  congr 1
  rw [Real.exp_neg, div_eq_mul_inv]
  push_cast
  ring

/-- Variance of TMRCA in the mutation-free class scales by `exp (-u / (2 * s * h))^2`. -/
theorem bgsClassZero_variance_tmrca (n : ℕ) (u s h : ℝ) :
    ProbabilityTheory.variance
        (fun p => (tmrcaAtRate n (Real.exp (u / (2 * s * h))) (Real.exp_pos _) p).toReal)
        ((bgsClassZeroChain n u s h).jumpHoldLaw (Fin.last n)) =
      Real.exp (-(u / (2 * s * h))) ^ 2 * (varTMRCA n : ℝ) := by
  rw [bgsClassZeroChain, variance_tmrcaAtRate, Real.exp_neg, inv_pow, div_eq_mul_inv, mul_comm]

/-- Variance of total tree length in the mutation-free class scales by
`exp (-u / (2 * s * h))^2`. -/
theorem bgsClassZero_variance_treeLength (n : ℕ) (u s h : ℝ) :
    ProbabilityTheory.variance
        (fun p => (treeLengthAtRate n (Real.exp (u / (2 * s * h))) (Real.exp_pos _) p).toReal)
        ((bgsClassZeroChain n u s h).jumpHoldLaw (Fin.last n)) =
      Real.exp (-(u / (2 * s * h))) ^ 2 * (varLength n : ℝ) := by
  rw [bgsClassZeroChain, variance_treeLengthAtRate, Real.exp_neg, inv_pow, div_eq_mul_inv, mul_comm]

/-- Generator of the single-lineage backward mutation-loss chain on load classes `0..K`,
jumping `k → k - 1` at rate `k * α` (`α = N * s * h`). -/
noncomputable def loadDescentQ (K : ℕ) (α : ℝ) : Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ :=
  fun k j =>
    ((k : ℕ) : ℝ) * α * ((if (j : ℕ) + 1 = (k : ℕ) then 1 else 0) - (if j = k then 1 else 0))

theorem sum_loadDescentQ_mul (K : ℕ) (α : ℝ) (k : Fin (K + 1)) (hk : 1 ≤ (k : ℕ))
    (u : Fin (K + 1) → ℝ) :
    ∑ j, loadDescentQ K α k j * u j =
      ((k : ℕ) : ℝ) * α * (u ⟨(k : ℕ) - 1, by omega⟩ - u k) := by
  have hterm : ∀ j : Fin (K + 1), loadDescentQ K α k j * u j =
      ((k : ℕ) : ℝ) * α *
        ((if (j : ℕ) + 1 = (k : ℕ) then u j else 0) - (if j = k then u j else 0)) := by
    intro j
    unfold loadDescentQ
    split_ifs <;> ring
  simp_rw [hterm]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq' univ k u]
  congr 2
  · rw [Finset.sum_eq_single (⟨(k : ℕ) - 1, by omega⟩ : Fin (K + 1))]
    · rw [ite_eq_left (by simp only; omega)]
    · intro j _ hj
      refine ite_eq_right fun h => hj (Fin.ext ?_)
      simp only
      omega
    · intro h
      exact absurd (mem_univ _) h
  · simp

/-- Single-lineage backward mutation-loss `RateChain` on load classes `0..K`. -/
noncomputable def loadDescentChain (K : ℕ) {α : ℝ} (hα : 0 < α) : RateChain (Fin (K + 1)) where
  Q := loadDescentQ K α
  off_diag_nonneg k j hkj := by
    have hjk : j ≠ k := fun h => hkj h.symm
    unfold loadDescentQ
    rw [ite_eq_right (c := j = k) hjk, sub_zero]
    have hk : (0 : ℝ) ≤ ((k : ℕ) : ℝ) := Nat.cast_nonneg _
    exact mul_nonneg (mul_nonneg hk hα.le) (by split_ifs <;> norm_num)
  row_sum k := by
    by_cases hk : 1 ≤ (k : ℕ)
    · simpa using sum_loadDescentQ_mul K α k hk (fun _ => 1)
    · have hk0 : (k : ℕ) = 0 := by omega
      simp [loadDescentQ, hk0]

theorem loadDescentChain_rate (K : ℕ) {α : ℝ} (hα : 0 < α) (k : Fin (K + 1)) :
    (loadDescentChain K hα).rate k = ((k : ℕ) : ℝ) * α := by
  simp [RateChain.rate, loadDescentChain, loadDescentQ]

theorem loadDescentChain_isAbsorbingSet (K : ℕ) {α : ℝ} (hα : 0 < α) :
    (loadDescentChain K hα).jumpChain.IsAbsorbingSet {0} := by
  refine RateChain.jumpChain_isAbsorbingSet fun a ha => ?_
  obtain rfl := Finset.mem_singleton.mp ha
  simp [loadDescentChain_rate]

theorem loadDescentChain_reaches (K : ℕ) {α : ℝ} (hα : 0 < α) :
    (loadDescentChain K hα).jumpChain.Reaches {0} := by
  refine FinChain.reaches_of_rank _ _ (fun k => (k : ℕ)) fun k hk => ?_
  have hkpos : 1 ≤ (k : ℕ) := by
    have hne : k ≠ 0 := fun h => hk (by simp [h])
    have hv : (k : ℕ) ≠ 0 := fun h => hne (Fin.ext h)
    omega
  have hrpos : 0 < (loadDescentChain K hα).rate k := by
    rw [loadDescentChain_rate]
    exact mul_pos (by exact_mod_cast hkpos) hα
  have hne : k ≠ ⟨(k : ℕ) - 1, by omega⟩ := fun h => by
    have := congrArg Fin.val h
    simp only at this
    omega
  refine ⟨⟨(k : ℕ) - 1, by omega⟩, ?_, by simp only; omega⟩
  rw [RateChain.jumpChain_P_of_ne hrpos.ne' hne]
  refine div_pos ?_ hrpos
  change 0 < loadDescentQ K α k ⟨(k : ℕ) - 1, by omega⟩
  unfold loadDescentQ
  rw [ite_eq_left (by simp only; omega), ite_eq_right hne.symm, sub_zero, mul_one]
  exact mul_pos (by exact_mod_cast hkpos) hα

/-- Exact expected descent time from load class `k` to the mutation-free class `0` equals
`H_k / α`. -/
theorem loadDescentChain_expectedTime (K : ℕ) {α : ℝ} (hα : 0 < α) (k : Fin (K + 1)) :
    (loadDescentChain K hα).expectedTime {0} k = (harmonic (k : ℕ) : ℝ) / α := by
  refine (congrFun (RateChain.eq_expectedCost_of_generator
    (loadDescentChain_isAbsorbingSet K hα)
    (loadDescentChain_reaches K hα)
    (fun x hx => ?_)
    (u := fun x : Fin (K + 1) => (harmonic (x : ℕ) : ℝ) / α)
    (fun a ha => ?_)
    (fun x hx => ?_)) k).symm
  · have hne : x ≠ 0 := fun h => hx (by simp [h])
    have hv : (x : ℕ) ≠ 0 := fun h => hne (Fin.ext h)
    rw [loadDescentChain_rate]
    exact (mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hv) hα).ne'
  · obtain rfl := Finset.mem_singleton.mp ha
    simp
  · have hne : x ≠ 0 := fun h => hx (by simp [h])
    have hv : (x : ℕ) ≠ 0 := fun h => hne (Fin.ext h)
    have hx1 : 1 ≤ (x : ℕ) := Nat.pos_of_ne_zero hv
    change ∑ j, loadDescentQ K α x j * ((harmonic (j : ℕ) : ℝ) / α) = -1
    rw [sum_loadDescentQ_mul K α x hx1]
    obtain ⟨m, hm⟩ : ∃ m : ℕ, (x : ℕ) = m + 1 := ⟨(x : ℕ) - 1, by omega⟩
    have hm1 : (x : ℕ) - 1 = m := by omega
    dsimp only
    rw [hm1, hm, harmonic_succ]
    have hmR : (m : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    rw [add_div, sub_add_eq_sub_sub, sub_self, zero_sub, mul_neg]
    congr 1
    calc
      ((m : ℝ) + 1) * α * (((m : ℝ) + 1)⁻¹ / α)
          = (((m : ℝ) + 1) * ((m : ℝ) + 1)⁻¹) * (α / α) := by ring
      _ = 1 * 1 := by rw [mul_inv_cancel₀ hmR, div_self hα.ne']
      _ = 1 := one_mul 1

/-- Strong-selection time-scale separation (`α = N * s * h → ∞`): the sum of expected descent
times to class `0` for any `n`-lineage load configuration vanishes as `α → ∞`. -/
theorem loadDescent_totalExpectedTime_tendsto_zero {n : ℕ} (k : Fin n → ℕ) :
    Tendsto (fun α : ℝ => ∑ i : Fin n, (harmonic (k i) : ℝ) / α) atTop (𝓝 0) := by
  have hsum : (fun α : ℝ => ∑ i : Fin n, (harmonic (k i) : ℝ) / α) =
      fun α : ℝ => (∑ i : Fin n, (harmonic (k i) : ℝ)) / α := by
    funext α
    rw [Finset.sum_div]
  rw [hsum]
  exact tendsto_const_nhds.div_atTop tendsto_id

end Rhone.Coalescent
