/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.CanningsInbreedingEffective
public import Rhone.Statistics.Price

/-! # The Price equation on realized Cannings descendant families -/

@[expose] public section
noncomputable section

namespace Rhone.Coalescent.CanningsPrice

open Finset Rhone.MarkovChain Rhone.Statistics

variable {N : ℕ} {Ω : Type*} [Fintype Ω]

def familyMean (ν : Fin N → ℕ) (z : (Σ i : Fin N, Fin (ν i)) → ℝ) (i : Fin N) : ℝ :=
  popMean (fun j : Fin (ν i) => z ⟨i, j⟩)

theorem offspring_mul_familyMean (ν : Fin N → ℕ)
    (z : (Σ i : Fin N, Fin (ν i)) → ℝ) (i : Fin N) :
    (ν i : ℝ) * familyMean ν z i = ∑ j : Fin (ν i), z ⟨i, j⟩ := by
  unfold familyMean popMean
  rw [Fintype.card_fin]
  by_cases h : ν i = 0
  · have hEmpty : IsEmpty (Fin (ν i)) := by rw [h]; infer_instance
    simp [h]
  · exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr h)

theorem roster_mean_weight (hN : 0 < N) (ν : Fin N → ℕ) (hν : ∑ i, ν i = N) :
    popMean (fun i => (ν i : ℝ)) = 1 := by
  unfold popMean
  rw [Fintype.card_fin, ← Nat.cast_sum, hν, div_self (Nat.cast_ne_zero.mpr hN.ne')]

theorem roster_mean_child_eq_nextMean (hN : 0 < N) (ν : Fin N → ℕ) (hν : ∑ i, ν i = N)
    (child : (Σ i : Fin N, Fin (ν i)) → ℝ) :
    popMean child = nextMean (fun i => (ν i : ℝ)) (familyMean ν child) := by
  rw [nextMean, roster_mean_weight hN ν hν, div_one]
  unfold popMean
  rw [Fintype.card_sigma, Fintype.card_fin, Fintype.sum_sigma]
  simp only [Fintype.card_fin, hν, offspring_mul_familyMean]

theorem realizedRoster_price (hN : 0 < N) (ν : Fin N → ℕ) (hν : ∑ i, ν i = N)
    (parent : Fin N → ℝ) (child : (Σ i : Fin N, Fin (ν i)) → ℝ) :
    popMean child - popMean parent =
      popCov (fun i => (ν i : ℝ)) parent +
        popMean (fun i => (ν i : ℝ) * (familyMean ν child i - parent i)) := by
  rw [roster_mean_child_eq_nextMean hN ν hν]
  have hmean := roster_mean_weight hN ν hν
  have h := price_equation (fun i => (ν i : ℝ)) parent (familyMean ν child)
    (by rw [hmean]; norm_num)
  simpa only [hmean, one_mul] using h

theorem realizedRoster_price_of_familyMean (hN : 0 < N) (ν : Fin N → ℕ)
    (hν : ∑ i, ν i = N) (parent : Fin N → ℝ)
    (child : (Σ i : Fin N, Fin (ν i)) → ℝ) (descendantMean : Fin N → ℝ)
    (h : ∀ i, 0 < ν i → descendantMean i = familyMean ν child i) :
    popMean child - popMean parent =
      popCov (fun i => (ν i : ℝ)) parent +
        popMean (fun i => (ν i : ℝ) * (descendantMean i - parent i)) := by
  have he : (fun i => (ν i : ℝ) * (descendantMean i - parent i)) =
      fun i => (ν i : ℝ) * (familyMean ν child i - parent i) := by
    funext i
    rcases Nat.eq_zero_or_pos (ν i) with hi | hi
    · simp [hi]
    · rw [h i hi]
  rw [he]
  exact realizedRoster_price hN ν hν parent child

theorem cannings_model_price (hN : 0 < N) (M : CanningsModel N Ω) (ω : Ω)
    (parent child : Fin N → ℝ) :
    popMean child - popMean parent =
      popCov (fun i => (M.ν ω i : ℝ)) parent +
        popMean (fun i => (M.ν ω i : ℝ) *
          (familyMean (M.ν ω) (fun j => child (M.offspringCopyEquiv ω j)) i - parent i)) := by
  have hmean : popMean (fun j => child (M.offspringCopyEquiv ω j)) = popMean child := by
    unfold popMean
    rw [Equiv.sum_comp (M.offspringCopyEquiv ω) child, Fintype.card_congr (M.offspringCopyEquiv ω)]
  rw [← hmean]
  exact realizedRoster_price hN (M.ν ω) (M.sum_ν ω) parent (fun j => child (M.offspringCopyEquiv ω j))

theorem neutralCannings_expected_price_covariance_zero (hN : 0 < N) (M : CanningsModel N Ω)
    (parent : Fin N → ℝ) :
    ∑ ω, M.w ω * popCov (fun i => (M.ν ω i : ℝ)) parent = 0 := by
  have hmean (ω : Ω) : popMean (fun i => (M.ν ω i : ℝ)) = 1 :=
    roster_mean_weight hN _ (M.sum_ν ω)
  have hlinear :
      (∑ ω, M.w ω * popMean (fun i => (M.ν ω i : ℝ) * parent i)) = popMean parent := by
    unfold popMean
    simp only [div_eq_mul_inv, ← mul_assoc]
    rw [← sum_mul]
    apply congrArg (· * (Fintype.card (Fin N) : ℝ)⁻¹)
    simp only [mul_sum, ← mul_assoc]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [← sum_mul]
    change M.expectedOffspring i * parent i = parent i
    rw [M.expected_offspring i, one_mul]
  unfold popCov
  simp only [hmean, one_mul, mul_sub, sum_sub_distrib, hlinear]
  rw [← sum_mul, M.sum_w, one_mul, sub_self]

end Rhone.Coalescent.CanningsPrice
