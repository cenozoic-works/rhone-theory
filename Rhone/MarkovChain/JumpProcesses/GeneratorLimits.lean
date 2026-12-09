/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.RateChain

/-! # Finite generator limits from off-diagonal entries -/

@[expose] public section

namespace Rhone.Coalescent.MohleSagitov

open Finset Filter Topology

theorem diagonal_div_eq_neg_sum_offDiagonal {S : Type*} [Fintype S] [DecidableEq S]
    (P : S → ℝ) (c : ℝ) (i : S) (hP : ∑ j, P j = 1) :
    (P i - 1) / c = -∑ j ∈ univ.erase i, P j / c := by
  have hs : P i + ∑ j ∈ univ.erase i, P j = 1 := by
    rw [Finset.add_sum_erase univ P (mem_univ i)]
    exact hP
  rw [← Finset.sum_div]
  have he : P i - 1 = -(∑ j ∈ univ.erase i, P j) := by linarith
  rw [he, neg_div]

/-- Source: mohle_sagitov1999_preprint, eq. (4), p. 2, eq. (16), p. 4. -/
theorem tendsto_diagonal_div_of_offDiagonal {S : Type*} [Fintype S] [DecidableEq S]
    (P : ℕ → S → ℝ) (c : ℕ → ℝ) (q : S → ℝ) (i : S)
    (hrow : ∀ᶠ N in atTop, ∑ j, P N j = 1)
    (hlim : ∀ j, i ≠ j → Tendsto (fun N => P N j / c N) atTop (𝓝 (q j))) :
    Tendsto (fun N => (P N i - 1) / c N) atTop
      (𝓝 (-∑ j ∈ univ.erase i, q j)) := by
  have ht : Tendsto (fun N => ∑ j ∈ univ.erase i, P N j / c N) atTop
      (𝓝 (∑ j ∈ univ.erase i, q j)) := by
    apply tendsto_finsetSum
    intro j hj
    exact hlim j (ne_of_mem_erase hj).symm
  apply ht.neg.congr'
  filter_upwards [hrow] with N hN
  exact (diagonal_div_eq_neg_sum_offDiagonal (P N) (c N) i hN).symm

noncomputable def offDiagonalCompletion {S : Type*} [Fintype S] [DecidableEq S]
    (q : Matrix S S ℝ) : Matrix S S ℝ := fun i j =>
  if i = j then -∑ k ∈ univ.erase i, q i k else q i j

theorem sum_offDiagonalCompletion {S : Type*} [Fintype S] [DecidableEq S]
    (q : Matrix S S ℝ) (i : S) : ∑ j, offDiagonalCompletion q i j = 0 := by
  rw [← Finset.add_sum_erase univ _ (mem_univ i)]
  simp only [offDiagonalCompletion, ↓reduceIte]
  have hs : ∑ j ∈ univ.erase i, (if i = j then -∑ k ∈ univ.erase i, q i k else q i j) =
      ∑ j ∈ univ.erase i, q i j := by
    apply sum_congr rfl
    intro j hj
    exact ite_eq_right (ne_of_mem_erase hj).symm
  rw [hs]
  ring

noncomputable def rateChainOfOffDiagonal {S : Type*} [Fintype S] [DecidableEq S]
    (q : Matrix S S ℝ) (hq : ∀ i j, i ≠ j → 0 ≤ q i j) : Rhone.MarkovChain.RateChain S where
  Q := offDiagonalCompletion q
  off_diag_nonneg i j hij := by
    simpa only [offDiagonalCompletion, ite_eq_right hij] using hq i j hij
  row_sum := sum_offDiagonalCompletion q

/-- Source: mohle_sagitov1999_preprint, eq. (4), p. 2, eq. (16), p. 4. -/
theorem tendsto_generator_entry_of_offDiagonal {S : Type*} [Fintype S] [DecidableEq S]
    (P : ℕ → Matrix S S ℝ) (c : ℕ → ℝ) (q : Matrix S S ℝ)
    (hrow : ∀ i, ∀ᶠ N in atTop, ∑ j, P N i j = 1)
    (hlim : ∀ i j, i ≠ j → Tendsto (fun N => P N i j / c N) atTop (𝓝 (q i j)))
    (i j : S) :
    Tendsto (fun N => (P N i j - if i = j then 1 else 0) / c N) atTop
      (𝓝 (offDiagonalCompletion q i j)) := by
  by_cases hij : i = j
  · subst j
    simpa only [offDiagonalCompletion, ↓reduceIte] using
      tendsto_diagonal_div_of_offDiagonal (fun N => P N i) c (q i) i (hrow i) (hlim i)
  · simpa only [offDiagonalCompletion, ite_eq_right hij, sub_zero] using hlim i j hij

theorem nonneg_offDiagonal_limit {S : Type*}
    (P : ℕ → Matrix S S ℝ) (c : ℕ → ℝ) (q : Matrix S S ℝ)
    (hP : ∀ N i j, 0 ≤ P N i j) (hc : ∀ᶠ N in atTop, 0 < c N)
    (hlim : ∀ i j, i ≠ j → Tendsto (fun N => P N i j / c N) atTop (𝓝 (q i j))) :
    ∀ i j, i ≠ j → 0 ≤ q i j := by
  intro i j hij
  apply ge_of_tendsto (hlim i j hij)
  filter_upwards [hc] with N hN
  exact div_nonneg (hP N i j) hN.le

/-- Source: mohle_sagitov1999_preprint, eq. (4), p. 2, eq. (16), p. 4. -/
theorem exists_rateChain_tendsto_generator_of_offDiagonal
    {S : Type*} [Fintype S] [DecidableEq S]
    (P : ℕ → Matrix S S ℝ) (c : ℕ → ℝ) (q : Matrix S S ℝ)
    (hP : ∀ N i j, 0 ≤ P N i j) (hc : ∀ᶠ N in atTop, 0 < c N)
    (hrow : ∀ i, ∀ᶠ N in atTop, ∑ j, P N i j = 1)
    (hlim : ∀ i j, i ≠ j → Tendsto (fun N => P N i j / c N) atTop (𝓝 (q i j))) :
    ∃ R : Rhone.MarkovChain.RateChain S, R.Q = offDiagonalCompletion q ∧
      Tendsto (fun N => fun i j => (P N i j - if i = j then 1 else 0) / c N)
        atTop (𝓝 R.Q) := by
  refine ⟨rateChainOfOffDiagonal q (nonneg_offDiagonal_limit P c q hP hc hlim), rfl, ?_⟩
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  exact tendsto_generator_entry_of_offDiagonal P c q hrow hlim i j

end Rhone.Coalescent.MohleSagitov
