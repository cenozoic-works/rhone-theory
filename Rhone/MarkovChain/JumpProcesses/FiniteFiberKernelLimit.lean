/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.HouseOfCards.DiscreteCountQSDTransfer

/-! # Limit of a weighted finite count fibre under concentrated background -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain

open Filter Finset
open scoped Topology

theorem tendsto_finite_weighted_fiber_row {ι : Type*} {l : Filter ι}
    {X : ι → Type*} [∀ n, Fintype (X n)] (w : ∀ n, X n → ℝ)
    (k : ∀ n, X n → ℕ) (i : ℕ) (f D : ∀ n, X n → ℝ)
    (p q G : ℝ) (hG : 0 ≤ G)
    (hw : ∀ n x, 0 ≤ w n x) (hnorm : ∀ n, ∑ x, w n x = 1)
    (hD : ∀ n x, 0 ≤ D n x)
    (habs : ∀ n x, |f n x - q| ≤ G)
    (hDlim : Tendsto (fun n => ∑ x, w n x * D n x) l (𝓝 0))
    (hlim : Tendsto (fun n => ∑ x with k n x = i, w n x) l (𝓝 p))
    (hloc : ∀ ε > 0, ∃ δ > 0, ∀ᶠ n in l,
      ∀ x, k n x = i → D n x < δ → |f n x - q| ≤ ε) :
    Tendsto (fun n => ∑ x with k n x = i, w n x * f n x) l (𝓝 (p * q)) := by
  let E (n : ι) := ∑ x with k n x = i, w n x * (f n x - q)
  have hE : Tendsto E l (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hδloc⟩ := hloc (ε / 2) (half_pos hε)
    have hsmall : ∀ᶠ n in l, (G / δ) * (∑ x, w n x * D n x) < ε / 2 := by
      have ht := hDlim.const_mul (G / δ)
      rw [mul_zero] at ht
      exact ht.eventually (Iio_mem_nhds (half_pos hε))
    filter_upwards [hδloc, hsmall] with n hn hsmalln
    have Gδ : 0 ≤ G / δ := div_nonneg hG hδ.le
    have hbound (x : X n) (hx : k n x = i) :
        |f n x - q| ≤ ε / 2 + (G / δ) * D n x := by
      by_cases hd : D n x < δ
      · exact (hn x hx hd).trans (le_add_of_nonneg_right (mul_nonneg Gδ (hD _ _)))
      · have hh := mul_le_mul_of_nonneg_left (le_of_not_gt hd) Gδ
        rw [div_mul_cancel₀ _ hδ.ne'] at hh
        exact (habs n x).trans (hh.trans (le_add_of_nonneg_left (half_pos hε).le))
    have htot : |E n| ≤ ε / 2 + (G / δ) * (∑ x, w n x * D n x) := calc
      _ ≤ ∑ x with k n x = i, |w n x * (f n x - q)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ x with k n x = i, w n x * (ε / 2 + (G / δ) * D n x) := by
        apply sum_le_sum
        intro x hx
        rw [abs_mul, abs_of_nonneg (hw n x)]
        exact mul_le_mul_of_nonneg_left (hbound x (mem_filter.mp hx).2) (hw n x)
      _ ≤ ∑ x, w n x * (ε / 2 + (G / δ) * D n x) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ =>
          mul_nonneg (hw n x) (add_nonneg (half_pos hε).le (mul_nonneg Gδ (hD _ _)))
      _ = _ := by
        simp_rw [mul_add, sum_add_distrib]
        have hc : ∑ x, w n x * (ε / 2) = ε / 2 := by rw [← sum_mul, hnorm n, one_mul]
        rw [hc]
        simp_rw [mul_left_comm (w n _), ← mul_sum]
    rw [Real.dist_eq, sub_zero]
    exact htot.trans_lt (by linarith only [hsmalln])
  have hs := hE.add (hlim.mul_const q)
  rw [zero_add] at hs
  apply hs.congr
  intro n
  unfold E
  simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, sub_add_cancel]

end Rhone.MarkovChain
