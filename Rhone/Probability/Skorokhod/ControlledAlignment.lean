/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Probability.Skorokhod.CadlagUniformLimit
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Summably controlled adjacent time changes on compact intervals -/

@[expose] public section

namespace Rhone.MarkovChain
open Filter Topology BigOperators
open External.RandomTrees.Skorokhod

theorem uniformCauchy_of_summable_adjacent {A E : Type*} [MetricSpace E]
    (f : ℕ → A → E) (a : ℕ → ℝ) (ha : Summable a)
    (h : ∀ n t, dist (f n t) (f (n + 1) t) ≤ a n) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ t,
      dist (f m t) (f n t) < ε := by
  have hadj (m n : ℕ) (hmn : m ≤ n) (t : A) :
      dist (f m t) (f n t) ≤ (∑ j ∈ Finset.range n, a j) - ∑ j ∈ Finset.range m, a j := by
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hmn ih =>
      rw [Finset.sum_range_succ]
      linarith [dist_triangle (f m t) (f n t) (f (n + 1) t), h n t]
  have hc : CauchySeq (fun n => ∑ j ∈ Finset.range n, a j) :=
    ha.hasSum.tendsto_sum_nat.cauchySeq
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hc ε hε
  refine ⟨N,fun m hm n hn t => ?_⟩
  rcases le_total m n with hmn | hnm
  · refine (hadj m n hmn t).trans_lt ?_
    exact (le_abs_self _).trans_lt (by simpa only [Real.dist_eq] using hN n hn m hm)
  · rw [dist_comm]
    exact (hadj n m hnm t).trans_lt
      ((le_abs_self _).trans_lt (by simpa only [Real.dist_eq] using hN m hm n hn))

theorem exists_tendsto_compactJ1_of_summable_adjacent {T : ℝ} {E : Type*}
    [MetricSpace E] [CompleteSpace E] (hT : 0 ≤ T) (p : ℕ → D T E)
    (clocks : ℕ → TimeChange T) (a : ℕ → ℝ)
    (ha : Summable a) (hnon : ∀ n, 0 ≤ a n)
    (hmove : ∀ n t, dist (clocks n t) t ≤ a n)
    (hlower : ∀ n, ∀ x y : Set.Icc (0 : ℝ) T, x ≤ y →
      Real.exp (-a n) * ((y : ℝ) - x) ≤ (clocks n y : ℝ) - clocks n x)
    (hstate : ∀ n t, dist (p n t) (p (n + 1) (clocks n t)) ≤ a n) :
    ∃ q : D T E, Tendsto p atTop (𝓝 q) := by
  let σ : ℕ → TimeChange T := Nat.rec (OrderIso.refl _) (fun n ξ => ξ.trans (clocks n))
  have hσ (n : ℕ) (t : Set.Icc (0 : ℝ) T) : σ (n + 1) t = clocks n (σ n t) := rfl
  have hslope (n : ℕ) (x y : Set.Icc (0 : ℝ) T) (hxy : x ≤ y) :
      Real.exp (-(∑ j ∈ Finset.range n, a j)) * ((y : ℝ) - x) ≤ (σ n y : ℝ) - σ n x := by
    induction n with
    | zero => simp [σ]
    | succ n ih =>
      rw [Finset.sum_range_succ, neg_add, Real.exp_add, hσ, hσ]
      calc
        _ = Real.exp (-a n) * (Real.exp (-(∑ j ∈ Finset.range n, a j)) * ((y : ℝ) - x)) := by ring
        _ ≤ Real.exp (-a n) * ((σ n y : ℝ) - σ n x) :=
          mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
        _ ≤ _ := hlower n (σ n x) (σ n y) ((σ n).monotone hxy)
  refine exists_tendsto_compactJ1_of_cauchy_composed_alignment hT p σ
    (Real.exp_pos (-(∑' k, a k))) ?_ ?_ ?_
  · intro n x y hxy
    refine (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (sub_nonneg.mpr hxy)).trans
      (hslope n x y hxy)
    exact neg_le_neg (ha.sum_le_tsum (Finset.range n) fun i _ => hnon i)
  · refine uniformCauchy_of_summable_adjacent (fun n t => σ n t) a ha ?_
    intro n t
    rw [hσ, dist_comm]
    exact hmove n (σ n t)
  · refine uniformCauchy_of_summable_adjacent (fun n t => p n (σ n t)) a ha ?_
    intro n t
    rw [hσ]
    exact hstate n (σ n t)

end Rhone.MarkovChain
