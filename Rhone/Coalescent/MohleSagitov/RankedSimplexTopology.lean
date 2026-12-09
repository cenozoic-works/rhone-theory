/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Compact product topology of the ranked mass simplex -/

@[expose] public section

namespace Rhone.Coalescent

open Set Finset

/-- Source: schweinsberg2000, Lemma 26, p. 32. -/
def rankedSimplexSet : Set (ℕ → ℝ) :=
  {x | (∀ n, 0 ≤ x n) ∧ Antitone x ∧ ∀ n, ∑ i ∈ range n, x i ≤ 1}

/-- Source: schweinsberg2000, Lemma 26, p. 32. -/
def RankedSimplex := ↥rankedSimplexSet

/-- Source: schweinsberg2000, Lemma 26, p. 32. -/
instance rankedSimplexTopologicalSpace : TopologicalSpace RankedSimplex :=
  inferInstanceAs (TopologicalSpace ↥rankedSimplexSet)

/-- Source: schweinsberg2000, Lemma 26, p. 32. -/
theorem isClosed_rankedSimplexSet : IsClosed rankedSimplexSet := by
  have hn : IsClosed {x : ℕ → ℝ | ∀ n, 0 ≤ x n} :=
    by simpa only [ofPred_forall] using
      (isClosed_iInter fun n : ℕ => isClosed_le
        (continuous_const : Continuous (fun _ : ℕ → ℝ => (0 : ℝ))) (continuous_apply n))
  have ha : IsClosed {x : ℕ → ℝ | Antitone x} := by
    change IsClosed {x : ℕ → ℝ | ∀ i j, i ≤ j → x j ≤ x i}
    simp only [ofPred_forall]
    exact isClosed_iInter fun i : ℕ => isClosed_iInter fun j : ℕ =>
      isClosed_iInter fun _ : i ≤ j =>
        isClosed_le (continuous_apply j : Continuous (fun x : ℕ → ℝ => x j))
          (continuous_apply i)
  have hs : IsClosed {x : ℕ → ℝ | ∀ n, ∑ i ∈ range n, x i ≤ 1} :=
    by simpa only [ofPred_forall] using
      (isClosed_iInter fun n : ℕ => isClosed_le
        (continuous_finsetSum (range n) fun i _ =>
          (continuous_apply i : Continuous (fun x : ℕ → ℝ => x i)))
        (continuous_const : Continuous (fun _ : ℕ → ℝ => (1 : ℝ))))
  exact hn.inter (ha.inter hs)

/-- Source: schweinsberg2000, Lemma 26, p. 33. -/
theorem rankedSimplex_rank_bound (x : RankedSimplex) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * x.val n ≤ 1 := by
  calc
    ((n + 1 : ℕ) : ℝ) * x.val n = ∑ _i ∈ range (n + 1), x.val n := by simp
    _ ≤ ∑ i ∈ range (n + 1), x.val i := by
      exact sum_le_sum fun i hi => x.property.2.1 (Nat.le_of_lt_succ (mem_range.mp hi))
    _ ≤ 1 := x.property.2.2 (n + 1)

/-- Source: schweinsberg2000, Lemma 26, p. 32. -/
theorem rankedSimplex_coord_mem_Icc (x : RankedSimplex) (n : ℕ) :
    x.val n ∈ Icc (0 : ℝ) 1 := by
  refine ⟨x.property.1 n, ?_⟩
  have h := rankedSimplex_rank_bound x n
  have hx := x.property.1 n
  have hn : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by norm_cast; omega
  nlinarith

/-- Source: schweinsberg2000, Lemma 26, p. 32. -/
theorem isCompact_rankedSimplexSet : IsCompact rankedSimplexSet := by
  apply (isCompact_univ_pi fun _ : ℕ => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    isClosed_rankedSimplexSet
  intro x hx n _
  exact rankedSimplex_coord_mem_Icc ⟨x, hx⟩ n

/-- Source: schweinsberg2000, Lemma 26, p. 32. -/
instance rankedSimplexCompactSpace : CompactSpace RankedSimplex :=
  isCompact_iff_compactSpace.mp isCompact_rankedSimplexSet

end Rhone.Coalescent
