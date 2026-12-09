/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Probability.Skorokhod.LogClockMetric
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.MetricSpace.Cauchy

/-! # Completeness of the compact logarithmic-clock metric -/

@[expose] public section

namespace Rhone.MarkovChain
open External.RandomTrees.Skorokhod Filter Topology BigOperators
open scoped Uniformity

private theorem dist_limit_le_summable_tail {S : Type*} [MetricSpace S]
    (w : ℕ → S) (wlim : S) (ht : Tendsto w atTop (𝓝 wlim))
    (a : ℕ → ℝ) (ha : Summable a) (hw : ∀ n, dist (w n) (w (n+1)) ≤ a n) (n : ℕ) :
    dist (w n) wlim ≤ (∑' j, a j) - ∑ j ∈ Finset.range n, a j := by
  let B (n : ℕ) := ∑ j ∈ Finset.range n, a j
  have hB (n : ℕ) : B (n + 1) = B n + a n := Finset.sum_range_succ a n
  have hfin (m : ℕ) (hnm : n ≤ m) : dist (w n) (w m) ≤ B m - B n := by
    induction m, hnm using Nat.le_induction with
    | base => simp
    | succ m hnm ih =>
      rw [hB]
      linarith [dist_triangle (w n) (w m) (w (m+1)),hw m]
  exact le_of_tendsto_of_tendsto (tendsto_const_nhds.dist ht)
    (ha.hasSum.tendsto_sum_nat.sub (tendsto_const_nhds (x := B n)))
    ((eventually_ge_atTop n).mono fun m hm => hfin m hm)

theorem exists_compactJ1LogDist_limit_of_summable_budgets {T : ℝ} {E : Type*}
    [MetricSpace E] [CompleteSpace E] (hT : 0 ≤ T) (p : ℕ → D T E) (a : ℕ → ℝ)
    (ha : Summable a) (h : ∀ n, CompactJ1LogBudget (p n) (p (n + 1)) (a n)) :
    ∃ q : D T E, Tendsto (fun n => compactJ1LogDist (p n) q) atTop (𝓝 0) := by
  classical
  have han : ∀ n, 0 ≤ a n := fun n => (h n).1
  choose κ hm hs hd using fun n => (h n).2
  let σ : ℕ → TimeChange T := Nat.rec (OrderIso.refl _) (fun n ξ => ξ.trans (κ n))
  let B (n : ℕ) := ∑ j ∈ Finset.range n, a j
  have hB (n : ℕ) : B (n + 1) = B n + a n := Finset.sum_range_succ a n
  have hBs : Tendsto B atTop (𝓝 (∑' j, a j)) := ha.hasSum.tendsto_sum_nat
  have hσ (n : ℕ) (t : Set.Icc (0 : ℝ) T) : σ (n + 1) t = κ n (σ n t) := rfl
  have hctrl (n m : ℕ) (hnm : n ≤ m) (x y : Set.Icc (0 : ℝ) T) (hxy : x ≤ y) :
      Real.exp (-(B m - B n)) * ((σ n y : ℝ) - σ n x) ≤ (σ m y : ℝ) - σ m x ∧
      (σ m y : ℝ) - σ m x ≤ Real.exp (B m - B n) * ((σ n y : ℝ) - σ n x) := by
    induction m, hnm using Nat.le_induction with
    | base => simp
    | succ m hnm ih =>
      have he : B (m+1) - B n = (B m - B n) + a m := by rw [hB]; ring
      rw [he,neg_add,Real.exp_add,Real.exp_add,hσ,hσ]
      obtain ⟨hlo,hhi⟩ := hs m (σ m x) (σ m y) ((σ m).monotone hxy)
      constructor
      · calc
          _ = Real.exp (-(a m)) * (Real.exp (-(B m - B n)) * ((σ n y : ℝ) - σ n x)) := by ring
          _ ≤ Real.exp (-(a m)) * ((σ m y : ℝ) - σ m x) :=
            mul_le_mul_of_nonneg_left ih.1 (Real.exp_pos _).le
          _ ≤ _ := hlo
      · calc
          _ ≤ Real.exp (a m) * ((σ m y : ℝ) - σ m x) := hhi
          _ ≤ Real.exp (a m) * (Real.exp (B m - B n) * ((σ n y : ℝ) - σ n x)) :=
            mul_le_mul_of_nonneg_left ih.2 (Real.exp_pos _).le
          _ = _ := by ring
  have hclockBudget (n : ℕ) (x y : Set.Icc (0 : ℝ) T) (hxy : x ≤ y) :
      Real.exp (-(∑' j, a j)) * ((y : ℝ) - x) ≤ (σ n y : ℝ) - σ n x := by
    have hb : B n ≤ ∑' j, a j := ha.sum_le_tsum _ fun j _ => han j
    have hc := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hb))
      (sub_nonneg.mpr hxy)
    exact hc.trans (by simpa only [B,Finset.range_zero,Finset.sum_empty,sub_zero,σ,
      Nat.rec_zero,OrderIso.refl_apply] using (hctrl 0 n (Nat.zero_le n) x y hxy).1)
  have hclockAdj (n : ℕ) (t : Set.Icc (0 : ℝ) T) : dist (σ n t) (σ (n+1) t) ≤ a n := by
    rw [hσ,dist_comm]
    exact hm n (σ n t)
  obtain ⟨τ,hτ⟩ := exists_timeChange_of_uniformly_cauchy_nondegenerate_clocks hT σ
    (Real.exp_pos _) hclockBudget (uniformCauchy_of_summable_adjacent _ a ha hclockAdj)
  let f (n : ℕ) (t : Set.Icc (0 : ℝ) T) := p n (σ n t)
  have hfAdj (n : ℕ) (t : Set.Icc (0 : ℝ) T) : dist (f n t) (f (n+1) t) ≤ a n :=
    hd n (σ n t)
  obtain ⟨g,hg,huv⟩ := exists_isCadlag_of_uniformly_cauchy_seq f
    (fun n => isCadlag_comp_timeChange (p n) (σ n)) (uniformCauchy_of_summable_adjacent _ a ha hfAdj)
  let q : D T E := ⟨fun t => g (τ.symm t),by
    exact isCadlag_comp_timeChange (⟨g,hg⟩ : D T E) τ.symm⟩
  let b (n : ℕ) := (∑' j, a j) - B n
  have hbnon (n : ℕ) : 0 ≤ b n := sub_nonneg.mpr (ha.sum_le_tsum _ fun j _ => han j)
  have hbvan : Tendsto b atTop (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := ∑' j, a j)).sub hBs
  have hbudget (n : ℕ) : CompactJ1LogBudget (p n) q (b n) := by
    refine ⟨hbnon n,(σ n).symm.trans τ,?_ ,?_ ,?_⟩
    · intro t
      let u := (σ n).symm t
      change dist (τ u) t ≤ b n
      have hh := dist_limit_le_summable_tail (fun m => σ m u) (τ u) (hτ.tendsto_at u) a ha (fun j => hclockAdj j u) n
      rw [(σ n).apply_symm_apply,dist_comm] at hh
      exact hh
    · intro x y hxy
      let u := (σ n).symm x
      let v := (σ n).symm y
      have huv' : u ≤ v := (σ n).symm.monotone hxy
      have hτu := (continuous_subtype_val.tendsto (τ u)).comp (hτ.tendsto_at u)
      have hτv := (continuous_subtype_val.tendsto (τ v)).comp (hτ.tendsto_at v)
      have hsub := hτv.sub hτu
      have hB' := hBs.sub (tendsto_const_nhds (x := B n))
      have hl := (Real.continuous_exp.continuousAt.tendsto.comp hB'.neg).mul
        (tendsto_const_nhds (x := (y : ℝ) - x))
      have hu := (Real.continuous_exp.continuousAt.tendsto.comp hB').mul
        (tendsto_const_nhds (x := (y : ℝ) - x))
      have he : ∀ᶠ m in atTop,
          Real.exp (-(B m - B n)) * ((y : ℝ) - x) ≤ (σ m v : ℝ) - σ m u ∧
          (σ m v : ℝ) - σ m u ≤ Real.exp (B m - B n) * ((y : ℝ) - x) := by
        filter_upwards [eventually_ge_atTop n] with m hm
        have hh := hctrl n m hm u v huv'
        rw [(σ n).apply_symm_apply,(σ n).apply_symm_apply] at hh
        exact hh
      exact ⟨le_of_tendsto_of_tendsto hl hsub (he.mono fun _ hh => hh.1),
        le_of_tendsto_of_tendsto hsub hu (he.mono fun _ hh => hh.2)⟩
    · intro t
      let u := (σ n).symm t
      have hf := dist_limit_le_summable_tail (fun m => f m u) (g u) (huv.tendsto_at u) a ha (fun j => hfAdj j u) n
      change dist (p n t) (g (τ.symm (τ u))) ≤ b n
      rw [τ.symm_apply_apply]
      change dist (p n (σ n u)) (g u) ≤ b n at hf
      rw [(σ n).apply_symm_apply] at hf
      exact hf
  refine ⟨q,tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbvan ?_
    (fun n => (hbudget n).logDist_le)⟩
  intro n
  have hn : 0 ≤ j1Dist (p n) q := @dist_nonneg (D T E) _ (p n) q
  exact hn.trans (j1Dist_le_compactJ1LogDist hT (p n) q)

theorem completeSpace_compactJ1LogMetric {T : ℝ} {E : Type*} [MetricSpace E] [CompleteSpace E]
    (hT : 0 ≤ T) : @CompleteSpace (D T E) (compactJ1LogMetric hT).toPseudoMetricSpace.toUniformSpace := by
  let : MetricSpace (D T E) := compactJ1LogMetric hT
  apply Metric.complete_of_cauchySeq_tendsto
  intro f hf
  let r (n : ℕ) : ℝ := (1 / 2) ^ n
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hV (n : ℕ) : {xy : D T E × D T E | dist xy.1 xy.2 < r n} ∈ 𝓤 (D T E) :=
    Metric.dist_mem_uniformity (hr n)
  obtain ⟨φ,hφ,h⟩ := hf.subseq_mem hV
  have h' (n : ℕ) : compactJ1LogDist (f (φ n)) (f (φ (n + 1))) < r n := by
    have hn := h n
    change compactJ1LogDist (f (φ (n + 1))) (f (φ n)) < r n at hn
    rw [compactJ1LogDist_comm]
    exact hn
  choose a ha hbudget using fun n => exists_logBudget_lt_of_logDist_lt (h' n)
  have hsum : Summable a := Summable.of_nonneg_of_le (fun n => (hbudget n).1)
    (fun n => (ha n).le) (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  obtain ⟨q,hq⟩ := exists_compactJ1LogDist_limit_of_summable_budgets hT (f ∘ φ) a hsum hbudget
  have ht : Tendsto (f ∘ φ) atTop (𝓝 q) := tendsto_iff_dist_tendsto_zero.mpr hq
  exact ⟨q,tendsto_nhds_of_cauchySeq_of_subseq hf hφ.tendsto_atTop ht⟩

end Rhone.MarkovChain
