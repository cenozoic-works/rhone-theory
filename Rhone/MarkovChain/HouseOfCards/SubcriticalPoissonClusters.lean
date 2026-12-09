/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.HouseOfCards.SubcriticalPoissonEigenlaw
public import Rhone.MarkovChain.HouseOfCards.PoissonCountQSDUnique
public import Mathlib.Topology.Order.Compact

/-! # Existence of finite-mean subcritical Poisson count limits -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain

open Finset Filter
open scoped Topology

namespace HouseOfCards

variable {A : Type*} [Fintype A] [DecidableEq A]
variable (ν a : A → ℝ) (S u : ℝ)
  (hν₀ : ∀ i, 0 ≤ ν i) (hν : ∑ i, ν i = 1) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)
variable (hS : 0 < S) (hu : 0 < u) (hu' : u < 1) (hνpos : ∀ i, 0 < ν i)
  (ha : ∀ i, a i ≠ 0) {r : ℝ} {p : A → ℝ}
  (hp : IsPositiveMatrixEigenlaw (effectFaceMatrix ν a S u) r p) (hcr : 1 - u < r)
  (ρ : ℕ → ℝ) (π : ∀ n : ℕ, LiveCensus (n + 1) A → ℝ)
  (hπ : ∀ n, IsPositiveMatrixEigenlaw
    (censusKilledMatrix ν a S u (Nat.zero_lt_succ n) hν₀ hν hu₀ hu₁) (ρ n) (π n))

include hS hu hu' hνpos ha hp hcr hπ in
theorem census_subcritical_count_mapClusterPt_is_poissonQSD (ζ : ℕ → ℝ)
    (hz : MapClusterPt ζ atTop (fun n => censusQSDCountWeight (π n))) :
    IsPoissonCountQSD ((1 - u) / r) ζ := by
  classical
  let w (n : ℕ) := censusQSDCountWeight (π n)
  let l := (atTop : Filter ℕ) ⊓ comap w (𝓝 ζ)
  have hlne : l.NeBot := by
    have he : map w l = map w atTop ⊓ 𝓝 ζ := by
      unfold l
      rw [inf_comm, Filter.push_pull', inf_comm]
    rw [← Filter.map_neBot_iff, he, inf_comm]
    exact hz
  let : l.NeBot := hlne
  have hl : l ≤ atTop := inf_le_left
  have hwlim : Tendsto w l (𝓝 ζ) := tendsto_iff_comap.2 inf_le_right
  have hpoint := tendsto_pi_nhds.1 hwlim
  obtain ⟨hpos, hzero, hsum, hnorm, hcols⟩ :=
    census_subcritical_count_pointwise_limit_is_poisson_eigenlaw ν a S u hν₀ hν hu₀ hu₁
      hS hu hu' hνpos ha hp hcr ρ π hπ l hl ζ hpoint
  obtain ⟨B, _, hB⟩ := exists_subcritical_census_quasiStationary_optimum_count_pow_bound
    ν a S u hν₀ hν hu₀ hu₁ hS hu hu' hνpos ha hp hcr ρ π hπ 1
  refine ⟨hpos, hzero, hsum, hnorm, ?_, hcols⟩
  have hs (n : ℕ) : Summable (fun j => w n j * (j : ℝ) ^ 1) := by
    refine summable_of_ne_finset_zero (s := range (n + 2)) fun j hj => ?_
    have hj' : n + 1 < j := by
      simp only [mem_range, not_lt] at hj
      omega
    rw [show w n j = 0 from censusQSDCountWeight_eq_zero (π n) hj', zero_mul]
  have hb (n : ℕ) : (∑' j, w n j * (j : ℝ) ^ 1) ≤ B :=
    (censusQSDCountWeight_tsum_pow (π n) 1).trans_le (hB n)
  simpa only [pow_one] using summable_count_pow_of_pointwise w ζ 1 B
    (fun n j => sum_nonneg fun x _ => ((hπ n).2.1 x).le) hpoint hs hb

include hπ in
private theorem count_cube_mem (n : ℕ) :
    censusQSDCountWeight (π n) ∈ Set.Icc (fun _ : ℕ => (0 : ℝ)) (fun _ => 1) := by
  refine ⟨fun j => sum_nonneg fun x _ => ((hπ n).2.1 x).le, fun j => ?_⟩
  rw [← (hπ n).2.2.1]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => ((hπ n).2.1 x).le

include hS hu hu' hνpos ha hp hcr hπ in
theorem exists_census_subcritical_poissonQSD_cluster :
    ∃ ζ : ℕ → ℝ, IsPoissonCountQSD ((1 - u) / r) ζ ∧
      MapClusterPt ζ atTop (fun n => censusQSDCountWeight (π n)) := by
  have hc := isCompact_Icc (a := fun _ : ℕ => (0 : ℝ)) (b := fun _ => 1)
  have hmem : ∀ᶠ n in atTop, censusQSDCountWeight (π n) ∈
      Set.Icc (fun _ : ℕ => (0 : ℝ)) (fun _ => 1) :=
    Eventually.of_forall (count_cube_mem ν a S u hν₀ hν hu₀ hu₁ ρ π hπ)
  obtain ⟨ζ, _, hz⟩ := hc.exists_mapClusterPt_of_frequently hmem.frequently
  exact ⟨ζ, census_subcritical_count_mapClusterPt_is_poissonQSD ν a S u hν₀ hν hu₀ hu₁
    hS hu hu' hνpos ha hp hcr ρ π hπ ζ hz, hz⟩

include hS hu hu' hνpos ha hp hcr hπ in
theorem census_subcritical_poissonQSD_count_tendsto_of_unique (ζ : ℕ → ℝ)
    (huniq : ∀ p, IsPoissonCountQSD ((1 - u) / r) p → p = ζ) :
    Tendsto (fun n => censusQSDCountWeight (π n)) atTop (𝓝 ζ) := by
  have hc := isCompact_Icc (a := fun _ : ℕ => (0 : ℝ)) (b := fun _ => 1)
  apply hc.tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall (count_cube_mem ν a S u hν₀ hν hu₀ hu₁ ρ π hπ))
  intro q _ hq
  exact huniq q (census_subcritical_count_mapClusterPt_is_poissonQSD ν a S u hν₀ hν hu₀ hu₁
    hS hu hu' hνpos ha hp hcr ρ π hπ q hq)

end HouseOfCards

end Rhone.MarkovChain
