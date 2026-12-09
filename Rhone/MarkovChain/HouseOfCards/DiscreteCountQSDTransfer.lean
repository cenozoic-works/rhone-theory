/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.HouseOfCards.DiscreteCountMomentLimit

/-! # Transfer of a live count eigenlaw by summable domination -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain

open Filter Finset
open scoped Topology

theorem exists_count_mass_summable_domination (w : ℕ → ℕ → ℝ)
    (hw : ∀ n k, 0 ≤ w n k) (hw0 : ∀ n, w n 0 ≤ 1) (B : ℝ)
    (hsum : ∀ n, Summable (fun k => w n k * (k : ℝ) ^ 2))
    (hbound : ∀ n, (∑' k, w n k * (k : ℝ) ^ 2) ≤ B) :
    ∃ d : ℕ → ℝ, Summable d ∧ ∀ n k, w n k ≤ d k := by
  let d (k : ℕ) := (if k = 0 then (1 : ℝ) else 0) + B * ((k : ℝ) ^ 2)⁻¹
  have hzero : Summable (fun k : ℕ => if k = 0 then (1 : ℝ) else 0) :=
    summable_of_ne_finset_zero (s := {0}) fun k hk => by
      simp only [mem_singleton] at hk
      simp [hk]
  refine ⟨d, hzero.add ((Real.summable_nat_pow_inv.mpr (by decide)).mul_left B), ?_⟩
  intro n k
  by_cases hk : k = 0
  · subst k
    simpa [d] using hw0 n
  · have hk' : 0 < (k : ℝ) ^ 2 := sq_pos_of_pos (by exact_mod_cast Nat.pos_of_ne_zero hk)
    have hb := (hsum n).le_tsum k
      (fun j _ => mul_nonneg (hw n j) (sq_nonneg (j : ℝ)))
    have hkd : d k = B / (k : ℝ) ^ 2 := by simp [d, hk, div_eq_mul_inv]
    rw [hkd]
    exact (le_div_iff₀ hk').mpr (hb.trans (hbound n))

theorem discrete_count_qsd_limit {ι : Type*} {l : Filter ι} [l.NeBot]
    (w : ι → ℕ → ℝ) (J : ι → ℕ → ℕ → ℝ) (ρ : ι → ℝ)
    (p : ℕ → ℝ) (K : ℕ → ℕ → ℝ) (r : ℝ) (d : ℕ → ℝ)
    (hd : Summable d)
    (hw : ∀ n k, 0 ≤ w n k ∧ w n k ≤ d k)
    (hzero : ∀ n, w n 0 = 0)
    (hnorm : ∀ n, (∑' k, w n k) = 1)
    (hJ : ∀ n k j, 0 ≤ J n k j ∧ J n k j ≤ w n k)
    (hstat : ∀ n j, 0 < j → (∑' k, J n k j) = ρ n * w n j)
    (hwlim : ∀ k, Tendsto (fun n => w n k) l (𝓝 (p k)))
    (hJlim : ∀ k j, 0 < j → Tendsto (fun n => J n k j) l (𝓝 (p k * K k j)))
    (hρ : Tendsto ρ l (𝓝 r)) :
    (∀ k, 0 ≤ p k) ∧ p 0 = 0 ∧ Summable p ∧ (∑' k, p k) = 1 ∧
      ∀ j, 0 < j → Summable (fun k => p k * K k j) ∧
        (∑' k, p k * K k j) = r * p j := by
  have hp (k : ℕ) : 0 ≤ p k := ge_of_tendsto' (hwlim k) (fun n => (hw n k).1)
  have hpd (k : ℕ) : p k ≤ d k := le_of_tendsto' (hwlim k) (fun n => (hw n k).2)
  have hp₀ : p 0 = 0 := by
    have h := (hwlim 0).congr (fun n => hzero n)
    exact (tendsto_nhds_unique h tendsto_const_nhds)
  have ht := tendsto_tsum_of_dominated_convergence hd hwlim
    (Eventually.of_forall fun n k => by rw [Real.norm_of_nonneg (hw n k).1]; exact (hw n k).2)
  have hp₁ : (∑' k, p k) = 1 :=
    tendsto_nhds_unique (ht.congr (fun n => hnorm n)) tendsto_const_nhds
  refine ⟨hp, hp₀, Summable.of_nonneg_of_le hp hpd hd, hp₁, ?_⟩
  intro j hj
  have hlim (k : ℕ) := hJlim k j hj
  have hJd (n : ι) (k : ℕ) : J n k j ≤ d k := (hJ n k j).2.trans (hw n k).2
  have hsum := tendsto_tsum_of_dominated_convergence hd hlim
    (Eventually.of_forall fun n k => by rw [Real.norm_of_nonneg (hJ n k j).1]; exact hJd n k)
  have hprod := hρ.mul (hwlim j)
  refine ⟨Summable.of_nonneg_of_le (fun k => ge_of_tendsto' (hlim k) (fun n => (hJ n k j).1))
    (fun k => le_of_tendsto' (hlim k) (fun n => hJd n k)) hd, ?_⟩
  exact tendsto_nhds_unique (hsum.congr (fun n => hstat n j hj)) hprod

theorem summable_count_pow_of_pointwise {ι : Type*} {l : Filter ι} [l.NeBot]
    (w : ι → ℕ → ℝ) (p : ℕ → ℝ) (k : ℕ) (B : ℝ) (hw : ∀ n j, 0 ≤ w n j)
    (hlim : ∀ j, Tendsto (fun n => w n j) l (𝓝 (p j)))
    (hs : ∀ n, Summable (fun j => w n j * (j : ℝ) ^ k))
    (hb : ∀ n, (∑' j, w n j * (j : ℝ) ^ k) ≤ B) :
    Summable (fun j => p j * (j : ℝ) ^ k) := by
  have h (j : ℕ) : 0 ≤ p j := ge_of_tendsto' (hlim j) (fun n => hw n j)
  apply summable_of_sum_le (c := B) (fun j => mul_nonneg (h j) (by positivity))
  intro S
  apply le_of_tendsto' (tendsto_finsetSum S fun j _ => (hlim j).mul_const ((j : ℝ) ^ k))
  intro n
  exact (Summable.sum_le_tsum S (fun j _ => mul_nonneg (hw n j) (by positivity))
    (hs n)).trans (hb n)

end Rhone.MarkovChain
