/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.BackgroundAncestry.LinkedNeutralBackgroundMesh

/-! # Finite-generation chains approximating continuous prescribed background ancestry -/

@[expose] public section

namespace Rhone.Statistics.LinkedNeutralBackgroundFlow.Background

open Filter Topology Rhone.MarkovChain Rhone.MarkovChain.TwoTypeAugmented
open scoped Matrix.Norms.Operator

def census (n : ℕ) := n+2

theorem census_pos (n : ℕ) : 0 < census n := by simp [census]

theorem census_infty : Tendsto (fun n => (census n : ℝ)) atTop atTop := by
  have h : Tendsto census atTop atTop := tendsto_atTop.mpr fun k =>
    (eventually_ge_atTop k).mono fun n hn => by dsimp [census]; omega
  exact tendsto_natCast_atTop_atTop.comp h

noncomputable def roundedCount (B : Background) (s : ℝ) (n : ℕ) : Fin (census n+1) :=
  ⟨⌊(n:ℝ)*B.frequency s⌋₊+1, by
    have hle : ⌊(n:ℝ)*B.frequency s⌋₊ ≤ n := by
      apply Nat.floor_le_of_le
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) (B.frequency_lt_one s).le
    dsimp [census]
    omega⟩

theorem roundedCount_interior (B : Background) (s : ℝ) (n : ℕ) :
    0 < (B.roundedCount s n).val ∧ (B.roundedCount s n).val < census n := by
  have hle : ⌊(n:ℝ)*B.frequency s⌋₊ ≤ n := by
    apply Nat.floor_le_of_le
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (B.frequency_lt_one s).le
  simp only [roundedCount,census]
  omega

theorem roundedCount_error (B : Background) (s : ℝ) (n : ℕ) : |((B.roundedCount s n).val:ℝ)/census n - B.frequency s| ≤ 3/census n := by
  have hp : (0:ℝ) < census n := by exact_mod_cast census_pos n
  have hl := Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) (B.frequency_pos s).le)
  have hh := Nat.lt_floor_add_one ((n:ℝ)*B.frequency s)
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hp, add_mul, neg_mul, div_mul_cancel₀ _ hp.ne']
    simp only [census,roundedCount,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    nlinarith [B.frequency_lt_one s]
  · rw [sub_le_iff_le_add, div_le_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne']
    simp only [census,roundedCount,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    nlinarith [B.frequency_pos s]

theorem roundedCount_fraction (B : Background) (s : ℝ) :
    Tendsto (fun n => ((B.roundedCount s n).val : ℝ)/census n) atTop (𝓝 (B.frequency s)) := by
  have hsmall : Tendsto (fun n => (3:ℝ)/(census n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop census_infty
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hsmall.eventually_lt_const hε] with n hn
  exact (B.roundedCount_error s n).trans_lt hn

noncomputable def roundedDonor (B : Background) (s : ℝ) (n : ℕ) : unitInterval :=
  ⟨((B.roundedCount s n).val:ℝ)/census n, by
    have hp : (0:ℝ) < census n := by exact_mod_cast census_pos n
    exact ⟨div_nonneg (Nat.cast_nonneg _) hp.le, (div_le_one hp).mpr
      (by exact_mod_cast (B.roundedCount_interior s n).2.le)⟩⟩

noncomputable def rareSwitch (B : Background) (s : ℝ) (n : ℕ) : unitInterval :=
  ⟨min 1 (B.recombination s / census n), le_min (by simp)
    (div_nonneg (B.recombination_nonneg _) (Nat.cast_nonneg _)), min_le_left _ _⟩

theorem rareSwitch_limits (B : Background) (s : ℝ) :
    Tendsto (fun n => (B.rareSwitch s n : ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun n => (census n : ℝ)*(B.rareSwitch s n : ℝ)) atTop (𝓝 (B.recombination s)) := by
  have h : Tendsto (fun n => B.recombination s / census n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop census_infty
  have he := h.eventually_lt_const (show (0:ℝ)<1 by norm_num)
  constructor
  · exact h.congr' (he.mono fun n hn => (min_eq_right hn.le).symm)
  · apply tendsto_const_nhds.congr'
    filter_upwards [he] with n hn
    change B.recombination s = (census n : ℝ)*min 1 _
    rw [min_eq_right hn.le]
    field_simp [show (census n : ℝ) ≠ 0 by exact_mod_cast (census_pos n).ne']

noncomputable def finiteBackgroundProduct (B : Background) (t : ℕ → ℝ) (i : ℕ) :
    ℕ → Matrix LinkedPairState LinkedPairState ℝ
  | 0 => 1
  | k+1 => B.finiteBackgroundProduct t i k *
      (linkedPairChain (census_pos i) 1 one_pos (B.roundedCount (t k) i)
        (B.rareSwitch (t k) i) (B.roundedDonor (t k) i)).P ^
        ⌊(t (k+1)-t k)*(census i : ℝ)⌋₊

theorem finiteBackgroundProduct_limit (B : Background) (t : ℕ → ℝ) (ht : Monotone t) (k : ℕ) :
    Tendsto (fun i => B.finiteBackgroundProduct t i k) atTop (𝓝 (B.frozenProduct t k)) := by
  induction k with
  | zero => exact tendsto_const_nhds
  | succ k ih =>
    apply ih.mul
    exact linkedPair_epoch_semigroup census census_pos (fun _ => 1) (fun _ => one_pos)
      (B.roundedCount (t k)) (fun i => (B.roundedCount_interior (t k) i).1)
      (fun i => (B.roundedCount_interior (t k) i).2) (B.rareSwitch (t k)) (B.roundedDonor (t k))
      (B.frequency_pos _) (B.frequency_lt_one _) (B.recombination_nonneg _)
      census_infty.inv_tendsto_atTop (B.roundedCount_fraction _) (B.rareSwitch_limits _).1
      (B.rareSwitch_limits _).2 (B.roundedCount_fraction _) (sub_nonneg.mpr (ht (Nat.le_succ k)))

theorem finiteBackgroundProduct_refines (B : Background) {T : ℝ} (hT : 0 ≤ T)
    (t : ℕ → ℕ → ℝ) (length : ℕ → ℕ) (ht : ∀ m, Monotone (t m))
    (h0 : ∀ m, t m 0 = 0) (hend : ∀ m, t m (length m) = T)
    (hmesh : ∀ δ > 0, ∀ᶠ m in atTop, ∀ k < length m, t m (k+1)-t m k ≤ δ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∀ᶠ i in atTop,
      dist (B.finiteBackgroundProduct (t m) i (length m)) (B.transition 0 T) < ε := by
  have outer := B.frozenProduct_tendsto hT t length ht h0 hend hmesh
  filter_upwards [Metric.tendsto_nhds.mp outer (ε/2) (half_pos hε)] with m hm
  have inner := B.finiteBackgroundProduct_limit (t m) (ht m) (length m)
  filter_upwards [Metric.tendsto_nhds.mp inner (ε/2) (half_pos hε)] with i hi
  exact (dist_triangle _ _ _).trans_lt (by linarith)

end Rhone.Statistics.LinkedNeutralBackgroundFlow.Background
