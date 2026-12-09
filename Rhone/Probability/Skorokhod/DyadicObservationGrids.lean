/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Probability.Skorokhod.DyadicStoppingTime

/-! # Nested dense dyadic observation grids -/

@[expose] public section

namespace Rhone.MarkovChain

open Filter Topology Set
open scoped NNReal

noncomputable def dyadicObservationTime (j n : ℕ) : ℝ≥0 :=
  (n : ℝ≥0) / (2 : ℝ≥0) ^ j

theorem strictMono_dyadicObservationTime (j : ℕ) : StrictMono (dyadicObservationTime j) := by
  intro m n hmn
  simpa only [dyadicObservationTime,
    div_lt_div_iff_of_pos_right (by positivity : (0 : ℝ≥0) < 2 ^ j),
    Nat.cast_lt] using hmn

theorem dyadicObservationTime_scale (j k n : ℕ) :
    dyadicObservationTime (j + k) (n * 2 ^ k) = dyadicObservationTime j n := by
  simp only [dyadicObservationTime, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add]
  rw [mul_div_mul_right _ _ (by positivity : (2 : ℝ≥0) ^ k ≠ 0)]

theorem monotone_dyadicObservationRange :
    Monotone (fun j => Set.range (dyadicObservationTime j)) := by
  intro j k hjk
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hjk
  rintro _ ⟨n, rfl⟩
  exact ⟨n * 2 ^ r, dyadicObservationTime_scale j r n⟩

def dyadicObservationSet : Set ℝ≥0 := ⋃ j, Set.range (dyadicObservationTime j)

noncomputable def dyadicObservationRight (t : ℝ≥0) (j : ℕ) : ℝ≥0 :=
  dyadicCeilTime j t + dyadicObservationTime j 1

theorem dyadicObservationRight_lt (t : ℝ≥0) (j : ℕ) : t < dyadicObservationRight t j := by
  exact (le_dyadicCeilTime j t).trans_lt (lt_add_of_pos_right _ (by
    unfold dyadicObservationTime
    positivity))

theorem dyadicObservationRight_mem (t : ℝ≥0) (j : ℕ) :
    dyadicObservationRight t j ∈ Set.range (dyadicObservationTime j) := by
  refine ⟨⌈(t : ℝ) * (2 : ℝ) ^ j⌉₊ + 1, ?_⟩
  simp only [dyadicObservationRight, dyadicCeilTime, dyadicObservationTime,
    Nat.cast_add, Nat.cast_one, add_div]

theorem tendsto_dyadicObservationRight (t : ℝ≥0) :
    Tendsto (dyadicObservationRight t) atTop (𝓝[Set.Ioi t ∩ dyadicObservationSet] t) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have hgeom : Tendsto (fun j : ℕ => (1 / 2 : ℝ≥0) ^ j) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hg : Tendsto (fun j => dyadicObservationTime j 1) atTop (𝓝 0) := by
      simpa [dyadicObservationTime, div_pow] using hgeom
    unfold dyadicObservationRight
    simpa only [add_zero] using (tendsto_dyadicCeilTime t).add hg
  · exact Eventually.of_forall fun j =>
      ⟨dyadicObservationRight_lt t j, Set.mem_iUnion.mpr ⟨j, dyadicObservationRight_mem t j⟩⟩

theorem dense_dyadicObservationSet : Dense dyadicObservationSet := by
  intro t
  apply mem_closure_of_tendsto ((tendsto_dyadicObservationRight t).mono_right nhdsWithin_le_nhds)
  exact Eventually.of_forall fun j => Set.mem_iUnion.mpr ⟨j, dyadicObservationRight_mem t j⟩

end Rhone.MarkovChain
