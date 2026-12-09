/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.Lambda.SchweinsbergBound
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # Truncated reciprocal-rate potentials for coming down from infinity -/

@[expose] public section

namespace Rhone.Coalescent

open Finset Filter
open scoped ENNReal Topology

noncomputable def reciprocalDescentPotential (γ : ℕ → ℝ) (m b : ℕ) : ℝ :=
  ∑ j ∈ Icc (m + 1) b, 1 / γ j

theorem reciprocalDescentPotential_eq_zero (γ : ℕ → ℝ) (m b : ℕ) (hb : b ≤ m) :
    reciprocalDescentPotential γ m b = 0 := by
  simp [reciprocalDescentPotential, Icc_eq_empty (by omega : ¬m + 1 ≤ b)]

theorem reciprocalDescentPotential_nonneg (γ : ℕ → ℝ)
    (hpos : ∀ b, 2 ≤ b → 0 < γ b) (m b : ℕ) (hm : 1 ≤ m) :
    0 ≤ reciprocalDescentPotential γ m b := by
  apply sum_nonneg
  intro j hj
  exact le_of_lt (one_div_pos.mpr (hpos j (by have := (mem_Icc.mp hj).1; omega)))

theorem reciprocalDescentPotential_mono (γ : ℕ → ℝ)
    (hpos : ∀ b, 2 ≤ b → 0 < γ b) (m : ℕ) (hm : 1 ≤ m) :
    Monotone (reciprocalDescentPotential γ m) := by
  intro a b hab
  apply sum_le_sum_of_subset_of_nonneg
  · exact Icc_subset_Icc_right hab
  · intro j hj _
    exact le_of_lt (one_div_pos.mpr (hpos j (by have := (mem_Icc.mp hj).1; omega)))

/-- Source: sauers2026_descent, “Descent/Coalescent/SchweinsbergBound.lean: Descent.Coalescent.sum_inv_diff_ge”.
-/
theorem reciprocalDescentPotential_drop (γ : ℕ → ℝ)
    (hpos : ∀ b, 2 ≤ b → 0 < γ b)
    (hmono : ∀ i j, 2 ≤ i → i ≤ j → γ i ≤ γ j)
    (m b c : ℕ) (hm : 1 ≤ m) (hcb : c ≤ b) :
    ((b - max m c : ℕ) : ℝ) / γ b ≤
      reciprocalDescentPotential γ m b - reciprocalDescentPotential γ m c := by
  by_cases hbm : b ≤ m
  · have hcm : c ≤ m := hcb.trans hbm
    rw [reciprocalDescentPotential_eq_zero γ m b hbm,
      reciprocalDescentPotential_eq_zero γ m c hcm]
    have hz : b - max m c = 0 := by omega
    simp [hz]
  · have hsub : Icc (m + 1) c ⊆ Icc (m + 1) b := Icc_subset_Icc_right hcb
    have hsdiff : Icc (m + 1) b \ Icc (m + 1) c = Icc (max m c + 1) b := by
      ext j
      simp only [Finset.mem_sdiff, Finset.mem_Icc]
      omega
    have hsum : reciprocalDescentPotential γ m b - reciprocalDescentPotential γ m c =
        ∑ j ∈ Icc (max m c + 1) b, 1 / γ j := by
      rw [reciprocalDescentPotential, reciprocalDescentPotential, ← sum_sdiff_eq_sub hsub,
        hsdiff]
    rw [hsum]
    have hmaxb : max m c ≤ b := by omega
    have hbase := ExchangeablePartition.sum_inv_diff_ge hpos hmono
      (c := max m c) (b := b) (by omega) hmaxb
    have hsub2 : Icc 2 (max m c) ⊆ Icc 2 b := Icc_subset_Icc_right hmaxb
    have hsdiff2 : Icc 2 b \ Icc 2 (max m c) = Icc (max m c + 1) b := by
      ext j
      simp only [Finset.mem_sdiff, Finset.mem_Icc]
      omega
    rw [← sum_sdiff_eq_sub hsub2, hsdiff2] at hbase
    rw [Nat.cast_sub hmaxb]
    exact hbase

theorem reciprocalDescentPotential_twice_drop (γ : ℕ → ℝ)
    (hpos : ∀ b, 2 ≤ b → 0 < γ b)
    (hmono : ∀ i j, 2 ≤ i → i ≤ j → γ i ≤ γ j)
    (m b c : ℕ) (hm : 1 ≤ m) (hcb : c ≤ b) (hbm : 2 * m < b) :
    ((b - c : ℕ) : ℝ) / γ b ≤
      2 * (reciprocalDescentPotential γ m b - reciprocalDescentPotential γ m c) := by
  have hdrop := reciprocalDescentPotential_drop γ hpos hmono m b c hm hcb
  have hnat : b - c ≤ 2 * (b - max m c) := by omega
  have hcast : ((b - c : ℕ) : ℝ) ≤ 2 * ((b - max m c : ℕ) : ℝ) := by exact_mod_cast hnat
  have hgb : 0 < γ b := hpos b (by omega)
  have hdiv := div_le_div_of_nonneg_right hcast hgb.le
  calc
    ((b - c : ℕ) : ℝ) / γ b ≤ 2 * ((b - max m c : ℕ) : ℝ) / γ b := hdiv
    _ = 2 * (((b - max m c : ℕ) : ℝ) / γ b) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hdrop (by norm_num)

theorem extendedReciprocalCriterion_pos (γ : ℕ → ℝ)
    (hcriterion : (∑' b : ℕ, (ENNReal.ofReal (γ (b + 2)))⁻¹) ≠ ⊤)
    (b : ℕ) (hb : 2 ≤ b) : 0 < γ b := by
  have h := ENNReal.ne_top_of_tsum_ne_top hcriterion (b - 2)
  have heq : b - 2 + 2 = b := by omega
  rw [heq] at h
  by_contra hpos
  have hγ : ENNReal.ofReal (γ b) = 0 := ENNReal.ofReal_eq_zero.mpr (not_lt.mp hpos)
  simp [hγ] at h

theorem extendedReciprocalCriterion_summable (γ : ℕ → ℝ)
    (hcriterion : (∑' b : ℕ, (ENNReal.ofReal (γ (b + 2)))⁻¹) ≠ ⊤) :
    Summable (fun b : ℕ => 1 / γ (b + 2)) := by
  have h := ENNReal.summable_toReal hcriterion
  have heq (b : ℕ) : ((ENNReal.ofReal (γ (b + 2)))⁻¹).toReal = 1 / γ (b + 2) := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal
      (extendedReciprocalCriterion_pos γ hcriterion (b + 2) (by omega)).le, one_div]
  simpa only [heq] using h

theorem reciprocalDescentPotential_eq_sum_range (γ : ℕ → ℝ) (m b : ℕ) :
    reciprocalDescentPotential γ m b =
      ∑ i ∈ range (b - m), 1 / γ (i + m + 1) := by
  unfold reciprocalDescentPotential
  apply sum_nbij' (fun j => j - (m + 1)) (fun i => i + m + 1)
  · intro j hj
    have := mem_Icc.mp hj
    exact mem_range.mpr (by omega)
  · intro i hi
    have := mem_range.mp hi
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  · intro j hj
    have := mem_Icc.mp hj
    omega
  · intro i hi
    omega
  · intro j hj
    have := mem_Icc.mp hj
    congr 2
    omega

theorem reciprocalDescentPotential_le_tail (γ : ℕ → ℝ)
    (hpos : ∀ b, 2 ≤ b → 0 < γ b) (hs : Summable (fun b : ℕ => 1 / γ (b + 2)))
    (m b : ℕ) (hm : 1 ≤ m) :
    reciprocalDescentPotential γ m b ≤ ∑' i : ℕ, 1 / γ (i + m + 1) := by
  rw [reciprocalDescentPotential_eq_sum_range]
  have hsum : Summable (fun i : ℕ => 1 / γ (i + m + 1)) := by
    have h := (summable_nat_add_iff (m - 1)).mpr hs
    have he : m - 1 + 2 = m + 1 := by omega
    simpa only [Nat.add_assoc, he] using h
  apply hsum.sum_le_tsum
  intro i _
  exact le_of_lt (one_div_pos.mpr (hpos _ (by omega)))

theorem reciprocalDescentPotential_uniform_small (γ : ℕ → ℝ)
    (hpos : ∀ b, 2 ≤ b → 0 < γ b) (hs : Summable (fun b : ℕ => 1 / γ (b + 2)))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ b : ℕ, reciprocalDescentPotential γ m b ≤ ε := by
  have htail : Tendsto (fun m : ℕ => ∑' i : ℕ, 1 / γ (i + m + 1)) atTop (𝓝 0) := by
    simpa only [Nat.add_assoc] using tendsto_sum_nat_add (fun i : ℕ => 1 / γ (i + 1))
  have hevent : ∀ᶠ m : ℕ in atTop, (∑' i : ℕ, 1 / γ (i + m + 1)) < ε :=
    htail.eventually (Iio_mem_nhds hε)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hevent
  refine ⟨N + 1, by omega, fun b => ?_⟩
  exact (reciprocalDescentPotential_le_tail γ hpos hs (N + 1) b (by omega)).trans
    (hN (N + 1) (by omega)).le

theorem extendedReciprocalCriterion_uniform_small (γ : ℕ → ℝ)
    (hcriterion : (∑' b : ℕ, (ENNReal.ofReal (γ (b + 2)))⁻¹) ≠ ⊤)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ b : ℕ, reciprocalDescentPotential γ m b ≤ ε :=
  reciprocalDescentPotential_uniform_small γ (extendedReciprocalCriterion_pos γ hcriterion)
    (extendedReciprocalCriterion_summable γ hcriterion) ε hε

end Rhone.Coalescent
