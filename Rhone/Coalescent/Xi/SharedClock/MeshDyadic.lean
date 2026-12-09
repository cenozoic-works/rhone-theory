/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.SharedClock.MeshLimit
public import Rhone.Coalescent.Xi.PoissonPaintboxGenealogy

/-! # Quadratic traffic vanishes on bounded dyadic meshes -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent.ExchangeablePartition

open Filter Rhone.MarkovChain Set Topology
open scoped NNReal

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
def xiDyadicClockGrid {T : ℝ} (hT : 0 ≤ T) (m : ℕ)
    (j : Fin (⌈T * (2 : ℝ) ^ m⌉₊ + 1)) : ℝ≥0 :=
  ⟨(dyadicGridTime hT m j).val, (dyadicGridTime hT m j).property.1⟩

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiDyadicClockGrid_mono {T : ℝ} (hT : 0 ≤ T) (m : ℕ) :
    Monotone (xiDyadicClockGrid hT m) := by
  intro a b hab
  exact min_le_min_left T
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hab) (by positivity))

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiDyadicClockGrid_sq_sum_le {T : ℝ} (hT : 0 ≤ T) (m : ℕ) :
    ∑ j, (xiPoissonObservationIntervals _ (xiDyadicClockGrid_mono hT m) j : ℝ) ^ 2 ≤
      T * (1 / 2 : ℝ) ^ m := by
  let q := ⌈T * (2 : ℝ) ^ m⌉₊
  let D := (2 : ℝ) ^ m
  let f (j : Fin (q + 1)) := min T ((j.val : ℝ) / D)
  let d (j : Fin (q + 1)) := f j - (Fin.cons 0 f : Fin (q + 2) → ℝ) j.castSucc
  have hpositive : 0 < D := by dsimp [D]; positivity
  have hd (j) : d j =
      (xiPoissonObservationIntervals _ (xiDyadicClockGrid_mono hT m) j : ℝ) := rfl
  have hnonneg (j) : 0 ≤ d j := by rw [hd]; exact NNReal.coe_nonneg _
  have hmax (j) : d j ≤ 1 / D := by
    refine Fin.cases ?_ (fun j => ?_) j
    · have hz : d 0 = 0 := by simp [d, f, min_eq_right hT]
      rw [hz]
      positivity
    have he : d j.succ =
        min T (((j.val : ℝ) + 1) / D) - min T ((j.val : ℝ) / D) := by
      simp [d, f]
    rw [he]
    by_cases h : T ≤ (j.val : ℝ) / D
    · rw [min_eq_left h, min_eq_left (h.trans
        (div_le_div_of_nonneg_right (by linarith) hpositive.le))]
      simp [hpositive.le]
    · rw [min_eq_right (le_of_not_ge h)]
      have hb := min_le_right T (((j.val : ℝ) + 1) / D)
      rw [add_div] at hb ⊢
      linarith
  have hsum : ∑ j, d j = f (Fin.last q) := by
    have h := Fin.sum_univ_castSucc (Fin.cons 0 f : Fin (q + 2) → ℝ)
    rw [Fin.sum_univ_succ, Fin.cons_zero] at h
    simp only [Fin.cons_succ, zero_add] at h
    have hlast : (Fin.cons 0 f : Fin (q + 2) → ℝ) (Fin.last (q + 1)) = f (Fin.last q) := by
      rw [← Fin.succ_last, Fin.cons_succ]
    rw [hlast] at h
    simp only [d, Finset.sum_sub_distrib]
    linarith
  change (∑ j, (d j) ^ 2) ≤ T * (1 / 2 : ℝ) ^ m
  calc
    ∑ j, (d j) ^ 2 ≤ ∑ j, (1 / D) * d j :=
      Finset.sum_le_sum fun j _ => by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (hmax j) (hnonneg j)
    _ = (1 / D) * f (Fin.last q) := by rw [← Finset.mul_sum, hsum]
    _ ≤ (1 / D) * T := mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
    _ = T * (1 / 2 : ℝ) ^ m := by rw [mul_comm, one_div_pow]

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiDyadicClockGrid_eventually_Ico {T : ℝ} (hT : 0 ≤ T)
    (t : Icc (0 : ℝ) T) {u : ℝ≥0} (hu : t.val < (u : ℝ)) :
    ∀ᶠ m in atTop, xiDyadicClockGrid hT m (dyadicTimeIndex m t) ∈
      Ico (⟨t.val, t.property.1⟩ : ℝ≥0) u := by
  have h := (continuous_subtype_val.tendsto t).comp (tendsto_dyadicGridTime_index hT t)
  exact (h.eventually_lt_const hu).mono fun m hm =>
    ⟨dyadicGridTime_index_le hT m t, hm⟩

end Rhone.Coalescent.ExchangeablePartition
