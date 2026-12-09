/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.MohleSagitov.RankedSimplexMass

/-! # The ranked source with a single possible family -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open MeasureTheory Finset MohleSagitov.XiExpansion
open scoped ENNReal

def singleFamilySimplex (x : unitInterval) : RankedSimplex := by
  let f (n : ℕ) : ℝ := if n = 0 then (x : ℝ) else 0
  have hn (i : ℕ) : 0 ≤ f i := by
    by_cases hi : i = 0
    · simpa only [f, ite_eq_left hi] using x.property.1
    · simp [f, hi]
  refine ⟨f, hn, ?_, ?_⟩
  · intro i j hij
    by_cases hj : j = 0
    · have hi : i = 0 := by omega
      rw [hi, hj]
    · simpa only [f, ite_eq_right hj] using hn i
  · intro n
    by_cases hzero : 0 ∈ range n
    · rw [sum_eq_single_of_mem 0 hzero (fun i _ hi => ite_eq_right hi)]
      exact x.property.2
    · have he : ∀ i ∈ range n, f i = 0 :=
        fun i hi => ite_eq_right (show i ≠ 0 from fun h => hzero (h ▸ hi))
      rw [sum_eq_zero he]
      exact zero_le_one

@[simp] theorem singleFamilySimplex_apply (x : unitInterval) (n : ℕ) :
    (singleFamilySimplex x).val n = if n = 0 then (x : ℝ) else 0 := rfl

theorem continuous_singleFamilySimplex : Continuous singleFamilySimplex := by
  change Continuous (fun x => (⟨(singleFamilySimplex x).val,
    (singleFamilySimplex x).property⟩ : RankedSimplex))
  apply Continuous.subtype_mk
  exact continuous_pi fun i => by
    by_cases hi : i = 0
    · simpa [hi] using (continuous_subtype_val : Continuous (Subtype.val : unitInterval → ℝ))
    · simpa [hi] using (continuous_const : Continuous (fun _ : unitInterval => (0 : ℝ)))

noncomputable def singleFamilyRankedMass (x : unitInterval) : RankedMass :=
  simplexToMass (singleFamilySimplex x)

theorem measurable_singleFamilyRankedMass : Measurable singleFamilyRankedMass :=
  measurable_simplexToMass.comp continuous_singleFamilySimplex.measurable

@[simp] theorem singleFamilyRankedMass_one (x : unitInterval) :
    (singleFamilyRankedMass x).1 1 = ENNReal.ofReal x := rfl

@[simp] theorem singleFamilyRankedMass_tail (x : unitInterval) (n : ℕ) :
    (singleFamilyRankedMass x).1 (n + 2) = 0 := by
  change ENNReal.ofReal (if n + 1 = 0 then (x : ℝ) else 0) = 0
  simp

@[simp] theorem singleFamilyRankedMass_zero (x : unitInterval) :
    (singleFamilyRankedMass x).1 0 = ENNReal.ofReal (1 - (x : ℝ)) := by
  change ENNReal.ofReal (1 - ∑' n, if n = 0 then (x : ℝ) else 0) = _
  rw [tsum_eq_single 0 (fun n hn => ite_eq_right hn), ite_eq_left rfl]

theorem paintboxCollisionMass_singleFamilyRankedMass (x : unitInterval) :
    paintboxCollisionMass (singleFamilyRankedMass x) = ENNReal.ofReal ((x : ℝ) ^ 2) := by
  rw [singleFamilyRankedMass, paintboxCollisionMass_simplexToMass]
  congr 1
  change (∑' n, (if n = 0 then (x : ℝ) else 0) ^ 2) = (x : ℝ) ^ 2
  rw [tsum_eq_single 0 (fun n hn => by simp [hn]), ite_eq_left rfl]

end Rhone.Coalescent.ExchangeablePartition
