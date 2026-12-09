/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Probability.ChineseRestaurant

/-! # Labelled Ewens partitions under deletion -/

@[expose] public section

namespace Rhone.Coalescent

open Finset Rhone.Probability Rhone.Combinatorics

/-- Source: berestycki2009, sec. 1.3.1, eq. (8), p. 17. -/
theorem crpStep_dropElem {θ : ℝ} (hθ : 0 < θ) {N m : ℕ} (hm : m < N)
    {ζ : Finset (Finset (Fin N))} (hζ : IsSetPartition (initSeg N m) ζ) :
    (crpStep θ N m ζ).map (dropElem (⟨m, hm⟩ : Fin N)) = PMF.pure ζ := by
  classical
  have hsum : ∑ B ∈ ζ, B.card = m :=
    (sum_card_of_isSetPartition hζ).trans (card_initSeg hm.le)
  unfold crpStep
  rw [dite_eq_left ⟨hθ, hm, hsum⟩, PMF.map_comp]
  ext η
  rw [PMF.map_apply, PMF.pure_apply]
  rw [tsum_eq_sum (s := insertNone ζ)]
  · simp only [PMF.ofFinset_apply]
    by_cases hη : η = ζ
    · rw [ite_eq_left hη]
      calc
        _ = ∑ o ∈ insertNone ζ, crpWeight θ m ζ o := by
          apply Finset.sum_congr rfl
          intro o ho
          rw [Function.comp_apply, dropElem_addElem hζ (notMem_initSeg hm) ho,
            ite_eq_left hη]
        _ = 1 := sum_crpWeight hθ ζ hsum
    · rw [ite_eq_right hη]
      apply Finset.sum_eq_zero
      intro o ho
      rw [Function.comp_apply, dropElem_addElem hζ (notMem_initSeg hm) ho,
        ite_eq_right hη]
  · intro o ho
    rw [PMF.ofFinset_apply_of_notMem _ _ ho]
    split_ifs <;> rfl

/-- Source: berestycki2009, sec. 1.3.1, eq. (8), p. 17. -/
theorem crp_dropElem {θ : ℝ} (hθ : 0 < θ) {N m : ℕ} (hm : m < N) :
    (crp θ N (m + 1)).map (dropElem (⟨m, hm⟩ : Fin N)) = crp θ N m := by
  classical
  rw [crp, PMF.map_bind]
  calc
    (crp θ N m).bind (fun ζ => (crpStep θ N m ζ).map (dropElem (⟨m, hm⟩ : Fin N))) =
        (crp θ N m).bind PMF.pure := by
      ext η
      simp only [PMF.bind_apply]
      apply tsum_congr
      intro ζ
      by_cases hζ : IsSetPartition (initSeg N m) ζ
      · rw [crpStep_dropElem hθ hm hζ]
      · rw [crp_apply hθ N hm.le ζ, ite_eq_right hζ]
        simp
    _ = crp θ N m := PMF.bind_pure _

end Rhone.Coalescent
