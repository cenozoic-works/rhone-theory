/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.FStatistics

/-! # F-statistics from structured diploid genotype frequencies -/

@[expose] public section

namespace Rhone.Statistics.FStatistics

open Finset Rhone.Dynamics MarkovChain

/-- Source: holsinger2012_notes, ch. 5, pp. 36–37, eq. (5.10). -/
theorem f_statistics_decomposition_wf_diploid_structure {D : Type*} [Fintype D]
    (w : D → ℝ) (g : D → Fin 2 × Fin 2 → ℝ) (hw : ∑ i, w i = 1)
    (hHS : 0 < wMean w (fun i => hweHet (alleleFreq (g i) 0)))
    (hHT : 0 < hweHet (wMean w (fun i => alleleFreq (g i) 0))) :
    let p i := alleleFreq (g i) (0 : Fin 2)
    let HI := wMean w (fun i => g i (0, 1) + g i (1, 0))
    let HS := wMean w (fun i => hweHet (p i))
    let HT := hweHet (wMean w p)
    1 - fRatio HI HT = (1 - fRatio HI HS) * (1 - fRatio HS HT) ∧
      fRatio HS HT = 2 * wVar w p / HT := by
  dsimp only
  refine ⟨f_statistics_decomposition _ _ _ hHS.ne' hHT.ne', ?_⟩
  rw [← wahlund_identity w _ hw]
  unfold fRatio
  field_simp

/-- Source: holsinger2012_notes, ch. 5, p. 37. -/
theorem f_is_eq_common_deme_coefficient {D : Type*} [Fintype D]
    (w : D → ℝ) (g : D → Fin 2 × Fin 2 → ℝ) (f : ℝ)
    (hlocal : ∀ i, g i (0, 1) + g i (1, 0) = (1 - f) * hweHet (alleleFreq (g i) 0))
    (hHS : 0 < wMean w (fun i => hweHet (alleleFreq (g i) 0))) :
    fRatio (wMean w (fun i => g i (0, 1) + g i (1, 0)))
      (wMean w (fun i => hweHet (alleleFreq (g i) 0))) = f := by
  have hHI : wMean w (fun i => g i (0, 1) + g i (1, 0)) =
      (1 - f) * wMean w (fun i => hweHet (alleleFreq (g i) 0)) := by
    unfold wMean
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by
      dsimp only
      rw [hlocal i]
      ring
  rw [hHI]
  unfold fRatio
  rw [mul_div_cancel_right₀ _ hHS.ne']
  ring

end Rhone.Statistics.FStatistics
