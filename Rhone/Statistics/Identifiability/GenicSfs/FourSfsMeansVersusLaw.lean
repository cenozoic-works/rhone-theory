/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.Identifiability.GenicSfs.FourSfsThreshold
public import Rhone.Statistics.Identifiability.PoissonRandomField.VariableSizePrfOverdispersion

/-! # Exact four-bin mean overlap with separation of the full spectrum law -/

@[expose] public section

namespace Rhone.Statistics.Identifiability

open Coalescent Finset MeasureTheory
open scoped NNReal

/-- Source: sawyer_hartl1992, eq. (11)–(12); griffiths_tavare1994, sec. 2. -/
theorem genicPrf_four_epoch_mean_overlap_distinct_law_threshold :
    ∃ c : ℝ, (743381 / 100000 : ℝ) < c ∧ c < 371691 / 50000 ∧
      ∀ s : ℝ, ((∃ (K : ℕ) (b a : ℕ → ℝ) (r : InteriorSpectrumBin 4 → ℝ≥0),
        IsEpochSchedule K b a ∧ (∀ i, (r i : ℝ) = genicPrfBin s 4 i) ∧
        (∀ i : InteriorSpectrumBin 4,
          (∫ x, markedKingmanInteriorSpectrum 4 x i
              ∂variableSizeMarkedLaw 4 (piecewiseSize K b a) 1) = genicPrfBin s 4 i) ∧
        (variableSizeMarkedLaw 4 (piecewiseSize K b a) 1).map (markedKingmanInteriorSpectrum 4) ≠
          (deterministicPrfLaw r).map (fun count i => (count i : ℝ))) ↔ s < c) := by
  obtain ⟨c, hc₁, hc₂, ht⟩ := genicPrf_four_epoch_threshold
  refine ⟨c, hc₁, hc₂, fun s => ⟨?_, ?_⟩⟩
  · rintro ⟨K, b, a, _, h, _, hm, _⟩
    exact (ht s).mp
      ⟨K, b, a, h, hm ⟨1, by decide⟩, hm ⟨2, by decide⟩, hm ⟨3, by decide⟩⟩
  · intro hs
    obtain ⟨K, b, a, h, h₁, h₂, h₃⟩ := (ht s).mpr hs
    have hm (i : InteriorSpectrumBin 4) :
        (∫ x, markedKingmanInteriorSpectrum 4 x i
          ∂variableSizeMarkedLaw 4 (piecewiseSize K b a) 1) = genicPrfBin s 4 i := by
      have hi := mem_Icc.mp i.property
      change (∫ x, markedKingmanSfs 4 i.val x ∂variableSizeMarkedLaw 4 (piecewiseSize K b a) 1) =
        genicPrfBin s 4 i.val
      rcases (show i.val = 1 ∨ i.val = 2 ∨ i.val = 3 by omega) with hf | hf | hf
      · simpa only [hf] using h₁
      · simpa only [hf] using h₂
      · simpa only [hf] using h₃
    let r (i : InteriorSpectrumBin 4) : ℝ≥0 := (genicPrfBin s 4 i).toNNReal
    refine ⟨K, b, a, r, h, ?_, hm,
      variableSizeMarkedSfs_law_ne_deterministicPrf_piecewise (by decide) h 1 zero_lt_one _⟩
    intro i
    have hpos : 0 ≤ genicPrfBin s 4 i := by
      rw [← hm i]
      exact integral_nonneg (fun x => markedKingmanSfs_nonneg 4 i x)
    exact Real.coe_toNNReal _ hpos

end Rhone.Statistics.Identifiability
