/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Rhone.Statistics.Identifiability.PoissonRandomField.VariableSizePrfOverdispersion

/-! # Folded variable-size Kingman spectra retain total-count separation -/

@[expose] public section
namespace Rhone.Statistics.Identifiability

open Coalescent Finset MeasureTheory
open scoped NNReal

/-- Source: fu1995, eq. (1), (22). -/
abbrev FoldedSpectrumBin (n : ℕ) := ↥(Icc 1 (n / 2) : Finset ℕ)

/-- Source: fu1995, eq. (1), (22). -/
noncomputable def foldInteriorSpectrum (n : ℕ) (count : InteriorSpectrumBin n → ℝ)
    (j : FoldedSpectrumBin n) : ℝ :=
  ∑ i : InteriorSpectrumBin n,
    if min i.val (n - i.val) = j.val then count i else 0

/-- Source: fu1995, eq. (1), (22). -/
theorem sum_foldInteriorSpectrum (n : ℕ) (count : InteriorSpectrumBin n → ℝ) :
    ∑ j, foldInteriorSpectrum n count j = ∑ i, count i := by
  unfold foldInteriorSpectrum
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  let k := min i.val (n - i.val)
  have hi := mem_Icc.mp i.property
  have hk : k ∈ Icc 1 (n / 2) := by
    apply mem_Icc.mpr
    dsimp [k]
    omega
  let j : FoldedSpectrumBin n := ⟨k, hk⟩
  rw [sum_eq_single j]
  · simp [j, k]
  · intro l _ hl
    exact ite_eq_right fun he => hl (Subtype.ext he.symm)
  · simp

/-- Source: fu1995, eq. (1), (22). -/
noncomputable def markedKingmanFoldedSpectrum (n : ℕ)
    (x : KingmanMutationHistory n × (KingmanMutationBranch n → ℕ)) : FoldedSpectrumBin n → ℝ :=
  foldInteriorSpectrum n (markedKingmanInteriorSpectrum n x)

/-- Source: fu1995, eq. (1), (22). -/
theorem variableSizeMarkedSegregating_ae_eq_sum_folded {ν : ℝ → ℝ} (hν : IsSizeFunction ν)
    (n : ℕ) (θ : ℝ≥0) :
    markedKingmanSegregating n =ᵐ[variableSizeMarkedLaw n ν θ]
      fun x => ∑ j, markedKingmanFoldedSpectrum n x j := by
  filter_upwards [variableSizeMarkedSegregating_ae_eq_sum_sfs hν n θ] with x hx
  rw [hx, markedKingmanFoldedSpectrum, sum_foldInteriorSpectrum]
  exact (Finset.sum_coe_sort (Icc 1 (n - 1)) (fun i : ℕ => markedKingmanSfs n i x)).symm

/-- Source: griffiths_tavare1994, sec. 2; sawyer_hartl1992. -/
theorem variableSizeMarkedFoldedSfs_law_ne_deterministicPrf {ν : ℝ → ℝ} {n : ℕ}
    (hn : 2 ≤ n) (hν : IsSizeFunction ν) (θ : ℝ≥0) (hθ : 0 < θ)
    (h₂ : Integrable (fun q => variableSizeMutationExposure n θ q ^ 2) (variableSizeLaw n ν))
    (r : FoldedSpectrumBin n → ℝ≥0) :
    (variableSizeMarkedLaw n ν θ).map (markedKingmanFoldedSpectrum n) ≠
      (deterministicPrfLaw r).map (fun count i => (count i : ℝ)) := by
  intro heq
  have hs : Measurable (fun count : FoldedSpectrumBin n → ℝ => ∑ i, count i) :=
    Finset.measurable_sum _ fun i _ => measurable_pi_apply i
  have hm : Measurable (markedKingmanFoldedSpectrum n) := by
    apply Measurable.of_eval
    intro j
    unfold markedKingmanFoldedSpectrum foldInteriorSpectrum
    apply Finset.measurable_sum
    intro i _
    split_ifs
    · exact measurable_markedKingmanSfs n i.val
    · exact measurable_const
  have hp : Measurable (fun (count : FoldedSpectrumBin n → ℕ) i => (count i : ℝ)) :=
    Measurable.of_eval fun i => (Measurable.of_discrete (f := fun j : ℕ => (j : ℝ))).comp
      (measurable_pi_apply i)
  have H := congrArg (fun law : Measure (FoldedSpectrumBin n → ℝ) =>
    law.map (fun count => ∑ i, count i)) heq
  rw [Measure.map_map hs hm, Measure.map_map hs hp] at H
  change (variableSizeMarkedLaw n ν θ).map (fun x => ∑ i, markedKingmanFoldedSpectrum n x i) =
    (deterministicPrfLaw r).map deterministicPrfTotal at H
  rw [Measure.map_congr (variableSizeMarkedSegregating_ae_eq_sum_folded hν n θ).symm] at H
  exact variableSizeMarked_law_ne_deterministicPrfTotal hn hν θ hθ h₂ r H

/-- Source: griffiths_tavare1994, sec. 2; sawyer_hartl1992. -/
theorem variableSizeMarkedFoldedSfs_law_ne_deterministicPrf_piecewise {n K : ℕ} (hn : 2 ≤ n)
    {c a : ℕ → ℝ} (h : IsEpochSchedule K c a) (θ : ℝ≥0) (hθ : 0 < θ)
    (r : FoldedSpectrumBin n → ℝ≥0) :
    (variableSizeMarkedLaw n (piecewiseSize K c a) θ).map (markedKingmanFoldedSpectrum n) ≠
      (deterministicPrfLaw r).map (fun count i => (count i : ℝ)) :=
  variableSizeMarkedFoldedSfs_law_ne_deterministicPrf hn (isSizeFunction_piecewiseSize h) θ hθ
    (integrable_variableSizeMutationExposure_sq_piecewise hn h θ) r

end Rhone.Statistics.Identifiability
