/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Rhone.Statistics.TajimaD.KingmanTajimaTail

/-! # A sector series and a second-moment error bound for the neutral Tajima mean

The coefficient at site count s is the expected pairwise diversity in that sector
minus its probability times s/a₁. The explicit remainder uses no uncomputed tail
integral. The marked history law retains dependence of the sites on their genealogy.
-/

@[expose] public section
namespace Rhone.Statistics

open Coalescent Finset MeasureTheory Set
open scoped NNReal

noncomputable section

private abbrev History (n : ℕ) := KingmanMutationHistory n × (KingmanMutationBranch n → ℕ)

/-- Marked histories with exactly s segregating sites. -/
def kingmanSiteSector (n s : ℕ) : Set (KingmanMutationHistory n × (KingmanMutationBranch n → ℕ)) :=
  {x | markedKingmanSegregating n x = (s : ℝ)}

private theorem measurable_sector (n s : ℕ) : MeasurableSet (kingmanSiteSector n s) :=
  measurableSet_eq_fun (measurable_markedKingmanSegregating n) measurable_const

private theorem sector_disjoint (n : ℕ) : Pairwise (fun i j => Disjoint (kingmanSiteSector n i)
    (kingmanSiteSector n j)) := by
  intro i j hij
  exact Set.disjoint_left.mpr fun x hi hj =>
    hij (Nat.cast_injective (R := ℝ) ((show markedKingmanSegregating n x = (i : ℝ) from hi).symm.trans hj))

private theorem site_count_cast {n : ℕ} (x : History n) :
    ((∑ b, x.2 b : ℕ) : ℝ) = markedKingmanSegregating n x := by
  simp only [markedKingmanSegregating, Nat.cast_sum]

private theorem sector_union (n : ℕ) : (⋃ s, kingmanSiteSector n s) = univ := by
  ext x
  simp only [mem_iUnion, mem_univ, iff_true]
  exact ⟨∑ b, x.2 b, (site_count_cast x).symm⟩

private theorem sector_range (n M : ℕ) :
    (⋃ s ∈ range (M+1), kingmanSiteSector n s) = {x | markedKingmanSegregating n x ≤ (M : ℝ)} := by
  ext x
  simp only [mem_iUnion, Finset.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨s, hs, hx⟩
    rw [show markedKingmanSegregating n x = (s : ℝ) from hx]
    exact_mod_cast Nat.le_of_lt_succ hs
  · intro hx
    rw [← site_count_cast] at hx
    have h : ∑ b, x.2 b ≤ M := by exact_mod_cast hx
    exact ⟨∑ b, x.2 b, Nat.lt_succ_of_le h, (site_count_cast x).symm⟩

/-- The expected numerator in the sector, expressed using its diversity integral and mass. -/
def kingmanTajimaSectorCoefficient (n : ℕ) (θ : ℝ≥0) (s : ℕ) : ℝ :=
  (∫ x in kingmanSiteSector n s, markedKingmanPi n x ∂markedKingmanLaw n θ) -
    (markedKingmanLaw n θ).real (kingmanSiteSector n s) * ((s : ℝ) / (tajimaA1 n : ℝ))

private theorem sector_numerator {n : ℕ} (hn : 2 ≤ n) (θ : ℝ≥0) (s : ℕ) :
    (∫ x in kingmanSiteSector n s, markedKingmanTajimaNumerator n x ∂markedKingmanLaw n θ)
      = kingmanTajimaSectorCoefficient n θ s := by
  have he (x : History n) (hx : x ∈ kingmanSiteSector n s) :
      markedKingmanWatterson n x = (s : ℝ) / (tajimaA1 n : ℝ) := by
    rw [markedKingmanWatterson, show markedKingmanSegregating n x = (s : ℝ) from hx]
  unfold markedKingmanTajimaNumerator kingmanTajimaSectorCoefficient
  rw [integral_sub (integrable_markedKingmanPi hn θ).integrableOn
    (integrable_markedKingmanWatterson n θ).integrableOn,
    setIntegral_congr_fun (measurable_sector n s) he, setIntegral_const, smul_eq_mul]

private theorem sector_D {n : ℕ} (hn : 2 ≤ n) (θ : ℝ≥0) (s : ℕ) :
    (∫ x in kingmanSiteSector n s, markedKingmanTajimaD n x ∂markedKingmanLaw n θ)
      = kingmanTajimaSectorCoefficient n θ s / Real.sqrt (tajimaVarianceEstimate n s) := by
  have he (x : History n) (hx : x ∈ kingmanSiteSector n s) :
      markedKingmanTajimaD n x = markedKingmanTajimaNumerator n x / Real.sqrt (tajimaVarianceEstimate n s) := by
    rw [markedKingmanTajimaD_eq, markedKingmanTajimaVarianceEstimate_eq,
      show markedKingmanSegregating n x = (s : ℝ) from hx]
  rw [setIntegral_congr_fun (measurable_sector n s) he, integral_div, sector_numerator hn]

/-- The series for the standardized statistic on the full constant-census Kingman law.
Source: Tajima (1989), pp. 588–589, Eqs. (28)–(38). -/
theorem markedKingmanTajimaD_sector_series {n : ℕ} (hn : 4 ≤ n) (θ : ℝ≥0) :
    HasSum (fun s : ℕ => kingmanTajimaSectorCoefficient n θ s /
      Real.sqrt (tajimaVarianceEstimate n s)) (∫ x, markedKingmanTajimaD n x ∂markedKingmanLaw n θ) := by
  have hs := hasSum_integral_iUnion (measurable_sector n) (sector_disjoint n)
    (integrable_markedKingmanTajimaD hn θ).integrableOn
  rw [sector_union, Measure.restrict_univ] at hs
  simpa only [sector_D (show 2 ≤ n by omega)] using hs

/-- The terms through M integrate exactly the histories having at most M marks. -/
theorem markedKingmanTajimaD_retained_sectors {n : ℕ} (hn : 4 ≤ n) (θ : ℝ≥0) (M : ℕ) :
    (∫ x in {x | markedKingmanSegregating n x ≤ (M : ℝ)}, markedKingmanTajimaD n x
      ∂markedKingmanLaw n θ) = ∑ s ∈ range (M+1), kingmanTajimaSectorCoefficient n θ s /
        Real.sqrt (tajimaVarianceEstimate n s) := by
  rw [← sector_range, integral_biUnion_finset _ (fun s _ => measurable_sector n s)
    (fun i _ j _ hij => sector_disjoint n hij)
    (fun _ _ => (integrable_markedKingmanTajimaD hn θ).integrableOn)]
  simp only [sector_D (show 2 ≤ n by omega)]

/-- The actual truncation error is at most C_n E[S²]/(M+1). Source for the second moment:
Watterson (1975), p. 258, Eqs. (1.4a)–(1.5a). -/
theorem markedKingmanTajimaD_sector_error {n : ℕ} (hn : 4 ≤ n) (θ : ℝ≥0) (M : ℕ) :
    ‖(∫ x, markedKingmanTajimaD n x ∂markedKingmanLaw n θ) -
      ∑ s ∈ range (M+1), kingmanTajimaSectorCoefficient n θ s /
        Real.sqrt (tajimaVarianceEstimate n s)‖ ≤
    kingmanTajimaTailConstant n * (((θ : ℝ) * (tajimaA1 n : ℝ) +
      (θ : ℝ)^2 * ((tajimaA1 n : ℝ)^2 + (tajimaA2 n : ℝ))) / ((M : ℝ) + 1)) := by
  have hn₂ : 2 ≤ n := by omega
  let μ := markedKingmanLaw n θ
  let A := {x : History n | (M : ℝ) < markedKingmanSegregating n x}
  have hm : MeasurableSet A := measurableSet_lt measurable_const (measurable_markedKingmanSegregating n)
  have hM : (0 : ℝ) < M + 1 := by positivity
  have hC : 0 ≤ kingmanTajimaTailConstant n := by
    unfold kingmanTajimaTailConstant
    exact mul_nonneg (le_max_of_le_right (inv_nonneg.mpr (tajimaA1_real_pos hn₂).le))
      (inv_nonneg.mpr (Real.sqrt_nonneg _))
  rw [← markedKingmanTajimaD_retained_sectors hn, ← markedKingmanSegregating_second_moment hn₂]
  refine (markedKingmanTajimaD_truncation_error hn θ M).trans (mul_le_mul_of_nonneg_left ?_ hC)
  have hi := (integrable_markedKingmanSegregating_sq n θ).div_const ((M : ℝ)+1)
  calc
    (∫ x in A, markedKingmanSegregating n x ∂μ) ≤
        ∫ x in A, markedKingmanSegregating n x ^ 2 / ((M : ℝ)+1) ∂μ := by
      apply setIntegral_mono_on (integrable_markedKingmanSegregating n θ).integrableOn hi.integrableOn hm
      intro x hx
      have h : M < ∑ b, x.2 b := by
        change (M : ℝ) < markedKingmanSegregating n x at hx
        rw [← site_count_cast] at hx
        exact_mod_cast hx
      have h' : (M : ℝ)+1 ≤ markedKingmanSegregating n x := by
        rw [← site_count_cast]
        exact_mod_cast Nat.succ_le_of_lt h
      have hS : 0 ≤ markedKingmanSegregating n x := by rw [← site_count_cast]; positivity
      exact (le_div_iff₀ hM).2 (by nlinarith [mul_nonneg hS (sub_nonneg.mpr h')])
    _ ≤ ∫ x, markedKingmanSegregating n x ^ 2 / ((M : ℝ)+1) ∂μ :=
      setIntegral_le_integral hi (ae_of_all μ fun x => div_nonneg (sq_nonneg _) hM.le)
    _ = _ := integral_div _ _

end
end Rhone.Statistics
