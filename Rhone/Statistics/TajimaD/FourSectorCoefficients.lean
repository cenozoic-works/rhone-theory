/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.SegregatingGeneratingFunction
public import Rhone.Statistics.TajimaD.FourSampleMean
public import Rhone.Statistics.TajimaD.FourSectorRounding
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Analytic.OfScalars

/-! # Site-sector coefficients in the four-tip marked Kingman law -/

@[expose] public section
namespace Rhone.Statistics

open Coalescent Filter Finset MeasureTheory Set
open scoped ENNReal NNReal Topology

section SectorIntegral

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private def countSector (count : X → ℕ) (s : ℕ) : Set X := {x | count x = s}

private theorem measurableSet_countSector {count : X → ℕ} (hc : Measurable count) (s : ℕ) :
    MeasurableSet (countSector count s) :=
  hc (measurableSet_singleton s)

omit [MeasurableSpace X] in
private theorem countSector_disjoint (count : X → ℕ) :
    Pairwise (fun a b => Disjoint (countSector count a) (countSector count b)) :=
  fun _ _ h => Set.disjoint_left.mpr fun _ ha hb => h (ha.symm.trans hb)

omit [MeasurableSpace X] in
private theorem iUnion_countSector (count : X → ℕ) : (⋃ s, countSector count s) = univ := by
  ext x
  simp [countSector]

private theorem summable_norm_countSector_integral {count : X → ℕ} (hc : Measurable count)
    {f : X → ℝ} (hf : Integrable f μ) :
    Summable fun s => ‖∫ x in countSector count s, f x ∂μ‖ := by
  have habs := hasSum_integral_iUnion (measurableSet_countSector hc) (countSector_disjoint count)
    (f := fun x => ‖f x‖) hf.norm.integrableOn
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun _ => norm_integral_le_integral_norm _) habs.summable

private theorem hasSum_countSector_integral_pow {count : X → ℕ} (hc : Measurable count)
    {f : X → ℝ} (hf : Integrable f μ) {z : ℝ} (hz : z ∈ Set.Icc 0 1) :
    HasSum (fun s => (∫ x in countSector count s, f x ∂μ) * z ^ s)
      (∫ x, f x * z ^ count x ∂μ) := by
  have hm : Measurable (fun x => z ^ count x) := Measurable.of_discrete.comp hc
  have hi := hf.mul_bdd hm.aestronglyMeasurable
    (ae_of_all μ fun x => show ‖z ^ count x‖ ≤ 1 by
      rw [Real.norm_of_nonneg (pow_nonneg hz.1 _)]
      exact pow_le_one₀ hz.1 hz.2)
  have hs := hasSum_integral_iUnion (measurableSet_countSector hc) (countSector_disjoint count)
    hi.integrableOn
  rw [iUnion_countSector, Measure.restrict_univ] at hs
  have hterm (s : ℕ) : (∫ x in countSector count s, f x * z ^ count x ∂μ) =
      (∫ x in countSector count s, f x ∂μ) * z ^ s := by
    rw [← integral_mul_const]
    apply setIntegral_congr_fun (measurableSet_countSector hc s)
    intro x hx
    change f x * z ^ count x = f x * z ^ s
    rw [show count x = s from hx]
  simpa only [hterm] using hs

end SectorIntegral

private theorem coeff_eq_of_positive_series_eq {a b : ℕ → ℝ}
    (ha : Summable fun s => ‖a s‖) (hb : Summable fun s => ‖b s‖)
    (h : ∀ z ∈ Ioo (0 : ℝ) 1, (∑' s, a s * z ^ s) = ∑' s, b s * z ^ s) :
    a = b := by
  let p := FormalMultilinearSeries.ofScalars ℝ a
  let q := FormalMultilinearSeries.ofScalars ℝ b
  have hp : 1 ≤ p.radius := by
    simpa using p.le_radius_of_summable (r := 1)
      (by simpa [p, FormalMultilinearSeries.ofScalars_norm] using ha)
  have hq : 1 ≤ q.radius := by
    simpa using q.le_radius_of_summable (r := 1)
      (by simpa [q, FormalMultilinearSeries.ofScalars_norm] using hb)
  have hpAt := (p.hasFPowerSeriesOnBall (zero_lt_one.trans_le hp)).hasFPowerSeriesAt
  have hqAt := (q.hasFPowerSeriesOnBall (zero_lt_one.trans_le hq)).hasFPowerSeriesAt
  have hr : ∀ᶠ z : ℝ in 𝓝[>] (0 : ℝ), p.sum z = q.sum z := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with z hz
    change FormalMultilinearSeries.ofScalarsSum a z = FormalMultilinearSeries.ofScalarsSum b z
    simpa only [FormalMultilinearSeries.ofScalars_sum_eq, smul_eq_mul] using h z hz
  have hpunct : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) :=
    nhdsWithin_mono _ fun _ hz => mem_compl_singleton_iff.mpr (ne_of_gt hz)
  have he : ∀ᶠ z : ℝ in 𝓝 (0 : ℝ), p.sum z = q.sum z :=
    (hpAt.analyticAt.frequently_eq_iff_eventually_eq hqAt.analyticAt).mp
      (hr.frequently.filter_mono hpunct)
  have hpq := hpAt.eq_formalMultilinearSeries_of_eventually hqAt he
  funext s
  have hs := congrArg (fun r : FormalMultilinearSeries ℝ ℝ ℝ => r s (fun _ => (1 : ℝ))) hpq
  simpa [p, q, FormalMultilinearSeries.ofScalars_apply_eq] using hs

/-- Coefficient of z^s in a simple pole at k. -/
def tajimaFourSimplePole (k s : ℕ) : ℚ := 1 / (k : ℚ) ^ (s+1)

/-- Coefficient of z^s in a double pole at k. -/
def tajimaFourDoublePole (k s : ℕ) : ℚ := (s+1 : ℕ) / (k : ℚ) ^ (s+2)

/-- Four-tip segregating-count mass, for mutation intensity one. -/
def tajimaFourSiteCoeff (s : ℕ) : ℚ :=
  3 * tajimaFourSimplePole 2 s - 6 * tajimaFourSimplePole 3 s + 3 * tajimaFourSimplePole 4 s

/-- Signed numerator integral in a four-tip site sector, for mutation intensity one. -/
def tajimaFourCenteredCoeff (s : ℕ) : ℚ :=
  -(13/66) * tajimaFourSimplePole 2 s + (2/33) * tajimaFourDoublePole 2 s +
    (35/33) * tajimaFourSimplePole 3 s - (2/11) * tajimaFourDoublePole 3 s -
    (19/22) * tajimaFourSimplePole 4 s - (6/11) * tajimaFourDoublePole 4 s

private theorem hasSum_simplePole {k : ℕ} (hk : 1 < k) {z : ℝ} (hz : z ∈ Set.Icc 0 1) :
    HasSum (fun s => (tajimaFourSimplePole k s : ℝ) * z ^ s) (1 / ((k : ℝ) - z)) := by
  have hkR : (1 : ℝ) < k := by exact_mod_cast hk
  have hk0 : (k : ℝ) ≠ 0 := by linarith
  have hkz : (k : ℝ) - z ≠ 0 := by linarith [hz.2]
  have hq : ‖z / (k : ℝ)‖ < 1 := by
    rw [Real.norm_of_nonneg (div_nonneg hz.1 (Nat.cast_nonneg k))]
    exact (div_lt_one (by positivity)).2 (hz.2.trans_lt hkR)
  have h := (hasSum_geometric_of_norm_lt_one hq).mul_left (1 / (k : ℝ))
  convert h using 1
  · funext s
    simp [tajimaFourSimplePole, div_pow, pow_succ]
    ring
  · field_simp [hk0, hkz]

private theorem hasSum_doublePole {k : ℕ} (hk : 1 < k) {z : ℝ} (hz : z ∈ Set.Icc 0 1) :
    HasSum (fun s => (tajimaFourDoublePole k s : ℝ) * z ^ s) (1 / ((k : ℝ) - z) ^ 2) := by
  have hkR : (1 : ℝ) < k := by exact_mod_cast hk
  have hk0 : (k : ℝ) ≠ 0 := by linarith
  have hkz : (k : ℝ) - z ≠ 0 := by linarith [hz.2]
  have hq : ‖z / (k : ℝ)‖ < 1 := by
    rw [Real.norm_of_nonneg (div_nonneg hz.1 (Nat.cast_nonneg k))]
    exact (div_lt_one (by positivity)).2 (hz.2.trans_lt hkR)
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one 1 hq).mul_left (1 / (k : ℝ) ^ 2)
  convert h using 1
  · funext s
    simp [tajimaFourDoublePole, div_pow, pow_add, Nat.choose_one_right]
    ring
  · have hsub : 1 - z / (k : ℝ) = ((k : ℝ)-z) / k := by field_simp
    rw [hsub, div_pow]
    field_simp [hk0, hkz]
    ring

private theorem site_series {z : ℝ} (hz : z ∈ Set.Icc 0 1) :
    HasSum (fun s => (tajimaFourSiteCoeff s : ℝ) * z ^ s)
      (3 / (2-z) - 6 / (3-z) + 3 / (4-z)) := by
  have h := (((hasSum_simplePole (by decide : 1 < 2) hz).mul_left 3).sub
    ((hasSum_simplePole (by decide : 1 < 3) hz).mul_left 6)).add
    ((hasSum_simplePole (by decide : 1 < 4) hz).mul_left 3)
  convert h using 1
  · funext s
    push_cast [tajimaFourSiteCoeff]
    ring
  · push_cast
    ring

private theorem centered_series {z : ℝ} (hz : z ∈ Set.Icc 0 1) :
    HasSum (fun s => (tajimaFourCenteredCoeff s : ℝ) * z ^ s)
      (-(13 / (66 * (2-z))) + 2 / (33 * (2-z)^2) +
        35 / (33 * (3-z)) - 2 / (11 * (3-z)^2) -
        19 / (22 * (4-z)) - 6 / (11 * (4-z)^2)) := by
  have h := ((((((hasSum_simplePole (by decide : 1 < 2) hz).mul_left (-(13/66)) ).add
    ((hasSum_doublePole (by decide : 1 < 2) hz).mul_left (2/33))).add
    ((hasSum_simplePole (by decide : 1 < 3) hz).mul_left (35/33))).sub
    ((hasSum_doublePole (by decide : 1 < 3) hz).mul_left (2/11))).sub
    ((hasSum_simplePole (by decide : 1 < 4) hz).mul_left (19/22))).sub
    ((hasSum_doublePole (by decide : 1 < 4) hz).mul_left (6/11))
  convert h using 1
  · funext s
    push_cast [tajimaFourCenteredCoeff]
    ring
  · push_cast
    have h2 : 2 - z ≠ 0 := by linarith [hz.2]
    have h3 : 3 - z ≠ 0 := by linarith [hz.2]
    have h4 : 4 - z ≠ 0 := by linarith [hz.2]
    field_simp [h2, h3, h4]

abbrev TajimaFourMarkedHistory :=
  KingmanMutationHistory 4 × (KingmanMutationBranch 4 → ℕ)

def tajimaFourCount (x : TajimaFourMarkedHistory) : ℕ := ∑ b, x.2 b

def tajimaFourSector (s : ℕ) : Set TajimaFourMarkedHistory := {x | tajimaFourCount x = s}

theorem measurable_tajimaFourCount : Measurable tajimaFourCount := by
  unfold tajimaFourCount
  fun_prop

private theorem integral_site_pgf {z : ℝ} (hz : z ∈ Set.Icc 0 1) :
    (∫ x : TajimaFourMarkedHistory, z ^ tajimaFourCount x ∂markedKingmanLaw 4 1) =
      6 / ((2-z) * (3-z) * (4-z)) := by
  unfold tajimaFourCount
  rw [markedKingmanSegregating_pgf 4 1 hz.1 hz.2]
  have hRange : Finset.Icc 1 (4 - 1 : ℕ) = {1, 2, 3} := by decide
  rw [hRange]
  norm_num
  ring

/-- The ordinary generating function identifies the mass of every actual site sector. -/
theorem markedKingman_four_unit_site_sector (s : ℕ) :
    (markedKingmanLaw 4 1).real (tajimaFourSector s) = tajimaFourSiteCoeff s := by
  have hi : Integrable (fun _ : TajimaFourMarkedHistory => (1 : ℝ)) (markedKingmanLaw 4 1) :=
    integrable_const _
  have ha := summable_norm_countSector_integral measurable_tajimaFourCount hi
  have hb : Summable fun k => ‖(tajimaFourSiteCoeff k : ℝ)‖ := by
    have hs := (site_series (z := 1) (by simp)).summable
    simpa using hs.norm
  have hcoef := coeff_eq_of_positive_series_eq ha hb fun z hz => by
    have hz' : z ∈ Set.Icc 0 1 := ⟨hz.1.le, hz.2.le⟩
    rw [(hasSum_countSector_integral_pow measurable_tajimaFourCount hi hz').tsum_eq,
      (site_series hz').tsum_eq]
    simp only [one_mul]
    rw [integral_site_pgf hz', tajimaFour_epoch_site_partial_fractions z hz.2.le]
  have h := congrFun hcoef s
  simpa [tajimaFourSector, countSector, setIntegral_const] using h

/-- Sector integral of the actual centered numerator, extracted from its marked transform. -/
theorem markedKingman_four_unit_centered_sector (s : ℕ) :
    (∫ x in tajimaFourSector s, markedKingmanTajimaNumerator 4 x ∂markedKingmanLaw 4 1) =
      tajimaFourCenteredCoeff s := by
  have hi := integrable_markedKingmanTajimaNumerator (by decide : 2 ≤ 4) 1
  have ha := summable_norm_countSector_integral measurable_tajimaFourCount hi
  have hb : Summable fun k => ‖(tajimaFourCenteredCoeff k : ℝ)‖ := by
    have hs := (centered_series (z := 1) (by simp)).summable
    simpa using hs.norm
  have hcoef := coeff_eq_of_positive_series_eq ha hb fun z hz => by
    have hz' : z ∈ Set.Icc 0 1 := ⟨hz.1.le, hz.2.le⟩
    rw [(hasSum_countSector_integral_pow measurable_tajimaFourCount hi hz').tsum_eq,
      (centered_series hz').tsum_eq]
    unfold tajimaFourCount
    rw [markedKingman_four_unit_numerator_generating_function hz,
      tajimaFour_epoch_centered_partial_fractions z hz.2.le]
  exact congrFun hcoef s

end Rhone.Statistics
