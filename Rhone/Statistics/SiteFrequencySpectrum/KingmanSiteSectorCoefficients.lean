/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.SiteFrequencySpectrum.KingmanEpochRewardLaplace
public import Rhone.Statistics.TajimaD.KingmanTajimaTail
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Algebra.BigOperators.Intervals

/-! # Exact site-sector coefficients for the marked Kingman law -/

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

noncomputable section

/-- Exact count coefficients obtained by convolving the independent Kingman epoch factors.
Here m is the number of epochs and n = m+1 tips. -/
def kingmanSegregatingCoeff (θ : ℝ) : ℕ → ℕ → ℝ
  | 0, s => if s = 0 then 1 else 0
  | m + 1, s => ∑ h ∈ range (s + 1),
      (((m + 1 : ℕ) : ℝ) / (((m + 1 : ℕ) : ℝ) + θ) *
        (θ / (((m + 1 : ℕ) : ℝ) + θ)) ^ h) * kingmanSegregatingCoeff θ m (s - h)

private theorem geometric_ratio {θ : ℝ} (hθ : 0 ≤ θ) {j : ℕ} (hj : 0 < j) :
    0 ≤ θ / ((j : ℝ) + θ) ∧ θ / ((j : ℝ) + θ) < 1 := by
  have hjR : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  exact ⟨div_nonneg hθ (by positivity), (div_lt_one (by positivity)).mpr (by linarith)⟩

private theorem epoch_count_series {θ : ℝ} (hθ : 0 ≤ θ) {j : ℕ} (hj : 0 < j) {z : ℝ}
    (hz : z ∈ Set.Icc 0 1) :
    HasSum (fun s => ((j : ℝ) / ((j : ℝ) + θ) * (θ / ((j : ℝ) + θ)) ^ s) * z ^ s)
      ((j : ℝ) / ((j : ℝ) + θ * (1-z))) := by
  have hg := geometric_ratio hθ hj
  have hjR : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hr : ‖(θ / ((j : ℝ) + θ)) * z‖ < 1 := by
    rw [Real.norm_of_nonneg (mul_nonneg hg.1 hz.1)]
    exact (mul_le_of_le_one_right hg.1 hz.2).trans_lt hg.2
  have hs := (hasSum_geometric_of_norm_lt_one hr).mul_left ((j : ℝ) / ((j : ℝ) + θ))
  convert hs using 1
  · funext s
    rw [mul_pow]
    ring
  · have ha : (0 : ℝ) < (j : ℝ) + θ := by positivity
    have hb : (0 : ℝ) < (j : ℝ) + θ * (1-z) :=
      add_pos_of_pos_of_nonneg hjR (mul_nonneg hθ (sub_nonneg.mpr hz.2))
    have he : 1 - θ / ((j : ℝ) + θ) * z =
        ((j : ℝ) + θ * (1-z)) / ((j : ℝ) + θ) := by
      field_simp [ha.ne']
      ring
    rw [he, inv_div]
    field_simp [ha.ne', hb.ne']

private theorem hasSum_convolution {a b : ℕ → ℝ} {A B z : ℝ}
    (ha : HasSum (fun s => a s * z ^ s) A) (hb : HasSum (fun s => b s * z ^ s) B) :
    HasSum (fun s => (∑ h ∈ range (s + 1), a h * b (s - h)) * z ^ s) (A * B) := by
  have h := hasSum_sum_range_mul_of_summable_norm ha.summable.norm hb.summable.norm
  rw [ha.tsum_eq, hb.tsum_eq] at h
  convert h using 1
  funext s
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ s := by simpa using hj
  have he : j + (s - j) = s := Nat.add_sub_of_le hj'
  calc
    _ = a j * b (s - j) * z ^ (j + (s - j)) := by rw [he]
    _ = _ := by rw [pow_add]; ring

/-- The exact count coefficients sum to the product of the epoch geometric PGFs. -/
theorem kingmanSegregatingCoeff_series (m : ℕ) {θ z : ℝ} (hθ : 0 ≤ θ) (hz : z ∈ Set.Icc 0 1) :
    HasSum (fun s => kingmanSegregatingCoeff θ m s * z ^ s)
      (∏ j ∈ Icc 1 m, (j : ℝ) / ((j : ℝ) + θ * (1-z))) := by
  induction m with
  | zero =>
    simpa +contextual [kingmanSegregatingCoeff, ite_mul] using
      (hasSum_ite_eq (0 : ℕ) (1 : ℝ))
  | succ m ih =>
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1)]
    rw [mul_comm (∏ j ∈ Icc 1 m, (j : ℝ) / ((j : ℝ) + θ * (1-z)))]
    exact hasSum_convolution (epoch_count_series hθ (Nat.succ_pos m) hz) ih

private abbrev Marked (n : ℕ) := KingmanMutationHistory n × (KingmanMutationBranch n → ℕ)
private def siteCount {n : ℕ} (x : Marked n) : ℕ := ∑ b, x.2 b

private theorem measurable_siteCount (n : ℕ) : Measurable (siteCount (n := n)) := by
  unfold siteCount
  fun_prop

/-- The finite convolution gives the probability of every actual marked site sector. -/
theorem markedKingman_site_sector_coeff (n : ℕ) (θ : ℝ≥0) (s : ℕ) :
    (markedKingmanLaw n θ).real {x | ∑ b, x.2 b = s} =
      kingmanSegregatingCoeff θ (n - 1) s := by
  have hi : Integrable (fun _ : Marked n => (1 : ℝ)) (markedKingmanLaw n θ) :=
    integrable_const _
  have ha := summable_norm_countSector_integral (measurable_siteCount n) hi
  have hb : Summable fun k => ‖kingmanSegregatingCoeff θ (n - 1) k‖ := by
    simpa using (kingmanSegregatingCoeff_series (n - 1) θ.2 (z := 1) (by simp)).summable.norm
  have hcoef := coeff_eq_of_positive_series_eq ha hb fun z hz => by
    have hz' : z ∈ Set.Icc 0 1 := ⟨hz.1.le, hz.2.le⟩
    rw [(hasSum_countSector_integral_pow (measurable_siteCount n) hi hz').tsum_eq]
    refine Eq.trans ?_ (kingmanSegregatingCoeff_series (n - 1)
      (θ := (θ : ℝ)) θ.2 hz').tsum_eq.symm
    simp only [one_mul, siteCount]
    exact markedKingmanSegregating_pgf n θ hz'.1 hz'.2
  have h := congrFun hcoef s
  simpa [countSector, siteCount, setIntegral_const] using h

/-- The coefficient for selecting an additional mark in one of the active epochs. -/
def kingmanTajimaMarkCoeff (n : ℕ) (θ : ℝ) (s : ℕ) : ℝ :=
  ∑ i : Fin (n - 1), kingmanEpochTajimaSiteContrast n (n - i.val) *
    (if s = 0 then 0 else (θ / (((n - 1 - i.val : ℕ) : ℝ) + θ)) ^ s)

/-- The signed numerator coefficient is the convolution of the mark and count coefficients. -/
def kingmanTajimaCenteredCoeff (n : ℕ) (θ : ℝ) (s : ℕ) : ℝ :=
  ∑ h ∈ range (s + 1), kingmanTajimaMarkCoeff n θ h * kingmanSegregatingCoeff θ (n - 1) (s - h)

private theorem selected_epoch_series {θ : ℝ} (hθ : 0 ≤ θ) {j : ℕ} (hj : 0 < j) {z : ℝ}
    (hz : z ∈ Set.Icc 0 1) :
    HasSum (fun s => (if s = 0 then 0 else (θ / ((j : ℝ) + θ)) ^ s) * z ^ s)
      (z * θ / ((j : ℝ) + θ * (1-z))) := by
  have hg := geometric_ratio hθ hj
  have hjR : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hq : (θ / ((j : ℝ) + θ)) * z < 1 :=
    (mul_le_of_le_one_right hg.1 hz.2).trans_lt hg.2
  have hr : ‖(θ / ((j : ℝ) + θ)) * z‖ < 1 := by
    rwa [Real.norm_of_nonneg (mul_nonneg hg.1 hz.1)]
  have hs := (hasSum_geometric_of_norm_lt_one hr).sub (hasSum_ite_eq (0 : ℕ) (1 : ℝ))
  convert hs using 1
  · funext s
    by_cases hs : s = 0
    · simp [hs]
    · simp [hs, mul_pow]
  · have ha : (0 : ℝ) < (j : ℝ) + θ := by positivity
    have hb : (0 : ℝ) < (j : ℝ) + θ * (1-z) :=
      add_pos_of_pos_of_nonneg hjR (mul_nonneg hθ (sub_nonneg.mpr hz.2))
    have he : 1 - θ / ((j : ℝ) + θ) * z =
        ((j : ℝ) + θ * (1-z)) / ((j : ℝ) + θ) := by
      field_simp [ha.ne']
      ring
    rw [he, inv_div]
    field_simp [hb.ne']
    ring

private theorem mark_series (n : ℕ) {θ z : ℝ} (hθ : 0 ≤ θ) (hz : z ∈ Set.Icc 0 1) :
    HasSum (fun s => kingmanTajimaMarkCoeff n θ s * z ^ s)
      (z * ∑ i : Fin (n - 1), θ * kingmanEpochTajimaSiteContrast n (n - i.val) /
        (((n - 1 - i.val : ℕ) : ℝ) + θ * (1-z))) := by
  have h (i : Fin (n - 1)) (_hi : i ∈ Finset.univ) := by
    have hit := i.isLt
    exact (selected_epoch_series hθ (by omega : 0 < n - 1 - i.val) (z := z) hz).mul_left
      (kingmanEpochTajimaSiteContrast n (n - i.val))
  convert (hasSum_sum (s := Finset.univ) h) using 1
  · funext s
    simp only [kingmanTajimaMarkCoeff, Finset.sum_mul, mul_assoc]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

private theorem epochIndex_cast {n : ℕ} (i : Fin (n - 1)) :
    ((n - 1 - i.val : ℕ) : ℝ) = (n : ℝ) - 1 - (i : ℕ) := by
  have hi := i.isLt
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  norm_num

private theorem epochProduct_eq (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∏ i : Fin (n - 1), (1 : ℝ) / (1 + t / ((n : ℝ) - 1 - (i : ℕ)))) =
      ∏ j ∈ Icc 1 (n - 1), (j : ℝ) / ((j : ℝ) + t) := by
  refine Finset.prod_bij (fun i _ => n - 1 - i.val) ?_ ?_ ?_ ?_
  · intro i _
    have hi := i.isLt
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  · intro i _ j _ he
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    omega
  · intro j hj
    obtain ⟨hj0, hjn⟩ := mem_Icc.mp hj
    exact ⟨⟨n - 1 - j, by omega⟩, mem_univ _, by simp; omega⟩
  · intro i _
    have hi := i.isLt
    have hp : (0 : ℝ) < ((n - 1 - i.val : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < n - 1 - i.val)
    rw [← epochIndex_cast i]
    have hsum := add_pos_of_pos_of_nonneg hp ht
    have hone := add_pos_of_pos_of_nonneg (show (0 : ℝ) < 1 by norm_num) (div_nonneg ht hp.le)
    field_simp [hp.ne', hsum.ne', hone.ne']

private theorem centered_series (n : ℕ) {θ z : ℝ} (hθ : 0 ≤ θ) (hz : z ∈ Set.Icc 0 1) :
    HasSum (fun s => kingmanTajimaCenteredCoeff n θ s * z ^ s)
      ((∏ j ∈ Icc 1 (n - 1), (j : ℝ) / ((j : ℝ) + θ * (1-z))) *
        (z * ∑ i : Fin (n - 1), θ * kingmanEpochTajimaSiteContrast n (n - i.val) /
          (((n - 1 - i.val : ℕ) : ℝ) + θ * (1-z)))) := by
  rw [mul_comm (∏ j ∈ Icc 1 (n - 1), (j : ℝ) / ((j : ℝ) + θ * (1-z)))]
  exact hasSum_convolution (mark_series n hθ hz) (kingmanSegregatingCoeff_series (n - 1) hθ hz)

/-- The explicit signed coefficients are the centered integrals of the actual site sectors. -/
theorem markedKingman_centered_sector_coeff {n : ℕ} (hn : 2 ≤ n) (θ : ℝ≥0) (s : ℕ) :
    (∫ x in {x | ∑ b, x.2 b = s}, markedKingmanTajimaNumerator n x ∂markedKingmanLaw n θ) =
      kingmanTajimaCenteredCoeff n θ s := by
  have hi := integrable_markedKingmanTajimaNumerator hn θ
  have ha := summable_norm_countSector_integral (measurable_siteCount n) hi
  have hb : Summable fun k => ‖kingmanTajimaCenteredCoeff n θ k‖ := by
    simpa using (centered_series n θ.2 (z := 1) (by simp)).summable.norm
  have hcoef := coeff_eq_of_positive_series_eq ha hb fun z hz => by
    have hz' : z ∈ Set.Icc (0 : ℝ) 1 := ⟨hz.1.le, hz.2.le⟩
    rw [(hasSum_countSector_integral_pow (measurable_siteCount n) hi hz').tsum_eq]
    refine Eq.trans ?_ (centered_series n (θ := (θ : ℝ)) θ.2 hz').tsum_eq.symm
    simp only [siteCount]
    rw [markedKingman_tajima_centered_pgf hn θ hz]
    refine congrArg₂ (· * ·) (epochProduct_eq n (t := (θ : ℝ) * (1-z))
      (mul_nonneg θ.2 (sub_nonneg.mpr hz.2.le))) ?_
    simp_rw [epochIndex_cast]
  exact congrFun hcoef s

private theorem siteCount_cast {n : ℕ} (x : Marked n) :
    (siteCount x : ℝ) = markedKingmanSegregating n x := by
  simp only [siteCount, markedKingmanSegregating, Nat.cast_sum]

private theorem standardized_sector {n : ℕ} (hn : 2 ≤ n) (θ : ℝ≥0) (s : ℕ) :
    (∫ x in countSector siteCount s, markedKingmanTajimaD n x ∂markedKingmanLaw n θ) =
      kingmanTajimaCenteredCoeff n θ s / Real.sqrt (tajimaVarianceEstimate n s) := by
  have h (x : Marked n) (hx : x ∈ countSector siteCount s) :
      markedKingmanTajimaD n x =
        markedKingmanTajimaNumerator n x / Real.sqrt (tajimaVarianceEstimate n s) := by
    have hs : markedKingmanSegregating n x = (s : ℝ) := by
      rw [← siteCount_cast, show siteCount x = s from hx]
    rw [markedKingmanTajimaD_eq, markedKingmanTajimaVarianceEstimate_eq, hs]
  rw [setIntegral_congr_fun (measurableSet_countSector (measurable_siteCount n) s) h,
    integral_div]
  exact congrArg (fun c : ℝ => c / Real.sqrt (tajimaVarianceEstimate n s))
    (markedKingman_centered_sector_coeff hn θ s)

/-- Exact standardized Tajima expectation as a series of explicit finite convolutions. -/
theorem markedKingman_tajimaD_exact_coefficient_series {n : ℕ} (hn : 4 ≤ n) (θ : ℝ≥0) :
    HasSum (fun s => kingmanTajimaCenteredCoeff n θ s / Real.sqrt (tajimaVarianceEstimate n s))
      (∫ x, markedKingmanTajimaD n x ∂markedKingmanLaw n θ) := by
  have hs := hasSum_integral_iUnion (measurableSet_countSector (measurable_siteCount n))
    (countSector_disjoint siteCount) (integrable_markedKingmanTajimaD hn θ).integrableOn
  rw [iUnion_countSector, Measure.restrict_univ] at hs
  simpa only [standardized_sector (show 2 ≤ n by omega) θ] using hs

private theorem retained_sectors {n : ℕ} (M : ℕ) :
    (⋃ s ∈ range (M + 1), countSector (siteCount (n := n)) s) =
      {x | markedKingmanSegregating n x ≤ (M : ℝ)} := by
  ext x
  simp only [mem_iUnion, Finset.mem_range, countSector, mem_ofPred_eq]
  rw [← siteCount_cast]
  constructor
  · rintro ⟨s, hs, he⟩
    change siteCount x = s at he
    rw [he]
    exact_mod_cast (Nat.le_of_lt_succ hs)
  · intro hx
    have h : siteCount x ≤ M := by exact_mod_cast hx
    exact ⟨siteCount x, Nat.lt_succ_of_le h, rfl⟩

private theorem integral_retained {n : ℕ} (θ : ℝ≥0) (M : ℕ) {f : Marked n → ℝ}
    (hf : Integrable f (markedKingmanLaw n θ)) :
    (∫ x in {x | markedKingmanSegregating n x ≤ (M : ℝ)}, f x ∂markedKingmanLaw n θ) =
      ∑ s ∈ range (M + 1), ∫ x in countSector siteCount s, f x ∂markedKingmanLaw n θ := by
  rw [← retained_sectors]
  exact integral_biUnion_finset _ (fun s _ => measurableSet_countSector (measurable_siteCount n) s)
    (fun i _ j _ hij => countSector_disjoint siteCount hij) (fun _ _ => hf.integrableOn)

private theorem retained_first_moment (n : ℕ) (θ : ℝ≥0) (M : ℕ) :
    (∫ x in {x | markedKingmanSegregating n x ≤ (M : ℝ)}, markedKingmanSegregating n x
      ∂markedKingmanLaw n θ) =
      ∑ s ∈ range (M + 1), (s : ℝ) * kingmanSegregatingCoeff θ (n - 1) s := by
  rw [integral_retained θ M (integrable_markedKingmanSegregating n θ)]
  apply sum_congr rfl
  intro s _
  have h (x : Marked n) (hx : x ∈ countSector siteCount s) :
      markedKingmanSegregating n x = (s : ℝ) := by
    rw [← siteCount_cast, show siteCount x = s from hx]
  rw [setIntegral_congr_fun (measurableSet_countSector (measurable_siteCount n) s) h,
    setIntegral_const, smul_eq_mul, mul_comm]
  exact congrArg (fun p : ℝ => s * p) (markedKingman_site_sector_coeff n θ s)

/-- The exact remaining first moment bounds the error of the explicit finite mean sum. -/
theorem markedKingman_tajimaD_exact_coefficient_error {n : ℕ} (hn : 4 ≤ n) (θ : ℝ≥0) (M : ℕ) :
    ‖(∫ x, markedKingmanTajimaD n x ∂markedKingmanLaw n θ) -
      ∑ s ∈ range (M + 1), kingmanTajimaCenteredCoeff n θ s /
        Real.sqrt (tajimaVarianceEstimate n s)‖ ≤
      kingmanTajimaTailConstant n * ((θ : ℝ) * (tajimaA1 n : ℝ) -
        ∑ s ∈ range (M + 1), (s : ℝ) * kingmanSegregatingCoeff θ (n - 1) s) := by
  have hn₂ : 2 ≤ n := by omega
  have h := markedKingmanTajimaD_truncation_error hn θ M
  rw [integral_retained θ M (integrable_markedKingmanTajimaD hn θ),
    markedKingmanSegregating_tail_first_moment hn₂ θ M, retained_first_moment] at h
  simpa only [standardized_sector hn₂ θ] using h

end

end Rhone.Statistics
