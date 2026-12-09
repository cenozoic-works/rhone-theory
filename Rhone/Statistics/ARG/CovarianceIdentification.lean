/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as stated in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.FullARGTwoSampleCovariance

/-!
# Identification from two-locus ARG pair-time covariance

Source: griffiths1981, sec. 6, p. 178; mcvean2002, eq. (9)–(12), pp. 988–989. -/

@[expose] public section

namespace Rhone.Statistics.ARGCovarianceIdentification
open Coalescent Coalescent.IntervalProcess ProbabilityTheory MeasureTheory

noncomputable def linkage (ρ : ℝ) : ℝ := (ρ + 18) / (ρ ^ 2 + 13 * ρ + 18)

theorem linkage_lt {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : linkage b < linkage a := by
  have hb : 0 ≤ b := ha.trans hab.le
  have hda : 0 < a ^ 2 + 13 * a + 18 := by positivity
  have hdb : 0 < b ^ 2 + 13 * b + 18 := by positivity
  unfold linkage
  apply (div_lt_div_iff₀ hdb hda).mpr
  have h : 0 < (b-a) * (a*b + 18*a + 18*b + 216) :=
    mul_pos (sub_pos.mpr hab) (by positivity)
  nlinarith only [h]

theorem linkage_eq_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : linkage a = linkage b ↔ a = b := by
  constructor
  · intro h
    by_contra! hn
    rcases lt_or_gt_of_ne hn with hab | hba
    · exact (linkage_lt ha hab).ne h.symm
    · exact (linkage_lt hb hba).ne h
  · intro h
    rw [h]

abbrev duration (x : GenomicProbe) (G : Genealogy 2) : ℝ := (G x 0 1).toReal

noncomputable def physicalMean (scale R : ℝ) (x : GenomicProbe) : ℝ :=
  ∫ G, scale * duration x G ∂fullARGGenealogyLaw 2 R

noncomputable def physicalCov (scale R : ℝ) (x y : GenomicProbe) : ℝ :=
  cov[fun G : Genealogy 2 => scale * duration x G,
      fun G : Genealogy 2 => scale * duration y G; fullARGGenealogyLaw 2 R]

theorem physicalMean_eq (scale R : ℝ) (hR : 0 ≤ R) (x : GenomicProbe) :
    physicalMean scale R x = scale := by
  rw [physicalMean, integral_const_mul, fullARG_two_sample_pairTime_integral R hR x, mul_one]

theorem physicalCov_eq (scale R : ℝ) (hR : 0 ≤ R) (x y : GenomicProbe) (hxy : x.val < y.val) :
    physicalCov scale R x y = scale ^ 2 * linkage (R * ((y.val : ℝ) - (x.val : ℝ))) := by
  rw [physicalCov, covariance_const_mul_left, covariance_const_mul_right,
    fullARG_two_sample_pairTime_covariance R hR x y hxy, linkage]
  ring

theorem normalized_cov_eq_iff {scale scale' R R' : ℝ} (hs : 0 < scale) (hs' : 0 < scale')
    (hR : 0 ≤ R) (hR' : 0 ≤ R') (x y : GenomicProbe) (hxy : x.val < y.val) :
    physicalCov scale R x y / physicalMean scale R x ^ 2 =
      physicalCov scale' R' x y / physicalMean scale' R' x ^ 2 ↔ R = R' := by
  have hgap : 0 < (y.val : ℝ) - (x.val : ℝ) := by
    apply sub_pos.mpr
    exact_mod_cast hxy
  rw [physicalCov_eq scale R hR x y hxy, physicalCov_eq scale' R' hR' x y hxy,
    physicalMean_eq scale R hR x, physicalMean_eq scale' R' hR' x,
    mul_comm (scale ^ 2), mul_comm (scale' ^ 2), mul_div_cancel_right₀ _ (by positivity),
    mul_div_cancel_right₀ _ (by positivity)]
  rw [linkage_eq_iff (mul_nonneg hR hgap.le) (mul_nonneg hR' hgap.le)]
  exact mul_left_inj' hgap.ne'

theorem mean_and_cov_eq_iff {scale scale' R R' : ℝ} (hs : 0 < scale) (hs' : 0 < scale')
    (hR : 0 ≤ R) (hR' : 0 ≤ R') (x y : GenomicProbe) (hxy : x.val < y.val) :
    (physicalMean scale R x = physicalMean scale' R' x ∧ physicalCov scale R x y =
      physicalCov scale' R' x y) ↔ scale = scale' ∧ R = R' := by
  constructor
  · rintro ⟨hm,hc⟩
    exact ⟨by simpa only [physicalMean_eq _ _ hR x, physicalMean_eq _ _ hR' x] using hm,
      (normalized_cov_eq_iff hs hs' hR hR' x y hxy).mp (by rw [hm,hc])⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨rfl,rfl⟩

def leftProbe : GenomicProbe := ⟨0, by norm_num⟩
def rightProbe : GenomicProbe := ⟨1 / 2, by norm_num⟩

theorem positive_covariance_confounding :
    physicalCov 1 2 leftProbe rightProbe =
      physicalCov (Real.sqrt (57/40)) 4 leftProbe rightProbe ∧
    0 < Real.sqrt (57/40) ∧ (2 : ℝ) ≠ 4 := by
  refine ⟨?_, Real.sqrt_pos.2 (by norm_num), by norm_num⟩
  rw [physicalCov_eq _ _ (by norm_num) _ _ (by norm_num [leftProbe,rightProbe]),
    physicalCov_eq _ _ (by norm_num) _ _ (by norm_num [leftProbe,rightProbe]),
    Real.sq_sqrt (by norm_num : 0 ≤ (57/40 : ℝ))]
  norm_num [leftProbe, rightProbe, linkage]

end Rhone.Statistics.ARGCovarianceIdentification
