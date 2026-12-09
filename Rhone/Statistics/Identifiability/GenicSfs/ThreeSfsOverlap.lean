/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.Identifiability.GenicSfs.SfsSeparator
public import Rhone.Statistics.Identifiability.ThreeSpectrumOverlap

/-! # Exact three-sample spectrum overlap between genic selection and neutrality -/

@[expose] public section

namespace Rhone.Statistics.Identifiability

open Finset MeasureTheory
open scoped Interval

private noncomputable def genicTilt (a y : ℝ) : ℝ :=
  if a = 0 then y else (1 - Real.exp (-a * y)) / (1 - Real.exp (-a))

private theorem continuous_genicTilt (a : ℝ) : Continuous (genicTilt a) := by
  change Continuous (fun y => genicTilt a y)
  by_cases ha : a = 0
  · simp only [genicTilt, ite_eq_left ha]
    fun_prop
  · simp only [genicTilt, ite_eq_right ha]
    fun_prop

private theorem genicTilt_zero (a : ℝ) : genicTilt a 0 = 0 := by
  by_cases ha : a = 0 <;> simp [genicTilt, ha]

private theorem strictMono_genicTilt (a : ℝ) : StrictMono (genicTilt a) := by
  intro y z hyz
  rcases lt_trichotomy a 0 with hneg | hzero | hpos
  · simp only [genicTilt, ite_eq_right hneg.ne]
    have hd := Real.exp_lt_exp.mpr (neg_pos.mpr hneg : 0 < -a)
    rw [Real.exp_zero] at hd
    apply (div_lt_div_right_of_neg (sub_neg.mpr hd)).mpr
    exact sub_lt_sub_left (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hyz (neg_pos.mpr hneg))) _
  · simpa [genicTilt, hzero] using hyz
  · simp only [genicTilt, ite_eq_right hpos.ne']
    apply div_lt_div_of_pos_right _ (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hpos)))
    exact sub_lt_sub_left (Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hyz (neg_neg_of_pos hpos))) _

private theorem genicPrfBin_three_one (a : ℝ) :
    genicPrfBin a 3 1 = 3 * ∫ x in (0 : ℝ)..1, (1 - x) * genicTilt a (1 - x) := by
  norm_num [genicPrfBin, genicTilt, Nat.choose]

private theorem genicPrfBin_three_two (a : ℝ) :
    genicPrfBin a 3 2 = 3 * ∫ x in (0 : ℝ)..1, x * genicTilt a (1 - x) := by
  norm_num [genicPrfBin, genicTilt, Nat.choose]

/-- Source: sawyer_hartl1992, eq. (11)–(12). -/
theorem genicPrf_three_bin_two_pos (a : ℝ) : 0 < genicPrfBin a 3 2 := by
  rw [genicPrfBin_three_two]
  apply mul_pos (by norm_num)
  have hc : Continuous (fun x : ℝ => x * genicTilt a (1 - x)) :=
    continuous_id.mul ((continuous_genicTilt a).comp (continuous_const.sub continuous_id))
  apply intervalIntegral.integral_pos (by norm_num) hc.continuousOn
  · intro x hx
    apply mul_nonneg hx.1.le
    calc
      0 = genicTilt a 0 := (genicTilt_zero a).symm
      _ ≤ genicTilt a (1 - x) := (strictMono_genicTilt a).monotone (sub_nonneg.mpr hx.2)
  · refine ⟨1 / 2, by constructor <;> norm_num, mul_pos (by norm_num) ?_⟩
    rw [← genicTilt_zero a]
    exact strictMono_genicTilt a (by norm_num)

/-- Source: sawyer_hartl1992, eq. (11)–(12). -/
theorem genicPrf_three_bin_two_lt_one (a : ℝ) : genicPrfBin a 3 2 < genicPrfBin a 3 1 := by
  let f : ℝ → ℝ := fun x => (1 - 2 * x) * genicTilt a (1 - x)
  let g : ℝ → ℝ := fun x => (1 - 2 * x) * (genicTilt a (1 - x) - genicTilt a x)
  have hcomp : Continuous (fun x : ℝ => genicTilt a (1 - x)) :=
    (continuous_genicTilt a).comp (continuous_const.sub continuous_id)
  have hf : Continuous f :=
    (continuous_const.sub (continuous_const.mul continuous_id)).mul hcomp
  have hg : Continuous g :=
    (continuous_const.sub (continuous_const.mul continuous_id)).mul
      (hcomp.sub (continuous_genicTilt a))
  have hgpos : 0 < ∫ x in (0 : ℝ)..1, g x := by
    apply intervalIntegral.integral_pos (by norm_num) hg.continuousOn
    · intro x _
      change 0 ≤ (1 - 2 * x) * (genicTilt a (1 - x) - genicTilt a x)
      rcases le_or_gt x (1 / 2) with hx | hx
      · exact mul_nonneg (by linarith)
          (sub_nonneg.mpr ((strictMono_genicTilt a).monotone (by linarith)))
      · exact mul_nonneg_of_nonpos_of_nonpos (by linarith)
          (sub_nonpos.mpr ((strictMono_genicTilt a).monotone (by linarith)))
    · refine ⟨0, by constructor <;> norm_num, ?_⟩
      change 0 < (1 - 2 * 0) * (genicTilt a (1 - 0) - genicTilt a 0)
      exact mul_pos (by norm_num) (sub_pos.mpr (strictMono_genicTilt a (by norm_num)))
  have hreflect :
      (∫ x in (0 : ℝ)..1, f (1 - x)) = ∫ x in (0 : ℝ)..1, f x := by
    rw [intervalIntegral.integral_comp_sub_left]
    norm_num
  have hsymm : (fun x => f x + f (1 - x)) = g := by
    funext x
    simp only [f, g, sub_sub_cancel]
    ring
  have hgval : (∫ x in (0 : ℝ)..1, g x) = 2 * ∫ x in (0 : ℝ)..1, f x := by
    have hc : Continuous (fun x : ℝ => f (1 - x)) :=
      hf.comp (continuous_const.sub continuous_id)
    rw [← hsymm, intervalIntegral.integral_add (hf.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _), hreflect, two_mul]
  rw [hgval] at hgpos
  have hfpos := (mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < 2)).mp hgpos
  have hbin_diff : genicPrfBin a 3 1 - genicPrfBin a 3 2 =
      3 * ∫ x in (0 : ℝ)..1, f x := by
    have h1 : Continuous (fun x : ℝ => (1 - x) * genicTilt a (1 - x)) :=
      (continuous_const.sub continuous_id).mul hcomp
    have h2 : Continuous (fun x : ℝ => x * genicTilt a (1 - x)) := continuous_id.mul hcomp
    rw [genicPrfBin_three_one, genicPrfBin_three_two, ← mul_sub,
      ← intervalIntegral.integral_sub (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _)]
    congr 1
    apply intervalIntegral.integral_congr
    intro x _
    dsimp [f]
    ring
  exact sub_pos.mp (hbin_diff ▸ mul_pos (by norm_num) hfpos)

/-- Source: sawyer_hartl1992, eq. (11)–(12). -/
theorem genicPrf_three_has_positive_twoEpoch_match (a : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    ∃ u v τ : ℝ, 0 < u ∧ 0 < v ∧ 0 < τ ∧
      (∀ t, 0 < twoEpochSize u v τ t) ∧
      panThreeSpectrum (twoEpochSize u v τ) panThreeSingletonReward = θ * genicPrfBin a 3 1 ∧
      panThreeSpectrum (twoEpochSize u v τ) panThreeDoubletonReward = θ * genicPrfBin a 3 2 :=
  every_three_spectrum_has_positive_twoEpoch_match
    (mul_pos hθ (genicPrf_three_bin_two_pos a))
    (mul_lt_mul_of_pos_left (genicPrf_three_bin_two_lt_one a) hθ)

/-- Source: sawyer_hartl1992, eq. (11)–(12). -/
theorem genicPrf_three_finite_mixture_has_positive_twoEpoch_match
    {ι : Type*} [Fintype ι] (a w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hpos : ∃ i, 0 < w i) :
    ∃ u v τ : ℝ, 0 < u ∧ 0 < v ∧ 0 < τ ∧
      (∀ t, 0 < twoEpochSize u v τ t) ∧
      panThreeSpectrum (twoEpochSize u v τ) panThreeSingletonReward =
        ∑ i, w i * genicPrfBin (a i) 3 1 ∧
      panThreeSpectrum (twoEpochSize u v τ) panThreeDoubletonReward =
        ∑ i, w i * genicPrfBin (a i) 3 2 := by
  obtain ⟨j, hj⟩ := hpos
  apply every_three_spectrum_has_positive_twoEpoch_match
  · exact sum_pos' (fun i _ => mul_nonneg (hw i) (genicPrf_three_bin_two_pos (a i)).le)
      ⟨j, mem_univ _, mul_pos hj (genicPrf_three_bin_two_pos (a j))⟩
  · exact sum_lt_sum
      (fun i _ => mul_le_mul_of_nonneg_left (genicPrf_three_bin_two_lt_one (a i)).le (hw i))
      ⟨j, mem_univ _, mul_lt_mul_of_pos_left (genicPrf_three_bin_two_lt_one (a j)) hj⟩

end Rhone.Statistics.Identifiability
