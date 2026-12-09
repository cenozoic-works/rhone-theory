/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Rhone.Statistics.Identifiability.GenicSfs.SfsProjectionSeparator

/-! # A five-sample expected-spectrum separator beyond four-sample projection -/

@[expose] public section
namespace Rhone.Statistics.Identifiability

open Coalescent Finset MeasureTheory
open scoped Interval NNReal

/-- Source: wakeley2009, sec. 3.2. -/
theorem variableSizeMarkedLaw_five_bin_formulas {ν : ℝ → ℝ} (hν : IsSizeFunction ν)
    (hI : IntegrableOn (fun t => Real.exp (-cumIntensity ν t)) (Set.Ioi 0)) (θ : ℝ≥0) :
    let A := clockLaplace ν 1
    let B := clockLaplace ν 3
    let C := clockLaplace ν 6
    let D := clockLaplace ν 10
    (∫ x, markedKingmanSfs 5 1 x ∂variableSizeMarkedLaw 5 ν θ) =
        (θ : ℝ) * (A / 2 + 15 / 14 * B + 3 / 4 * C + 5 / 28 * D) ∧
    (∫ x, markedKingmanSfs 5 2 x ∂variableSizeMarkedLaw 5 ν θ) =
        (θ : ℝ) * (A / 2 + 5 / 14 * B - C / 2 - 5 / 14 * D) ∧
    (∫ x, markedKingmanSfs 5 3 x ∂variableSizeMarkedLaw 5 ν θ) =
        (θ : ℝ) * (A / 2 - 5 / 14 * B - C / 2 + 5 / 14 * D) ∧
    (∫ x, markedKingmanSfs 5 4 x ∂variableSizeMarkedLaw 5 ν θ) =
        (θ : ℝ) * (A / 2 - 15 / 14 * B + 3 / 4 * C - 5 / 28 * D) := by
  have h₂ : Icc (2 : ℕ) 5 = {2, 3, 4, 5} := by decide
  have h₃ : Icc (3 : ℕ) 5 = {3, 4, 5} := by decide
  have h₄ : Icc (4 : ℕ) 5 = {4, 5} := by decide
  have h₅ : Icc (5 : ℕ) 5 = {5} := by decide
  dsimp
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    rw [variableSizeMarkedLaw_sfs_mean_clockLaplace hν hI (by decide) (by decide),
      h₂, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton,
      h₂, h₃, h₄, h₅] <;>
    norm_num [sum_insert, subtendProb, Nat.choose, lineageCoeff, coalRate, Nat.factorial] <;>
    ring

/-- Source: wakeley2009, sec. 3.2. -/
theorem variableSizeMarkedLaw_five_clock_coordinates {ν : ℝ → ℝ} (hν : IsSizeFunction ν)
    (hI : IntegrableOn (fun t => Real.exp (-cumIntensity ν t)) (Set.Ioi 0)) (θ : ℝ≥0) :
    let p (i : ℕ) := ∫ x, markedKingmanSfs 5 i x ∂variableSizeMarkedLaw 5 ν θ
    (θ : ℝ) * clockLaplace ν 1 = (2 * p 1 + 3 * p 2 + 3 * p 3 + 2 * p 4) / 5 ∧
    (θ : ℝ) * clockLaplace ν 3 = (2 * p 1 + p 2 - p 3 - 2 * p 4) / 5 ∧
    (θ : ℝ) * clockLaplace ν 6 = (2 * p 1 - 2 * p 2 - 2 * p 3 + 2 * p 4) / 5 ∧
    (θ : ℝ) * clockLaplace ν 10 = (2 * p 1 - 6 * p 2 + 6 * p 3 - 2 * p 4) / 5 := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := variableSizeMarkedLaw_five_bin_formulas hν hI θ
  dsimp at h₁ h₂ h₃ h₄ ⊢
  rw [h₁, h₂, h₃, h₄]
  exact ⟨by ring, by ring, by ring, by ring⟩

private theorem clockLaplace_five_strict_contrast {ν : ℝ → ℝ} (hν : IsSizeFunction ν)
    (hI : IntegrableOn (fun t => Real.exp (-cumIntensity ν t)) (Set.Ioi 0)) :
    0 < 4 * clockLaplace ν 3 - 7 * clockLaplace ν 6 + 3 * clockLaplace ν 10 := by
  let H (r t : ℝ) := Real.exp (-(r * cumIntensity ν t))
  let f (t : ℝ) := 4 * H 3 t - 7 * H 6 t + 3 * H 10 t
  have h₃ : IntegrableOn (fun t => 4 * H 3 t) (Set.Ioi 0) :=
    (integrableOn_exp_neg_mul_cumIntensity hν hI (by norm_num : (1 : ℝ) ≤ 3)).const_mul 4
  have h₆ : IntegrableOn (fun t => 7 * H 6 t) (Set.Ioi 0) :=
    (integrableOn_exp_neg_mul_cumIntensity hν hI (by norm_num : (1 : ℝ) ≤ 6)).const_mul 7
  have h₁₀ : IntegrableOn (fun t => 3 * H 10 t) (Set.Ioi 0) :=
    (integrableOn_exp_neg_mul_cumIntensity hν hI (by norm_num : (1 : ℝ) ≤ 10)).const_mul 3
  have hf : IntegrableOn f (Set.Ioi 0) := (h₃.sub h₆).add h₁₀
  have hfactor (t : ℝ) : f t =
      let z := H 1 t
      z ^ 3 * (1 - z) ^ 2 * (4 + 8 * z + 12 * z ^ 2 + 9 * z ^ 3 + 6 * z ^ 4 + 3 * z ^ 5) := by
    have hpow (n : ℕ) : H n t = H 1 t ^ n := by
      rw [← Real.exp_nat_mul]
      simp only [H, one_mul, mul_neg]
    unfold f
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, hpow 3,
      show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, hpow 6,
      show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, hpow 10]
    ring
  have hp (t : ℝ) (ht : 0 < t) : 0 < f t := by
    have hc : 0 < cumIntensity ν t := by
      have h := hν.strictMonoOn (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) ht.le ht
      rwa [cumIntensity_zero] at h
    have hz : 0 < H 1 t := Real.exp_pos _
    have hz' : H 1 t < 1 := Real.exp_lt_one_iff.mpr (by simpa [H] using hc)
    rw [hfactor]
    dsimp
    have : 0 < 1 - H 1 t := sub_pos.mpr hz'
    positivity
  have hpos : 0 < ∫ t in Set.Ioi 0, f t := by
    have hae : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] f := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact (hp t ht).le
    rw [setIntegral_pos_iff_support_of_nonneg_ae hae hf]
    have hs : Set.Ioo 0 1 ⊆ Function.support f ∩ Set.Ioi 0 := fun t ht =>
      ⟨ne_of_gt (hp t ht.1), ht.1⟩
    have hv : 0 < volume (Set.Ioo (0 : ℝ) 1) := by rw [Real.volume_Ioo]; norm_num
    exact hv.trans_le (measure_mono hs)
  have he : (∫ t in Set.Ioi 0, f t) =
      4 * clockLaplace ν 3 - 7 * clockLaplace ν 6 + 3 * clockLaplace ν 10 := by
    change (∫ t in Set.Ioi 0, ((fun t => 4 * H 3 t) - fun t => 7 * H 6 t) t +
      (fun t => 3 * H 10 t) t) = _
    rw [integral_add (h₃.sub h₆) h₁₀]
    change (∫ t in Set.Ioi 0, 4 * H 3 t - 7 * H 6 t) + (∫ t in Set.Ioi 0, 3 * H 10 t) = _
    rw [integral_sub h₃ h₆]
    simp only [integral_const_mul]
    rfl
  rwa [he] at hpos

/-- Source: wakeley2009, sec. 3.2. -/
theorem variableSizeMarkedLaw_five_bin_four_lt_three {ν : ℝ → ℝ} (hν : IsSizeFunction ν)
    (hI : IntegrableOn (fun t => Real.exp (-cumIntensity ν t)) (Set.Ioi 0))
    (θ : ℝ≥0) (hθ : 0 < θ) :
    (∫ x, markedKingmanSfs 5 4 x ∂variableSizeMarkedLaw 5 ν θ) <
      ∫ x, markedKingmanSfs 5 3 x ∂variableSizeMarkedLaw 5 ν θ := by
  obtain ⟨_, _, h₃, h₄⟩ := variableSizeMarkedLaw_five_bin_formulas hν hI θ
  rw [h₃, h₄]
  have hp : 0 < (θ : ℝ) := by exact_mod_cast hθ
  apply mul_lt_mul_of_pos_left _ hp
  linarith [clockLaplace_five_strict_contrast hν hI]

private theorem genic_five_six_contrast_integral :
    (∫ x in (0 : ℝ)..1, (15 * x ^ 3 - 10 * x ^ 2) * (1 - Real.exp (-6 * (1 - x)))) =
      (5 / 216) * (1 - 7 * Real.exp (-6)) := by
  let P (x : ℝ) := 15 * x ^ 3 - 10 * x ^ 2
  let E (x : ℝ) := Real.exp (-6 * (1 - x))
  let Q (x : ℝ) := 5 / 2 * x ^ 3 - 35 / 12 * x ^ 2 + 35 / 36 * x - 35 / 216
  let G (x : ℝ) := 15 / 4 * x ^ 4 - 10 / 3 * x ^ 3
  have hderiv (x : ℝ) : HasDerivAt (fun y => G y - Q y * E y) (P x * (1 - E x)) x := by
    have hi := hasDerivAt_id x
    have hG : HasDerivAt G (P x) x := by
      convert (((hi.pow 4).const_mul (15 / 4)).sub ((hi.pow 3).const_mul (10 / 3))) using 1
      · rfl
      · norm_num [P]
        ring
    have hQ : HasDerivAt Q (15 / 2 * x ^ 2 - 35 / 6 * x + 35 / 36) x := by
      convert (((((hi.pow 3).const_mul (5 / 2)).sub ((hi.pow 2).const_mul (35 / 12))).add
        (hi.const_mul (35 / 36))).sub_const (35 / 216)) using 1
      · funext y
        simp only [Q, Pi.sub_apply, Pi.add_apply, Pi.pow_apply, id]
      · norm_num
        ring
    have hE : HasDerivAt E (6 * E x) x := by
      convert ((hi.const_mul 6).sub_const 6).exp using 1
      · funext y
        simp only [E, id]
        congr 1
        ring
      · simp only [E, id, mul_one]
        rw [show 6 * x - 6 = -6 * (1 - x) by ring]
        ring
    convert hG.sub (hQ.mul hE) using 1
    unfold P Q
    ring
  change (∫ x in (0 : ℝ)..1, P x * (1 - E x)) = _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
    (by apply Continuous.intervalIntegrable; unfold P E; fun_prop)]
  norm_num [G, Q, E]
  ring

/-- Source: sawyer_hartl1992, eq. (11)–(12). -/
theorem genicPrf_five_six_contrast :
    (1 - Real.exp (-6)) * (genicPrfBin 6 5 4 - genicPrfBin 6 5 3) =
      (5 / 216) * (1 - 7 * Real.exp (-6)) := by
  let E (x : ℝ) := Real.exp (-6 * (1 - x))
  let d : ℝ := 1 - Real.exp (-6)
  have hd : d ≠ 0 := (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))).ne'
  have h₄ : d * genicPrfBin 6 5 4 = ∫ x in (0 : ℝ)..1, 5 * x ^ 3 * (1 - E x) := by
    unfold genicPrfBin
    norm_num only [Nat.choose, Nat.reduceSub, Nat.cast_ofNat, OfNat.ofNat_ne_zero,
      ite_false, pow_zero, mul_one]
    rw [← mul_assoc, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    change (d * 5) * (x ^ 3 * ((1 - E x) / d)) = _
    field_simp
  have h₃ : d * genicPrfBin 6 5 3 = ∫ x in (0 : ℝ)..1, 10 * x ^ 2 * (1 - x) * (1 - E x) := by
    unfold genicPrfBin
    norm_num only [Nat.choose, Nat.reduceSub, Nat.cast_ofNat, OfNat.ofNat_ne_zero,
      ite_false, pow_one]
    rw [← mul_assoc, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    change (d * 10) * (x ^ 2 * (1 - x) * ((1 - E x) / d)) = _
    field_simp
  change d * (genicPrfBin 6 5 4 - genicPrfBin 6 5 3) = _
  rw [mul_sub, h₄, h₃, ← intervalIntegral.integral_sub
    (by apply Continuous.intervalIntegrable; unfold E; fun_prop)
    (by apply Continuous.intervalIntegrable; unfold E; fun_prop),
    ← genic_five_six_contrast_integral]
  apply intervalIntegral.integral_congr
  intro x _
  unfold E
  ring

/-- Source: sawyer_hartl1992, eq. (11)–(12). -/
theorem genicPrf_five_six_bin_three_lt_four : genicPrfBin 6 5 3 < genicPrfBin 6 5 4 := by
  have hp : 0 < 1 - Real.exp (-6) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hex : (7 : ℝ) < Real.exp 6 := by
    have h := Real.add_one_lt_exp (x := 6) (by norm_num)
    norm_num at h
    exact h
  have hr : 0 < (5 / 216 : ℝ) * (1 - 7 * Real.exp (-6)) := by
    apply mul_pos (by norm_num)
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact sub_pos.mpr ((div_lt_one (Real.exp_pos _)).mpr hex)
  rw [← genicPrf_five_six_contrast] at hr
  exact sub_pos.mp ((mul_pos_iff_of_pos_left hp).mp hr)

/-- Source: kingman1982, Thm 3; sawyer_hartl1992, eq. (11)–(12). -/
theorem genicPrf_six_separates_from_neutral_of_five_le
    {n : ℕ} (hn : 5 ≤ n) {ν : ℝ → ℝ} (hν : IsSizeFunction ν)
    (hI : IntegrableOn (fun t => Real.exp (-cumIntensity ν t)) (Set.Ioi 0))
    {θ : ℝ≥0} (hθ : 0 < θ) {θs : ℝ} (hθs : 0 < θs) :
    ¬ (∀ i, 0 < i → i < n →
      (∫ x, markedKingmanSfs n i x ∂variableSizeMarkedLaw n ν θ) = θs * genicPrfBin 6 n i) := by
  intro hm
  have h₅ := variableSizeMarkedLaw_genicPrf_match_of_le hν hI hn θ θs 6 hm
  have h := variableSizeMarkedLaw_five_bin_four_lt_three hν hI θ hθ
  rw [h₅ 4 (by decide) (by decide), h₅ 3 (by decide) (by decide)] at h
  exact (not_lt_of_ge h.le) (mul_lt_mul_of_pos_left genicPrf_five_six_bin_three_lt_four hθs)

/-- Source: sawyer_hartl1992, eq. (11)–(12). -/
theorem genicPrf_six_four_matches_but_five_separates :
    (∃ (K : ℕ) (b a : ℕ → ℝ), IsEpochSchedule K b a ∧
      ∀ i, 0 < i → i < 4 →
        (∫ x, markedKingmanSfs 4 i x ∂variableSizeMarkedLaw 4 (piecewiseSize K b a) 1) =
          genicPrfBin 6 4 i) ∧
    ¬ (∃ (K : ℕ) (b a : ℕ → ℝ), IsEpochSchedule K b a ∧
      ∀ i, 0 < i → i < 5 →
        (∫ x, markedKingmanSfs 5 i x ∂variableSizeMarkedLaw 5 (piecewiseSize K b a) 1) =
          genicPrfBin 6 5 i) := by
  constructor
  · obtain ⟨c, hc, _, hcross⟩ := genicPrf_four_epoch_threshold
    obtain ⟨K, b, a, hs, h₁, h₂, h₃⟩ := (hcross 6).mpr (lt_of_lt_of_le (by norm_num) hc.le)
    refine ⟨K, b, a, hs, fun i hi hin => ?_⟩
    rcases (show i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl
    · exact h₁
    · exact h₂
    · exact h₃
  · rintro ⟨K, b, a, hs, hm⟩
    have hI := (integral_exp_neg_cumIntensity_piecewiseSize hs
      (show (0 : ℝ) < 1 by norm_num)).1
    simp only [one_mul] at hI
    apply genicPrf_six_separates_from_neutral_of_five_le le_rfl (isSizeFunction_piecewiseSize hs)
      hI (by norm_num : (0 : ℝ≥0) < 1) (by norm_num : (0 : ℝ) < 1)
    simpa using hm

end Rhone.Statistics.Identifiability
