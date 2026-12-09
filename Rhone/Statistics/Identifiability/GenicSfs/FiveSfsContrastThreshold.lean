/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Rhone.Statistics.Identifiability.GenicSfs.FiveSfsSeparator

/-! # The unique five-sample genic tripleton–quadrupleton crossover -/

@[expose] public section
namespace Rhone.Statistics.Identifiability

open Coalescent Finset MeasureTheory
open scoped Interval NNReal

private noncomputable def fiveContrastPolynomial (x : ℝ) : ℝ := 15 * x ^ 3 - 10 * x ^ 2

private noncomputable def fiveContrastTilt (a : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, (15 / 4) * x ^ 3 * (x - 8 / 9) * Real.exp (a * (x - 8 / 9))

private noncomputable def fiveContrastNumerator (a : ℝ) : ℝ :=
  a ^ 4 - 12 * a ^ 3 + 60 * a ^ 2 - 168 * a + 216 - (48 * a + 216) * Real.exp (-a)

private theorem fiveContrastTilt_strictMono : StrictMono fiveContrastTilt := by
  intro a b hab
  unfold fiveContrastTilt
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (by norm_num)
  · apply Continuous.continuousOn
    fun_prop
  · apply Continuous.continuousOn
    fun_prop
  · intro x hx
    have hx0 := hx.1
    by_cases h : 0 ≤ x - 8 / 9
    · apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      exact mul_le_mul_of_nonneg_right hab.le h
    · have hneg := (lt_of_not_ge h).le
      apply mul_le_mul_of_nonpos_left (Real.exp_le_exp.mpr ?_)
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg)
      exact mul_le_mul_of_nonpos_right hab.le hneg
  · refine ⟨1, ⟨by norm_num, le_rfl⟩, ?_⟩
    apply mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) (by norm_num)
    exact mul_lt_mul_of_pos_right hab (by norm_num)

private theorem scaled_contrast_integral (a : ℝ) (ha : 0 < a) :
    (1 - Real.exp (-a)) * (genicPrfBin a 5 4 - genicPrfBin a 5 3) =
      ∫ x in (0 : ℝ)..1, fiveContrastPolynomial x * (1 - Real.exp (-a * (1 - x))) := by
  let E (x : ℝ) := Real.exp (-a * (1 - x))
  let d : ℝ := 1 - Real.exp (-a)
  have hd : d ≠ 0 := (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha))).ne'
  have h₄ : d * genicPrfBin a 5 4 = ∫ x in (0 : ℝ)..1, 5 * x ^ 3 * (1 - E x) := by
    unfold genicPrfBin
    norm_num only [Nat.choose, Nat.reduceSub, Nat.cast_ofNat, ha.ne', ite_false, pow_zero, mul_one]
    rw [← mul_assoc, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    change (d * 5) * (x ^ 3 * ((1 - E x) / d)) = _
    field_simp
  have h₃ : d * genicPrfBin a 5 3 = ∫ x in (0 : ℝ)..1, 10 * x ^ 2 * (1 - x) * (1 - E x) := by
    unfold genicPrfBin
    norm_num only [Nat.choose, Nat.reduceSub, Nat.cast_ofNat, ha.ne', ite_false, pow_one]
    rw [← mul_assoc, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    change (d * 10) * (x ^ 2 * (1 - x) * ((1 - E x) / d)) = _
    field_simp
  change d * (genicPrfBin a 5 4 - genicPrfBin a 5 3) = _
  rw [mul_sub, h₄, h₃, ← intervalIntegral.integral_sub
    (by apply Continuous.intervalIntegrable; unfold E; fun_prop)
    (by apply Continuous.intervalIntegrable; unfold E; fun_prop)]
  apply intervalIntegral.integral_congr
  intro x _
  unfold fiveContrastPolynomial E
  ring

private theorem scaled_contrast_tilt (a : ℝ) (ha : 0 < a) :
    (1 - Real.exp (-a)) * (genicPrfBin a 5 4 - genicPrfBin a 5 3) =
      (a * Real.exp (-a / 9)) * fiveContrastTilt a := by
  let E (x : ℝ) := Real.exp (-a * (1 - x))
  let g (x : ℝ) := 1 - E x
  let F (x : ℝ) := (15 / 4) * x ^ 3 * (x - 8 / 9)
  have hF (x : ℝ) : HasDerivAt F (fiveContrastPolynomial x) x := by
    have hx : HasDerivAt (fun u : ℝ => u) 1 x := hasDerivAt_id x
    convert (((hx.pow 3).mul (hx.sub_const (8 / 9))).const_mul (15 / 4)) using 1
    · funext y
      dsimp [F]
      ring
    · dsimp [fiveContrastPolynomial]
      norm_num
      ring
  have hg (x : ℝ) : HasDerivAt g (-a * E x) x := by
    have hx : HasDerivAt (fun u : ℝ => u) 1 x := hasDerivAt_id x
    convert (hasDerivAt_const x (1 : ℝ)).sub
      (((hasDerivAt_const x (1 : ℝ)).sub hx).const_mul (-a)).exp using 1
    dsimp [E]
    ring
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := g) (v := F) (u' := fun x => -a * E x) (v' := fiveContrastPolynomial) (a := (0 : ℝ))
    (b := 1) (by apply Continuous.continuousOn; dsimp [g, E]; fun_prop)
    (by apply Continuous.continuousOn; dsimp [F]; fun_prop)
    (fun x _ => hg x) (fun x _ => hF x)
    (by apply Continuous.intervalIntegrable; dsimp [E]; fun_prop)
    (by apply Continuous.intervalIntegrable; unfold fiveContrastPolynomial; fun_prop)
  have hF0 : F 0 = 0 := by norm_num [F]
  have hg1 : g 1 = 0 := by simp [g, E]
  rw [hF0, hg1, zero_mul, mul_zero, sub_zero, zero_sub] at hparts
  rw [scaled_contrast_integral a ha]
  change (∫ x in (0 : ℝ)..1, fiveContrastPolynomial x * g x) = _
  simp_rw [mul_comm (fiveContrastPolynomial _) (g _)]
  rw [hparts, fiveContrastTilt, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro x _
  have hE : E x = Real.exp (-a / 9) * Real.exp (a * (x - 8 / 9)) := by
    rw [← Real.exp_add]
    change Real.exp (-a * (1 - x)) = _
    apply congrArg Real.exp
    ring
  change -(-a * E x * F x) = _
  rw [hE]
  dsimp [F]
  ring

private theorem weighted_contrast_integral (a : ℝ) (ha : 0 < a) :
    (∫ x in (0 : ℝ)..1, fiveContrastPolynomial x * (1 - Real.exp (-a * (1 - x)))) =
      5 * fiveContrastNumerator a / (12 * a ^ 4) := by
  let P := fiveContrastPolynomial
  let E (x : ℝ) := Real.exp (-a * (1 - x))
  let P₁ (x : ℝ) := 45 * x ^ 2 - 20 * x
  let P₂ (x : ℝ) := 90 * x - 20
  let Q (x : ℝ) := P x / a - P₁ x / a ^ 2 + P₂ x / a ^ 3 - 90 / a ^ 4
  let G (x : ℝ) := 15 / 4 * x ^ 4 - 10 / 3 * x ^ 3
  have hderiv (x : ℝ) : HasDerivAt (fun y => G y - Q y * E y) (P x * (1 - E x)) x := by
    have hi := hasDerivAt_id x
    have hP : HasDerivAt P (P₁ x) x := by
      convert (((hi.pow 3).const_mul 15).sub ((hi.pow 2).const_mul 10)) using 1
      · rfl
      · norm_num [P₁]
        ring
    have hP₁ : HasDerivAt P₁ (P₂ x) x := by
      convert (((hi.pow 2).const_mul 45).sub (hi.const_mul 20)) using 1
      · rfl
      · norm_num [P₂]
        ring
    have hP₂ : HasDerivAt P₂ 90 x := by
      convert (hi.const_mul 90).sub_const 20 using 1
      · rfl
      · norm_num
    have hG : HasDerivAt G (P x) x := by
      convert (((hi.pow 4).const_mul (15 / 4)).sub ((hi.pow 3).const_mul (10 / 3))) using 1
      · rfl
      · norm_num [P, fiveContrastPolynomial]
        ring
    have hQ : HasDerivAt Q (P₁ x / a - P₂ x / a ^ 2 + 90 / a ^ 3) x := by
      exact (((hP.div_const a).sub (hP₁.div_const (a ^ 2))).add (hP₂.div_const (a ^ 3))).sub_const _
    have hE : HasDerivAt E (a * E x) x := by
      convert ((hi.const_mul a).sub_const a).exp using 1
      · funext y
        simp only [E, id]
        congr 1
        ring
      · simp only [E, id, mul_one]
        rw [show a * x - a = -a * (1 - x) by ring]
        ring
    convert hG.sub (hQ.mul hE) using 1
    dsimp [Q]
    field_simp
    ring
  change (∫ x in (0 : ℝ)..1, P x * (1 - E x)) = _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
    (by apply Continuous.intervalIntegrable; unfold P fiveContrastPolynomial E; fun_prop)]
  norm_num [G, Q, E, P, P₁, P₂, fiveContrastPolynomial, fiveContrastNumerator]
  field_simp
  ring

/-- Source: sawyer_hartl1992, eq. (11)–(12). -/
theorem genicPrf_five_scaled_contrast_exact (a : ℝ) (ha : 0 < a) :
    (1 - Real.exp (-a)) * (genicPrfBin a 5 4 - genicPrfBin a 5 3) =
      5 * (a ^ 4 - 12 * a ^ 3 + 60 * a ^ 2 - 168 * a + 216 -
        (48 * a + 216) * Real.exp (-a)) / (12 * a ^ 4) := by
  rw [scaled_contrast_integral a ha, weighted_contrast_integral a ha]
  rfl

private theorem fiveContrastNumerator_eq_tilt (a : ℝ) (ha : 0 < a) :
    fiveContrastNumerator a = (12 * a ^ 4 * (a * Real.exp (-a / 9)) / 5) * fiveContrastTilt a := by
  have h := (scaled_contrast_tilt a ha).symm.trans
    ((scaled_contrast_integral a ha).trans (weighted_contrast_integral a ha))
  apply (mul_left_cancel₀ (show (5 : ℝ) ≠ 0 by norm_num))
  rw [← (eq_div_iff (show 12 * a ^ 4 ≠ 0 by positivity)).mp h]
  ring

private theorem five_crossing_exp_upper :
    Real.exp (505691 / 100000) < (31421 / 200 : ℝ) := by
  let x : ℝ := 5691 / 100000
  have hTaylor := Real.exp_bound' (by norm_num [x] : 0 ≤ x) (by norm_num [x] : x ≤ 1)
    (show 0 < 7 by decide)
  have hsmall : Real.exp x < (1058561 / 1000000 : ℝ) := by
    apply lt_of_le_of_lt hTaylor
    norm_num [x, Finset.sum_range_succ, Nat.factorial]
  have hpow := pow_lt_pow_left₀ Real.exp_one_lt_d9 (by positivity) (show (5 : ℕ) ≠ 0 by decide)
  rw [show (505691 / 100000 : ℝ) = (5 : ℕ) * 1 + x by norm_num [x],
    Real.exp_add, Real.exp_nat_mul]
  calc
    _ < (2.7182818286 : ℝ) ^ 5 * (1058561 / 1000000) :=
      mul_lt_mul'' hpow hsmall (by positivity) (by positivity)
    _ < _ := by norm_num

private theorem five_crossing_exp_lower :
    (31421 / 200 : ℝ) < Real.exp (126423 / 25000) := by
  let x : ℝ := 1423 / 25000
  have hTaylor := Real.sum_le_exp_of_nonneg (by norm_num [x] : 0 ≤ x) 7
  have hsmall : (1058570 / 1000000 : ℝ) < Real.exp x := by
    apply lt_of_lt_of_le _ hTaylor
    norm_num [x, Finset.sum_range_succ, Nat.factorial]
  have hpow := pow_lt_pow_left₀ Real.exp_one_gt_d9 (by positivity) (show (5 : ℕ) ≠ 0 by decide)
  rw [show (126423 / 25000 : ℝ) = (5 : ℕ) * 1 + x by norm_num [x],
    Real.exp_add, Real.exp_nat_mul]
  calc
    _ < (2.7182818283 : ℝ) ^ 5 * (1058570 / 1000000) := by norm_num
    _ < _ := mul_lt_mul'' hpow hsmall (by positivity) (by positivity)

private theorem five_numerator_left : fiveContrastNumerator (505691 / 100000) < 0 := by
  unfold fiveContrastNumerator
  rw [Real.exp_neg]
  have he := inv_lt_inv₀ (by norm_num : (0 : ℝ) < 31421 / 200)
    (Real.exp_pos (505691 / 100000))
  have h := he.mpr five_crossing_exp_upper
  norm_num at h ⊢
  linarith

private theorem five_numerator_right : 0 < fiveContrastNumerator (126423 / 25000) := by
  unfold fiveContrastNumerator
  rw [Real.exp_neg]
  have he := inv_lt_inv₀ (Real.exp_pos (126423 / 25000))
    (by norm_num : (0 : ℝ) < 31421 / 200)
  have h := he.mpr five_crossing_exp_lower
  norm_num at h ⊢
  linarith

/-- Source: sawyer_hartl1992, eq. (11)–(12). -/
theorem genicPrf_five_upper_contrast_crossing :
    ∃ c : ℝ, (505691 / 100000 : ℝ) < c ∧ c < 126423 / 25000 ∧
      (∀ a : ℝ, 0 < a → (genicPrfBin a 5 4 = genicPrfBin a 5 3 ↔ a = c)) ∧
      (∀ a : ℝ, 0 < a → a < c → genicPrfBin a 5 4 < genicPrfBin a 5 3) ∧
      (∀ a : ℝ, c < a → genicPrfBin a 5 3 < genicPrfBin a 5 4) := by
  have hcont : Continuous fiveContrastNumerator := by unfold fiveContrastNumerator; fun_prop
  obtain ⟨c, hc, hval⟩ := intermediate_value_Icc (by norm_num :
    (505691 / 100000 : ℝ) ≤ 126423 / 25000) hcont.continuousOn
      ⟨five_numerator_left.le, five_numerator_right.le⟩
  have hc₀ : 0 < c := (by norm_num : (0 : ℝ) < 505691 / 100000).trans_le hc.1
  have hc₁ : 505691 / 100000 < c := by
    refine lt_of_le_of_ne hc.1 ?_
    intro h
    exact five_numerator_left.ne (h ▸ hval)
  have hc₂ : c < 126423 / 25000 := by
    refine lt_of_le_of_ne hc.2 ?_
    intro h
    exact five_numerator_right.ne' (h ▸ hval)
  have hj : fiveContrastTilt c = 0 := by
    rw [fiveContrastNumerator_eq_tilt c hc₀] at hval
    exact (mul_eq_zero.mp hval).resolve_left (by positivity)
  have hd (a : ℝ) (ha : 0 < a) : 0 < 1 - Real.exp (-a) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha))
  refine ⟨c, hc₁, hc₂, ?_, ?_, ?_⟩
  · intro a ha
    have he : genicPrfBin a 5 4 = genicPrfBin a 5 3 ↔ fiveContrastTilt a = 0 := by
      have h := scaled_contrast_tilt a ha
      apply Iff.trans sub_eq_zero.symm
      rw [← mul_left_cancel_iff_of_pos (hd a ha), mul_zero, h, mul_eq_zero]
      exact or_iff_right (by positivity : a * Real.exp (-a / 9) ≠ 0)
    rw [he, ← hj, fiveContrastTilt_strictMono.injective.eq_iff]
  · intro a ha hac
    have hneg : fiveContrastTilt a < 0 := hj ▸ fiveContrastTilt_strictMono hac
    have h := scaled_contrast_tilt a ha
    have hn := mul_neg_of_pos_of_neg (by positivity : 0 < a * Real.exp (-a / 9)) hneg
    rw [← h] at hn
    exact sub_neg.mp ((mul_neg_iff.mp hn).resolve_right fun h' =>
      (not_lt_of_ge (hd a ha).le) h'.1).2
  · intro a hca
    have ha : 0 < a := hc₀.trans hca
    have hpos : 0 < fiveContrastTilt a := hj ▸ fiveContrastTilt_strictMono hca
    have h := scaled_contrast_tilt a ha
    have hp := mul_pos (by positivity : 0 < a * Real.exp (-a / 9)) hpos
    rw [← h] at hp
    exact sub_pos.mp ((mul_pos_iff_of_pos_left (hd a ha)).mp hp)

/-- Source: kingman1982, Thm 3; sawyer_hartl1992, eq. (11)–(12). -/
theorem genicPrf_five_contrast_separation_threshold :
    ∃ c : ℝ, (505691 / 100000 : ℝ) < c ∧ c < 126423 / 25000 ∧
      ∀ {a : ℝ}, c ≤ a → ∀ {n : ℕ}, 5 ≤ n → ∀ {ν : ℝ → ℝ}, IsSizeFunction ν →
        IntegrableOn (fun t => Real.exp (-cumIntensity ν t)) (Set.Ioi 0) →
        ∀ {θ : ℝ≥0}, 0 < θ → ∀ {θs : ℝ}, 0 < θs →
        ¬ (∀ i, 0 < i → i < n →
          (∫ x, markedKingmanSfs n i x ∂variableSizeMarkedLaw n ν θ) = θs * genicPrfBin a n i) := by
  obtain ⟨c, hc₁, hc₂, hzero, _, habove⟩ := genicPrf_five_upper_contrast_crossing
  refine ⟨c, hc₁, hc₂, ?_⟩
  intro a ha n hn ν hν hI θ hθ θs hθs hm
  have hpos : 0 < c := (by norm_num : (0 : ℝ) < 505691 / 100000).trans hc₁
  have hgenic : genicPrfBin a 5 3 ≤ genicPrfBin a 5 4 := by
    rcases ha.eq_or_lt with rfl | hlt
    · exact ge_of_eq ((hzero c hpos).mpr rfl)
    · exact (habove a hlt).le
  have h₅ := variableSizeMarkedLaw_genicPrf_match_of_le hν hI hn θ θs a hm
  have h := variableSizeMarkedLaw_five_bin_four_lt_three hν hI θ hθ
  rw [h₅ 4 (by decide) (by decide), h₅ 3 (by decide) (by decide)] at h
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_left hgenic hθs.le)) h

/-- Source: kingman1982, Thm 3; sawyer_hartl1992, eq. (11)–(12). -/
theorem genicPrf_four_matches_five_separates_on_open_interval (a : ℝ)
    (ha₁ : (126423 / 25000 : ℝ) < a) (ha₂ : a < 743381 / 100000) :
    (∃ (K : ℕ) (b s : ℕ → ℝ), IsEpochSchedule K b s ∧
      ∀ i, 0 < i → i < 4 →
        (∫ x, markedKingmanSfs 4 i x ∂variableSizeMarkedLaw 4 (piecewiseSize K b s) 1) =
          genicPrfBin a 4 i) ∧
    ∀ {n : ℕ}, 5 ≤ n → ¬ (∃ (K : ℕ) (b s : ℕ → ℝ), IsEpochSchedule K b s ∧
      ∀ i, 0 < i → i < n →
        (∫ x, markedKingmanSfs n i x ∂variableSizeMarkedLaw n (piecewiseSize K b s) 1) =
          genicPrfBin a n i) := by
  constructor
  · obtain ⟨c, hc, _, hcross⟩ := genicPrf_four_epoch_threshold
    obtain ⟨K, b, s, hs, h₁, h₂, h₃⟩ := (hcross a).mpr (ha₂.trans hc)
    refine ⟨K, b, s, hs, fun i hi hin => ?_⟩
    rcases (show i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl
    · exact h₁
    · exact h₂
    · exact h₃
  · intro n hn
    rintro ⟨K, b, s, hs, hm⟩
    obtain ⟨c, _, hc, hsep⟩ := genicPrf_five_contrast_separation_threshold
    have hI := (integral_exp_neg_cumIntensity_piecewiseSize hs
      (show (0 : ℝ) < 1 by norm_num)).1
    simp only [one_mul] at hI
    apply hsep (hc.trans ha₁).le hn (isSizeFunction_piecewiseSize hs)
      hI (by norm_num : (0 : ℝ≥0) < 1) (by norm_num : (0 : ℝ) < 1)
    simpa using hm

end Rhone.Statistics.Identifiability
