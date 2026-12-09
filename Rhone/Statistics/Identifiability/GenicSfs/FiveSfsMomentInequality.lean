/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Rhone.Statistics.Identifiability.GenicSfs.FiveSfsContrastThreshold
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # A strict five-sample moment inequality beyond the bin-ordering crossover -/

@[expose] public section
namespace Rhone.Statistics.Identifiability

open Coalescent Finset MeasureTheory
open scoped Interval NNReal

private theorem integral_pos_of_interval {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ioi 0)) (hn : ∀ t > 0, 0 ≤ f t)
    {v : ℝ} (hv : 0 ≤ v) (hp : ∀ t ∈ Set.Ioo v (v + 1), 0 < f t) :
    0 < ∫ t in Set.Ioi 0, f t := by
  have hae : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hn t ht
  rw [setIntegral_pos_iff_support_of_nonneg_ae hae hf]
  have hsub : Set.Ioo v (v + 1) ⊆ Function.support f ∩ Set.Ioi 0 :=
    fun t ht => ⟨ne_of_gt (hp t ht), hv.trans_lt ht.1⟩
  have hvol : 0 < volume (Set.Ioo v (v + 1)) := by rw [Real.volume_Ioo]; norm_num
  exact hvol.trans_le (measure_mono hsub)

private theorem clockLaplace_pos_for_five {ν : ℝ → ℝ} (hν : IsSizeFunction ν)
    (hI : IntegrableOn (fun t => Real.exp (-cumIntensity ν t)) (Set.Ioi 0))
    {r : ℝ} (hr : 1 ≤ r) : 0 < clockLaplace ν r :=
  integral_pos_of_interval (integrableOn_exp_neg_mul_cumIntensity hν hI hr)
    (fun _ _ => (Real.exp_pos _).le) (v := 0) le_rfl (fun _ _ => Real.exp_pos _)

/-- Source: myers_fefferman_patterson2008, secs. 3–5. -/
theorem neutral_five_clock_strict_tangent {ν : ℝ → ℝ} (hν : IsSizeFunction ν)
    (hI : IntegrableOn (fun t => Real.exp (-cumIntensity ν t)) (Set.Ioi 0))
    {q : ℝ} (hq : 0 < q) :
    0 < 4 * q ^ 7 * clockLaplace ν 3 - 7 * q ^ 4 * clockLaplace ν 6 + 3 * clockLaplace ν 10 := by
  let H (r t : ℝ) := Real.exp (-(r * cumIntensity ν t))
  let f (t : ℝ) := 4 * q ^ 7 * H 3 t - 7 * q ^ 4 * H 6 t + 3 * H 10 t
  let F₃ (t : ℝ) := (4 * q ^ 7) * H 3 t
  let F₆ (t : ℝ) := (7 * q ^ 4) * H 6 t
  let F₁₀ (t : ℝ) := 3 * H 10 t
  have h₃ : IntegrableOn F₃ (Set.Ioi 0) :=
    (integrableOn_exp_neg_mul_cumIntensity hν hI (by norm_num : (1 : ℝ) ≤ 3)).const_mul _
  have h₆ : IntegrableOn F₆ (Set.Ioi 0) :=
    (integrableOn_exp_neg_mul_cumIntensity hν hI (by norm_num : (1 : ℝ) ≤ 6)).const_mul _
  have h₁₀ : IntegrableOn F₁₀ (Set.Ioi 0) :=
    (integrableOn_exp_neg_mul_cumIntensity hν hI (by norm_num : (1 : ℝ) ≤ 10)).const_mul 3
  have hf : IntegrableOn f (Set.Ioi 0) := (h₃.sub h₆).add h₁₀
  have hfactor (t : ℝ) : f t =
      let z := H 1 t
      z ^ 3 * (z - q) ^ 2 *
        (4 * q ^ 5 + 8 * q ^ 4 * z + 12 * q ^ 3 * z ^ 2 +
          9 * q ^ 2 * z ^ 3 + 6 * q * z ^ 4 + 3 * z ^ 5) := by
    have hpow (n : ℕ) : H n t = H 1 t ^ n := by
      rw [← Real.exp_nat_mul]
      simp only [H, one_mul, mul_neg]
    unfold f
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, hpow 3,
      show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, hpow 6,
      show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, hpow 10]
    ring
  let y := max 0 (-Real.log q)
  let v := cumIntensityInv ν y
  have hy : 0 ≤ y := le_max_left _ _
  have hv : 0 ≤ v := hν.cumIntensityInv_mem y |>.1
  have hp (t : ℝ) (ht : v < t) : 0 < f t := by
    have hvt : cumIntensity ν v < cumIntensity ν t :=
      hν.strictMonoOn hv (hv.trans ht.le) ht
    have hc : y < cumIntensity ν t := by
      rwa [hν.cumIntensity_cumIntensityInv hy] at hvt
    have hz : 0 < H 1 t := Real.exp_pos _
    have hlt : H 1 t < q := by
      rw [← Real.exp_log hq]
      apply Real.exp_lt_exp.mpr
      have hmax : -Real.log q ≤ y := le_max_right _ _
      simp only [one_mul]
      linarith
    rw [hfactor]
    dsimp only
    have hsq : 0 < (H 1 t - q) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hlt.ne)
    positivity
  have hpos : 0 < ∫ t in Set.Ioi 0, f t := by
    refine integral_pos_of_interval hf (fun t _ => ?_) hv (fun t ht => hp t ht.1)
    rw [hfactor]
    have hz : 0 < H 1 t := Real.exp_pos _
    positivity
  have he : (∫ t in Set.Ioi 0, f t) =
      4 * q ^ 7 * clockLaplace ν 3 - 7 * q ^ 4 * clockLaplace ν 6 + 3 * clockLaplace ν 10 := by
    change (∫ t in Set.Ioi 0, (F₃ - F₆) t + F₁₀ t) = _
    rw [integral_add (h₃.sub h₆) h₁₀]
    change (∫ t in Set.Ioi 0, F₃ t - F₆ t) + (∫ t in Set.Ioi 0, F₁₀ t) = _
    rw [integral_sub h₃ h₆]
    simp only [F₃, F₆, F₁₀, integral_const_mul]
    rfl
  rwa [he] at hpos

/-- Source: myers_fefferman_patterson2008, secs. 3–5. -/
theorem neutral_five_clock_strict_power {ν : ℝ → ℝ} (hν : IsSizeFunction ν)
    (hI : IntegrableOn (fun t => Real.exp (-cumIntensity ν t)) (Set.Ioi 0)) :
    clockLaplace ν 6 ^ 7 < clockLaplace ν 3 ^ 4 * clockLaplace ν 10 ^ 3 := by
  let B := clockLaplace ν 3
  let C := clockLaplace ν 6
  let D := clockLaplace ν 10
  have hB : 0 < B := clockLaplace_pos_for_five hν hI (by norm_num)
  have hC : 0 < C := clockLaplace_pos_for_five hν hI (by norm_num)
  let q := (C / B) ^ (1 / 3 : ℝ)
  have hq : 0 < q := Real.rpow_pos_of_pos (div_pos hC hB) _
  have hcube : q ^ 3 = C / B := by
    unfold q
    rw [← Real.rpow_mul_natCast (div_pos hC hB).le]
    norm_num
  have hCq : C = B * q ^ 3 := by
    rw [hcube]
    field_simp
  have hs := neutral_five_clock_strict_tangent hν hI hq
  change 0 < 4 * q ^ 7 * B - 7 * q ^ 4 * C + 3 * D at hs
  rw [hCq] at hs
  have hD : B * q ^ 7 < D := by linarith only [show
    4 * q ^ 7 * B - 7 * q ^ 4 * (B * q ^ 3) + 3 * D = 3 * (D - B * q ^ 7) by ring, hs]
  calc
    C ^ 7 = B ^ 4 * (B * q ^ 7) ^ 3 := by rw [hCq]; ring
    _ < B ^ 4 * D ^ 3 := mul_lt_mul_of_pos_left
      (pow_lt_pow_left₀ hD (mul_nonneg hB.le (pow_nonneg hq.le 7)) (by decide))
      (pow_pos hB 4)

/-- Source: wakeley2009, sec. 3.2; myers_fefferman_patterson2008, secs. 3–5. -/
noncomputable def fiveSpectrumTangent (q p₁ p₂ p₃ p₄ : ℝ) : ℝ :=
  4 * q ^ 7 * ((2 * p₁ + p₂ - p₃ - 2 * p₄) / 5) -
    7 * q ^ 4 * ((2 * p₁ - 2 * p₂ - 2 * p₃ + 2 * p₄) / 5) +
    3 * ((2 * p₁ - 6 * p₂ + 6 * p₃ - 2 * p₄) / 5)

/-- Source: wakeley2009, sec. 3.2; myers_fefferman_patterson2008, secs. 3–5. -/
theorem variableSizeMarkedLaw_five_strict_tangent {ν : ℝ → ℝ} (hν : IsSizeFunction ν)
    (hI : IntegrableOn (fun t => Real.exp (-cumIntensity ν t)) (Set.Ioi 0))
    {θ : ℝ≥0} (hθ : 0 < θ) {q : ℝ} (hq : 0 < q) :
    let p (i : ℕ) := ∫ x, markedKingmanSfs 5 i x ∂variableSizeMarkedLaw 5 ν θ
    0 < fiveSpectrumTangent q (p 1) (p 2) (p 3) (p 4) := by
  obtain ⟨_, hB, hC, hD⟩ := variableSizeMarkedLaw_five_clock_coordinates hν hI θ
  dsimp only at hB hC hD ⊢
  unfold fiveSpectrumTangent
  rw [← hB, ← hC, ← hD]
  have hθ' : 0 < (θ : ℝ) := by exact_mod_cast hθ
  have hp := mul_pos hθ' (neutral_five_clock_strict_tangent hν hI hq)
  linarith only [show
    4 * q ^ 7 * ((θ : ℝ) * clockLaplace ν 3) - 7 * q ^ 4 * ((θ : ℝ) * clockLaplace ν 6) +
      3 * ((θ : ℝ) * clockLaplace ν 10) =
      (θ : ℝ) * (4 * q ^ 7 * clockLaplace ν 3 - 7 * q ^ 4 * clockLaplace ν 6 +
        3 * clockLaplace ν 10) by ring, hp]

/-- Source: wakeley2009, sec. 3.2; myers_fefferman_patterson2008, secs. 3–5. -/
theorem variableSizeMarkedLaw_five_strict_power {ν : ℝ → ℝ} (hν : IsSizeFunction ν)
    (hI : IntegrableOn (fun t => Real.exp (-cumIntensity ν t)) (Set.Ioi 0))
    {θ : ℝ≥0} (hθ : 0 < θ) :
    let p (i : ℕ) := ∫ x, markedKingmanSfs 5 i x ∂variableSizeMarkedLaw 5 ν θ
    let B := (2 * p 1 + p 2 - p 3 - 2 * p 4) / 5
    let C := (2 * p 1 - 2 * p 2 - 2 * p 3 + 2 * p 4) / 5
    let D := (2 * p 1 - 6 * p 2 + 6 * p 3 - 2 * p 4) / 5
    C ^ 7 < B ^ 4 * D ^ 3 := by
  obtain ⟨_, hB, hC, hD⟩ := variableSizeMarkedLaw_five_clock_coordinates hν hI θ
  dsimp only at hB hC hD ⊢
  rw [← hB, ← hC, ← hD]
  have hθ' : 0 < (θ : ℝ) := by exact_mod_cast hθ
  calc
    ((θ : ℝ) * clockLaplace ν 6) ^ 7 = (θ : ℝ) ^ 7 * clockLaplace ν 6 ^ 7 := by ring
    _ < (θ : ℝ) ^ 7 * (clockLaplace ν 3 ^ 4 * clockLaplace ν 10 ^ 3) :=
      mul_lt_mul_of_pos_left (neutral_five_clock_strict_power hν hI) (pow_pos hθ' 7)
    _ = _ := by ring

private noncomputable def witnessPolynomial (x : ℝ) : ℝ :=
  -22020096 * x ^ 3 + 22273664 * x ^ 2 - 5046382 * x + 245111

private theorem genic_four_five_tangent_integral :
    (1 - Real.exp (-4)) * 262144 *
      fiveSpectrumTangent (7 / 8) (genicPrfBin 4 5 1) (genicPrfBin 4 5 2)
        (genicPrfBin 4 5 3) (genicPrfBin 4 5 4) =
      ∫ x in (0 : ℝ)..1, witnessPolynomial x * (1 - Real.exp (-4 * (1 - x))) := by
  let d : ℝ := 1 - Real.exp (-4)
  let f (i : ℕ) (x : ℝ) := x ^ (i - 1) * (1 - x) ^ (5 - i - 1) *
    (1 - Real.exp (-4 * (1 - x)))
  have hd : d ≠ 0 := (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))).ne'
  have hscale (i : ℕ) :
      d * genicPrfBin 4 5 i = ((5 : ℕ).choose i : ℝ) * ∫ x in (0 : ℝ)..1, f i x := by
    unfold genicPrfBin
    simp only [OfNat.ofNat_ne_zero, ite_false]
    rw [← mul_assoc, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    dsimp [f]
    change (d * ((5 : ℕ).choose i : ℝ)) *
      (x ^ (i - 1) * (1 - x) ^ (5 - i - 1) * ((1 - Real.exp (-4 * (1 - x))) / d)) = _
    field_simp
  have hlin (a b c e : ℝ) : d * 262144 * fiveSpectrumTangent (7 / 8) a b c e =
      (245111 / 5) * (d * a) - (4311049 / 10) * (d * b) +
        (12916233 / 10) * (d * c) - (4547703 / 5) * (d * e) := by
    unfold fiveSpectrumTangent
    ring
  rw [show (1 - Real.exp (-4)) = d from rfl, hlin, hscale 1, hscale 2, hscale 3, hscale 4]
  let A (x : ℝ) := (245111 / 5) * ((5 : ℕ).choose 1 : ℝ) * f 1 x
  let B (x : ℝ) := (4311049 / 10) * ((5 : ℕ).choose 2 : ℝ) * f 2 x
  let C (x : ℝ) := (12916233 / 10) * ((5 : ℕ).choose 3 : ℝ) * f 3 x
  let D (x : ℝ) := (4547703 / 5) * ((5 : ℕ).choose 4 : ℝ) * f 4 x
  have hA : IntervalIntegrable A volume 0 1 :=
    (by unfold A f; fun_prop : Continuous A).intervalIntegrable _ _
  have hB : IntervalIntegrable B volume 0 1 :=
    (by unfold B f; fun_prop : Continuous B).intervalIntegrable _ _
  have hC : IntervalIntegrable C volume 0 1 :=
    (by unfold C f; fun_prop : Continuous C).intervalIntegrable _ _
  have hD : IntervalIntegrable D volume 0 1 :=
    (by unfold D f; fun_prop : Continuous D).intervalIntegrable _ _
  simp_rw [← mul_assoc, ← intervalIntegral.integral_const_mul]
  change (∫ x in (0 : ℝ)..1, A x) - (∫ x in (0 : ℝ)..1, B x) +
    (∫ x in (0 : ℝ)..1, C x) - (∫ x in (0 : ℝ)..1, D x) = _
  rw [← intervalIntegral.integral_sub hA hB,
    ← intervalIntegral.integral_add (hA.sub hB) hC,
    ← intervalIntegral.integral_sub ((hA.sub hB).add hC) hD]
  apply intervalIntegral.integral_congr
  intro x _
  norm_num [A, B, C, D, f, Nat.choose, witnessPolynomial]
  ring

private theorem integral_witness_polynomial :
    (∫ x in (0 : ℝ)..1, witnessPolynomial x * (1 - Real.exp (-4 * (1 - x)))) =
      -704315 / 24 + (12710597 / 8) * Real.exp (-4) := by
  let P := witnessPolynomial
  let E (x : ℝ) := Real.exp (-4 * (1 - x))
  let Q (x : ℝ) := -5505024 * x ^ 3 + 9697184 * x ^ 2 - (12220375 / 2) * x + 12710597 / 8
  let G (x : ℝ) := -5505024 * x ^ 4 + (22273664 / 3) * x ^ 3 - 2523191 * x ^ 2 + 245111 * x
  have hderiv (x : ℝ) : HasDerivAt (fun y => G y - Q y * E y) (P x * (1 - E x)) x := by
    have hi := hasDerivAt_id x
    have hG : HasDerivAt G (P x) x := by
      convert (((((hi.pow 4).const_mul (-5505024)).add
        ((hi.pow 3).const_mul (22273664 / 3))).sub
        ((hi.pow 2).const_mul 2523191)).add (hi.const_mul 245111)) using 1
      · rfl
      · norm_num [P, witnessPolynomial]
        ring
    have hQ : HasDerivAt Q (-16515072 * x ^ 2 + 19394368 * x - 12220375 / 2) x := by
      convert (((((hi.pow 3).const_mul (-5505024)).add ((hi.pow 2).const_mul 9697184)).sub
        (hi.const_mul (12220375 / 2))).add_const (12710597 / 8)) using 1
      · rfl
      · norm_num
        ring
    have hE : HasDerivAt E (4 * E x) x := by
      convert ((hi.const_mul 4).sub_const 4).exp using 1
      · funext y
        simp only [E, id]
        congr 1
        ring
      · simp only [E, id, mul_one]
        rw [show 4 * x - 4 = -4 * (1 - x) by ring]
        ring
    convert hG.sub (hQ.mul hE) using 1
    unfold P witnessPolynomial Q
    ring
  change (∫ x in (0 : ℝ)..1, P x * (1 - E x)) = _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
    (by apply Continuous.intervalIntegrable; unfold P witnessPolynomial E; fun_prop)]
  norm_num [G, Q, E]

/-- Source: sawyer_hartl1992, eq. (11)–(12); myers_fefferman_patterson2008, secs. 3–5. -/
theorem genicPrf_four_five_tangent_negative :
    fiveSpectrumTangent (7 / 8) (genicPrfBin 4 5 1) (genicPrfBin 4 5 2)
      (genicPrfBin 4 5 3) (genicPrfBin 4 5 4) < 0 := by
  have he₁ : (2718 / 1000 : ℝ) < Real.exp 1 :=
    (by norm_num : (2718 / 1000 : ℝ) < 2.7182818283).trans Real.exp_one_gt_d9
  have he : (109 / 2 : ℝ) < Real.exp 4 := by
    rw [show (4 : ℝ) = (4 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact (by norm_num : (109 / 2 : ℝ) < (2718 / 1000 : ℝ) ^ 4).trans
      (pow_lt_pow_left₀ he₁ (by norm_num) (by decide : (4 : ℕ) ≠ 0))
  have h : Real.exp (-4) < (2 / 109 : ℝ) := by
    rw [Real.exp_neg, show (2 / 109 : ℝ) = (109 / 2 : ℝ)⁻¹ by norm_num]
    exact (inv_lt_inv₀ (Real.exp_pos _) (by norm_num)).mpr he
  have hneg : -704315 / 24 + (12710597 / 8) * Real.exp (-4) < 0 := by linarith
  rw [← integral_witness_polynomial, ← genic_four_five_tangent_integral] at hneg
  have hp : 0 < (1 - Real.exp (-4)) * 262144 :=
    mul_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))) (by norm_num)
  exact ((mul_neg_iff.mp hneg).resolve_right (fun h' => (not_lt_of_ge hp.le) h'.1)).2

/-- Source: kingman1982, Thm 3; sawyer_hartl1992, eq. (11)–(12). -/
theorem genicPrf_four_exponent_separates_of_five_le
    {n : ℕ} (hn : 5 ≤ n) {ν : ℝ → ℝ} (hν : IsSizeFunction ν)
    (hI : IntegrableOn (fun t => Real.exp (-cumIntensity ν t)) (Set.Ioi 0))
    {θ : ℝ≥0} (hθ : 0 < θ) {θs : ℝ} (hθs : 0 < θs) :
    ¬ (∀ i, 0 < i → i < n →
      (∫ x, markedKingmanSfs n i x ∂variableSizeMarkedLaw n ν θ) = θs * genicPrfBin 4 n i) := by
  intro hm
  have h₅ := variableSizeMarkedLaw_genicPrf_match_of_le hν hI hn θ θs 4 hm
  have h := variableSizeMarkedLaw_five_strict_tangent hν hI hθ (by norm_num : (0 : ℝ) < 7 / 8)
  dsimp only at h
  rw [h₅ 1 (by decide) (by decide), h₅ 2 (by decide) (by decide), h₅ 3 (by decide) (by decide),
    h₅ 4 (by decide) (by decide)] at h
  have hlin (q s a b c e : ℝ) :
      fiveSpectrumTangent q (s * a) (s * b) (s * c) (s * e) =
        s * fiveSpectrumTangent q a b c e := by unfold fiveSpectrumTangent; ring
  rw [hlin] at h
  exact (not_lt_of_ge h.le) (mul_neg_of_pos_of_neg hθs genicPrf_four_five_tangent_negative)

/-- Source: kingman1982, Thm 3; sawyer_hartl1992, eq. (11)–(12). -/
theorem genicPrf_four_exponent_four_matches_order_passes_but_five_separates :
    genicPrfBin 4 5 4 < genicPrfBin 4 5 3 ∧
    (∃ (K : ℕ) (b s : ℕ → ℝ), IsEpochSchedule K b s ∧
      ∀ i, 0 < i → i < 4 →
        (∫ x, markedKingmanSfs 4 i x ∂variableSizeMarkedLaw 4 (piecewiseSize K b s) 1) =
          genicPrfBin 4 4 i) ∧
    ∀ {n : ℕ}, 5 ≤ n → ¬ (∃ (K : ℕ) (b s : ℕ → ℝ), IsEpochSchedule K b s ∧
      ∀ i, 0 < i → i < n →
        (∫ x, markedKingmanSfs n i x ∂variableSizeMarkedLaw n (piecewiseSize K b s) 1) =
          genicPrfBin 4 n i) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨c, hc, _, _, hbelow, _⟩ := genicPrf_five_upper_contrast_crossing
    exact hbelow 4 (by norm_num) ((by norm_num : (4 : ℝ) < 505691 / 100000).trans hc)
  · obtain ⟨c, hc, _, hcross⟩ := genicPrf_four_epoch_threshold
    obtain ⟨K, b, s, hs, h₁, h₂, h₃⟩ := (hcross 4).mpr
      ((by norm_num : (4 : ℝ) < 743381 / 100000).trans hc)
    refine ⟨K, b, s, hs, fun i hi hin => ?_⟩
    rcases (show i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl
    · exact h₁
    · exact h₂
    · exact h₃
  · intro n hn
    rintro ⟨K, b, s, hs, hm⟩
    have hI := (integral_exp_neg_cumIntensity_piecewiseSize hs
      (show (0 : ℝ) < 1 by norm_num)).1
    simp only [one_mul] at hI
    apply genicPrf_four_exponent_separates_of_five_le hn (isSizeFunction_piecewiseSize hs)
      hI (by norm_num : (0 : ℝ≥0) < 1) (by norm_num : (0 : ℝ) < 1)
    simpa using hm

/-- Source: sawyer_hartl1992, eq. (11)–(12); myers_fefferman_patterson2008, secs. 3–5. -/
theorem genicPrf_four_five_strict_power_reversed :
    let p := genicPrfBin 4 5
    let B := (2 * p 1 + p 2 - p 3 - 2 * p 4) / 5
    let C := (2 * p 1 - 2 * p 2 - 2 * p 3 + 2 * p 4) / 5
    let D := (2 * p 1 - 6 * p 2 + 6 * p 3 - 2 * p 4) / 5
    B ^ 4 * D ^ 3 < C ^ 7 := by
  let p := genicPrfBin 4 5
  let B := (2 * p 1 + p 2 - p 3 - 2 * p 4) / 5
  let C := (2 * p 1 - 2 * p 2 - 2 * p 3 + 2 * p 4) / 5
  let D := (2 * p 1 - 6 * p 2 + 6 * p 3 - 2 * p 4) / 5
  change B ^ 4 * D ^ 3 < C ^ 7
  have hdel (i : Fin 5) (hi : 0 < i.val) (h₄ : i.val < 4) :
      (5 : ℝ) * genicPrfBin 4 4 i =
        ((5 - i.val : ℕ) : ℝ) * p i + ((i.val + 1 : ℕ) : ℝ) * p (i.val + 1) := by
    have hd := downsampleSpectrum_delete_one p i h₄
    rw [downsampleSpectrum_genicPrfBin 4 (Nat.le_succ 4) hi h₄] at hd
    exact hd
  have hp₁ : 5 * genicPrfBin 4 4 1 = 4 * p 1 + 2 * p 2 := by
    simpa using hdel ⟨1, by decide⟩ (by decide) (by decide)
  have hp₂ : 5 * genicPrfBin 4 4 2 = 3 * p 2 + 3 * p 3 := by
    simpa using hdel ⟨2, by decide⟩ (by decide) (by decide)
  have hp₃ : 5 * genicPrfBin 4 4 3 = 2 * p 3 + 4 * p 4 := by
    simpa using hdel ⟨3, by decide⟩ (by decide) (by decide)
  obtain ⟨_, ⟨K, b, s, h, hm⟩, _⟩ :=
    genicPrf_four_exponent_four_matches_order_passes_but_five_separates
  let ν := piecewiseSize K b s
  have hν : IsSizeFunction ν := isSizeFunction_piecewiseSize h
  have hI := (integral_exp_neg_cumIntensity_piecewiseSize h (show (0 : ℝ) < 1 by norm_num)).1
  simp only [one_mul] at hI
  obtain ⟨h₁, h₂, h₃⟩ := variableSizeMarkedLaw_four_bin_formulas hν hI (1 : ℝ≥0)
  simp only [NNReal.coe_one, one_mul] at h₁ h₂ h₃
  rw [hm 1 (by decide) (by decide)] at h₁
  rw [hm 2 (by decide) (by decide)] at h₂
  rw [hm 3 (by decide) (by decide)] at h₃
  have hB : 0 < B := by
    have he : B = clockLaplace ν 3 := by
      unfold B
      linarith only [hp₁, hp₃, h₁, h₃]
    rw [he]
    exact clockLaplace_pos_for_five hν hI (by norm_num)
  have hC : 0 < C := by
    have he : C = clockLaplace ν 6 := by
      unfold C
      linarith only [hp₁, hp₂, hp₃, h₁, h₂, h₃]
    rw [he]
    exact clockLaplace_pos_for_five hν hI (by norm_num)
  let r := (C / B) ^ (1 / 3 : ℝ)
  let q : ℝ := 7 / 8
  have hr : 0 < r := Real.rpow_pos_of_pos (div_pos hC hB) _
  have hq : 0 < q := by norm_num [q]
  have hcube : r ^ 3 = C / B := by
    unfold r
    rw [← Real.rpow_mul_natCast (div_pos hC hB).le]
    norm_num
  have hCq : C = B * r ^ 3 := by
    rw [hcube]
    field_simp
  have hnon : 0 ≤ 4 * q ^ 7 - 7 * q ^ 4 * r ^ 3 + 3 * r ^ 7 := by
    have he : 4 * q ^ 7 - 7 * q ^ 4 * r ^ 3 + 3 * r ^ 7 =
        (r - q) ^ 2 *
          (4 * q ^ 5 + 8 * q ^ 4 * r + 12 * q ^ 3 * r ^ 2 +
            9 * q ^ 2 * r ^ 3 + 6 * q * r ^ 4 + 3 * r ^ 5) := by ring
    rw [he]
    positivity
  have hne := genicPrf_four_five_tangent_negative
  change 4 * q ^ 7 * B - 7 * q ^ 4 * C + 3 * D < 0 at hne
  rw [hCq] at hne
  have hf := mul_nonneg hB.le hnon
  have hD : D < B * r ^ 7 := by
    linarith only [hf, hne, show
      B * (4 * q ^ 7 - 7 * q ^ 4 * r ^ 3 + 3 * r ^ 7) =
        4 * q ^ 7 * B - 7 * q ^ 4 * (B * r ^ 3) + 3 * (B * r ^ 7) by ring]
  calc
    B ^ 4 * D ^ 3 < B ^ 4 * (B * r ^ 7) ^ 3 := mul_lt_mul_of_pos_left
      ((show Odd (3 : ℕ) by decide).strictMono_pow hD) (pow_pos hB 4)
    _ = C ^ 7 := by rw [hCq]; ring

end Rhone.Statistics.Identifiability
