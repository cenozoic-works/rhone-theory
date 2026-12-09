module
public import Rhone.Statistics.SelectionInference.HoldingFisher
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
/-! # Fisher information in a first jump observed before a deadline -/

@[expose] public section
namespace Rhone.Statistics.CensoredHoldingFisher
open MeasureTheory ProbabilityTheory Rhone.Probability.FiniteDivergence
open Rhone.Statistics.HoldingFisher
open scoped BigOperators

noncomputable def censoredClockInformation (r : ℝ → ℝ) (θ H : ℝ) : ℝ :=
  Real.exp (-(r θ * H)) *
    (deriv (fun s => Real.log (Real.exp (-(r s * H)))) θ) ^ 2 +
  ∫ t in (0 : ℝ)..H, exponentialPDFReal (r θ) t *
    (deriv (fun s => Real.log (exponentialPDFReal (r s) t)) θ) ^ 2

noncomputable def censoredJumpHoldInformation {α : Type*} [Fintype α]
    (q : ℝ → FiniteLaw α) (r : ℝ → ℝ) (θ H : ℝ) : ℝ :=
  Real.exp (-(r θ * H)) *
    (deriv (fun s => Real.log (Real.exp (-(r s * H)))) θ) ^ 2 +
  ∑ a, (q θ).mass a * ∫ t in (0 : ℝ)..H, exponentialPDFReal (r θ) t *
    (deriv (fun s => Real.log (exponentialPDFReal (r s) t * (q s).mass a)) θ) ^ 2

theorem hasDerivAt_logPDF_nonneg
    {r : ℝ → ℝ} {dr θ : ℝ}
    (hr : 0 < r θ) (hd : HasDerivAt r dr θ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s => Real.log (exponentialPDFReal (r s) t))
      (holdingScore (r θ) dr t) θ := by
  have hp : ∀ᶠ s in nhds θ, 0 < r s := hd.continuousAt.eventually (lt_mem_nhds hr)
  apply (hasDerivAt_holdingLogLikelihood hr hd t).congr_of_eventuallyEq
  exact hp.mono fun s hs => (holdingLogLikelihood_eq_logPDF hs ht).symm

theorem hasDerivAt_logSurvival
    {r : ℝ → ℝ} {dr θ : ℝ}
    (hd : HasDerivAt r dr θ) (H : ℝ) :
    HasDerivAt (fun s => Real.log (Real.exp (-(r s * H)))) (-dr * H) θ := by
  convert! (hd.mul_const H).neg using 1
  · funext s
    simp [Real.log_exp]
  · ring

theorem hasDerivAt_jumpHoldLogDensity_nonneg
    {α : Type*} [Fintype α] (q : ℝ → FiniteLaw α)
    {r : ℝ → ℝ} {dr dq θ : ℝ} (a : α)
    (hr : 0 < r θ) (ha : 0 < (q θ).mass a)
    (hd : HasDerivAt r dr θ) (hq : HasDerivAt (fun s => (q s).mass a) dq θ)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s => Real.log (exponentialPDFReal (r s) t * (q s).mass a))
      (holdingScore (r θ) dr t + dq / (q θ).mass a) θ := by
  have hp : ∀ᶠ s in nhds θ, 0 < r s := hd.continuousAt.eventually (lt_mem_nhds hr)
  have hqp : ∀ᶠ s in nhds θ, 0 < (q s).mass a := hq.continuousAt.eventually (lt_mem_nhds ha)
  apply ((hasDerivAt_logPDF_nonneg hr hd ht).add (hq.log ha.ne')).congr_of_eventuallyEq
  filter_upwards [hp, hqp] with s hs hqs
  have he : exponentialPDFReal (r s) t = r s * Real.exp (-(r s * t)) := by
    simp [exponentialPDFReal, gammaPDFReal, ht, Real.Gamma_one]
  exact Real.log_mul (by rw [he]; positivity) hqs.ne' 

theorem integral_truncatedHoldingScore_add_sq
    {r H : ℝ} (hr : 0 < r) (hH : 0 ≤ H) (dr c : ℝ) :
    (∫ t in (0 : ℝ)..H, exponentialPDFReal r t * (holdingScore r dr t + c) ^ 2) =
      (dr / r) ^ 2 * (1 - (1 + (r * H) ^ 2) * Real.exp (-(r * H))) +
        2 * c * dr * H * Real.exp (-(r * H)) +
        c ^ 2 * (1 - Real.exp (-(r * H))) := by
  have he : (∫ t in (0 : ℝ)..H, exponentialPDFReal r t * (holdingScore r dr t + c) ^ 2) =
      ∫ t in (0 : ℝ)..H, r * Real.exp (-(r * t)) * (holdingScore r dr t + c) ^ 2 := by
    apply intervalIntegral.integral_congr
    intro t ht
    have hn : 0 ≤ t := (Set.uIcc_of_le hH ▸ ht).1
    simp [exponentialPDFReal, gammaPDFReal, hn, Real.Gamma_one]
  rw [he]
  let F : ℝ → ℝ := fun t => Real.exp (-(r * t)) *
    (-(dr / r) ^ 2 * (1 + (r * t) ^ 2) + 2 * c * dr * t - c ^ 2)
  have hF (t : ℝ) : HasDerivAt F
      (r * Real.exp (-(r * t)) * (holdingScore r dr t + c) ^ 2) t := by
    have he : HasDerivAt (fun u => Real.exp (-(r * u)))
        (-r * Real.exp (-(r * t))) t := by
      convert (Real.hasDerivAt_exp (-(r * t))).comp t
        (((hasDerivAt_id t).const_mul r).neg) using 1
      · funext u
        rfl
      · ring
    have hp : HasDerivAt
        (fun u => -(dr / r) ^ 2 * (1 + (r * u) ^ 2) + 2 * c * dr * u - c ^ 2)
        (-(dr / r) ^ 2 * (2 * (r * t) * r) + 2 * c * dr) t := by
      convert ((((((hasDerivAt_id t).const_mul r).pow 2).const_add 1).const_mul
        (-(dr / r) ^ 2)).add ((hasDerivAt_id t).const_mul (2 * c * dr))).sub_const
        (c ^ 2) using 1
      · funext u
        rfl
      · dsimp
        ring
    convert he.mul hp using 1
    unfold holdingScore
    field_simp [hr.ne']
    ring
  have hi : IntervalIntegrable
      (fun t => r * Real.exp (-(r * t)) * (holdingScore r dr t + c) ^ 2) volume 0 H :=
    (by unfold holdingScore; fun_prop : Continuous
      (fun t => r * Real.exp (-(r * t)) * (holdingScore r dr t + c) ^ 2)).intervalIntegrable 0 H
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t) hi]
  dsimp [F]
  simp only [mul_zero, neg_zero, Real.exp_zero, zero_pow (by decide : 2 ≠ 0),
    add_zero, mul_one]
  ring

theorem censoredClockInformation_eq
    {r : ℝ → ℝ} {dr θ : ℝ}
    (hr : 0 < r θ) (hd : HasDerivAt r dr θ) {H : ℝ} (hH : 0 ≤ H) :
    censoredClockInformation r θ H = (dr / r θ) ^ 2 * (1 - Real.exp (-(r θ * H))) := by
  have he : (∫ t in (0 : ℝ)..H, exponentialPDFReal (r θ) t *
      (deriv (fun s => Real.log (exponentialPDFReal (r s) t)) θ) ^ 2) =
      ∫ t in (0 : ℝ)..H, exponentialPDFReal (r θ) t * (holdingScore (r θ) dr t + 0) ^ 2 := by
    apply intervalIntegral.integral_congr
    intro t ht
    dsimp only
    rw [(hasDerivAt_logPDF_nonneg hr hd (Set.uIcc_of_le hH ▸ ht).1).deriv, add_zero]
  unfold censoredClockInformation
  rw [(hasDerivAt_logSurvival hd H).deriv, he,
    integral_truncatedHoldingScore_add_sq hr hH dr 0]
  field_simp [hr.ne']
  ring

theorem censoredClockInformation_zero
    (r : ℝ → ℝ) (θ : ℝ) :
    censoredClockInformation r θ 0 = 0 := by
  simp [censoredClockInformation]

theorem censoredJumpHoldInformation_eq
    {α : Type*} [Fintype α] (q : ℝ → FiniteLaw α)
    {r : ℝ → ℝ} {dr θ : ℝ} (dq : α → ℝ)
    (hr : 0 < r θ) (hd : HasDerivAt r dr θ)
    (hq : ∀ a, HasDerivAt (fun s => (q s).mass a) (dq a) θ) {H : ℝ} (hH : 0 ≤ H) :
    censoredJumpHoldInformation q r θ H =
      (1 - Real.exp (-(r θ * H))) * ((dr / r θ) ^ 2 +
        Rhone.Probability.Fisher.fisherScore (fun s a => (q s).mass a) θ) := by
  classical
  have hsumdiff : HasDerivAt (fun s => ∑ a, (q s).mass a) (∑ a, dq a) θ :=
    HasDerivAt.fun_sum fun a _ => hq a
  have hsumconst : HasDerivAt (fun _ : ℝ => (1 : ℝ)) (∑ a, dq a) θ := by
    simpa only [FiniteLaw.total] using hsumdiff
  have hsum : ∑ a, dq a = 0 := hsumconst.unique (hasDerivAt_const θ (1 : ℝ))
  let A := (dr / r θ) ^ 2 * (1 - (1 + (r θ * H) ^ 2) * Real.exp (-(r θ * H)))
  let B := 2 * dr * H * Real.exp (-(r θ * H))
  let P := 1 - Real.exp (-(r θ * H))
  have hterm (a : α) : (q θ).mass a * (∫ t in (0 : ℝ)..H,
      exponentialPDFReal (r θ) t *
        (deriv (fun s => Real.log (exponentialPDFReal (r s) t * (q s).mass a)) θ) ^ 2) =
        (q θ).mass a * A + B * dq a + P * ((dq a) ^ 2 / (q θ).mass a) := by
    by_cases hp : (q θ).mass a = 0
    · have hm : IsLocalMin (fun s => (q s).mass a) θ :=
        Filter.Eventually.of_forall fun s => by simpa [hp] using (q s).nonneg a
      have hdq : dq a = 0 := hm.hasDerivAt_eq_zero (hq a)
      simp [hp, hdq]
    have hpos : 0 < (q θ).mass a := lt_of_le_of_ne ((q θ).nonneg a) (Ne.symm hp)
    have he : (∫ t in (0 : ℝ)..H, exponentialPDFReal (r θ) t *
        (deriv (fun s => Real.log (exponentialPDFReal (r s) t * (q s).mass a)) θ) ^ 2) =
        ∫ t in (0 : ℝ)..H, exponentialPDFReal (r θ) t *
          (holdingScore (r θ) dr t + dq a / (q θ).mass a) ^ 2 := by
      apply intervalIntegral.integral_congr
      intro t ht
      dsimp only
      rw [(hasDerivAt_jumpHoldLogDensity_nonneg q a hr hpos hd (hq a)
        (Set.uIcc_of_le hH ▸ ht).1).deriv]
    rw [he, integral_truncatedHoldingScore_add_sq hr hH dr (dq a / (q θ).mass a)]
    dsimp [A, B, P]
    field_simp [hp, hr.ne']
  have hfi : Rhone.Probability.Fisher.fisherScore (fun s a => (q s).mass a) θ =
      ∑ a, (dq a) ^ 2 / (q θ).mass a := by
    unfold Rhone.Probability.Fisher.fisherScore
    exact Finset.sum_congr rfl fun a _ => by rw [(hq a).deriv]
  unfold censoredJumpHoldInformation
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, ← Finset.mul_sum, (q θ).total, hsum, ← hfi,
    (hasDerivAt_logSurvival hd H).deriv]
  dsimp [A, B, P]
  field_simp [hr.ne']
  ring

theorem censoredJumpHoldInformation_eq_completed
    {α : Type*} [Fintype α] (q : ℝ → FiniteLaw α)
    {r : ℝ → ℝ} {dr θ : ℝ} (dq : α → ℝ)
    (hr : 0 < r θ) (hd : HasDerivAt r dr θ)
    (hq : ∀ a, HasDerivAt (fun s => (q s).mass a) (dq a) θ) {H : ℝ} (hH : 0 ≤ H) :
    censoredJumpHoldInformation q r θ H =
      (1 - Real.exp (-(r θ * H))) * jumpHoldScoreInformation q r θ := by
  rw [censoredJumpHoldInformation_eq q dq hr hd hq hH,
    jumpHoldScoreInformation_eq q dq hr hd hq]

theorem censoredJumpHoldInformation_zero
    {α : Type*} [Fintype α]
    (q : ℝ → FiniteLaw α) (r : ℝ → ℝ) (θ : ℝ) :
    censoredJumpHoldInformation q r θ 0 = 0 := by
  simp [censoredJumpHoldInformation]

theorem censoredJumpHoldInformation_nonneg
    {α : Type*} [Fintype α] (q : ℝ → FiniteLaw α)
    {r : ℝ → ℝ} {dr θ : ℝ} (dq : α → ℝ)
    (hr : 0 < r θ) (hd : HasDerivAt r dr θ)
    (hq : ∀ a, HasDerivAt (fun s => (q s).mass a) (dq a) θ) {H : ℝ} (hH : 0 ≤ H) :
    0 ≤ censoredJumpHoldInformation q r θ H := by
  rw [censoredJumpHoldInformation_eq q dq hr hd hq hH]
  refine mul_nonneg (sub_nonneg.2 (Real.exp_le_one_iff.2 ?_)) ?_
  · exact neg_nonpos.2 (mul_nonneg hr.le hH)
  · exact add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun a _ =>
      div_nonneg (sq_nonneg _) ((q θ).nonneg a))

theorem censoredJumpHoldInformation_le_completed
    {α : Type*} [Fintype α] (q : ℝ → FiniteLaw α)
    {r : ℝ → ℝ} {dr θ : ℝ} (dq : α → ℝ)
    (hr : 0 < r θ) (hd : HasDerivAt r dr θ)
    (hq : ∀ a, HasDerivAt (fun s => (q s).mass a) (dq a) θ) {H : ℝ} (hH : 0 ≤ H) :
    censoredJumpHoldInformation q r θ H ≤ jumpHoldScoreInformation q r θ := by
  have hn : 0 ≤ jumpHoldScoreInformation q r θ := by
    rw [jumpHoldScoreInformation_eq q dq hr hd hq]
    exact add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun a _ =>
      div_nonneg (sq_nonneg _) ((q θ).nonneg a))
  rw [censoredJumpHoldInformation_eq_completed q dq hr hd hq hH]
  exact mul_le_of_le_one_left hn (sub_le_self _ (Real.exp_nonneg _))

theorem censoredJumpHoldInformation_mono
    {α : Type*} [Fintype α] (q : ℝ → FiniteLaw α)
    {r : ℝ → ℝ} {dr θ : ℝ} (dq : α → ℝ)
    (hr : 0 < r θ) (hd : HasDerivAt r dr θ)
    (hq : ∀ a, HasDerivAt (fun s => (q s).mass a) (dq a) θ) {H K : ℝ} (hH : 0 ≤ H) (hHK : H ≤ K) :
    censoredJumpHoldInformation q r θ H ≤ censoredJumpHoldInformation q r θ K := by
  have hn : 0 ≤ jumpHoldScoreInformation q r θ := by
    rw [jumpHoldScoreInformation_eq q dq hr hd hq]
    exact add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun a _ =>
      div_nonneg (sq_nonneg _) ((q θ).nonneg a))
  rw [censoredJumpHoldInformation_eq_completed q dq hr hd hq hH,
    censoredJumpHoldInformation_eq_completed q dq hr hd hq (hH.trans hHK)]
  apply mul_le_mul_of_nonneg_right _ hn
  exact sub_le_sub_left (Real.exp_le_exp.2 (neg_le_neg
    (mul_le_mul_of_nonneg_left hHK hr.le))) 1

theorem tendsto_censoredJumpHoldInformation
    {α : Type*} [Fintype α] (q : ℝ → FiniteLaw α)
    {r : ℝ → ℝ} {dr θ : ℝ} (dq : α → ℝ)
    (hr : 0 < r θ) (hd : HasDerivAt r dr θ)
    (hq : ∀ a, HasDerivAt (fun s => (q s).mass a) (dq a) θ) :
    Filter.Tendsto (fun H : ℝ => censoredJumpHoldInformation q r θ H)
      Filter.atTop (nhds (jumpHoldScoreInformation q r θ)) := by
  have he : Filter.Tendsto (fun H : ℝ => Real.exp (-(r θ * H)))
      Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp
      (Filter.tendsto_id.const_mul_atTop hr))
  have hl := ((tendsto_const_nhds (x := (1 : ℝ))).sub he).mul_const (jumpHoldScoreInformation q r θ)
  have hl' : Filter.Tendsto
      (fun H : ℝ => (1 - Real.exp (-(r θ * H))) * jumpHoldScoreInformation q r θ)
      Filter.atTop (nhds (jumpHoldScoreInformation q r θ)) := by simpa using hl
  apply hl'.congr'
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with H hH
  exact (censoredJumpHoldInformation_eq_completed q dq hr hd hq hH).symm

theorem censoredClockInformation_logScale
    {r : ℝ} (hr : 0 < r) (θ : ℝ) {H : ℝ} (hH : 0 ≤ H) :
    censoredClockInformation (fun s => r * Real.exp s) θ H =
      1 - Real.exp (-(r * Real.exp θ * H)) := by
  have hp : 0 < r * Real.exp θ := mul_pos hr (Real.exp_pos θ)
  rw [censoredClockInformation_eq (r := fun s => r * Real.exp s) (θ := θ) hp
    ((Real.hasDerivAt_exp θ).const_mul r) hH]
  simp [hp.ne']

end Rhone.Statistics.CensoredHoldingFisher
