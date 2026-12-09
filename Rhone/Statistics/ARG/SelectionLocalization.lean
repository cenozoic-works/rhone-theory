/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Statistics.EValues.CompositeNullBetting
public import Rhone.Statistics.EValues.BallEnclosure
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Certified ARG clade-coalescence selection, allele-age bounds, and demography-free betting -/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

namespace Rhone.Statistics.ARG.SelectionLocalization

open Rhone.Statistics.ObservationChannel
open Rhone.Statistics.DependenceBudget
open Rhone.Statistics.DependentPairedTest
open Rhone.Statistics.EValues

section CladeCoalescenceAndNeutralExchangeability

noncomputable def cladePairRate (k : ℕ) : ℝ :=
  (k : ℝ) * ((k : ℝ) - 1) / 2

theorem cladePairRate_pos {k : ℕ} (hk : 2 ≤ k) : 0 < cladePairRate k := by
  have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  unfold cladePairRate
  nlinarith

noncomputable def kingmanCladeMrcaMean (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 2 k, 1 / cladePairRate j

theorem kingmanCladeMrcaMean_eq {k : ℕ} (hk : 1 ≤ k) :
    kingmanCladeMrcaMean k = 2 * (1 - 1 / (k : ℝ)) := by
  induction k, hk using Nat.le_induction with
  | base =>
    simp [kingmanCladeMrcaMean]
  | succ m hm ih =>
    unfold kingmanCladeMrcaMean at ih ⊢
    have hIcc : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : m + 1 ∉ Finset.Icc 2 m := by simp
    rw [hIcc, Finset.sum_insert hnotmem, ih]
    have hm0 : (m : ℝ) ≠ 0 := by positivity
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    unfold cladePairRate
    push_cast
    field_simp [hm0, hm1]
    ring

noncomputable def selectedFreqTraj (x0 s t : ℝ) : ℝ :=
  x0 / (x0 + (1 - x0) * Real.exp (s * t))

theorem selectedFreqTraj_zero_time (x0 s : ℝ) :
    selectedFreqTraj x0 s 0 = x0 := by
  unfold selectedFreqTraj
  simp

theorem selectedFreqTraj_neutral (x0 t : ℝ) :
    selectedFreqTraj x0 0 t = x0 := by
  unfold selectedFreqTraj
  simp

private lemma selectedFreqTraj_denom_pos {x0 : ℝ} (hx0 : 0 < x0) (hx1 : x0 < 1) (s t : ℝ) :
    0 < x0 + (1 - x0) * Real.exp (s * t) :=
  add_pos hx0 (mul_pos (by linarith) (Real.exp_pos (s * t)))

theorem selectedFreqTraj_mem_Ioo {x0 : ℝ} (hx0 : 0 < x0) (hx1 : x0 < 1) (s t : ℝ) :
    0 < selectedFreqTraj x0 s t ∧ selectedFreqTraj x0 s t < 1 := by
  have hden := selectedFreqTraj_denom_pos hx0 hx1 s t
  have htail : 0 < (1 - x0) * Real.exp (s * t) :=
    mul_pos (by linarith) (Real.exp_pos (s * t))
  constructor
  · exact div_pos hx0 hden
  · exact (div_lt_one hden).mpr (by linarith)

theorem hasDerivAt_selectedFreqTraj {x0 : ℝ} (hx0 : 0 < x0) (hx1 : x0 < 1) (s t : ℝ) :
    HasDerivAt (fun u => selectedFreqTraj x0 s u)
      (-s * selectedFreqTraj x0 s t * (1 - selectedFreqTraj x0 s t)) t := by
  have hden_ne : x0 + (1 - x0) * Real.exp (s * t) ≠ 0 :=
    (selectedFreqTraj_denom_pos hx0 hx1 s t).ne'
  have hmul : HasDerivAt (fun u => s * u) s t := by
    simpa using (hasDerivAt_id t).const_mul s
  have hexp : HasDerivAt (fun u => Real.exp (s * u)) (Real.exp (s * t) * s) t :=
    hmul.exp
  have hden : HasDerivAt (fun u => x0 + (1 - x0) * Real.exp (s * u))
      ((1 - x0) * (Real.exp (s * t) * s)) t := by
    simpa using (hexp.const_mul (1 - x0)).const_add x0
  have hdiv := (hasDerivAt_const t x0).div hden hden_ne
  have heq :
      (0 * (x0 + (1 - x0) * Real.exp (s * t)) - x0 * ((1 - x0) * (Real.exp (s * t) * s))) /
          (x0 + (1 - x0) * Real.exp (s * t)) ^ 2 =
        -s * selectedFreqTraj x0 s t * (1 - selectedFreqTraj x0 s t) := by
    unfold selectedFreqTraj
    field_simp [hden_ne]
    ring
  rw [heq] at hdiv
  exact hdiv

theorem selectedFreqTraj_strictAnti_in_s {x0 s1 s2 t : ℝ} (hx0 : 0 < x0) (hx1 : x0 < 1)
    (ht : 0 < t) (hs : s1 < s2) :
    selectedFreqTraj x0 s2 t < selectedFreqTraj x0 s1 t := by
  have hden1 := selectedFreqTraj_denom_pos hx0 hx1 s1 t
  have hexp : Real.exp (s1 * t) < Real.exp (s2 * t) :=
    Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right hs ht)
  have hden_lt : x0 + (1 - x0) * Real.exp (s1 * t) < x0 + (1 - x0) * Real.exp (s2 * t) := by
    nlinarith
  exact div_lt_div_of_pos_left hx0 hden1 hden_lt

theorem selectedFreqTraj_lt_neutral {x0 s t : ℝ} (hx0 : 0 < x0) (hx1 : x0 < 1)
    (hs : 0 < s) (ht : 0 < t) :
    selectedFreqTraj x0 s t < x0 := by
  simpa [selectedFreqTraj_neutral] using selectedFreqTraj_strictAnti_in_s hx0 hx1 ht hs

noncomputable def derivedCladeHazard (k : ℕ) (x0 s : ℝ) (η : ℝ → ℝ) (t : ℝ) : ℝ :=
  cladePairRate k * η t / selectedFreqTraj x0 s t

noncomputable def ancestralCladeHazard (k : ℕ) (x0 s : ℝ) (η : ℝ → ℝ) (t : ℝ) : ℝ :=
  cladePairRate k * η t / (1 - selectedFreqTraj x0 s t)

theorem derivedCladeHazard_eq (k : ℕ) {x0 : ℝ} (hx0 : x0 ≠ 0) (s : ℝ) (η : ℝ → ℝ) (t : ℝ) :
    derivedCladeHazard k x0 s η t =
      cladePairRate k * η t * (1 + ((1 - x0) / x0) * Real.exp (s * t)) := by
  unfold derivedCladeHazard selectedFreqTraj
  field_simp [hx0]

theorem ancestralCladeHazard_eq (k : ℕ) {x0 : ℝ} (hx0 : 0 < x0) (hx1 : x0 < 1)
    (s : ℝ) (η : ℝ → ℝ) (t : ℝ) :
    ancestralCladeHazard k x0 s η t =
      cladePairRate k * η t * (1 + (x0 / (1 - x0)) * Real.exp (-(s * t))) := by
  have h1x : 1 - x0 ≠ 0 := by linarith
  have hden : x0 + (1 - x0) * Real.exp (s * t) ≠ 0 :=
    (selectedFreqTraj_denom_pos hx0 hx1 s t).ne'
  have hexp : Real.exp (s * t) ≠ 0 := (Real.exp_pos _).ne'
  unfold ancestralCladeHazard selectedFreqTraj
  rw [Real.exp_neg]
  field_simp [h1x, hden, hexp]
  ring

theorem neutral_clade_hazard_exchangeable (k : ℕ) (x0 : ℝ) (η : ℝ → ℝ) (t : ℝ) :
    derivedCladeHazard k x0 0 η t = cladePairRate k * η t / x0 ∧
    derivedCladeHazard k (1 / 2) 0 η t = ancestralCladeHazard k (1 / 2) 0 η t := by
  unfold derivedCladeHazard ancestralCladeHazard
  rw [selectedFreqTraj_neutral, selectedFreqTraj_neutral]
  constructor
  · rfl
  · norm_num

end CladeCoalescenceAndNeutralExchangeability

section IntegratedHazardAndCladeCompression

noncomputable def derivedTimeChange (x0 s : ℝ) (η : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, η u / selectedFreqTraj x0 s u

noncomputable def derivedCumHazard (k : ℕ) (x0 s : ℝ) (η : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, derivedCladeHazard k x0 s η u

noncomputable def derivedStepSurvival (k : ℕ) (x0 s : ℝ) (η : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-derivedCumHazard k x0 s η t)

noncomputable def derivedStepMeanWait (k : ℕ) (x0 s : ℝ) (η : ℝ → ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), derivedStepSurvival k x0 s η t

noncomputable def kingmanMrcaSurvival : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, _ => 0
  | 2, τ => Real.exp (-τ)
  | k + 3, τ =>
    let c := cladePairRate (k + 3)
    Real.exp (-c * τ) +
      c * Real.exp (-c * τ) *
        ∫ v in (0 : ℝ)..τ, Real.exp (c * v) * kingmanMrcaSurvival (k + 2) v

noncomputable def derivedMrcaSurvival (nD : ℕ) (x0 s : ℝ) (η : ℝ → ℝ) (t : ℝ) : ℝ :=
  kingmanMrcaSurvival nD (derivedTimeChange x0 s η t)

noncomputable def derivedMrcaMean (nD : ℕ) (x0 s : ℝ) (η : ℝ → ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), derivedMrcaSurvival nD x0 s η t

private lemma div_selectedFreqTraj_eq {x0 : ℝ} (hx0 : x0 ≠ 0) (s : ℝ) (η : ℝ → ℝ) (t : ℝ) :
    η t / selectedFreqTraj x0 s t = η t * (1 + ((1 - x0) / x0) * Real.exp (s * t)) := by
  unfold selectedFreqTraj
  field_simp [hx0]

private lemma continuous_derivedTimeChangeIntegrand {x0 : ℝ} (hx0 : x0 ≠ 0) (s : ℝ)
    {η : ℝ → ℝ} (hη : Continuous η) :
    Continuous (fun u => η u / selectedFreqTraj x0 s u) := by
  have hfun : (fun u => η u / selectedFreqTraj x0 s u) =
      fun u => η u * (1 + ((1 - x0) / x0) * Real.exp (s * u)) := by
    funext u
    exact div_selectedFreqTraj_eq hx0 s η u
  rw [hfun]
  fun_prop

theorem derivedTimeChange_zero (x0 s : ℝ) (η : ℝ → ℝ) :
    derivedTimeChange x0 s η 0 = 0 := by
  unfold derivedTimeChange
  simp

theorem derivedTimeChange_const_neutral (x0 η0 t : ℝ) :
    derivedTimeChange x0 0 (fun _ => η0) t = (η0 / x0) * t := by
  unfold derivedTimeChange
  simp only [selectedFreqTraj_neutral, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  ring

theorem derivedCumHazard_eq_mul_timeChange (k : ℕ) (x0 s : ℝ) (η : ℝ → ℝ) (t : ℝ) :
    derivedCumHazard k x0 s η t = cladePairRate k * derivedTimeChange x0 s η t := by
  unfold derivedCumHazard derivedTimeChange derivedCladeHazard
  have hfun : (fun u => cladePairRate k * η u / selectedFreqTraj x0 s u) =
      fun u => cladePairRate k * (η u / selectedFreqTraj x0 s u) := by
    funext u
    ring
  rw [hfun, intervalIntegral.integral_const_mul]

theorem hasDerivAt_derivedTimeChange {x0 : ℝ} (hx0 : x0 ≠ 0) (s : ℝ)
    {η : ℝ → ℝ} (hη : Continuous η) (t : ℝ) :
    HasDerivAt (derivedTimeChange x0 s η) (η t / selectedFreqTraj x0 s t) t := by
  have hc := continuous_derivedTimeChangeIntegrand hx0 s hη
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter volume (𝓝 t)) hc.continuousAt

theorem continuous_derivedTimeChange {x0 : ℝ} (hx0 : x0 ≠ 0) (s : ℝ)
    {η : ℝ → ℝ} (hη : Continuous η) :
    Continuous (derivedTimeChange x0 s η) :=
  continuous_iff_continuousAt.mpr fun t =>
    (hasDerivAt_derivedTimeChange hx0 s hη t).continuousAt

theorem derivedTimeChange_nonneg {x0 s t : ℝ} (hx0 : 0 < x0) (hx1 : x0 < 1)
    {η : ℝ → ℝ} (hη_pos : ∀ u, 0 ≤ u → 0 < η u) (ht : 0 ≤ t) :
    0 ≤ derivedTimeChange x0 s η t := by
  unfold derivedTimeChange
  refine intervalIntegral.integral_nonneg ht fun u hu => ?_
  exact div_nonneg (hη_pos u hu.1).le (selectedFreqTraj_mem_Ioo hx0 hx1 s u).1.le

theorem derivedTimeChange_strictMono_in_s {x0 s1 s2 t : ℝ} (hx0 : 0 < x0) (hx1 : x0 < 1)
    {η : ℝ → ℝ} (hη_cont : Continuous η) (hη_pos : ∀ u, 0 ≤ u → 0 < η u)
    (hs : s1 < s2) (ht : 0 < t) :
    derivedTimeChange x0 s1 η t < derivedTimeChange x0 s2 η t := by
  unfold derivedTimeChange
  have hc1 := continuous_derivedTimeChangeIntegrand hx0.ne' s1 hη_cont
  have hc2 := continuous_derivedTimeChangeIntegrand hx0.ne' s2 hη_cont
  have hle : ∀ u ∈ Set.Ioc (0 : ℝ) t,
      η u / selectedFreqTraj x0 s1 u ≤ η u / selectedFreqTraj x0 s2 u := by
    intro u hu
    rw [div_selectedFreqTraj_eq hx0.ne' s1 η u, div_selectedFreqTraj_eq hx0.ne' s2 η u]
    have hηu : 0 < η u := hη_pos u hu.1.le
    have hfrac : 0 < (1 - x0) / x0 := div_pos (by linarith) hx0
    have hexp : Real.exp (s1 * u) ≤ Real.exp (s2 * u) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hs.le hu.1.le)
    exact mul_le_mul_of_nonneg_left
      (by linarith [mul_le_mul_of_nonneg_left hexp hfrac.le]) hηu.le
  have hlt : ∃ c ∈ Set.Icc (0 : ℝ) t,
      η c / selectedFreqTraj x0 s1 c < η c / selectedFreqTraj x0 s2 c := by
    refine ⟨t / 2, ⟨by linarith, by linarith⟩, ?_⟩
    rw [div_selectedFreqTraj_eq hx0.ne' s1 η (t / 2),
      div_selectedFreqTraj_eq hx0.ne' s2 η (t / 2)]
    have hηc : 0 < η (t / 2) := hη_pos (t / 2) (by linarith)
    have hfrac : 0 < (1 - x0) / x0 := div_pos (by linarith) hx0
    have hexp : Real.exp (s1 * (t / 2)) < Real.exp (s2 * (t / 2)) :=
      Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right hs (by linarith))
    exact mul_lt_mul_of_pos_left
      (by linarith [mul_lt_mul_of_pos_left hexp hfrac]) hηc
  exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt ht
    hc1.continuousOn hc2.continuousOn hle hlt

theorem derivedTimeChange_ge_linear {x0 s ηmin t : ℝ} (hx0 : 0 < x0) (hx1 : x0 < 1)
    (hs : 0 ≤ s) {η : ℝ → ℝ} (hη_cont : Continuous η) (hηmin : 0 < ηmin)
    (hη_ge : ∀ u, 0 ≤ u → ηmin ≤ η u) (ht : 0 ≤ t) :
    (ηmin / x0) * t ≤ derivedTimeChange x0 s η t := by
  have hconst : ∫ _ in (0 : ℝ)..t, ηmin / x0 = (ηmin / x0) * t := by
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    ring
  rw [← hconst]
  unfold derivedTimeChange
  refine intervalIntegral.integral_mono_on ht intervalIntegrable_const
    ((continuous_derivedTimeChangeIntegrand hx0.ne' s hη_cont).intervalIntegrable 0 t) ?_
  intro u hu
  rw [div_selectedFreqTraj_eq hx0.ne' s η u]
  have h1 : (1 : ℝ) ≤ Real.exp (s * u) := Real.one_le_exp (mul_nonneg hs hu.1)
  have h2 : 1 / x0 ≤ 1 + ((1 - x0) / x0) * Real.exp (s * u) := by
    have hfrac : 0 ≤ (1 - x0) / x0 := div_nonneg (by linarith) hx0.le
    have hsum : 1 / x0 = 1 + (1 - x0) / x0 := by
      field_simp [hx0.ne']
      ring
    nlinarith
  have h3 : ηmin ≤ η u := hη_ge u hu.1
  have h4 : ηmin / x0 = ηmin * (1 / x0) := by ring
  rw [h4]
  exact mul_le_mul h3 h2 (div_nonneg zero_le_one hx0.le) (lt_of_lt_of_le hηmin h3).le

private lemma continuous_derivedCladeHazard (k : ℕ) {x0 : ℝ} (hx0 : x0 ≠ 0) (s : ℝ)
    {η : ℝ → ℝ} (hη : Continuous η) :
    Continuous (derivedCladeHazard k x0 s η) := by
  have hfun : derivedCladeHazard k x0 s η =
      fun t => cladePairRate k * η t * (1 + ((1 - x0) / x0) * Real.exp (s * t)) := by
    funext t
    exact derivedCladeHazard_eq k hx0 s η t
  rw [hfun]
  fun_prop

private lemma continuous_ancestralCladeHazard (k : ℕ) {x0 : ℝ} (hx0 : 0 < x0) (hx1 : x0 < 1)
    (s : ℝ) {η : ℝ → ℝ} (hη : Continuous η) :
    Continuous (ancestralCladeHazard k x0 s η) := by
  have hfun : ancestralCladeHazard k x0 s η =
      fun t => cladePairRate k * η t * (1 + (x0 / (1 - x0)) * Real.exp (-(s * t))) := by
    funext t
    exact ancestralCladeHazard_eq k hx0 hx1 s η t
  rw [hfun]
  fun_prop

private lemma hasDerivAt_derivedCumHazard (k : ℕ) {x0 : ℝ} (hx0 : x0 ≠ 0) (s : ℝ)
    {η : ℝ → ℝ} (hη : Continuous η) (t : ℝ) :
    HasDerivAt (derivedCumHazard k x0 s η) (derivedCladeHazard k x0 s η t) t := by
  have hc := continuous_derivedCladeHazard k hx0 s hη
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter volume (𝓝 t)) hc.continuousAt

private lemma continuous_derivedStepSurvival (k : ℕ) {x0 : ℝ} (hx0 : x0 ≠ 0) (s : ℝ)
    {η : ℝ → ℝ} (hη : Continuous η) :
    Continuous (derivedStepSurvival k x0 s η) := by
  have hcum : Continuous (derivedCumHazard k x0 s η) :=
    continuous_iff_continuousAt.mpr fun t =>
      (hasDerivAt_derivedCumHazard k hx0 s hη t).continuousAt
  exact Real.continuous_exp.comp hcum.neg

private lemma integral_exp_mul {c : ℝ} (hc : c ≠ 0) (τ : ℝ) :
    ∫ v in (0 : ℝ)..τ, Real.exp (c * v) = (Real.exp (c * τ) - 1) / c := by
  let F : ℝ → ℝ := fun v => Real.exp (c * v) / c
  have hderiv : ∀ v ∈ Set.uIcc (0 : ℝ) τ, HasDerivAt F (Real.exp (c * v)) v := by
    intro v _
    have h1 : HasDerivAt (fun u : ℝ => c * u) c v := by
      simpa using (hasDerivAt_id v).const_mul c
    have h2 : HasDerivAt F (Real.exp (c * v) * c / c) v := h1.exp.div_const c
    have heq : Real.exp (c * v) * c / c = Real.exp (c * v) := mul_div_cancel_right₀ _ hc
    rwa [heq] at h2
  have hint : IntervalIntegrable (fun v : ℝ => Real.exp (c * v)) volume 0 τ :=
    (Continuous.intervalIntegrable (by fun_prop) 0 τ)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  rw [mul_zero, Real.exp_zero]
  ring

private lemma integrableOn_exp_neg_mul_Ioi {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ => Real.exp (-(c * t))) (Set.Ioi 0) := by
  let g : ℝ → ℝ := fun t => -(Real.exp (-(c * t))) / c
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt g (Real.exp (-(c * t))) t := by
    intro t _
    have h1 : HasDerivAt (fun u : ℝ => -(c * u)) (-c) t := by
      simpa [neg_mul] using (hasDerivAt_id t).const_mul (-c)
    have h2 : HasDerivAt (fun u : ℝ => Real.exp (-(c * u)))
        (Real.exp (-(c * t)) * (-c)) t := h1.exp
    have h3 : HasDerivAt g (-(Real.exp (-(c * t)) * (-c)) / c) t := h2.fun_neg.div_const c
    have heq : -(Real.exp (-(c * t)) * (-c)) / c = Real.exp (-(c * t)) := by
      field_simp [hc.ne']
    rwa [heq] at h3
  have htend : Tendsto g atTop (𝓝 0) := by
    have hmul : Tendsto (fun t : ℝ => c * t) atTop atTop :=
      Tendsto.const_mul_atTop hc tendsto_id
    have hneg : Tendsto (fun t : ℝ => -(c * t)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp hmul
    have hexp : Tendsto (fun t : ℝ => Real.exp (-(c * t))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hneg
    simpa [g] using hexp.neg.div_const c
  exact integrableOn_Ioi_deriv_of_nonneg' hderiv (fun t _ => (Real.exp_pos _).le) htend

private lemma integral_exp_neg_mul_Ioi {c : ℝ} (hc : 0 < c) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(c * t)) = 1 / c := by
  let g : ℝ → ℝ := fun t => -(Real.exp (-(c * t))) / c
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt g (Real.exp (-(c * t))) t := by
    intro t _
    have h1 : HasDerivAt (fun u : ℝ => -(c * u)) (-c) t := by
      simpa [neg_mul] using (hasDerivAt_id t).const_mul (-c)
    have h2 : HasDerivAt (fun u : ℝ => Real.exp (-(c * u)))
        (Real.exp (-(c * t)) * (-c)) t := h1.exp
    have h3 : HasDerivAt g (-(Real.exp (-(c * t)) * (-c)) / c) t := h2.fun_neg.div_const c
    have heq : -(Real.exp (-(c * t)) * (-c)) / c = Real.exp (-(c * t)) := by
      field_simp [hc.ne']
    rwa [heq] at h3
  have htend : Tendsto g atTop (𝓝 0) := by
    have hmul : Tendsto (fun t : ℝ => c * t) atTop atTop :=
      Tendsto.const_mul_atTop hc tendsto_id
    have hneg : Tendsto (fun t : ℝ => -(c * t)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp hmul
    have hexp : Tendsto (fun t : ℝ => Real.exp (-(c * t))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hneg
    simpa [g] using hexp.neg.div_const c
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv (fun t _ => (Real.exp_pos _).le) htend]
  simp [g]
  ring

theorem kingmanMrcaSurvival_two (τ : ℝ) :
    kingmanMrcaSurvival 2 τ = Real.exp (-τ) := rfl

theorem kingmanMrcaSurvival_three (τ : ℝ) :
    kingmanMrcaSurvival 3 τ = (3 / 2) * Real.exp (-τ) - (1 / 2) * Real.exp (-3 * τ) := by
  have hc : cladePairRate 3 = 3 := by
    unfold cladePairRate
    norm_num
  simp only [kingmanMrcaSurvival, hc]
  have hfun : (fun v : ℝ => Real.exp (3 * v) * Real.exp (-v)) = fun v : ℝ => Real.exp (2 * v) := by
    funext v
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hfun, integral_exp_mul (by norm_num : (2 : ℝ) ≠ 0) τ]
  have hprod : Real.exp (-(3 : ℝ) * τ) * Real.exp (2 * τ) = Real.exp (-τ) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hsplit :
      Real.exp (-(3 : ℝ) * τ) +
          3 * Real.exp (-(3 : ℝ) * τ) * ((Real.exp (2 * τ) - 1) / 2) =
        (3 / 2) * (Real.exp (-(3 : ℝ) * τ) * Real.exp (2 * τ)) -
          (1 / 2) * Real.exp (-(3 : ℝ) * τ) := by ring
  rw [hsplit, hprod]

theorem continuous_kingmanMrcaSurvival (nD : ℕ) :
    Continuous (kingmanMrcaSurvival nD) := by
  match nD with
  | 0 => exact continuous_const
  | 1 => exact continuous_const
  | 2 =>
    change Continuous (fun τ : ℝ => Real.exp (-τ))
    fun_prop
  | k + 3 =>
    have ih := continuous_kingmanMrcaSurvival (k + 2)
    let c := cladePairRate (k + 3)
    have hint_cont : Continuous (fun v : ℝ => Real.exp (c * v) * kingmanMrcaSurvival (k + 2) v) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul ih
    have hprim : Continuous (fun τ : ℝ =>
        ∫ v in (0 : ℝ)..τ, Real.exp (c * v) * kingmanMrcaSurvival (k + 2) v) :=
      intervalIntegral.continuous_primitive (fun a b => hint_cont.intervalIntegrable a b) 0
    have hexp : Continuous (fun τ : ℝ => Real.exp (-c * τ)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    exact hexp.add ((continuous_const.mul hexp).mul hprim)

theorem kingmanMrcaSurvival_zero {nD : ℕ} (hnD : 2 ≤ nD) :
    kingmanMrcaSurvival nD 0 = 1 := by
  match nD with
  | 0 => omega
  | 1 => omega
  | 2 => simp [kingmanMrcaSurvival]
  | k + 3 => simp [kingmanMrcaSurvival]

theorem kingmanMrcaSurvival_pos {nD : ℕ} (hnD : 2 ≤ nD) {τ : ℝ} (hτ : 0 ≤ τ) :
    0 < kingmanMrcaSurvival nD τ := by
  match nD with
  | 0 => omega
  | 1 => omega
  | 2 =>
    exact Real.exp_pos (-τ)
  | k + 3 =>
    have hc : 0 < cladePairRate (k + 3) := cladePairRate_pos (by omega)
    have hint : 0 ≤ ∫ v in (0 : ℝ)..τ,
        Real.exp (cladePairRate (k + 3) * v) * kingmanMrcaSurvival (k + 2) v := by
      refine intervalIntegral.integral_nonneg hτ fun v hv => ?_
      exact mul_nonneg (Real.exp_pos _).le (kingmanMrcaSurvival_pos (by omega) hv.1).le
    have h1 : 0 < Real.exp (-cladePairRate (k + 3) * τ) := Real.exp_pos _
    have h2 : 0 ≤ cladePairRate (k + 3) * Real.exp (-cladePairRate (k + 3) * τ) *
        ∫ v in (0 : ℝ)..τ, Real.exp (cladePairRate (k + 3) * v) *
          kingmanMrcaSurvival (k + 2) v :=
      mul_nonneg (mul_nonneg hc.le h1.le) hint
    simpa [kingmanMrcaSurvival] using add_pos_of_pos_of_nonneg h1 h2

theorem hasDerivAt_kingmanMrcaSurvival_succ (k : ℕ) (τ : ℝ) :
    HasDerivAt (kingmanMrcaSurvival (k + 3))
      (cladePairRate (k + 3) *
        (kingmanMrcaSurvival (k + 2) τ - kingmanMrcaSurvival (k + 3) τ)) τ := by
  let c := cladePairRate (k + 3)
  let f : ℝ → ℝ := fun v => Real.exp (c * v) * kingmanMrcaSurvival (k + 2) v
  let I : ℝ → ℝ := fun t => ∫ v in (0 : ℝ)..t, f v
  have hf_cont : Continuous f :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_kingmanMrcaSurvival (k + 2))
  have hI : HasDerivAt I (f τ) τ :=
    intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable 0 τ)
      (hf_cont.stronglyMeasurableAtFilter volume (𝓝 τ)) hf_cont.continuousAt
  have hexp : HasDerivAt (fun t : ℝ => Real.exp (-c * t)) (Real.exp (-c * τ) * (-c)) τ := by
    have hlin : HasDerivAt (fun t : ℝ => -c * t) (-c) τ := by
      simpa using (hasDerivAt_id τ).const_mul (-c)
    exact hlin.exp
  have hprod_deriv := (hexp.const_mul c).mul hI
  have hsum_deriv : HasDerivAt (kingmanMrcaSurvival (k + 3))
      (Real.exp (-c * τ) * (-c) +
        (c * (Real.exp (-c * τ) * (-c)) * I τ + c * Real.exp (-c * τ) * f τ)) τ :=
    hexp.add hprod_deriv
  have hexp_cancel : Real.exp (-c * τ) * Real.exp (c * τ) = 1 := by
    rw [← Real.exp_add]
    simp
  have heq :
      Real.exp (-c * τ) * (-c) +
          (c * (Real.exp (-c * τ) * (-c)) * I τ + c * Real.exp (-c * τ) * f τ) =
        c * (kingmanMrcaSurvival (k + 2) τ - kingmanMrcaSurvival (k + 3) τ) := by
    have hf_term : c * Real.exp (-c * τ) * f τ = c * kingmanMrcaSurvival (k + 2) τ := by
      dsimp only [f]
      calc
        c * Real.exp (-c * τ) * (Real.exp (c * τ) * kingmanMrcaSurvival (k + 2) τ)
          = c * (Real.exp (-c * τ) * Real.exp (c * τ)) * kingmanMrcaSurvival (k + 2) τ := by ring
        _ = c * kingmanMrcaSurvival (k + 2) τ := by rw [hexp_cancel, mul_one]
    rw [hf_term]
    change Real.exp (-c * τ) * (-c) +
        (c * (Real.exp (-c * τ) * (-c)) * I τ + c * kingmanMrcaSurvival (k + 2) τ) =
      c * (kingmanMrcaSurvival (k + 2) τ - (Real.exp (-c * τ) + c * Real.exp (-c * τ) * I τ))
    ring
  rwa [heq] at hsum_deriv

private lemma kingmanMrcaSurvival_lt_succ_of_strictAnti {k : ℕ}
    (hanti : StrictAntiOn (kingmanMrcaSurvival (k + 2)) (Set.Ici 0)) {τ : ℝ} (hτ : 0 < τ) :
    kingmanMrcaSurvival (k + 2) τ < kingmanMrcaSurvival (k + 3) τ := by
  let c := cladePairRate (k + 3)
  let S := kingmanMrcaSurvival (k + 2)
  have hc : 0 < c := cladePairRate_pos (by omega)
  have hexp_int : ∫ v in (0 : ℝ)..τ, Real.exp (c * v) = (Real.exp (c * τ) - 1) / c :=
    integral_exp_mul hc.ne' τ
  have hconst_int : ∫ v in (0 : ℝ)..τ, Real.exp (c * v) * S τ =
      ((Real.exp (c * τ) - 1) / c) * S τ := by
    rw [intervalIntegral.integral_mul_const, hexp_int]
  have hsub_int :
      (∫ v in (0 : ℝ)..τ, Real.exp (c * v) * S v) -
        (∫ v in (0 : ℝ)..τ, Real.exp (c * v) * S τ) =
      ∫ v in (0 : ℝ)..τ, Real.exp (c * v) * (S v - S τ) := by
    rw [← intervalIntegral.integral_sub]
    · refine intervalIntegral.integral_congr fun v _ => by ring
    · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (continuous_kingmanMrcaSurvival (k + 2))).intervalIntegrable 0 τ
    · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        continuous_const).intervalIntegrable 0 τ
  have hexp_cancel : Real.exp (-c * τ) * Real.exp (c * τ) = 1 := by
    rw [← Real.exp_add]
    simp
  have hdiff_eq :
      kingmanMrcaSurvival (k + 3) τ - S τ =
        Real.exp (-c * τ) * (1 - S τ) +
          c * Real.exp (-c * τ) * ∫ v in (0 : ℝ)..τ, Real.exp (c * v) * (S v - S τ) := by
    rw [← hsub_int, hconst_int]
    change Real.exp (-c * τ) +
        c * Real.exp (-c * τ) * (∫ v in (0 : ℝ)..τ, Real.exp (c * v) * S v) - S τ =
      Real.exp (-c * τ) * (1 - S τ) +
        c * Real.exp (-c * τ) *
          ((∫ v in (0 : ℝ)..τ, Real.exp (c * v) * S v) - ((Real.exp (c * τ) - 1) / c) * S τ)
    have hmul_c : c * Real.exp (-c * τ) * (((Real.exp (c * τ) - 1) / c) * S τ) =
        (1 - Real.exp (-c * τ)) * S τ := by
      calc
        c * Real.exp (-c * τ) * (((Real.exp (c * τ) - 1) / c) * S τ)
          = (c / c) * (Real.exp (-c * τ) * Real.exp (c * τ) - Real.exp (-c * τ)) * S τ := by ring
        _ = (1 - Real.exp (-c * τ)) * S τ := by rw [div_self hc.ne', hexp_cancel, one_mul]
    linarith [hmul_c]
  have hS_lt_one : S τ < 1 := by
    have h0 : S 0 = 1 := kingmanMrcaSurvival_zero (by omega)
    rw [← h0]
    exact hanti (Set.mem_Ici.mpr le_rfl) hτ.le hτ
  have hfirst : 0 < Real.exp (-c * τ) * (1 - S τ) :=
    mul_pos (Real.exp_pos _) (sub_pos.mpr hS_lt_one)
  have hsecond : 0 ≤ c * Real.exp (-c * τ) *
      ∫ v in (0 : ℝ)..τ, Real.exp (c * v) * (S v - S τ) := by
    refine mul_nonneg (mul_nonneg hc.le (Real.exp_pos _).le) ?_
    refine intervalIntegral.integral_nonneg hτ.le fun v hv => ?_
    have hle : S τ ≤ S v := by
      rcases eq_or_lt_of_le hv.2 with rfl | hlt
      · exact le_rfl
      · exact (hanti hv.1 hτ.le hlt).le
    exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hle)
  change S τ < kingmanMrcaSurvival (k + 3) τ
  linarith

private lemma kingmanMrcaSurvival_strictAntiOn_add_two (k : ℕ) :
    StrictAntiOn (kingmanMrcaSurvival (k + 2)) (Set.Ici 0) := by
  induction k with
  | zero =>
    intro a _ b _ hab
    exact Real.exp_lt_exp.mpr (neg_lt_neg hab)
  | succ k ih =>
    refine strictAntiOn_of_deriv_neg (convex_Ici 0)
      (continuous_kingmanMrcaSurvival (k + 3)).continuousOn ?_
    intro x hx
    rw [interior_Ici] at hx
    rw [(hasDerivAt_kingmanMrcaSurvival_succ k x).deriv]
    have hc : 0 < cladePairRate (k + 3) := cladePairRate_pos (by omega)
    have hlt := kingmanMrcaSurvival_lt_succ_of_strictAnti ih hx
    exact mul_neg_of_pos_of_neg hc (sub_neg.mpr hlt)

theorem kingmanMrcaSurvival_strictAntiOn {nD : ℕ} (hnD : 2 ≤ nD) :
    StrictAntiOn (kingmanMrcaSurvival nD) (Set.Ici 0) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hnD
  exact kingmanMrcaSurvival_strictAntiOn_add_two k

theorem kingmanMrcaSurvival_lt_succ (k : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    kingmanMrcaSurvival (k + 2) τ < kingmanMrcaSurvival (k + 3) τ :=
  kingmanMrcaSurvival_lt_succ_of_strictAnti (kingmanMrcaSurvival_strictAntiOn_add_two k) hτ

theorem kingmanMrcaSurvival_le_exp_bound {nD : ℕ} (hnD : 2 ≤ nD) :
    ∃ C > 0, ∀ τ, 0 ≤ τ → kingmanMrcaSurvival nD τ ≤ C * Real.exp (-τ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hnD
  induction k with
  | zero =>
    refine ⟨1, one_pos, fun τ _ => ?_⟩
    simp [kingmanMrcaSurvival]
  | succ k ih =>
    rcases ih (by omega) with ⟨C, hC, hbound⟩
    let c := cladePairRate (k + 3)
    have hc_ge3 : (3 : ℝ) ≤ c := by
      have hk : (3 : ℝ) ≤ ((k + 3 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ k + 3 by omega)
      dsimp only [c, cladePairRate]
      nlinarith
    have hc_pos : 0 < c := by linarith
    have hcm1_pos : 0 < c - 1 := by linarith
    refine ⟨1 + C * (c / (c - 1)), by positivity, fun τ hτ => ?_⟩
    have hint_le :
        ∫ v in (0 : ℝ)..τ, Real.exp (c * v) * kingmanMrcaSurvival (k + 2) v ≤
          C * ((Real.exp ((c - 1) * τ) - 1) / (c - 1)) := by
      have h1 :
          ∫ v in (0 : ℝ)..τ, Real.exp (c * v) * kingmanMrcaSurvival (k + 2) v ≤
            ∫ v in (0 : ℝ)..τ, Real.exp (c * v) * (C * Real.exp (-v)) := by
        refine intervalIntegral.integral_mono_on hτ ?_ ?_ fun v hv => ?_
        · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
            (continuous_kingmanMrcaSurvival (k + 2))).intervalIntegrable 0 τ
        · exact (Continuous.intervalIntegrable (by fun_prop) 0 τ)
        · exact mul_le_mul_of_nonneg_left (hbound v hv.1) (Real.exp_pos _).le
      have h2 :
          ∫ v in (0 : ℝ)..τ, Real.exp (c * v) * (C * Real.exp (-v)) =
            C * ∫ v in (0 : ℝ)..τ, Real.exp ((c - 1) * v) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun v _ => ?_
        have hexp : Real.exp (c * v) * Real.exp (-v) = Real.exp ((c - 1) * v) := by
          rw [← Real.exp_add]
          congr 1
          ring
        calc
          Real.exp (c * v) * (C * Real.exp (-v))
            = C * (Real.exp (c * v) * Real.exp (-v)) := by ring
          _ = C * Real.exp ((c - 1) * v) := by rw [hexp]
      rw [h2, integral_exp_mul hcm1_pos.ne' τ] at h1
      exact h1
    have hterm1 : Real.exp (-c * τ) ≤ Real.exp (-τ) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hfrac_le : (Real.exp ((c - 1) * τ) - 1) / (c - 1) ≤ Real.exp ((c - 1) * τ) / (c - 1) :=
      div_le_div_of_nonneg_right (by linarith) hcm1_pos.le
    have hprod_exp : Real.exp (-c * τ) * Real.exp ((c - 1) * τ) = Real.exp (-τ) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hterm2 :
        c * Real.exp (-c * τ) *
            ∫ v in (0 : ℝ)..τ, Real.exp (c * v) * kingmanMrcaSurvival (k + 2) v ≤
          C * (c / (c - 1)) * Real.exp (-τ) := by
      calc
        c * Real.exp (-c * τ) *
            ∫ v in (0 : ℝ)..τ, Real.exp (c * v) * kingmanMrcaSurvival (k + 2) v
          ≤ c * Real.exp (-c * τ) * (C * ((Real.exp ((c - 1) * τ) - 1) / (c - 1))) :=
              mul_le_mul_of_nonneg_left hint_le (mul_nonneg hc_pos.le (Real.exp_pos _).le)
        _ ≤ c * Real.exp (-c * τ) * (C * (Real.exp ((c - 1) * τ) / (c - 1))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfrac_le hC.le)
                (mul_nonneg hc_pos.le (Real.exp_pos _).le)
        _ = C * (c / (c - 1)) * (Real.exp (-c * τ) * Real.exp ((c - 1) * τ)) := by ring
        _ = C * (c / (c - 1)) * Real.exp (-τ) := by rw [hprod_exp]
    change Real.exp (-c * τ) +
        c * Real.exp (-c * τ) *
          ∫ v in (0 : ℝ)..τ, Real.exp (c * v) * kingmanMrcaSurvival (k + 2) v ≤
      (1 + C * (c / (c - 1))) * Real.exp (-τ)
    linarith

theorem integrableOn_kingmanMrcaSurvival {nD : ℕ} (hnD : 2 ≤ nD) :
    IntegrableOn (kingmanMrcaSurvival nD) (Set.Ioi 0) := by
  rcases kingmanMrcaSurvival_le_exp_bound hnD with ⟨C, _, hbound⟩
  have hdom : IntegrableOn (fun τ : ℝ => C * Real.exp (-(1 * τ))) (Set.Ioi 0) :=
    (integrableOn_exp_neg_mul_Ioi one_pos).const_mul C
  refine hdom.mono' (continuous_kingmanMrcaSurvival nD).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
  rw [Real.norm_eq_abs, abs_of_pos (kingmanMrcaSurvival_pos hnD hτ.out.le), one_mul]
  exact hbound τ hτ.out.le

private lemma tendsto_kingmanMrcaSurvival_atTop {nD : ℕ} (hnD : 2 ≤ nD) :
    Tendsto (kingmanMrcaSurvival nD) atTop (𝓝 0) := by
  rcases kingmanMrcaSurvival_le_exp_bound hnD with ⟨C, _, hbound⟩
  have hexp : Tendsto (fun τ : ℝ => C * Real.exp (-τ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun τ : ℝ => Real.exp (-τ)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    simpa using h1.const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ hτ
    exact (kingmanMrcaSurvival_pos hnD hτ).le
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ hτ
    exact hbound τ hτ

theorem integral_kingmanMrcaSurvival_Ioi {nD : ℕ} (hnD : 1 ≤ nD) :
    ∫ τ in Set.Ioi (0 : ℝ), kingmanMrcaSurvival nD τ = kingmanCladeMrcaMean nD := by
  induction nD, hnD using Nat.le_induction with
  | base =>
    simp [kingmanMrcaSurvival, kingmanCladeMrcaMean]
  | succ m hm ih =>
    cases m with
    | zero => omega
    | succ k =>
      cases k with
      | zero =>
        have h1 : (fun τ : ℝ => kingmanMrcaSurvival 2 τ) =
            fun τ : ℝ => Real.exp (-(1 * τ)) := by
          funext τ
          simp [kingmanMrcaSurvival]
        rw [h1, integral_exp_neg_mul_Ioi one_pos]
        unfold kingmanCladeMrcaMean cladePairRate
        norm_num
      | succ j =>
        let c := cladePairRate (j + 3)
        have hc : 0 < c := cladePairRate_pos (by omega)
        let g : ℝ → ℝ := fun τ => -(kingmanMrcaSurvival (j + 3) τ) / c
        have hderiv : ∀ τ ∈ Set.Ici (0 : ℝ),
            HasDerivAt g (kingmanMrcaSurvival (j + 3) τ - kingmanMrcaSurvival (j + 2) τ) τ := by
          intro τ _
          have h1 := (hasDerivAt_kingmanMrcaSurvival_succ j τ).fun_neg.div_const c
          have heq :
              -(c * (kingmanMrcaSurvival (j + 2) τ - kingmanMrcaSurvival (j + 3) τ)) / c =
                kingmanMrcaSurvival (j + 3) τ - kingmanMrcaSurvival (j + 2) τ := by
            field_simp [hc.ne']
            ring
          rwa [heq] at h1
        have hnonneg : ∀ τ ∈ Set.Ioi (0 : ℝ),
            0 ≤ kingmanMrcaSurvival (j + 3) τ - kingmanMrcaSurvival (j + 2) τ := by
          intro τ hτ
          exact sub_nonneg.mpr (kingmanMrcaSurvival_lt_succ j hτ).le
        have htend : Tendsto g atTop (𝓝 0) := by
          have h0 := tendsto_kingmanMrcaSurvival_atTop (show 2 ≤ j + 3 by omega)
          simpa [g] using h0.neg.div_const c
        have hdiff_val :
            ∫ τ in Set.Ioi (0 : ℝ),
                (kingmanMrcaSurvival (j + 3) τ - kingmanMrcaSurvival (j + 2) τ) = 1 / c := by
          rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg htend]
          dsimp only [g]
          rw [kingmanMrcaSurvival_zero (by omega)]
          ring
        have hint3 := integrableOn_kingmanMrcaSurvival (show 2 ≤ j + 3 by omega)
        have hint2 := integrableOn_kingmanMrcaSurvival (show 2 ≤ j + 2 by omega)
        rw [integral_sub hint3 hint2] at hdiff_val
        have hIcc : Finset.Icc 2 (j + 3) = insert (j + 3) (Finset.Icc 2 (j + 2)) := by
          ext r
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        have hmean : kingmanCladeMrcaMean (j + 3) = kingmanCladeMrcaMean (j + 2) + 1 / c := by
          unfold kingmanCladeMrcaMean
          rw [hIcc, Finset.sum_insert (by simp)]
          dsimp only [c]
          ring
        linarith

theorem derivedMrcaSurvival_two_eq (x0 s : ℝ) (η : ℝ → ℝ) (t : ℝ) :
    derivedMrcaSurvival 2 x0 s η t = derivedStepSurvival 2 x0 s η t := by
  unfold derivedMrcaSurvival derivedStepSurvival
  rw [kingmanMrcaSurvival_two, derivedCumHazard_eq_mul_timeChange]
  have hc2 : cladePairRate 2 = 1 := by
    unfold cladePairRate
    norm_num
  rw [hc2, one_mul]

theorem derivedMrcaSurvival_strictAnti_in_s {nD : ℕ} (hnD : 2 ≤ nD) {x0 s1 s2 t : ℝ}
    (hx0 : 0 < x0) (hx1 : x0 < 1) {η : ℝ → ℝ} (hη_cont : Continuous η)
    (hη_pos : ∀ u, 0 ≤ u → 0 < η u) (hs : s1 < s2) (ht : 0 < t) :
    derivedMrcaSurvival nD x0 s2 η t < derivedMrcaSurvival nD x0 s1 η t := by
  unfold derivedMrcaSurvival
  have h1 : 0 ≤ derivedTimeChange x0 s1 η t := derivedTimeChange_nonneg hx0 hx1 hη_pos ht.le
  have h2 : 0 ≤ derivedTimeChange x0 s2 η t := derivedTimeChange_nonneg hx0 hx1 hη_pos ht.le
  have hlt : derivedTimeChange x0 s1 η t < derivedTimeChange x0 s2 η t :=
    derivedTimeChange_strictMono_in_s hx0 hx1 hη_cont hη_pos hs ht
  exact kingmanMrcaSurvival_strictAntiOn hnD h1 h2 hlt

theorem integrableOn_derivedMrcaSurvival {nD : ℕ} (hnD : 2 ≤ nD) {x0 s ηmin : ℝ}
    (hx0 : 0 < x0) (hx1 : x0 < 1) (hs : 0 ≤ s) {η : ℝ → ℝ} (hη_cont : Continuous η)
    (hηmin : 0 < ηmin) (hη_ge : ∀ u, 0 ≤ u → ηmin ≤ η u) :
    IntegrableOn (derivedMrcaSurvival nD x0 s η) (Set.Ioi 0) := by
  have hη_pos : ∀ u, 0 ≤ u → 0 < η u := fun u hu => lt_of_lt_of_le hηmin (hη_ge u hu)
  rcases kingmanMrcaSurvival_le_exp_bound hnD with ⟨C, hC, hbound⟩
  let a : ℝ := ηmin / x0
  have ha : 0 < a := div_pos hηmin hx0
  have hdom : IntegrableOn (fun t : ℝ => C * Real.exp (-(a * t))) (Set.Ioi 0) :=
    (integrableOn_exp_neg_mul_Ioi ha).const_mul C
  have hcont : Continuous (derivedMrcaSurvival nD x0 s η) :=
    (continuous_kingmanMrcaSurvival nD).comp (continuous_derivedTimeChange hx0.ne' s hη_cont)
  refine hdom.mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have htc_nn : 0 ≤ derivedTimeChange x0 s η t :=
    derivedTimeChange_nonneg hx0 hx1 hη_pos ht.out.le
  have hsurv_pos : 0 < derivedMrcaSurvival nD x0 s η t :=
    kingmanMrcaSurvival_pos hnD htc_nn
  rw [Real.norm_eq_abs, abs_of_pos hsurv_pos]
  have htc_ge : a * t ≤ derivedTimeChange x0 s η t :=
    derivedTimeChange_ge_linear hx0 hx1 hs hη_cont hηmin hη_ge ht.out.le
  calc
    derivedMrcaSurvival nD x0 s η t
      ≤ C * Real.exp (-derivedTimeChange x0 s η t) := hbound _ htc_nn
    _ ≤ C * Real.exp (-(a * t)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg htc_ge)) hC.le

theorem derivedCumHazard_const_neutral (k : ℕ) (x0 η0 t : ℝ) :
    derivedCumHazard k x0 0 (fun _ => η0) t = cladePairRate k * η0 / x0 * t := by
  unfold derivedCumHazard derivedCladeHazard
  simp only [selectedFreqTraj_neutral, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  ring

theorem derivedCumHazard_const_selected (k : ℕ) {x0 s : ℝ} (hx0 : x0 ≠ 0) (hs : s ≠ 0)
    (η0 t : ℝ) :
    derivedCumHazard k x0 s (fun _ => η0) t =
      cladePairRate k * η0 * (t + ((1 - x0) / x0) * ((Real.exp (s * t) - 1) / s)) := by
  unfold derivedCumHazard
  let F : ℝ → ℝ := fun u =>
    cladePairRate k * η0 * (u + ((1 - x0) / x0) * (Real.exp (s * u) / s))
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt F (derivedCladeHazard k x0 s (fun _ => η0) u) u := by
    intro u _
    have h1 : HasDerivAt (fun v : ℝ => s * v) s u := by
      simpa using (hasDerivAt_id u).const_mul s
    have h2 : HasDerivAt (fun v : ℝ => Real.exp (s * v) / s)
        (Real.exp (s * u) * s / s) u := h1.exp.div_const s
    have h3 : HasDerivAt F
        (cladePairRate k * η0 * (1 + ((1 - x0) / x0) * (Real.exp (s * u) * s / s))) u :=
      ((hasDerivAt_id u).add (h2.const_mul ((1 - x0) / x0))).const_mul (cladePairRate k * η0)
    have heq : cladePairRate k * η0 * (1 + ((1 - x0) / x0) * (Real.exp (s * u) * s / s)) =
        derivedCladeHazard k x0 s (fun _ => η0) u := by
      rw [derivedCladeHazard_eq k hx0 s (fun _ => η0) u]
      field_simp [hs]
    rwa [heq] at h3
  have hint : IntervalIntegrable (derivedCladeHazard k x0 s (fun _ => η0)) volume 0 t :=
    (continuous_derivedCladeHazard k hx0 s continuous_const).intervalIntegrable 0 t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  rw [mul_zero, Real.exp_zero]
  ring

theorem derivedStepMeanWait_const_neutral {k : ℕ} (hk : 2 ≤ k) {x0 η0 : ℝ}
    (hx0 : 0 < x0) (hη0 : 0 < η0) :
    derivedStepMeanWait k x0 0 (fun _ => η0) = x0 / (cladePairRate k * η0) := by
  unfold derivedStepMeanWait derivedStepSurvival
  simp_rw [derivedCumHazard_const_neutral]
  have hc : 0 < cladePairRate k * η0 / x0 :=
    div_pos (mul_pos (cladePairRate_pos hk) hη0) hx0
  rw [integral_exp_neg_mul_Ioi hc]
  have hrate : cladePairRate k * η0 ≠ 0 := (mul_pos (cladePairRate_pos hk) hη0).ne'
  field_simp [hx0.ne', hrate]

theorem derivedMrcaMean_const_neutral {nD : ℕ} (hnD : 1 ≤ nD) {x0 η0 : ℝ}
    (hx0 : 0 < x0) (hη0 : 0 < η0) :
    derivedMrcaMean nD x0 0 (fun _ => η0) = 2 * (1 - 1 / (nD : ℝ)) * (x0 / η0) := by
  unfold derivedMrcaMean derivedMrcaSurvival
  simp_rw [derivedTimeChange_const_neutral]
  have ha : 0 < η0 / x0 := div_pos hη0 hx0
  rw [integral_comp_mul_left_Ioi (kingmanMrcaSurvival nD) 0 ha, mul_zero, smul_eq_mul,
    integral_kingmanMrcaSurvival_Ioi hnD, kingmanCladeMrcaMean_eq hnD, inv_div]
  ring

theorem derivedCumHazard_strictMono_in_s {k : ℕ} (hk : 2 ≤ k) {x0 s1 s2 t : ℝ}
    (hx0 : 0 < x0) (hx1 : x0 < 1) {η : ℝ → ℝ} (hη_cont : Continuous η)
    (hη_pos : ∀ u, 0 ≤ u → 0 < η u) (hs : s1 < s2) (ht : 0 < t) :
    derivedCumHazard k x0 s1 η t < derivedCumHazard k x0 s2 η t := by
  rw [derivedCumHazard_eq_mul_timeChange, derivedCumHazard_eq_mul_timeChange]
  exact mul_lt_mul_of_pos_left
    (derivedTimeChange_strictMono_in_s hx0 hx1 hη_cont hη_pos hs ht) (cladePairRate_pos hk)

theorem derivedStepSurvival_strictAnti_in_s {k : ℕ} (hk : 2 ≤ k) {x0 s1 s2 t : ℝ}
    (hx0 : 0 < x0) (hx1 : x0 < 1) {η : ℝ → ℝ} (hη_cont : Continuous η)
    (hη_pos : ∀ u, 0 ≤ u → 0 < η u) (hs : s1 < s2) (ht : 0 < t) :
    derivedStepSurvival k x0 s2 η t < derivedStepSurvival k x0 s1 η t :=
  Real.exp_lt_exp.mpr
    (neg_lt_neg (derivedCumHazard_strictMono_in_s hk hx0 hx1 hη_cont hη_pos hs ht))

theorem integrableOn_derivedStepSurvival {k : ℕ} (hk : 2 ≤ k) {x0 s ηmin : ℝ}
    (hx0 : 0 < x0) (hx1 : x0 < 1) (hs : 0 ≤ s) {η : ℝ → ℝ} (hη_cont : Continuous η)
    (hηmin : 0 < ηmin) (hη_ge : ∀ u, 0 ≤ u → ηmin ≤ η u) :
    IntegrableOn (derivedStepSurvival k x0 s η) (Set.Ioi 0) := by
  let c : ℝ := cladePairRate k * ηmin / x0
  have hc : 0 < c := div_pos (mul_pos (cladePairRate_pos hk) hηmin) hx0
  have hdom : IntegrableOn (fun t : ℝ => Real.exp (-(c * t))) (Set.Ioi 0) :=
    integrableOn_exp_neg_mul_Ioi hc
  have hmeas : AEStronglyMeasurable (derivedStepSurvival k x0 s η)
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (continuous_derivedStepSurvival k hx0.ne' s hη_cont).aestronglyMeasurable
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  unfold derivedStepSurvival
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  rw [derivedCumHazard_eq_mul_timeChange]
  have htc := derivedTimeChange_ge_linear hx0 hx1 hs hη_cont hηmin hη_ge ht.out.le
  have hmul := mul_le_mul_of_nonneg_left htc (cladePairRate_pos hk).le
  have hceq : c * t = cladePairRate k * ((ηmin / x0) * t) := by
    dsimp only [c]
    ring
  linarith

theorem derivedStepMeanWait_strictAnti_in_s {k : ℕ} (hk : 2 ≤ k) {x0 s1 s2 ηmin : ℝ}
    (hx0 : 0 < x0) (hx1 : x0 < 1) (hs1 : 0 ≤ s1) (hs : s1 < s2)
    {η : ℝ → ℝ} (hη_cont : Continuous η) (hηmin : 0 < ηmin)
    (hη_ge : ∀ u, 0 ≤ u → ηmin ≤ η u) :
    derivedStepMeanWait k x0 s2 η < derivedStepMeanWait k x0 s1 η := by
  have hη_pos : ∀ u, 0 ≤ u → 0 < η u := fun u hu => lt_of_lt_of_le hηmin (hη_ge u hu)
  have hint1 : IntegrableOn (derivedStepSurvival k x0 s1 η) (Set.Ioi 0) :=
    integrableOn_derivedStepSurvival hk hx0 hx1 hs1 hη_cont hηmin hη_ge
  have hint2 : IntegrableOn (derivedStepSurvival k x0 s2 η) (Set.Ioi 0) :=
    integrableOn_derivedStepSurvival hk hx0 hx1 (le_trans hs1 hs.le) hη_cont hηmin hη_ge
  have hdiff_int : IntegrableOn
      (fun t => derivedStepSurvival k x0 s1 η t - derivedStepSurvival k x0 s2 η t)
      (Set.Ioi 0) := hint1.sub hint2
  have hdiff_pos : ∀ t ∈ Set.Ioi (0 : ℝ),
      0 < derivedStepSurvival k x0 s1 η t - derivedStepSurvival k x0 s2 η t := by
    intro t ht
    exact sub_pos.mpr
      (derivedStepSurvival_strictAnti_in_s hk hx0 hx1 hη_cont hη_pos hs ht)
  have hdiff_nonneg : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      (fun t => derivedStepSurvival k x0 s1 η t - derivedStepSurvival k x0 s2 η t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (hdiff_pos t ht).le
  have hsupp : Function.support
      (fun t => derivedStepSurvival k x0 s1 η t - derivedStepSurvival k x0 s2 η t) ∩
      Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext t
    simp only [Set.mem_inter_iff, Function.mem_support, ne_eq, and_iff_right_iff_imp]
    intro ht
    exact (hdiff_pos t ht).ne'
  have hvol : 0 < volume (Set.Ioi (0 : ℝ)) := by
    rw [Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  have hint_pos : 0 < ∫ t in Set.Ioi (0 : ℝ),
      (derivedStepSurvival k x0 s1 η t - derivedStepSurvival k x0 s2 η t) := by
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae hdiff_nonneg hdiff_int, hsupp]
    exact hvol
  rw [integral_sub hint1 hint2] at hint_pos
  unfold derivedStepMeanWait
  linarith

theorem derived_mrca_strictAnti_in_s {nD : ℕ} (hnD : 2 ≤ nD) {x0 s1 s2 ηmin : ℝ}
    (hx0 : 0 < x0) (hx1 : x0 < 1) (hs1 : 0 ≤ s1) (hs : s1 < s2)
    {η : ℝ → ℝ} (hη_cont : Continuous η) (hηmin : 0 < ηmin)
    (hη_ge : ∀ u, 0 ≤ u → ηmin ≤ η u) :
    derivedMrcaMean nD x0 s2 η < derivedMrcaMean nD x0 s1 η := by
  have hη_pos : ∀ u, 0 ≤ u → 0 < η u := fun u hu => lt_of_lt_of_le hηmin (hη_ge u hu)
  have hint1 : IntegrableOn (derivedMrcaSurvival nD x0 s1 η) (Set.Ioi 0) :=
    integrableOn_derivedMrcaSurvival hnD hx0 hx1 hs1 hη_cont hηmin hη_ge
  have hint2 : IntegrableOn (derivedMrcaSurvival nD x0 s2 η) (Set.Ioi 0) :=
    integrableOn_derivedMrcaSurvival hnD hx0 hx1 (le_trans hs1 hs.le) hη_cont hηmin hη_ge
  have hdiff_int : IntegrableOn
      (fun t => derivedMrcaSurvival nD x0 s1 η t - derivedMrcaSurvival nD x0 s2 η t)
      (Set.Ioi 0) := hint1.sub hint2
  have hdiff_pos : ∀ t ∈ Set.Ioi (0 : ℝ),
      0 < derivedMrcaSurvival nD x0 s1 η t - derivedMrcaSurvival nD x0 s2 η t := by
    intro t ht
    exact sub_pos.mpr
      (derivedMrcaSurvival_strictAnti_in_s hnD hx0 hx1 hη_cont hη_pos hs ht)
  have hdiff_nonneg : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      (fun t => derivedMrcaSurvival nD x0 s1 η t - derivedMrcaSurvival nD x0 s2 η t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (hdiff_pos t ht).le
  have hsupp : Function.support
      (fun t => derivedMrcaSurvival nD x0 s1 η t - derivedMrcaSurvival nD x0 s2 η t) ∩
      Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext t
    simp only [Set.mem_inter_iff, Function.mem_support, ne_eq, and_iff_right_iff_imp]
    intro ht
    exact (hdiff_pos t ht).ne'
  have hvol : 0 < volume (Set.Ioi (0 : ℝ)) := by
    rw [Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  have hint_pos : 0 < ∫ t in Set.Ioi (0 : ℝ),
      (derivedMrcaSurvival nD x0 s1 η t - derivedMrcaSurvival nD x0 s2 η t) := by
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae hdiff_nonneg hdiff_int, hsupp]
    exact hvol
  rw [integral_sub hint1 hint2] at hint_pos
  unfold derivedMrcaMean
  linarith

theorem selected_clade_coalescence_compressed {nD : ℕ} (hnD : 2 ≤ nD) {x0 s ηmin : ℝ}
    (hx0 : 0 < x0) (hx1 : x0 < 1) (hs : 0 < s) {η : ℝ → ℝ} (hη_cont : Continuous η)
    (hηmin : 0 < ηmin) (hη_ge : ∀ u, 0 ≤ u → ηmin ≤ η u) :
    (∀ t, 0 < t →
      derivedMrcaSurvival nD x0 s η t < derivedMrcaSurvival nD x0 0 η t) ∧
    derivedMrcaMean nD x0 s η < derivedMrcaMean nD x0 0 η := by
  have hη_pos : ∀ u, 0 ≤ u → 0 < η u := fun u hu => lt_of_lt_of_le hηmin (hη_ge u hu)
  exact ⟨fun t ht => derivedMrcaSurvival_strictAnti_in_s hnD hx0 hx1 hη_cont hη_pos hs ht,
    derived_mrca_strictAnti_in_s hnD hx0 hx1 le_rfl hs hη_cont hηmin hη_ge⟩

end IntegratedHazardAndCladeCompression

section AlleleAgeBounds

noncomputable def uniformBranchLower (hD hP α : ℝ) : ℝ :=
  hD + (α / 2) * (hP - hD)

noncomputable def uniformBranchUpper (hD hP α : ℝ) : ℝ :=
  hP - (α / 2) * (hP - hD)

theorem alleleAge_uniform_branch_ci {hD hP α : ℝ} (hh : hD < hP)
    (hα0 : 0 < α) (hα1 : α < 1) :
    hD < uniformBranchLower hD hP α ∧
    uniformBranchLower hD hP α < uniformBranchUpper hD hP α ∧
    uniformBranchUpper hD hP α < hP ∧
    (1 / (hP - hD)) *
      ∫ _ in (uniformBranchLower hD hP α)..(uniformBranchUpper hD hP α), (1 : ℝ) = 1 - α := by
  have hdiff : hP - hD ≠ 0 := by linarith
  refine ⟨by unfold uniformBranchLower; nlinarith,
    by unfold uniformBranchLower uniformBranchUpper; nlinarith,
    by unfold uniformBranchUpper; nlinarith, ?_⟩
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]
  unfold uniformBranchLower uniformBranchUpper
  field_simp [hdiff]
  ring

noncomputable def expBranchLower (hD lamExt α : ℝ) : ℝ :=
  hD - Real.log (1 - α / 2) / lamExt

noncomputable def expBranchUpper (hD lamExt α : ℝ) : ℝ :=
  hD - Real.log (α / 2) / lamExt

theorem alleleAge_exp_branch_ci (hD : ℝ) {lamExt α : ℝ} (hlam : 0 < lamExt)
    (hα0 : 0 < α) (hα1 : α < 1) :
    hD < expBranchLower hD lamExt α ∧
    expBranchLower hD lamExt α < expBranchUpper hD lamExt α ∧
    ∫ u in (expBranchLower hD lamExt α - hD)..(expBranchUpper hD lamExt α - hD),
      lamExt * Real.exp (-lamExt * u) = 1 - α := by
  have hhalf_pos : 0 < α / 2 := by linarith
  have hcomp_pos : 0 < 1 - α / 2 := by linarith
  have hcomp_lt1 : 1 - α / 2 < 1 := by linarith
  have hlog_comp_neg : Real.log (1 - α / 2) < 0 := Real.log_neg hcomp_pos hcomp_lt1
  have hlog_lt : Real.log (α / 2) < Real.log (1 - α / 2) :=
    Real.log_lt_log hhalf_pos (by linarith)
  have hlo : hD < expBranchLower hD lamExt α := by
    unfold expBranchLower
    have hdiv : Real.log (1 - α / 2) / lamExt < 0 := div_neg_of_neg_of_pos hlog_comp_neg hlam
    linarith
  have hlohi : expBranchLower hD lamExt α < expBranchUpper hD lamExt α := by
    unfold expBranchLower expBranchUpper
    have hdiv : Real.log (α / 2) / lamExt < Real.log (1 - α / 2) / lamExt :=
      div_lt_div_of_pos_right hlog_lt hlam
    linarith
  refine ⟨hlo, hlohi, ?_⟩
  let F : ℝ → ℝ := fun u => -Real.exp (-lamExt * u)
  have hderiv : ∀ u ∈ Set.uIcc (expBranchLower hD lamExt α - hD)
      (expBranchUpper hD lamExt α - hD),
      HasDerivAt F (lamExt * Real.exp (-lamExt * u)) u := by
    intro u _
    have h1 : HasDerivAt (fun v : ℝ => -lamExt * v) (-lamExt) u := by
      simpa using (hasDerivAt_id u).const_mul (-lamExt)
    have h2 : HasDerivAt F (-(Real.exp (-lamExt * u) * (-lamExt))) u := h1.exp.neg
    have heq : -(Real.exp (-lamExt * u) * (-lamExt)) = lamExt * Real.exp (-lamExt * u) := by
      ring
    rwa [heq] at h2
  have hint : IntervalIntegrable (fun u : ℝ => lamExt * Real.exp (-lamExt * u)) volume
      (expBranchLower hD lamExt α - hD) (expBranchUpper hD lamExt α - hD) :=
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  unfold expBranchLower expBranchUpper
  have h1 : -lamExt * (hD - Real.log (α / 2) / lamExt - hD) = Real.log (α / 2) := by
    field_simp [hlam.ne']
    ring
  have h2 : -lamExt * (hD - Real.log (1 - α / 2) / lamExt - hD) = Real.log (1 - α / 2) := by
    field_simp [hlam.ne']
    ring
  rw [h1, h2, Real.exp_log hhalf_pos, Real.exp_log hcomp_pos]
  ring

noncomputable def selectionOriginationTime (x0 eps s : ℝ) : ℝ :=
  Real.log (x0 * (1 - eps) / (eps * (1 - x0))) / s

theorem selectedFreqTraj_at_originationTime {x0 eps s : ℝ} (heps : 0 < eps)
    (hxe : eps < x0) (hx1 : x0 < 1) (hs : 0 < s) :
    selectedFreqTraj x0 s (selectionOriginationTime x0 eps s) = eps := by
  unfold selectedFreqTraj selectionOriginationTime
  have harg : 0 < x0 * (1 - eps) / (eps * (1 - x0)) :=
    div_pos (mul_pos (lt_trans heps hxe) (by linarith)) (mul_pos heps (by linarith))
  have hmul : s * (Real.log (x0 * (1 - eps) / (eps * (1 - x0))) / s) =
      Real.log (x0 * (1 - eps) / (eps * (1 - x0))) := mul_div_cancel₀ _ hs.ne'
  rw [hmul, Real.exp_log harg]
  have hx0_ne : x0 ≠ 0 := (lt_trans heps hxe).ne'
  have h1x_ne : 1 - x0 ≠ 0 := by linarith
  field_simp [heps.ne', h1x_ne, hx0_ne]
  ring

theorem alleleAge_selection_origination_strictAnti_in_s {x0 eps s1 s2 : ℝ} (heps : 0 < eps)
    (hxe : eps < x0) (hx1 : x0 < 1) (hs1 : 0 < s1) (hs : s1 < s2) :
    selectionOriginationTime x0 eps s2 < selectionOriginationTime x0 eps s1 := by
  unfold selectionOriginationTime
  have hden : 0 < eps * (1 - x0) := mul_pos heps (by linarith)
  have hgt1 : 1 < x0 * (1 - eps) / (eps * (1 - x0)) := by
    rw [one_lt_div hden]
    nlinarith
  exact div_lt_div_of_pos_left (Real.log_pos hgt1) hs1 hs

end AlleleAgeBounds

section DemographyFreeCompetingClocksAndBetting

noncomputable def totalCladeCumHazard (kD kA : ℕ) (x0 s : ℝ) (η : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, (derivedCladeHazard kD x0 s η u + ancestralCladeHazard kA x0 s η u)

noncomputable def derivedFirstProb (kD kA : ℕ) (x0 s : ℝ) (η : ℝ → ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ),
    derivedCladeHazard kD x0 s η t * Real.exp (-totalCladeCumHazard kD kA x0 s η t)

noncomputable def neutralDerivedFirstProb (kD kA : ℕ) (x0 : ℝ) : ℝ :=
  (cladePairRate kD / x0) / (cladePairRate kD / x0 + cladePairRate kA / (1 - x0))

theorem neutralDerivedFirstProb_mem_Ioo {kD kA : ℕ} (hkD : 2 ≤ kD) (hkA : 2 ≤ kA)
    {x0 : ℝ} (hx0 : 0 < x0) (hx1 : x0 < 1) :
    0 < neutralDerivedFirstProb kD kA x0 ∧ neutralDerivedFirstProb kD kA x0 < 1 := by
  have hrD : 0 < cladePairRate kD / x0 := div_pos (cladePairRate_pos hkD) hx0
  have hrA : 0 < cladePairRate kA / (1 - x0) := div_pos (cladePairRate_pos hkA) (by linarith)
  unfold neutralDerivedFirstProb
  exact ⟨div_pos hrD (add_pos hrD hrA), (div_lt_one (add_pos hrD hrA)).mpr (by linarith)⟩

private lemma hasDerivAt_totalCladeCumHazard (kD kA : ℕ) {x0 : ℝ} (hx0 : 0 < x0) (hx1 : x0 < 1)
    (s : ℝ) {η : ℝ → ℝ} (hη : Continuous η) (t : ℝ) :
    HasDerivAt (totalCladeCumHazard kD kA x0 s η)
      (derivedCladeHazard kD x0 s η t + ancestralCladeHazard kA x0 s η t) t := by
  have hc : Continuous (fun u =>
      derivedCladeHazard kD x0 s η u + ancestralCladeHazard kA x0 s η u) :=
    (continuous_derivedCladeHazard kD hx0.ne' s hη).add
      (continuous_ancestralCladeHazard kA hx0 hx1 s hη)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter volume (𝓝 t)) hc.continuousAt

theorem clade_comp_prob_demography_free {kD kA : ℕ} (hkD : 2 ≤ kD) (hkA : 2 ≤ kA)
    {x0 : ℝ} (hx0 : 0 < x0) (hx1 : x0 < 1) {η : ℝ → ℝ} (hη_cont : Continuous η)
    (hη_pos : ∀ t, 0 ≤ t → 0 < η t)
    (hη_div : Tendsto (fun t => ∫ u in (0 : ℝ)..t, η u) atTop atTop) :
    derivedFirstProb kD kA x0 0 η = neutralDerivedFirstProb kD kA x0 := by
  let rD : ℝ := cladePairRate kD / x0
  let rA : ℝ := cladePairRate kA / (1 - x0)
  let R : ℝ := rD + rA
  have hrD : 0 < rD := div_pos (cladePairRate_pos hkD) hx0
  have hrA : 0 < rA := div_pos (cladePairRate_pos hkA) (by linarith)
  have hR : 0 < R := add_pos hrD hrA
  let H : ℝ → ℝ := fun t => ∫ u in (0 : ℝ)..t, η u
  have htot : ∀ t, totalCladeCumHazard kD kA x0 0 η t = R * H t := by
    intro t
    unfold totalCladeCumHazard derivedCladeHazard ancestralCladeHazard
    simp_rw [selectedFreqTraj_neutral]
    have hfun : (fun u => cladePairRate kD * η u / x0 + cladePairRate kA * η u / (1 - x0)) =
        fun u => R * η u := by
      funext u
      dsimp only [R, rD, rA]
      ring
    rw [hfun, intervalIntegral.integral_const_mul]
  let g : ℝ → ℝ := fun t => -(rD / R) * Real.exp (-totalCladeCumHazard kD kA x0 0 η t)
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt g
      (derivedCladeHazard kD x0 0 η t * Real.exp (-totalCladeCumHazard kD kA x0 0 η t)) t := by
    intro t _
    have h1 := hasDerivAt_totalCladeCumHazard kD kA hx0 hx1 0 hη_cont t
    have h2 := h1.fun_neg.exp.const_mul (-(rD / R))
    have heq : -(rD / R) * (Real.exp (-totalCladeCumHazard kD kA x0 0 η t) *
          -(derivedCladeHazard kD x0 0 η t + ancestralCladeHazard kA x0 0 η t)) =
        derivedCladeHazard kD x0 0 η t * Real.exp (-totalCladeCumHazard kD kA x0 0 η t) := by
      unfold derivedCladeHazard ancestralCladeHazard
      simp only [selectedFreqTraj_neutral]
      have hsum : cladePairRate kD * η t / x0 + cladePairRate kA * η t / (1 - x0) = R * η t := by
        dsimp only [R, rD, rA]
        ring
      have hD : cladePairRate kD * η t / x0 = rD * η t := by
        dsimp only [rD]
        ring
      rw [hsum, hD]
      field_simp [hR.ne']
    rwa [heq] at h2
  have hnonneg : ∀ t ∈ Set.Ioi (0 : ℝ),
      0 ≤ derivedCladeHazard kD x0 0 η t * Real.exp (-totalCladeCumHazard kD kA x0 0 η t) := by
    intro t ht
    unfold derivedCladeHazard
    rw [selectedFreqTraj_neutral]
    exact mul_nonneg (div_nonneg (mul_nonneg (cladePairRate_pos hkD).le (hη_pos t ht.out.le).le)
      hx0.le) (Real.exp_pos _).le
  have htend : Tendsto g atTop (𝓝 0) := by
    have h1 : Tendsto (fun t => R * H t) atTop atTop :=
      Tendsto.const_mul_atTop hR hη_div
    have h2 : Tendsto (fun t => -(R * H t)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp h1
    have h3 : Tendsto (fun t => Real.exp (-(R * H t))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp h2
    have h4 : Tendsto (fun t => -(rD / R) * Real.exp (-(R * H t))) atTop (𝓝 (-(rD / R) * 0)) :=
      h3.const_mul (-(rD / R))
    simpa [g, htot] using h4
  unfold derivedFirstProb
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg htend]
  dsimp only [g]
  have h0 : totalCladeCumHazard kD kA x0 0 η 0 = 0 := by
    unfold totalCladeCumHazard
    simp
  rw [h0]
  simp [neutralDerivedFirstProb, rD, rA, R]

theorem selected_clade_comp_prob_gt_neutral {kD kA : ℕ} (hkD : 2 ≤ kD) (hkA : 2 ≤ kA)
    {x0 s ηmin : ℝ} (hx0 : 0 < x0) (hx1 : x0 < 1) (hs : 0 < s)
    {η : ℝ → ℝ} (hη_cont : Continuous η) (hηmin : 0 < ηmin)
    (hη_ge : ∀ t, 0 ≤ t → ηmin ≤ η t) :
    neutralDerivedFirstProb kD kA x0 < derivedFirstProb kD kA x0 s η ∧
    derivedFirstProb kD kA x0 s η ≤ 1 := by
  let p0 : ℝ := neutralDerivedFirstProb kD kA x0
  let fD : ℝ → ℝ := fun t =>
    derivedCladeHazard kD x0 s η t * Real.exp (-totalCladeCumHazard kD kA x0 s η t)
  let fTot : ℝ → ℝ := fun t =>
    (derivedCladeHazard kD x0 s η t + ancestralCladeHazard kA x0 s η t) *
      Real.exp (-totalCladeCumHazard kD kA x0 s η t)
  let g : ℝ → ℝ := fun t => -Real.exp (-totalCladeCumHazard kD kA x0 s η t)
  have hη_pos : ∀ t, 0 ≤ t → 0 < η t := fun t ht => lt_of_lt_of_le hηmin (hη_ge t ht)
  have hD_pos : ∀ t, 0 ≤ t → 0 < derivedCladeHazard kD x0 s η t := by
    intro t ht
    unfold derivedCladeHazard
    exact div_pos (mul_pos (cladePairRate_pos hkD) (hη_pos t ht))
      (selectedFreqTraj_mem_Ioo hx0 hx1 s t).1
  have hA_pos : ∀ t, 0 ≤ t → 0 < ancestralCladeHazard kA x0 s η t := by
    intro t ht
    unfold ancestralCladeHazard
    exact div_pos (mul_pos (cladePairRate_pos hkA) (hη_pos t ht))
      (by linarith [(selectedFreqTraj_mem_Ioo hx0 hx1 s t).2])
  have hderiv_g : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt g (fTot t) t := by
    intro t _
    have h1 := hasDerivAt_totalCladeCumHazard kD kA hx0 hx1 s hη_cont t
    have h2 := h1.fun_neg.exp.fun_neg
    have heq : -(Real.exp (-totalCladeCumHazard kD kA x0 s η t) *
          -(derivedCladeHazard kD x0 s η t + ancestralCladeHazard kA x0 s η t)) = fTot t := by
      dsimp only [fTot]
      ring
    rwa [heq] at h2
  have hfTot_nonneg : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ fTot t := by
    intro t ht
    exact mul_nonneg (add_pos (hD_pos t ht.out.le) (hA_pos t ht.out.le)).le (Real.exp_pos _).le
  have htot_div : Tendsto (totalCladeCumHazard kD kA x0 s η) atTop atTop := by
    let c : ℝ := cladePairRate kD * ηmin / x0
    have hc : 0 < c := div_pos (mul_pos (cladePairRate_pos hkD) hηmin) hx0
    have hlin : Tendsto (fun t : ℝ => c * t) atTop atTop :=
      Tendsto.const_mul_atTop hc tendsto_id
    refine tendsto_atTop_mono' atTop ?_ hlin
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hconst : ∫ _ in (0 : ℝ)..t, c = c * t := by
      simp [intervalIntegral.integral_const, mul_comm]
    rw [← hconst]
    unfold totalCladeCumHazard
    have hc_sum : Continuous (fun u =>
        derivedCladeHazard kD x0 s η u + ancestralCladeHazard kA x0 s η u) :=
      (continuous_derivedCladeHazard kD hx0.ne' s hη_cont).add
        (continuous_ancestralCladeHazard kA hx0 hx1 s hη_cont)
    refine intervalIntegral.integral_mono_on ht intervalIntegrable_const
      (hc_sum.intervalIntegrable 0 t) ?_
    intro u hu
    have hA_nn : 0 ≤ ancestralCladeHazard kA x0 s η u := (hA_pos u hu.1).le
    have hD_ge : c ≤ derivedCladeHazard kD x0 s η u := by
      rw [derivedCladeHazard_eq kD hx0.ne' s η u]
      have h1 : (1 : ℝ) ≤ Real.exp (s * u) := Real.one_le_exp (mul_nonneg hs.le hu.1)
      have hfrac : 0 ≤ (1 - x0) / x0 := div_nonneg (by linarith) hx0.le
      have h2 : 1 / x0 ≤ 1 + ((1 - x0) / x0) * Real.exp (s * u) := by
        have hsum : 1 / x0 = 1 + (1 - x0) / x0 := by field_simp [hx0.ne']; ring
        nlinarith
      have h3 : cladePairRate kD * ηmin ≤ cladePairRate kD * η u :=
        mul_le_mul_of_nonneg_left (hη_ge u hu.1) (cladePairRate_pos hkD).le
      have h4 : c = cladePairRate kD * ηmin * (1 / x0) := by dsimp only [c]; ring
      rw [h4]
      exact mul_le_mul h3 h2 (div_nonneg zero_le_one hx0.le)
        (mul_nonneg (cladePairRate_pos hkD).le (hη_pos u hu.1).le)
    linarith
  have htend_g : Tendsto g atTop (𝓝 0) := by
    have h1 : Tendsto (fun t => -totalCladeCumHazard kD kA x0 s η t) atTop atBot :=
      tendsto_neg_atTop_atBot.comp htot_div
    simpa [g] using (Real.tendsto_exp_atBot.comp h1).neg
  have hint_tot : IntegrableOn fTot (Set.Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv_g hfTot_nonneg htend_g
  have hval_tot : ∫ t in Set.Ioi (0 : ℝ), fTot t = 1 := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv_g hfTot_nonneg htend_g]
    have h0 : totalCladeCumHazard kD kA x0 s η 0 = 0 := by
      unfold totalCladeCumHazard
      simp
    simp [g, h0]
  have hfD_cont : Continuous fD := by
    have hcum : Continuous (totalCladeCumHazard kD kA x0 s η) :=
      continuous_iff_continuousAt.mpr fun t =>
        (hasDerivAt_totalCladeCumHazard kD kA hx0 hx1 s hη_cont t).continuousAt
    exact (continuous_derivedCladeHazard kD hx0.ne' s hη_cont).mul
      (Real.continuous_exp.comp hcum.neg)
  have hint_D : IntegrableOn fD (Set.Ioi 0) := by
    refine hint_tot.mono' hfD_cont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have h1 : 0 ≤ fD t := mul_nonneg (hD_pos t ht.out.le).le (Real.exp_pos _).le
    rw [Real.norm_eq_abs, abs_of_nonneg h1]
    dsimp only [fD, fTot]
    have h2 : derivedCladeHazard kD x0 s η t ≤
        derivedCladeHazard kD x0 s η t + ancestralCladeHazard kA x0 s η t :=
      le_add_of_nonneg_right (hA_pos t ht.out.le).le
    exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
  have hle_one : derivedFirstProb kD kA x0 s η ≤ 1 := by
    change ∫ t in Set.Ioi (0 : ℝ), fD t ≤ 1
    rw [← hval_tot]
    refine setIntegral_mono_on hint_D hint_tot measurableSet_Ioi fun t ht => ?_
    dsimp only [fD, fTot]
    exact mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (hA_pos t ht.out.le).le) (Real.exp_pos _).le
  have hpt_gt : ∀ t ∈ Set.Ioi (0 : ℝ), p0 * fTot t < fD t := by
    intro t ht
    dsimp only [fD, fTot, p0]
    rw [← mul_assoc]
    refine mul_lt_mul_of_pos_right ?_ (Real.exp_pos _)
    have hrD : 0 < cladePairRate kD / x0 := div_pos (cladePairRate_pos hkD) hx0
    have hrA : 0 < cladePairRate kA / (1 - x0) := div_pos (cladePairRate_pos hkA) (by linarith)
    have hR : 0 < cladePairRate kD / x0 + cladePairRate kA / (1 - x0) := add_pos hrD hrA
    unfold neutralDerivedFirstProb
    rw [div_mul_eq_mul_div, div_lt_iff₀ hR]
    have hxt_lt : selectedFreqTraj x0 s t < x0 :=
      selectedFreqTraj_lt_neutral hx0 hx1 hs ht
    have hxt_pos : 0 < selectedFreqTraj x0 s t := (selectedFreqTraj_mem_Ioo hx0 hx1 s t).1
    have h1xt_pos : 0 < 1 - selectedFreqTraj x0 s t := by
      linarith [(selectedFreqTraj_mem_Ioo hx0 hx1 s t).2]
    have h1x_pos : 0 < 1 - x0 := by linarith
    have hcross : (cladePairRate kD / x0) * ancestralCladeHazard kA x0 s η t <
        (cladePairRate kA / (1 - x0)) * derivedCladeHazard kD x0 s η t := by
      unfold derivedCladeHazard ancestralCladeHazard
      have hcomm : 0 < cladePairRate kD * cladePairRate kA * η t :=
        mul_pos (mul_pos (cladePairRate_pos hkD) (cladePairRate_pos hkA))
          (hη_pos t ht.out.le)
      have h1 : (cladePairRate kD / x0) * (cladePairRate kA * η t / (1 - selectedFreqTraj x0 s t)) =
          (cladePairRate kD * cladePairRate kA * η t) / (x0 * (1 - selectedFreqTraj x0 s t)) := by
        rw [div_mul_div_comm]
        ring
      have h2 : (cladePairRate kA / (1 - x0)) * (cladePairRate kD * η t / selectedFreqTraj x0 s t) =
          (cladePairRate kD * cladePairRate kA * η t) / ((1 - x0) * selectedFreqTraj x0 s t) := by
        rw [div_mul_div_comm]
        ring
      rw [h1, h2]
      refine div_lt_div_of_pos_left hcomm (mul_pos h1x_pos hxt_pos) ?_
      nlinarith
    linarith
  have hdiff_int : IntegrableOn (fun t => fD t - p0 * fTot t) (Set.Ioi 0) :=
    hint_D.sub (hint_tot.const_mul p0)
  have hdiff_nn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] (fun t => fD t - p0 * fTot t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (sub_pos.mpr (hpt_gt t ht)).le
  have hsupp : Function.support (fun t => fD t - p0 * fTot t) ∩ Set.Ioi (0 : ℝ) =
      Set.Ioi (0 : ℝ) := by
    ext t
    simp only [Set.mem_inter_iff, Function.mem_support, ne_eq, and_iff_right_iff_imp]
    intro ht
    exact (sub_pos.mpr (hpt_gt t ht)).ne'
  have hint_pos : 0 < ∫ t in Set.Ioi (0 : ℝ), (fD t - p0 * fTot t) := by
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae hdiff_nn hdiff_int, hsupp,
      Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  rw [integral_sub hint_D (hint_tot.const_mul p0), integral_const_mul, hval_tot,
    mul_one] at hint_pos
  exact ⟨by change p0 < ∫ t in Set.Ioi (0 : ℝ), fD t; linarith, hle_one⟩

noncomputable def argCladeLaw (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : Law Bool where
  mass b := if b then p else 1 - p
  nonneg b := by
    cases b <;> dsimp <;> linarith
  total := by
    simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
    ring

def argCladeScore (p0 : ℝ) (b : Bool) : ℝ :=
  (if b then 1 else 0) - p0

theorem abs_argCladeScore_le_one {p0 : ℝ} (hp0 : 0 ≤ p0) (hp1 : p0 ≤ 1) (b : Bool) :
    |argCladeScore p0 b| ≤ 1 := by
  cases b <;>
    simp only [argCladeScore, ite_true, Bool.false_eq_true, ite_false] <;>
    rw [abs_le] <;> constructor <;> linarith

theorem rejection_argCladeScore (Q : Law Bool) (p0 : ℝ) :
    rejection Q (argCladeScore p0) = Q.mass true - p0 := by
  unfold rejection argCladeScore
  have htot : Q.mass true + Q.mass false = 1 := by
    simpa [Fintype.sum_bool] using Q.total
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
  calc
    Q.mass true * (1 - p0) + Q.mass false * (0 - p0)
      = Q.mass true - (Q.mass true + Q.mass false) * p0 := by ring
    _ = Q.mass true - p0 := by rw [htot, one_mul]

theorem argCladeLaw_mass_true {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (argCladeLaw p hp0 hp1).mass true = p := rfl

noncomputable def argCladeBettingProcess (p0 lam : ℝ) : ℕ → (ℕ → Bool) → ℝ :=
  bettingProcess (argCladeScore p0) lam

noncomputable def argCladeBettingTestSupermartingale (Q : Law Bool) {p0 lam : ℝ}
    (hp0 : 0 ≤ p0) (hp1 : p0 ≤ 1) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hnull : Q.mass true ≤ p0) :
    TestSupermartingale (coordFiltration Bool) (iidStreamMeasure Q) :=
  bettingProcess_testSupermartingale Q (argCladeScore p0) lam
    (fun b => one_add_mul_nonneg_of_abs_le_one (abs_le.mpr ⟨by linarith, hlam1⟩)
      (abs_argCladeScore_le_one hp0 hp1 b))
    (by
      rw [rejection_argCladeScore]
      exact mul_nonpos_of_nonneg_of_nonpos hlam0 (by linarith))

noncomputable def argCladeBettingFiniteEValue (Q : Law Bool) {p0 lam : ℝ}
    (hp0 : 0 ≤ p0) (hp1 : p0 ≤ 1) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hnull : Q.mass true ≤ p0) (L : ℕ) :
    FiniteEValue (iid Q L) :=
  bettingProcess_finiteEValue Q (argCladeScore p0) lam L
    (fun b => one_add_mul_nonneg_of_abs_le_one (abs_le.mpr ⟨by linarith, hlam1⟩)
      (abs_argCladeScore_le_one hp0 hp1 b))
    (by
      rw [rejection_argCladeScore]
      exact mul_nonpos_of_nonneg_of_nonpos hlam0 (by linarith))

theorem argCladeBetting_composite_null_valid (Q : Law Bool) {p0 lam : ℝ}
    (hp0 : 0 ≤ p0) (hp1 : p0 ≤ 1) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hnull : Q.mass true ≤ p0) :
    (∀ {α : ℝ}, 0 < α →
      (iidStreamMeasure Q).real
        {ω | ∃ t : ℕ, 1 / α ≤ argCladeBettingProcess p0 lam t ω} ≤ α) ∧
    (∀ (τ : (ℕ → Bool) → ℕ) {α : ℝ}, 0 < α →
      (iidStreamMeasure Q).real
        {ω | 1 / α ≤ argCladeBettingProcess p0 lam (τ ω) ω} ≤ α) ∧
    (∀ L : ℕ,
      rejection (iid Q L) (bettingFiniteVal (argCladeScore p0) lam L) ≤ 1) := by
  let M := argCladeBettingTestSupermartingale Q hp0 hp1 hlam0 hlam1 hnull
  refine ⟨fun {_α} hα => supermartingale_anytime_ville M hα,
    fun τ {_α} hα => supermartingale_anytime_ville_stopped M τ hα, fun L => ?_⟩
  exact (argCladeBettingFiniteEValue Q hp0 hp1 hlam0 hlam1 hnull L).expect_le_one

theorem argCladeBetting_demography_free_valid {kD kA : ℕ} (hkD : 2 ≤ kD) (hkA : 2 ≤ kA)
    {x0 lam : ℝ} (hx0 : 0 < x0) (hx1 : x0 < 1) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {η : ℝ → ℝ} (hη_cont : Continuous η) (hη_pos : ∀ t, 0 ≤ t → 0 < η t)
    (hη_div : Tendsto (fun t => ∫ u in (0 : ℝ)..t, η u) atTop atTop) :
    let p0 := neutralDerivedFirstProb kD kA x0
    let pη := derivedFirstProb kD kA x0 0 η
    have hIoo := neutralDerivedFirstProb_mem_Ioo hkD hkA hx0 hx1
    have heq := clade_comp_prob_demography_free hkD hkA hx0 hx1 hη_cont hη_pos hη_div
    let Q := argCladeLaw pη
      (le_trans hIoo.1.le (le_of_eq heq.symm)) (le_trans (le_of_eq heq) hIoo.2.le)
    (∀ {α : ℝ}, 0 < α →
      (iidStreamMeasure Q).real
        {ω | ∃ t : ℕ, 1 / α ≤ argCladeBettingProcess p0 lam t ω} ≤ α) ∧
    (∀ (τ : (ℕ → Bool) → ℕ) {α : ℝ}, 0 < α →
      (iidStreamMeasure Q).real
        {ω | 1 / α ≤ argCladeBettingProcess p0 lam (τ ω) ω} ≤ α) ∧
    (∀ L : ℕ,
      rejection (iid Q L) (bettingFiniteVal (argCladeScore p0) lam L) ≤ 1) := by
  intro p0 pη hIoo heq Q
  exact argCladeBetting_composite_null_valid Q hIoo.1.le hIoo.2.le hlam0 hlam1 (le_of_eq heq)

theorem argCladeBetting_pos_log_growth_selection {kD kA : ℕ} (hkD : 2 ≤ kD) (hkA : 2 ≤ kA)
    {x0 s ηmin : ℝ} (hx0 : 0 < x0) (hx1 : x0 < 1) (hs : 0 < s)
    {η : ℝ → ℝ} (hη_cont : Continuous η) (hηmin : 0 < ηmin)
    (hη_ge : ∀ t, 0 ≤ t → ηmin ≤ η t) :
    let p0 := neutralDerivedFirstProb kD kA x0
    let pSel := derivedFirstProb kD kA x0 s η
    have hIoo := neutralDerivedFirstProb_mem_Ioo hkD hkA hx0 hx1
    have hsel := selected_clade_comp_prob_gt_neutral hkD hkA hx0 hx1 hs hη_cont hηmin hη_ge
    let Q := argCladeLaw pSel (lt_trans hIoo.1 hsel.1).le hsel.2
    let μ := rejection Q (argCladeScore p0)
    let lam := μ / 2
    0 < μ ∧ 0 < lam ∧ lam ≤ 1 ∧
    (∀ b, 0 < 1 + lam * argCladeScore p0 b) ∧
    0 < μ ^ 2 / 4 ∧
    μ ^ 2 / 4 ≤ rejection Q (fun b => Real.log (1 + lam * argCladeScore p0 b)) ∧
    ∀ L : ℕ, (L : ℝ) * (μ ^ 2 / 4) ≤
      rejection (iid Q L)
        (fun ω => Real.log (bettingFiniteVal (argCladeScore p0) lam L ω)) := by
  intro p0 pSel hIoo hsel Q μ lam
  have hμ_pos : 0 < μ := by
    dsimp only [μ, Q]
    rw [rejection_argCladeScore, argCladeLaw_mass_true]
    linarith [hsel.1]
  have hZ : ∀ b, |argCladeScore p0 b| ≤ 1 :=
    abs_argCladeScore_le_one hIoo.1.le hIoo.2.le
  have hkelly := bettingProcess_kelly_log_growth Q hZ hμ_pos.ne'
  have hμ_le : μ ≤ 1 := (abs_le.mp (abs_rejection_le_one Q hZ)).2
  have hlam_pos : 0 < lam := by dsimp only [lam]; linarith
  have hlam_le : lam ≤ 1 := by dsimp only [lam]; linarith
  exact ⟨hμ_pos, hlam_pos, hlam_le, fun b => (hkelly.1 b).2,
    hkelly.2.1, hkelly.2.2.1, hkelly.2.2.2⟩

end DemographyFreeCompetingClocksAndBetting

section ComputableBallConfidenceSetAndWitness

def argCladeScoreRat (p0 : ℚ) (b : Bool) : ℚ :=
  (if b then 1 else 0) - p0

def evalArgCladeBettingRat (p0 lam : ℚ) (obs : List Bool) : RatInterval :=
  evalBettingWealthRat (obs.map fun b => (lam, RatInterval.point (argCladeScoreRat p0 b)))

theorem argCladeScoreRat_cast (p0 : ℚ) (b : Bool) :
    (argCladeScoreRat p0 b : ℝ) = argCladeScore (p0 : ℝ) b := by
  cases b <;> simp [argCladeScoreRat, argCladeScore]

theorem evalArgCladeBettingRat_ofFn_mem {L : ℕ} (p0 lam : ℚ) (obs : Fin L → Bool) :
    (evalArgCladeBettingRat p0 lam (List.ofFn obs)).containsReal
      (bettingFiniteVal (argCladeScore (p0 : ℝ)) (lam : ℝ) L obs) := by
  unfold evalArgCladeBettingRat bettingFiniteVal
  rw [List.map_ofFn]
  simpa [Function.comp_def, argCladeScoreRat_cast] using
    evalBettingWealthRat_ofFn_mem
      (fun t => (lam, RatInterval.point (argCladeScoreRat p0 (obs t))))
      (fun t => (argCladeScoreRat p0 (obs t) : ℝ))
      (fun t => RatInterval.point_mem (argCladeScoreRat p0 (obs t)))

theorem argCladeBetting_computable_ball_confidence_set_sound {L : ℕ}
    (P : Law (Fin L → Bool)) (Q : Law Bool)
    {p0 lam α δ : ℚ} (hp0 : 0 ≤ p0) (hp1 : p0 ≤ 1)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hα : 0 ≤ α)
    (hnull : Q.mass true ≤ (p0 : ℝ))
    (hTV : totalVariation P (iid Q L) ≤ (δ : ℝ)) :
    1 - (α : ℝ) ≤ probability P (fun obs =>
      decideConfidenceSetMembershipRat α δ (evalArgCladeBettingRat p0 lam (List.ofFn obs)) = true) ∧
    probability P (fun obs =>
      decideConfidenceSetRejectionRat α δ (evalArgCladeBettingRat p0 lam (List.ofFn obs)) = true) ≤
      (α : ℝ) := by
  let E : Unit → (Fin L → Bool) → ℝ :=
    fun _ => bettingFiniteVal (argCladeScore (p0 : ℝ)) (lam : ℝ) L
  let B : Unit → (Fin L → Bool) → RatInterval :=
    fun _ obs => evalArgCladeBettingRat p0 lam (List.ofFn obs)
  let hev := argCladeBettingFiniteEValue Q
    (Rat.cast_nonneg.mpr hp0) (by exact_mod_cast hp1)
    (Rat.cast_nonneg.mpr hlam0) (by exact_mod_cast hlam1) hnull L
  exact computable_ball_confidence_set_sound E B P (iid Q L) (θ := ())
    (fun obs => evalArgCladeBettingRat_ofFn_mem p0 lam obs)
    hev.nonneg hev.expect_le_one hα hTV

theorem witness_arg_clade_selection_rejects :
    decideConfidenceSetRejectionRat (1 / 20) (1 / 100)
      (evalArgCladeBettingRat (1 / 2) (3 / 4)
        [true, true, true, true, true, false, true, true, true, true, true, true, true, true,
          true]) = true := by
  decide +kernel

end ComputableBallConfidenceSetAndWitness

end Rhone.Statistics.ARG.SelectionLocalization
