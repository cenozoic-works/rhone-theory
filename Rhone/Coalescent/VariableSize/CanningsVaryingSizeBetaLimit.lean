/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.VariableSize.MoranVaryingSizeJ1Limit
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Skorokhod J1 scaling limit of the varying-size modified-Moran Cannings model to
  time-changed Beta(2 - γ, γ)-coalescents

Source: freund2020, Theorem 2.1, pp. 5–6; Eqs. (4) and (6). -/

@[expose] public section

namespace Rhone.Coalescent

open Finset Filter Topology MeasureTheory ProbabilityTheory Rhone.MarkovChain
open External.RandomTrees.Skorokhod
open scoped ENNReal NNReal

section BetaCoalescentMeasure

/-- Unnormalized `Beta(2 - γ, γ)` coalescent density `x^(1 - γ) (1 - x)^(γ - 1)` on `(0, 1)`. -/
noncomputable def betaCoalDensity (γ x : ℝ) : ℝ :=
  x ^ (1 - γ) * (1 - x) ^ (γ - 1)

/-- Normalization constant `B(2 - γ, γ) = ∫_0^1 x^(1 - γ) (1 - x)^(γ - 1) dx`. -/
noncomputable def betaCoalNorm (γ : ℝ) : ℝ :=
  ∫ x in Set.Ioo (0 : ℝ) 1, betaCoalDensity γ x

theorem betaCoalDensity_nonneg {γ x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ betaCoalDensity γ x :=
  mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hx.2.le) _)

theorem betaCoalDensity_pos {γ x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    0 < betaCoalDensity γ x :=
  mul_pos (Real.rpow_pos_of_pos hx.1 _) (Real.rpow_pos_of_pos (sub_pos.mpr hx.2) _)

theorem integrableOn_betaCoalDensity {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 2) :
    IntegrableOn (betaCoalDensity γ) (Set.Ioo (0 : ℝ) 1) volume := by
  have hint_pow : IntegrableOn (fun x : ℝ => x ^ (1 - γ)) (Set.Ioo (0 : ℝ) 1) volume := by
    have h1 : IntervalIntegrable (fun x : ℝ => x ^ (1 - γ)) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp h1)
  have hmeas : AEStronglyMeasurable (betaCoalDensity γ) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    intro x hx
    exact ((continuousAt_id.rpow_const (Or.inl hx.1.ne')).mul
      ((continuousAt_const.sub continuousAt_id).rpow_const
        (Or.inl (sub_pos.mpr hx.2).ne'))).continuousWithinAt
  refine hint_pow.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (betaCoalDensity_nonneg hx)]
  have h1x : (1 - x) ^ (γ - 1) ≤ 1 :=
    Real.rpow_le_one (sub_pos.mpr hx.2).le (by linarith [hx.1]) (by linarith)
  exact mul_le_of_le_one_right (Real.rpow_nonneg hx.1.le _) h1x

theorem betaCoalNorm_pos {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 2) : 0 < betaCoalNorm γ := by
  unfold betaCoalNorm
  rw [setIntegral_pos_iff_support_of_nonneg_ae]
  · have hsub : Set.Ioo (0 : ℝ) 1 ⊆ Function.support (betaCoalDensity γ) ∩ Set.Ioo (0 : ℝ) 1 :=
      fun x hx => ⟨(betaCoalDensity_pos hx).ne', hx⟩
    exact lt_of_lt_of_le (by simp) (measure_mono hsub)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact betaCoalDensity_nonneg hx
  · exact integrableOn_betaCoalDensity hγ1 hγ2

/-- The `Beta(2 - γ, γ)` probability measure on `[0, 1]` governing the limiting `Λ`-coalescent.
    Source: freund2020, Theorem 2.1, pp. 5–6. -/
noncomputable def betaCoalescentMeasure (γ : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Ioo (0 : ℝ) 1)).withDensity
    (fun x => ENNReal.ofReal (betaCoalDensity γ x / betaCoalNorm γ))

theorem betaCoalescentMeasure_Icc_eq_one {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 2) :
    betaCoalescentMeasure γ (Set.Icc (0 : ℝ) 1) = 1 := by
  have hnorm_pos := betaCoalNorm_pos hγ1 hγ2
  rw [betaCoalescentMeasure, withDensity_apply _ measurableSet_Icc,
    Measure.restrict_restrict measurableSet_Icc, Set.inter_eq_right.mpr Set.Ioo_subset_Icc_self]
  have hint : IntegrableOn (fun x => betaCoalDensity γ x / betaCoalNorm γ) (Set.Ioo (0 : ℝ) 1)
      volume := (integrableOn_betaCoalDensity hγ1 hγ2).div_const _
  rw [← ofReal_integral_eq_lintegral_ofReal hint]
  · rw [integral_div, ← betaCoalNorm, div_self hnorm_pos.ne', ENNReal.ofReal_one]
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact div_nonneg (betaCoalDensity_nonneg hx) hnorm_pos.le

theorem lambdaRate_betaCoalescentMeasure {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 2) (b k : ℕ) :
    lambdaRate (betaCoalescentMeasure γ) b k =
      (∫ x in Set.Ioo (0 : ℝ) 1,
        x ^ (k - 2) * (1 - x) ^ (b - k) * betaCoalDensity γ x) / betaCoalNorm γ := by
  have hnorm_pos := betaCoalNorm_pos hγ1 hγ2
  unfold lambdaRate betaCoalescentMeasure
  have hmeas_d :
      Measurable (fun x : ℝ => (betaCoalDensity γ x / betaCoalNorm γ).toNNReal) := by
    refine Measurable.real_toNNReal ((Measurable.mul ?_ ?_).div_const _)
    · exact measurable_id.pow_const _
    · exact (measurable_const.sub measurable_id).pow_const _
  change (∫ x in Set.Icc (0 : ℝ) 1, x ^ (k - 2) * (1 - x) ^ (b - k)
      ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)).withDensity
        fun x => (((betaCoalDensity γ x / betaCoalNorm γ).toNNReal : ℝ≥0) : ℝ≥0∞)) = _
  rw [setIntegral_withDensity_eq_setIntegral_smul₀ hmeas_d.aemeasurable _ measurableSet_Icc,
    Measure.restrict_restrict measurableSet_Icc, Set.inter_eq_right.mpr Set.Ioo_subset_Icc_self,
    ← integral_div]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  rw [NNReal.smul_def, smul_eq_mul,
    Real.coe_toNNReal _ (div_nonneg (betaCoalDensity_nonneg hx) hnorm_pos.le)]
  ring

theorem lambdaRate_betaCoalescentMeasure_two {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 2) :
    lambdaRate (betaCoalescentMeasure γ) 2 2 = 1 := by
  rw [lambdaRate_betaCoalescentMeasure hγ1 hγ2 2 2]
  simp only [Nat.sub_self, pow_zero, mul_one, one_mul]
  exact div_self (betaCoalNorm_pos hγ1 hγ2).ne'

end BetaCoalescentMeasure

section ModifiedMoranBetaLaw

/-- Power-law tail survival probability `P(U_M ≥ u) = ((M - u + 1) / ((M - 1)(u - 1)))^γ`
    for `2 ≤ u ≤ M` in the modified-Moran offspring law.
    A Beta-type law in the setting of freund2020, sec. 2; not the law of Eq. (6) there. -/
noncomputable def betaSweepTail (M : ℕ) (γ : ℝ) (u : ℕ) : ℝ :=
  if 2 ≤ u ∧ u ≤ M then
    (((M - u + 1 : ℕ) : ℝ) / (((M - 1 : ℕ) : ℝ) * ((u - 1 : ℕ) : ℝ))) ^ γ
  else 0

theorem betaSweepTail_two {M : ℕ} (hM : 2 ≤ M) (γ : ℝ) : betaSweepTail M γ 2 = 1 := by
  unfold betaSweepTail
  have hcond : 2 ≤ 2 ∧ 2 ≤ M := ⟨le_rfl, hM⟩
  simp only [hcond, and_self, ↓reduceIte]
  have hM1 : ((M - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have heq : M - 2 + 1 = M - 1 := by omega
  rw [heq]
  simp [hM1]

theorem betaSweepTail_succ_top (M : ℕ) (γ : ℝ) : betaSweepTail M γ (M + 1) = 0 := by
  unfold betaSweepTail
  have hnot : ¬ (2 ≤ M + 1 ∧ M + 1 ≤ M) := by omega
  simp only [hnot, ↓reduceIte]

theorem betaSweepTail_antitone {M : ℕ} (hM : 2 ≤ M) {γ : ℝ} (hγ : 0 < γ) {u : ℕ} (hu : 2 ≤ u) :
    betaSweepTail M γ (u + 1) ≤ betaSweepTail M γ u := by
  unfold betaSweepTail
  by_cases huM : u + 1 ≤ M
  · have h1 : 2 ≤ u + 1 ∧ u + 1 ≤ M := ⟨by omega, huM⟩
    have h2 : 2 ≤ u ∧ u ≤ M := ⟨hu, by omega⟩
    simp only [h1, h2, and_self, ↓reduceIte]
    refine Real.rpow_le_rpow (by positivity) ?_ hγ.le
    have hM1 : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < M - 1 by omega)
    have hu1 : (0 : ℝ) < ((u - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < u - 1 by omega)
    have hu2 : (0 : ℝ) < ((u + 1 - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < u + 1 - 1 by omega)
    have hnum : ((M - (u + 1) + 1 : ℕ) : ℝ) ≤ ((M - u + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show M - (u + 1) + 1 ≤ M - u + 1 by omega)
    have hden : ((M - 1 : ℕ) : ℝ) * ((u - 1 : ℕ) : ℝ) ≤
        ((M - 1 : ℕ) : ℝ) * ((u + 1 - 1 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast (show u - 1 ≤ u + 1 - 1 by omega)) hM1.le
    exact div_le_div₀ (by positivity) hnum (mul_pos hM1 hu1) hden
  · have hnot : ¬ (2 ≤ u + 1 ∧ u + 1 ≤ M) := by omega
    simp only [hnot, ↓reduceIte]
    split_ifs <;> positivity

/-- Probability mass function `q_M(u) = P(U_M = u)` of the modified-Moran family-size law
    supported on `{2, ..., M}`.
    A Beta-type law in the setting of freund2020, sec. 2; not the law of Eq. (6) there. -/
noncomputable def betaSweepPMF (M : ℕ) (γ : ℝ) (u : Fin (M + 1)) : ℝ :=
  if 2 ≤ u.val then betaSweepTail M γ u.val - betaSweepTail M γ (u.val + 1) else 0

theorem betaSweepPMF_nonneg {M : ℕ} (hM : 2 ≤ M) {γ : ℝ} (hγ : 0 < γ) (u : Fin (M + 1)) :
    0 ≤ betaSweepPMF M γ u := by
  unfold betaSweepPMF
  split_ifs with hu
  · exact sub_nonneg.mpr (betaSweepTail_antitone hM hγ hu)
  · exact le_rfl

theorem betaSweepPMF_zero (M : ℕ) (γ : ℝ) : betaSweepPMF M γ 0 = 0 := by
  simp [betaSweepPMF]

theorem sum_betaSweepPMF {M : ℕ} (hM : 2 ≤ M) (γ : ℝ) :
    ∑ u : Fin (M + 1), betaSweepPMF M γ u = 1 := by
  have hsum : ∑ u : Fin (M + 1), betaSweepPMF M γ u =
      ∑ k ∈ Ico 2 (M + 1), (betaSweepTail M γ k - betaSweepTail M γ (k + 1)) := by
    unfold betaSweepPMF
    rw [Fin.sum_univ_eq_sum_range (fun k =>
      if 2 ≤ k then betaSweepTail M γ k - betaSweepTail M γ (k + 1) else 0) (M + 1)]
    have hsub : Ico 2 (M + 1) ⊆ range (M + 1) := fun k hk =>
      Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hk2 : 2 ≤ k := (Finset.mem_Ico.mp hk).1
      simp only [hk2, ↓reduceIte]
    · intro k hk hnot
      have hlt : ¬ 2 ≤ k := fun h => hnot (Finset.mem_Ico.mpr ⟨h, Finset.mem_range.mp hk⟩)
      simp only [hlt, ↓reduceIte]
  have htel : ∀ m, 2 ≤ m →
      ∑ k ∈ Ico 2 m, (betaSweepTail M γ k - betaSweepTail M γ (k + 1)) =
        betaSweepTail M γ 2 - betaSweepTail M γ m := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm2 : 2 ≤ m
      · rw [Finset.sum_Ico_succ_top hm2, ih hm2]; ring
      · have heq : m + 1 = 2 := by omega
        rw [heq, Finset.Ico_self, Finset.sum_empty, sub_self]
  rw [hsum, htel (M + 1) (by omega), betaSweepTail_two hM γ, betaSweepTail_succ_top M γ, sub_zero]

theorem betaSweepTail_tendsto {k : ℕ} (hk : 2 ≤ k) (γ : ℝ) :
    Tendsto (fun M : ℕ => betaSweepTail M γ k) atTop (𝓝 (((k - 1 : ℕ) : ℝ) ^ (-γ))) := by
  have hratio : Tendsto (fun M : ℕ => ((M - k + 1 : ℕ) : ℝ) / ((M - 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun M : ℕ => (1 : ℝ) - ((k - 2 : ℕ) : ℝ) / ((M - 1 : ℕ) : ℝ))
        atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_sub_atTop_nat 1)))
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop k] with M hM
    have hM1 : ((M - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsub : ((M - k + 1 : ℕ) : ℝ) = ((M - 1 : ℕ) : ℝ) - ((k - 2 : ℕ) : ℝ) := by
      have : (M - k + 1) + (k - 2) = M - 1 := by omega
      have h' : ((M - k + 1 : ℕ) : ℝ) + ((k - 2 : ℕ) : ℝ) = ((M - 1 : ℕ) : ℝ) := by
        exact_mod_cast this
      linarith
    rw [hsub, sub_div, div_self hM1]
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - 1 by omega)
  have hlim : Tendsto (fun M : ℕ =>
      (((M - k + 1 : ℕ) : ℝ) / ((M - 1 : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ)) ^ γ)
      atTop (𝓝 ((1 / ((k - 1 : ℕ) : ℝ)) ^ γ)) :=
    ((hratio.div_const _).rpow_const (Or.inl (div_pos one_pos hk1_pos).ne'))
  have hval : (1 / ((k - 1 : ℕ) : ℝ)) ^ γ = ((k - 1 : ℕ) : ℝ) ^ (-γ) := by
    rw [one_div, Real.inv_rpow hk1_pos.le, Real.rpow_neg hk1_pos.le]
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop k] with M hM
  unfold betaSweepTail
  have hcond : 2 ≤ k ∧ k ≤ M := ⟨hk, hM⟩
  simp only [hcond, and_self, ↓reduceIte]
  rw [div_div]

/-- Modified-Moran single-family-sweep Cannings model on `M` gene copies with power-law
    offspring distribution `betaSweepPMF M γ`.
    A Beta-type law in the setting of freund2020, sec. 2; not the law of Eq. (6) there. -/
noncomputable def betaSweepModel (M : ℕ) (hM : 2 ≤ M) (γ : ℝ) (hγ : 0 < γ) :
    CanningsModel M (Equiv.Perm (Fin M) × Fin (M + 1)) :=
  singleSweepModel M hM (betaSweepPMF M γ) (betaSweepPMF_nonneg hM hγ) (sum_betaSweepPMF hM γ)

end ModifiedMoranBetaLaw

section BetaMergerAsymptotics

/-- Step density `γ t^(-γ - 1) (1 - t)^(γ - 1)` whose antiderivative is `-((1 - t) / t)^γ`. -/
noncomputable def betaSweepStepDensity (γ t : ℝ) : ℝ :=
  γ * t ^ (-γ - 1) * (1 - t) ^ (γ - 1)

private theorem hasDerivAt_ratio_rpow {γ t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt (fun x : ℝ => ((1 - x) / x) ^ γ) (-betaSweepStepDensity γ t) t := by
  have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) t :=
    (hasDerivAt_id' t).const_sub (1 : ℝ)
  have hq : HasDerivAt (fun x : ℝ => (1 - x) / x) (-1 / t ^ 2) t := by
    have h := h1.fun_div (hasDerivAt_id' t) ht0.ne'
    have hval : (-1 * t - (1 - t) * 1) / t ^ 2 = -1 / t ^ 2 := by ring
    rwa [hval] at h
  have hpos : 0 < (1 - t) / t := div_pos (sub_pos.mpr ht1) ht0
  have hr := hq.rpow_const (p := γ) (Or.inl hpos.ne')
  convert hr using 1
  unfold betaSweepStepDensity
  rw [Real.div_rpow (sub_pos.mpr ht1).le ht0.le]
  have hpow : t ^ (-γ - 1) = (t ^ (γ - 1))⁻¹ * (t ^ 2)⁻¹ := by
    rw [← Real.rpow_neg ht0.le, show (t ^ 2)⁻¹ = t ^ (-(2 : ℝ)) from by
      rw [Real.rpow_neg ht0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast],
      ← Real.rpow_add ht0]
    congr 1; ring
  rw [hpow]
  ring

/-- Exact integral representation of `((M - 1)^γ) * q_M(u)` via the fundamental theorem of
    calculus on `[(u - 1) / M, u / M]`. -/
theorem betaSweepPMF_eq_integral {M : ℕ} (hM : 2 ≤ M) {γ : ℝ} (hγ1 : 1 < γ)
    {u : ℕ} (hu2 : 2 ≤ u) (huM : u ≤ M) :
    ((M - 1 : ℕ) : ℝ) ^ γ * betaSweepPMF M γ ⟨u, by omega⟩ =
      ∫ t in (((u - 1 : ℕ) : ℝ) / (M : ℝ))..((u : ℝ) / (M : ℝ)), betaSweepStepDensity γ t := by
  have hMpos : (0 : ℝ) < M := by positivity
  have hM1pos : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < M - 1 by omega)
  let a : ℝ := ((u - 1 : ℕ) : ℝ) / (M : ℝ)
  let b : ℝ := (u : ℝ) / (M : ℝ)
  have ha0 : 0 < a := div_pos (by exact_mod_cast (show 0 < u - 1 by omega)) hMpos
  have hab : a < b := div_lt_div_of_pos_right (by exact_mod_cast (show u - 1 < u by omega)) hMpos
  have hb1 : b ≤ 1 := (div_le_one hMpos).mpr (by exact_mod_cast huM)
  let F : ℝ → ℝ := fun x => -(((1 - x) / x) ^ γ)
  have hFcont : ContinuousOn F (Set.Icc a b) := by
    intro x hx
    have hx0 : 0 < x := ha0.trans_le hx.1
    have hq : ContinuousAt (fun y : ℝ => (1 - y) / y) x :=
      (continuousAt_const.sub continuousAt_id).div continuousAt_id hx0.ne'
    exact (hq.rpow_const (Or.inr (by linarith : 0 ≤ γ))).neg.continuousWithinAt
  have hFderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt F (betaSweepStepDensity γ x) x := by
    intro x hx
    have h := (hasDerivAt_ratio_rpow (γ := γ) (ha0.trans hx.1) (hx.2.trans_le hb1)).fun_neg
    simpa [F] using h
  have hint : IntervalIntegrable (betaSweepStepDensity γ) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab.le]
    intro x hx
    have hx0 : 0 < x := ha0.trans_le hx.1
    exact ((continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl hx0.ne'))).mul
      ((continuousAt_const.sub continuousAt_id).rpow_const
        (Or.inr (by linarith : 0 ≤ γ - 1)))).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hFcont hFderiv hint]
  have hFa : -F a = ((M - 1 : ℕ) : ℝ) ^ γ * betaSweepTail M γ u := by
    dsimp [F, a]
    rw [neg_neg]
    unfold betaSweepTail
    have hcond : 2 ≤ u ∧ u ≤ M := ⟨hu2, huM⟩
    simp only [hcond, and_self, ↓reduceIte]
    have h1a : (1 - ((u - 1 : ℕ) : ℝ) / (M : ℝ)) / (((u - 1 : ℕ) : ℝ) / (M : ℝ)) =
        ((M - u + 1 : ℕ) : ℝ) / ((u - 1 : ℕ) : ℝ) := by
      have huM_cast : ((M - u + 1 : ℕ) : ℝ) = (M : ℝ) - ((u - 1 : ℕ) : ℝ) := by
        have : (M - u + 1) + (u - 1) = M := by omega
        have h' : ((M - u + 1 : ℕ) : ℝ) + ((u - 1 : ℕ) : ℝ) = (M : ℝ) := by exact_mod_cast this
        linarith
      rw [huM_cast]
      have hu1ne : ((u - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
    rw [h1a, ← Real.mul_rpow hM1pos.le (by positivity)]
    congr 1
    field_simp
  have hFb : -F b = ((M - 1 : ℕ) : ℝ) ^ γ * betaSweepTail M γ (u + 1) := by
    dsimp [F, b]
    rw [neg_neg]
    unfold betaSweepTail
    by_cases huM' : u + 1 ≤ M
    · have hcond : 2 ≤ u + 1 ∧ u + 1 ≤ M := ⟨by omega, huM'⟩
      simp only [hcond, and_self, ↓reduceIte]
      have h1b : (1 - (u : ℝ) / (M : ℝ)) / ((u : ℝ) / (M : ℝ)) =
          ((M - (u + 1) + 1 : ℕ) : ℝ) / ((u + 1 - 1 : ℕ) : ℝ) := by
        have hsub : ((M - (u + 1) + 1 : ℕ) : ℝ) = (M : ℝ) - (u : ℝ) := by
          have : (M - (u + 1) + 1) + u = M := by omega
          have h' : ((M - (u + 1) + 1 : ℕ) : ℝ) + (u : ℝ) = (M : ℝ) := by exact_mod_cast this
          linarith
        have hup : ((u + 1 - 1 : ℕ) : ℝ) = (u : ℝ) := by simp
        rw [hsub, hup]
        have hune : (u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp
      rw [h1b, ← Real.mul_rpow hM1pos.le (by positivity)]
      congr 1
      field_simp
    · have hu_eq : u = M := by omega
      subst u
      have hnot : ¬ (2 ≤ M + 1 ∧ M + 1 ≤ M) := by omega
      simp only [hnot, ↓reduceIte]
      rw [div_self hMpos.ne', sub_self, zero_div, Real.zero_rpow (by linarith), mul_zero]
  unfold betaSweepPMF
  simp only [hu2, ↓reduceIte]
  rw [mul_sub, ← hFa, ← hFb]
  ring

/-- Exact step-function integrand representing `(M - 1)^γ * sweepMergerProb M` over `(0, 1)`. -/
noncomputable def betaSweepStepIntegrand (M b k : ℕ) (γ t : ℝ) : ℝ :=
  if 1 / (M : ℝ) < t ∧ t ≤ 1 then
    let u := ⌈(M : ℝ) * t⌉₊
    (((u.descFactorial k : ℝ) * ((M - u).descFactorial (b - k) : ℝ)) / (M.descFactorial b : ℝ)) *
      betaSweepStepDensity γ t
  else 0

theorem betaSweep_mergerProb_eq_integral {M : ℕ} (hM : 2 ≤ M) {γ : ℝ} (hγ1 : 1 < γ) (b k : ℕ) :
    ((M - 1 : ℕ) : ℝ) ^ γ * sweepMergerProb M (betaSweepPMF M γ) b k =
      ∫ t in Set.Ioo (0 : ℝ) 1, betaSweepStepIntegrand M b k γ t := by
  have hMpos : (0 : ℝ) < M := by positivity
  have hsum : ((M - 1 : ℕ) : ℝ) ^ γ * sweepMergerProb M (betaSweepPMF M γ) b k =
      ∑ u ∈ Ico 2 (M + 1),
        (((u.descFactorial k : ℝ) * ((M - u).descFactorial (b - k) : ℝ)) /
          (M.descFactorial b : ℝ)) *
        ∫ t in (((u - 1 : ℕ) : ℝ) / (M : ℝ))..((u : ℝ) / (M : ℝ)), betaSweepStepDensity γ t := by
    unfold sweepMergerProb
    rw [Finset.mul_sum]
    have hrange : ∑ u : Fin (M + 1), ((M - 1 : ℕ) : ℝ) ^ γ *
        (betaSweepPMF M γ u *
          ((u.val.descFactorial k : ℝ) * ((M - u.val).descFactorial (b - k) : ℝ)) /
          (M.descFactorial b : ℝ)) =
        ∑ u ∈ range (M + 1), ((M - 1 : ℕ) : ℝ) ^ γ * (if h : u < M + 1 then
          betaSweepPMF M γ ⟨u, h⟩ *
            ((u.descFactorial k : ℝ) * ((M - u).descFactorial (b - k) : ℝ)) /
            (M.descFactorial b : ℝ) else 0) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [u.isLt, ↓reduceDIte]
    rw [hrange]
    have hsub : Ico 2 (M + 1) ⊆ range (M + 1) := fun u hu =>
      Finset.mem_range.mpr (Finset.mem_Ico.mp hu).2
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun u hu => ?_
      obtain ⟨hu2, huM1⟩ := Finset.mem_Ico.mp hu
      simp only [huM1, ↓reduceDIte]
      rw [← mul_div_assoc, ← mul_assoc,
        betaSweepPMF_eq_integral hM hγ1 hu2 (Nat.le_of_lt_succ huM1)]
      ring
    · intro u hu hnot
      have hlt : ¬ 2 ≤ u := fun h => hnot (Finset.mem_Ico.mpr ⟨h, Finset.mem_range.mp hu⟩)
      have hum : u < M + 1 := Finset.mem_range.mp hu
      simp only [hum, ↓reduceDIte]
      have hzero : betaSweepPMF M γ ⟨u, hum⟩ = 0 := by
        unfold betaSweepPMF; simp only [hlt, ↓reduceIte]
      rw [hzero, zero_mul, zero_div, mul_zero]
  rw [hsum]
  -- Express each term as `∫ t in Ioc ((u - 1) / M) (u / M), betaSweepStepIntegrand M b k γ t`
  have hterm : ∀ u ∈ Ico 2 (M + 1),
      (((u.descFactorial k : ℝ) * ((M - u).descFactorial (b - k) : ℝ)) / (M.descFactorial b : ℝ)) *
        (∫ t in (((u - 1 : ℕ) : ℝ) / (M : ℝ))..((u : ℝ) / (M : ℝ)), betaSweepStepDensity γ t) =
      ∫ t in Set.Ioc (((u - 1 : ℕ) : ℝ) / (M : ℝ)) ((u : ℝ) / (M : ℝ)),
        betaSweepStepIntegrand M b k γ t := by
    intro u hu
    obtain ⟨hu2, huM1⟩ := Finset.mem_Ico.mp hu
    have hle : ((u - 1 : ℕ) : ℝ) / (M : ℝ) ≤ (u : ℝ) / (M : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast (show u - 1 ≤ u by omega)) hMpos.le
    rw [intervalIntegral.integral_of_le hle, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    have ht1 : 1 / (M : ℝ) < t :=
      (div_le_div_of_nonneg_right (by exact_mod_cast (show 1 ≤ u - 1 by omega)) hMpos.le).trans_lt
        ht.1
    have ht2 : t ≤ 1 :=
      ht.2.trans ((div_le_one hMpos).mpr (by exact_mod_cast Nat.le_of_lt_succ huM1))
    have hceil : ⌈(M : ℝ) * t⌉₊ = u := by
      rw [Nat.ceil_eq_iff (by omega : u ≠ 0)]
      constructor
      · have := (div_lt_iff₀ hMpos).mp ht.1
        have hsub : ((u - 1 : ℕ) : ℝ) = (u : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ u), Nat.cast_one]
        linarith
      · have := (le_div_iff₀ hMpos).mp ht.2
        linarith
    unfold betaSweepStepIntegrand
    simp only [ht1, ht2, and_self, ↓reduceIte, hceil]
  rw [Finset.sum_congr rfl hterm]
  -- Glue adjacent `Ioc` intervals into `Ioc (1 / M) 1`, then extend to `Ioo 0 1`
  have hint_u : ∀ u ∈ Ico 2 (M + 1),
      IntegrableOn (betaSweepStepIntegrand M b k γ)
        (Set.Ioc (((u - 1 : ℕ) : ℝ) / (M : ℝ)) ((u : ℝ) / (M : ℝ))) volume := by
    intro u hu
    obtain ⟨hu2, huM1⟩ := Finset.mem_Ico.mp hu
    have hle : ((u - 1 : ℕ) : ℝ) / (M : ℝ) ≤ (u : ℝ) / (M : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast (show u - 1 ≤ u by omega)) hMpos.le
    have ha0 : 0 < ((u - 1 : ℕ) : ℝ) / (M : ℝ) :=
      div_pos (by exact_mod_cast (show 0 < u - 1 by omega)) hMpos
    have hcont : ContinuousOn (fun t =>
        (((u.descFactorial k : ℝ) * ((M - u).descFactorial (b - k) : ℝ)) /
          (M.descFactorial b : ℝ)) *
        betaSweepStepDensity γ t) (Set.Icc (((u - 1 : ℕ) : ℝ) / (M : ℝ)) ((u : ℝ) / (M : ℝ))) := by
      refine ContinuousOn.mul continuousOn_const fun t ht => ?_
      have ht0 : 0 < t := ha0.trans_le ht.1
      exact ((continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl ht0.ne'))).mul
        ((continuousAt_const.sub continuousAt_id).rpow_const
          (Or.inr (by linarith : 0 ≤ γ - 1)))).continuousWithinAt
    have hint1 : IntegrableOn (fun t =>
        (((u.descFactorial k : ℝ) * ((M - u).descFactorial (b - k) : ℝ)) /
          (M.descFactorial b : ℝ)) *
        betaSweepStepDensity γ t)
        (Set.Ioc (((u - 1 : ℕ) : ℝ) / (M : ℝ)) ((u : ℝ) / (M : ℝ))) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp
        (hcont.intervalIntegrable_of_Icc hle)
    refine hint1.congr_fun (fun t ht => ?_) measurableSet_Ioc
    have ht1 : 1 / (M : ℝ) < t :=
      (div_le_div_of_nonneg_right (by exact_mod_cast (show 1 ≤ u - 1 by omega)) hMpos.le).trans_lt
        ht.1
    have ht2 : t ≤ 1 :=
      ht.2.trans ((div_le_one hMpos).mpr (by exact_mod_cast Nat.le_of_lt_succ huM1))
    have hceil : ⌈(M : ℝ) * t⌉₊ = u := by
      rw [Nat.ceil_eq_iff (by omega : u ≠ 0)]
      have hsub : ((u - 1 : ℕ) : ℝ) = (u : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ u), Nat.cast_one]
      exact ⟨by linarith [(div_lt_iff₀ hMpos).mp ht.1], by linarith [(le_div_iff₀ hMpos).mp ht.2]⟩
    unfold betaSweepStepIntegrand
    simp only [ht1, ht2, and_self, ↓reduceIte, hceil]
  have hglue : ∑ u ∈ Ico 2 (M + 1),
      ∫ t in Set.Ioc (((u - 1 : ℕ) : ℝ) / (M : ℝ)) ((u : ℝ) / (M : ℝ)),
        betaSweepStepIntegrand M b k γ t =
      ∫ t in Set.Ioc (1 / (M : ℝ)) 1, betaSweepStepIntegrand M b k γ t := by
    have h1 := intervalIntegral.sum_integral_adjacent_intervals_Ico (m := 1) (n := M)
      (f := betaSweepStepIntegrand M b k γ) (μ := volume)
      (a := fun j : ℕ => (j : ℝ) / (M : ℝ)) (by omega : 1 ≤ M)
      (fun j hj => by
        obtain ⟨hj1, hjM⟩ := hj
        have hle : (j : ℝ) / (M : ℝ) ≤ ((j + 1 : ℕ) : ℝ) / (M : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j) hMpos.le
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
        simpa using hint_u (j + 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))
    have hshift : ∑ u ∈ Ico 2 (M + 1),
        ∫ t in Set.Ioc (((u - 1 : ℕ) : ℝ) / (M : ℝ)) ((u : ℝ) / (M : ℝ)),
          betaSweepStepIntegrand M b k γ t =
        ∑ j ∈ Ico 1 M,
          ∫ t in ((j : ℝ) / (M : ℝ))..(((j + 1 : ℕ) : ℝ) / (M : ℝ)),
            betaSweepStepIntegrand M b k γ t := by
      refine Finset.sum_nbij (fun u => u - 1) (fun u hu => ?_) (fun u1 hu1 u2 hu2 h => ?_)
        (fun j hj => ?_) (fun u hu => ?_)
      · obtain ⟨h1', h2'⟩ := Finset.mem_Ico.mp hu; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · obtain ⟨h1', _⟩ := Finset.mem_Ico.mp hu1; obtain ⟨h2', _⟩ := Finset.mem_Ico.mp hu2
        dsimp only at h; omega
      · obtain ⟨h1', h2'⟩ := Finset.mem_Ico.mp hj
        exact ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
      · obtain ⟨hu2, _⟩ := Finset.mem_Ico.mp hu
        have hle : ((u - 1 : ℕ) : ℝ) / (M : ℝ) ≤ (u : ℝ) / (M : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast (show u - 1 ≤ u by omega)) hMpos.le
        rw [show u - 1 + 1 = u by omega, intervalIntegral.integral_of_le hle]
    have h1M_le' : 1 / (M : ℝ) ≤ 1 :=
      (div_le_one hMpos).mpr (by exact_mod_cast (show 1 ≤ M by omega))
    rw [hshift, h1, Nat.cast_one, div_self hMpos.ne', intervalIntegral.integral_of_le h1M_le']
  rw [hglue, ← integral_Ioc_eq_integral_Ioo]
  have h1M_le : 1 / (M : ℝ) ≤ 1 := (div_le_one hMpos).mpr (by exact_mod_cast (show 1 ≤ M by omega))
  have hsplit_set : Set.Ioc (0 : ℝ) 1 = Set.Ioc 0 (1 / (M : ℝ)) ∪ Set.Ioc (1 / (M : ℝ)) 1 :=
    (Set.Ioc_union_Ioc_eq_Ioc (by positivity) h1M_le).symm
  have hzero_left : ∫ t in Set.Ioc (0 : ℝ) (1 / (M : ℝ)), betaSweepStepIntegrand M b k γ t = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
    unfold betaSweepStepIntegrand
    have hnot : ¬ (1 / (M : ℝ) < t ∧ t ≤ 1) := fun h => not_lt.mpr ht.2 h.1
    simp only [hnot, ↓reduceIte]
  have hint_left :
      IntegrableOn (betaSweepStepIntegrand M b k γ) (Set.Ioc 0 (1 / (M : ℝ))) volume := by
    refine (integrableOn_zero (μ := volume) (s := Set.Ioc 0 (1 / (M : ℝ)))).congr_fun
      (fun t ht => by
        unfold betaSweepStepIntegrand
        have hnot : ¬ (1 / (M : ℝ) < t ∧ t ≤ 1) := fun h => not_lt.mpr ht.2 h.1
        simp only [hnot, ↓reduceIte]) measurableSet_Ioc
  have hint_right : IntegrableOn (betaSweepStepIntegrand M b k γ)
      (Set.Ioc (1 / (M : ℝ)) 1) volume := by
    have hdisj_u : Set.Ioc (1 / (M : ℝ)) 1 =
        ⋃ u ∈ Ico 2 (M + 1), Set.Ioc (((u - 1 : ℕ) : ℝ) / (M : ℝ)) ((u : ℝ) / (M : ℝ)) := by
      ext t
      simp only [Set.mem_Ioc, Set.mem_iUnion, Finset.mem_Ico]
      constructor
      · rintro ⟨ht1, ht2⟩
        let u := ⌈(M : ℝ) * t⌉₊
        have h1lt : 1 < (M : ℝ) * t := by
          have := (div_lt_iff₀ hMpos).mp ht1; linarith
        have hu2 : 2 ≤ u := by
          have : 1 < u := Nat.lt_ceil.mpr (by simpa using h1lt)
          omega
        have huM : u ≤ M := Nat.ceil_le.mpr (by nlinarith)
        refine ⟨u, ⟨hu2, by omega⟩, ?_, ?_⟩
        · rw [div_lt_iff₀ hMpos, Nat.cast_sub (by omega : 1 ≤ u), Nat.cast_one]
          linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ (M : ℝ) * t)]
        · rw [le_div_iff₀ hMpos]
          linarith [Nat.le_ceil ((M : ℝ) * t)]
      · rintro ⟨u, ⟨hu2, huM1⟩, h1', h2'⟩
        exact ⟨(div_le_div_of_nonneg_right (by exact_mod_cast (show 1 ≤ u - 1 by omega))
          hMpos.le).trans_lt h1',
          h2'.trans ((div_le_one hMpos).mpr (by exact_mod_cast Nat.le_of_lt_succ huM1))⟩
    rw [hdisj_u]
    exact integrableOn_finset_iUnion.mpr hint_u
  rw [hsplit_set, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    hint_left hint_right, hzero_left, zero_add]

private theorem descFactorial_div_tendsto {x : ℝ} (k : ℕ) (f g : ℕ → ℕ)
    (hg : Tendsto g atTop atTop)
    (hf : Tendsto (fun M => (f M : ℝ) / (g M : ℝ)) atTop (𝓝 x)) :
    Tendsto (fun M => ((f M).descFactorial k : ℝ) / ((g M : ℝ) ^ k)) atTop (𝓝 (x ^ k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : Tendsto (fun M => ((f M : ℝ) - (k : ℝ)) / (g M : ℝ)) atTop (𝓝 x) := by
      have h0 : Tendsto (fun M : ℕ => (k : ℝ) / (g M : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hg)
      have h := hf.sub h0
      rw [sub_zero] at h
      exact h.congr fun M => (sub_div _ _ _).symm
    have hprod := ih.mul hstep
    rw [← pow_succ] at hprod
    refine hprod.congr' ?_
    filter_upwards [hg.eventually_ge_atTop 1] with M hM
    have hg0 : (g M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    by_cases hfk : k ≤ f M
    · rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hfk, pow_succ]
      field_simp
    · have h0 : (f M).descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      simp [h0]

/-- Key asymptotic theorem: for `1 < γ < 2` and every `2 ≤ k ≤ b`,
    `M^γ * p_{b, k}(M) → γ * ∫_0^1 x^(k - 2) (1 - x)^(b - k) betaCoalDensity γ x dx`.
    Source: freund2020, Theorem 2.1, pp. 5–6. -/
theorem betaSweep_scaled_mergerProb_tendsto {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 2)
    {b k : ℕ} (hk : 2 ≤ k) (hkb : k ≤ b) :
    Tendsto (fun M : ℕ => (M : ℝ) ^ γ * sweepMergerProb M (betaSweepPMF M γ) b k) atTop
      (𝓝 (γ * ∫ x in Set.Ioo (0 : ℝ) 1,
        x ^ (k - 2) * (1 - x) ^ (b - k) * betaCoalDensity γ x)) := by
  have hratio : Tendsto (fun M : ℕ => ((M : ℝ) / ((M - 1 : ℕ) : ℝ)) ^ γ) atTop (𝓝 1) := by
    have h1 : Tendsto (fun M : ℕ => (1 : ℝ) + 1 / ((M - 1 : ℕ) : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_sub_atTop_nat 1)))
    rw [add_zero] at h1
    have h2 : Tendsto (fun M : ℕ => (M : ℝ) / ((M - 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with M hM
      have hM1 : ((M - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hcast : (M : ℝ) = ((M - 1 : ℕ) : ℝ) + 1 := by
        have : M = (M - 1) + 1 := by omega
        exact_mod_cast this
      rw [hcast, add_div, div_self hM1]
    simpa using h2.rpow_const (Or.inl one_ne_zero)
  -- Apply Dominated Convergence to `∫ t in Ioo 0 1, betaSweepStepIntegrand (M + 2 * b + 2) b k γ t`
  let shift : ℕ := 2 * b + 2
  have hshift_tendsto : Tendsto (fun M : ℕ =>
      ∫ t in Set.Ioo (0 : ℝ) 1, betaSweepStepIntegrand (M + shift) b k γ t) atTop
      (𝓝 (∫ t in Set.Ioo (0 : ℝ) 1,
        γ * (t ^ (k - 2) * (1 - t) ^ (b - k) * betaCoalDensity γ t))) := by
    let bound (t : ℝ) : ℝ := ((2 : ℝ) ^ (b + 1) * γ) * betaCoalDensity γ t
    have hbound_int : IntegrableOn bound (Set.Ioo (0 : ℝ) 1) volume :=
      (integrableOn_betaCoalDensity hγ1 hγ2).const_mul _
    refine MeasureTheory.tendsto_integral_of_dominated_convergence bound ?_ hbound_int ?_ ?_
    · intro M
      -- `betaSweepStepIntegrand (M + shift) b k γ` is piecewise continuous on `(0, 1)`
      have hmeas : Measurable (betaSweepStepIntegrand (M + shift) b k γ) := by
        unfold betaSweepStepIntegrand betaSweepStepDensity
        have hceil : Measurable (fun t : ℝ => ⌈((M + shift : ℕ) : ℝ) * t⌉₊) :=
          Nat.measurable_ceil.comp (measurable_const.mul measurable_id)
        have hset : MeasurableSet {t : ℝ | 1 / ((M + shift : ℕ) : ℝ) < t ∧ t ≤ 1} :=
          (measurableSet_lt measurable_const measurable_id).inter
            (measurableSet_le measurable_id measurable_const)
        refine Measurable.ite hset ?_ measurable_const
        have hcoeff : Measurable (fun u : ℕ => ((u.descFactorial k : ℝ) *
            (((M + shift) - u).descFactorial (b - k) : ℝ)) /
            ((M + shift).descFactorial b : ℝ)) := measurable_of_countable _
        refine (hcoeff.comp hceil).mul ?_
        exact ((measurable_const.mul (measurable_id.pow_const _)).mul
          ((measurable_const.sub measurable_id).pow_const _))
      exact hmeas.aestronglyMeasurable
    · intro M
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have ht0 : 0 < t := ht.1
      rw [Real.norm_eq_abs]
      set N := M + shift
      have hN2b : 2 * b ≤ N := by omega
      have hNpos : (0 : ℝ) < N := by positivity
      unfold betaSweepStepIntegrand
      split_ifs with hcond
      · set u := ⌈(N : ℝ) * t⌉₊
        have hu2 : 2 ≤ u := by
          have h1 : 1 < (N : ℝ) * t := by
            have := (div_lt_iff₀ hNpos).mp hcond.1; linarith
          have : 1 < u := Nat.lt_ceil.mpr (by simpa using h1)
          omega
        have hu1_lt : ((u - 1 : ℕ) : ℝ) < (N : ℝ) * t := by
          rw [Nat.cast_sub (by omega : 1 ≤ u), Nat.cast_one]
          linarith [Nat.ceil_lt_add_one (mul_nonneg hNpos.le ht0.le)]
        have hu_le : (u : ℝ) ≤ 2 * ((u - 1 : ℕ) : ℝ) := by
          have : u ≤ 2 * (u - 1) := by omega
          exact_mod_cast this
        have hu_lt : (u : ℝ) < 2 * (N : ℝ) * t := by linarith
        have hdens_nn : 0 ≤ betaSweepStepDensity γ t := by
          unfold betaSweepStepDensity
          exact mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg ht0.le _))
            (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _)
        rw [abs_of_nonneg (mul_nonneg (by positivity) hdens_nn)]
        -- Bound `u.descFactorial k * (N - u).descFactorial (b - k) / N.descFactorial b`
        have hu_fac :
            (u.descFactorial k : ℝ) ≤ (u : ℝ) * ((u - 1 : ℕ) : ℝ) * (N : ℝ) ^ (k - 2) := by
          have huN : u ≤ N := Nat.ceil_le.mpr (by nlinarith [ht.2])
          have h1 : u.descFactorial k = u * (u - 1) * (u - 2).descFactorial (k - 2) := by
            have haux : ∀ j, j + 2 ≤ u →
                u.descFactorial (j + 2) = u * (u - 1) * (u - 2).descFactorial j := by
              intro j hj
              induction j with
              | zero => simp [Nat.descFactorial_succ, Nat.descFactorial_zero]; ring
              | succ j ih =>
                rw [show j + 1 + 2 = (j + 2) + 1 by omega, Nat.descFactorial_succ,
                  ih (by omega), Nat.descFactorial_succ, show u - (j + 2) = u - 2 - j by omega]
                ring
            by_cases hku : k ≤ u
            · obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
              rw [show j + 2 - 2 = j by omega]
              exact haux j hku
            · have h0 : u.descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
              have h0' : (u - 2).descFactorial (k - 2) = 0 :=
                Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
              rw [h0, h0', mul_zero]
          have h2 : (u - 2).descFactorial (k - 2) ≤ N ^ (k - 2) :=
            (Nat.descFactorial_le_pow (u - 2) (k - 2)).trans (Nat.pow_le_pow_left (by omega) _)
          rw [h1, Nat.cast_mul, Nat.cast_mul]
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast h2) (by positivity)
        have hrest_fac : ((N - u).descFactorial (b - k) : ℝ) ≤ (N : ℝ) ^ (b - k) := by
          have h1 : (N - u).descFactorial (b - k) ≤ N ^ (b - k) :=
            (Nat.descFactorial_le_pow (N - u) (b - k)).trans
              (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
          exact_mod_cast h1
        have hnum_le : (u.descFactorial k : ℝ) * ((N - u).descFactorial (b - k) : ℝ) ≤
            2 * t ^ 2 * (N : ℝ) ^ b := by
          have hpow_b : (N : ℝ) ^ 2 * (N : ℝ) ^ (k - 2) * (N : ℝ) ^ (b - k) = (N : ℝ) ^ b := by
            rw [← pow_add, ← pow_add]
            congr 1; omega
          have hprod_u : (u : ℝ) * ((u - 1 : ℕ) : ℝ) ≤ 2 * t ^ 2 * (N : ℝ) ^ 2 := by
            have := mul_le_mul hu_lt.le hu1_lt.le (by positivity) (by positivity)
            linarith
          calc (u.descFactorial k : ℝ) * ((N - u).descFactorial (b - k) : ℝ)
              ≤ ((u : ℝ) * ((u - 1 : ℕ) : ℝ) * (N : ℝ) ^ (k - 2)) * (N : ℝ) ^ (b - k) :=
                mul_le_mul hu_fac hrest_fac (by positivity) (by positivity)
            _ ≤ (2 * t ^ 2 * (N : ℝ) ^ 2) * (N : ℝ) ^ (k - 2) * (N : ℝ) ^ (b - k) := by
                have hnn : 0 ≤ (N : ℝ) ^ (k - 2) * (N : ℝ) ^ (b - k) := by positivity
                nlinarith
            _ = 2 * t ^ 2 * ((N : ℝ) ^ 2 * (N : ℝ) ^ (k - 2) * (N : ℝ) ^ (b - k)) := by ring
            _ = 2 * t ^ 2 * (N : ℝ) ^ b := by rw [hpow_b]
        have hden_ge : ((N : ℝ) / 2) ^ b ≤ (N.descFactorial b : ℝ) := by
          have hnat : ∀ j : ℕ, j ≤ b → ((N - b : ℕ) : ℝ) ^ j ≤ (N.descFactorial j : ℝ) := by
            intro j hj
            induction j with
            | zero => simp
            | succ j ih =>
              rw [Nat.descFactorial_succ, Nat.cast_mul, pow_succ']
              have hle : ((N - b : ℕ) : ℝ) ≤ ((N - j : ℕ) : ℝ) := by
                exact_mod_cast (show N - b ≤ N - j by omega)
              exact mul_le_mul hle (ih (by omega)) (by positivity) (by positivity)
          have hhalf : (N : ℝ) / 2 ≤ ((N - b : ℕ) : ℝ) := by
            rw [Nat.cast_sub (by omega : b ≤ N)]
            have : (2 : ℝ) * (b : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2b
            linarith
          exact (pow_le_pow_left₀ (by positivity) hhalf b).trans (hnat b le_rfl)
        have hfrac : ((u.descFactorial k : ℝ) * ((N - u).descFactorial (b - k) : ℝ)) /
            (N.descFactorial b : ℝ) ≤ (2 : ℝ) ^ (b + 1) * t ^ 2 := by
          calc ((u.descFactorial k : ℝ) * ((N - u).descFactorial (b - k) : ℝ)) /
                (N.descFactorial b : ℝ)
              ≤ (2 * t ^ 2 * (N : ℝ) ^ b) / ((N : ℝ) / 2) ^ b :=
                div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
            _ = (2 : ℝ) ^ (b + 1) * t ^ 2 := by
                rw [div_pow, pow_succ]
                field_simp
                ring
        have ht2_dens : t ^ 2 * betaSweepStepDensity γ t = γ * betaCoalDensity γ t := by
          unfold betaSweepStepDensity betaCoalDensity
          have hrp : t ^ 2 * t ^ (-γ - 1) = t ^ (1 - γ) := by
            rw [show t ^ 2 = t ^ (2 : ℝ) from by
              rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast],
              ← Real.rpow_add ht0]
            congr 1; ring
          calc t ^ 2 * (γ * t ^ (-γ - 1) * (1 - t) ^ (γ - 1))
              = γ * (t ^ 2 * t ^ (-γ - 1)) * (1 - t) ^ (γ - 1) := by ring
            _ = γ * (t ^ (1 - γ) * (1 - t) ^ (γ - 1)) := by rw [hrp]; ring
        calc (((u.descFactorial k : ℝ) * ((N - u).descFactorial (b - k) : ℝ)) /
              (N.descFactorial b : ℝ)) * betaSweepStepDensity γ t
            ≤ ((2 : ℝ) ^ (b + 1) * t ^ 2) * betaSweepStepDensity γ t :=
              mul_le_mul_of_nonneg_right hfrac hdens_nn
          _ = (2 : ℝ) ^ (b + 1) * (t ^ 2 * betaSweepStepDensity γ t) := by ring
          _ = bound t := by rw [ht2_dens]; dsimp [bound]; ring
      · rw [abs_zero]
        exact mul_nonneg (by positivity) (betaCoalDensity_nonneg ht)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have ht0 : 0 < t := ht.1
      have hg : Tendsto (fun M : ℕ => M + shift) atTop atTop := tendsto_add_atTop_nat shift
      have hceil_div : Tendsto (fun M : ℕ =>
          ((⌈((M + shift : ℕ) : ℝ) * t⌉₊ : ℕ) : ℝ) / ((M + shift : ℕ) : ℝ)) atTop (𝓝 t) := by
        have hinv : Tendsto (fun M : ℕ => 1 / ((M + shift : ℕ) : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hg)
        have hupper : Tendsto (fun M : ℕ => t + 1 / ((M + shift : ℕ) : ℝ)) atTop (𝓝 t) := by
          simpa only [add_zero] using hinv.const_add t
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
        · filter_upwards with M
          have hNp : (0 : ℝ) < ((M + shift : ℕ) : ℝ) := by positivity
          rw [le_div_iff₀ hNp, mul_comm]
          exact Nat.le_ceil _
        · filter_upwards with M
          have hNp : (0 : ℝ) < ((M + shift : ℕ) : ℝ) := by positivity
          rw [div_le_iff₀ hNp, add_mul, one_div_mul_cancel hNp.ne', mul_comm t]
          exact (Nat.ceil_lt_add_one (mul_nonneg hNp.le ht0.le)).le
      have hrem_div : Tendsto (fun M : ℕ =>
          ((((M + shift) - ⌈((M + shift : ℕ) : ℝ) * t⌉₊ : ℕ) : ℝ)) / ((M + shift : ℕ) : ℝ))
          atTop (𝓝 (1 - t)) := by
        have h1 := tendsto_const_nhds (x := (1 : ℝ)).sub hceil_div
        refine h1.congr' ?_
        filter_upwards with M
        have hNp : (0 : ℝ) < ((M + shift : ℕ) : ℝ) := by positivity
        have hle : ⌈((M + shift : ℕ) : ℝ) * t⌉₊ ≤ M + shift :=
          Nat.ceil_le.mpr (by nlinarith [ht.2])
        rw [Nat.cast_sub hle, sub_div, div_self hNp.ne']
      have hden_div : Tendsto (fun M : ℕ =>
          (((M + shift).descFactorial b : ℕ) : ℝ) / (((M + shift : ℕ) : ℝ) ^ b)) atTop (𝓝 1) := by
        have h1 := descFactorial_div_tendsto (x := 1) b (fun M => M + shift) (fun M => M + shift) hg
          (tendsto_const_nhds.congr' (Eventually.of_forall fun M => by
            have hNp : ((M + shift : ℕ) : ℝ) ≠ 0 := by positivity
            exact (div_self hNp).symm))
        simpa only [one_pow] using h1
      have hnum1 := descFactorial_div_tendsto (x := t) k
        (fun M => ⌈((M + shift : ℕ) : ℝ) * t⌉₊) (fun M => M + shift) hg hceil_div
      have hnum2 := descFactorial_div_tendsto (x := 1 - t) (b - k)
        (fun M => (M + shift) - ⌈((M + shift : ℕ) : ℝ) * t⌉₊) (fun M => M + shift) hg hrem_div
      have hfrac_lim : Tendsto (fun M : ℕ =>
          ((((⌈((M + shift : ℕ) : ℝ) * t⌉₊.descFactorial k : ℝ) *
            (((M + shift) - ⌈((M + shift : ℕ) : ℝ) * t⌉₊).descFactorial (b - k) : ℝ)) /
            ((M + shift).descFactorial b : ℝ))) * betaSweepStepDensity γ t)
          atTop (𝓝 (t ^ k * (1 - t) ^ (b - k) * betaSweepStepDensity γ t)) := by
        have hq := ((hnum1.mul hnum2).div hden_div one_ne_zero).mul_const (betaSweepStepDensity γ t)
        rw [div_one] at hq
        refine hq.congr' ?_
        filter_upwards with M
        simp only [Pi.div_apply]
        have hNp : ((M + shift : ℕ) : ℝ) ≠ 0 := by positivity
        have hpow : ((M + shift : ℕ) : ℝ) ^ k * ((M + shift : ℕ) : ℝ) ^ (b - k) =
            ((M + shift : ℕ) : ℝ) ^ b := by
          rw [← pow_add, Nat.add_sub_of_le hkb]
        rw [div_mul_div_comm, hpow, div_div_div_cancel_right₀ (pow_ne_zero b hNp)]
      have hlim_eq : t ^ k * (1 - t) ^ (b - k) * betaSweepStepDensity γ t =
          γ * (t ^ (k - 2) * (1 - t) ^ (b - k) * betaCoalDensity γ t) := by
        unfold betaSweepStepDensity betaCoalDensity
        have hk_eq : t ^ k = t ^ (k - 2) * t ^ 2 := by
          rw [← pow_add, Nat.sub_add_cancel hk]
        have hrp : t ^ 2 * t ^ (-γ - 1) = t ^ (1 - γ) := by
          rw [show t ^ 2 = t ^ (2 : ℝ) from by
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast],
            ← Real.rpow_add ht0]
          congr 1; ring
        rw [hk_eq]
        calc t ^ (k - 2) * t ^ 2 * (1 - t) ^ (b - k) * (γ * t ^ (-γ - 1) * (1 - t) ^ (γ - 1))
            = γ * (t ^ (k - 2) * (1 - t) ^ (b - k) *
                ((t ^ 2 * t ^ (-γ - 1)) * (1 - t) ^ (γ - 1))) := by
              ring
          _ = γ * (t ^ (k - 2) * (1 - t) ^ (b - k) * (t ^ (1 - γ) * (1 - t) ^ (γ - 1))) := by
              rw [hrp]
      rw [hlim_eq] at hfrac_lim
      refine hfrac_lim.congr' ?_
      have hsmall : ∀ᶠ M : ℕ in atTop, 1 / ((M + shift : ℕ) : ℝ) < t :=
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hg)).eventually
          (Iio_mem_nhds ht0)
      filter_upwards [hsmall] with M hM
      unfold betaSweepStepIntegrand
      simp only [hM, ht.2.le, and_self, ↓reduceIte]
  rw [integral_const_mul] at hshift_tendsto
  have hbase : Tendsto (fun M : ℕ =>
      ((M - 1 : ℕ) : ℝ) ^ γ * sweepMergerProb M (betaSweepPMF M γ) b k) atTop
      (𝓝 (γ * ∫ x in Set.Ioo (0 : ℝ) 1,
        x ^ (k - 2) * (1 - x) ^ (b - k) * betaCoalDensity γ x)) := by
    rw [← tendsto_add_atTop_iff_nat shift]
    refine hshift_tendsto.congr' ?_
    filter_upwards with M
    exact (betaSweep_mergerProb_eq_integral (by omega : 2 ≤ M + shift) hγ1 b k).symm
  have hprod := hratio.mul hbase
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with M hM
  have hM1pos : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < M - 1 by omega)
  rw [Real.div_rpow (by positivity) hM1pos.le, ← mul_assoc,
    div_mul_cancel₀ _ (Real.rpow_pos_of_pos hM1pos γ).ne']

/-- Exact asymptotic scaling of the pair coalescence probability:
    `M^γ * c_M → γ * B(2 - γ, γ)`.
    Source: freund2020, Theorem 2.1, pp. 5–6. -/
theorem betaSweep_pairCoalProb_tendsto {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 2) :
    Tendsto (fun M : ℕ => (M : ℝ) ^ γ * sweepMergerProb M (betaSweepPMF M γ) 2 2) atTop
      (𝓝 (γ * betaCoalNorm γ)) := by
  have h := betaSweep_scaled_mergerProb_tendsto hγ1 hγ2 (b := 2) (k := 2) le_rfl le_rfl
  simpa only [Nat.sub_self, pow_zero, mul_one, one_mul, betaCoalNorm] using h

/-- Exact `k`-merger rate ratio convergence to the `Beta(2 - γ, γ)` coalescent rates:
    `p_{b, k}(M) / c_M → λ_{b, k}^{Beta(2 - γ, γ)}`.
    Source: freund2020, Theorem 2.1, pp. 5–6. -/
theorem betaSweep_mergerProb_ratio_tendsto {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 2)
    {b k : ℕ} (hk : 2 ≤ k) (hkb : k ≤ b) :
    Tendsto (fun M : ℕ =>
        sweepMergerProb M (betaSweepPMF M γ) b k / sweepMergerProb M (betaSweepPMF M γ) 2 2)
      atTop (𝓝 (lambdaRate (betaCoalescentMeasure γ) b k)) := by
  have hC0 : γ * betaCoalNorm γ ≠ 0 :=
    (mul_pos (by linarith) (betaCoalNorm_pos hγ1 hγ2)).ne'
  have hdiv := (betaSweep_scaled_mergerProb_tendsto hγ1 hγ2 hk hkb).div
    (betaSweep_pairCoalProb_tendsto hγ1 hγ2) hC0
  have htarget :
      (γ * ∫ x in Set.Ioo (0 : ℝ) 1, x ^ (k - 2) * (1 - x) ^ (b - k) * betaCoalDensity γ x) /
        (γ * betaCoalNorm γ) = lambdaRate (betaCoalescentMeasure γ) b k := by
    rw [lambdaRate_betaCoalescentMeasure hγ1 hγ2 b k,
      mul_div_mul_left _ _ (by linarith : γ ≠ 0)]
  rw [htarget] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with M hM
  have hMγ : ((M : ℝ) ^ γ) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) γ).ne'
  exact mul_div_mul_left _ _ hMγ

/-- Entrywise generator convergence of `betaSweepModel M γ` to `lambdaPartitionChain (Fin n)
    (betaCoalescentMeasure γ)` along `c_M = p_{2, 2}(M)`.
    Source: freund2020, Theorem 2.1, pp. 5–6. -/
theorem betaSweep_scaled_generator_tendsto (n : ℕ) {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 2)
    (π σ : Finpartition (univ : Finset (Fin n))) :
    Tendsto (fun M : ℕ =>
        if hM : max n 2 ≤ M then
          ((betaSweepModel M ((le_max_right n 2).trans hM) γ (by linarith)).ancestralMatrix
              (Fin n) π σ - (1 : Matrix _ _ ℝ) π σ) /
            sweepMergerProb M (betaSweepPMF M γ) 2 2
        else 0)
      atTop (𝓝 ((lambdaPartitionChain (Fin n) (betaCoalescentMeasure γ)).Q π σ)) := by
  classical
  rw [lambdaPartitionChain_Q]
  unfold lambdaPartitionQ lambdaPartitionRate
  by_cases hσπ : σ = π
  · subst σ
    have hno : ∑ s ∈ mergeSets π,
        (if mergeBlocks π s = π then
          lambdaRate (betaCoalescentMeasure γ) π.parts.card s.card else 0) = 0 := by
      refine Finset.sum_eq_zero fun s hs => ?_
      obtain ⟨hsub, hs2⟩ := mem_mergeSets.mp hs
      have hne : mergeBlocks π s ≠ π := fun h => by
        have hc := card_parts_mergeBlocks_add hsub hs2; rw [h] at hc; omega
      simp [hne]
    rw [hno]
    simp only [↓reduceIte, zero_sub]
    have hsum : Tendsto (fun M : ℕ =>
        -(∑ s ∈ mergeSets π,
          sweepMergerProb M (betaSweepPMF M γ) π.parts.card s.card /
            sweepMergerProb M (betaSweepPMF M γ) 2 2)) atTop
        (𝓝 (-(∑ s ∈ mergeSets π, lambdaRate (betaCoalescentMeasure γ) π.parts.card s.card))) := by
      refine Tendsto.neg (tendsto_finsetSum _ fun s hs => ?_)
      obtain ⟨hsub, hs2⟩ := mem_mergeSets.mp hs
      exact betaSweep_mergerProb_ratio_tendsto hγ1 hγ2 hs2 (Finset.card_le_card hsub)
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop (max n 2)] with M hM
    simp only [hM, ↓reduceDIte]
    rw [betaSweepModel,
      singleSweepModel_ancestralMatrix_diag ((le_max_right n 2).trans hM) _ _ _
        (betaSweepPMF_zero M γ)
        (by simpa only [Fintype.card_fin] using (le_max_left n 2).trans hM) π,
      Matrix.one_apply_eq, sub_sub_cancel_left, neg_div, Finset.sum_div]
  · rw [ite_eq_right hσπ, sub_zero]
    by_cases hex : ∃ s ∈ mergeSets π, mergeBlocks π s = σ
    · obtain ⟨s, hs, rfl⟩ := hex
      obtain ⟨hsub, hs2⟩ := mem_mergeSets.mp hs
      have hlim := betaSweep_mergerProb_ratio_tendsto hγ1 hγ2 hs2 (Finset.card_le_card hsub)
      have hQ : ∑ t ∈ mergeSets π, (if mergeBlocks π t = mergeBlocks π s then
            lambdaRate (betaCoalescentMeasure γ) π.parts.card t.card else 0) =
          lambdaRate (betaCoalescentMeasure γ) π.parts.card s.card := by
        rw [Finset.sum_eq_single s]
        · simp
        · intro t ht hts
          have hne : mergeBlocks π t ≠ mergeBlocks π s := fun h =>
            hts (mergeBlocks_injOn_mergeSets π ht hs h)
          simp [hne]
        · intro h; exact absurd hs h
      rw [hQ]
      refine hlim.congr' ?_
      filter_upwards [eventually_ge_atTop (max n 2)] with M hM
      simp only [hM, ↓reduceDIte]
      rw [betaSweepModel,
        singleSweepModel_ancestralMatrix_mergeBlocks ((le_max_right n 2).trans hM) _ _ _
          (betaSweepPMF_zero M γ) π hs,
        Matrix.one_apply_ne (Ne.symm hσπ), sub_zero]
    · push Not at hex
      have hQ : ∑ s ∈ mergeSets π, (if mergeBlocks π s = σ then
          lambdaRate (betaCoalescentMeasure γ) π.parts.card s.card else 0) = 0 :=
        Finset.sum_eq_zero fun s hs => by simp [hex s hs]
      rw [hQ]
      refine (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_
      filter_upwards [eventually_ge_atTop (max n 2)] with M hM
      simp only [hM, ↓reduceDIte]
      rw [betaSweepModel,
        singleSweepModel_ancestralMatrix_eq_zero_of_not_mergeBlocks ((le_max_right n 2).trans hM)
          _ _ _ (betaSweepPMF_zero M γ) π σ hσπ hex,
        Matrix.one_apply_ne (Ne.symm hσπ), sub_zero, zero_div]

end BetaMergerAsymptotics

section BetaVaryingSizeLimit

/-- Coalescent time step `c_N = γ B(2 - γ, γ) (N + 2)^{-γ}` for the modified-Moran scaling limit.
    Source: freund2020, Theorem 2.1, pp. 5–6. -/
noncomputable def betaTimeStep (γ : ℝ) (N : ℕ) : ℝ :=
  (γ * betaCoalNorm γ) * ((N + 2 : ℕ) : ℝ) ^ (-γ)

theorem betaTimeStep_pos {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 2) (N : ℕ) :
    0 < betaTimeStep γ N :=
  mul_pos (mul_pos (by linarith) (betaCoalNorm_pos hγ1 hγ2))
    (Real.rpow_pos_of_pos (by positivity) _)

theorem tendsto_betaTimeStep_zero {γ : ℝ} (hγ1 : 1 < γ) :
    Tendsto (betaTimeStep γ) atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℕ => ((N + 2 : ℕ) : ℝ) ^ (-γ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith : 0 < γ)).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
  unfold betaTimeStep
  simpa only [mul_zero] using h1.const_mul (γ * betaCoalNorm γ)

/-- Population-size schedule `N_r = max (max n 2) ⌊(N + 2) ν(r · c_N)⌋₊` for the variable-size
    modified-Moran Cannings model.
    Source: freund2020, Theorem 2.1, Eq. (4), pp. 4–6. -/
noncomputable def betaSizeSchedule (n : ℕ) (γ : ℝ) (ν : ℝ → ℝ) (N r : ℕ) : ℕ :=
  max (max n 2) ⌊((N + 2 : ℕ) : ℝ) * ν ((r : ℝ) * betaTimeStep γ N)⌋₊

theorem le_betaSizeSchedule_n (n : ℕ) (γ : ℝ) (ν : ℝ → ℝ) (N r : ℕ) :
    n ≤ betaSizeSchedule n γ ν N r :=
  (le_max_left n 2).trans (le_max_left _ _)

theorem two_le_betaSizeSchedule (n : ℕ) (γ : ℝ) (ν : ℝ → ℝ) (N r : ℕ) :
    2 ≤ betaSizeSchedule n γ ν N r :=
  (le_max_right n 2).trans (le_max_left _ _)

/-- Step-`r` ancestral partition chain of the varying-size modified-Moran Cannings model. -/
noncomputable def betaVaryingStep (n : ℕ) (γ : ℝ) (hγ : 0 < γ) (ν : ℝ → ℝ) (N r : ℕ) :
    FinChain (Finpartition (univ : Finset (Fin n))) :=
  (betaSweepModel (betaSizeSchedule n γ ν N r)
    (two_le_betaSizeSchedule n γ ν N r) γ hγ).ancestralChain
    (Fin n) (by simpa only [Fintype.card_fin] using le_betaSizeSchedule_n n γ ν N r)

/-- Step-`r` pair coalescence weight `h_r = c_{N_r} = p_{2, 2}(N_r)`. -/
noncomputable def betaVaryingStepWeight (n : ℕ) (γ : ℝ) (ν : ℝ → ℝ) (N r : ℕ) : ℝ :=
  sweepMergerProb (betaSizeSchedule n γ ν N r) (betaSweepPMF (betaSizeSchedule n γ ν N r) γ) 2 2

theorem betaVaryingStepWeight_nonneg (n : ℕ) {γ : ℝ} (hγ : 0 < γ) (ν : ℝ → ℝ) (N r : ℕ) :
    0 ≤ betaVaryingStepWeight n γ ν N r :=
  sweepMergerProb_nonneg _ (betaSweepPMF_nonneg (two_le_betaSizeSchedule n γ ν N r) hγ) 2 2

theorem betaVaryingStep_monotone (n : ℕ) (γ : ℝ) (hγ : 0 < γ) (ν : ℝ → ℝ) (N r : ℕ)
    (π σ : Finpartition (univ : Finset (Fin n)))
    (hne : (betaVaryingStep n γ hγ ν N r).P π σ ≠ 0) : π ≤ σ := by
  by_contra hnot
  exact hne ((betaSweepModel _ _ _ _).ancestralMatrix_eq_zero_of_not_refines hnot)

theorem betaSizeSchedule_uniform_large (n : ℕ) {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 2)
    {ν : ℝ → ℝ} (hν : IsPositiveContinuousProfile ν) {T : ℝ} (hT : 0 ≤ T) (M₀ : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ k ≤ ⌊T / betaTimeStep γ N⌋₊, M₀ ≤ betaSizeSchedule n γ ν N k := by
  obtain ⟨c_min, hc_min, hlow⟩ := hν.exists_pos_lower hT
  have hbig : ∀ᶠ N : ℕ in atTop, ((M₀ : ℝ) + 1) / c_min ≤ ((N + 2 : ℕ) : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)).eventually_ge_atTop _
  filter_upwards [hbig] with N hN k hk
  have hts : 0 < betaTimeStep γ N := betaTimeStep_pos hγ1 hγ2 N
  have hkt : (k : ℝ) * betaTimeStep γ N ≤ T := by
    have hfl : (⌊T / betaTimeStep γ N⌋₊ : ℝ) * betaTimeStep γ N ≤ T :=
      (mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg hT
        hts.le)) hts.le).trans_eq (div_mul_cancel₀ T hts.ne')
    have hk' : (k : ℝ) ≤ (⌊T / betaTimeStep γ N⌋₊ : ℝ) := by exact_mod_cast hk
    nlinarith
  have hv_ge : c_min ≤ ν ((k : ℝ) * betaTimeStep γ N) := hlow _ ⟨by positivity, hkt⟩
  have hprod : (M₀ : ℝ) + 1 ≤ ((N + 2 : ℕ) : ℝ) * ν ((k : ℝ) * betaTimeStep γ N) := by
    have h1 : (M₀ : ℝ) + 1 ≤ ((N + 2 : ℕ) : ℝ) * c_min := (div_le_iff₀ hc_min).mp hN
    exact h1.trans (mul_le_mul_of_nonneg_left hv_ge (by positivity))
  exact (Nat.le_floor (by linarith)).trans (le_max_right _ _)

theorem betaVarying_stepWeight_bound (n : ℕ) {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 2)
    {ν : ℝ → ℝ} (hν : IsPositiveContinuousProfile ν) {T : ℝ} (hT : 0 ≤ T) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ N in atTop, ∀ k ≤ ⌊T / betaTimeStep γ N⌋₊,
      betaVaryingStepWeight n γ ν N k ≤ K * betaTimeStep γ N := by
  obtain ⟨c_min, hc_min, hlow⟩ := hν.exists_pos_lower hT
  have hC0 : 0 < γ * betaCoalNorm γ := mul_pos (by linarith) (betaCoalNorm_pos hγ1 hγ2)
  obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp
    ((betaSweep_pairCoalProb_tendsto hγ1 hγ2).eventually
      (Iio_mem_nhds (show γ * betaCoalNorm γ < 2 * (γ * betaCoalNorm γ) by linarith)))
  refine ⟨2 * (2 / c_min) ^ γ, by positivity, ?_⟩
  have hbig : ∀ᶠ N : ℕ in atTop,
      max (4 / c_min) ((((max M₁ 2 : ℕ) : ℝ) + 1) / c_min) ≤ ((N + 2 : ℕ) : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)).eventually_ge_atTop _
  filter_upwards [hbig] with N hN k hk
  have hts : 0 < betaTimeStep γ N := betaTimeStep_pos hγ1 hγ2 N
  have hkt : (k : ℝ) * betaTimeStep γ N ≤ T := by
    have hfl : (⌊T / betaTimeStep γ N⌋₊ : ℝ) * betaTimeStep γ N ≤ T :=
      (mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg hT
        hts.le)) hts.le).trans_eq (div_mul_cancel₀ T hts.ne')
    have hk' : (k : ℝ) ≤ (⌊T / betaTimeStep γ N⌋₊ : ℝ) := by exact_mod_cast hk
    nlinarith
  have hv_ge : c_min ≤ ν ((k : ℝ) * betaTimeStep γ N) := hlow _ ⟨by positivity, hkt⟩
  set M_real := ((N + 2 : ℕ) : ℝ)
  set Nr := betaSizeSchedule n γ ν N k
  have hM_ge : ((max M₁ 2 : ℕ) : ℝ) + 1 ≤ M_real * c_min :=
    (div_le_iff₀ hc_min).mp ((le_max_right _ _).trans hN)
  have hM_ge4 : 4 ≤ M_real * c_min :=
    (div_le_iff₀ hc_min).mp ((le_max_left _ _).trans hN)
  have hMv : M_real * c_min ≤ M_real * ν ((k : ℝ) * betaTimeStep γ N) :=
    mul_le_mul_of_nonneg_left hv_ge (by positivity)
  have hNr_M1 : M₁ ≤ Nr := by
    have h1 : (M₁ : ℝ) ≤ M_real * ν ((k : ℝ) * betaTimeStep γ N) := by
      have : (M₁ : ℝ) ≤ ((max M₁ 2 : ℕ) : ℝ) := by exact_mod_cast le_max_left M₁ 2
      linarith
    exact (Nat.le_floor h1).trans (le_max_right _ _)
  have hNr_half : M_real * c_min / 2 ≤ (Nr : ℝ) := by
    have h1 : (⌊M_real * ν ((k : ℝ) * betaTimeStep γ N)⌋₊ : ℝ) ≤ (Nr : ℝ) := by
      exact_mod_cast le_max_right (max n 2) _
    linarith [Nat.lt_floor_add_one (M_real * ν ((k : ℝ) * betaTimeStep γ N))]
  have hNr_pos : (0 : ℝ) < (Nr : ℝ) := by linarith
  have hbound_Nr : (Nr : ℝ) ^ γ * betaVaryingStepWeight n γ ν N k ≤ 2 * (γ * betaCoalNorm γ) :=
    (hM₁ Nr hNr_M1).le
  have hNr_rpow : (M_real * c_min / 2) ^ γ ≤ (Nr : ℝ) ^ γ :=
    Real.rpow_le_rpow (by positivity) hNr_half (by linarith)
  have hle : betaVaryingStepWeight n γ ν N k ≤
      2 * (γ * betaCoalNorm γ) / (M_real * c_min / 2) ^ γ := by
    rw [le_div_iff₀ (Real.rpow_pos_of_pos (by positivity) γ), mul_comm]
    exact (mul_le_mul_of_nonneg_right hNr_rpow
      (betaVaryingStepWeight_nonneg n (by linarith) ν N k)).trans hbound_Nr
  refine hle.trans (le_of_eq ?_)
  unfold betaTimeStep
  have hsplit : (M_real * c_min / 2) ^ γ = M_real ^ γ * (c_min / 2) ^ γ := by
    rw [mul_div_assoc, Real.mul_rpow (by positivity) (by positivity)]
  rw [hsplit, Real.rpow_neg (by positivity : 0 ≤ M_real), ← div_eq_mul_inv,
    show (2 / c_min) ^ γ = ((c_min / 2) ^ γ)⁻¹ from by
      rw [← Real.inv_rpow (by positivity), inv_div]]
  field_simp

theorem betaVarying_clock_sum_tendsto (n : ℕ) {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 2)
    {ν : ℝ → ℝ} (hν : IsPositiveContinuousProfile ν) (s t : ℝ≥0) (hst : s ≤ t) :
    Tendsto (fun N => ∑ k ∈ Ico ⌊(s : ℝ) / betaTimeStep γ N⌋₊ ⌊(t : ℝ) / betaTimeStep γ N⌋₊,
      betaVaryingStepWeight n γ ν N k) atTop
      (𝓝 ((powerClock ν γ t : ℝ) - (powerClock ν γ s : ℝ))) := by
  rw [powerClock_sub hν γ s t]
  have hriem := tendsto_riemannSum_Ico_of_continuousOn (hν.continuousOn_rpow_neg γ)
    (betaTimeStep_pos hγ1 hγ2) (tendsto_betaTimeStep_zero hγ1) s.property
    (NNReal.coe_le_coe.mpr hst)
  obtain ⟨c_min, hc_min, hlow⟩ := hν.exists_pos_lower (show (0 : ℝ) ≤ (t : ℝ) from t.property)
  have hC0 : 0 < γ * betaCoalNorm γ := mul_pos (by linarith) (betaCoalNorm_pos hγ1 hγ2)
  have hdiff : Tendsto (fun N =>
      (∑ k ∈ Ico ⌊(s : ℝ) / betaTimeStep γ N⌋₊ ⌊(t : ℝ) / betaTimeStep γ N⌋₊,
        betaVaryingStepWeight n γ ν N k) -
      (∑ k ∈ Ico ⌊(s : ℝ) / betaTimeStep γ N⌋₊ ⌊(t : ℝ) / betaTimeStep γ N⌋₊,
        betaTimeStep γ N * (ν ((k : ℝ) * betaTimeStep γ N)) ^ (-γ))) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let D : ℝ := (2 / c_min) ^ γ * ((t : ℝ) + 1) + 1
    have hD : 0 < D := by positivity
    let η : ℝ := min (1 / 2) (ε / (4 * D))
    have hη : 0 < η := lt_min (by norm_num) (by positivity)
    -- Step A: `|M^γ c_M / C0 - 1| ≤ η` for `M ≥ M₁`
    have hratio1 : Tendsto (fun M : ℕ =>
        (M : ℝ) ^ γ * sweepMergerProb M (betaSweepPMF M γ) 2 2 / (γ * betaCoalNorm γ))
        atTop (𝓝 1) := by
      simpa [div_self hC0.ne'] using (betaSweep_pairCoalProb_tendsto hγ1 hγ2).div_const
        (γ * betaCoalNorm γ)
    obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp hratio1 η hη
    -- Step B: `|(1 - 1 / x)^(-γ) - 1| ≤ η` for large `x`
    have hpow_lim : Tendsto (fun x : ℝ => (1 - x⁻¹) ^ (-γ)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun x : ℝ => 1 - x⁻¹) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub tendsto_inv_atTop_zero
      rw [sub_zero] at h1
      simpa using h1.rpow_const (Or.inl one_ne_zero)
    obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp
      (hpow_lim.eventually (Metric.ball_mem_nhds (1 : ℝ) hη))
    let X := max (max X₁ 4) (max ((M₁ : ℝ) + 2) (((max n 2 : ℕ) : ℝ) + 2))
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
      ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)).eventually_ge_atTop
        (X / c_min))
    refine ⟨N₀, fun N hN => ?_⟩
    have hts : 0 < betaTimeStep γ N := betaTimeStep_pos hγ1 hγ2 N
    rw [Real.dist_eq, sub_zero, ← Finset.sum_sub_distrib]
    have hterm : ∀ k ∈ Ico ⌊(s : ℝ) / betaTimeStep γ N⌋₊ ⌊(t : ℝ) / betaTimeStep γ N⌋₊,
        |betaVaryingStepWeight n γ ν N k -
          betaTimeStep γ N * (ν ((k : ℝ) * betaTimeStep γ N)) ^ (-γ)| ≤
        (3 * η * (2 / c_min) ^ γ) * betaTimeStep γ N := by
      intro k hk
      have hkt : (k : ℝ) * betaTimeStep γ N ≤ (t : ℝ) := by
        have hklt : k < ⌊(t : ℝ) / betaTimeStep γ N⌋₊ := (Finset.mem_Ico.mp hk).2
        have hfl : (⌊(t : ℝ) / betaTimeStep γ N⌋₊ : ℝ) * betaTimeStep γ N ≤ (t : ℝ) :=
          (mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg t.property
            hts.le)) hts.le).trans_eq (div_mul_cancel₀ (t : ℝ) hts.ne')
        have hk' : (k : ℝ) ≤ (⌊(t : ℝ) / betaTimeStep γ N⌋₊ : ℝ) := by exact_mod_cast hklt.le
        nlinarith
      have hv_ge : c_min ≤ ν ((k : ℝ) * betaTimeStep γ N) := hlow _ ⟨by positivity, hkt⟩
      set v := ν ((k : ℝ) * betaTimeStep γ N)
      set M_real := ((N + 2 : ℕ) : ℝ)
      have hM_pos : 0 < M_real := by positivity
      have hv_pos : 0 < v := hc_min.trans_le hv_ge
      have hXle : X ≤ M_real * v :=
        ((div_le_iff₀ hc_min).mp (hN₀ N hN)).trans (mul_le_mul_of_nonneg_left hv_ge hM_pos.le)
      have hMv_X1 : X₁ ≤ M_real * v :=
        ((le_max_left _ _).trans (le_max_left _ _)).trans hXle
      have hMv_4 : 4 ≤ M_real * v :=
        ((le_max_right _ _).trans (le_max_left _ _)).trans hXle
      have hMv_M1 : (M₁ : ℝ) + 2 ≤ M_real * v :=
        ((le_max_left _ _).trans (le_max_right _ _)).trans hXle
      have hMv_n : ((max n 2 : ℕ) : ℝ) + 2 ≤ M_real * v :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans hXle
      have hsched : betaSizeSchedule n γ ν N k = ⌊M_real * v⌋₊ :=
        max_eq_right (Nat.le_floor (by linarith))
      set Nr := betaSizeSchedule n γ ν N k
      have hNr_M1 : M₁ ≤ Nr := by
        rw [hsched]; exact Nat.le_floor (by linarith)
      have hNr_le : (Nr : ℝ) ≤ M_real * v := by
        rw [hsched]; exact Nat.floor_le (by positivity)
      have hNr_gt : M_real * v - 1 < (Nr : ℝ) := by
        rw [hsched]; linarith [Nat.lt_floor_add_one (M_real * v)]
      have hNr_pos : (0 : ℝ) < (Nr : ℝ) := by linarith
      -- Compare `Nr^(-γ)` and `(M_real * v)^(-γ)`
      have hpow_lo : (M_real * v) ^ (-γ) ≤ (Nr : ℝ) ^ (-γ) :=
        Real.rpow_le_rpow_of_nonpos hNr_pos hNr_le (by linarith)
      have hpow_hi : (Nr : ℝ) ^ (-γ) ≤ (M_real * v - 1) ^ (-γ) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) hNr_gt.le (by linarith)
      have hfactor :
          (M_real * v - 1) ^ (-γ) = (M_real * v) ^ (-γ) * (1 - (M_real * v)⁻¹) ^ (-γ) := by
        have h1 : M_real * v - 1 = (M_real * v) * (1 - (M_real * v)⁻¹) := by
          have hne : M_real * v ≠ 0 := by linarith
          field_simp
        rw [h1, Real.mul_rpow (by positivity) (by
          have : (M_real * v)⁻¹ ≤ 1 / 4 := by
            rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hMv_4
          linarith)]
      have hX1_err : |(1 - (M_real * v)⁻¹) ^ (-γ) - 1| < η := by
        simpa [Real.dist_eq] using hX₁ (M_real * v) hMv_X1
      have hratio_Nr :
          |(Nr : ℝ) ^ γ * betaVaryingStepWeight n γ ν N k / (γ * betaCoalNorm γ) - 1| < η := by
        simpa [Real.dist_eq, betaVaryingStepWeight] using hM₁ Nr hNr_M1
      -- Combine relative errors from `c_{Nr}` and `(Nr / (M_real * v))^(-γ)`
      set R_val := betaTimeStep γ N * v ^ (-γ)
      have hR_eq : R_val = (γ * betaCoalNorm γ) * (M_real * v) ^ (-γ) := by
        dsimp [R_val]; unfold betaTimeStep
        rw [Real.mul_rpow hM_pos.le hv_pos.le]; ring
      set α₁ := (Nr : ℝ) ^ γ * betaVaryingStepWeight n γ ν N k / (γ * betaCoalNorm γ)
      set α₂ := (Nr : ℝ) ^ (-γ) / (M_real * v) ^ (-γ)
      have hα₂_ge : 1 ≤ α₂ := (one_le_div (Real.rpow_pos_of_pos (by positivity) _)).mpr hpow_lo
      have hα₂_le : α₂ ≤ 1 + η := by
        rw [div_le_iff₀ (Real.rpow_pos_of_pos (by positivity) _)]
        have h1 : (1 - (M_real * v)⁻¹) ^ (-γ) ≤ 1 + η := by linarith [(abs_lt.mp hX1_err).2]
        calc (Nr : ℝ) ^ (-γ) ≤ (M_real * v - 1) ^ (-γ) := hpow_hi
          _ = (M_real * v) ^ (-γ) * (1 - (M_real * v)⁻¹) ^ (-γ) := hfactor
          _ ≤ (M_real * v) ^ (-γ) * (1 + η) :=
              mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos (by positivity) _).le
          _ = (1 + η) * (M_real * v) ^ (-γ) := by ring
      have hα₂_err : |α₂ - 1| ≤ η := by
        rw [abs_of_nonneg (by linarith)]; linarith
      have hα₁_err : |α₁ - 1| ≤ η := hratio_Nr.le
      have hprod_eq : betaVaryingStepWeight n γ ν N k = α₁ * α₂ * R_val := by
        rw [hR_eq]
        dsimp [α₁, α₂]
        have h1 : (Nr : ℝ) ^ γ * (Nr : ℝ) ^ (-γ) = 1 := by
          rw [← Real.rpow_add hNr_pos, add_neg_cancel, Real.rpow_zero]
        have hne1 : (M_real * v) ^ (-γ) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
        have hne2 : (Nr : ℝ) ^ γ ≠ 0 := (Real.rpow_pos_of_pos hNr_pos _).ne'
        have hbn : betaCoalNorm γ ≠ 0 := (betaCoalNorm_pos hγ1 hγ2).ne'
        have hγ0 : γ ≠ 0 := by linarith
        calc betaVaryingStepWeight n γ ν N k
            = betaVaryingStepWeight n γ ν N k * ((Nr : ℝ) ^ γ * (Nr : ℝ) ^ (-γ)) := by
              rw [h1, mul_one]
          _ = ((Nr : ℝ) ^ γ * betaVaryingStepWeight n γ ν N k / (γ * betaCoalNorm γ)) *
                ((Nr : ℝ) ^ (-γ) / (M_real * v) ^ (-γ)) *
                ((γ * betaCoalNorm γ) * (M_real * v) ^ (-γ)) := by field_simp
      have hα_diff : |α₁ * α₂ - 1| ≤ 3 * η := by
        have hdecomp : α₁ * α₂ - 1 = (α₁ - 1) * α₂ + (α₂ - 1) := by ring
        rw [hdecomp]
        have hα₂_bd : |α₂| ≤ 2 := by
          rw [abs_of_nonneg (by linarith)]
          have : η ≤ 1 / 2 := min_le_left _ _
          linarith
        calc |(α₁ - 1) * α₂ + (α₂ - 1)|
            ≤ |(α₁ - 1) * α₂| + |α₂ - 1| := abs_add_le _ _
          _ = |α₁ - 1| * |α₂| + |α₂ - 1| := by rw [abs_mul]
          _ ≤ η * 2 + η := add_le_add (mul_le_mul hα₁_err hα₂_bd (abs_nonneg _) hη.le) hα₂_err
          _ = 3 * η := by ring
      have hR_le : R_val ≤ (2 / c_min) ^ γ * betaTimeStep γ N := by
        dsimp [R_val]
        rw [mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ hts.le
        have h1 : v ^ (-γ) ≤ c_min ^ (-γ) := Real.rpow_le_rpow_of_nonpos hc_min hv_ge (by linarith)
        have h2 : c_min ^ (-γ) ≤ (2 / c_min) ^ γ := by
          rw [Real.rpow_neg hc_min.le, ← Real.inv_rpow hc_min.le]
          refine Real.rpow_le_rpow (by positivity) ?_ (by linarith)
          rw [inv_eq_one_div]
          exact div_le_div_of_nonneg_right (by norm_num) hc_min.le
        exact h1.trans h2
      have hR_nn : 0 ≤ R_val := by dsimp [R_val]; positivity
      rw [hprod_eq, show α₁ * α₂ * R_val - R_val = (α₁ * α₂ - 1) * R_val by ring, abs_mul,
        abs_of_nonneg hR_nn]
      calc |α₁ * α₂ - 1| * R_val
          ≤ (3 * η) * ((2 / c_min) ^ γ * betaTimeStep γ N) :=
            mul_le_mul hα_diff hR_le hR_nn (by positivity)
        _ = 3 * η * (2 / c_min) ^ γ * betaTimeStep γ N := by ring
    calc |∑ k ∈ Ico ⌊(s : ℝ) / betaTimeStep γ N⌋₊ ⌊(t : ℝ) / betaTimeStep γ N⌋₊,
            (betaVaryingStepWeight n γ ν N k -
              betaTimeStep γ N * (ν ((k : ℝ) * betaTimeStep γ N)) ^ (-γ))|
        ≤ ∑ k ∈ Ico ⌊(s : ℝ) / betaTimeStep γ N⌋₊ ⌊(t : ℝ) / betaTimeStep γ N⌋₊,
            |betaVaryingStepWeight n γ ν N k -
              betaTimeStep γ N * (ν ((k : ℝ) * betaTimeStep γ N)) ^ (-γ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Ico ⌊(s : ℝ) / betaTimeStep γ N⌋₊ ⌊(t : ℝ) / betaTimeStep γ N⌋₊,
            (3 * η * (2 / c_min) ^ γ) * betaTimeStep γ N := Finset.sum_le_sum hterm
      _ = ((⌊(t : ℝ) / betaTimeStep γ N⌋₊ - ⌊(s : ℝ) / betaTimeStep γ N⌋₊ : ℕ) : ℝ) *
            ((3 * η * (2 / c_min) ^ γ) * betaTimeStep γ N) := by simp [Nat.card_Ico]
      _ < ε := by
          have hcard_le : ((⌊(t : ℝ) / betaTimeStep γ N⌋₊ -
              ⌊(s : ℝ) / betaTimeStep γ N⌋₊ : ℕ) : ℝ) * betaTimeStep γ N ≤ (t : ℝ) + 1 := by
            have hsub : ⌊(t : ℝ) / betaTimeStep γ N⌋₊ - ⌊(s : ℝ) / betaTimeStep γ N⌋₊ ≤
                ⌊(t : ℝ) / betaTimeStep γ N⌋₊ := Nat.sub_le _ _
            have h1 : ((⌊(t : ℝ) / betaTimeStep γ N⌋₊ -
                ⌊(s : ℝ) / betaTimeStep γ N⌋₊ : ℕ) : ℝ) ≤
                (⌊(t : ℝ) / betaTimeStep γ N⌋₊ : ℝ) := by exact_mod_cast hsub
            have hfl : (⌊(t : ℝ) / betaTimeStep γ N⌋₊ : ℝ) * betaTimeStep γ N ≤ (t : ℝ) :=
              (mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg t.property
                hts.le)) hts.le).trans_eq (div_mul_cancel₀ (t : ℝ) hts.ne')
            nlinarith
          have hrew : ((⌊(t : ℝ) / betaTimeStep γ N⌋₊ -
                ⌊(s : ℝ) / betaTimeStep γ N⌋₊ : ℕ) : ℝ) *
              ((3 * η * (2 / c_min) ^ γ) * betaTimeStep γ N) =
              3 * η * ((2 / c_min) ^ γ *
                (((⌊(t : ℝ) / betaTimeStep γ N⌋₊ - ⌊(s : ℝ) / betaTimeStep γ N⌋₊ : ℕ) : ℝ) *
                  betaTimeStep γ N)) := by ring
          rw [hrew]
          have h1 : (2 / c_min) ^ γ * (((⌊(t : ℝ) / betaTimeStep γ N⌋₊ -
              ⌊(s : ℝ) / betaTimeStep γ N⌋₊ : ℕ) : ℝ) * betaTimeStep γ N) ≤ D := by
            have h2 := mul_le_mul_of_nonneg_left hcard_le (by positivity : 0 ≤ (2 / c_min) ^ γ)
            dsimp [D]; linarith
          have hηD : 4 * D * η ≤ ε := (le_div_iff₀' (by positivity)).mp (min_le_right _ _)
          have hmul : 3 * η * ((2 / c_min) ^ γ * (((⌊(t : ℝ) / betaTimeStep γ N⌋₊ -
              ⌊(s : ℝ) / betaTimeStep γ N⌋₊ : ℕ) : ℝ) * betaTimeStep γ N)) ≤ 3 * η * D :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
          nlinarith
  simpa using hdiff.add hriem

theorem betaVarying_error_sum_tendsto (n : ℕ) {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 2)
    {ν : ℝ → ℝ} (hν : IsPositiveContinuousProfile ν) (s t : ℝ≥0) (hst : s ≤ t)
    (π σ : Finpartition (univ : Finset (Fin n))) :
    Tendsto (fun N => ∑ k ∈ Ico ⌊(s : ℝ) / betaTimeStep γ N⌋₊ ⌊(t : ℝ) / betaTimeStep γ N⌋₊,
      |(betaVaryingStep n γ (by linarith) ν N k).P π σ - (1 : Matrix _ _ ℝ) π σ -
        betaVaryingStepWeight n γ ν N k *
          (lambdaPartitionChain (Fin n) (betaCoalescentMeasure γ)).Q π σ|)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let Ginc : ℝ := (powerClock ν γ t : ℝ) - (powerClock ν γ s : ℝ) + 1
  have hGinc : 0 < Ginc := by
    have : 0 ≤ (powerClock ν γ t : ℝ) - (powerClock ν γ s : ℝ) :=
      sub_nonneg.mpr (NNReal.coe_le_coe.mpr ((strictMono_powerClock hν γ).monotone hst))
    dsimp [Ginc]; linarith
  let η : ℝ := ε / (2 * Ginc)
  have hη : 0 < η := by positivity
  have hgen := betaSweep_scaled_generator_tendsto n hγ1 hγ2 π σ
  obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp hgen η hη
  have hpos_c : ∀ᶠ M : ℕ in atTop, 0 < sweepMergerProb M (betaSweepPMF M γ) 2 2 := by
    have hC0 : 0 < γ * betaCoalNorm γ := mul_pos (by linarith) (betaCoalNorm_pos hγ1 hγ2)
    filter_upwards [(betaSweep_pairCoalProb_tendsto hγ1 hγ2).eventually (Ioi_mem_nhds hC0),
      eventually_ge_atTop 2] with M hM hM2
    exact pos_of_mul_pos_right hM (Real.rpow_pos_of_pos (by positivity) γ).le
  obtain ⟨M₂, hM₂⟩ := Filter.eventually_atTop.mp hpos_c
  let M₀ := max (max n 2) (max M₁ M₂)
  have hlarge := betaSizeSchedule_uniform_large n hγ1 hγ2 hν t.property M₀
  have hsum_bd : ∀ᶠ N in atTop,
      ∑ k ∈ Ico ⌊(s : ℝ) / betaTimeStep γ N⌋₊ ⌊(t : ℝ) / betaTimeStep γ N⌋₊,
        betaVaryingStepWeight n γ ν N k ≤ Ginc :=
    ((betaVarying_clock_sum_tendsto n hγ1 hγ2 hν s t hst).eventually
      (Iio_mem_nhds (by dsimp [Ginc]; linarith))).mono fun _ h => le_of_lt h
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hlarge.and hsum_bd)
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨hNl, hNs⟩ := hN₀ N hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
  have hterm : ∀ k ∈ Ico ⌊(s : ℝ) / betaTimeStep γ N⌋₊ ⌊(t : ℝ) / betaTimeStep γ N⌋₊,
      |(betaVaryingStep n γ (by linarith) ν N k).P π σ - (1 : Matrix _ _ ℝ) π σ -
        betaVaryingStepWeight n γ ν N k *
          (lambdaPartitionChain (Fin n) (betaCoalescentMeasure γ)).Q π σ| ≤
      η * betaVaryingStepWeight n γ ν N k := by
    intro k hk
    have hk_le : k ≤ ⌊(t : ℝ) / betaTimeStep γ N⌋₊ := (Finset.mem_Ico.mp hk).2.le
    set M := betaSizeSchedule n γ ν N k
    have hM_M0 : M₀ ≤ M := hNl k hk_le
    have hM_max : max n 2 ≤ M := (le_max_left _ _).trans hM_M0
    have hM_M1 : M₁ ≤ M := ((le_max_left _ _).trans (le_max_right _ _)).trans hM_M0
    have hM_M2 : M₂ ≤ M := ((le_max_right _ _).trans (le_max_right _ _)).trans hM_M0
    have hc_pos : 0 < betaVaryingStepWeight n γ ν N k := hM₂ M hM_M2
    have hgen_M := hM₁ M hM_M1
    rw [Real.dist_eq] at hgen_M
    simp only [hM_max, ↓reduceDIte] at hgen_M
    have hmul : |((betaVaryingStep n γ (by linarith) ν N k).P π σ - (1 : Matrix _ _ ℝ) π σ) /
        betaVaryingStepWeight n γ ν N k -
        (lambdaPartitionChain (Fin n) (betaCoalescentMeasure γ)).Q π σ| *
        betaVaryingStepWeight n γ ν N k ≤ η * betaVaryingStepWeight n γ ν N k :=
      mul_le_mul_of_nonneg_right hgen_M.le hc_pos.le
    have heq : |(betaVaryingStep n γ (by linarith) ν N k).P π σ - (1 : Matrix _ _ ℝ) π σ -
        betaVaryingStepWeight n γ ν N k *
          (lambdaPartitionChain (Fin n) (betaCoalescentMeasure γ)).Q π σ| =
      |((betaVaryingStep n γ (by linarith) ν N k).P π σ - (1 : Matrix _ _ ℝ) π σ) /
          betaVaryingStepWeight n γ ν N k -
          (lambdaPartitionChain (Fin n) (betaCoalescentMeasure γ)).Q π σ| *
        betaVaryingStepWeight n γ ν N k := by
      calc _ = |(((betaVaryingStep n γ (by linarith) ν N k).P π σ - (1 : Matrix _ _ ℝ) π σ) /
              betaVaryingStepWeight n γ ν N k -
              (lambdaPartitionChain (Fin n) (betaCoalescentMeasure γ)).Q π σ) *
            betaVaryingStepWeight n γ ν N k| := by
            congr 1
            rw [sub_mul, div_mul_cancel₀ _ hc_pos.ne',
              mul_comm ((lambdaPartitionChain (Fin n) (betaCoalescentMeasure γ)).Q π σ)]
        _ = _ := by rw [abs_mul, abs_of_pos hc_pos]
    exact heq.le.trans hmul
  calc ∑ k ∈ Ico ⌊(s : ℝ) / betaTimeStep γ N⌋₊ ⌊(t : ℝ) / betaTimeStep γ N⌋₊,
        |(betaVaryingStep n γ (by linarith) ν N k).P π σ - (1 : Matrix _ _ ℝ) π σ -
          betaVaryingStepWeight n γ ν N k *
            (lambdaPartitionChain (Fin n) (betaCoalescentMeasure γ)).Q π σ|
      ≤ ∑ k ∈ Ico ⌊(s : ℝ) / betaTimeStep γ N⌋₊ ⌊(t : ℝ) / betaTimeStep γ N⌋₊,
          η * betaVaryingStepWeight n γ ν N k := Finset.sum_le_sum hterm
    _ = η * ∑ k ∈ Ico ⌊(s : ℝ) / betaTimeStep γ N⌋₊ ⌊(t : ℝ) / betaTimeStep γ N⌋₊,
          betaVaryingStepWeight n γ ν N k := (Finset.mul_sum _ _ _).symm
    _ ≤ η * Ginc := mul_le_mul_of_nonneg_left hNs hη.le
    _ < ε := by
        have : η * Ginc = ε / 2 := by dsimp [η]; field_simp
        linarith

/-- Inhomogeneous transition-matrix convergence for the varying-size modified-Moran Cannings
    model to `exp((G(t) - G(s)) Q_{Beta(2 - γ, γ)})` with `G(t) = ∫_0^t ν(u)^{-γ} du`.
    Source: freund2020, Theorem 2.1, pp. 5–6; Eqs. (4) and (6). -/
theorem betaVarying_matProd_tendsto (n : ℕ) {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 2)
    {ν : ℝ → ℝ} (hν : IsPositiveContinuousProfile ν)
    (s t : ℝ≥0) (hst : s ≤ t) (π σ : Finpartition (univ : Finset (Fin n))) :
    Tendsto (fun N => matProd (fun k => (betaVaryingStep n γ (by linarith) ν N k).P)
        ⌊(s : ℝ) / betaTimeStep γ N⌋₊
        (⌊(t : ℝ) / betaTimeStep γ N⌋₊ - ⌊(s : ℝ) / betaTimeStep γ N⌋₊) π σ)
      atTop (𝓝 ((lambdaPartitionChain (Fin n) (betaCoalescentMeasure γ)).semigroup
        ((powerClock ν γ t : ℝ) - (powerClock ν γ s : ℝ)) π σ)) := by
  obtain ⟨K, hK, hKbd⟩ := betaVarying_stepWeight_bound n hγ1 hγ2 hν t.property
  exact tendsto_matProd_exp_matrix_apply
    (P := fun N k => (betaVaryingStep n γ (by linarith) ν N k).P)
    (h := fun N k => betaVaryingStepWeight n γ ν N k)
    (Q := (lambdaPartitionChain (Fin n) (betaCoalescentMeasure γ)).Q)
    (a := fun N => ⌊(s : ℝ) / betaTimeStep γ N⌋₊)
    (b := fun N => ⌊(t : ℝ) / betaTimeStep γ N⌋₊)
    (fun N => Nat.floor_mono (div_le_div_of_nonneg_right (NNReal.coe_le_coe.mpr hst)
      (betaTimeStep_pos hγ1 hγ2 N).le))
    (betaVaryingStepWeight_nonneg n (by linarith) ν)
    (betaVarying_clock_sum_tendsto n hγ1 hγ2 hν s t hst)
    (η := fun N => K * betaTimeStep γ N)
    (by simpa using (tendsto_betaTimeStep_zero hγ1).const_mul K)
    (hKbd.mono fun N hN k hk => hN k (Finset.mem_Ico.mp hk).2.le)
    (betaVarying_error_sum_tendsto n hγ1 hγ2 hν s t hst)
    π σ

theorem betaVarying_jump_bound (n : ℕ) {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 2)
    {ν : ℝ → ℝ} (hν : IsPositiveContinuousProfile ν) {T : ℝ} (hT : 0 < T) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ N in atTop, ∀ k < ⌊T / betaTimeStep γ N⌋₊,
      ∀ π : Finpartition (univ : Finset (Fin n)),
        1 - (betaVaryingStep n γ (by linarith) ν N k).P π π ≤ B * betaTimeStep γ N := by
  obtain ⟨K, hK, hKbd⟩ := betaVarying_stepWeight_bound n hγ1 hγ2 hν hT.le
  -- For each `π`, `1 - P(π, π) / c_M → lambdaPartitionRate Λ π`, so bounded by `C_jump * c_M`
  have hQ_bound : ∀ π : Finpartition (univ : Finset (Fin n)),
      ∀ᶠ M : ℕ in atTop,
        if hM : max n 2 ≤ M then
          1 - (betaSweepModel M ((le_max_right n 2).trans hM) γ (by linarith)).ancestralMatrix
              (Fin n) π π ≤
            (lambdaPartitionRate (betaCoalescentMeasure γ) π + 1) *
              sweepMergerProb M (betaSweepPMF M γ) 2 2
        else True := by
    intro π
    have hgen := betaSweep_scaled_generator_tendsto n hγ1 hγ2 π π
    have hQdiag : (lambdaPartitionChain (Fin n) (betaCoalescentMeasure γ)).Q π π =
        -lambdaPartitionRate (betaCoalescentMeasure γ) π := by
      rw [lambdaPartitionChain_Q]
      unfold lambdaPartitionQ
      have hno : ∑ s ∈ mergeSets π, (if mergeBlocks π s = π then
          lambdaRate (betaCoalescentMeasure γ) π.parts.card s.card else 0) = 0 := by
        refine Finset.sum_eq_zero fun s hs => ?_
        obtain ⟨hsub, hs2⟩ := mem_mergeSets.mp hs
        have hne : mergeBlocks π s ≠ π := fun h => by
          have hc := card_parts_mergeBlocks_add hsub hs2; rw [h] at hc; omega
        simp [hne]
      rw [hno]
      simp only [↓reduceIte, zero_sub]
    rw [hQdiag] at hgen
    have hpos_c : ∀ᶠ M : ℕ in atTop, 0 < sweepMergerProb M (betaSweepPMF M γ) 2 2 := by
      have hC0 : 0 < γ * betaCoalNorm γ := mul_pos (by linarith) (betaCoalNorm_pos hγ1 hγ2)
      filter_upwards [(betaSweep_pairCoalProb_tendsto hγ1 hγ2).eventually (Ioi_mem_nhds hC0),
        eventually_ge_atTop 2] with M hM _
      exact pos_of_mul_pos_right hM (Real.rpow_pos_of_pos (by positivity) γ).le
    filter_upwards [hgen.eventually (Ioi_mem_nhds
      (show -(lambdaPartitionRate (betaCoalescentMeasure γ) π + 1) <
        -lambdaPartitionRate (betaCoalescentMeasure γ) π by linarith)),
      hpos_c] with M hM hcp
    split_ifs with hMle
    simp only [hMle, ↓reduceDIte] at hM
    rw [Matrix.one_apply_eq] at hM
    have h1 := (lt_div_iff₀ hcp).mp hM
    linarith
  have hall : ∀ᶠ M : ℕ in atTop, ∀ π : Finpartition (univ : Finset (Fin n)),
      if hM : max n 2 ≤ M then
        1 - (betaSweepModel M ((le_max_right n 2).trans hM) γ (by linarith)).ancestralMatrix
            (Fin n) π π ≤
          (lambdaPartitionRate (betaCoalescentMeasure γ) π + 1) *
            sweepMergerProb M (betaSweepPMF M γ) 2 2
      else True := Filter.eventually_all.mpr hQ_bound
  obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp hall
  let Rmax : ℝ := ∑ π : Finpartition (univ : Finset (Fin n)),
    (lambdaPartitionRate (betaCoalescentMeasure γ) π + 1)
  have hRmax_nn : 0 ≤ Rmax := Finset.sum_nonneg fun π _ => by
    have : 0 ≤ lambdaPartitionRate (betaCoalescentMeasure γ) π :=
      Finset.sum_nonneg fun _ _ => lambdaRate_nonneg _ _
    linarith
  refine ⟨Rmax * K, mul_nonneg hRmax_nn hK, ?_⟩
  filter_upwards [hKbd, betaSizeSchedule_uniform_large n hγ1 hγ2 hν hT.le (max (max n 2) M₁)]
    with N hN hlarge k hk π
  have hM_big : max (max n 2) M₁ ≤ betaSizeSchedule n γ ν N k := hlarge k hk.le
  have hstep_π := hM₁ (betaSizeSchedule n γ ν N k) ((le_max_right _ _).trans hM_big) π
  have hM_max : max n 2 ≤ betaSizeSchedule n γ ν N k := (le_max_left _ _).trans hM_big
  simp only [hM_max, ↓reduceDIte] at hstep_π
  have hle_R : lambdaPartitionRate (betaCoalescentMeasure γ) π + 1 ≤ Rmax :=
    Finset.single_le_sum (f := fun σ => lambdaPartitionRate (betaCoalescentMeasure γ) σ + 1)
      (fun σ _ => by
        have : 0 ≤ lambdaPartitionRate (betaCoalescentMeasure γ) σ :=
          Finset.sum_nonneg fun _ _ => lambdaRate_nonneg _ _
        linarith) (Finset.mem_univ π)
  calc 1 - (betaVaryingStep n γ (by linarith) ν N k).P π π
      ≤ (lambdaPartitionRate (betaCoalescentMeasure γ) π + 1) *
          betaVaryingStepWeight n γ ν N k := hstep_π
    _ ≤ Rmax * (K * betaTimeStep γ N) :=
        mul_le_mul hle_R (hN k hk.le) (betaVaryingStepWeight_nonneg n (by linarith) ν N k) hRmax_nn
    _ = Rmax * K * betaTimeStep γ N := by ring

/-- Compact-horizon Skorokhod `J₁` convergence on `D T (Finpartition (univ : Finset (Fin n)))`
    for the varying-size modified-Moran Cannings model to the time-changed
    `Beta(2 - γ, γ)`-coalescent at `G(t) = ∫_0^t ν(u)^{-γ} du`.
    Source: freund2020, Theorem 2.1, pp. 5–6; Eqs. (4) and (6). -/
theorem betaVarying_compactJ1_tendsto (n : ℕ)
    [MetricSpace (Finpartition (univ : Finset (Fin n)))]
    [MeasurableSpace (Finpartition (univ : Finset (Fin n)))]
    [DiscreteMeasurableSpace (Finpartition (univ : Finset (Fin n)))]
    [BorelSpace (Finpartition (univ : Finset (Fin n)))]
    {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 2)
    {ν : ℝ → ℝ} (hν : IsPositiveContinuousProfile ν)
    (x : Finpartition (univ : Finset (Fin n))) {T : ℝ} (hT : 0 < T)
    [MeasurableSpace (D T (Finpartition (univ : Finset (Fin n))))]
    [BorelSpace (D T (Finpartition (univ : Finset (Fin n))))] :
    Tendsto
      (fun N => inhomCompactGridProbLaw (betaVaryingStep n γ (by linarith) ν N)
        (c := betaTimeStep γ N) hT x)
      atTop
      (𝓝 (timeChangedCompactProbLaw (lambdaPartitionChain (Fin n) (betaCoalescentMeasure γ))
        (powerClock ν γ) (continuous_powerClock hν γ) (strictMono_powerClock hν γ) x hT)) := by
  classical
  exact tendsto_inhomCompactGrid_skorokhod (betaVaryingStep n γ (by linarith) ν)
    (betaVaryingStep_monotone n γ (by linarith) ν)
    (betaTimeStep γ) (betaTimeStep_pos hγ1 hγ2) (tendsto_betaTimeStep_zero hγ1)
    (lambdaPartitionChain (Fin n) (betaCoalescentMeasure γ)) (powerClock ν γ)
    (continuous_powerClock hν γ) (strictMono_powerClock hν γ) (powerClock_zero ν γ)
    x hT (betaVarying_jump_bound n hγ1 hγ2 hν hT) (betaVarying_matProd_tendsto n hγ1 hγ2 hν)

/-- Full half-line Skorokhod `J₁` convergence on `HalfLineCadlag (Finpartition (Fin n))`
    for the varying-size modified-Moran Cannings model to the time-changed
    `Beta(2 - γ, γ)`-coalescent at `G(t) = ∫_0^t ν(u)^{-γ} du`.
    Source: freund2020, Theorem 2.1, pp. 5–6; Eqs. (4) and (6). -/
theorem betaVarying_halfLineJ1_tendsto (n : ℕ)
    [MetricSpace (Finpartition (univ : Finset (Fin n)))]
    [MeasurableSpace (Finpartition (univ : Finset (Fin n)))]
    [DiscreteMeasurableSpace (Finpartition (univ : Finset (Fin n)))]
    [BorelSpace (Finpartition (univ : Finset (Fin n)))]
    {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 2)
    {ν : ℝ → ℝ} (hν : IsPositiveContinuousProfile ν)
    (x : Finpartition (univ : Finset (Fin n))) :
    letI : MetricSpace (HalfLineCadlag (Finpartition (univ : Finset (Fin n)))) :=
      averagedLogHalfLineMetric _
    letI : UniformSpace (HalfLineCadlag (Finpartition (univ : Finset (Fin n)))) :=
      (averagedLogHalfLineMetric _).toPseudoMetricSpace.toUniformSpace
    letI : TopologicalSpace (HalfLineCadlag (Finpartition (univ : Finset (Fin n)))) :=
      (averagedLogHalfLineUniformity _).toTopologicalSpace
    letI : MeasurableSpace (HalfLineCadlag (Finpartition (univ : Finset (Fin n)))) :=
      @borel _ (averagedHalfLineTopology _)
    letI : BorelSpace (HalfLineCadlag (Finpartition (univ : Finset (Fin n)))) :=
      ⟨by change @borel _ (averagedHalfLineTopology _) =
            @borel _ (averagedLogHalfLineUniformity _).toTopologicalSpace
          rw [averagedLogHalfLineUniformity_topology]⟩
    Tendsto
      (fun N => inhomHalfLineGridProbLaw (betaVaryingStep n γ (by linarith) ν N)
        (betaTimeStep_pos hγ1 hγ2 N) x)
      atTop
      (𝓝 (timeChangedHalfLineProbLaw (lambdaPartitionChain (Fin n) (betaCoalescentMeasure γ))
        (powerClock ν γ) (continuous_powerClock hν γ) (strictMono_powerClock hν γ) x)) := by
  classical
  exact tendsto_inhomHalfLineGrid_skorokhod (betaVaryingStep n γ (by linarith) ν)
    (betaVaryingStep_monotone n γ (by linarith) ν)
    (betaTimeStep γ) (betaTimeStep_pos hγ1 hγ2) (tendsto_betaTimeStep_zero hγ1)
    (lambdaPartitionChain (Fin n) (betaCoalescentMeasure γ)) (powerClock ν γ)
    (continuous_powerClock hν γ) (strictMono_powerClock hν γ) (powerClock_zero ν γ)
    x (fun _ hT => betaVarying_jump_bound n hγ1 hγ2 hν hT)
    (betaVarying_matProd_tendsto n hγ1 hγ2 hν)

end BetaVaryingSizeLimit

end Rhone.Coalescent
