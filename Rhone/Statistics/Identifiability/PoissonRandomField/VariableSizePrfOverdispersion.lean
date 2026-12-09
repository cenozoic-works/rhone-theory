/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.VariableSizeSfs
public import Rhone.Statistics.Identifiability.PoissonRandomField.KingmanPrfOverdispersion
public import Rhone.Coalescent.KingmanClockMoments

/-! # Strict mixed-Poisson overdispersion under variable-size neutral demography -/

@[expose] public section

namespace Rhone.Statistics.Identifiability

open Coalescent Finset MarkovChain MeasureTheory ProbabilityTheory Rhone.Probability
open scoped Interval NNReal ENNReal

/-- Source: griffiths_tavare1994, sec. 2; watterson1975, eq. (1.4a), (1.5a). -/
noncomputable def variableSizeMutationExposure (n : ℕ) (θ : ℝ≥0)
    (q : VariableSizePath n) : ℝ :=
  ∑ b : KingmanMutationBranch n, (variableSizeBranchMutationRate n θ q b : ℝ)

private theorem measurable_variableSizeMutationExposure (n : ℕ) (θ : ℝ≥0) :
    Measurable (variableSizeMutationExposure n θ) := by
  unfold variableSizeMutationExposure
  exact Finset.measurable_sum _ fun b _ =>
    measurable_subtype_coe.comp (measurable_variableSizeBranchMutationRate n θ b)

private theorem ae_variableSizeLaw_card_countdown {ν : ℝ → ℝ}
    (n : ℕ) (hν : IsSizeFunction ν) (m : ℕ) :
    ∀ᵐ q ∂variableSizeLaw n ν, (q.1 m).parts.card = max (n - m) (min n 1) := by
  have hmeas : MeasurableSet
      {q : VariableSizePath n | (q.1 m).parts.card = max (n - m) (min n 1)} := by
    have hf : Measurable (fun q : VariableSizePath n => q.1 m) :=
      (measurable_pi_apply m).comp measurable_fst
    exact hf (MeasurableSet.of_discrete (s := {π | π.parts.card = max (n - m) (min n 1)}))
  rw [variableSizeLaw, ae_map_iff (measurable_variableSizePath n hν).aemeasurable hmeas]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (partition_path_countdown_general n)]
    with p hp
  exact hp m

private theorem ae_variableSizeMutationExposure_lower {ν : ℝ → ℝ} {n : ℕ}
    (hn : 2 ≤ n) (hν : IsSizeFunction ν) (θ : ℝ≥0) :
    ∀ᵐ q ∂variableSizeLaw n ν, (θ : ℝ) / 2 * q.2 1 ≤ variableSizeMutationExposure n θ q := by
  filter_upwards [ae_variableSizeLaw_card_countdown n hν 0, ae_variableSizeLaw_zero n hν,
    ae_variableSizeLaw_nonneg n hν] with q hcard hq0 hq
  have hcard' : (q.1 0).parts.card = n := by
    simpa only [Nat.sub_zero, max_eq_left (min_le_left n 1)] using hcard
  obtain ⟨B, hB⟩ := card_pos.mp (show 0 < (q.1 0).parts.card by omega)
  let b : KingmanMutationBranch n := (⟨0, by omega⟩, B)
  have hpos : 0 ≤ (θ : ℝ) / 2 * q.2 1 := mul_nonneg (by positivity) (hq 1)
  have hrate : (variableSizeBranchMutationRate n θ q b : ℝ) = (θ : ℝ) / 2 * q.2 1 := by
    change (if B ∈ (q.1 0).parts ∧ 1 < (q.1 0).parts.card then
      max 0 ((θ : ℝ) / 2 * (q.2 1 - q.2 0)) else 0) = _
    rw [ite_eq_left ⟨hB, by omega⟩, hq0, sub_zero, max_eq_right hpos]
  rw [← hrate, variableSizeMutationExposure]
  exact single_le_sum (fun j _ => NNReal.coe_nonneg (variableSizeBranchMutationRate n θ q j))
    (mem_univ b)

private theorem variableSizeMutationExposure_variance_pos {ν : ℝ → ℝ} {n : ℕ}
    (hn : 2 ≤ n) (hν : IsSizeFunction ν) (θ : ℝ≥0) (hθ : 0 < θ)
    (hL : MemLp (variableSizeMutationExposure n θ) 2 (variableSizeLaw n ν)) :
    0 < variance (variableSizeMutationExposure n θ) (variableSizeLaw n ν) := by
  let μ := variableSizeLaw n ν
  let : IsProbabilityMeasure μ := isProbabilityMeasure_variableSizeLaw n hν
  let L := variableSizeMutationExposure n θ
  by_contra! h
  have hzero : variance L μ = 0 := le_antisymm h (variance_nonneg _ _)
  have ha : ∀ᵐ q ∂μ, L q = ∫ u, L u ∂μ :=
    ae_eq_integral_of_variance_eq_zero hL hzero
  let u := (max 0 (∫ q, L q ∂μ) + 1) / ((θ : ℝ) / 2)
  have hθ' : 0 < (θ : ℝ) / 2 := by
    have hpos : 0 < (θ : ℝ) := by exact_mod_cast hθ
    positivity
  have hu : 0 ≤ u := by
    unfold u
    positivity
  have hscale : (θ : ℝ) / 2 * u = max 0 (∫ q, L q ∂μ) + 1 := by
    unfold u
    field_simp
  have hm : μ {q | u < q.2 1} = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [ha, ae_variableSizeMutationExposure_lower hn hν θ] with q hq hlow hqu
    have h' := mul_lt_mul_of_pos_left (show u < q.2 1 from hqu) hθ'
    rw [hscale] at h'
    change (θ : ℝ) / 2 * q.2 1 ≤ L q at hlow
    linarith [le_max_right 0 (∫ q, L q ∂μ)]
  rw [show μ = variableSizeLaw n ν by rfl, variableSizeLaw_first_coalescence n hν hn hu] at hm
  exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' hm

/-- Source: griffiths_tavare1994, sec. 2; watterson1975, eq. (1.4a), (1.5a). -/
theorem variableSizeMarked_variance_sub_mean {ν : ℝ → ℝ} (hν : IsSizeFunction ν)
    (n : ℕ) (θ : ℝ≥0)
    (h₂ : Integrable (fun q => variableSizeMutationExposure n θ q ^ 2) (variableSizeLaw n ν)) :
    variance (markedKingmanSegregating n) (variableSizeMarkedLaw n ν θ) -
        (∫ x, markedKingmanSegregating n x ∂variableSizeMarkedLaw n ν θ) =
      variance (variableSizeMutationExposure n θ) (variableSizeLaw n ν) := by
  let μ := variableSizeLaw n ν
  let : IsProbabilityMeasure μ := isProbabilityMeasure_variableSizeLaw n hν
  let K := variableSizeBranchMutationKernel n θ
  let f := markedKingmanSegregating n
  let L := variableSizeMutationExposure n θ
  let r (q : VariableSizePath n) (b : KingmanMutationBranch n) :=
    variableSizeBranchMutationRate n θ q b
  have hK (q : VariableSizePath n) : K q = Measure.pi (fun b => poissonMeasure (r q b)) := rfl
  have hLp : MemLp L 2 μ :=
    (memLp_two_iff_integrable_sq
      (measurable_variableSizeMutationExposure n θ).aestronglyMeasurable).mpr h₂
  have hL : Integrable L μ := hLp.integrable (by norm_num)
  have hL₂ : Integrable (fun q => L q ^ 2) μ := h₂
  have hmean (q : VariableSizePath n) : ∫ y, f (q, y) ∂K q = L q := by
    simpa only [hK, f, markedKingmanSegregating, L, variableSizeMutationExposure, r, one_mul]
      using pi_poisson_integral_weighted_count (r q) (fun _ => 1)
  have hsq (q : VariableSizePath n) : ∫ y, f (q, y) ^ 2 ∂K q = L q ^ 2 + L q := by
    simpa only [hK, f, markedKingmanSegregating, L, variableSizeMutationExposure, r,
      one_pow, one_mul] using pi_poisson_integral_weighted_count_sq (r q) (fun _ => 1)
  have hm : Measurable f := measurable_markedKingmanSegregating n
  have hf (q : VariableSizePath n) : Integrable (fun y => f (q, y)) (K q) := by
    simpa only [hK, f, markedKingmanSegregating, one_mul] using
      pi_poisson_integrable_weighted_count (r q) (fun _ => 1)
  have hf₂ (q : VariableSizePath n) : Integrable (fun y => f (q, y) ^ 2) (K q) := by
    simpa only [hK, f, markedKingmanSegregating, one_mul] using
      pi_poisson_integrable_weighted_count_sq (r q) (fun _ => 1)
  have hnon (x : KingmanMutationHistory n × (KingmanMutationBranch n → ℕ)) :
      0 ≤ f x := markedKingmanSegregating_nonneg n x
  have intf : Integrable f (μ.compProd K) := by
    apply (Measure.integrable_compProd_iff hm.aestronglyMeasurable).mpr
    refine ⟨Filter.Eventually.of_forall hf, ?_⟩
    simp_rw [Real.norm_of_nonneg (hnon _), hmean]
    exact hL
  have intf₂ : Integrable (fun x => f x ^ 2) (μ.compProd K) := by
    apply (Measure.integrable_compProd_iff (hm.pow_const 2).aestronglyMeasurable).mpr
    refine ⟨Filter.Eventually.of_forall hf₂, ?_⟩
    simp_rw [Real.norm_of_nonneg (sq_nonneg (f _)), hsq]
    exact hL₂.add hL
  have Hmean : ∫ x, f x ∂μ.compProd K = ∫ q, L q ∂μ := by
    rw [Measure.integral_compProd intf]
    simp_rw [hmean]
  have Hsq : ∫ x, f x ^ 2 ∂μ.compProd K = (∫ q, L q ^ 2 ∂μ) + ∫ q, L q ∂μ := by
    rw [Measure.integral_compProd intf₂, ← integral_add hL₂ hL]
    simp_rw [hsq]
  let : IsProbabilityMeasure (μ.compProd K) := inferInstance
  have hX : MemLp f 2 (μ.compProd K) :=
    (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr intf₂
  change variance f (μ.compProd K) - (∫ x, f x ∂μ.compProd K) = variance L μ
  rw [variance_eq_sub hX, variance_eq_sub hLp]
  change (∫ x, f x ^ 2 ∂μ.compProd K) - (∫ x, f x ∂μ.compProd K) ^ 2 -
      (∫ x, f x ∂μ.compProd K) = (∫ q, L q ^ 2 ∂μ) - (∫ q, L q ∂μ) ^ 2
  rw [Hmean, Hsq]
  ring

/-- Source: griffiths_tavare1994, sec. 2; watterson1975, eq. (1.4a), (1.5a). -/
theorem variableSizeMarked_mean_lt_variance {ν : ℝ → ℝ} {n : ℕ} (hn : 2 ≤ n)
    (hν : IsSizeFunction ν) (θ : ℝ≥0) (hθ : 0 < θ)
    (h₂ : Integrable (fun q => variableSizeMutationExposure n θ q ^ 2) (variableSizeLaw n ν)) :
    (∫ x, markedKingmanSegregating n x ∂variableSizeMarkedLaw n ν θ) <
      variance (markedKingmanSegregating n) (variableSizeMarkedLaw n ν θ) := by
  apply sub_pos.mp
  rw [variableSizeMarked_variance_sub_mean hν n θ h₂]
  exact variableSizeMutationExposure_variance_pos hn hν θ hθ
    ((memLp_two_iff_integrable_sq
      (measurable_variableSizeMutationExposure n θ).aestronglyMeasurable).mpr h₂)

private theorem integrable_sq_unit_exp : Integrable (fun x : ℝ => x ^ 2) (expMeasure 1) := by
  refine ⟨(by fun_prop : Measurable (fun x : ℝ => x ^ 2)).aestronglyMeasurable, ?_⟩
  apply hasFiniteIntegral_iff_enorm.mpr
  have he : ∀ᵐ x ∂expMeasure 1, 0 ≤ x := by
    have h := measure_eq_zero_iff_ae_notMem.mp expMeasure_one_Iio_zero
    filter_upwards [h] with x hx
    exact le_of_not_gt hx
  have hpow : ∀ᵐ x ∂expMeasure 1, ‖x ^ 2‖ₑ = ENNReal.ofReal x ^ 2 := by
    filter_upwards [he] with x hx
    rw [Real.enorm_of_nonneg (sq_nonneg x), ENNReal.ofReal_pow hx]
  rw [lintegral_congr_ae hpow, lintegral_ofReal_expMeasure_one_sq]
  norm_num

private theorem memLp_kingmanClockTime (n m : ℕ) :
    MemLp (fun p : VariableSizePath n => kingmanClockTime n p.2 m) 2
      ((partitionChain (Fin n)).jumpHoldLaw ⊥) := by
  let μ := (partitionChain (Fin n)).jumpHoldLaw ⊥
  have hclock (j : ℕ) : μ.map (fun p : VariableSizePath n => p.2 j) = expMeasure 1 := by
    change μ.map ((fun x : ℕ → ℝ => x j) ∘ Prod.snd) = _
    rw [← Measure.map_map (measurable_pi_apply j) measurable_snd]
    simp only [μ, RateChain.jumpHoldLaw, Measure.map_snd_prod, measure_univ, one_smul, clockLaw]
    exact Measure.infinitePi_map_eval (fun _ : ℕ => expMeasure 1) j
  have hL (j : ℕ) : MemLp (fun p : VariableSizePath n => p.2 j) 2 μ := by
    apply (memLp_two_iff_integrable_sq ((measurable_pi_apply j).comp
      measurable_snd).aestronglyMeasurable).mpr
    have hi : Integrable (fun x : ℝ => x ^ 2) (μ.map (fun p : VariableSizePath n => p.2 j)) := by
      rw [hclock]
      exact integrable_sq_unit_exp
    exact hi.comp_aemeasurable ((measurable_pi_apply j).comp measurable_snd).aemeasurable
  unfold kingmanClockTime
  apply memLp_finsetSum
  intro j _
  simpa only [div_eq_mul_inv, mul_comm] using
    (hL j).const_mul ((coalRate (n - j) : ℝ)⁻¹)

private theorem inverseIntensity_le_epoch_tail {K : ℕ} {c a : ℕ → ℝ}
    (h : IsEpochSchedule K c a) {x : ℝ} (hx : 0 ≤ x) :
    cumIntensityInv (piecewiseSize K c a) x ≤ c K + a K * x := by
  let ν := piecewiseSize K c a
  let t := cumIntensityInv ν x
  have hν : IsSizeFunction ν := isSizeFunction_piecewiseSize h
  have hsize : 0 < a K := h.size_pos K le_rfl
  by_cases ht : c K ≤ t
  · have heq : cumIntensity ν t = x := hν.cumIntensity_cumIntensityInv hx
    rw [cumIntensity_piecewiseSize_of_le h ht] at heq
    have hnon : 0 ≤ epochIntensity c a K := by
      rw [← cumIntensity_piecewiseSize_changePoint h le_rfl]
      exact hν.cumIntensity_nonneg (h.nonneg le_rfl)
    have h' : (t - c K) / a K ≤ x := by linarith
    have := (div_le_iff₀ hsize).mp h'
    change t ≤ _
    linarith
  · exact (lt_of_not_ge ht).le.trans (le_add_of_nonneg_right (mul_nonneg hsize.le hx))

/-- Source: griffiths_tavare1994, sec. 2. -/
theorem integrable_variableSizeLastLifetime_sq_piecewise {n K : ℕ} (hn : 1 ≤ n)
    {c a : ℕ → ℝ} (h : IsEpochSchedule K c a) :
    Integrable (fun q : VariableSizePath n => (q.2 (n - 1)) ^ 2)
      (variableSizeLaw n (piecewiseSize K c a)) := by
  let ν := piecewiseSize K c a
  have hν : IsSizeFunction ν := isSizeFunction_piecewiseSize h
  let Ktime (p : VariableSizePath n) := kingmanClockTime n p.2 (n - 1)
  let base := (partitionChain (Fin n)).jumpHoldLaw ⊥
  have hDom : MemLp (fun p : VariableSizePath n => c K + a K * Ktime p) 2 base :=
    (memLp_const (c K)).add ((memLp_kingmanClockTime n (n - 1)).const_mul (a K))
  have hInt : Integrable (fun p : VariableSizePath n => (c K + a K * Ktime p) ^ 2) base :=
    hDom.integrable_sq
  have hm : Measurable (fun q : VariableSizePath n => (q.2 (n - 1)) ^ 2) :=
    (((measurable_pi_apply (n - 1)).comp measurable_snd).pow_const 2)
  rw [variableSizeLaw, integrable_map_measure hm.aestronglyMeasurable
    (measurable_variableSizePath n hν).aemeasurable]
  refine hInt.mono' (hm.comp (measurable_variableSizePath n hν)).aestronglyMeasurable ?_
  filter_upwards [ae_jumpTime_eq_clockTime n, ae_jumpHoldLaw_clock_nonneg n] with p hp he
  change ‖cumIntensityInv ν ((partitionChain (Fin n)).jumpTime p (n - 1)) ^ 2‖ ≤ _
  rw [hp (n - 1) (by omega), Real.norm_of_nonneg (sq_nonneg _)]
  have ht : 0 ≤ Ktime p := kingmanClockTime_nonneg n he _
  exact pow_le_pow_left₀ (cumIntensityInv_nonneg ν _) (inverseIntensity_le_epoch_tail h ht) _

private theorem ae_variableSizeMutationExposure_upper {ν : ℝ → ℝ} {n : ℕ} (hn : 2 ≤ n)
    (hν : IsSizeFunction ν) (θ : ℝ≥0) :
    ∀ᵐ q ∂variableSizeLaw n ν, variableSizeMutationExposure n θ q ≤
      ((Fintype.card (KingmanMutationBranch n) : ℝ) * ((θ : ℝ) / 2)) * q.2 (n - 1) := by
  filter_upwards [ae_variableSizeLaw_mono n hν, ae_variableSizeLaw_nonneg n hν] with q hmono hq
  have hmon {i j : ℕ} (hij : i ≤ j) (hj : j < n) : q.2 i ≤ q.2 j := by
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (ih (by omega)).trans (hmono j (by omega))
  have hcoef : 0 ≤ (θ : ℝ) / 2 := by positivity
  have hrate (b : KingmanMutationBranch n) :
      (variableSizeBranchMutationRate n θ q b : ℝ) ≤ (θ : ℝ) / 2 * q.2 (n - 1) := by
    change (if b.2 ∈ (q.1 b.1.val).parts ∧ 1 < (q.1 b.1.val).parts.card then
      max 0 ((θ : ℝ) / 2 * (q.2 (b.1.val + 1) - q.2 b.1.val)) else 0) ≤ _
    have h0 := mul_nonneg hcoef (hq (n - 1))
    split_ifs
    · apply max_le h0
      apply mul_le_mul_of_nonneg_left _ hcoef
      exact (sub_le_self _ (hq b.1.val)).trans (hmon (by have := b.1.isLt; omega) (by omega))
    · exact h0
  unfold variableSizeMutationExposure
  calc
    _ ≤ ∑ _ : KingmanMutationBranch n, (θ : ℝ) / 2 * q.2 (n - 1) :=
      sum_le_sum fun b _ => hrate b
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring

/-- Source: griffiths_tavare1994, sec. 2. -/
theorem integrable_variableSizeMutationExposure_sq_piecewise {n K : ℕ} (hn : 2 ≤ n)
    {c a : ℕ → ℝ} (h : IsEpochSchedule K c a) (θ : ℝ≥0) :
    Integrable (fun q => variableSizeMutationExposure n θ q ^ 2)
      (variableSizeLaw n (piecewiseSize K c a)) := by
  let ν := piecewiseSize K c a
  have hν : IsSizeFunction ν := isSizeFunction_piecewiseSize h
  let M : ℝ := Fintype.card (KingmanMutationBranch n) * ((θ : ℝ) / 2)
  have hi : Integrable (fun q : VariableSizePath n => (M * q.2 (n - 1)) ^ 2)
      (variableSizeLaw n ν) := by
    simpa only [mul_pow] using
      (integrable_variableSizeLastLifetime_sq_piecewise (by omega : 1 ≤ n) h).const_mul (M ^ 2)
  refine hi.mono' ((measurable_variableSizeMutationExposure n θ).pow_const
    2).aestronglyMeasurable ?_
  filter_upwards [ae_variableSizeMutationExposure_upper hn hν θ] with q hq
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  apply pow_le_pow_left₀ _ hq
  exact sum_nonneg fun b _ => NNReal.coe_nonneg _

/-- Source: griffiths_tavare1994, sec. 2; watterson1975, eq. (1.4a), (1.5a). -/
theorem variableSizeMarked_mean_lt_variance_piecewise {n K : ℕ} (hn : 2 ≤ n)
    {c a : ℕ → ℝ} (h : IsEpochSchedule K c a) (θ : ℝ≥0) (hθ : 0 < θ) :
    (∫ x, markedKingmanSegregating n x ∂variableSizeMarkedLaw n (piecewiseSize K c a) θ) <
      variance (markedKingmanSegregating n) (variableSizeMarkedLaw n (piecewiseSize K c a) θ) :=
  variableSizeMarked_mean_lt_variance hn (isSizeFunction_piecewiseSize h) θ hθ
    (integrable_variableSizeMutationExposure_sq_piecewise hn h θ)

/-- Source: griffiths_tavare1994, sec. 2; sawyer_hartl1992. -/
theorem variableSizeMarked_law_ne_deterministicPrfTotal {ν : ℝ → ℝ} {n : ℕ}
    (hn : 2 ≤ n) (hν : IsSizeFunction ν) (θ : ℝ≥0) (hθ : 0 < θ)
    (h₂ : Integrable (fun q => variableSizeMutationExposure n θ q ^ 2) (variableSizeLaw n ν))
    {ι : Type*} [Fintype ι] (r : ι → ℝ≥0) :
    (variableSizeMarkedLaw n ν θ).map (markedKingmanSegregating n) ≠
      (deterministicPrfLaw r).map deterministicPrfTotal := by
  intro h
  let μ := variableSizeMarkedLaw n ν θ
  let η := deterministicPrfLaw r
  have hm : Measurable (deterministicPrfTotal (ι := ι)) :=
    Finset.measurable_sum univ fun j _ =>
      (Measurable.of_discrete (f := fun x : ℕ => (x : ℝ))).comp (measurable_pi_apply j)
  have hμ := (measurable_markedKingmanSegregating n).aemeasurable (μ := μ)
  have hη := hm.aemeasurable (μ := η)
  have hmean :
      (∫ x, markedKingmanSegregating n x ∂μ) = (∫ x, deterministicPrfTotal x ∂η) := by
    have h' := congrArg (fun law : Measure ℝ => ∫ x, id x ∂law) h
    rw [integral_map hμ measurable_id.aestronglyMeasurable,
      integral_map hη measurable_id.aestronglyMeasurable] at h'
    exact h'
  have hvar : variance (markedKingmanSegregating n) μ = variance deterministicPrfTotal η := by
    have h' := congrArg (fun law : Measure ℝ => variance id law) h
    rw [variance_map aemeasurable_id hμ, variance_map aemeasurable_id hη] at h'
    exact h'
  have hstrict := variableSizeMarked_mean_lt_variance hn hν θ hθ h₂
  change (∫ x, markedKingmanSegregating n x ∂μ) < variance (markedKingmanSegregating n) μ at hstrict
  rw [hmean, hvar, deterministicPrfTotal_mean, deterministicPrfTotal_variance] at hstrict
  exact (lt_irrefl _) hstrict

private theorem variableSizeBranchMutationRate_eq_zero_of_edge (n : ℕ) (θ : ℝ≥0)
    (q : VariableSizePath n) (b : KingmanMutationBranch n) (hb : b.2.card = 0 ∨ b.2.card = n) :
    variableSizeBranchMutationRate n θ q b = 0 := by
  apply Subtype.ext
  change (if b.2 ∈ (q.1 b.1.val).parts ∧ 1 < (q.1 b.1.val).parts.card then
    max 0 ((θ : ℝ) / 2 * (q.2 (b.1.val + 1) - q.2 b.1.val)) else 0) = 0
  apply ite_eq_right
  rintro ⟨hmem, hcard⟩
  rcases hb with h0 | hn
  · rw [card_eq_zero.mp h0] at hmem
    exact Finpartition.empty_notMem_parts _ hmem
  · let π := q.1 b.1.val
    obtain ⟨B, hB, hne⟩ := Finset.exists_mem_ne hcard b.2
    have hsub : ({b.2, B} : Finset (Finset (Fin n))) ⊆ π.parts := by
      intro C hC
      rcases Finset.mem_insert.mp hC with rfl | hC'
      · exact hmem
      · rw [Finset.mem_singleton.mp hC']
        exact hB
    have hle := Finset.sum_le_sum_of_subset (f := fun C : Finset (Fin n) => C.card) hsub
    rw [Finset.sum_pair (Ne.symm hne), π.sum_card_parts, card_univ, Fintype.card_fin] at hle
    have hpos : 0 < B.card := card_pos.mpr (π.nonempty_of_mem_parts hB)
    omega

private theorem variableSizeMarkedSfs_ae_zero_of_edge {ν : ℝ → ℝ} (hν : IsSizeFunction ν)
    (n i : ℕ) (θ : ℝ≥0) (hi : i = 0 ∨ i = n) :
    ∀ᵐ x ∂variableSizeMarkedLaw n ν θ, markedKingmanSfs n i x = 0 := by
  let μ := variableSizeLaw n ν
  let : IsProbabilityMeasure μ := isProbabilityMeasure_variableSizeLaw n hν
  let K := variableSizeBranchMutationKernel n θ
  change ∀ᵐ x ∂μ.compProd K, markedKingmanSfs n i x = 0
  rw [Measure.ae_compProd_iff (measurableSet_eq_fun
    (measurable_markedKingmanSfs n i) measurable_const)]
  refine Filter.Eventually.of_forall fun q => ?_
  let r := variableSizeBranchMutationRate n θ q
  let w (b : KingmanMutationBranch n) : ℝ := if b.2.card = i then 1 else 0
  have hK : K q = Measure.pi (fun b => poissonMeasure (r b)) := rfl
  have hweight (y : KingmanMutationBranch n → ℕ) :
      markedKingmanSfs n i (q, y) = ∑ b, w b * (y b : ℝ) := markedKingmanSfs_eq_weighted n i _
  have hI : Integrable (fun y => markedKingmanSfs n i (q, y)) (K q) := by
    simp_rw [hweight, hK]
    exact pi_poisson_integrable_weighted_count r w
  apply (integral_eq_zero_iff_of_nonneg (fun y => markedKingmanSfs_nonneg n i (q, y)) hI).mp
  simp_rw [hweight, hK]
  rw [pi_poisson_integral_weighted_count]
  apply sum_eq_zero
  intro b _
  by_cases hb : b.2.card = i
  · have hrate : r b = 0 := variableSizeBranchMutationRate_eq_zero_of_edge n θ q b
      (by rcases hi with rfl | rfl <;> simp_all)
    rw [hrate, NNReal.coe_zero, mul_zero]
  · simp [w, hb]

/-- Source: griffiths_tavare1994, sec. 2; fu1995, eq. (22). -/
theorem variableSizeMarkedSegregating_ae_eq_sum_sfs {ν : ℝ → ℝ} (hν : IsSizeFunction ν)
    (n : ℕ) (θ : ℝ≥0) :
    markedKingmanSegregating n =ᵐ[variableSizeMarkedLaw n ν θ]
      fun x => ∑ i ∈ Icc 1 (n - 1), markedKingmanSfs n i x := by
  filter_upwards [variableSizeMarkedSfs_ae_zero_of_edge hν n 0 θ (Or.inl rfl),
    variableSizeMarkedSfs_ae_zero_of_edge hν n n θ (Or.inr rfl)] with x h0 hn
  rw [markedKingmanSegregating_eq_sum_sfs]
  symm
  apply sum_subset
  · intro i hi
    have h := mem_Icc.mp hi
    exact mem_range.mpr (by omega)
  · intro i hi hnmem
    have hmem := mem_range.mp hi
    rcases (show i = 0 ∨ i = n by
      by_contra! h
      exact hnmem (mem_Icc.mpr ⟨by omega, by omega⟩)) with rfl | rfl
    · exact h0
    · exact hn

/-- Source: griffiths_tavare1994, sec. 2; sawyer_hartl1992. -/
theorem variableSizeMarkedSfs_law_ne_deterministicPrf_piecewise {n K : ℕ} (hn : 2 ≤ n)
    {c a : ℕ → ℝ} (h : IsEpochSchedule K c a) (θ : ℝ≥0) (hθ : 0 < θ)
    (r : InteriorSpectrumBin n → ℝ≥0) :
    (variableSizeMarkedLaw n (piecewiseSize K c a) θ).map (markedKingmanInteriorSpectrum n) ≠
      (deterministicPrfLaw r).map (fun count i => (count i : ℝ)) := by
  intro heq
  let ν := piecewiseSize K c a
  have hν : IsSizeFunction ν := isSizeFunction_piecewiseSize h
  have hs : Measurable (fun count : InteriorSpectrumBin n → ℝ => ∑ i, count i) :=
    Finset.measurable_sum _ fun i _ => measurable_pi_apply i
  have hm : Measurable (markedKingmanInteriorSpectrum n) :=
    Measurable.of_eval fun i => measurable_markedKingmanSfs n i.val
  have hp : Measurable (fun (count : InteriorSpectrumBin n → ℕ) i => (count i : ℝ)) :=
    Measurable.of_eval fun i => (Measurable.of_discrete (f := fun j : ℕ => (j : ℝ))).comp
      (measurable_pi_apply i)
  have H := congrArg (fun law : Measure (InteriorSpectrumBin n → ℝ) =>
    law.map (fun count => ∑ i, count i)) heq
  rw [Measure.map_map hs hm, Measure.map_map hs hp] at H
  have hc : (fun x => ∑ i : InteriorSpectrumBin n, markedKingmanInteriorSpectrum n x i)
      =ᵐ[variableSizeMarkedLaw n ν θ] markedKingmanSegregating n := by
    filter_upwards [variableSizeMarkedSegregating_ae_eq_sum_sfs hν n θ] with x hx
    exact (Finset.sum_coe_sort (Icc 1 (n - 1)) (fun i : ℕ => markedKingmanSfs n i x)).trans hx.symm
  change (variableSizeMarkedLaw n ν θ).map (fun x => ∑ i, markedKingmanInteriorSpectrum n x i) =
    (deterministicPrfLaw r).map deterministicPrfTotal at H
  rw [Measure.map_congr hc] at H
  exact variableSizeMarked_law_ne_deterministicPrfTotal hn hν θ hθ
    (integrable_variableSizeMutationExposure_sq_piecewise hn h θ) r H

end Rhone.Statistics.Identifiability
