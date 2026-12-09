/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.VariableSizeSfs
public import Rhone.Statistics.Identifiability.PoissonRandomField.KingmanPrfOverdispersion
public import Rhone.Probability.PoissonGeneratingFunction
public import Rhone.Coalescent.KingmanClockMoments

/-! # Strict mixed-Poisson overdispersion in the variable-size Kingman pair -/

@[expose] public section

namespace Rhone.Statistics.Identifiability

open Coalescent Finset MarkovChain MeasureTheory ProbabilityTheory Rhone.Probability
open scoped Interval NNReal ENNReal

private def pairLifetime (q : VariableSizePath 2) : ℝ := q.2 1

private theorem measurable_pairLifetime : Measurable pairLifetime :=
  (measurable_pi_apply 1).comp measurable_snd

private noncomputable def pairMutationExposure (θ : ℝ≥0) (q : VariableSizePath 2) : ℝ :=
  (θ : ℝ) * pairLifetime q

private theorem ae_variableSizePair_card {ν : ℝ → ℝ} (hν : IsSizeFunction ν) :
    ∀ᵐ q ∂variableSizeLaw 2 ν, (q.1 0).parts.card = 2 := by
  have hmeas : MeasurableSet {q : VariableSizePath 2 | (q.1 0).parts.card = 2} := by
    have hm : Measurable (fun q : VariableSizePath 2 => q.1 0) :=
      (measurable_pi_apply 0).comp measurable_fst
    exact hm (MeasurableSet.of_discrete (s := {π | π.parts.card = 2}))
  rw [variableSizeLaw, ae_map_iff (measurable_variableSizePath 2 hν).aemeasurable hmeas]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (partition_path_countdown_general 2)]
    with p hp
  simpa only [variableSizePath, Nat.sub_zero, max_eq_left (min_le_left 2 1)] using hp 0

private theorem ae_pair_exposure_sum {ν : ℝ → ℝ} (hν : IsSizeFunction ν) (θ : ℝ≥0) :
    ∀ᵐ q ∂variableSizeLaw 2 ν,
      (∑ b : KingmanMutationBranch 2, (variableSizeBranchMutationRate 2 θ q b : ℝ)) =
        pairMutationExposure θ q := by
  filter_upwards [ae_variableSizePair_card hν, ae_variableSizeLaw_zero 2 hν,
    ae_variableSizeLaw_nonneg 2 hν] with q hk hq0 hq
  rw [Fintype.sum_prod_type]
  change (∑ j : Fin 1, ∑ B : Finset (Fin 2),
    (variableSizeBranchMutationRate 2 θ q (j, B) : ℝ)) = _
  rw [Fin.sum_univ_one]
  change (∑ B : Finset (Fin 2), if B ∈ (q.1 0).parts ∧ 1 < (q.1 0).parts.card then
    max 0 ((θ : ℝ) / 2 * (q.2 1 - q.2 0)) else 0) = _
  have hp : 0 ≤ (θ : ℝ) / 2 * q.2 1 := mul_nonneg (by positivity) (hq 1)
  simp only [hk, show (1 : ℕ) < 2 by decide, and_true, hq0, sub_zero, max_eq_right hp]
  rw [Finset.sum_ite_mem_eq, sum_const, hk, nsmul_eq_mul]
  unfold pairMutationExposure pairLifetime
  ring

private theorem ae_pair_lifetime_variance_pos {ν : ℝ → ℝ} (hν : IsSizeFunction ν)
    (hL : MemLp pairLifetime 2 (variableSizeLaw 2 ν)) :
    0 < variance pairLifetime (variableSizeLaw 2 ν) := by
  let μ := variableSizeLaw 2 ν
  let : IsProbabilityMeasure μ := isProbabilityMeasure_variableSizeLaw 2 hν
  let A : Set (VariableSizePath 2) := {q | 1 < pairLifetime q}
  have hrate : coalRate 2 = 1 := by norm_num [coalRate]
  have hp : μ A = ENNReal.ofReal (Real.exp (-cumIntensity ν 1)) := by
    have h := variableSizeLaw_first_coalescence 2 hν le_rfl (u := 1) zero_le_one
    simpa only [μ, A, pairLifetime, hrate, Rat.cast_one, one_mul] using h
  have ht : 0 < cumIntensity ν 1 := by
    have h := hν.strictMonoOn (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) zero_le_one zero_lt_one
    rwa [cumIntensity_zero] at h
  have hpos : 0 < μ A := hp.symm ▸ ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  have hlt : μ A < 1 := by
    rw [hp, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr
      (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht))
  by_contra! h
  have hzero : variance pairLifetime μ = 0 := le_antisymm h (variance_nonneg _ _)
  have ha : ∀ᵐ q ∂μ, pairLifetime q = ∫ u, pairLifetime u ∂μ :=
    ae_eq_integral_of_variance_eq_zero hL hzero
  by_cases hc : 1 < ∫ q, pairLifetime q ∂μ
  · have he : A =ᵐ[μ] (Set.univ : Set (VariableSizePath 2)) := by
      rw [Filter.eventuallyEqSet_iff]
      filter_upwards [ha] with q hq
      change (1 < pairLifetime q) ↔ True
      rw [hq]; exact iff_true_intro hc
    rw [measure_congr he, measure_univ] at hlt
    exact (lt_irrefl _) hlt
  · have he : A =ᵐ[μ] (∅ : Set (VariableSizePath 2)) := by
      rw [Filter.eventuallyEqSet_iff]
      filter_upwards [ha] with q hq
      change (1 < pairLifetime q) ↔ False
      rw [hq]; exact iff_false_intro hc
    rw [measure_congr he, measure_empty] at hpos
    exact (lt_irrefl _) hpos

/-- Source: griffiths_tavare1994, sec. 2; watterson1975, eq. (1.4a), (1.5a). -/
theorem variableSizeMarkedPair_variance_sub_mean {ν : ℝ → ℝ} (hν : IsSizeFunction ν)
    (θ : ℝ≥0)
    (h₂ : Integrable (fun q : VariableSizePath 2 => (q.2 1) ^ 2) (variableSizeLaw 2 ν)) :
    variance (markedKingmanSegregating 2) (variableSizeMarkedLaw 2 ν θ) -
        (∫ x, markedKingmanSegregating 2 x ∂variableSizeMarkedLaw 2 ν θ) =
      (θ : ℝ) ^ 2 * variance (fun q : VariableSizePath 2 => q.2 1) (variableSizeLaw 2 ν) := by
  let μ := variableSizeLaw 2 ν
  let : IsProbabilityMeasure μ := isProbabilityMeasure_variableSizeLaw 2 hν
  let K := variableSizeBranchMutationKernel 2 θ
  let f := markedKingmanSegregating 2
  let L := pairMutationExposure θ
  have hT : MemLp pairLifetime 2 μ :=
    (memLp_two_iff_integrable_sq measurable_pairLifetime.aestronglyMeasurable).mpr h₂
  have hL : Integrable L μ := (hT.integrable (by norm_num)).const_mul _
  have hL₂ : Integrable (fun q => L q ^ 2) μ := by
    simpa only [L, pairMutationExposure, pairLifetime, mul_pow] using h₂.const_mul ((θ : ℝ) ^ 2)
  let r (q : VariableSizePath 2) (b : KingmanMutationBranch 2) :=
    variableSizeBranchMutationRate 2 θ q b
  let R (q : VariableSizePath 2) : ℝ := ∑ b, (r q b : ℝ)
  have hR : R =ᵐ[μ] L := ae_pair_exposure_sum hν θ
  have hR₂ : (fun q => R q ^ 2 + R q) =ᵐ[μ] fun q => L q ^ 2 + L q :=
    hR.mono fun q hq => by
      change R q ^ 2 + R q = L q ^ 2 + L q
      rw [hq]
  have hK (q : VariableSizePath 2) : K q = Measure.pi (fun b => poissonMeasure (r q b)) := rfl
  have hmean (q : VariableSizePath 2) : ∫ y, f (q, y) ∂K q = R q := by
    simpa only [hK, f, markedKingmanSegregating, R, r, one_mul]
      using pi_poisson_integral_weighted_count (r q) (fun _ => 1)
  have hsq (q : VariableSizePath 2) : ∫ y, f (q, y) ^ 2 ∂K q = R q ^ 2 + R q := by
    simpa only [hK, f, markedKingmanSegregating, R, r,
      one_pow, one_mul] using pi_poisson_integral_weighted_count_sq (r q) (fun _ => 1)
  have hm : Measurable f := measurable_markedKingmanSegregating 2
  have hf (q : VariableSizePath 2) : Integrable (fun y => f (q, y)) (K q) := by
    simpa only [hK, f, markedKingmanSegregating, r, one_mul]
      using pi_poisson_integrable_weighted_count (r q) (fun _ => 1)
  have hf₂ (q : VariableSizePath 2) : Integrable (fun y => f (q, y) ^ 2) (K q) := by
    simpa only [hK, f, markedKingmanSegregating, r, one_mul]
      using pi_poisson_integrable_weighted_count_sq (r q) (fun _ => 1)
  have hn (x : KingmanMutationHistory 2 × (KingmanMutationBranch 2 → ℕ)) : 0 ≤ f x :=
    markedKingmanSegregating_nonneg 2 x
  have intf : Integrable f (μ.compProd K) := by
    apply (Measure.integrable_compProd_iff hm.aestronglyMeasurable).mpr
    refine ⟨Filter.Eventually.of_forall hf, ?_⟩
    simp_rw [Real.norm_of_nonneg (hn _), hmean]
    exact hL.congr hR.symm
  have intf₂ : Integrable (fun x => f x ^ 2) (μ.compProd K) := by
    apply (Measure.integrable_compProd_iff (hm.pow_const 2).aestronglyMeasurable).mpr
    refine ⟨Filter.Eventually.of_forall hf₂, ?_⟩
    simp_rw [Real.norm_of_nonneg (sq_nonneg (f _)), hsq]
    exact (hL₂.add hL).congr hR₂.symm
  have Hmean : ∫ x, f x ∂μ.compProd K = ∫ q, L q ∂μ := by
    rw [Measure.integral_compProd intf]
    simp_rw [hmean]
    exact integral_congr_ae hR
  have Hsq : ∫ x, f x ^ 2 ∂μ.compProd K = (∫ q, L q ^ 2 ∂μ) + ∫ q, L q ∂μ := by
    rw [Measure.integral_compProd intf₂, ← integral_add hL₂ hL]
    simp_rw [hsq]
    exact integral_congr_ae hR₂
  let : IsProbabilityMeasure (μ.compProd K) := inferInstance
  have hX : MemLp f 2 (μ.compProd K) :=
    (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr intf₂
  have hLp : MemLp L 2 μ :=
    (memLp_two_iff_integrable_sq
      (measurable_pairLifetime.const_mul ((θ : ℝ))).aestronglyMeasurable).mpr hL₂
  change variance f (μ.compProd K) - (∫ x, f x ∂μ.compProd K) =
    (θ : ℝ) ^ 2 * variance pairLifetime μ
  have hmul : variance L μ = (θ : ℝ) ^ 2 * variance pairLifetime μ := by
    unfold L pairMutationExposure
    rw [variance_const_mul]
  rw [← hmul, variance_eq_sub hX, variance_eq_sub hLp]
  change (∫ x, f x ^ 2 ∂μ.compProd K) - (∫ x, f x ∂μ.compProd K) ^ 2 -
      (∫ x, f x ∂μ.compProd K) = (∫ q, L q ^ 2 ∂μ) - (∫ q, L q ∂μ) ^ 2
  rw [Hmean, Hsq]
  ring

/-- Source: griffiths_tavare1994, sec. 2; watterson1975, eq. (1.4a), (1.5a). -/
theorem variableSizeMarkedPair_mean_lt_variance {ν : ℝ → ℝ} (hν : IsSizeFunction ν)
    (θ : ℝ≥0) (hθ : 0 < θ)
    (h₂ : Integrable (fun q : VariableSizePath 2 => (q.2 1) ^ 2) (variableSizeLaw 2 ν)) :
    (∫ x, markedKingmanSegregating 2 x ∂variableSizeMarkedLaw 2 ν θ) <
      variance (markedKingmanSegregating 2) (variableSizeMarkedLaw 2 ν θ) := by
  apply sub_pos.mp
  rw [variableSizeMarkedPair_variance_sub_mean hν θ h₂]
  have hLp : MemLp pairLifetime 2 (variableSizeLaw 2 ν) :=
    (memLp_two_iff_integrable_sq measurable_pairLifetime.aestronglyMeasurable).mpr h₂
  exact mul_pos (pow_pos (by exact_mod_cast hθ) 2) (ae_pair_lifetime_variance_pos hν hLp)

private theorem pairLifetimeLaw_eq_map_exponential {ν : ℝ → ℝ} (hν : IsSizeFunction ν) :
    (variableSizeLaw 2 ν).map pairLifetime = (expMeasure 1).map (cumIntensityInv ν) := by
  let μ := (partitionChain (Fin 2)).jumpHoldLaw ⊥
  have hclock : μ.map (fun p : VariableSizePath 2 => p.2 0) = expMeasure 1 := by
    change μ.map ((fun x : ℕ → ℝ => x 0) ∘ Prod.snd) = _
    rw [← Measure.map_map (measurable_pi_apply 0) measurable_snd]
    simp only [μ, RateChain.jumpHoldLaw, Measure.map_snd_prod, measure_univ, one_smul, clockLaw]
    exact Measure.infinitePi_map_eval (fun _ : ℕ => expMeasure 1) 0
  have heq : pairLifetime ∘ variableSizePath 2 ν =ᵐ[μ]
      (cumIntensityInv ν) ∘ (fun p : VariableSizePath 2 => p.2 0) := by
    filter_upwards [ae_jumpTime_eq_clockTime 2] with p hp
    change cumIntensityInv ν ((partitionChain (Fin 2)).jumpTime p 1) = cumIntensityInv ν (p.2 0)
    rw [hp 1 (by decide)]
    have hrate : coalRate 2 = 1 := by norm_num [coalRate]
    simp [kingmanClockTime, hrate]
  rw [variableSizeLaw, Measure.map_map measurable_pairLifetime (measurable_variableSizePath 2 hν),
    Measure.map_congr heq,
    ← Measure.map_map hν.measurable_cumIntensityInv ((measurable_pi_apply 0).comp measurable_snd),
    hclock]

private theorem integrable_sq_expMeasure_one : Integrable (fun x : ℝ => x ^ 2) (expMeasure 1) := by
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

/-- Source: griffiths_tavare1994, sec. 2. -/
theorem integrable_variableSizePair_lifetime_sq_piecewise {K : ℕ} {c a : ℕ → ℝ}
    (h : IsEpochSchedule K c a) :
    Integrable (fun q : VariableSizePath 2 => (q.2 1) ^ 2)
      (variableSizeLaw 2 (piecewiseSize K c a)) := by
  let ν := piecewiseSize K c a
  have hν : IsSizeFunction ν := isSizeFunction_piecewiseSize h
  have hsize : 0 < a K := h.size_pos K le_rfl
  have htime : 0 ≤ c K := h.nonneg le_rfl
  have hE : ∀ᵐ x ∂expMeasure 1, 0 ≤ x := by
    have he := measure_eq_zero_iff_ae_notMem.mp expMeasure_one_Iio_zero
    filter_upwards [he] with x hx
    exact le_of_not_gt hx
  have hI : Integrable (fun x : ℝ => cumIntensityInv ν x ^ 2) (expMeasure 1) := by
    have hlp : MemLp (fun x : ℝ => x) 2 (expMeasure 1) :=
      (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
        integrable_sq_expMeasure_one
    have he : Integrable (fun x : ℝ => x) (expMeasure 1) := hlp.integrable (by norm_num)
    have hbound : Integrable (fun x : ℝ => (c K + a K * x) ^ 2) (expMeasure 1) := by
      have hh (x : ℝ) : (c K + a K * x) ^ 2 =
          (c K) ^ 2 + (2 * c K * a K) * x + (a K) ^ 2 * x ^ 2 := by
        ring
      have heq : (fun x : ℝ => (c K + a K * x) ^ 2) =
          (fun _ => (c K) ^ 2) + (fun x => (2 * c K * a K) * x) +
            (fun x => (a K) ^ 2 * x ^ 2) := funext hh
      rw [heq]
      exact ((integrable_const ((c K) ^ 2)).add (he.const_mul (2 * c K * a K))).add
        (integrable_sq_expMeasure_one.const_mul ((a K) ^ 2))
    refine hbound.mono' (hν.measurable_cumIntensityInv.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hE] with x hx
    let t := cumIntensityInv ν x
    have ht : 0 ≤ t := (hν.cumIntensityInv_mem x).1
    have hupper : t ≤ c K + a K * x := by
      by_cases hh : c K ≤ t
      · have heq : cumIntensity ν t = x := hν.cumIntensity_cumIntensityInv hx
        rw [cumIntensity_piecewiseSize_of_le h hh] at heq
        have hnon : 0 ≤ epochIntensity c a K := by
          rw [← cumIntensity_piecewiseSize_changePoint h le_rfl]
          exact hν.cumIntensity_nonneg htime
        have hh' : (t - c K) / a K ≤ x := by linarith
        have := (div_le_iff₀ hsize).mp hh'
        linarith
      · exact (lt_of_not_ge hh).le.trans (le_add_of_nonneg_right (mul_nonneg hsize.le hx))
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ ht hupper _
  have hmapped : Integrable (fun x : ℝ => x ^ 2) ((variableSizeLaw 2 ν).map pairLifetime) := by
    rw [pairLifetimeLaw_eq_map_exponential hν,
      integrable_map_measure (by fun_prop) hν.measurable_cumIntensityInv.aemeasurable]
    exact hI
  exact hmapped.comp_aemeasurable measurable_pairLifetime.aemeasurable

/-- Source: griffiths_tavare1994, sec. 2; watterson1975, eq. (1.4a), (1.5a). -/
theorem variableSizeMarkedPair_mean_lt_variance_piecewise {K : ℕ} {c a : ℕ → ℝ}
    (h : IsEpochSchedule K c a) (θ : ℝ≥0) (hθ : 0 < θ) :
    (∫ x, markedKingmanSegregating 2 x ∂variableSizeMarkedLaw 2 (piecewiseSize K c a) θ) <
      variance (markedKingmanSegregating 2) (variableSizeMarkedLaw 2 (piecewiseSize K c a) θ) :=
  variableSizeMarkedPair_mean_lt_variance (isSizeFunction_piecewiseSize h) θ hθ
    (integrable_variableSizePair_lifetime_sq_piecewise h)

/-- Source: griffiths_tavare1994, sec. 2; sawyer_hartl1992. -/
theorem variableSizeMarkedPair_law_ne_deterministicPrfTotal {ν : ℝ → ℝ} (hν : IsSizeFunction ν)
    (θ : ℝ≥0) (hθ : 0 < θ)
    (h₂ : Integrable (fun q : VariableSizePath 2 => (q.2 1) ^ 2) (variableSizeLaw 2 ν))
    {ι : Type*} [Fintype ι] (r : ι → ℝ≥0) :
    (variableSizeMarkedLaw 2 ν θ).map (markedKingmanSegregating 2) ≠
      (deterministicPrfLaw r).map deterministicPrfTotal := by
  intro h
  let μ := variableSizeMarkedLaw 2 ν θ
  let η := deterministicPrfLaw r
  have hm : Measurable (deterministicPrfTotal (ι := ι)) :=
    Finset.measurable_sum univ fun j _ =>
      (Measurable.of_discrete (f := fun x : ℕ => (x : ℝ))).comp (measurable_pi_apply j)
  have hμ := (measurable_markedKingmanSegregating 2).aemeasurable (μ := μ)
  have hη := hm.aemeasurable (μ := η)
  have hmean :
      (∫ x, markedKingmanSegregating 2 x ∂μ) = (∫ x, deterministicPrfTotal x ∂η) := by
    have h' := congrArg (fun law : Measure ℝ => ∫ x, id x ∂law) h
    rw [integral_map hμ measurable_id.aestronglyMeasurable,
      integral_map hη measurable_id.aestronglyMeasurable] at h'
    exact h'
  have hvar : variance (markedKingmanSegregating 2) μ = variance deterministicPrfTotal η := by
    have h' := congrArg (fun law : Measure ℝ => variance id law) h
    rw [variance_map aemeasurable_id hμ, variance_map aemeasurable_id hη] at h'
    exact h'
  have hstrict := variableSizeMarkedPair_mean_lt_variance hν θ hθ h₂
  change (∫ x, markedKingmanSegregating 2 x ∂μ) < variance (markedKingmanSegregating 2) μ at hstrict
  rw [hmean, hvar, deterministicPrfTotal_mean, deterministicPrfTotal_variance] at hstrict
  exact (lt_irrefl _) hstrict

private theorem card_part_pair_eq_one (π : Finpartition (univ : Finset (Fin 2)))
    (hπ : π.parts.card = 2) (B : Finset (Fin 2)) (hB : B ∈ π.parts) : B.card = 1 := by
  have hparts : 1 < π.parts.card := by omega
  obtain ⟨C, hC, hne⟩ := Finset.exists_mem_ne hparts B
  have hsub : ({B, C} : Finset (Finset (Fin 2))) ⊆ π.parts := by
    intro D hD
    rcases (Finset.mem_insert.mp hD) with rfl | hD'
    · exact hB
    · rw [Finset.mem_singleton.mp hD']
      exact hC
  have hle := Finset.sum_le_sum_of_subset (f := fun D : Finset (Fin 2) => D.card) hsub
  rw [Finset.sum_pair (Ne.symm hne), π.sum_card_parts, card_univ, Fintype.card_fin] at hle
  have hBpos := card_pos.mpr (π.nonempty_of_mem_parts hB)
  have hCpos := card_pos.mpr (π.nonempty_of_mem_parts hC)
  omega

/-- Source: griffiths_tavare1994, sec. 2; fu1995. -/
theorem variableSizeMarkedPair_sfs_ae_eq_total {ν : ℝ → ℝ} (hν : IsSizeFunction ν) (θ : ℝ≥0) :
    markedKingmanSfs 2 1 =ᵐ[variableSizeMarkedLaw 2 ν θ] markedKingmanSegregating 2 := by
  let μ := variableSizeLaw 2 ν
  let : IsProbabilityMeasure μ := isProbabilityMeasure_variableSizeLaw 2 hν
  let K := variableSizeBranchMutationKernel 2 θ
  change ∀ᵐ x ∂μ.compProd K, markedKingmanSfs 2 1 x = markedKingmanSegregating 2 x
  rw [Measure.ae_compProd_iff (measurableSet_eq_fun (measurable_markedKingmanSfs 2 1)
    (measurable_markedKingmanSegregating 2))]
  filter_upwards [ae_variableSizePair_card hν] with q hq
  let r := variableSizeBranchMutationRate 2 θ q
  have hzero : ∀ᵐ y ∂K q, ∀ b : KingmanMutationBranch 2, b.2.card ≠ 1 → y b = 0 := by
    rw [ae_all_iff]
    intro b
    by_cases hb : b.2.card = 1
    · exact Filter.Eventually.of_forall fun _ => by simp [hb]
    · have hmem : b.2 ∉ (q.1 0).parts :=
        fun h => hb (card_part_pair_eq_one (q.1 0) hq b.2 h)
      have hb0 : b.1.val = 0 := by have := b.1.isLt; omega
      have hrate : r b = 0 := by
        apply Subtype.ext
        change (if b.2 ∈ (q.1 b.1.val).parts ∧ 1 < (q.1 b.1.val).parts.card
          then max 0 ((θ : ℝ) / 2 * (q.2 (b.1.val + 1) - q.2 b.1.val)) else 0) = 0
        rw [hb0]
        simp only [hmem, false_and, ite_false]
      change ∀ᵐ y ∂Measure.pi (fun j => poissonMeasure (r j)), b.2.card ≠ 1 → y b = 0
      have hsingle : ∀ᵐ z ∂poissonMeasure (r b), z = 0 := by
        rw [hrate, poissonMeasure_zero_eq_dirac]
        simp
      have heval :=
        (measurePreserving_eval (fun j => poissonMeasure (r j)) b).quasiMeasurePreserving
      filter_upwards [heval.ae hsingle] with y hy
      exact fun _ => hy
  filter_upwards [hzero] with y hy
  rw [markedKingmanSfs_eq_weighted, markedKingmanSegregating]
  apply sum_congr rfl
  intro b _
  by_cases hb : b.2.card = 1
  · simp only [ite_eq_left hb, one_mul]
  · simp only [ite_eq_right hb, zero_mul, hy b hb, Nat.cast_zero]

/-- Source: griffiths_tavare1994, sec. 2; watterson1975, eq. (1.4a), (1.5a). -/
theorem variableSizeMarkedPair_sfs_mean_lt_variance_piecewise {K : ℕ} {c a : ℕ → ℝ}
    (h : IsEpochSchedule K c a) (θ : ℝ≥0) (hθ : 0 < θ) :
    (∫ x, markedKingmanSfs 2 1 x ∂variableSizeMarkedLaw 2 (piecewiseSize K c a) θ) <
      variance (markedKingmanSfs 2 1) (variableSizeMarkedLaw 2 (piecewiseSize K c a) θ) := by
  have he := variableSizeMarkedPair_sfs_ae_eq_total (isSizeFunction_piecewiseSize h) θ
  rw [integral_congr_ae he, variance_congr he]
  exact variableSizeMarkedPair_mean_lt_variance_piecewise h θ hθ

/-- Source: griffiths_tavare1994, sec. 2; sawyer_hartl1992. -/
theorem variableSizeMarkedPair_sfs_law_ne_poisson_piecewise {K : ℕ} {c a : ℕ → ℝ}
    (h : IsEpochSchedule K c a) (θ : ℝ≥0) (hθ : 0 < θ) (r : ℝ≥0) :
    (variableSizeMarkedLaw 2 (piecewiseSize K c a) θ).map (markedKingmanSfs 2 1) ≠
      (poissonMeasure r).map (fun j : ℕ => (j : ℝ)) := by
  let ν := piecewiseSize K c a
  have hν := isSizeFunction_piecewiseSize h
  have h₂ := integrable_variableSizePair_lifetime_sq_piecewise h
  let r' : Unit → ℝ≥0 := fun _ => r
  have hPrf : (deterministicPrfLaw r').map deterministicPrfTotal =
      (poissonMeasure r).map (fun j : ℕ => (j : ℝ)) := by
    have htotal : deterministicPrfTotal (ι := Unit) =
        (fun j : ℕ => (j : ℝ)) ∘ (fun x : Unit → ℕ => x ()) := by
      funext x
      simp [deterministicPrfTotal]
    rw [htotal, ← Measure.map_map (Measurable.of_discrete (f := fun j : ℕ => (j : ℝ)))
      (measurable_pi_apply ())]
    unfold deterministicPrfLaw
    rw [(measurePreserving_eval (fun j => poissonMeasure (r' j)) ()).map_eq]
  rw [Measure.map_congr (variableSizeMarkedPair_sfs_ae_eq_total hν θ), ← hPrf]
  exact variableSizeMarkedPair_law_ne_deterministicPrfTotal hν θ hθ h₂ r'

end Rhone.Statistics.Identifiability
