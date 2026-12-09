/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.TajimaD.FourSample
public import Rhone.Statistics.SegregatingGeneratingFunction
public import Rhone.Probability.PoissonSingleEvent
public import Rhone.Coalescent.KingmanDiversityMoments

/-! # The one-site sector of the marked Kingman genealogy -/

@[expose] public section

namespace Rhone.Statistics
open MeasureTheory ProbabilityTheory Finset Coalescent MarkovChain Rhone.Probability
open scoped NNReal ENNReal
noncomputable section

private abbrev Marked (n : ℕ) := KingmanMutationHistory n × (KingmanMutationBranch n → ℕ)

private def singleCounts {n : ℕ} (b : KingmanMutationBranch n) (c : KingmanMutationBranch n) : ℕ :=
  if c = b then 1 else 0

private theorem sum_singleCounts {n : ℕ} (b : KingmanMutationBranch n) :
    ∑ j, singleCounts b j = 1 := by
  simp [singleCounts]

private theorem count_eq_ind_single {n : ℕ} {m : KingmanMutationBranch n → ℕ}
    (h : ∑ b, m b = 1) (b : KingmanMutationBranch n) :
    (m b : ℝ) = if m = singleCounts b then 1 else 0 := by
  have hb : m b ≤ 1 := h ▸ Finset.single_le_sum (fun i _ => Nat.zero_le (m i)) (mem_univ b)
  by_cases hv : m b = 1
  · have he : m = singleCounts b := by
      funext c
      by_cases hc : c = b
      · simp [singleCounts, hc, hv]
      · have hd := Finset.sum_erase_add _ m (mem_univ b)
        rw [h, hv] at hd
        have hz : ∑ i ∈ univ.erase b, m i = 0 := by omega
        have hz' := (Finset.sum_eq_zero_iff_of_nonneg
          (fun i _ => Nat.zero_le (m i))).1 hz c (mem_erase.mpr ⟨hc, mem_univ _⟩)
        simp [singleCounts, hc, hz']
    simp [he, singleCounts]
  · have hn : m ≠ singleCounts b := fun hh => hv (by rw [hh]; simp [singleCounts])
    simp [hn, show m b = 0 by omega]

private theorem one_mark_cell_mass (n : ℕ) (θ : ℝ≥0) (b : KingmanMutationBranch n) :
    (markedKingmanLaw n θ).real {x | x.2 = singleCounts b} =
      ∫ h, Real.exp (- (∑ j, (kingmanBranchMutationRate n θ h j : ℝ))) *
        (kingmanBranchMutationRate n θ h b : ℝ) ∂(partitionChain (Fin n)).jumpHoldLaw ⊥ := by
  let A : Set (Marked n) := {x | x.2 = singleCounts b}
  have hs : MeasurableSet ({singleCounts b} : Set (KingmanMutationBranch n → ℕ)) :=
    MeasurableSet.of_discrete
  have hA : MeasurableSet A := measurable_snd hs
  have hI : Integrable (A.indicator (1 : Marked n → ℝ)) (markedKingmanLaw n θ) :=
    (integrable_const 1).indicator hA
  rw [← integral_indicator_one hA, markedKingmanLaw, Measure.integral_compProd hI]
  apply integral_congr_ae
  refine ae_of_all _ fun h => ?_
  change (∫ m, ({singleCounts b} : Set (KingmanMutationBranch n → ℕ)).indicator
    (1 : (KingmanMutationBranch n → ℕ) → ℝ) m ∂kingmanBranchMutationKernel n θ h) = _
  rw [integral_indicator_one hs]
  exact pi_poisson_real_single_event (kingmanBranchMutationRate n θ h) b

theorem markedKingman_one_site_integral_pi {n : ℕ} (hn : 2 ≤ n) (θ : ℝ≥0) :
    ∫ x in {x : KingmanMutationHistory n × (KingmanMutationBranch n → ℕ) | ∑ b, x.2 b = 1}, markedKingmanPi n x ∂markedKingmanLaw n θ =
      ∫ h, Real.exp (-((θ : ℝ) / 2 *
        kingmanFiniteReward n (fun π => (π.parts.card : ℝ)) h)) *
        ((θ : ℝ) / 2 * kingmanFiniteReward n (kingmanDiversityReward n) h)
        ∂(partitionChain (Fin n)).jumpHoldLaw ⊥ := by
  let A : Set (Marked n) := {x | ∑ b, x.2 b = 1}
  let B (b : KingmanMutationBranch n) : Set (Marked n) := {x | x.2 = singleCounts b}
  let f (b : KingmanMutationBranch n) : Marked n → ℝ :=
    (B b).indicator fun _ => kingmanBranchPairWeight n b.2
  have hA : MeasurableSet A := measurableSet_markedKingman_sum_eq n 1
  have hB (b : KingmanMutationBranch n) : MeasurableSet (B b) :=
    measurable_snd (MeasurableSet.of_discrete (s := {singleCounts b}))
  have hI (b : KingmanMutationBranch n) : Integrable (f b) (markedKingmanLaw n θ) :=
    (integrable_const _).indicator (hB b)
  have hpoint : A.indicator (markedKingmanPi n) = fun x => ∑ b, f b x := by
    funext x
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx]
      unfold markedKingmanPi
      apply Finset.sum_congr rfl
      intro b _
      rw [count_eq_ind_single hx b]
      by_cases h : x.2 = singleCounts b <;> simp [f, B, h]
    · rw [Set.indicator_of_notMem hx]
      symm
      apply Finset.sum_eq_zero
      intro b _
      have hh : x.2 ≠ singleCounts b := by
        intro he
        apply hx
        change ∑ j, x.2 j = 1
        rw [he, sum_singleCounts]
      simp [f, B, hh]
  have hmass (b : KingmanMutationBranch n) :
      ∫ x, f b x ∂markedKingmanLaw n θ =
        kingmanBranchPairWeight n b.2 *
          (∫ h, Real.exp (- (∑ j, (kingmanBranchMutationRate n θ h j : ℝ))) *
            (kingmanBranchMutationRate n θ h b : ℝ) ∂(partitionChain (Fin n)).jumpHoldLaw ⊥) := by
    rw [show f b = (B b).indicator (fun _ => kingmanBranchPairWeight n b.2) by rfl,
      integral_indicator (hB b), setIntegral_const, smul_eq_mul, mul_comm,
      one_mark_cell_mass]
  rw [← integral_indicator hA, hpoint, integral_finsetSum _ (fun b _ => hI b)]
  simp_rw [hmass, ← integral_const_mul]
  have hCell (b : KingmanMutationBranch n) : Integrable (fun h =>
      Real.exp (- (∑ j, (kingmanBranchMutationRate n θ h j : ℝ))) *
        (kingmanBranchMutationRate n θ h b : ℝ)) ((partitionChain (Fin n)).jumpHoldLaw ⊥) := by
    have hmeas := fun h : KingmanMutationHistory n => pi_poisson_real_single_event
      (kingmanBranchMutationRate n θ h) b
    have hm (j : KingmanMutationBranch n) : Measurable
        (fun h => (kingmanBranchMutationRate n θ h j : ℝ)) :=
      measurable_subtype_coe.comp (measurable_kingmanBranchMutationRate n θ j)
    refine Integrable.mono' (integrable_const (1 : ℝ)) (by
      apply Measurable.aestronglyMeasurable
      fun_prop) ?_
    filter_upwards with h
    rw [← hmeas h, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact measureReal_le_one
  rw [← integral_finsetSum _ (fun b _ => (hCell b).const_mul _)]
  apply integral_congr_ae
  refine ae_of_all _ fun h => ?_
  simp_rw [mul_left_comm (kingmanBranchPairWeight n _) (Real.exp _), ← Finset.mul_sum,
    sum_kingmanBranchMutationRate, sum_kingmanBranchMutationRate_weight hn]

private abbrev Partition4 := Finpartition (Finset.univ : Finset (Fin 4))
private noncomputable abbrev jump4 := (partitionChain (Fin 4)).jumpChain
private noncomputable abbrev path4 := jump4.pathLaw (⊥ : Partition4)

private theorem four_epoch_reward_mean (i : Fin 3) :
    (∫ ω, kingmanDiversityReward 4 (ω i.val) ∂path4) =
      ![(2 : ℝ), 5 / 3, 10 / 9] i := by
  have hstep (j : ℕ) (hj : j < 2) :
      (∫ ω, kingmanDiversityReward 4 (ω (j + 1)) ∂path4) =
        (1 - 1 / (![6, 3] : Fin 2 → ℝ) ⟨j, hj⟩) *
          (∫ ω, kingmanDiversityReward 4 (ω j) ∂path4) := by
    rw [← setIntegral_univ,
      jump4.setIntegral_eval_succ _ _ _ MeasurableSet.univ, setIntegral_univ,
      ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [partition_path_countdown_general 4] with ω hw
    have hc : (ω j).parts.card = 4 - j := by rw [hw]; omega
    have hnot : ω j ∉ coalescedPartitions (Fin 4) := by
      rw [mem_coalescedPartitions, hc]
      omega
    have hrate : (coalRate (4 - j) : ℝ) = (![6, 3] : Fin 2 → ℝ) ⟨j, hj⟩ := by
      obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      all_goals norm_num [coalRate]
    have h := kingmanDiversityReward_jump_drift (by decide : 0 < 4) (ω j)
    rw [ite_eq_right hnot, partitionChain_rate, hc, hrate] at h
    have he : (1 - 1 / (![6, 3] : Fin 2 → ℝ) ⟨j, hj⟩) * kingmanDiversityReward 4 (ω j) =
        kingmanDiversityReward 4 (ω j) -
          kingmanDiversityReward 4 (ω j) / (![6, 3] : Fin 2 → ℝ) ⟨j, hj⟩ := by ring
    rw [he]
    linarith only [h]
  have h0 : (∫ ω, kingmanDiversityReward 4 (ω 0) ∂path4) = 2 := by
    rw [jump4.integral_eval, FinChain.expectN_zero, kingmanDiversityReward_bot (by decide)]
  have h1 := hstep 0 (by decide)
  have h2 := hstep 1 (by decide)
  fin_cases i <;> norm_num [h0] at h1 h2 ⊢ <;> linarith only [h0, h1, h2]

private def fourEpochRates : Fin 3 → ℝ := ![6, 3, 1]
private noncomputable def fourMarkRates (θ : ℝ≥0) : Fin 3 → ℝ :=
  fun i => (θ : ℝ) / (![3, 2, 1] : Fin 3 → ℝ) i

private theorem fourMarkRates_nonneg (θ : ℝ≥0) (i : Fin 3) :
    0 ≤ fourMarkRates θ i := by
  fin_cases i <;> norm_num [fourMarkRates] <;> positivity

private theorem fourEpochRates_pos (i : Fin 3) : 0 < fourEpochRates i := by
  fin_cases i <;> norm_num [fourEpochRates]

private theorem four_reward_clock {c : Partition4 → ℝ} :
    ∀ᵐ h ∂(partitionChain (Fin 4)).jumpHoldLaw ⊥,
      kingmanFiniteReward 4 c h =
        ∑ i : Fin 3, c (h.1 i.val) / fourEpochRates i * max 0 (h.2 i.val) := by
  have hcount := Measure.quasiMeasurePreserving_fst
    (ν := clockLaw) |>.ae (partition_path_countdown_general 4)
  change ∀ᵐ h ∂path4.prod clockLaw, _ at hcount ⊢
  filter_upwards [hcount] with h hh
  unfold kingmanFiniteReward
  refine Finset.sum_congr rfl fun i _ => ?_
  have hc : (h.1 i.val).parts.card = 4 - i.val := by
    rw [hh]
    have hi : i.val < 3 := i.isLt
    omega
  have hnot : h.1 i.val ∉ coalescedPartitions (Fin 4) := by
    rw [mem_coalescedPartitions, hc]
    have hi : i.val < 3 := i.isLt
    omega
  simp only [ite_eq_right hnot, RateChain.holdTime, partitionChain_rate, hc]
  have hr : (coalRate (4 - i.val) : ℝ) = fourEpochRates i := by
    fin_cases i <;> norm_num [fourEpochRates, coalRate]
  rw [hr]
  rcases le_total 0 (h.2 i.val) with he | he
  · rw [max_eq_right he, max_eq_right (div_nonneg he (fourEpochRates_pos i).le)]
    ring
  · rw [max_eq_left he, max_eq_left (div_nonpos_of_nonpos_of_nonneg he (fourEpochRates_pos i).le)]
    ring

private noncomputable def fourClockMassZero (θ : ℝ≥0) : ℝ :=
  ∏ i : Fin 3, 1 / (1 + fourMarkRates θ i)

private noncomputable def fourClockDiscount (θ : ℝ≥0) (e : ℕ → ℝ) : ℝ :=
  Real.exp (-(∑ i : Fin 3, fourMarkRates θ i * max 0 (e i.val)))

private theorem integral_fourClockDiscount_mul (θ : ℝ≥0) (i : Fin 3) :
    (∫ e, fourClockDiscount θ e * max 0 (e i.val) ∂clockLaw) =
      fourClockMassZero θ / (1 + fourMarkRates θ i) := by
  let f (j : Fin 3) (t : ℝ) : ℝ :=
    (max 0 t) ^ (if j = i then (1 : ℕ) else 0) *
      Real.exp (-(fourMarkRates θ j * max 0 t))
  have hf (j : Fin 3) : Measurable (f j) := by unfold f; fun_prop
  have hprod (e : ℕ → ℝ) : fourClockDiscount θ e * max 0 (e i.val) =
      ∏ j : Fin 3, f j (e j.val) := by
    unfold fourClockDiscount f
    rw [prod_mul_distrib, ← Real.exp_sum, ← Finset.sum_neg_distrib, mul_comm]
    congr 1
    simp
  simp_rw [hprod]
  have hind : iIndepFun (fun (j : Fin 3) (e : ℕ → ℝ) => e j.val) clockLaw :=
    (iIndepFun_infinitePi (P := fun _ : ℕ => expMeasure 1) (X := fun _ => id)
      (fun _ => measurable_id)).precomp Fin.val_injective
  have hh := hind.integral_prod_comp (𝕜 := ℝ) (f := f)
    (fun j => (measurable_pi_apply j.val).aemeasurable)
    (fun j => (hf j).aestronglyMeasurable)
  simp only [Finset.prod_apply, Function.comp_apply] at hh
  rw [hh]
  let p (j : Fin 3) : ℝ := 1 / (1 + fourMarkRates θ j)
  have hfac (j : Fin 3) :
      (∫ e : ℕ → ℝ, f j (e j.val) ∂clockLaw) = Function.update p i (p i * p i) j := by
    rw [integral_clockLaw_eval j.val (hf j)]
    unfold f
    rw [integral_pow_mul_exp_expMeasure_one (fourMarkRates_nonneg θ j)]
    by_cases hij : j = i
    · subst j
      simp [p, pow_two]
    · simp [p, hij, Function.update_of_ne]
  rw [Finset.prod_congr rfl (fun j _ => hfac j), Finset.prod_update_of_mem (mem_univ i)]
  change (p i * p i) * ∏ j ∈ univ \ {i}, p j = (∏ j, p j) / (1 + fourMarkRates θ i)
  rw [show (univ : Finset (Fin 3)) \ {i} = univ.erase i by ext j; simp, div_eq_mul_inv,
    ← Finset.mul_prod_erase univ p (mem_univ i)]
  unfold p
  ring

private theorem integrable_fourClockDiscount_mul (θ : ℝ≥0) (i : Fin 3) :
    Integrable (fun e => fourClockDiscount θ e * max 0 (e i.val)) clockLaw := by
  have hbase : Integrable (fun e : ℕ → ℝ => max 0 (e i.val)) clockLaw := by
    apply (lintegral_ofReal_ne_top_iff_integrable
      (by fun_prop : Measurable (fun e : ℕ → ℝ => max 0 (e i.val))).aestronglyMeasurable
      (ae_of_all _ fun e => le_max_left 0 (e i.val))).mp
    simp_rw [show ∀ x : ℝ, ENNReal.ofReal (max 0 x) = ENNReal.ofReal x by
      intro x; simp [ENNReal.ofReal_max], lintegral_ofReal_clockLaw]
    exact ENNReal.one_ne_top
  have hsum (e : ℕ → ℝ) :
      0 ≤ ∑ j : Fin 3, fourMarkRates θ j * max 0 (e j.val) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (fourMarkRates_nonneg θ j) (le_max_left _ _)
  have hm : Measurable (fun e => fourClockDiscount θ e * max 0 (e i.val)) := by
    unfold fourClockDiscount
    fun_prop
  refine Integrable.mono' hbase hm.aestronglyMeasurable ?_
  refine ae_of_all _ fun e => ?_
  unfold fourClockDiscount
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (le_max_left _ _))]
  exact mul_le_of_le_one_left (le_max_left _ _)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hsum e)))

private theorem four_exposure_clock (θ : ℝ≥0) :
    ∀ᵐ h ∂(partitionChain (Fin 4)).jumpHoldLaw ⊥,
      (θ : ℝ) / 2 * kingmanFiniteReward 4 (fun π => (π.parts.card : ℝ)) h =
        ∑ i : Fin 3, fourMarkRates θ i * max 0 (h.2 i.val) := by
  filter_upwards [kingmanFiniteLength_ae_eq_clock_sum 4] with h hh
  rw [hh, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  fin_cases i <;> norm_num [fourMarkRates] <;> ring

private theorem fourSingleRewardIntegral (θ : ℝ≥0) (c : Partition4 → ℝ) :
    (∫ h, Real.exp (-((θ : ℝ) / 2 *
        kingmanFiniteReward 4 (fun π => (π.parts.card : ℝ)) h)) *
      ((θ : ℝ) / 2 * kingmanFiniteReward 4 c h)
      ∂(partitionChain (Fin 4)).jumpHoldLaw ⊥) =
    fourClockMassZero θ * ∑ i : Fin 3,
      ((θ : ℝ) / 2 * ((∫ ω, c (ω i.val) ∂path4) / fourEpochRates i)) /
        (1 + fourMarkRates θ i) := by
  have heq : ∀ᵐ h ∂(partitionChain (Fin 4)).jumpHoldLaw ⊥,
      Real.exp (-((θ : ℝ) / 2 *
        kingmanFiniteReward 4 (fun π => (π.parts.card : ℝ)) h)) *
        ((θ : ℝ) / 2 * kingmanFiniteReward 4 c h) =
      ∑ i : Fin 3,
        ((θ : ℝ) / 2 * (c (h.1 i.val) / fourEpochRates i)) *
          (fourClockDiscount θ h.2 * max 0 (h.2 i.val)) := by
    filter_upwards [four_exposure_clock θ, four_reward_clock (c := c)] with h hl hr
    rw [hl, hr, ← fourClockDiscount, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [integral_congr_ae heq, RateChain.jumpHoldLaw]
  let g (i : Fin 3) (ω : ℕ → Partition4) := (θ : ℝ) / 2 * (c (ω i.val) / fourEpochRates i)
  have hg (i : Fin 3) : Integrable (g i) path4 :=
    ((jump4.integrable_eval c i.val ⊥).div_const _).const_mul _
  rw [integral_finsetSum _ (fun i _ => (hg i).mul_prod (integrable_fourClockDiscount_mul θ i)),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_prod_mul (μ := path4) (ν := clockLaw) (g i)
    (fun e => fourClockDiscount θ e * max 0 (e i.val)), integral_fourClockDiscount_mul]
  unfold g
  simp_rw [integral_const_mul, integral_div]
  ring

def kingmanOneSite (n : ℕ) :
    Set (KingmanMutationHistory n × (KingmanMutationBranch n → ℕ)) :=
  {x | ∑ b, x.2 b = 1}

theorem measurableSet_kingmanOneSite (n : ℕ) : MeasurableSet (kingmanOneSite n) :=
  measurableSet_markedKingman_sum_eq n 1

theorem markedKingman_four_one_site_mass (θ : ℝ≥0) :
    (markedKingmanLaw 4 θ).real (kingmanOneSite 4) =
      (6 / (((θ : ℝ) + 1) * (θ + 2) * (θ + 3))) *
      (θ / (θ + 1) + θ / (θ + 2) + θ / (θ + 3)) := by
  unfold kingmanOneSite
  rw [markedKingmanLaw_real_sum_eq]
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one]
  rw [fourSingleRewardIntegral]
  have hcard (i : Fin 3) : (∫ ω, ((ω i.val).parts.card : ℝ) ∂path4) =
      (![4, 3, 2] : Fin 3 → ℝ) i := by
    have hconst : (∫ _ : ℕ → Partition4, (![4, 3, 2] : Fin 3 → ℝ) i ∂path4) =
        (![4, 3, 2] : Fin 3 → ℝ) i := by simp
    rw [← hconst]
    apply integral_congr_ae
    filter_upwards [partition_path_countdown_general 4] with ω hω
    rw [hω]
    fin_cases i <;> norm_num
  simp_rw [hcard]
  rw [Fin.sum_univ_three, fourClockMassZero, Fin.prod_univ_three]
  norm_num [fourMarkRates, fourEpochRates]
  have ht : (0 : ℝ) ≤ θ := NNReal.coe_nonneg θ
  have h1 : 0 < (θ : ℝ) + 1 := by positivity
  have h2 : 0 < (θ : ℝ) + 2 := by positivity
  have h3 : 0 < (θ : ℝ) + 3 := by positivity
  field_simp
  ring

theorem markedKingman_four_one_site_pi_integral (θ : ℝ≥0) :
    (∫ x in kingmanOneSite 4, markedKingmanPi 4 x ∂markedKingmanLaw 4 θ) =
      (6 / (((θ : ℝ) + 1) * (θ + 2) * (θ + 3))) *
      ((5 / 9) * (θ / (θ + 1) + θ / (θ + 2)) + (1 / 2) * θ / (θ + 3)) := by
  unfold kingmanOneSite
  rw [markedKingman_one_site_integral_pi (by decide), fourSingleRewardIntegral]
  simp_rw [four_epoch_reward_mean]
  rw [Fin.sum_univ_three, fourClockMassZero, Fin.prod_univ_three]
  norm_num [fourMarkRates, fourEpochRates]
  have ht : (0 : ℝ) ≤ θ := NNReal.coe_nonneg θ
  have h1 : 0 < (θ : ℝ) + 1 := by positivity
  have h2 : 0 < (θ : ℝ) + 2 := by positivity
  have h3 : 0 < (θ : ℝ) + 3 := by positivity
  field_simp
  ring

theorem markedKingman_four_one_site_tajimaD_mean (θ : ℝ≥0) (hθ : 0 < θ) :
    (∫ x in kingmanOneSite 4, markedKingmanTajimaD 4 x ∂markedKingmanLaw 4 θ) /
      (markedKingmanLaw 4 θ).real (kingmanOneSite 4) =
    (-(θ : ℝ) * (5 * θ + 9) / (198 * (3 * θ ^ 2 + 12 * θ + 11))) /
      Real.sqrt (2 / 363) := by
  have heq : ∀ x ∈ kingmanOneSite 4, markedKingmanTajimaD 4 x =
      (markedKingmanPi 4 x - 6 / 11) / Real.sqrt (2 / 363) := by
    intro x hx
    have hs : markedKingmanSegregating 4 x = 1 := by
      unfold markedKingmanSegregating
      exact_mod_cast (show ∑ b, x.2 b = 1 from hx)
    rw [markedKingmanTajimaD, hs, tajimaD_four]
    norm_num
  rw [setIntegral_congr_fun (measurableSet_kingmanOneSite 4) heq, integral_div,
    integral_sub (integrable_markedKingmanPi (by decide) θ).integrableOn (integrable_const _),
    setIntegral_const, smul_eq_mul, markedKingman_four_one_site_pi_integral,
    markedKingman_four_one_site_mass]
  have hθr : 0 < (θ : ℝ) := NNReal.coe_pos.mpr hθ
  have h1 : 0 < (θ : ℝ) + 1 := by positivity
  have h2 : 0 < (θ : ℝ) + 2 := by positivity
  have h3 : 0 < (θ : ℝ) + 3 := by positivity
  have hp : 0 < (θ : ℝ) / (θ + 1) + θ / (θ + 2) + θ / (θ + 3) := by positivity
  have hpoly : 0 < (3 * (θ : ℝ)^2 + 12 * θ + 11) := by positivity
  have hsqrt : 0 < Real.sqrt (2 / 363) := by positivity
  field_simp
  ring

theorem markedKingman_four_one_site_tajimaD_mean_neg (θ : ℝ≥0) (hθ : 0 < θ) :
    (∫ x in kingmanOneSite 4, markedKingmanTajimaD 4 x ∂markedKingmanLaw 4 θ) /
      (markedKingmanLaw 4 θ).real (kingmanOneSite 4) < 0 := by
  rw [markedKingman_four_one_site_tajimaD_mean θ hθ]
  have hθr : 0 < (θ : ℝ) := NNReal.coe_pos.mpr hθ
  exact div_neg_of_neg_of_pos (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
    (neg_neg_of_pos hθr) (by positivity)) (by positivity)) (by positivity)

theorem markedKingman_four_one_site_mass_pos (θ : ℝ≥0) (hθ : 0 < θ) :
    0 < (markedKingmanLaw 4 θ).real (kingmanOneSite 4) := by
  rw [markedKingman_four_one_site_mass]
  have ht : 0 < (θ : ℝ) := NNReal.coe_pos.mpr hθ
  positivity

private theorem zero_four_mark_rate (θ : ℝ≥0) (h : KingmanMutationHistory 4)
    (b : KingmanMutationBranch 4) (hb : b.2.card = 0 ∨ b.2.card = 4) :
    (kingmanBranchMutationRate 4 θ h b : ℝ) = 0 := by
  change (if b.2 ∈ (h.1 b.1.val).parts ∧ 1 < (h.1 b.1.val).parts.card then
    max 0 ((θ : ℝ) / 2 * (partitionChain (Fin 4)).holdTime h b.1.val) else 0) = 0
  split_ifs with hc
  · obtain h0 | h4 := hb
    · have he := Finset.card_eq_zero.mp h0
      exact ((h.1 b.1.val).empty_notMem_parts (he ▸ hc.1)).elim
    · let π := h.1 b.1.val
      have hbfull : b.2 = Finset.univ := Finset.eq_univ_of_card b.2 (by simpa using h4)
      have hle : π.parts.card ≤ 1 := Finset.card_le_one.mpr fun a ha d hd => by
        have hpart (u : Finset (Fin 4)) (hu : u ∈ π.parts) : u = b.2 :=
          π.disjoint.eq_of_le hu hc.1 (π.ne_bot hu) (hbfull ▸ Finset.subset_univ u)
        exact (hpart a ha).trans (hpart d hd).symm
      exact (not_lt_of_ge hle hc.2).elim
  · rfl

theorem markedKingman_four_one_site_pi_support (θ : ℝ≥0) :
    ∀ᵐ x ∂(markedKingmanLaw 4 θ).restrict (kingmanOneSite 4),
      markedKingmanPi 4 x = 1 / 2 ∨ markedKingmanPi 4 x = 2 / 3 := by
  let μ := markedKingmanLaw 4 θ
  have hcell : ∀ᵐ x ∂μ, ∀ b : KingmanMutationBranch 4,
      b.2.card = 0 ∨ b.2.card = 4 → x.2 ≠ singleCounts b := by
    rw [ae_all_iff]
    intro b
    by_cases hb : b.2.card = 0 ∨ b.2.card = 4
    · have hz : μ.real {x | x.2 = singleCounts b} = 0 := by
        rw [one_mark_cell_mass]
        simp [zero_four_mark_rate θ _ b hb]
      have hzn : μ {x | x.2 = singleCounts b} = 0 :=
        (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hz
      apply ae_iff.mpr
      simpa only [hb, true_implies, not_not] using hzn
    · exact ae_of_all _ fun _ h => (hb h).elim
  filter_upwards [ae_restrict_of_ae hcell, ae_restrict_mem (measurableSet_kingmanOneSite 4)]
    with x hcell hx
  have hsum : ∑ b, x.2 b = 1 := hx
  have hsome : ∃ b, x.2 b = 1 := by
    by_contra! h
    have hz : ∀ b, x.2 b = 0 := by
      intro b
      have hb : x.2 b ≤ 1 := hsum ▸
        Finset.single_le_sum (fun j _ => Nat.zero_le (x.2 j)) (mem_univ b)
      have hne := h b
      omega
    simp [hz] at hsum
  obtain ⟨b, hb⟩ := hsome
  have hxcell : x.2 = singleCounts b := by
    have hh := count_eq_ind_single hsum b
    rw [hb] at hh
    split at hh
    · assumption
    · norm_num at hh
  have hnot := fun h => hcell b h hxcell
  have hcard : b.2.card ≤ 4 := by simpa using b.2.card_le_univ
  have hc : b.2.card = 1 ∨ b.2.card = 2 ∨ b.2.card = 3 := by
    have h0 : b.2.card ≠ 0 := fun h => hnot (Or.inl h)
    have h4 : b.2.card ≠ 4 := fun h => hnot (Or.inr h)
    omega
  unfold markedKingmanPi
  simp_rw [hxcell, singleCounts]
  rw [Finset.sum_eq_single b]
  · simp only [↓reduceIte, Nat.cast_one, mul_one, kingmanBranchPairWeight_four]
    rcases hc with hc | hc | hc <;> norm_num [hc]
  · intro j _ hj
    simp [hj]
  · simp

theorem markedKingman_four_one_site_doubleton_probability (θ : ℝ≥0) (hθ : 0 < θ) :
    (markedKingmanLaw 4 θ).real
        (kingmanOneSite 4 ∩ {x | markedKingmanPi 4 x = 2 / 3}) /
      (markedKingmanLaw 4 θ).real (kingmanOneSite 4) =
      (θ / ((θ : ℝ) + 1) + θ / (θ + 2)) /
        (3 * (θ / (θ + 1) + θ / (θ + 2) + θ / (θ + 3))) := by
  let μ := markedKingmanLaw 4 θ
  let A := kingmanOneSite 4
  let B : Set (Marked 4) := {x | markedKingmanPi 4 x = 2 / 3}
  have hB : MeasurableSet B := measurable_markedKingmanPi 4 (measurableSet_singleton _)
  have eq : (∫ x in A, markedKingmanPi 4 x ∂μ) =
      (1 / 2) * μ.real A + (1 / 6) * μ.real (A ∩ B) := by
    have hpoint : ∀ᵐ x ∂μ.restrict A, markedKingmanPi 4 x =
        (1 / 2) + B.indicator (fun _ => (1 / 6 : ℝ)) x := by
      filter_upwards [markedKingman_four_one_site_pi_support θ] with x h
      rcases h with h | h <;> norm_num [B, Set.indicator, h]
    rw [integral_congr_ae hpoint, integral_add (integrable_const _)
      ((integrable_const _).indicator hB), setIntegral_const, smul_eq_mul,
      integral_indicator hB, setIntegral_const, smul_eq_mul]
    simp only [measureReal_def, Measure.restrict_apply hB, Set.inter_comm B A]
    ring
  change μ.real (A ∩ B) / μ.real A = _
  have hmass : 0 < μ.real A := markedKingman_four_one_site_mass_pos θ hθ
  have hq : 0 < (θ : ℝ) / (θ + 1) + θ / (θ + 2) + θ / (θ + 3) := by
    have ht : 0 < (θ : ℝ) := NNReal.coe_pos.mpr hθ
    positivity
  have heq : μ.real (A ∩ B) = 6 * ((∫ x in A, markedKingmanPi 4 x ∂μ) - μ.real A / 2) := by
    linarith only [eq]
  rw [heq]
  change 6 * ((∫ x in kingmanOneSite 4, markedKingmanPi 4 x ∂markedKingmanLaw 4 θ) -
    (markedKingmanLaw 4 θ).real (kingmanOneSite 4) / 2) /
      (markedKingmanLaw 4 θ).real (kingmanOneSite 4) = _
  rw [markedKingman_four_one_site_pi_integral, markedKingman_four_one_site_mass]
  have ht : 0 < (θ : ℝ) := NNReal.coe_pos.mpr hθ
  have h1 : 0 < (θ : ℝ) + 1 := by positivity
  have h2 : 0 < (θ : ℝ) + 2 := by positivity
  have h3 : 0 < (θ : ℝ) + 3 := by positivity
  field_simp
  ring

end

end Rhone.Statistics
