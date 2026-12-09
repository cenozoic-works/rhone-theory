/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.ARG.ParityDiscount

/-! # Discounted parity counts along the interval ARG path -/

@[expose] public section

namespace Rhone.Coalescent.IntervalProcess

open Finset FiniteLaminarParity ParityCount MeasureTheory ProbabilityTheory SmcPrime SmcSupport
  BiallelicObservation Filter Topology
open scoped ENNReal NNReal

noncomputable def parityIdsAt {N : ℕ} (q : GenomicProbe) (S : Finset (Fin N))
    (ω : EventPath) (n : ℕ) : Finset ℕ :=
  oddFiberValues S (fun i => ancestorLabel N ω q i n)

private theorem parityIdsAt_measurable_piLE {N : ℕ} (q : GenomicProbe) (S : Finset (Fin N))
    (k n : ℕ) (hkn : k ≤ n) :
    Measurable[Filtration.piLE (X := fun _ : ℕ => AugmentedState) n]
      (fun ω => parityIdsAt q S ω k) := by
  let _ : MeasurableSpace EventPath := Filtration.piLE (X := fun _ : ℕ => AugmentedState) n
  exact (measurable_of_countable (fun f : Fin N → ℕ => oddFiberValues S f)).comp
    (measurable_pi_iff.mpr fun i => ancestorLabel_measurable_piLE N q i k n hkn)

private theorem parityIdsAt_succ {N : ℕ} (q : GenomicProbe) (S : Finset (Fin N))
    (ω : EventPath) (n : ℕ) :
    parityIdsAt q S ω (n + 1) = oddFiberValues (parityIdsAt q S ω n)
      (ancestorStep (ω n).1 (ω (n + 1)).2.2 q) :=
  oddFiberValues_comp S (fun i => ancestorLabel N ω q i n) _

private theorem parityIdsAt_carried {N : ℕ} {ω : EventPath}
    (h : ChronologicalAncestryPath N ω) (q : GenomicProbe) (S : Finset (Fin N)) (n : ℕ) :
    ∀ u ∈ parityIdsAt q S ω n, ancestorCarried (ω n).1 (q.val : ℝ) u := by
  intro u hu
  obtain ⟨i, _, hi⟩ := mem_image.mp (mem_filter.mp hu).1
  exact hi ▸ h.ancestorCarried q i n

private theorem parityIdsAt_even {N : ℕ} (q : GenomicProbe) (S : Finset (Fin N))
    (hS : Even S.card) (ω : EventPath) (n : ℕ) : Even (parityIdsAt q S ω n).card := by
  rw [← Nat.not_odd_iff_even]
  exact fun h => (Nat.not_odd_iff_even.mpr hS) ((oddFiberValues_card_odd_iff S _).mp h)

noncomputable def parityCountPrefix {N : ℕ} (a b : ℝ) (x y : GenomicProbe)
    (A B : Finset (Fin N)) (ω : EventPath) (n : ℕ) : ℝ :=
  ∑ k ∈ range n, cost a b (fromOddIds (parityIdsAt x A ω k) (parityIdsAt y B ω k)) *
    ((ω (k+1)).1.1 - (ω k).1.1)

private theorem parityCountPrefix_measurable_piLE {N : ℕ} (a b : ℝ) (x y : GenomicProbe)
    (A B : Finset (Fin N)) (n : ℕ) :
    Measurable[Filtration.piLE (X := fun _ : ℕ => AugmentedState) n]
      (fun ω => parityCountPrefix a b x y A B ω n) := by
  have ht (k : ℕ) (hk : k ≤ n) :
      Measurable[Filtration.piLE (X := fun _ : ℕ => AugmentedState) n]
        (fun ω : EventPath => (ω k).1.1) :=
    ((Rhone.MarkovChain.DiscreteProcess.measurable_eval_piLE k).mono
      ((Filtration.piLE (X := fun _ : ℕ => AugmentedState)).mono hk) le_rfl).fst.fst
  unfold parityCountPrefix
  apply Finset.measurable_sum
  intro k hk
  have hkn : k < n := mem_range.mp hk
  exact ((measurable_of_countable (fun p : Finset ℕ × Finset ℕ =>
    cost a b (fromOddIds p.1 p.2))).comp
      ((parityIdsAt_measurable_piLE x A k n hkn.le).prodMk
        (parityIdsAt_measurable_piLE y B k n hkn.le))).mul
      ((ht (k+1) (by omega)).sub (ht k hkn.le))

noncomputable def discountedParityPotential {N : ℕ} (a b : ℝ) (x y : GenomicProbe)
    (A B : Finset (Fin N)) (ψ : ParityCount.State → ℝ)
    (ω : EventPath) (n : ℕ) : ℝ≥0∞ :=
  pairDiscount 1 0 (parityCountPrefix a b x y A B ω n) *
    ENNReal.ofReal (ψ (fromOddIds (parityIdsAt x A ω n) (parityIdsAt y B ω n)))

private theorem discountedParityPotential_succ {N : ℕ} (a b : ℝ) (x y : GenomicProbe)
    (A B : Finset (Fin N)) (ψ : ParityCount.State → ℝ) (ω : EventPath) (n : ℕ) :
    discountedParityPotential a b x y A B ψ ω (n+1) =
      pairDiscount 1 0 (parityCountPrefix a b x y A B ω n) *
        (pairDiscount (cost a b (fromOddIds (parityIdsAt x A ω n) (parityIdsAt y B ω n)))
          (ω n).1.1 (ω (n+1)).1.1 *
          ENNReal.ofReal (ψ (fromOddIds
            (oddFiberValues (parityIdsAt x A ω n) (ancestorStep (ω n).1 (ω (n+1)).2.2 x))
            (oddFiberValues (parityIdsAt y B ω n)
              (ancestorStep (ω n).1 (ω (n+1)).2.2 y))))) := by
  unfold discountedParityPotential
  rw [← mul_assoc, parityIdsAt_succ x, parityIdsAt_succ y]
  congr 1
  unfold pairDiscount parityCountPrefix
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, sum_range_succ]
  congr 2
  ring

set_option maxHeartbeats 450000 in
theorem discountedParityPotential_lintegral_succ {N : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (x y : GenomicProbe) (hxy : x < y) (A B : Finset (Fin N)) (hA : Even A.card)
    (hB : Even B.card) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {ψ : ParityCount.State → ℝ}
    (hψ : IsSolution N (R * ((y.val : ℝ) - (x.val : ℝ))) a b ψ)
    (hbound : ∀ s, 0 ≤ ψ s ∧ ψ s ≤ 1) (n : ℕ) :
    (∫⁻ ω, discountedParityPotential a b x y A B ψ ω (n+1)
        ∂(eventProcess false R).pathLaw (initialState N,(0,.inl ()))) =
      ∫⁻ ω, discountedParityPotential a b x y A B ψ ω n
        ∂(eventProcess false R).pathLaw (initialState N,(0,.inl ())) := by
  let D := AugmentedState × Finset ℕ × Finset ℕ × ℝ
  let H (ω : EventPath) : D := (ω n, parityIdsAt x A ω n,
    parityIdsAt y B ω n, parityCountPrefix a b x y A B ω n)
  have hH : Measurable[Filtration.piLE (X := fun _ : ℕ => AugmentedState) n] H :=
    (Rhone.MarkovChain.DiscreteProcess.measurable_eval_piLE n).prodMk
      ((parityIdsAt_measurable_piLE x A n n le_rfl).prodMk
        ((parityIdsAt_measurable_piLE y B n n le_rfl).prodMk
          (parityCountPrefix_measurable_piLE a b x y A B n)))
  let F (p : D × AugmentedState) : ℝ≥0∞ :=
    pairDiscount 1 0 p.1.2.2.2 *
      (pairDiscount (cost a b (fromOddIds p.1.2.1 p.1.2.2.1)) p.1.1.1.1 p.2.1.1 *
        ENNReal.ofReal (ψ (fromOddIds
          (oddFiberValues p.1.2.1 (ancestorStep p.1.1.1 p.2.2.2 x))
          (oddFiberValues p.1.2.2.1 (ancestorStep p.1.1.1 p.2.2.2 y)))))
  have hF : Measurable F := by
    have hU : Measurable (fun p : D × AugmentedState => p.1.2.1) := measurable_fst.snd.fst
    have hV : Measurable (fun p : D × AugmentedState => p.1.2.2.1) := measurable_fst.snd.snd.fst
    let project (p : D × AugmentedState) : Finset ℕ × Finset ℕ := (p.1.2.1, p.1.2.2.1)
    let costFn (u : Finset ℕ × Finset ℕ) := cost a b (fromOddIds u.1 u.2)
    have hproject : Measurable project := hU.prodMk hV
    have hcostFn : Measurable costFn := measurable_of_countable costFn
    have hcost : Measurable (fun p : D × AugmentedState =>
        cost a b (fromOddIds p.1.2.1 p.1.2.2.1)) := by
      change Measurable (costFn ∘ project)
      exact hcostFn.comp hproject
    have hstate : Measurable (fun p : D × AugmentedState => p.1.1.1) :=
      measurable_fst.fst.fst
    have hevent : Measurable (fun p : D × AugmentedState => p.2.2.2) :=
      measurable_snd.snd.snd
    have hsets (q : GenomicProbe) (u : D × AugmentedState → Finset ℕ) (hu : Measurable u) :
        Measurable (fun p => oddFiberValues (u p) (ancestorStep p.1.1.1 p.2.2.2 q)) := by
      let args (p : D × AugmentedState) : (State × Event) × Finset ℕ :=
        ((p.1.1.1,p.2.2.2), u p)
      have hargs : Measurable args := (hstate.prodMk hevent).prodMk hu
      change Measurable ((fun p : (State × Event) × Finset ℕ =>
        oddFiberValues p.2 (ancestorStep p.1.1 p.1.2 q)) ∘ args)
      exact (oddFiberValues_ancestorStep_measurable q).comp hargs
    let step (p : D × AugmentedState) : Finset ℕ × Finset ℕ :=
      (oddFiberValues p.1.2.1 (ancestorStep p.1.1.1 p.2.2.2 x),
        oddFiberValues p.1.2.2.1 (ancestorStep p.1.1.1 p.2.2.2 y))
    let ψFn (p : Finset ℕ × Finset ℕ) := ENNReal.ofReal (ψ (fromOddIds p.1 p.2))
    have hstep : Measurable step := (hsets x _ hU).prodMk (hsets y _ hV)
    have hψFn : Measurable ψFn := measurable_of_countable ψFn
    have hpotential : Measurable (fun p : D × AugmentedState => ψFn (step p)) :=
      hψFn.comp hstep
    have hp : Measurable (fun p : D × AugmentedState => p.1.2.2.2) :=
      measurable_fst.snd.snd.snd
    have ht : Measurable (fun p : D × AugmentedState => (p.1.1.1.1, p.2.1.1)) :=
      measurable_fst.fst.fst.fst.prodMk measurable_snd.fst.fst
    have hpDisc : Measurable (fun p : D × AugmentedState => pairDiscount 1 0 p.1.2.2.2) :=
      pairDiscount_measurable.comp (measurable_const.prodMk (measurable_const.prodMk hp))
    exact hpDisc.mul ((pairDiscount_measurable.comp (hcost.prodMk ht)).mul hpotential)
  have he (ω : EventPath) : discountedParityPotential a b x y A B ψ ω (n+1) =
      F (H ω, ω (n+1)) := discountedParityPotential_succ a b x y A B ψ ω n
  rw [lintegral_congr he]
  rw [Rhone.MarkovChain.IntervalProcess.pathLaw_lintegral_adapted_step _ _ n hH
    measurable_fst (fun _ => rfl) hF]
  apply lintegral_congr_ae
  filter_upwards [eventProcess_chronologicalAncestryPath N false R] with ω hω
  let U := parityIdsAt x A ω n
  let V := parityIdsAt y B ω n
  have hbox : inBox N (fromOddIds U V) := by
    rw [inBox, fromOddIds_leftCount, fromOddIds_rightCount]
    exact ⟨(oddFiberValues_card_le A _).trans (by simpa using (card_le_univ A)),
      (oddFiberValues_card_le B _).trans (by simpa using (card_le_univ B)),
      parityIdsAt_even x A hA ω n, parityIdsAt_even y B hB ω n⟩
  change (∫⁻ w, pairDiscount 1 0 (parityCountPrefix a b x y A B ω n) * _
      ∂eventKernel false R (ω n)) = _
  rw [lintegral_const_mul' _ _ (by unfold pairDiscount; exact ENNReal.ofReal_ne_top)]
  unfold discountedParityPotential
  exact congrArg (pairDiscount 1 0 (parityCountPrefix a b x y A B ω n) * ·)
    (eventKernel_oddParityCount_discount R hR x y hxy (ω n) (hω.valid n) U V
      (parityIdsAt_carried hω x A n) (parityIdsAt_carried hω y B n) ha hb hψ hbound hbox)

private theorem parityIdsAt_empty_of_complete {N : ℕ} {ω : EventPath}
    (h : ChronologicalAncestryPath N ω) (q : GenomicProbe) (S : Finset (Fin N))
    (hS : Even S.card) (k : ℕ) (hk : (ω k).1.2.2.1 ≤ 1) :
    parityIdsAt q S ω k = ∅ := by
  have hcov : CompletedCoverage (ω k).1 := fun _ i j _ _ =>
    Fin.ext (by have := i.isLt; have := j.isLt; omega)
  have heq : ∀ i j, ancestorLabel N ω q i k = ancestorLabel N ω q j k :=
    h.completed_of_coverage k hcov q
  unfold parityIdsAt oddFiberValues
  apply filter_eq_empty_iff.mpr
  intro b hb
  obtain ⟨i,_,rfl⟩ := mem_image.mp hb
  rw [filter_true_of_mem (fun j _ => heq j i)]
  exact Nat.not_odd_iff_even.mpr hS

private theorem parityExposure_toReal_eq_sum {N : ℕ} {ω : EventPath}
    (h : ChronologicalAncestryPath N ω) (q : GenomicProbe) (S : Finset (Fin N))
    (hS : Even S.card) (n : ℕ) (hn : ∀ k ≥ n, (ω k).1.2.2.1 ≤ 1) :
    (argParityExposureReward ω q S).toReal =
      ∑ k ∈ range n, (parityIdsAt q S ω k).card * ((ω (k+1)).1.1 - (ω k).1.1) := by
  have he (k : ℕ) :
      oddCarriedIds S (fun i => ancestorLabel N ω q i k) = parityIdsAt q S ω k := by
    simp only [oddCarriedIds, parityIdsAt, oddFiberValues, Nat.not_even_iff_odd]
  unfold argParityExposureReward
  simp_rw [he]
  rw [tsum_eq_sum (s := range n)]
  · rw [ENNReal.toReal_sum]
    · apply sum_congr rfl
      intro k _
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast,
        ENNReal.toReal_ofReal (sub_nonneg.mpr (h.time_monotone (Nat.le_succ k)))]
    · intro k _
      exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
  · intro k hk
    have hk' : n ≤ k := by simpa only [mem_range, not_lt] using hk
    rw [parityIdsAt_empty_of_complete h q S hS k (hn k hk'), card_empty, Nat.cast_zero, zero_mul]

private theorem parityIdsAt_zero {N : ℕ} (q : GenomicProbe) (S : Finset (Fin N))
    (ω : EventPath) : parityIdsAt q S ω 0 = S.image Fin.val :=
  oddFiberValues_of_injective S _ (fun _ _ _ _ h => Fin.ext h)

set_option maxHeartbeats 800000 in
theorem eventProcess_jointParityExposure_laplace {N : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (x y : GenomicProbe) (hxy : x < y) (A B : Finset (Fin N)) (hA : Even A.card)
    (hB : Even B.card) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {ψ : ParityCount.State → ℝ}
    (hψ : IsSolution N (R * ((y.val : ℝ) - (x.val : ℝ))) a b ψ)
    (hbound : ∀ s, 0 ≤ ψ s ∧ ψ s ≤ 1) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (-(a / 2 * (argParityExposureReward ω x A).toReal +
          b / 2 * (argParityExposureReward ω y B).toReal)))
        ∂(eventProcess false R).pathLaw (initialState N,(0,.inl ()))) =
      ENNReal.ofReal (ψ (fromOddIds A B)) := by
  let μ := (eventProcess false R).pathLaw (initialState N,(0,.inl ()))
  let p := ENNReal.ofReal (ψ (fromOddIds A B))
  have hinit : fromOddIds (A.image Fin.val) (B.image Fin.val) = fromOddIds A B := by
    have hi : Function.Injective (Fin.val : Fin N → ℕ) := Fin.val_injective
    simp [fromOddIds, ← image_sdiff A B hi, ← image_sdiff B A hi,
      ← image_inter A B hi, card_image_of_injective _ hi]
  have hval (n : ℕ) : ∫⁻ ω, discountedParityPotential a b x y A B ψ ω n ∂μ = p := by
    induction n with
    | zero =>
      simp [discountedParityPotential, parityCountPrefix, pairDiscount, parityIdsAt_zero, hinit, p]
    | succ n ih =>
      exact (discountedParityPotential_lintegral_succ R hR x y hxy A B hA hB
        ha hb hψ hbound n).trans ih
  have hmeas (n : ℕ) : Measurable (fun ω => discountedParityPotential a b x y A B ψ ω n) := by
    let F := Filtration.piLE (X := fun _ : ℕ => AugmentedState)
    have hp := (parityCountPrefix_measurable_piLE a b x y A B n).mono (F.le n) le_rfl
    have hU := (parityIdsAt_measurable_piLE x A n n le_rfl).mono (F.le n) le_rfl
    have hV := (parityIdsAt_measurable_piLE y B n n le_rfl).mono (F.le n) le_rfl
    have hd : Measurable (fun ω => pairDiscount 1 0 (parityCountPrefix a b x y A B ω n)) :=
      pairDiscount_measurable.comp (measurable_const.prodMk (measurable_const.prodMk hp))
    exact hd.mul ((measurable_of_countable (fun p : Finset ℕ × Finset ℕ =>
      ENNReal.ofReal (ψ (fromOddIds p.1 p.2)))).comp (hU.prodMk hV))
  have hbnd (n : ℕ) : ∀ᵐ ω ∂μ, discountedParityPotential a b x y A B ψ ω n ≤
      (fun _ => (1 : ℝ≥0∞)) ω := by
    filter_upwards [eventProcess_chronologicalAncestryPath N false R] with ω hω
    have hp : 0 ≤ parityCountPrefix a b x y A B ω n := by
      unfold parityCountPrefix
      exact Finset.sum_nonneg fun k _ =>
        mul_nonneg (by unfold cost; positivity) (sub_nonneg.mpr (hω.time_monotone (Nat.le_succ k)))
    unfold discountedParityPotential
    apply mul_le_one'
    · exact ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr (by
        simpa only [one_mul, sub_zero, neg_nonpos] using hp))
    · exact ENNReal.ofReal_le_one.mpr (hbound _).2
  let F (ω : EventPath) := ENNReal.ofReal (Real.exp
    (-(a / 2 * (argParityExposureReward ω x A).toReal +
        b / 2 * (argParityExposureReward ω y B).toReal)))
  have hlim : ∀ᵐ ω ∂μ,
      Tendsto (discountedParityPotential a b x y A B ψ ω) atTop (𝓝 (F ω)) := by
    filter_upwards [eventProcess_chronologicalAncestryPath N false R,
      eventProcess_liveCount_reaches_one N R hR] with ω hω hterm
    obtain ⟨K,hK⟩ := hterm
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop K] with n hn
    have hgate (k : ℕ) (hk : n ≤ k) := hK k (hn.trans hk)
    have hprefix : parityCountPrefix a b x y A B ω n =
        a / 2 * (argParityExposureReward ω x A).toReal +
          b / 2 * (argParityExposureReward ω y B).toReal := by
      rw [parityExposure_toReal_eq_sum hω x A hA n hgate,
        parityExposure_toReal_eq_sum hω y B hB n hgate, mul_sum, mul_sum, ← sum_add_distrib]
      unfold parityCountPrefix
      apply sum_congr rfl
      intro k _
      rw [cost, fromOddIds_leftCount, fromOddIds_rightCount]
      ring
    simp [discountedParityPotential, hprefix, pairDiscount, F, fromOddIds, hψ.1,
      parityIdsAt_empty_of_complete hω x A hA n (hK n hn),
      parityIdsAt_empty_of_complete hω y B hB n (hK n hn)]
  have hT := tendsto_lintegral_of_dominated_convergence (fun _ => (1 : ℝ≥0∞))
    hmeas hbnd (by simp) hlim
  apply tendsto_nhds_unique hT
  simp_rw [hval]
  exact tendsto_const_nhds

private theorem measurable_argParityExposureReward {N : ℕ} (q : GenomicProbe)
    (S : Finset (Fin N)) : Measurable (fun ω => argParityExposureReward ω q S) := by
  unfold argParityExposureReward
  apply Measurable.tsum
  intro k
  have hids : Measurable (fun ω : EventPath => fun i : Fin N => ancestorLabel N ω q i k) :=
    measurable_pi_iff.mpr fun i => ancestorLabel_measurable N q i k
  exact ((measurable_of_countable (fun f : Fin N → ℕ =>
    ((oddCarriedIds S f).card : ℝ≥0∞))).comp hids).mul
    (ENNReal.measurable_ofReal.comp
      (((measurable_pi_apply (k+1)).fst.fst).sub ((measurable_pi_apply k).fst.fst)))

theorem fullARG_jointEvenSignMoment_eq_parityPotential {N : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (x y : GenomicProbe) (hxy : x < y) (a b : ℝ≥0)
    (S T : Finset (Fin N)) (hS : Even S.card) (hT : Even T.card)
    {ψ : ParityCount.State → ℝ}
    (hψ : IsSolution N (R * ((y.val : ℝ) - (x.val : ℝ))) a b ψ)
    (hbound : ∀ s, 0 ≤ ψ s ∧ ψ s ≤ 1) :
    (∫ w, (∏ i ∈ S, alleleSign (w.1 i)) * (∏ j ∈ T, alleleSign (w.2 j))
      ∂(fullARGGenealogyLaw N R).bind (twoProbePIMObservationKernel x y
        (PMF.uniformOfFintype (Fin 2)) (PMF.uniformOfFintype (Fin 2)) a b)) =
      ψ (fromOddIds S T) := by
  rw [fullARG_integral_sign_product_pair_eq_path_rewards R hR x y a b S T hS hT]
  let μ := (eventProcess false R).pathLaw (initialState N,(0,.inl ()))
  let F (ω : EventPath) := Real.exp
    (-((a : ℝ) / 2 * (argParityExposureReward ω x S).toReal +
        (b : ℝ) / 2 * (argParityExposureReward ω y T).toReal))
  have hF : Measurable F := Real.measurable_exp.comp
    ((((measurable_argParityExposureReward x S).ennreal_toReal.const_mul _).add
      ((measurable_argParityExposureReward y T).ennreal_toReal.const_mul _)).neg)
  have hnn (ω : EventPath) : 0 ≤ F ω := (Real.exp_pos _).le
  have hint : Integrable F μ := Integrable.of_bound hF.aestronglyMeasurable 1
    (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hnn ω)]
      apply Real.exp_le_one_iff.mpr
      exact neg_nonpos.mpr (by positivity))
  have he := eventProcess_jointParityExposure_laplace R hR x y hxy S T hS hT
    a.coe_nonneg b.coe_nonneg hψ hbound
  change (∫⁻ ω, ENNReal.ofReal (F ω) ∂μ) = _ at he
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn)] at he
  have hr := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_ofReal (integral_nonneg hnn), ENNReal.toReal_ofReal (hbound _).1] at hr
  refine (integral_congr_ae (ae_of_all μ fun ω => ?_)).trans hr
  dsimp [F]
  congr 1
  ring

end Rhone.Coalescent.IntervalProcess
