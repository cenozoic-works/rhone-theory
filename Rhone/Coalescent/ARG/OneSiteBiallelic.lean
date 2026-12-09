/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.ARG.ParityRate
public import Rhone.Coalescent.ARG.ParityExposure

/-! # Exact one-site sign moments under the full physical ARG -/

@[expose] public section

namespace Rhone.Coalescent.IntervalProcess

open Finset MeasureTheory ProbabilityTheory SmcPrime SmcSupport FiniteLaminarParity Filter Topology
open scoped ENNReal

private noncomputable def ids {N : ℕ} (ω : EventPath) (q : GenomicProbe) (k : ℕ) : Fin N → ℕ :=
  fun i => ancestorLabel N ω q i k

private theorem ids_measurable_piLE {N : ℕ} (q : GenomicProbe) (k n : ℕ) (hkn : k ≤ n) :
    Measurable[Filtration.piLE (X := fun _ : ℕ => AugmentedState) n]
      (fun ω => ids (N := N) ω q k) := by
  let _ : MeasurableSpace EventPath := Filtration.piLE (X := fun _ : ℕ => AugmentedState) n
  exact measurable_pi_iff.mpr fun i => ancestorLabel_measurable_piLE N q i k n hkn

private noncomputable def parityPrefix {N : ℕ} (ω : EventPath) (q : GenomicProbe)
    (S : Finset (Fin N)) (n : ℕ) : ℝ :=
  ∑ k ∈ range n, (oddFiberValues S (ids ω q k)).card * ((ω (k+1)).1.1 - (ω k).1.1)

private theorem parityPrefix_measurable_piLE {N : ℕ} (q : GenomicProbe)
    (S : Finset (Fin N)) (n : ℕ) :
    Measurable[Filtration.piLE (X := fun _ : ℕ => AugmentedState) n]
      (fun ω => parityPrefix ω q S n) := by
  have ht (k : ℕ) (hkn : k ≤ n) :
      Measurable[Filtration.piLE (X := fun _ : ℕ => AugmentedState) n]
        (fun ω : EventPath => (ω k).1.1) :=
    ((Rhone.MarkovChain.DiscreteProcess.measurable_eval_piLE k).mono
      ((Filtration.piLE (X := fun _ : ℕ => AugmentedState)).mono hkn) le_rfl).fst.fst
  unfold parityPrefix
  apply Finset.measurable_sum
  intro k hk
  have hkn : k < n := mem_range.mp hk
  exact ((measurable_of_countable (fun f : Fin N → ℕ =>
    ((oddFiberValues S f).card : ℝ))).comp (ids_measurable_piLE q k n hkn.le)).mul
      ((ht (k+1) (by omega)).sub (ht k hkn.le))

private noncomputable def parityValue {N : ℕ} (a : ℝ) (q : GenomicProbe)
    (S : Finset (Fin N)) (ω : EventPath) (n : ℕ) : ℝ≥0∞ :=
  pairDiscount (a/2) 0 (parityPrefix ω q S n) *
    ENNReal.ofReal (oddCarrierPotential a (oddFiberValues S (ids ω q n)).card)

private theorem parityValue_measurable {N : ℕ} (a : ℝ) (q : GenomicProbe)
    (S : Finset (Fin N)) (n : ℕ) : Measurable (fun ω => parityValue a q S ω n) := by
  have hP := (parityPrefix_measurable_piLE q S n).mono
    ((Filtration.piLE (X := fun _ : ℕ => AugmentedState)).le n) le_rfl
  have hf := (ids_measurable_piLE (N := N) q n n le_rfl).mono
    ((Filtration.piLE (X := fun _ : ℕ => AugmentedState)).le n) le_rfl
  exact (pairDiscount_measurable.comp (measurable_const.prodMk (measurable_const.prodMk hP))).mul
    ((measurable_of_countable (fun f : Fin N → ℕ =>
      ENNReal.ofReal (oddCarrierPotential a (oddFiberValues S f).card))).comp hf)

private theorem parityValue_succ {N : ℕ} (a : ℝ) (q : GenomicProbe)
    (S : Finset (Fin N)) (ω : EventPath) (n : ℕ) :
    parityValue a q S ω (n+1) =
      pairDiscount (a/2) 0 (parityPrefix ω q S n) *
        (pairDiscount (a * (oddFiberValues S (ids ω q n)).card / 2)
          (ω n).1.1 (ω (n+1)).1.1 *
          ENNReal.ofReal (oddCarrierPotential a (oddFiberValues S (ids ω q (n+1))).card)) := by
  unfold parityValue
  rw [← mul_assoc]
  congr 1
  unfold pairDiscount
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  unfold parityPrefix
  rw [sum_range_succ]
  congr 2
  ring

private theorem parityValue_lintegral_succ {N : ℕ} (a : ℝ) (ha : 0 ≤ a)
    (R : ℝ) (q : GenomicProbe) (S : Finset (Fin N)) (hS : Even S.card) (n : ℕ) :
    ∫⁻ ω, parityValue a q S ω (n+1) ∂(eventProcess false R).pathLaw (initialState N,(0,.inl ())) =
      ∫⁻ ω, parityValue a q S ω n
        ∂(eventProcess false R).pathLaw (initialState N,(0,.inl ())) := by
  let D := AugmentedState × (Fin N → ℕ) × ℝ
  let H : EventPath → D := fun ω => (ω n, ids ω q n, parityPrefix ω q S n)
  have hH : Measurable[Filtration.piLE (X := fun _ : ℕ => AugmentedState) n] H :=
    (Rhone.MarkovChain.DiscreteProcess.measurable_eval_piLE n).prodMk
      ((ids_measurable_piLE q n n le_rfl).prodMk (parityPrefix_measurable_piLE q S n))
  let F : D × AugmentedState → ℝ≥0∞ := fun p =>
    pairDiscount (a/2) 0 p.1.2.2 *
      (pairDiscount (a * (oddFiberValues S p.1.2.1).card / 2) p.1.1.1.1 p.2.1.1 *
        ENNReal.ofReal (oddCarrierPotential a (oddFiberValues S
          (fun i => ancestorStep p.1.1.1 p.2.2.2 q (p.1.2.1 i))).card))
  have hF : Measurable F := by
    have hP : Measurable (fun p : D × AugmentedState => p.1.2.2) := measurable_fst.snd.snd
    have hM : Measurable (fun p : D × AugmentedState =>
        a * ((oddFiberValues S p.1.2.1).card : ℝ) / 2) :=
      (measurable_of_countable (fun f : Fin N → ℕ =>
        a * ((oddFiberValues S f).card : ℝ) / 2)).comp measurable_fst.snd.fst
    have hU : Measurable (fun p : D × AugmentedState =>
        fun i : Fin N => ancestorStep p.1.1.1 p.2.2.2 q (p.1.2.1 i)) :=
      measurable_pi_iff.mpr fun i => (ancestorStep_measurable q).comp
        (measurable_fst.fst.fst.prodMk (measurable_snd.snd.snd.prodMk
          ((measurable_pi_apply i).comp measurable_fst.snd.fst)))
    exact (pairDiscount_measurable.comp (measurable_const.prodMk (measurable_const.prodMk hP))).mul
      ((pairDiscount_measurable.comp
        (hM.prodMk (measurable_fst.fst.fst.fst.prodMk measurable_snd.fst.fst))).mul
      ((measurable_of_countable (fun f : Fin N → ℕ =>
        ENNReal.ofReal (oddCarrierPotential a (oddFiberValues S f).card))).comp hU))
  have he (ω : EventPath) : parityValue a q S ω (n+1) = F (H ω,ω (n+1)) :=
    parityValue_succ a q S ω n
  rw [lintegral_congr he]
  rw [Rhone.MarkovChain.IntervalProcess.pathLaw_lintegral_adapted_step _ _ n hH
    measurable_fst (fun _ => rfl) hF]
  apply lintegral_congr_ae
  filter_upwards [eventProcess_chronologicalAncestryPath N false R] with ω hω
  let T := oddFiberValues S (ids ω q n)
  have hT : ∀ b ∈ T, ancestorCarried (ω n).1 (q.val : ℝ) b := by
    intro b hb
    obtain ⟨i,_,hi⟩ := mem_image.mp (mem_filter.mp hb).1
    exact hi ▸ hω.ancestorCarried q i n
  have hE : Even T.card := by
    simp only [← Nat.not_odd_iff_even]
    exact fun ho => (Nat.not_odd_iff_even.mpr hS)
      ((oddFiberValues_card_odd_iff S (ids ω q n)).mp ho)
  change (∫⁻ w, pairDiscount (a/2) 0 (parityPrefix ω q S n) *
      (pairDiscount (a * T.card / 2) (ω n).1.1 w.1.1 *
        ENNReal.ofReal (oddCarrierPotential a (oddFiberValues S
          (fun i => ancestorStep (ω n).1 w.2.2 q (ids ω q n i))).card))
      ∂eventKernel false R (ω n)) = _
  have hstep (w : AugmentedState) : oddFiberValues S
      (fun i => ancestorStep (ω n).1 w.2.2 q (ids ω q n i)) =
      oddFiberValues T (ancestorStep (ω n).1 w.2.2 q) :=
    oddFiberValues_comp S (ids ω q n) (ancestorStep (ω n).1 w.2.2 q)
  simp_rw [hstep]
  rw [lintegral_const_mul' _ _ (by unfold pairDiscount; exact ENNReal.ofReal_ne_top),
    eventKernel_oddCarrier_discount R ha q (ω n) (hω.valid n) T hT hE]
  rfl

private theorem oddFiberValues_empty_of_complete {N : ℕ} {ω : EventPath}
    (h : ChronologicalAncestryPath N ω) (q : GenomicProbe) (S : Finset (Fin N))
    (hS : Even S.card) (k : ℕ) (hk : (ω k).1.2.2.1 ≤ 1) :
    oddFiberValues S (ids ω q k) = ∅ := by
  have hcov : CompletedCoverage (ω k).1 := fun _ i j _ _ =>
    Fin.ext (by have := i.isLt; have := j.isLt; omega)
  have heq : ∀ i j, ids ω q k i = ids ω q k j := h.completed_of_coverage k hcov q
  unfold oddFiberValues
  apply filter_eq_empty_iff.mpr
  intro b hb
  obtain ⟨i,_,rfl⟩ := mem_image.mp hb
  have hF : (S.filter fun j => ids ω q k j = ids ω q k i) = S :=
    filter_true_of_mem fun j _ => heq j i
  rw [hF]
  exact Nat.not_odd_iff_even.mpr hS

private theorem parityPrefix_eq_exposure_toReal {N : ℕ} {ω : EventPath}
    (h : ChronologicalAncestryPath N ω) (q : GenomicProbe) (S : Finset (Fin N))
    (hS : Even S.card) (n : ℕ) (hn : ∀ k ≥ n, (ω k).1.2.2.1 ≤ 1) :
    parityPrefix ω q S n = (argParityExposureReward ω q S).toReal := by
  have ht (k : ℕ) : 0 ≤ (ω (k+1)).1.1 - (ω k).1.1 :=
    sub_nonneg.mpr (h.time_monotone (Nat.le_succ k))
  have hI (k : ℕ) : oddCarriedIds S (fun i => ancestorLabel N ω q i k) =
      oddFiberValues S (ids ω q k) := by
    simp only [oddCarriedIds, oddFiberValues, Nat.not_even_iff_odd]
    rfl
  unfold argParityExposureReward parityPrefix
  simp_rw [hI]
  rw [tsum_eq_sum (s := range n)]
  · rw [ENNReal.toReal_sum]
    · apply sum_congr rfl
      intro k _
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (ht k)]
    · intro k _
      exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
  · intro k hk
    have hk' : n ≤ k := by simpa only [mem_range, not_lt] using hk
    rw [oddFiberValues_empty_of_complete h q S hS k (hn k hk'), card_empty, Nat.cast_zero, zero_mul]

theorem eventProcess_oddExposure_laplace {N : ℕ} (R : ℝ) (hR : 0 ≤ R) (a : ℝ) (ha : 0 ≤ a)
    (q : GenomicProbe) (S : Finset (Fin N)) (hS : Even S.card) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (-(a / 2 * (argParityExposureReward ω q S).toReal)))
      ∂(eventProcess false R).pathLaw (initialState N,(0,.inl ()))) =
      ENNReal.ofReal (oddCarrierPotential a S.card) := by
  let μ := (eventProcess false R).pathLaw (initialState N,(0,.inl ()))
  let p := ENNReal.ofReal (oddCarrierPotential a S.card)
  have hinit (ω : EventPath) : (oddFiberValues S (ids ω q 0)).card = S.card := by
    have hi : Set.InjOn (ids ω q 0) (S : Set (Fin N)) := fun _ _ _ _ h => Fin.ext h
    rw [oddFiberValues_of_injective S _ hi, card_image_of_injOn hi]
  have hval (n : ℕ) : ∫⁻ ω, parityValue a q S ω n ∂μ = p := by
    induction n with
    | zero =>
      have he (ω : EventPath) : parityValue a q S ω 0 = p := by
        simp [parityValue, parityPrefix, pairDiscount, hinit, p]
      simp only [he, lintegral_const, measure_univ, mul_one]
    | succ n ih => exact (parityValue_lintegral_succ a ha R q S hS n).trans ih
  have hb (n : ℕ) : ∀ᵐ ω ∂μ, parityValue a q S ω n ≤ (fun _ => (1 : ℝ≥0∞)) ω := by
    filter_upwards [eventProcess_chronologicalAncestryPath N false R] with ω hω
    have hp : 0 ≤ parityPrefix ω q S n := Finset.sum_nonneg fun k _ =>
      mul_nonneg (by positivity) (sub_nonneg.mpr (hω.time_monotone (Nat.le_succ k)))
    apply mul_le_one'
    · have hc : 0 ≤ (a / 2) * parityPrefix ω q S n := mul_nonneg (by positivity) hp
      exact ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (by simpa only [sub_zero] using hc)))
    · exact ENNReal.ofReal_le_one.mpr (oddCarrierPotential_mem ha _).2
  let F (ω : EventPath) := ENNReal.ofReal
    (Real.exp (-(a / 2 * (argParityExposureReward ω q S).toReal)))
  have hlim : ∀ᵐ ω ∂μ, Tendsto (parityValue a q S ω) atTop (𝓝 (F ω)) := by
    filter_upwards [eventProcess_chronologicalAncestryPath N false R,
      eventProcess_liveCount_reaches_one N R hR] with ω hω hterm
    obtain ⟨K,hK⟩ := hterm
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop K] with n hn
    rw [parityValue, parityPrefix_eq_exposure_toReal hω q S hS n (fun k hk => hK k (hn.trans hk)),
      oddFiberValues_empty_of_complete hω q S hS n (hK n hn)]
    simp [oddCarrierPotential, pairDiscount, F]
  have hT := tendsto_lintegral_of_dominated_convergence (fun _ => (1 : ℝ≥0∞))
    (fun n => parityValue_measurable a q S n) hb (by simp) hlim
  apply tendsto_nhds_unique hT
  simp_rw [hval]
  exact tendsto_const_nhds

end Rhone.Coalescent.IntervalProcess

namespace Rhone.Coalescent.BiallelicObservation

open Finset MeasureTheory ProbabilityTheory IntervalProcess SmcPrime
open scoped ENNReal NNReal

theorem fullARG_sign_product_moment {N : ℕ} (R : ℝ) (hR : 0 ≤ R) (q : GenomicProbe)
    (a : ℝ≥0) (S : Finset (Fin N)) :
    (∫ w, subsetSign S w ∂(fullARGGenealogyLaw N R).bind
      (probePIMObservationKernel q (PMF.uniformOfFintype (Fin 2)) a)) =
      if Even S.card then oddCarrierPotential (a : ℝ) S.card else 0 := by
  let π := PMF.uniformOfFintype (Fin 2)
  let K := probePIMObservationKernel (N := N) q π a
  let := probePIMObservationKernel_isMarkov (N := N) q π a
  let μ := fullARGGenealogyLaw N R
  let ν : Kernel Unit (Genealogy N) := Kernel.const Unit μ
  let f (w : Fin N → Fin 2) := subsetSign S w
  have hi : Integrable f ((K ∘ₖ ν) ()) := Integrable.of_finite
  change (∫ w, f w ∂((K ∘ₖ ν) ())) = _
  rw [Kernel.integral_comp hi]
  let F (t : Genealogy N) : ℝ :=
    Real.exp (-((a : ℝ) / 2) * (tableParityExposure (t q) S).toReal)
  have hc : ∀ᵐ t ∂μ, (∫ w, f w ∂K t) = if Even S.card then F t else 0 := by
    filter_upwards [fullARGGenealogyLaw_ae_finite N R hR,
      fullARGGenealogyLaw_ae_ultrametric N R hR] with t hf hu
    exact pairTable_integral_sign_product a (t q) S (fun i j => (hf q i j).ne)
      (hu q).2.1 (hu q).2.2 (hu q).1
  change (∫ t, (∫ w, f w ∂K t) ∂μ) = _
  rw [integral_congr_ae hc]
  by_cases hS : Even S.card
  · simp only [hS, ite_true]
    have hF : Measurable F :=
      Real.measurable_exp.comp ((ENNReal.measurable_toReal.comp
        ((tableParityExposure_measurable S).comp
          (measurable_pi_apply q : Measurable fun t : Genealogy N => t q))).const_mul _)
    change (∫ t, F t ∂fullARGGenealogyLaw N R) = _
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun t => (Real.exp_pos _).le)
      hF.aestronglyMeasurable, fullARGGenealogyLaw]
    have hFM : Measurable (fun t => ENNReal.ofReal (F t)) := ENNReal.measurable_ofReal.comp hF
    rw [lintegral_map hFM (genealogyObservation_measurable N)]
    have he : ∀ᵐ ω ∂(eventProcess false R).pathLaw (initialState N,(0,.inl ())),
        ENNReal.ofReal (F (genealogyObservation N ω)) =
          ENNReal.ofReal (Real.exp (-((a : ℝ) / 2 * (argParityExposureReward ω q S).toReal))) := by
      filter_upwards [eventProcess_parityExposure_eq_reward_ae N R hR q S hS] with ω h
      dsimp [F]
      rw [h, neg_mul]
    rw [lintegral_congr_ae he, eventProcess_oddExposure_laplace R hR (a : ℝ) a.coe_nonneg q S hS,
      ENNReal.toReal_ofReal (oddCarrierPotential_mem a.coe_nonneg _).1]
  · simp [hS]

theorem fullARG_sign_product_four_moment {N : ℕ} (R : ℝ) (hR : 0 ≤ R) (q : GenomicProbe)
    (a : ℝ≥0) (S : Finset (Fin N)) (hS : S.card = 4) :
    (∫ w, subsetSign S w ∂(fullARGGenealogyLaw N R).bind
      (probePIMObservationKernel q (PMF.uniformOfFintype (Fin 2)) a)) =
      3 / ((1 + (a : ℝ)) * (3 + (a : ℝ))) := by
  rw [fullARG_sign_product_moment R hR q a S, hS]
  norm_num [oddCarrierPotential, Finset.prod_range_succ]

end Rhone.Coalescent.BiallelicObservation
