/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.TypedSampling.PairTableParityExposure
public import Rhone.Coalescent.ARG.ExposureReward
public import Rhone.Coalescent.ARG.BiallelicQuartet

/-! # Parity exposure transported along the full ARG event path -/

@[expose] public section

namespace Rhone.Coalescent.IntervalProcess

open Finset MeasureTheory SmcPrime SmcSupport
open scoped ENNReal

noncomputable def oddCarriedIds {N : ℕ} (S : Finset (Fin N)) (lab : Fin N → ℕ) : Finset ℕ :=
  (S.image lab).filter (fun a => ¬ Even (S.filter (fun i => lab i = a)).card)

open FiniteLaminarParity in
theorem oddCarriedIds_succ {N : ℕ} (ω : EventPath) (q : GenomicProbe)
    (S : Finset (Fin N)) (k : ℕ) :
    oddCarriedIds S (fun i => ancestorLabel N ω q i (k + 1)) =
      oddFiberValues (oddCarriedIds S (fun i => ancestorLabel N ω q i k))
        (ancestorStep (ω k).1 (ω (k + 1)).2.2 q) := by
  have he (s : Finset (Fin N)) (f : Fin N → ℕ) : oddCarriedIds s f = oddFiberValues s f := by
    simp only [oddCarriedIds, oddFiberValues, Nat.not_even_iff_odd]
  rw [he, he]
  exact oddFiberValues_comp S (fun i => ancestorLabel N ω q i k) _

noncomputable def argParityExposureReward {N : ℕ}
    (ω : EventPath) (q : GenomicProbe) (S : Finset (Fin N)) : ℝ≥0∞ :=
  ∑' k, ((oddCarriedIds S (fun i => ancestorLabel N ω q i k)).card : ℝ≥0∞) *
    ENNReal.ofReal ((ω (k + 1)).1.1 - (ω k).1.1)

theorem genealogyObservation_parityRate_at_epoch {N : ℕ} {ω : EventPath}
    (h : ChronologicalAncestryPath N ω) (q : GenomicProbe) (S : Finset (Fin N))
    (k : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (hlo : (ω k).1.1 ≤ t) (hhi : t < (ω (k + 1)).1.1) :
    tableParityRate (genealogyObservation N ω q) S t =
      ((oddCarriedIds S (fun i => ancestorLabel N ω q i k)).card : ℝ≥0∞) := by
  classical
  let lab (i : Fin N) := ancestorLabel N ω q i k
  let C (a : ℕ) := (univ : Finset (Fin N)).filter (fun j => lab j = a)
  have ht : Monotone (fun k => (ω k).1.1) := monotone_nat_of_le_succ fun k => (h.2 k).1
  have he (i : Fin N) : univ.filter
      (fun j => genealogyObservation N ω q i j ≤ ENNReal.ofReal t) = C (lab i) := by
    ext j
    simp only [C, mem_filter, mem_univ, true_and]
    exact (genealogyObservation_le_iff_labels_at_epoch N ω ht q i j k ht0 hlo hhi).trans eq_comm
  have hsc (a : ℕ) : S ∩ C a = S.filter (fun i => lab i = a) := by ext i; simp [C]
  have hset : (tableThresholdBlocks (genealogyObservation N ω q) t).filter
      (fun c => ¬ Even (S ∩ c).card) = (oddCarriedIds S lab).image C := by
    unfold tableThresholdBlocks oddCarriedIds
    simp_rw [he]
    ext B
    simp only [mem_filter, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨⟨i, rfl⟩, hp⟩
      rw [hsc] at hp
      have hnon : (S.filter (fun j => lab j = lab i)).Nonempty := by
        by_contra hn
        exact hp (by rw [not_nonempty_iff_eq_empty.mp hn]; simp)
      obtain ⟨j,hj⟩ := hnon
      exact ⟨lab i, ⟨⟨j, (mem_filter.mp hj).1, (mem_filter.mp hj).2⟩, hp⟩, rfl⟩
    · rintro ⟨a, ⟨⟨i, _, rfl⟩, hp⟩, rfl⟩
      exact ⟨⟨i,rfl⟩, by rwa [hsc]⟩
  have hinj : Set.InjOn C (↑(oddCarriedIds S lab) : Set ℕ) := by
    intro a ha b _ hab
    obtain ⟨i,_,hi⟩ := mem_image.mp (mem_filter.mp ha).1
    have hic : i ∈ C a := mem_filter.mpr ⟨mem_univ _, hi⟩
    rw [hab] at hic
    exact hi.symm.trans (mem_filter.mp hic).2
  rw [tableParityRate, hset, card_image_of_injOn hinj]

theorem genealogyObservation_parityExposure_prefix {N : ℕ} {ω : EventPath}
    (h : ChronologicalAncestryPath N ω) (q : GenomicProbe) (S : Finset (Fin N)) (K : ℕ) :
    (∫⁻ t in Set.Ico 0 (ω K).1.1, tableParityRate (genealogyObservation N ω q) S t) =
      ∑ k ∈ range K, ((oddCarriedIds S (fun i => ancestorLabel N ω q i k)).card : ℝ≥0∞) *
        ENNReal.ofReal ((ω (k + 1)).1.1 - (ω k).1.1) := by
  have hmono : Monotone (fun k => (ω k).1.1) := monotone_nat_of_le_succ fun k => (h.2 k).1
  have hz : (ω 0).1.1 = 0 := by rw [h.1]; rfl
  have hn (k : ℕ) : 0 ≤ (ω k).1.1 := hz ▸ hmono (Nat.zero_le k)
  induction K with
  | zero => simp [hz]
  | succ K ih =>
    have hle := hmono (Nat.le_succ K)
    rw [← Set.Ico_union_Ico_eq_Ico (hn K) hle, lintegral_union measurableSet_Ico, ih,
      sum_range_succ]
    · congr 1
      have he : (∫⁻ t in Set.Ico (ω K).1.1 (ω (K + 1)).1.1,
          tableParityRate (genealogyObservation N ω q) S t) =
          ∫⁻ _ in Set.Ico (ω K).1.1 (ω (K + 1)).1.1,
            ((oddCarriedIds S (fun i => ancestorLabel N ω q i K)).card : ℝ≥0∞) := by
        apply setLIntegral_congr_fun measurableSet_Ico
        intro t ht
        exact genealogyObservation_parityRate_at_epoch h q S K ((hn K).trans ht.1) ht.1 ht.2
      rw [he, lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
        Real.volume_Ico]
    · exact Set.disjoint_left.mpr (fun _ ha hb => (not_lt_of_ge hb.1) ha.2)

theorem genealogyObservation_parityExposure_eq_reward {N : ℕ} {ω : EventPath}
    (h : ChronologicalAncestryPath N ω) (q : GenomicProbe) (S : Finset (Fin N)) (hS : Even S.card)
    (K : ℕ) (hK : ∀ k, K ≤ k → (ω k).1.2.2.1 ≤ 1) :
    tableParityExposure (genealogyObservation N ω q) S = argParityExposureReward ω q S := by
  classical
  have hmono : Monotone (fun k => (ω k).1.1) := monotone_nat_of_le_succ fun k => (h.2 k).1
  have hz : (ω 0).1.1 = 0 := by rw [h.1]; rfl
  have hn : 0 ≤ (ω K).1.1 := hz ▸ hmono (Nat.zero_le K)
  unfold tableParityExposure argParityExposureReward
  rw [← Set.Ico_union_Ici_eq_Ici hn, lintegral_union measurableSet_Ici,
    genealogyObservation_parityExposure_prefix h q S K]
  · have htail : (∫⁻ t in Set.Ici (ω K).1.1, tableParityRate (genealogyObservation N ω q) S t) =
        0 := by
      rw [← lintegral_zero]
      apply setLIntegral_congr_fun measurableSet_Ici
      intro t ht
      have hb (i : Fin N) : univ.filter (fun j => genealogyObservation N ω q i j ≤
          ENNReal.ofReal t) = univ := Finset.filter_true_of_mem fun j _ =>
        (genealogyObservation_le_time_of_one h K (hK K le_rfl) q i j).trans
          (ENNReal.ofReal_le_ofReal ht)
      unfold tableParityRate tableThresholdBlocks
      simp_rw [hb]
      have he : ((univ : Finset (Fin N)).image (fun _ => (univ : Finset (Fin N)))).filter
          (fun c => ¬ Even (S ∩ c).card) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro c hc
        obtain ⟨i,_,rfl⟩ := mem_image.mp hc
        simpa using hS
      rw [he]
      simp
    rw [htail, add_zero, tsum_eq_sum (s := range K)]
    intro k hk
    have hk' : K ≤ k := by simpa only [mem_range, not_lt] using hk
    have hcov : CompletedCoverage (ω k).1 := fun _ i j _ _ =>
      Fin.ext (by have := i.isLt; have := j.isLt; have := hK k hk'; omega)
    have heq : ∀ i j, ancestorLabel N ω q i k = ancestorLabel N ω q j k :=
      h.completed_of_coverage k hcov q
    have he : oddCarriedIds S (fun i => ancestorLabel N ω q i k) = ∅ := by
      unfold oddCarriedIds
      apply Finset.filter_eq_empty_iff.mpr
      intro a ha
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      have hF : (S.filter fun j => ancestorLabel N ω q j k = ancestorLabel N ω q i k) = S :=
        filter_true_of_mem fun j _ => heq j i
      simpa only [hF, not_not] using hS
    simp [he]
  · exact Set.disjoint_left.mpr (fun _ ha hb => (not_lt_of_ge hb) ha.2)

theorem eventProcess_parityExposure_eq_reward_ae (N : ℕ) (R : ℝ) (hR : 0 ≤ R)
    (q : GenomicProbe) (S : Finset (Fin N)) (hS : Even S.card) :
    ∀ᵐ ω ∂(eventProcess false R).pathLaw (initialState N, (0, .inl ())),
      tableParityExposure (genealogyObservation N ω q) S = argParityExposureReward ω q S := by
  filter_upwards [eventProcess_chronologicalAncestryPath N false R,
    eventProcess_liveCount_reaches_one N R hR] with ω h hterm
  obtain ⟨K,hK⟩ := hterm
  exact genealogyObservation_parityExposure_eq_reward h q S hS K hK

end Rhone.Coalescent.IntervalProcess

namespace Rhone.Coalescent.BiallelicObservation

open Finset MeasureTheory ProbabilityTheory IntervalProcess SmcPrime
open scoped ENNReal NNReal

theorem pairTable_integral_sign_product {N : ℕ} (a : ℝ≥0) (d : PairMRCATable N)
    (S : Finset (Fin N)) (hfin : ∀ i j, d i j ≠ ⊤)
    (hs : ∀ i j, d i j = d j i) (hu : ∀ i j k, d i k ≤ max (d i j) (d j k))
    (hdiag : ∀ i, d i i = 0) :
    (∫ w, ∏ i ∈ S, alleleSign (w i)
      ∂pairTablePIMMutationKernel (PMF.uniformOfFintype (Fin 2)) a d) =
      if Even S.card then Real.exp (-((a : ℝ) / 2) * (tableParityExposure d S).toReal) else 0 := by
  rw [pairTablePIMMutationKernel, Kernel.comap_apply,
    treePIMMutationKernel_integral_parity_length _ _ _ _ S uniformBiallelic_sign_power
      (canonicalMRCATree_positiveCarriers_laminar d hfin)]
  by_cases hS : Even S.card
  · rw [ite_eq_left hS, ite_eq_left hS, tableParityExposure_eq_canonical_length d S hS
      hfin hs hu hdiag, ENNReal.toReal_ofReal]
    unfold treeParityLength
    apply Finset.sum_nonneg
    intro b _
    unfold branchLength
    split_ifs <;> positivity
  · simp [hS]

theorem fullARG_integral_sign_product_pair_eq_path_rewards {N : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (x y : GenomicProbe) (a b : ℝ≥0)
    (S T : Finset (Fin N)) (hS : Even S.card) (hT : Even T.card) :
    (∫ w, (∏ i ∈ S, alleleSign (w.1 i)) * (∏ j ∈ T, alleleSign (w.2 j))
      ∂(fullARGGenealogyLaw N R).bind (twoProbePIMObservationKernel x y
        (PMF.uniformOfFintype (Fin 2)) (PMF.uniformOfFintype (Fin 2)) a b)) =
      ∫ ω, Real.exp (-((a : ℝ) / 2) * (argParityExposureReward ω x S).toReal -
          ((b : ℝ) / 2) * (argParityExposureReward ω y T).toReal)
        ∂(eventProcess false R).pathLaw (initialState N, (0, .inl ())) := by
  let π := PMF.uniformOfFintype (Fin 2)
  let KA := probePIMObservationKernel (N := N) x π a
  let KB := probePIMObservationKernel (N := N) y π b
  let K := twoProbePIMObservationKernel (N := N) x y π π a b
  let := probePIMObservationKernel_isMarkov (N := N) x π a
  let := probePIMObservationKernel_isMarkov (N := N) y π b
  let := twoProbePIMObservationKernel_isMarkov (N := N) x y π π a b
  let μ := fullARGGenealogyLaw N R
  let ν : Kernel Unit (Genealogy N) := Kernel.const Unit μ
  let f (w : Fin N → Fin 2) : ℝ := ∏ i ∈ S, alleleSign (w i)
  let g (w : Fin N → Fin 2) : ℝ := ∏ j ∈ T, alleleSign (w j)
  let F (t : Genealogy N) : ℝ :=
    Real.exp (-((a : ℝ) / 2) * (tableParityExposure (t x) S).toReal -
      ((b : ℝ) / 2) * (tableParityExposure (t y) T).toReal)
  have hi : Integrable (fun w => f w.1 * g w.2) ((K ∘ₖ ν) ()) := Integrable.of_finite
  change (∫ w, f w.1 * g w.2 ∂((K ∘ₖ ν) ())) = _
  rw [Kernel.integral_comp hi]
  have he : ∀ᵐ t ∂μ, (∫ w, f w.1 * g w.2 ∂K t) = F t := by
    filter_upwards [fullARGGenealogyLaw_ae_finite N R hR,
      fullARGGenealogyLaw_ae_ultrametric N R hR] with t hf hu
    change (∫ w, f w.1 * g w.2 ∂(KA.prod KB) t) = _
    rw [Kernel.prod_apply, integral_prod_mul f g]
    change (∫ w, (∏ i ∈ S, alleleSign (w i)) ∂pairTablePIMMutationKernel π a (t x)) *
      (∫ w, (∏ j ∈ T, alleleSign (w j)) ∂pairTablePIMMutationKernel π b (t y)) = _
    rw [pairTable_integral_sign_product a (t x) S (fun i j => (hf x i j).ne)
      (hu x).2.1 (hu x).2.2 (hu x).1, pairTable_integral_sign_product b (t y) T
      (fun i j => (hf y i j).ne) (hu y).2.1 (hu y).2.2 (hu y).1, ite_eq_left hS,
      ite_eq_left hT, ← Real.exp_add]
    simp [F, sub_eq_add_neg, neg_mul]
  change (∫ t, (∫ w, f w.1 * g w.2 ∂K t) ∂μ) = _
  rw [integral_congr_ae he]
  have hF : Measurable F := by
    have hX : Measurable (fun t : Genealogy N => (tableParityExposure (t x) S).toReal) :=
      ENNReal.measurable_toReal.comp ((tableParityExposure_measurable S).comp
        (measurable_pi_apply x))
    have hY : Measurable (fun t : Genealogy N => (tableParityExposure (t y) T).toReal) :=
      ENNReal.measurable_toReal.comp ((tableParityExposure_measurable T).comp
        (measurable_pi_apply y))
    exact Real.measurable_exp.comp ((hX.const_mul _).sub (hY.const_mul _))
  change (∫ t, F t ∂(fullARGGenealogyLaw N R)) = _
  rw [fullARGGenealogyLaw, integral_map (genealogyObservation_measurable N).aemeasurable
    hF.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [eventProcess_parityExposure_eq_reward_ae N R hR x S hS,
    eventProcess_parityExposure_eq_reward_ae N R hR y T hT] with ω hx hy
  change Real.exp (-((a : ℝ) / 2) * (tableParityExposure (genealogyObservation N ω x) S).toReal -
    ((b : ℝ) / 2) * (tableParityExposure (genealogyObservation N ω y) T).toReal) = _
  rw [hx, hy]

end Rhone.Coalescent.BiallelicObservation
