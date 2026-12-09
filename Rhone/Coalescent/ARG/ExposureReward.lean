/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.FullARGTermination
public import Rhone.Coalescent.FullARGMrcaPath
public import Mathlib.MeasureTheory.Integral.Prod

/-! # The observed ARG branch exposure as a path reward -/

@[expose] public section
namespace Rhone.Coalescent.IntervalProcess

open MeasureTheory SmcSupport Finset
open scoped ENNReal

noncomputable def argPreMRCAExposureReward (ω : EventPath) (q : GenomicProbe) : ℝ≥0∞ :=
  ∑' k, preMRCAExposure (carrierCount (q.val : ℝ) (ω k).1) *
    ENNReal.ofReal ((ω (k + 1)).1.1 - (ω k).1.1)

theorem genealogyObservation_exposure_eq_reward {N : ℕ} {ω : EventPath}
    (h : ChronologicalAncestryPath N ω) (q : GenomicProbe)
    (hq : ∀ k, twoSampleTransition q (ω k, ω (k + 1)))
    (hl : ∀ k, labelMergeTransition q (ω k, ω (k + 1)))
    (K : ℕ) (hK : ∀ k, K ≤ k → (ω k).1.2.2.1 ≤ 1) :
    observedPreMRCAExposure (genealogyObservation N ω q) = argPreMRCAExposureReward ω q := by
  classical
  have hmono : Monotone (fun k => (ω k).1.1) := monotone_nat_of_le_succ fun k => (h.2 k).1
  have hz : (ω 0).1.1 = 0 := by rw [h.1]; rfl
  have hn : 0 ≤ (ω K).1.1 := hz ▸ hmono (Nat.zero_le K)
  unfold observedPreMRCAExposure argPreMRCAExposureReward
  rw [← Set.Ico_union_Ici_eq_Ici hn, lintegral_union measurableSet_Ici,
    genealogyObservation_exposure_prefix h q hq hl K]
  · have htail : (∫⁻ t in Set.Ici (ω K).1.1,
        observedPreMRCAExposureRate (genealogyObservation N ω q) t) = 0 := by
      rw [← lintegral_zero]
      apply setLIntegral_congr_fun measurableSet_Ici
      intro t ht
      apply observedPreMRCAExposureRate_eq_zero
      intro i j
      exact (genealogyObservation_le_time_of_one h K (hK K le_rfl) q i j).trans
        (ENNReal.ofReal_le_ofReal ht)
    rw [htail, add_zero, tsum_eq_sum (s := range K)]
    intro k hk
    have hkc : carrierCount (q.val : ℝ) (ω k).1 ≤ (ω k).1.2.2.1 := by
      unfold carrierCount materialCount
      exact (card_filter_le _ _).trans (by simp)
    rw [preMRCAExposure, ite_eq_right (by
      have := hkc.trans (hK k (by simpa only [mem_range, not_lt] using hk))
      omega), zero_mul]
  · exact Set.disjoint_left.mpr (fun _ ha hb => (not_lt_of_ge hb) ha.2)

theorem eventProcess_exposure_eq_reward_ae (N : ℕ) (R : ℝ) (hR : 0 ≤ R) (q : GenomicProbe) :
    ∀ᵐ ω ∂(eventProcess false R).pathLaw (initialState N, (0, .inl ())),
      observedPreMRCAExposure (genealogyObservation N ω q) = argPreMRCAExposureReward ω q := by
  filter_upwards [eventProcess_chronologicalAncestryPath N false R,
    eventProcess_twoSampleTransition R (initialState N, (0, .inl ())) q,
    eventProcess_labelMergeTransition R (initialState N, (0, .inl ())) q,
    eventProcess_liveCount_reaches_one N R hR] with ω h hq hl hterm
  obtain ⟨K,hK⟩ := hterm
  exact genealogyObservation_exposure_eq_reward h q hq hl K hK

theorem observedPreMRCAExposure_measurable (N : ℕ) :
    Measurable (observedPreMRCAExposure (N := N)) := by
  classical
  let D := Fin N → Fin N → ℝ≥0∞
  let b (z : D × ℝ) (i j : Fin N) : Bool :=
    if z.1 i j ≤ ENNReal.ofReal z.2 then true else false
  let H (x : Fin N → Fin N → Bool) : ℝ≥0∞ :=
    preMRCAExposure ((Finset.univ : Finset (Fin N)).image (fun i =>
      Finset.univ.filter (fun j => x i j = true))).card
  have hb : Measurable b := by
    refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
    exact measurable_const.ite
      (measurableSet_le
        ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_fst))
        (ENNReal.measurable_ofReal.comp measurable_snd)) measurable_const
  have hH : Measurable H := Measurable.of_discrete
  have he : (fun z : D × ℝ => observedPreMRCAExposureRate z.1 z.2) = H ∘ b := by
    funext z
    simp [observedPreMRCAExposureRate, preMRCAExposure, Function.comp_apply, H, b]
  unfold observedPreMRCAExposure
  apply Measurable.lintegral_prod_right
  change Measurable (fun z : D × ℝ => observedPreMRCAExposureRate z.1 z.2)
  rw [he]
  exact hH.comp hb

theorem fullARG_exposure_pair_law_eq_path_reward (N : ℕ) (R : ℝ) (hR : 0 ≤ R)
    (x y : GenomicProbe) :
    (fullARGGenealogyLaw N R).map
        (fun g => (observedPreMRCAExposure (g x), observedPreMRCAExposure (g y))) =
      ((eventProcess false R).pathLaw (initialState N, (0, .inl ()))).map
        (fun ω => (argPreMRCAExposureReward ω x, argPreMRCAExposureReward ω y)) := by
  have hm : Measurable
      (fun g : Genealogy N => (observedPreMRCAExposure (g x), observedPreMRCAExposure (g y))) :=
    ((observedPreMRCAExposure_measurable N).comp (measurable_pi_apply x)).prodMk
      ((observedPreMRCAExposure_measurable N).comp (measurable_pi_apply y))
  rw [fullARGGenealogyLaw, Measure.map_map hm (genealogyObservation_measurable N)]
  apply Measure.map_congr
  filter_upwards [eventProcess_exposure_eq_reward_ae N R hR x,
    eventProcess_exposure_eq_reward_ae N R hR y] with ω hx hy
  exact Prod.ext hx hy

private theorem first_agreement_time {N : ℕ} {ω : EventPath}
    (h : ChronologicalAncestryPath N ω) (q : GenomicProbe) (i j : Fin N)
    (hex : ∃ k, ancestorLabel N ω q i k = ancestorLabel N ω q j k) :
    ∃ k, ancestorLabel N ω q i k = ancestorLabel N ω q j k ∧
      genealogyObservation N ω q i j = ENNReal.ofReal (ω k).1.1 := by
  classical
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  have ht : Monotone (fun k => (ω k).1.1) := monotone_nat_of_le_succ fun k => (h.2 k).1
  unfold genealogyObservation
  apply le_antisymm
  · exact iInf_le_of_le (Nat.find hex) (by rw [ite_eq_left (Nat.find_spec hex)])
  · apply le_iInf
    intro l
    split_ifs with hl
    · exact ENNReal.ofReal_le_ofReal (ht (Nat.find_min' hex hl))
    · exact le_top

theorem fullARGGenealogyLaw_ae_ultrametric (N : ℕ) (R : ℝ) (hR : 0 ≤ R) :
    ∀ᵐ g ∂fullARGGenealogyLaw N R, ∀ q : GenomicProbe,
      (∀ i : Fin N, g q i i = 0) ∧
      (∀ i j, g q i j = g q j i) ∧
      ∀ i j k, g q i k ≤ max (g q i j) (g q j k) := by
  rw [fullARGGenealogyLaw]
  apply (ae_map_iff (genealogyObservation_measurable N).aemeasurable ?_).mpr
  · filter_upwards [eventProcess_chronologicalAncestryPath N false R,
      eventProcess_liveCount_reaches_one N R hR] with ω h hterm
    obtain ⟨K,hK⟩ := hterm
    intro q
    have ht : Monotone (fun k => (ω k).1.1) := monotone_nat_of_le_succ fun k => (h.2 k).1
    have hzero : (ω 0).1.1 = 0 := by rw [h.1]; rfl
    have hcover : CompletedCoverage (ω K).1 := fun _ a b _ _ =>
      Fin.ext (by have := a.isLt; have := b.isLt; have := hK K le_rfl; omega)
    have hmerge (i j : Fin N) : ∃ k, ancestorLabel N ω q i k = ancestorLabel N ω q j k :=
      ⟨K, h.completed_of_coverage K hcover q i j⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i
      apply le_antisymm _ zero_le
      unfold genealogyObservation
      exact iInf_le_of_le 0 (by simp [hzero])
    · intro i j
      unfold genealogyObservation
      apply iInf_congr
      intro k
      by_cases he : ancestorLabel N ω q i k = ancestorLabel N ω q j k
      · simp [he]
      · simp [he, Ne.symm he]
    · intro i j l
      obtain ⟨k,hk,hek⟩ := first_agreement_time h q i j (hmerge i j)
      obtain ⟨m,hm,hem⟩ := first_agreement_time h q j l (hmerge j l)
      have he := (ancestorLabel_equal_later N ω q i j k (max k m) (le_max_left ..) hk).trans
        (ancestorLabel_equal_later N ω q j l m (max k m) (le_max_right ..) hm)
      rw [hek,hem]
      have hh : genealogyObservation N ω q i l ≤ ENNReal.ofReal (ω (max k m)).1.1 :=
        iInf_le_of_le (max k m) (ite_eq_left he).le
      rcases le_total k m with hkm | hmk
      · exact (by rwa [max_eq_right hkm] at hh : genealogyObservation N ω q i l ≤
          ENNReal.ofReal (ω m).1.1).trans (le_max_right ..)
      · exact (by rwa [max_eq_left hmk] at hh : genealogyObservation N ω q i l ≤
          ENNReal.ofReal (ω k).1.1).trans (le_max_left ..)
  · have hm (q : GenomicProbe) (i j : Fin N) : Measurable (fun g : Genealogy N => g q i j) :=
      (measurable_pi_apply j).comp ((measurable_pi_apply i).comp (measurable_pi_apply q))
    simp only [Set.ofPred_forall, Set.ofPred_and]
    apply MeasurableSet.iInter
    intro q
    refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
    · exact MeasurableSet.iInter fun i => measurableSet_eq_fun (hm q i i) measurable_const
    · exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
        measurableSet_eq_fun (hm q i j) (hm q j i)
    · exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
        MeasurableSet.iInter fun k => measurableSet_le (hm q i k) ((hm q i j).max (hm q j k))

end Rhone.Coalescent.IntervalProcess
