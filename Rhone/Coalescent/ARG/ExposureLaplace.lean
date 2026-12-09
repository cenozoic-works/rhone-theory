/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.ARG.ExposureReward
public import Rhone.Coalescent.ARG.TwoLocusArgExposureTransport

/-! # The joint branch-exposure Laplace transform of the unrestricted ARG -/

@[expose] public section
namespace Rhone.Coalescent.IntervalCounts

open Finset MeasureTheory IntervalProcess SmcSupport
open scoped ENNReal

private theorem branchExposureRate_eq_toReal (θ : ℝ) (m : ℕ) :
    marginalContrastCost θ m = θ / 2 * (preMRCAExposure m).toReal := by
  unfold marginalContrastCost preMRCAExposure
  split_ifs
  · simp
    ring
  · simp

private theorem exposureReward_toReal_eq_sum {N : ℕ} {ω : EventPath}
    (h : ChronologicalAncestryPath N ω) (q : GenomicProbe) (K : ℕ)
    (hK : ∀ k, K ≤ k → (ω k).1.2.2.1 ≤ 1) :
    (argPreMRCAExposureReward ω q).toReal =
      ∑ k ∈ range K, (preMRCAExposure (carrierCount (q.val : ℝ) (ω k).1)).toReal *
        ((ω (k + 1)).1.1 - (ω k).1.1) := by
  classical
  unfold argPreMRCAExposureReward
  have hfinite (m : ℕ) : preMRCAExposure m ≠ ⊤ := by unfold preMRCAExposure; split_ifs <;> simp
  rw [tsum_eq_sum (s := range K), ENNReal.toReal_sum]
  · apply sum_congr rfl
    intro k _
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr (h.2 k).1)]
  · intro k _
    exact ENNReal.mul_ne_top (hfinite _) ENNReal.ofReal_ne_top
  · intro k hk
    have hkc : carrierCount (q.val : ℝ) (ω k).1 ≤ (ω k).1.2.2.1 := by
      unfold carrierCount materialCount
      exact (card_filter_le _ _).trans (by simp)
    have hle := hkc.trans (hK k (by simpa only [mem_range, not_lt] using hk))
    rw [preMRCAExposure, ite_eq_right (by omega), zero_mul]

private theorem inf_branchDiscount_eq_reward {N : ℕ} {ω : EventPath}
    (h : ChronologicalAncestryPath N ω) (qx qy : GenomicProbe)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (K : ℕ)
    (hK : ∀ k, K ≤ k → (ω k).1.2.2.1 ≤ 1) :
    (⨅ n, branchExposureDiscount (qx.val : ℝ) (qy.val : ℝ) a b ω n) =
      ENNReal.ofReal (Real.exp (-(a / 2 * (argPreMRCAExposureReward ω qx).toReal +
        b / 2 * (argPreMRCAExposureReward ω qy).toReal))) := by
  classical
  let x := (qx.val : ℝ)
  let y := (qy.val : ℝ)
  let D n := branchExposureDiscount x y a b ω n
  have hz (q : GenomicProbe) (n : ℕ) (hn : K ≤ n) : carrierCount (q.val : ℝ) (ω n).1 ≤ 1 := by
    have hkc : carrierCount (q.val : ℝ) (ω n).1 ≤ (ω n).1.2.2.1 := by
      unfold carrierCount materialCount
      exact (card_filter_le _ _).trans (by simp)
    exact hkc.trans (hK n hn)
  have hstand (n : ℕ) (hn : K ≤ n) : D n = D K := by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      have hcost : branchExposureCost a b (typeCounts x y (ω n).1) = 0 := by
        unfold branchExposureCost marginalContrastCost
        rw [← carrierCount_eq_typeCounts_fst, ← carrierCount_eq_typeCounts_snd]
        have h1 : carrierCount x (ω n).1 ≤ 1 := hz qx n hn
        have h2 : carrierCount y (ω n).1 ≤ 1 := hz qy n hn
        simp [show ¬ 2 ≤ carrierCount x (ω n).1 by omega,
          show ¬ 2 ≤ carrierCount y (ω n).1 by omega]
      change branchExposureDiscount x y a b ω (n + 1) = _
      rw [branchExposureDiscount, prod_range_succ, hcost]
      simp only [zero_mul, neg_zero, Real.exp_zero, ENNReal.ofReal_one, mul_one]
      exact ih
  have hant : Antitone D := by
    apply antitone_nat_of_succ_le
    intro n
    change branchExposureDiscount x y a b ω (n + 1) ≤ branchExposureDiscount x y a b ω n
    rw [branchExposureDiscount, prod_range_succ]
    apply mul_le_of_le_one_right'
    refine ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ?_))
    exact mul_nonneg (branchExposureCost_nonneg ha hb _) (sub_nonneg.mpr (h.2 n).1)
  have hInf : (⨅ n, D n) = D K := by
    apply le_antisymm (iInf_le _ K)
    apply le_iInf
    intro n
    by_cases hn : K ≤ n
    · rw [hstand n hn]
    · exact hant (by omega)
  change (⨅ n, D n) = _
  rw [hInf, exposureReward_toReal_eq_sum h qx K hK, exposureReward_toReal_eq_sum h qy K hK]
  unfold D branchExposureDiscount
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), ← Real.exp_sum]
  congr 2
  rw [sum_neg_distrib, mul_sum, mul_sum, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro k _
  unfold branchExposureCost
  rw [← carrierCount_eq_typeCounts_fst, ← carrierCount_eq_typeCounts_snd,
    branchExposureRate_eq_toReal, branchExposureRate_eq_toReal]
  ring

theorem fullARG_exposureLaplace_eq_countPotential (N : ℕ) (R : ℝ) (hR : 0 ≤ R)
    (qx qy : GenomicProbe) (hxy : qx < qy) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∫⁻ g, ENNReal.ofReal (Real.exp (-(a / 2 * (observedPreMRCAExposure (g qx)).toReal +
        b / 2 * (observedPreMRCAExposure (g qy)).toReal))) ∂fullARGGenealogyLaw N R =
      ENNReal.ofReal (branchExposurePotential
        (R * ((qy.val : ℝ) - (qx.val : ℝ)))
        (mul_nonneg hR (sub_nonneg.mpr (Rat.cast_le.mpr hxy.le))) N a b (0,0,N)) := by
  have hm (q : GenomicProbe) :
      Measurable (fun g : Genealogy N => (observedPreMRCAExposure (g q)).toReal) :=
    ENNReal.measurable_toReal.comp ((observedPreMRCAExposure_measurable N).comp
      (measurable_pi_apply q))
  have hF : Measurable (fun g : Genealogy N =>
      ENNReal.ofReal (Real.exp (-(a / 2 * (observedPreMRCAExposure (g qx)).toReal +
        b / 2 * (observedPreMRCAExposure (g qy)).toReal)))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (((hm qx).const_mul _).add ((hm qy).const_mul _)).neg)
  rw [fullARGGenealogyLaw, lintegral_map hF (genealogyObservation_measurable N),
    ← typeCounts_initialState N (qx.val : ℝ) (qy.val : ℝ)
      (by exact_mod_cast qx.property.1) (by exact_mod_cast qx.property.2)
      (by exact_mod_cast qy.property.1) (by exact_mod_cast qy.property.2)]
  refine (lintegral_congr_ae ?_).trans
    (lintegral_iInf_branchExposureDiscount R hR qx qy hxy N ha hb)
  filter_upwards [eventProcess_chronologicalAncestryPath N false R,
    eventProcess_liveCount_reaches_one N R hR,
    eventProcess_exposure_eq_reward_ae N R hR qx, eventProcess_exposure_eq_reward_ae N R hR qy]
    with ω h hterm hx hy
  obtain ⟨K,hK⟩ := hterm
  rw [hx,hy]
  exact (inf_branchDiscount_eq_reward h qx qy ha hb K hK).symm

end Rhone.Coalescent.IntervalCounts
