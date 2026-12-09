/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as stated in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.ArgLumping.ARG
public import Rhone.Statistics.ARG.KingmanMarkedSfs

/-! # Two-locus Kingman ARG multilocus site frequency spectrum -/

@[expose] public section

namespace Rhone.Statistics.ARGKingmanMultilocusSfs
open Coalescent Coalescent.TwoLocusGenealogy Coalescent.TypedAncestralChain
open Coalescent.MarginalLumping MarkovChain Finset MeasureTheory ProbabilityTheory
open ARGSfsFundamental
open scoped Matrix NNReal ENNReal

private theorem binReward_swap {n i : ℕ} (L : States n) :
    binReward 0 i (swapL L) = binReward 1 i L := by
  classical
  rw [binReward_eq_card, binReward_eq_card]
  apply congrArg (fun k : ℕ => (k : ℝ))
  apply card_bij (fun s _ => ((1 : Fin 2), s.2))
  · intro s hs
    obtain ⟨_, hl, hc, hp⟩ := mem_filter.mp hs
    refine mem_filter.mpr ⟨mem_univ _, rfl, hc, ?_⟩
    simpa [hl, localParts, partB_eq_partA_swapL] using hp
  · rintro ⟨l, a⟩ ha ⟨k, b⟩ hb he
    have hla := (mem_filter.mp ha).2.1
    have hlb := (mem_filter.mp hb).2.1
    have hab := congrArg (fun s : MarkerClade n => s.2) he
    exact Prod.ext (hla.trans hlb.symm) hab
  · rintro ⟨l, c⟩ hc
    obtain ⟨_, hl, hcard, hpart⟩ := mem_filter.mp hc
    change l = (1 : Fin 2) at hl
    subst l
    exact ⟨(0, c), mem_filter.mpr ⟨mem_univ _, rfl, hcard,
      by simpa [localParts, partB_eq_partA_swapL] using hpart⟩, rfl⟩

private theorem generator_swap {n : ℕ} (ρ : ℝ) (hρ : 0 ≤ ρ) (L : States n)
    (g : States n → ℝ) :
    (∑ M, (stoppedChain n ρ hρ).Q L M * g (swapL M)) =
      ∑ M, (stoppedChain n ρ hρ).Q (swapL L) M * g M := by
  have hmem : swapL L ∈ stopped n ↔ L ∈ stopped n := by simp [mem_stopped]
  by_cases hL : L ∈ stopped n
  · simp [stoppedChain, hL, hmem.mpr hL]
  · simp only [stoppedChain, ite_eq_right hL, ite_eq_right (mt hmem.mp hL)]
    change (∑ M : States n, (argRateChain 0 0 ρ le_rfl le_rfl hρ).Q L M * g (swapL M)) =
      ∑ M : States n, (argRateChain 0 0 ρ le_rfl le_rfl hρ).Q (swapL L) M * g M
    calc
      _ = stepU 0 0 ρ (fun M => g (swapL M)) L / 2 - dtot 0 0 ρ L / 2 * g (swapL L) :=
        IntervalCounts.argRateChain_generator_stepU ρ hρ L (fun M => g (swapL M))
      _ = stepU 0 0 ρ g (swapL L) / 2 - dtot 0 0 ρ (swapL L) / 2 * g (swapL L) := by
        simp only [BranchLengthMoments.stepU_zero_eq_stepArg,
          BranchLengthMoments.dtot_zero_eq_dtotArg, dtotArg_swapL, stepArg_swapL]
      _ = _ := (IntervalCounts.argRateChain_generator_stepU ρ hρ (swapL L) g).symm

theorem expectedCost_second_locus {n i : ℕ} (ρ : ℝ) (hρ : 0 ≤ ρ) (L : States n) :
    (stoppedChain n ρ hρ).expectedCost (stopped n) (binReward 1 i) L =
      (stoppedChain n ρ hρ).expectedCost (stopped n) (binReward 0 i) (swapL L) := by
  let R := stoppedChain n ρ hρ
  let u := R.expectedCost (stopped n) (binReward 0 i)
  have hs := stoppedChain_absorbs n ρ hρ
  have hr := stoppedChain_reaches n ρ hρ
  have hpos (M : States n) (hM : M ∉ stopped n) := (stoppedChain_rate_pos ρ hρ hM).ne'
  symm
  apply congrFun (f := fun M => u (swapL M))
  apply RateChain.eq_expectedCost_of_generator hs hr hpos
  · intro M hM
    exact RateChain.expectedCost_of_mem hs (by simpa [mem_stopped] using hM) _
  · intro M hM
    have hswap : swapL M ∉ stopped n := by simpa [mem_stopped] using hM
    rw [generator_swap, RateChain.expectedCost_generator hs hr _ hswap (hpos _ hswap),
      binReward_swap]

private theorem swap_startState (n : ℕ) :
    swapL (IntervalCounts.startState n) = IntervalCounts.startState n := by
  ext p
  simp only [mem_swapL, IntervalCounts.startState, mem_image, mem_univ, true_and]
  constructor <;> rintro ⟨j, hj⟩ <;> exact ⟨j, by
    simpa [swapP, Prod.ext_iff, and_comm] using hj⟩

theorem mean_each_locus {n i : ℕ} (hi : 1 ≤ i) (hin : i < n) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (θ : Fin 2 → ℝ≥0) (l : Fin 2) :
    (∫ z, binCount l i z.2 ∂markedLaw ρ hρ θ (IntervalCounts.startState n)) =
      (θ l : ℝ) / i := by
  fin_cases l
  · exact ARGKingmanMarkedSfs.mean_first_locus hi hin ρ hρ θ
  · change (∫ z, binCount 1 i z.2 ∂markedLaw ρ hρ θ (IntervalCounts.startState n)) =
      (θ 1 : ℝ) / i
    have hn : 2 ≤ n := by omega
    have hcost := congrFun (RateChain.expectedCost_eq_inverse_transientGenerator
      (stoppedChain_absorbs n ρ hρ) (stoppedChain_reaches n ρ hρ)
      (fun _ hx => (stoppedChain_rate_pos ρ hρ hx).ne') (binReward 1 i))
      ⟨IntervalCounts.startState n, startState_transient hn⟩
    rw [mean_startState_binCount hn, ← hcost]
    change (θ 1 : ℝ) / 2 * (stoppedChain n ρ hρ).expectedCost (stopped n)
      (binReward 1 i) (IntervalCounts.startState n) = _
    rw [expectedCost_second_locus, swap_startState,
      ARGKingmanMarkedSfs.expectedCost_raw_bin_eq hi hin ρ hρ]
    ring


private theorem trimComponent_eq_empty_of_disjoint {n : ℕ} {a b : Finset (Fin n)}
    (h : Disjoint a b)
    (e : (if a = univ then ∅ else a) = (if b = univ then ∅ else b)) :
    (if a = univ then ∅ else a) = ∅ := by
  by_cases ha : a = univ
  · simp [ha]
  by_cases hb : b = univ
  · exact e.trans (ite_eq_left hb)
  have hab : a = b := by simpa [ha, hb] using e
  rw [← hab] at h
  have hemp : a = ∅ := by simpa using disjoint_self.1 h
  exact (ite_eq_right ha).trans hemp

theorem activeCarrier_unique_lift {n : ℕ} {L : States n} (hw : WF L)
    {p q : Lin n} (hp : p ∈ L) (hq : q ∈ L)
    (he : Coalescent.ArgLumping.trimLin p = Coalescent.ArgLumping.trimLin q)
    (ha : Coalescent.ArgLumping.trimLin p ≠ (∅, ∅)) : p = q := by
  by_contra hn
  exact ha (Prod.ext
    (trimComponent_eq_empty_of_disjoint (hw.disjA p hp q hq hn) (congrArg Prod.fst he))
    (trimComponent_eq_empty_of_disjoint (hw.disjB p hp q hq hn) (congrArg Prod.snd he)))

private def carrierClade {n : ℕ} (l : Fin 2) (p : Lin n) : Finset (Fin n) :=
  if l = 0 then p.1 else p.2

private theorem mem_localParts_iff {n : ℕ} (l : Fin 2) (L : States n)
    {c : Finset (Fin n)} (hc : c.Nonempty) :
    c ∈ localParts l L ↔ ∃ p ∈ L, carrierClade l p = c := by
  by_cases hl : l = 0
  · simp only [localParts, carrierClade, hl, ite_true, mem_partA, mem_carA]
    exact ⟨fun ⟨p, h, e⟩ => ⟨p, h.1, e⟩,
      fun ⟨p, h, e⟩ => ⟨p, ⟨h, e.symm ▸ hc⟩, e⟩⟩
  · simp only [localParts, carrierClade, hl, ite_false, mem_partB, mem_carB]
    exact ⟨fun ⟨p, h, e⟩ => ⟨p, h.1, e⟩,
      fun ⟨p, h, e⟩ => ⟨p, ⟨h, e.symm ▸ hc⟩, e⟩⟩

private theorem carrierClade_trimLin {n : ℕ} (l : Fin 2) (p : Lin n) :
    carrierClade l (Coalescent.ArgLumping.trimLin p) =
      if carrierClade l p = univ then ∅ else carrierClade l p := by
  by_cases h : l = 0 <;> simp [carrierClade, Coalescent.ArgLumping.trimLin, h]

theorem cladeReward_trim {n : ℕ} (s : MarkerClade n) (L : States n) :
    cladeReward s (Coalescent.ArgLumping.trim L) = cladeReward s L := by
  classical
  have hs := (mem_filter.mp s.2.property).2
  have he :
      (∃ p ∈ Coalescent.ArgLumping.trim L, carrierClade s.1 p = s.2.val) ↔
        ∃ p ∈ L, carrierClade s.1 p = s.2.val := by
    constructor
    · rintro ⟨p, hp, hclade⟩
      obtain ⟨q, hq, rfl⟩ := mem_image.mp (mem_of_mem_erase hp)
      rw [carrierClade_trimLin] at hclade
      by_cases h : carrierClade s.1 q = univ
      · exact (hs.1.ne_empty ((ite_eq_left h).symm.trans hclade).symm).elim
      · exact ⟨q, hq, (ite_eq_right h).symm.trans hclade⟩
    · rintro ⟨p, hp, hclade⟩
      have htrim : carrierClade s.1 (Coalescent.ArgLumping.trimLin p) = s.2.val := by
        rw [carrierClade_trimLin, hclade, ite_eq_right hs.2]
      refine ⟨Coalescent.ArgLumping.trimLin p, mem_erase.mpr ⟨?_, mem_image_of_mem _ hp⟩, htrim⟩
      intro h
      rw [h] at htrim
      have hemp : carrierClade s.1 ((∅, ∅) : Lin n) = ∅ := by
        unfold carrierClade
        split_ifs <;> rfl
      exact hs.1.ne_empty (hemp.symm.trans htrim).symm
  simp only [cladeReward, mem_localParts_iff _ _ hs.1, he]

theorem binReward_trim {n : ℕ} (l : Fin 2) (i : ℕ) (L : States n) :
    binReward l i (Coalescent.ArgLumping.trim L) = binReward l i L := by
  unfold binReward
  simp only [cladeReward_trim]

noncomputable def markedInitialLaw {n : ℕ} (ρ : ℝ) (hρ : 0 ≤ ρ) (θ : Fin 2 → ℝ≥0)
    (α : FinChain.Transient (stopped n) → ℝ≥0) : Measure (Path n × (MarkerClade n → ℕ)) :=
  ∑ x, (α x : ℝ≥0∞) • markedLaw ρ hρ θ x.val

theorem markedInitialLaw_isProbability {n : ℕ} (ρ : ℝ) (hρ : 0 ≤ ρ)
    (θ : Fin 2 → ℝ≥0) (α : FinChain.Transient (stopped n) → ℝ≥0) (hα : ∑ x, α x = 1) :
    IsProbabilityMeasure (markedInitialLaw ρ hρ θ α) := by
  apply isProbabilityMeasure_iff.mpr
  have hmass (x : FinChain.Transient (stopped n)) :
      markedLaw ρ hρ θ x.val Set.univ = 1 := by
    unfold markedLaw
    exact measure_univ
  simp only [markedInitialLaw, Measure.finsetSum_apply, Measure.smul_apply,
    smul_eq_mul, hmass, mul_one]
  exact_mod_cast hα

theorem mean_markedInitialLaw {n : ℕ} (ρ : ℝ) (hρ : 0 ≤ ρ) (θ : Fin 2 → ℝ≥0)
    (l : Fin 2) (i : ℕ) (α : FinChain.Transient (stopped n) → ℝ≥0) :
    (∫ z, binCount l i z.2 ∂markedInitialLaw ρ hρ θ α) =
      (θ l : ℝ) / 2 * ((fun x => (α x : ℝ)) ⬝ᵥ
        ((-(stoppedChain n ρ hρ).transientGenerator (stopped n))⁻¹ *ᵥ
          fun y => binReward l i y.val)) := by
  classical
  rw [markedInitialLaw, integral_finsetSum_measure (s := Finset.univ)
    (μ := fun x => (α x : ℝ≥0∞) • markedLaw ρ hρ θ x.val) (fun x _ =>
      (integrable_binCount ρ hρ θ l i x).smul_measure (by simp))]
  simp_rw [integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul,
    mean_binCount_eq_inverse]
  rw [dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem conditional_clade_marks {n : ℕ} (ρ : ℝ) (hρ : 0 ≤ ρ)
    (θ : Fin 2 → ℝ≥0) (p : Path n) :
    markKernel n ρ hρ θ p = Measure.pi (fun s : MarkerClade n =>
      poissonMeasure (Real.toNNReal ((θ s.1 : ℝ) / 2 * (exposure ρ hρ s p).toReal))) := by
  have h : markKernel n ρ hρ θ p = Measure.pi (fun s : MarkerClade n =>
      poissonMeasure (1 * Real.toNNReal ((θ s.1 : ℝ) / 2 * (exposure ρ hρ s p).toReal))) := rfl
  simpa only [one_mul] using h

theorem mean_markedInitialLaw_siteCount {n : ℕ} (ρ : ℝ) (hρ : 0 ≤ ρ) (θ : Fin 2 → ℝ≥0)
    (l : Fin 2) (i : ℕ) (α : FinChain.Transient (stopped n) → ℝ≥0) :
    (∫ z, ∑ site : Site z.2,
        (if site.1.1 = l ∧ (univ.filter fun j : Fin n => alleleAt site j = true).card = i
          then (1 : ℝ) else 0) ∂markedInitialLaw ρ hρ θ α) =
      (θ l : ℝ) / 2 * ((fun x => (α x : ℝ)) ⬝ᵥ
        ((-(stoppedChain n ρ hρ).transientGenerator (stopped n))⁻¹ *ᵥ
          fun y => binReward l i y.val)) := by
  simp_rw [← binCount_eq_siteSum]
  exact mean_markedInitialLaw ρ hρ θ l i α

end Rhone.Statistics.ARGKingmanMultilocusSfs
