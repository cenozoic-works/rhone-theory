/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.Lambda.NeutralTreeMoments
public import Rhone.Coalescent.VariableSizeClock
public import Rhone.Coalescent.Xi.BlockCountTreeMoments
public import Rhone.MarkovChain.JumpProcesses.TimeChangedReward

/-! # Calendar-time tree height and length in finite block-counting coalescents -/

@[expose] public section

namespace Rhone.Coalescent

open MeasureTheory MarkovChain Set ExchangeablePartition
open scoped ENNReal NNReal

noncomputable def blockCalendarClock (ν : ℝ → ℝ) (t : ℝ) : ℝ≥0 :=
  (cumIntensity ν (max 0 t)).toNNReal

theorem IsSizeFunction.blockCalendarClock_measurable {ν : ℝ → ℝ} (hν : IsSizeFunction ν) :
    Measurable (blockCalendarClock ν) := by
  apply continuous_real_toNNReal.measurable.comp
  exact (hν.continuousOn.comp_continuous (continuous_const.max continuous_id)
    (fun t => le_max_left 0 t)).measurable

theorem IsSizeFunction.coe_blockCalendarClock {ν : ℝ → ℝ} (hν : IsSizeFunction ν)
    {t : ℝ} (ht : 0 ≤ t) : (blockCalendarClock ν t : ℝ) = cumIntensity ν t := by
  rw [blockCalendarClock, max_eq_right ht, Real.toNNReal_of_nonneg (hν.cumIntensity_nonneg ht)]
  rfl

def blockCalendarStart (n : ℕ) (hn : 2 ≤ n) : FinChain.Transient (coalesced n) :=
  ⟨Fin.last n, fun h => by
    have h' : n ≤ 1 := mem_coalesced.mp h
    omega⟩

noncomputable def blockCalendarReward {n : ℕ} (R : RateChain (Fin (n + 1)))
    (ν : ℝ → ℝ) (r : Fin (n + 1) → ℝ≥0∞) (p : RateChain.HoldInput (Fin (n + 1))) : ℝ≥0∞ :=
  R.timeChangedCost (blockCalendarClock ν) (fun y => if y ∈ coalesced n then 0 else r y) p

theorem blockCalendarReward_mean {n : ℕ} (R : RateChain (Fin (n + 1)))
    (hR : R.jumpChain.IsClosedSet (coalesced n)) {ν : ℝ → ℝ} (hν : IsSizeFunction ν)
    (hn : 2 ≤ n) (r : Fin (n + 1) → ℝ≥0∞) :
    let x := blockCalendarStart n hn
    (∫⁻ p, blockCalendarReward R ν r p ∂R.jumpHoldLaw x.1) =
      ∫⁻ t in Ioi 0, ∑ y : FinChain.Transient (coalesced n),
        r y.1 * ENNReal.ofReal (NormedSpace.exp
          (cumIntensity ν t • R.transientGenerator (coalesced n)) x y) := by
  intro x
  unfold blockCalendarReward
  rw [R.lintegral_timeChangedCost_active hR x
    (blockCalendarClock ν) hν.blockCalendarClock_measurable _ (fun y hy => by simp [hy])]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [hν.coe_blockCalendarClock (mem_Ioi.mp ht).le]
  exact Finset.sum_congr rfl fun y _ => by simp [y.property]

theorem blockCalendarReward_finite {n : ℕ} (R : RateChain (Fin (n + 1)))
    (hR : R.jumpChain.IsClosedSet (coalesced n)) (hReach : R.jumpChain.Reaches (coalesced n))
    {ν : ℝ → ℝ} (hν : IsSizeFunction ν) {δ : ℝ} (hδ : 0 < δ)
    (hspeed : ∀ s, 0 ≤ s → δ ≤ (ν s)⁻¹) (hn : 2 ≤ n)
    (r : Fin (n + 1) → ℝ≥0∞) (C : ℝ≥0∞) (hC : ∀ y, r y ≤ C) (hfin : C ≠ ⊤) :
    (∫⁻ p, blockCalendarReward R ν r p ∂R.jumpHoldLaw (blockCalendarStart n hn).1) < ⊤ := by
  have hclock (t : ℝ) (ht : 0 < t) : δ * t ≤ (blockCalendarClock ν t : ℝ) := by
    rw [hν.coe_blockCalendarClock ht.le]
    have h := intervalIntegral.integral_mono_on ht.le intervalIntegrable_const
      (hν.intervalIntegrable t ht.le) (fun s hs => hspeed s hs.1)
    simpa [cumIntensity, intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h
  exact R.lintegral_timeChangedCost_lt_top hR hReach
    (fun y hy => PhaseType.rate_ne_zero_of_reaches hReach hy) (blockCalendarStart n hn).1
    (blockCalendarClock ν) hδ hclock _ (fun y hy => by simp [hy]) C
    (fun y => by split_ifs <;> simp [hC]) hfin

/-- Source: spence_kamm_song2016, Thm. 2.1, p. 3. -/
theorem coalescent_tree_length_moments_kingman_varying (n : ℕ) (hn : 2 ≤ n)
    {ν : ℝ → ℝ} (hν : IsSizeFunction ν) :
    let R := blockChain n
    let x := blockCalendarStart n hn
    (∫⁻ p, blockCalendarReward R ν (fun y => (y.val : ℝ≥0∞)) p ∂R.jumpHoldLaw x.1) =
      ∫⁻ t in Ioi 0, ∑ y : FinChain.Transient (coalesced n),
        (y.1.val : ℝ≥0∞) * ENNReal.ofReal (NormedSpace.exp
          (cumIntensity ν t • R.transientGenerator (coalesced n)) x y) :=
  blockCalendarReward_mean (blockChain n) ((blockChain_isAbsorbingSet n).isClosedSet)
    hν hn (fun y => y.val)

/-- Source: spence_kamm_song2016, Thm. 2.1, p. 3. -/
theorem coalescent_tree_height_moments_lambda_varying (Λ : Measure ℝ) (n : ℕ) (hn : 2 ≤ n)
    {ν : ℝ → ℝ} (hν : IsSizeFunction ν) :
    let R := lambdaBlockChain Λ n
    let x := blockCalendarStart n hn
    (∫⁻ p, blockCalendarReward R ν (fun _ => 1) p ∂R.jumpHoldLaw x.1) =
      ∫⁻ t in Ioi 0, ∑ y : FinChain.Transient (coalesced n),
        ENNReal.ofReal (NormedSpace.exp
          (cumIntensity ν t • R.transientGenerator (coalesced n)) x y) := by
  simpa only [one_mul] using
    blockCalendarReward_mean (lambdaBlockChain Λ n)
      ((lambdaBlockChain_isAbsorbingSet n).isClosedSet) hν hn (fun _ => 1)

/-- Source: spence_kamm_song2016, Thm. 2.1, p. 3. -/
theorem coalescent_tree_length_moments_lambda_varying (Λ : Measure ℝ) (n : ℕ) (hn : 2 ≤ n)
    {ν : ℝ → ℝ} (hν : IsSizeFunction ν) :
    let R := lambdaBlockChain Λ n
    let x := blockCalendarStart n hn
    (∫⁻ p, blockCalendarReward R ν (fun y => (y.val : ℝ≥0∞)) p ∂R.jumpHoldLaw x.1) =
      ∫⁻ t in Ioi 0, ∑ y : FinChain.Transient (coalesced n),
        (y.1.val : ℝ≥0∞) * ENNReal.ofReal (NormedSpace.exp
          (cumIntensity ν t • R.transientGenerator (coalesced n)) x y) :=
  blockCalendarReward_mean (lambdaBlockChain Λ n)
    ((lambdaBlockChain_isAbsorbingSet n).isClosedSet) hν hn (fun y => y.val)

/-- Source: spence_kamm_song2016, Thm. 2.1, p. 3. -/
theorem coalescent_tree_height_moments_xi_varying (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (n : ℕ) (hn : 2 ≤ n) {ν : ℝ → ℝ} (hν : IsSizeFunction ν) :
    let R := xiBlockChain Ξ n
    let x := blockCalendarStart n hn
    (∫⁻ p, blockCalendarReward R ν (fun _ => 1) p ∂R.jumpHoldLaw x.1) =
      ∫⁻ t in Ioi 0, ∑ y : FinChain.Transient (coalesced n),
        ENNReal.ofReal (NormedSpace.exp
          (cumIntensity ν t • R.transientGenerator (coalesced n)) x y) := by
  simpa only [one_mul] using
    blockCalendarReward_mean (xiBlockChain Ξ n)
      ((xiBlockChain_isAbsorbingSet (Ξ := Ξ) n).isClosedSet) hν hn (fun _ => 1)

/-- Source: spence_kamm_song2016, Thm. 2.1, p. 3. -/
theorem coalescent_tree_length_moments_xi_varying (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (n : ℕ) (hn : 2 ≤ n) {ν : ℝ → ℝ} (hν : IsSizeFunction ν) :
    let R := xiBlockChain Ξ n
    let x := blockCalendarStart n hn
    (∫⁻ p, blockCalendarReward R ν (fun y => (y.val : ℝ≥0∞)) p ∂R.jumpHoldLaw x.1) =
      ∫⁻ t in Ioi 0, ∑ y : FinChain.Transient (coalesced n),
        (y.1.val : ℝ≥0∞) * ENNReal.ofReal (NormedSpace.exp
          (cumIntensity ν t • R.transientGenerator (coalesced n)) x y) :=
  blockCalendarReward_mean (xiBlockChain Ξ n)
    ((xiBlockChain_isAbsorbingSet (Ξ := Ξ) n).isClosedSet) hν hn (fun y => y.val)

end Rhone.Coalescent
