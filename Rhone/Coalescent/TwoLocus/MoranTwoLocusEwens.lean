/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache License 2.0 as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.TwoLocus.WrightFisherTwoLocusEwens

/-! # Finite neutral Moran haplotype sampling at two linked loci -/

@[expose] public section
namespace Rhone.Coalescent.MoranTwoLocusEwens

open Finset Matrix Rhone.MarkovChain WrightFisherFiniteEwens CanningsFiniteEwens

abbrev State := WrightFisherTwoLocusEwens.State
abbrev Categories := WrightFisherTwoLocusEwens.Categories
abbrev Event := Copy × Categories

/-- One uniformly selected slot is replaced; the two parent choices and mutation flags
are sampled from the old copies, including the slot selected for replacement. -/
def labelledUpdate (s : State) (e : Event) : State :=
  (partitionCode (fun i => if i = e.1 then WrightFisherTwoLocusEwens.decoded e.2.1 i
     else (representative s.1 i).val),
   partitionCode (fun i => if i = e.1 then WrightFisherTwoLocusEwens.decoded e.2.2 i
     else (representative s.2 i).val))

/-- At redraw probability one half, one event has this integer weight over 5400.
The death is uniform and the child has two independent fresh-mutation flags at rate one tenth. -/
def eventCount (s : State) (e : Event) : ℕ :=
  WrightFisherTwoLocusEwens.childCount s e.2

theorem elementaryEventMass_eq
    (p : WrightFisherTwoLocusEwens.ParentChoice) (m : WrightFisherTwoLocusEwens.Mutations) :
    ((WrightFisherTwoLocusEwens.parentCount p *
      WrightFisherTwoLocusEwens.mutationCount m.1 *
      WrightFisherTwoLocusEwens.mutationCount m.2 : ℕ) : ℝ) / 5400 =
    (1 / 3 : ℝ) *
      ((1 / 3 : ℝ) * ((1 - 1 / 2) * (if p.1 = p.2 then 1 else 0) + 1 / 2 * (1 / 3))) *
      (if m.1 then 1 / 10 else 9 / 10) * (if m.2 then 1 / 10 else 9 / 10) := by
  rw [← WrightFisherTwoLocusEwens.parentMass_eq_redraw p,
    ← WrightFisherTwoLocusEwens.mutationMass_eq m.1,
    ← WrightFisherTwoLocusEwens.mutationMass_eq m.2]
  push_cast
  ring

def physicalCount (s t : State) : ℕ :=
  ∑ e : Event, if labelledUpdate s e = t then eventCount s e else 0

/-- Evaluate an integer-valued reward directly on the physical events. -/
def rewardCount (s : State) (reward : State → ℕ) : ℕ :=
  ∑ e : Event, eventCount s e * reward (labelledUpdate s e)

theorem count_reward_eq (s : State) (reward : State → ℕ) :
    ∑ t, physicalCount s t * reward t = rewardCount s reward := by
  unfold physicalCount rewardCount
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  simp [ite_mul]

theorem eventCount_sum (s : State) : ∑ e : Event, eventCount s e = 5400 := by
  rw [Fintype.sum_prod_type]
  simp only [eventCount, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, WrightFisherTwoLocusEwens.childCount_sum]

/-- The actual neutral Moran chain on the pair of labelled locus partitions. -/
noncomputable def physicalChain : FinChain State where
  P s t := (physicalCount s t : ℝ) / 5400
  nonneg _ _ := by positivity
  row_sum s := by
    have hc : ∑ t : State, physicalCount s t = 5400 := by
      simpa only [mul_one, rewardCount, eventCount_sum] using count_reward_eq s (fun _ => 1)
    change (∑ t, (physicalCount s t : ℝ) / 5400) = 1
    rw [← Finset.sum_div, ← Nat.cast_sum, hc]
    norm_num

theorem physical_stationary_exists :
    ∃ mass : State → ℝ, (∀ s, 0 ≤ mass s) ∧ (∑ s, mass s = 1) ∧
      mass ᵥ* physicalChain.P = mass :=
  physicalChain.exists_stationary_probability

private theorem expected_potential (s : State) (potential : State → ℕ) :
    ∑ t, physicalChain.P s t * (potential t : ℝ) = (rewardCount s potential : ℝ) / 5400 := by
  change (∑ t, ((physicalCount s t : ℝ) / 5400) * (potential t : ℝ)) = _
  simp_rw [div_mul_eq_mul_div, ← Nat.cast_mul]
  rw [← Finset.sum_div, ← Nat.cast_sum, count_reward_eq]

/-- A certified integer Poisson equation determines the expectation under every
stationary mass, independent of how stationarity was obtained. -/
theorem stationary_reward_of_certificate (mass : State → ℝ)
    (hsum : ∑ s, mass s = 1) (hstat : mass ᵥ* physicalChain.P = mass)
    (potential reward : State → ℕ) (scale constant : ℕ) (hscale : 0 < scale)
    (certificate : ∀ s, 5400 * (potential s + constant) =
      rewardCount s potential + 5400 * scale * reward s) :
    ∑ s, mass s * (reward s : ℝ) = (constant : ℝ) / scale := by
  have hrow (s : State) :
      (∑ t, physicalChain.P s t * (potential t : ℝ)) + scale * (reward s : ℝ) =
        potential s + constant := by
    have hreal : (5400 : ℝ) * ((potential s : ℝ) + constant) =
        rewardCount s potential + 5400 * (scale : ℝ) * (reward s : ℝ) := by
      exact_mod_cast certificate s
    rw [expected_potential]
    linarith
  have hbal : (∑ s, mass s * ∑ t, physicalChain.P s t * (potential t : ℝ)) =
      ∑ t, mass t * (potential t : ℝ) := by
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
    change (∑ t, (mass ᵥ* physicalChain.P) t * (potential t : ℝ)) = _
    rw [hstat]
  have hscaled : (∑ s, mass s * ((scale : ℝ) * (reward s : ℝ))) =
      (scale : ℝ) * ∑ s, mass s * (reward s : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  have hconst : (∑ s, mass s * (constant : ℝ)) = constant := by
    rw [← Finset.sum_mul, hsum, one_mul]
  have hmoment :
      (∑ s, mass s * ((∑ t, physicalChain.P s t * (potential t : ℝ)) +
        (scale : ℝ) * reward s)) =
      ∑ s, mass s * ((potential s : ℝ) + constant) :=
    Finset.sum_congr rfl fun s _ => congrArg (fun z : ℝ => mass s * z) (hrow s)
  simp only [mul_add, Finset.sum_add_distrib] at hmoment
  rw [hbal, hscaled, hconst] at hmoment
  have hs : (scale : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hscale)
  apply (eq_div_iff hs).mpr
  linarith

private def tripleIndicator (s : State) : ℕ := if s.1 = 0 ∧ s.2 = 0 then 1 else 0
private def stateIndex (s : State) : Nat := 5 * s.1.val + s.2.val

private def pairPotential (s : State) : ℕ :=
  (#[420570, 187980, 187980, 187980, 71685,
     187980, 132990, 51390, 51390, 23895,
     187980, 51390, 132990, 51390, 23895,
     187980, 51390, 51390, 132990, 23895,
     71685, 23895, 23895, 23895, 0] : Array ℕ).getD (stateIndex s) 0

private def triplePotential (s : State) : ℕ :=
  (#[157655090, 49783880, 49783880, 49783880, 20322945,
     49783880, 32511270, 14354070, 14354070, 6699735,
     49783880, 14354070, 32511270, 14354070, 6699735,
     49783880, 14354070, 14354070, 32511270, 6699735,
     20322945, 6699735, 6699735, 6699735, 0] : Array ℕ).getD (stateIndex s) 0

section PoissonCertificates

set_option maxRecDepth 80000 in
set_option maxHeartbeats 40000000 in
private theorem pairCertificate (s : State) :
    5400 * (pairPotential s + 59670) =
      rewardCount s pairPotential + 5400 * 17402 * WrightFisherTwoLocusEwens.jointPairCount s := by
  rcases s with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 40000000 in
private theorem tripleCertificate (s : State) :
    5400 * (triplePotential s + 15005844) =
      rewardCount s triplePotential + 5400 * 35674100 * tripleIndicator s := by
  rcases s with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> decide +kernel

end PoissonCertificates

/-- Every stationary probability mass has the exact joint pair and triple agreements. -/
theorem physical_stationary_pair_triple (mass : State → ℝ)
    (hsum : ∑ s, mass s = 1) (hstat : mass ᵥ* physicalChain.P = mass) :
    WrightFisherTwoLocusEwens.stationaryPair mass = 9945 / 17402 ∧
      WrightFisherTwoLocusEwens.stationaryTriple mass = 535923 / 1274075 := by
  have hp := stationary_reward_of_certificate mass hsum hstat pairPotential
    WrightFisherTwoLocusEwens.jointPairCount 17402 59670 (by decide) pairCertificate
  have ht := stationary_reward_of_certificate mass hsum hstat triplePotential
    tripleIndicator 35674100 15005844 (by decide) tripleCertificate
  constructor
  · unfold WrightFisherTwoLocusEwens.stationaryPair
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div, hp]
    norm_num
  · unfold WrightFisherTwoLocusEwens.stationaryTriple
    have hIndicator (s : State) : (tripleIndicator s : ℝ) =
        if s.1 = 0 ∧ s.2 = 0 then 1 else 0 := by
      by_cases hs : s.1 = 0 ∧ s.2 = 0 <;> simp [tripleIndicator, hs]
    simp_rw [hIndicator] at ht
    norm_num at ht ⊢
    exact ht

/-- The two-locus Moran stationary haplotype law has no common Ewens parameter for
uniform samples of two and three distinct copies. -/
theorem noExact_MoranTwoLocusEwens (mass : State → ℝ)
    (hsum : ∑ s, mass s = 1) (hstat : mass ᵥ* physicalChain.P = mass) :
    ¬ ∃ θ : ℝ, 0 < θ ∧
      WrightFisherTwoLocusEwens.stationaryPair mass = ewensOneBlockMass θ 2 ∧
      WrightFisherTwoLocusEwens.stationaryTriple mass = ewensOneBlockMass θ 3 := by
  obtain ⟨hp, ht⟩ := physical_stationary_pair_triple mass hsum hstat
  rintro ⟨θ, hθ, hpair, htriple⟩
  rw [hp, ewensOneBlockMass_pair θ hθ] at hpair
  rw [ht, ewensOneBlockMass_triple θ hθ] at htriple
  have hprod := (eq_div_iff (show 1 + θ ≠ 0 by positivity)).mp hpair
  have hExact : θ = (7457 : ℝ) / 9945 := by linarith
  rw [hExact] at htriple
  norm_num at htriple

end Rhone.Coalescent.MoranTwoLocusEwens
