/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.TwoTypeAncestry.ThreeLineageRate
public import Rhone.Coalescent.TwoTypeAncestry.Augmented.Limit
public import Rhone.MarkovChain.JumpProcesses.GeometricOpportunityLimit
public import Rhone.MarkovChain.JumpProcesses.MarkedExitCylinder

/-! # A positive probability of two successive mergers before any positive horizon -/

@[expose] public section

namespace Rhone.Coalescent

open Finset Filter MeasureTheory Matrix Asymptotics Rhone.MarkovChain
  TwoTypeAugmented TwoTypeLineageState MohleSagitov
open scoped Topology

local notation "Part3" => Finpartition (univ : Finset (Fin 3))

private theorem three_singletons_card : (⊥ : Part3).parts.card = 3 := by
  simpa only [Fintype.card_coe, Fintype.card_fin] using
    (Fintype.card_congr (discreteBlockEquiv (Fin 3))).symm

private theorem tendsto_wf_three_escape :
    Tendsto (fun N : ℕ => (N : ℝ) * (1 - (wfModel N).ancestralMatrix (Fin 3) ⊥ ⊥))
      atTop (𝓝 3) := by
  let x : Part3 := ⊥
  have hpair : ∀ᶠ N : ℕ in atTop, (wfModel N).pairCoalProb = 1 / (N : ℝ) := by
    filter_upwards [eventually_ge_atTop 2] with N hN
    exact wfModel_pairCoalProb N hN
  have hNtop : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hthird : Tendsto (fun N : ℕ => (wfModel N).tripleCoalProb / (wfModel N).pairCoalProb)
      atTop (𝓝 0) := by
    refine tendsto_one_div_atTop_nhds_zero_nat.congr' ?_
    filter_upwards [eventually_ge_atTop 3, hpair] with N hN hp
    rw [hp, wfModel_tripleCoalProb N hN]
    have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    field_simp
  have hQ : partitionQ x x = -3 := by
    rw [partitionQ, ite_eq_right (self_notMem_merges x), ite_eq_left rfl,
      coalRate_cast_eq_choose, show x.parts.card = 3 from three_singletons_card]
    norm_num
  have herr := (mohle_expansion id wfModel (Fin 3) hNtop hthird x x).tendsto_div_nhds_zero
  have h := (herr.const_add (partitionQ x x)).neg
  simp only [hQ, add_zero, neg_neg] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 3, hpair] with N hN hp
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  dsimp
  rw [show (1 : Matrix _ _ ℝ) x x = 1 by simp, hp]
  field_simp
  ring

variable (w ρ ε : ℕ → ℝ) (hw : ∀ N, 0 ≤ w N)
  (hρ : ∀ N, ρ N ∈ Set.Icc (0 : ℝ) 1) (hε : ∀ N, ε N ∈ Set.Icc (0 : ℝ) 1)
  (u : ∀ N, Fin (N + 1) → ℝ) (hu₀ : ∀ N i, 0 ≤ u N i)
  (hu : ∀ N, u N ᵥ* (twoTypeCountChain N (w N) (ρ N) (ε N) (hw N) (hρ N) (hε N)).P = u N)

local notation "A" => twoTypeAugmentedChain (α := Fin 3) w ρ ε hw hρ hε u hu₀ hu
local notation "c" => fun N : ℕ => (N : ℝ) * ε N

theorem tendsto_twoType_three_selfExit {η : ℝ}
    (hc : Tendsto c atTop (𝓝 0))
    (hεpos : ∀ᶠ N in atTop, ε N ∈ Set.Ioc (0 : ℝ) 1)
    (hη : Tendsto (fun N : ℕ => 1 / ((N : ℝ) * c N)) atTop (𝓝 η)) :
    Tendsto (fun N => (1 - (A N).P initialThree initialThree) / c N) atTop (𝓝 (1 + 3 * η)) := by
  have hstay : Tendsto (fun N => (1 - ε N) ^ N) atTop (𝓝 1) := by
    simpa using ProbabilityTheory.tendsto_choose_mul_pow_of_tendsto_mul_atTop 0 hc
  have h := (tendsto_twoType_exit_div hεpos hc).add
    (hstay.mul (tendsto_wf_three_escape.mul hη))
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 3, hεpos] with N hn he
  have hN : 0 < N := by omega
  change _ = (1 - (A N).P initialThree initialThree) / c N
  rw [twoTypeAugmentedChain, chainForAll, dite_eq_left hN,
    twoTypeAugmented_quiet_step hN (w N) (ρ N) (ε N) (hw N) (hρ N) (hε N)
      (⊥ : Part3) (⊥ : Part3) (u N) (hu₀ N) (hu N),
    wfIndependentParentEntry_eq_ancestralMatrix hN (⊥ : Part3) (⊥ : Part3)
      (three_singletons_card ▸ hn)]
  have hNz : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  dsimp only
  field_simp [hNz, he.1.ne']
  ring

def threeLineageChangesBy (m : ℕ) : Set (ℕ → Part3) :=
  {ω | ∃ i, i + 2 ≤ m ∧ ω i ≠ ω (i + 1) ∧ ω (i + 1) ≠ ω (i + 2)}

theorem measurableSet_threeLineageChangesBy (m : ℕ) :
    MeasurableSet (threeLineageChangesBy m) := by
  have h : threeLineageChangesBy m = ⋃ i : ℕ, ⋃ (_ : i + 2 ≤ m),
      {ω : ℕ → Part3 | ω i ≠ ω (i + 1)} ∩ {ω | ω (i + 1) ≠ ω (i + 2)} := by
    ext ω
    simp [threeLineageChangesBy, and_left_comm]
  rw [h]
  refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => ?_
  have hi₁ : MeasurableSet {ω : ℕ → Part3 | ω i = ω (i + 1)} :=
    measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply (i + 1))
  have hi₂ : MeasurableSet {ω : ℕ → Part3 | ω (i + 1) = ω (i + 2)} :=
    measurableSet_eq_fun (measurable_pi_apply (i + 1)) (measurable_pi_apply (i + 2))
  exact hi₁.compl.inter hi₂.compl

theorem threeLineageChangesBy_positive_horizon
    (husum : ∀ N, ∑ i, u N i = 1) {φ r η T : ℝ} (hφ : 0 < φ) (hr : 0 < r)
    (hη₀ : 0 ≤ η) (hT : 0 < T)
    (hwlim : Tendsto (fun N : ℕ => w N / N) atTop (𝓝 φ))
    (hρlim : Tendsto (fun N : ℕ => (N : ℝ) * ρ N) atTop (𝓝 r))
    (hc : Tendsto c atTop (𝓝 0))
    (hεpos : ∀ᶠ N in atTop, ε N ∈ Set.Ioc (0 : ℝ) 1)
    (hη : Tendsto (fun N : ℕ => 1 / ((N : ℝ) * c N)) atTop (𝓝 η)) :
    ∃ p > 0, ∀ᶠ N in atTop, p ≤ ((A N).pathLaw initialThree).real
      ((fun ω i => (ω i : TwoTypeLineageState N (Fin 3)).partition) ⁻¹'
        threeLineageChangesBy ⌊T / c N⌋₊) := by
  let s (N : ℕ) := (A N).P initialThree initialThree
  let p (N : ℕ) := threeLineageRareMass N (w N) (ρ N) (ε N)
  let R := 1 + 3 * η
  have hR : 0 < R := by dsimp [R]; positivity
  have hcpos : ∀ᶠ N in atTop, 0 < c N := by
    filter_upwards [eventually_ge_atTop 1, hεpos] with N hN he
    exact mul_pos (by exact_mod_cast (show 0 < N by omega)) he.1
  have hq := tendsto_twoType_three_selfExit w ρ ε hw hρ hε u hu₀ hu hc hεpos hη
  obtain ⟨P, hP, hp⟩ :=
    tendsto_threeLineageRareMass_div_positive w ρ ε hφ hr hwlim hρlim hc hεpos
  let Q := (1 - Real.exp (-(R * (T / 2)))) * (P / R)
  have hQ : 0 < Q := mul_pos
    (sub_pos.2 (Real.exp_lt_one_iff.2 (neg_lt_zero.mpr (mul_pos hR (half_pos hT)))))
    (div_pos hP hR)
  have hge := tendsto_geometric_opportunity_mass (s := s) (p := p)
    hcpos hc hR (by linarith : 0 ≤ T / 2) hq hp
  have huq : ∀ᶠ N in atTop, u N 0 ≠ 0 := by
    have ht := tendsto_twoTypeCountChain_stationary_nonquiet w ρ ε hw hρ hε u hu₀ hu
      hr.le husum hρlim hc
    filter_upwards [ht.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)]
      with N hN
    exact (ne_of_gt (by linarith : 0 < u N 0))
  refine ⟨Q / 2, by positivity, ?_⟩
  have hcsmall := hc.eventually_lt_const (show 0 < T / 6 by positivity)
  filter_upwards [eventually_ge_atTop 3, hcpos, hcsmall,
    huq, hge.eventually_const_lt (show Q / 2 < Q by linarith)] with N hN hcN hcsmall huN hmass
  let m := ⌊(T / 2) / c N⌋₊
  let x : TwoTypeLineageState N (Fin 3) := initialThree
  let z := threeLineageMark hN
  have hstart : z 0 = x := rfl
  have hexit : z 1 ≠ x := fun h =>
    midThree_partition_ne_initial hN (congrArg TwoTypeLineageState.partition h)
  have hWord : p N ≤ ∏ t ∈ range 3, (A N).P (z t) (z (t + 1)) := by
    have h := threeLineageRareMass_le_cylinder hN (w N) (ρ N) (ε N) (hw N) (hρ N) (hε N)
      (u N) (hu₀ N) (hu N) huN
    have hN' : 0 < N := by omega
    have hA : A N = chain hN' (w N) (ρ N) (ε N) (hw N) (hρ N) (hε N)
        ((twoTypeCountChain N (w N) (ρ N) (ε N) (hw N) (hρ N) (hε N)).stationaryReverse
          (u N) (hu₀ N) (hu N)) := by
      rw [twoTypeAugmentedChain, chainForAll, dite_eq_left hN']
    rw [← hA] at h
    change p N ≤ ((A N).pathLaw x).real {ω | ∀ i ≤ 3, ω i = z i} at h
    rw [(A N).pathLaw_real_cylinder, hstart, ite_eq_left rfl, one_mul] at h
    exact h
  let U : Set (ℕ → TwoTypeLineageState N (Fin 3)) :=
    ⋃ j : Fin m, {ω | ∀ t ≤ j.val + 3, ω t = FinChain.delayedExitWord x z j.val t}
  have hU := (A N).pathLaw_real_iUnion_delayedExitWord_cylinder x z hstart hexit
    (length := 3) (by omega) m
  have hcomp : (∑ j ∈ range m, s N ^ j * p N) ≤ ((A N).pathLaw x).real U := by
    rw [show ((A N).pathLaw x).real U = _ from hU]
    apply sum_le_sum
    intro j _
    exact mul_le_mul_of_nonneg_left hWord (pow_nonneg ((A N).nonneg x x) _)
  apply le_trans (le_trans hmass.le hcomp)
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro ω hω
  obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hω
  have hz₀ := (hj j.val (by omega)).trans (by
    simpa only [Nat.add_zero] using FinChain.delayedExitWord_add hstart j.val 0)
  have hz₁ := (hj (j.val + 1) (by omega)).trans (FinChain.delayedExitWord_add hstart j.val 1)
  have hz₂ := (hj (j.val + 2) (by omega)).trans (FinChain.delayedExitWord_add hstart j.val 2)
  have hfit : j.val + 2 ≤ ⌊T / c N⌋₊ := by
    apply Nat.le_floor
    have hjm : (j.val : ℝ) ≤ m := by exact_mod_cast j.isLt.le
    have hm : (m : ℝ) ≤ (T / 2) / c N := Nat.floor_le (by positivity)
    have hcB : (2 : ℝ) ≤ (T / 2) / c N := (le_div_iff₀ hcN).2 (by linarith)
    have htwo : (T / 2) / c N + (T / 2) / c N = T / c N := by ring
    change (m : ℝ) ≤ (T / 2) / ((N : ℝ) * ε N) at hm
    change (2 : ℝ) ≤ (T / 2) / ((N : ℝ) * ε N) at hcB
    change (T / 2) / ((N : ℝ) * ε N) + (T / 2) / ((N : ℝ) * ε N) =
      T / ((N : ℝ) * ε N) at htwo
    push_cast
    linarith
  refine ⟨j.val, hfit, ?_, ?_⟩
  · change (ω j.val).partition ≠ (ω (j.val + 1)).partition
    rw [hz₀, hz₁]
    exact (midThree_partition_ne_initial hN).symm
  · change (ω (j.val + 1)).partition ≠ (ω (j.val + 2)).partition
    rw [hz₁, hz₂]
    exact (endThree_partition_ne_mid hN).symm

end Rhone.Coalescent
