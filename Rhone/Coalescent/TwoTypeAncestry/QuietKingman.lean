/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.ScalingLimits.WrightFisherGenealogyLimit
public import Rhone.MarkovChain.TwoTypeAncestry.CountStationary

/-! # Neutral merger rates on the all-low transition in the two-type model -/

@[expose] public section

namespace Rhone.Coalescent

open Filter Finset Asymptotics ProbabilityTheory Rhone.MarkovChain
open scoped Topology

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem tendsto_wfModel_ancestralMatrix_mul_pop {π σ : Finpartition (univ : Finset α)}
    (hπσ : π ≠ σ) :
    Tendsto (fun N : ℕ => (N : ℝ) * (wfModel N).ancestralMatrix α π σ)
      atTop (𝓝 (partitionQ π σ)) := by
  have hpair : ∀ᶠ N : ℕ in atTop, (wfModel N).pairCoalProb = 1 / (N : ℝ) := by
    filter_upwards [eventually_ge_atTop 2] with N hN
    exact wfModel_pairCoalProb N hN
  have hNtop : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hthird : Tendsto (fun N : ℕ => (wfModel N).tripleCoalProb / (wfModel N).pairCoalProb)
      atTop (𝓝 0) := by
    refine tendsto_one_div_atTop_nhds_zero_nat.congr' ?_
    filter_upwards [eventually_ge_atTop 3, hpair] with N hN hp
    rw [hp, wfModel_tripleCoalProb N hN]
    have hNz : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    field_simp
  have herr := (mohle_expansion id wfModel α hNtop hthird π σ).tendsto_div_nhds_zero
  have ht := herr.const_add (partitionQ π σ)
  simp only [add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop 3, hpair] with N hN hp
  have hNz : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  dsimp
  rw [show (1 : Matrix _ _ ℝ) π σ = 0 by simp [hπσ], sub_zero, hp]
  field_simp
  ring

theorem tendsto_twoType_quiet_kingman_entry (ε : ℕ → ℝ) (η : ℝ)
    (hεpos : ∀ᶠ N in atTop, 0 < ε N)
    (hc : Tendsto (fun N : ℕ => (N : ℝ) * ε N) atTop (𝓝 0))
    (hη : Tendsto (fun N : ℕ => 1 / ((N : ℝ) * ((N : ℝ) * ε N))) atTop (𝓝 η))
    {π σ : Finpartition (univ : Finset α)} (hπσ : π ≠ σ) :
    Tendsto (fun N : ℕ => ((1 - ε N) ^ N * (wfModel N).ancestralMatrix α π σ) /
      ((N : ℝ) * ε N)) atTop (𝓝 (η * partitionQ π σ)) := by
  have hstay : Tendsto (fun N : ℕ => (1 - ε N) ^ N) atTop (𝓝 1) := by
    simpa using tendsto_choose_mul_pow_of_tendsto_mul_atTop 0 hc
  have ht := (hstay.mul hη).mul (tendsto_wfModel_ancestralMatrix_mul_pop hπσ)
  simp only [one_mul] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop 1, hεpos] with N hN he
  have hNz : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  field_simp [hNz, he.ne']

end Rhone.Coalescent
