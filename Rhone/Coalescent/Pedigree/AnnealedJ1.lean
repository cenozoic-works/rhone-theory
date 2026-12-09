/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Pedigree.QuenchedKingman
public import Rhone.MarkovChain.JumpProcesses.UncappedJointHorizonRelabel

/-! # Annealed Wright–Fisher compact path convergence for Mendelian samples -/

@[expose] public section

namespace Rhone.Coalescent.PedigreeConditioning

open MeasureTheory Filter Topology Rhone.MarkovChain Finset Asymptotics
open External.RandomTrees.Skorokhod

variable {A : Type*} [Fintype A] [DecidableEq A]

abbrev MendelPartition (A : Type*) [Fintype A] [DecidableEq A] :=
  Finpartition (univ : Finset A)

noncomputable def mendelKingmanStep (A : Type*) [Fintype A] (m : ℕ) : ℝ :=
  1 / ((2 * (m + Fintype.card A + 1) : ℕ) : ℝ)

noncomputable def mendelKingmanWFChain (A : Type*) [Fintype A] [DecidableEq A] (m : ℕ) :
    FinChain (MendelPartition A) :=
  (wfModel (2 * (m + Fintype.card A + 1))).ancestralChain A (by omega)

theorem tendsto_wfModel_ancestral_scaled_generator (K : ℕ → ℕ)
    (hK : Tendsto (fun m => (K m : ℝ)) atTop atTop) :
    Tendsto (fun m => fun π σ : MendelPartition A =>
      ((wfModel (K m)).ancestralMatrix A π σ - if π = σ then 1 else 0) /
        (1 / (K m : ℝ))) atTop (𝓝 (partitionChain A).Q) := by
  have hPair : ∀ᶠ m in atTop, (wfModel (K m)).pairCoalProb = 1 / (K m : ℝ) := by
    filter_upwards [hK.eventually_ge_atTop 3] with m hm
    have hm' : 3 ≤ K m := by exact_mod_cast hm
    exact wfModel_pairCoalProb (K m) (by omega)
  have hRatio : Tendsto (fun m => (wfModel (K m)).tripleCoalProb /
      (wfModel (K m)).pairCoalProb) atTop (𝓝 0) := by
    have hInv : Tendsto (fun m => 1 / (K m : ℝ)) atTop (𝓝 0) :=
      hK.inv_tendsto_atTop.congr fun m => by simp [one_div]
    refine hInv.congr' ?_
    filter_upwards [hPair, hK.eventually_ge_atTop 3] with m hm h₃
    have h₀ : (K m : ℝ) ≠ 0 := by linarith
    rw [wfModel_tripleCoalProb _ (by exact_mod_cast h₃), hm]
    field_simp
  apply tendsto_pi_nhds.mpr
  intro π
  apply tendsto_pi_nhds.mpr
  intro σ
  have h := (mohle_expansion K (fun m => wfModel (K m)) A hK hRatio π σ).tendsto_div_nhds_zero
  have h₀ := h.const_add (partitionQ π σ)
  simp only [add_zero] at h₀
  refine h₀.congr' ?_
  filter_upwards [hPair, hK.eventually_ge_atTop 3] with m hm hb
  have hN₀ : (K m : ℝ) ≠ 0 := by linarith
  change partitionQ π σ + ((wfModel (K m)).ancestralMatrix A π σ -
    (1 : Matrix _ _ ℝ) π σ - (wfModel (K m)).pairCoalProb * partitionQ π σ) /
      (wfModel (K m)).pairCoalProb = _
  rw [Matrix.one_apply, hm]
  field_simp
  ring

omit [DecidableEq A] in
theorem mendelKingmanStep_pos (m : ℕ) : 0 < mendelKingmanStep A m := by
  unfold mendelKingmanStep
  positivity

omit [DecidableEq A] in
theorem tendsto_mendelKingmanStep_zero : Tendsto (mendelKingmanStep A) atTop (𝓝 0) := by
  have hK : Tendsto (fun m : ℕ => ((2 * (m + Fintype.card A + 1) : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (f := id) (fun m => by dsimp [id]; omega) tendsto_id)
  exact hK.inv_tendsto_atTop.congr fun m => by
    change ((2 * (m + Fintype.card A + 1) : ℕ) : ℝ)⁻¹ = mendelKingmanStep A m
    rw [mendelKingmanStep, one_div]

section Path

local notation "S" => MendelPartition A

theorem tendstoInDistribution_mendelKingmanWFGrid
    [MetricSpace (MendelPartition A)] [SecondCountableTopology (MendelPartition A)]
    [MeasurableSpace (MendelPartition A)] [DiscreteMeasurableSpace (MendelPartition A)]
    [BorelSpace (MendelPartition A)] {T : ℝ} (hT : 0 < T)
    [MeasurableSpace (D T S)] [BorelSpace (D T S)] :
    TendstoInDistribution (fun m => integerGridPath (mendelKingmanStep A m) hT) atTop
      ((partitionChain A).uncappedJumpHoldPath hT id)
      (fun m => (mendelKingmanWFChain A m).pathLaw ⊥)
      ((partitionChain A).jumpHoldLaw ⊥) := by
  let K (m : ℕ) := 2 * (m + Fintype.card A + 1)
  have hK : Tendsto (fun m => (K m : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (f := id) (fun m => by dsimp [K, id]; omega) tendsto_id)
  have hgen := tendsto_wfModel_ancestral_scaled_generator (A := A) K hK
  change Tendsto (fun m => fun π σ : S =>
    (((mendelKingmanWFChain A m).P π σ) - if π = σ then 1 else 0) / mendelKingmanStep A m)
      atTop (𝓝 (partitionChain A).Q) at hgen
  let : MeasurableSpace (Unit → D T S) := borel _
  let : BorelSpace (Unit → D T S) := ⟨rfl⟩
  have h := tendstoInDistribution_integerGridPath_family_uncapped_of_finite
    (fun _ : Unit => T) (fun _ => hT) (Eventually.of_forall (mendelKingmanStep_pos (A := A)))
    (tendsto_mendelKingmanStep_zero (A := A)) hgen (⊥ : S) id
  exact h.continuous_comp (g := fun p : Unit → D T S => p ()) (continuous_apply _)

end Path

end Rhone.Coalescent.PedigreeConditioning
