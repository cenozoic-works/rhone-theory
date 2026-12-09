/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.OverlappingGenerations.StructuredPartialReplacementEffective
public import Rhone.MarkovChain.LumpingTrajectory
public import Rhone.MarkovChain.Cannings.AbsorptionClock
public import Rhone.Coalescent.CanningsInbreedingEffective

/-! # Fixation and absorption in finite neutral partial replacement -/

@[expose] public section

namespace Rhone.MarkovChain.GlobalPartialReplacement

open MeasureTheory Finset
open scoped ENNReal

variable {M B : ℕ}

theorem partialReplacement_clock_pos (hM : 2 ≤ M) (hB : 1 ≤ B ∧ B ≤ M) :
    0 < EffectiveSpectrum.prC M B := by
  have h2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have h1 : (1 : ℝ) ≤ B := by exact_mod_cast hB.1
  have hle : (B : ℝ) ≤ M := by exact_mod_cast hB.2
  unfold EffectiveSpectrum.prC
  exact div_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by positivity) (by linarith))

theorem partialReplacement_nonDegenerate (hM : 2 ≤ M) (hB : 1 ≤ B ∧ B ≤ M) :
    (model (by omega : 0 < M) hB.2).NonDegenerate := by
  let m := model (by omega : 0 < M) hB.2
  let k : Fin M := ⟨0, by omega⟩
  have hc := partialReplacement_clock_pos hM hB
  rw [← pair_clock hM hB.2, m.pairCoalProb_eq_offspringVariance k] at hc
  have hden : (2 : ℝ) ≤ M := by exact_mod_cast hM
  apply (m.nonDegenerate_iff_offspringVariance_pos k).2
  by_contra! h
  exact hc.not_ge (div_nonpos_of_nonpos_of_nonneg h (by linarith))

theorem partialReplacement_fixation (hM : 2 ≤ M) (hB : 1 ≤ B ∧ B ≤ M) (i : Fin (M + 1)) :
    ((model (by omega : 0 < M) hB.2).countChain.pathLaw i).real
        {ω | ∃ t, ω t = Fin.last M} = (i : ℝ) / M :=
  (model (by omega : 0 < M) hB.2).fixation_real_of_nonDegenerate (by omega)
    (partialReplacement_nonDegenerate hM hB) i

theorem partialReplacement_fixation_spec (hM : 2 ≤ M) (hB : 1 ≤ B ∧ B ≤ M) :
    FixationProbSpec (model (by omega : 0 < M) hB.2).countChain {Fin.last M} {0} :=
  fixation_of_boundary (by omega) (canningsChain_absorbing _)
    ((model (by omega : 0 < M) hB.2).countChain_reaches (partialReplacement_nonDegenerate hM hB))

theorem partialReplacement_mean_absorption_spec (hM : 2 ≤ M) (hB : 1 ≤ B ∧ B ≤ M) :
    MeanTimeSpec (model (by omega : 0 < M) hB.2).countChain (fixationBoundary M) :=
  fixation_time_mean_cannings_neutral _ (partialReplacement_nonDegenerate hM hB)

theorem partialReplacement_mean_absorption_bounds (hM : 2 ≤ M) (hB : 1 ≤ B ∧ B ≤ M)
    (i : Fin (M + 1)) :
    ((M : ℝ) - 1) * (model (by omega : 0 < M) hB.2).countChain.absorbTime (fixationBoundary M) i ≤
      ((i : ℝ) * ((M : ℝ) - i)) / EffectiveSpectrum.prC M B ∧
    ((i : ℝ) * ((M : ℝ) - i)) / EffectiveSpectrum.prC M B ≤
      ((M : ℝ) ^ 2 / 4) * (model (by omega : 0 < M) hB.2).countChain.absorbTime
        (fixationBoundary M) i := by
  let m := model (by omega : 0 < M) hB.2
  let k : Fin M := ⟨0, by omega⟩
  have hclock := (m.pairCoalProb_eq_offspringVariance k).symm.trans (pair_clock hM hB.2)
  simpa only [hclock] using
    m.countChain_absorbTime_clock hM (partialReplacement_nonDegenerate hM hB) k i

variable [MeasurableSpace (Fin M → Bool)] [DiscreteMeasurableSpace (Fin M → Bool)]

theorem partialReplacement_physical_pooled_path (hM : 0 < M) (hB : B ≤ M) (x : Fin M → Bool) :
    ((rosterChain hM hB).pathLaw x).map (fun ω t => pooledCount (ω t)) =
      (model hM hB).countChain.pathLaw (pooledCount x) :=
  (roster_lumps_count hM hB).map_pathLaw x

theorem partialReplacement_physical_fixation (hM : 2 ≤ M) (hB : 1 ≤ B ∧ B ≤ M) (x : Fin M → Bool) :
    ((rosterChain (by omega : 0 < M) hB.2).pathLaw x).real
        {ω | ∃ t, pooledCount (ω t) = Fin.last M} = (pooledCount x : ℝ) / M := by
  let hpos : 0 < M := by omega
  have hE : MeasurableSet {ω : ℕ → Fin (M + 1) | ∃ t, ω t = Fin.last M} := by
    simpa only [mem_singleton] using (measurableSet_enter_finset {Fin.last M})
  exact ((roster_lumps_count hpos hB.2).pathLaw_real_preimage x hE).trans
    (partialReplacement_fixation hM hB (pooledCount x))

theorem partialReplacement_physical_mean_absorption (hM : 2 ≤ M) (hB : 1 ≤ B ∧ B ≤ M)
    (x : Fin M → Bool) :
    ∫⁻ ω, (hitTime (fixationBoundary M) (fun t => pooledCount (ω t)) : ℝ≥0∞)
        ∂((rosterChain (by omega : 0 < M) hB.2).pathLaw x) =
      ENNReal.ofReal ((model (by omega : 0 < M) hB.2).countChain.absorbTime
        (fixationBoundary M) (pooledCount x)) := by
  let hpos : 0 < M := by omega
  let F (ω : ℕ → Fin M → Bool) (t : ℕ) := pooledCount (ω t)
  have hF : Measurable F := measurable_pi_iff.2 fun t =>
    (Measurable.of_discrete (f := pooledCount)).comp (measurable_pi_apply t)
  have hh := aemeasurable_hitTime (canningsChain_absorbing (model hpos hB.2)) (pooledCount x)
  rw [← partialReplacement_physical_pooled_path hpos hB.2 x] at hh
  change ∫⁻ ω, (hitTime (fixationBoundary M) (F ω) : ℝ≥0∞)
    ∂((rosterChain hpos hB.2).pathLaw x) = _
  rw [← lintegral_map' hh hF.aemeasurable, partialReplacement_physical_pooled_path hpos hB.2]
  exact (partialReplacement_mean_absorption_spec hM hB).1 (pooledCount x)

end Rhone.MarkovChain.GlobalPartialReplacement
