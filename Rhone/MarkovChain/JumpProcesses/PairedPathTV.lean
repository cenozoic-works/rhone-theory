/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.JumpProcesses.CoupledPathTV
public import Rhone.MarkovChain.JumpProcesses.PairedRateChainCoupling

/-! # Compact path total variation bounded by the larger residual row rate -/

@[expose] public section

namespace Rhone.MarkovChain.RateChain

open MeasureTheory Finset Rhone.Probability External.RandomTrees.Skorokhod
open scoped ENNReal

variable {S : Type*} [Fintype S] [DecidableEq S] [MetricSpace S]
  [MeasurableSpace S] [DiscreteMeasurableSpace S]
  {T : ℝ} [MeasurableSpace (D T S)] [BorelSpace (D T S)]
  [MeasurableSpace (D T (S × S))] [BorelSpace (D T (S × S))]

theorem path_eventTV_le_of_coupling (A B : RateChain S) (R : RateChain (S × S))
    (hR₁ : R.Lumps Prod.fst A) (hR₂ : R.Lumps Prod.snd B)
    (a : S) (hT : 0 < T) {δ : ℝ} (hδ₀ : 0 ≤ δ)
    (hδ : ∀ x, (∑ q with q.1 ≠ q.2, R.Q (x, x) q) ≤ δ) :
    eventTV (A.pathProbabilityMeasure a hT : Measure (D T S))
      (B.pathProbabilityMeasure a hT : Measure (D T S)) ≤
        ENNReal.ofReal (1 - Real.exp (-δ * T)) := by
  classical
  let C : Finset (S × S) := univ.filter (fun p => p.1 = p.2)
  have hC (p : S × S) : p ∈ C ↔ p.1 = p.2 := by simp [C]
  have hc : ∀ p ∈ C, ∑ q ∈ univ \ C, R.Q p q ≤ δ := by
    rintro ⟨x, y⟩ hp
    have he : x = y := (hC _).1 hp
    subst y
    have hs : univ \ C = (univ : Finset (S × S)).filter (fun q => q.1 ≠ q.2) := by
      ext q
      simp [hC]
    rw [hs]
    exact hδ x
  let M : Measure (D T (S × S)) := R.pathProbabilityMeasure (a, a) hT
  let F : D T (S × S) → D T S := skorokhodStateMap continuous_fst
  let G : D T (S × S) → D T S := skorokhodStateMap continuous_snd
  let E := {p : D T (S × S) | ∀ t, p t ∈ C}
  have hF : Measurable F := (continuous_skorokhodStateMap_finite hT.le Prod.fst).measurable
  have hG : Measurable G := (continuous_skorokhodStateMap_finite hT.le Prod.snd).measurable
  have hmapF : M.map F = (A.pathProbabilityMeasure a hT : Measure (D T S)) :=
    hR₁.map_uncappedJumpHoldPath hT (a, a)
  have hmapG : M.map G = (B.pathProbabilityMeasure a hT : Measure (D T S)) :=
    hR₂.map_uncappedJumpHoldPath hT (a, a)
  let : IsProbabilityMeasure M := inferInstanceAs
    (IsProbabilityMeasure (R.pathProbabilityMeasure (a, a) hT).toMeasure)
  have hE : MeasurableSet E ∧ ENNReal.ofReal (Real.exp (-δ * T)) ≤ M E :=
    R.path_staysIn_measurable_and_bound C hT hδ₀ hc ((hC _).2 rfl)
  have hsub : {p | F p ≠ G p} ⊆ Eᶜ := by
    intro p hp hpe
    apply hp
    apply External.RandomTrees.Skorokhod.ext
    intro t
    change (p t).1 = (p t).2
    exact (hC _).1 (hpe t)
  rw [← hmapF, ← hmapG]
  apply coupling_inequality_of_bound M F G hF hG
  calc
    _ ≤ M Eᶜ := measure_mono hsub
    _ = 1 - M E := prob_compl_eq_one_sub hE.1
    _ ≤ 1 - ENNReal.ofReal (Real.exp (-δ * T)) := tsub_le_tsub_left hE.2 _
    _ = _ := by rw [ENNReal.ofReal_sub _ (Real.exp_pos _).le, ENNReal.ofReal_one]

theorem path_eventTV_le_of_pairedResidualRate (A B : RateChain S) (a : S) (hT : 0 < T)
    {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ : ∀ x, pairedResidualRate A B x ≤ δ) :
    eventTV (A.pathProbabilityMeasure a hT : Measure (D T S))
      (B.pathProbabilityMeasure a hT : Measure (D T S)) ≤
        ENNReal.ofReal (1 - Real.exp (-δ * T)) := by
  apply path_eventTV_le_of_coupling A B (A.pairedCoupled B)
    (A.pairedCoupled_lumps_fst B) (A.pairedCoupled_lumps_snd B) a hT hδ₀
  intro x
  rw [pairedCoupled_disagreement_rate]
  exact hδ x

end Rhone.MarkovChain.RateChain
