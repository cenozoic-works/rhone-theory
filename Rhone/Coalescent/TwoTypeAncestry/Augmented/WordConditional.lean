/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.TwoTypeAncestry.Augmented.BackwardChain
public import Rhone.MarkovChain.JumpProcesses.ConditionedCountPrefix
public import Rhone.MarkovChain.JumpProcesses.ExcursionWordReversal
public import Rhone.MarkovChain.JumpProcesses.QuietExcursionWordMixture

/-! # Conditional excursion words in the finite augmented candidate -/

@[expose] public section

namespace Rhone.MarkovChain.TwoTypeAugmented

open MeasureTheory ProbabilityTheory Finset TwoTypeLineageState

variable {N : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
  (hN : 0 < N) (w ρ ε : ℝ) (hw : 0 ≤ w)
  (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (hε : ε ∈ Set.Icc (0 : ℝ) 1)

noncomputable def conditionalKernel (j : Fin (N + 1)) (x y : TwoTypeLineageState N α) : ℝ :=
  (conditionalRow hN w ρ ε hw hρ hε j x).real {y}

theorem conditionalKernel_row_sum (j : Fin (N + 1)) (x : TwoTypeLineageState N α) :
    ∑ y, conditionalKernel hN w ρ ε hw hρ hε j x y = 1 := by
  unfold conditionalKernel
  rw [sum_measureReal_singleton univ, Finset.coe_univ, probReal_univ]

theorem conditionalKernel_zero_off (j : Fin (N + 1)) (x y : TwoTypeLineageState N α)
    (h : y.count ≠ j) : conditionalKernel hN w ρ ε hw hρ hε j x y = 0 := by
  unfold conditionalKernel conditionalRow
  rw [map_measureReal_apply (measurable_of_countable _) (measurableSet_singleton _)]
  suffices hp : assignmentOutput j x ⁻¹' ({y} : Set (TwoTypeLineageState N α)) = ∅ by
    rw [hp, measureReal_empty]
  apply Set.eq_empty_iff_forall_notMem.2
  intro a ha
  exact h ((congrArg TwoTypeLineageState.count (Set.mem_singleton_iff.1 ha)).symm)

def indexedJourney (v : ExcursionWord) : ℕ → Fin (N + 1) :=
  fun k => ⟨min (v.journey k) N, Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem indexedJourney_ends_zero (v : ExcursionWord) :
    indexedJourney (N := N) v (v.length + 1) = 0 := by
  apply Fin.ext
  change min (v.journey (v.length + 1)) N = 0
  rw [ExcursionWord.journey_end]
  exact min_eq_left (Nat.zero_le _)

open DiscreteProcess in
theorem excursionWordEntry_eq_countPrefixMass
    (C : FinChain (Fin (N + 1))) (π σ : Finpartition (univ : Finset α)) (v : ExcursionWord)
    (hvalid : ∀ k ≤ v.length + 1, v.journey k ≤ N)
    (hpossible : ((chain hN w ρ ε hw hρ hε C).pathLaw (quiet π)).real
      (shiftedCount (fun s => s.count.val) ⁻¹' v.event) ≠ 0) :
    excursionWordEntry ((chain hN w ρ ε hw hρ hε C).pathLaw (quiet π))
      (fun s => s.count.val) (quiet σ) v =
    FinChain.countPrefixMass (conditionalKernel hN w ρ ε hw hρ hε)
      (indexedJourney v) (quiet π) (v.length + 1) (quiet σ) := by
  let A := chain (α := α) hN w ρ ε hw hρ hε C
  let z : ℕ → Fin (N + 1) := indexedJourney v
  let t := v.length + 1
  let W : Set (ℕ → TwoTypeLineageState N α) := shiftedCount (fun s => s.count.val) ⁻¹' v.event
  let B : Set (ℕ → TwoTypeLineageState N α) := {ω | ω 0 = quiet π}
  let K := conditionalKernel (α := α) hN w ρ ε hw hρ hε
  have hfact (x y : TwoTypeLineageState N α) :
      A.P x y = C.P x.count y.count * K y.count x y := rfl
  have hstart := A.toProcess.map_eval_zero (quiet π : TwoTypeLineageState N α)
  have hnull : (A.pathLaw (quiet π : TwoTypeLineageState N α)) Bᶜ = 0 := by
    change (A.toProcess.pathLaw (quiet π : TwoTypeLineageState N α))
      ((fun ω => ω 0) ⁻¹' ({quiet π} : Set (TwoTypeLineageState N α))ᶜ) = 0
    rw [← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton _).compl,
      hstart, Measure.dirac_apply' _ (measurableSet_singleton _).compl]
    simp
  have hz (k : ℕ) (hk : k ≤ t) : (z k).val = v.journey k :=
    min_eq_left (hvalid k hk)
  have hz0 : z 0 = 0 := Fin.ext (min_eq_left (Nat.zero_le _))
  have hsplit {ω : ℕ → TwoTypeLineageState N α} (hω : ω ∈ B) :
      (ω ∈ W ↔ ∀ i ≤ t, (ω i).count = z i) := by
    constructor
    · intro h i hi
      cases i with
      | zero =>
        change ω 0 = quiet π at hω
        rw [hω, quiet_count, hz0]
      | succ i =>
        apply Fin.ext
        rw [hz (i + 1) hi]
        exact h i (Nat.le_of_succ_le_succ hi)
    · intro h i hi
      have hi' : i + 1 ≤ t := Nat.succ_le_succ hi
      exact (congrArg Fin.val (h (i + 1) hi')).trans (hz (i + 1) hi')
  let V : Set (ℕ → TwoTypeLineageState N α) := {ω | ∀ i ≤ t, (ω i).count = z i}
  let E : Set (ℕ → TwoTypeLineageState N α) := {ω | ω t = quiet σ}
  have hWV : W ∩ B = V ∩ B := by
    ext ω
    exact and_congr_left fun h => hsplit h
  have hden : (A.pathLaw (quiet π)).real W = ∏ i ∈ range t, C.P (z i) (z (i + 1)) := by
    have he : (A.pathLaw (quiet π)).real W = (A.pathLaw (quiet π)).real V :=
      congrArg ENNReal.toReal ((measure_inter_conull (s := W) hnull).symm.trans
        ((congrArg (A.pathLaw (quiet π)) hWV).trans (measure_inter_conull (s := V) hnull)))
    rw [he]
    exact A.pathLaw_real_countPrefix_projection count C.P K hfact
      (conditionalKernel_zero_off hN w ρ ε hw hρ hε)
      (conditionalKernel_row_sum hN w ρ ε hw hρ hε) z (quiet π) hz0.symm t
  have hnum : (A.pathLaw (quiet π)).real (W ∩ E) =
      (∏ i ∈ range t, C.P (z i) (z (i + 1))) *
        FinChain.countPrefixMass K z (quiet π) t (quiet σ) := by
    have hI : (W ∩ E) ∩ B = (V ∩ E) ∩ B := by
      ext ω
      simp only [Set.mem_inter_iff]
      exact and_congr_left fun h => and_congr_left fun _ => hsplit h
    have he : (A.pathLaw (quiet π)).real (W ∩ E) = (A.pathLaw (quiet π)).real (V ∩ E) :=
      congrArg ENNReal.toReal ((measure_inter_conull (s := W ∩ E) hnull).symm.trans
        ((congrArg (A.pathLaw (quiet π)) hI).trans (measure_inter_conull (s := V ∩ E) hnull)))
    rw [he]
    exact A.pathLaw_real_countPrefix_factor count C.P K hfact
      (conditionalKernel_zero_off hN w ρ ε hw hρ hε) z (quiet π) hz0.symm t (quiet σ)
  change (A.pathLaw (quiet π)).real (W ∩ E) / (A.pathLaw (quiet π)).real W = _
  rw [hnum, hden]
  have hne : (∏ i ∈ range t, C.P (z i) (z (i + 1))) ≠ 0 := hden ▸ hpossible
  exact mul_div_cancel_left₀ _ hne

end Rhone.MarkovChain.TwoTypeAugmented
