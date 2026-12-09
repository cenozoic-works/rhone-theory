module

public import Rhone.Statistics.SelectionInference.TwoTimeTests
public import Rhone.Statistics.SelectionInference.TwoTimeWrightFisher
public import Rhone.Statistics.FourLineageCoalescentChains
public import Rhone.Statistics.ObservationChannel.MeasureChannel
public import Rhone.Statistics.ObservationChannel.MeasurementDesign

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section

namespace Rhone.Palomar.TwoTimeWFSelectionCompleteness

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix NNReal ProbabilityTheory
open Rhone.Coalescent
open Rhone.Coalescent.IslandPairSurvivalRecovery
open Rhone.Statistics.ObservationChannel
open Rhone.Statistics.FourLineageCoalescentChains
open Rhone.Statistics.SelectionInference.TwoTimeTests
open Rhone.Statistics.SelectionInference.TwoTimeWrightFisher
open Rhone.Statistics.DependenceBudget
open Rhone.Statistics.Identifiability

/-- Eight-state generator matrix of the symmetric two-island four-leaf coalescent CTMC on
`Fin 8`, indexed in order `(s4_40, s4_31, s4_22, s3_30, s3_21_in, s3_21_out, absBal, absCat)`.
Source: notohara1990; wakeley2009; mazet_rodriguez_chikhi2015. -/
def islandGenMatrix (M : ℝ) : Matrix (Fin 8) (Fin 8) ℝ := fun i j =>
  match i.val, j.val with
  | 0, 0 => -(4 * M + 6)
  | 0, 1 => 4 * M
  | 0, 3 => 6
  | 1, 1 => -(4 * M + 3)
  | 1, 2 => 3 * M
  | 1, 0 => M
  | 1, 4 => 3
  | 2, 2 => -(4 * M + 2)
  | 2, 1 => 4 * M
  | 2, 5 => 2
  | 3, 3 => -(3 * M + 3)
  | 3, 5 => M
  | 3, 4 => 2 * M
  | 3, 6 => 1
  | 3, 7 => 2
  | 4, 4 => -(2 * M + 1)
  | 4, 5 => M
  | 4, 3 => M
  | 4, 7 => 1
  | 5, 5 => -(3 * M + 1)
  | 5, 3 => M
  | 5, 4 => 2 * M
  | 5, 6 => 1
  | _, _ => 0

scoped instance instMeasurableSpaceOptionFin2 : MeasurableSpace (Option (Fin 2)) := ⊤

private def islandStateOfFin (i : Fin 8) : IslandCTMCState :=
  match i.val with
  | 0 => .s4_40
  | 1 => .s4_31
  | 2 => .s4_22
  | 3 => .s3_30
  | 4 => .s3_21_in
  | 5 => .s3_21_out
  | 6 => .absBal
  | _ => .absCat

private def finOfIslandState : IslandCTMCState → Fin 8
  | .s4_40 => 0
  | .s4_31 => 1
  | .s4_22 => 2
  | .s3_30 => 3
  | .s3_21_in => 4
  | .s3_21_out => 5
  | .absBal => 6
  | .absCat => 7

private def islandStateEquiv : Fin 8 ≃ IslandCTMCState where
  toFun := islandStateOfFin
  invFun := finOfIslandState
  left_inv := fun i => by fin_cases i <;> rfl
  right_inv := fun s => by cases s <;> rfl

private lemma islandGenMatrix_eq (M : ℝ) (i j : Fin 8) :
    islandGenMatrix M i j = islandGenerator M (islandStateEquiv i) (islandStateEquiv j) := by
  fin_cases i <;> fin_cases j <;> rfl

private lemma islandGenMatrix_mulVec_zero_iff (M : ℝ) (h : Fin 8 → ℝ) :
    islandGenMatrix M *ᵥ h = 0 ↔
      islandGenerator M *ᵥ (h ∘ islandStateEquiv.symm) = 0 := by
  have happly : ∀ i : Fin 8,
      (islandGenMatrix M *ᵥ h) i =
        (islandGenerator M *ᵥ (h ∘ islandStateEquiv.symm)) (islandStateEquiv i) := by
    intro i
    change ∑ j : Fin 8, islandGenMatrix M i j * h j =
      ∑ s : IslandCTMCState,
        islandGenerator M (islandStateEquiv i) s * h (islandStateEquiv.symm s)
    rw [← Equiv.sum_comp islandStateEquiv]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [islandGenMatrix_eq, Equiv.symm_apply_apply]
  constructor
  · intro hz
    funext s
    have hi := congrFun hz (islandStateEquiv.symm s)
    rw [happly, Equiv.apply_symm_apply] at hi
    exact hi
  · intro hz
    funext i
    rw [happly]
    exact congrFun hz (islandStateEquiv i)

private lemma castFinLaw_eq_rec {a b : ℕ} (h : a = b) (μ : Law (Fin (a + 1))) :
    Rhone.Statistics.ObservationChannel.MeasurementDesign.castFinLaw h μ = h ▸ μ := by
  subst h
  apply law_ext
  intro i
  rfl

private lemma killedPairKernel_ext {k₁ k₂ : Rhone.Statistics.ObservationChannel.MeasurementDesign.KilledPairKernel}
    (h : k₁.A = k₂.A) : k₁ = k₂ := by
  cases k₁
  cases k₂
  simp only at h
  subst h
  rfl

end Rhone.Palomar.TwoTimeWFSelectionCompleteness

end
