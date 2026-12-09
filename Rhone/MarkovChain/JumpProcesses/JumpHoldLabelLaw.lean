/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.JumpProcesses.JumpHoldObservations

/-! # Observable cylinder probabilities of the finite-horizon coarsening path -/

@[expose] public section

noncomputable section

namespace Rhone.MarkovChain.RateChain

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Finset Filter Topology Function
open External.RandomTrees.Skorokhod

variable {A : Type*} [Fintype A] [DecidableEq A] [MeasurableSpace A]
  [DiscreteMeasurableSpace A] (R : RateChain A)

open Classical in
theorem jumpHoldLaw_real_finiteJumpHoldPath_label_cylinder
    {B S : Type*} [PartialOrder B] [TopologicalSpace S]
    (rank : A → B) (hQ : ∀ a b, a ≠ b → R.Q a b ≠ 0 → rank a < rank b)
    (x : A) {T : ℝ} (hT : 0 < T) {k : ℕ} (hk : Fintype.card A ≤ k + 1) (label : A → S)
    {m : ℕ} (v : Fin (m + 1) → Set.Icc (0 : ℝ) T) (hv : Monotone v) (z : Fin (m + 1) → S) :
    (R.jumpHoldLaw x).real {p | ∀ i, R.finiteJumpHoldPath (k := k) hT label p (v i) = z i} =
      ∑ c : {c : Fin (m + 1) → A // ∀ i, label (c i) = z i},
        R.semigroup (v 0 : ℝ) x (c.val 0) *
          ∏ i : Fin m, R.semigroup ((v i.succ : ℝ) - v i.castSucc)
            (c.val i.castSucc) (c.val i.succ) := by
  let μ := R.jumpHoldLaw x
  let C := {c : Fin (m + 1) → A // ∀ i, label (c i) = z i}
  let D (c : C) := {p | ∀ i, R.holdObservation p (v i : ℝ) (c.val i)}
  have hDm (c : C) : MeasurableSet (D c) := by
    dsimp only [D]
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => R.measurableSet_holdObservation _ _
  have hPos : ∀ᵐ p ∂μ, ∀ j, 0 < p.2 j := by
    unfold μ jumpHoldLaw
    exact quasiMeasurePreserving_snd.ae ae_clockLaw_pos
  have hDis : Pairwise (AEDisjoint μ on D) := by
    intro c d hcd
    change μ (D c ∩ D d) = 0
    have hAvoid : ∀ᵐ p ∂μ, p ∉ D c ∩ D d := by
      filter_upwards [hPos] with p hp
      intro h
      have hc : p ∈ D c := h.1
      have hd : p ∈ D d := h.2
      exact hcd (Subtype.ext (funext fun i =>
        R.holdObservation_unique p hp (hc i) (hd i)))
    simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.mp hAvoid
  have hEq : {p | ∀ i, R.finiteJumpHoldPath (k := k) hT label p (v i) = z i} =ᵐ[μ]
      ⋃ c : C, D c := by
    filter_upwards [R.ae_finiteJumpHoldPath_observation rank hQ x hT hk label] with p hp
    apply propext
    constructor
    · intro h
      have hc (i : Fin (m + 1)) : ∃ a, R.holdObservation p (v i : ℝ) a ∧ label a = z i := by
        obtain ⟨a, ha, hEval⟩ := hp (v i)
        exact ⟨a, ha, (hEval a ha).symm.trans (h i)⟩
      choose c hc hcz using hc
      exact Set.mem_iUnion.mpr ⟨⟨c, hcz⟩, hc⟩
    · intro h
      obtain ⟨c, hc⟩ := Set.mem_iUnion.mp h
      intro i
      obtain ⟨_, _, hEval⟩ := hp (v i)
      exact (hEval _ (hc i)).trans (c.property i)
  have heq : μ.real (⋃ c : C, D c) = ∑ c : C, μ.real (D c) := by
    rw [Measure.real, measure_iUnion₀ hDis (fun c => (hDm c).nullMeasurableSet),
      tsum_fintype, ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
    rfl
  change μ.real _ = _
  rw [measureReal_congr hEq, heq]
  refine sum_congr rfl fun c _ => ?_
  have hM : Monotone (fun i => (v i : ℝ)) := fun _ _ hij => hv hij
  exact R.jumpHoldLaw_real_holdObservation_cylinder (fun i => (v i : ℝ))
    (v 0).property.1 hM c.val x

end Rhone.MarkovChain.RateChain
