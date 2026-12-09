/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.JumpProcesses.FiniteMeshPathLaw
public import Rhone.MarkovChain.JumpProcesses.FiniteRatePathLaw

/-! # Measurable coarsening support of compact finite-state paths -/

@[expose] public section

namespace Rhone.MarkovChain

open MeasureTheory Filter External.RandomTrees.Skorokhod

private theorem exists_skorokhodEval_at_right {T : ℝ} {S : Type*} [MetricSpace S]
    [DiscreteTopology S] (hT : 0 ≤ T) (p : D T S) (t : Set.Icc (0 : ℝ) T)
    {u : ℝ} (htu : (t : ℝ) < u) (huT : u ≤ T) :
    ∃ i : SkorokhodEvalIndex T, (t : ℝ) < (skorokhodEvalTime hT i : ℝ) ∧
      (skorokhodEvalTime hT i : ℝ) < u ∧ p (skorokhodEvalTime hT i) = p t := by
  obtain ⟨δ, hδ, hEq⟩ := exists_skorokhod_right_eq_on_interval p t
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (lt_min htu (lt_add_of_pos_right _ hδ))
  have hq0 : 0 ≤ (q : ℝ) := t.property.1.trans hq.le
  have hqT : (q : ℝ) ≤ T := (hq'.le.trans (min_le_left _ _)).trans huT
  let i : SkorokhodEvalIndex T := some ⟨q, hq0, hqT⟩
  exact ⟨i, hq, hq'.trans_le (min_le_left _ _),
    hEq _ hq (hq'.trans_le (min_le_right _ _))⟩

theorem measurableSet_skorokhod_monotone {T : ℝ} {S : Type*} [MetricSpace S] [Finite S]
    [Preorder S] [MeasurableSpace S] [BorelSpace S]
    [MeasurableSpace (D T S)] [BorelSpace (D T S)] (hT : 0 ≤ T) :
    MeasurableSet {p : D T S | Monotone (fun t : Set.Icc (0 : ℝ) T => p t)} := by
  let f := skorokhodEvalTime hT
  have he : {p : D T S | Monotone (fun t : Set.Icc (0 : ℝ) T => p t)} =
      ⋂ i : SkorokhodEvalIndex T, ⋂ j : SkorokhodEvalIndex T,
        {p : D T S | f i ≤ f j → p (f i) ≤ p (f j)} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    refine ⟨fun h i j hij => h hij, ?_⟩
    intro h s t hst
    change p s ≤ p t
    rcases lt_or_eq_of_le hst with hst' | rfl
    · obtain ⟨i, _, hi, his⟩ := exists_skorokhodEval_at_right hT p s hst' t.property.2
      rcases t.property.2.lt_or_eq with ht | ht
      · obtain ⟨j, hj, _, hjt⟩ := exists_skorokhodEval_at_right hT p t ht le_rfl
        simpa only [f, his, hjt] using h i j (hi.trans hj).le
      · have ht' : f none = t := Subtype.ext ht.symm
        have hj : f i ≤ f none := ht' ▸ (show f i ≤ t from hi.le)
        simpa only [ht', show p (f i) = p s from his] using h i none hj
    · exact le_rfl
  rw [he]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
  by_cases hij : f i ≤ f j
  · simp only [hij, true_implies]
    have hm : Measurable (fun p : D T S => (p (f i), p (f j))) :=
      (measurable_skorokhod_eval_finite _).prodMk (measurable_skorokhod_eval_finite _)
    exact hm (MeasurableSet.of_discrete (s := {z : S × S | z.1 ≤ z.2}))
  · simp [hij]

theorem RateChain.ae_pathProbabilityMeasure_monotone {A : Type*} [Fintype A]
    [DecidableEq A] [Preorder A] [MetricSpace A] [MeasurableSpace A] [BorelSpace A]
    {T : ℝ} [MeasurableSpace (D T A)] [BorelSpace (D T A)] (R : RateChain A)
    (x : A) (hT : 0 < T) (hQ : ∀ a b, ¬ a ≤ b → R.Q a b = 0) :
    ∀ᵐ p ∂(R.pathProbabilityMeasure x hT).toMeasure,
      Monotone (fun t : Set.Icc (0 : ℝ) T => p t) := by
  change ∀ᵐ q ∂(R.jumpHoldLaw x).map (R.uncappedJumpHoldPath hT id),
    Monotone (fun t : Set.Icc (0 : ℝ) T => q t)
  apply (ae_map_iff (R.measurable_uncappedJumpHoldPath hT id).aemeasurable
    (measurableSet_skorokhod_monotone hT.le)).mpr
  have hstep : ∀ᵐ p ∂R.jumpHoldLaw x, ∀ j, R.jumpChain.P (p.1 j) (p.1 (j + 1)) ≠ 0 := by
    unfold RateChain.jumpHoldLaw
    exact Measure.quasiMeasurePreserving_fst.ae (R.jumpChain.ae_pathLaw_step_ne_zero x)
  have hpos : ∀ᵐ p ∂R.jumpHoldLaw x, ∀ i, 0 < p.2 i := by
    unfold RateChain.jumpHoldLaw
    exact Measure.quasiMeasurePreserving_snd.ae ae_clockLaw_pos
  filter_upwards [hstep, hpos, R.ae_uncappedJumpHoldPath_observation x hT id]
    with p hp hpos ho
  have hmono : Monotone p.1 := by
    apply monotone_nat_of_le_succ
    intro j
    by_contra hj
    have hn : p.1 j ≠ p.1 (j + 1) := fun h => hj (le_of_eq h)
    unfold RateChain.jumpChain at hp
    have h := hp j
    change R.jumpMatrix (p.1 j) (p.1 (j + 1)) ≠ 0 at h
    simp [RateChain.jumpMatrix, hn, hQ _ _ hj] at h
  have htime : Monotone (R.holdArrival p) := fun _ _ h =>
    clockArrival_mono (fun j => (exponentialHold_pos (R.rate_nonneg _) (hpos j)).le) h
  intro s t hst
  obtain ⟨a, ha, has⟩ := ho s
  obtain ⟨b, hb, hbs⟩ := ho t
  change R.uncappedJumpHoldPath hT id p s ≤ R.uncappedJumpHoldPath hT id p t
  rw [has a ha, hbs b hb]
  obtain ⟨i, hi, hi', rfl⟩ := ha
  obtain ⟨j, hj, hj', rfl⟩ := hb
  apply hmono
  by_contra! hji
  exact hj'.not_ge ((htime (Nat.succ_le_of_lt hji)).trans
    (hi.trans (WithTop.coe_le_coe.mpr hst)))

end Rhone.MarkovChain
