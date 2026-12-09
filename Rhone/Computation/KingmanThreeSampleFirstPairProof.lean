/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.SmcPrime.KingmanOneStepMarkLaw
public import Rhone.Coalescent.FiniteIntervalGenealogy.Genealogy

/-! # Three-sample first-pair oracle from the actual event kernel -/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset
open Rhone.Coalescent.SmcPrime Rhone.Coalescent.IntervalProcess
open Rhone.Coalescent.SmcSupport
open scoped ENNReal
namespace Rhone.Computation.KingmanThreeSampleFirstPair

def threePairs : Finset (ℕ × ℕ) := {(0, 1), (0, 2), (1, 2)}

theorem pairSet_three : kingmanPairSet 3 = (threePairs : Set (ℕ × ℕ)) := by
  ext p
  rcases p with ⟨i, j⟩
  simp only [kingmanPairSet, Set.mem_ofPred_eq, threePairs, mem_coe,
    mem_insert, mem_singleton, Prod.mk.injEq]
  omega

theorem uniform_pair_mass (p : ℕ × ℕ) (hp : p ∈ threePairs) :
    uniformOn (kingmanPairSet 3) {p} = (1 / 3 : ENNReal) := by
  rw [pairSet_three, ← Finset.coe_singleton, uniformOn_apply_finset]
  rw [inter_singleton_of_mem hp]
  norm_num [threePairs]

theorem initial_label (i : ℕ) (hi : i < 3) : liveLabelAt (initialState 3) i = i := by
  simp [liveLabelAt, initialState, hi]

def publicPair (p : ℕ × ℕ) : ℕ × ℕ :=
  (liveLabelAt (initialState 3) p.1, liveLabelAt (initialState 3) p.2)

theorem publicPair_eq (p : ℕ × ℕ) (hp : p ∈ threePairs) : publicPair p = p := by
  have h : p.1 < p.2 ∧ p.2 < 3 := by
    change p ∈ kingmanPairSet 3
    rw [pairSet_three]
    exact hp
  exact Prod.ext (initial_label _ (lt_trans h.1 h.2)) (initial_label _ h.2)

theorem uniform_public_pair_mass (p : ℕ × ℕ) (hp : p ∈ threePairs) :
    uniformOn (kingmanPairSet 3) {q | publicPair q = p} = (1 / 3 : ENNReal) := by
  have hfinite : (kingmanPairSet 3).Finite := by rw [pairSet_three]; exact threePairs.finite_toSet
  have hinter : kingmanPairSet 3 ∩ {q | publicPair q = p} = {p} := by
    ext q
    constructor
    · rintro ⟨hq, hvalue⟩
      have hq' : q ∈ threePairs := by
        change q ∈ (threePairs : Set (ℕ × ℕ))
        rwa [← pairSet_three]
      exact (publicPair_eq q hq').symm.trans hvalue
    · intro hq
      have heq : q = p := hq
      subst q
      exact ⟨by rw [pairSet_three]; exact hp, publicPair_eq p hp⟩
  rw [← uniformOn_inter_self hfinite, hinter]
  exact uniform_pair_mass p hp

theorem first_ancestor_label (p : ℕ × ℕ) (hp : p ∈ threePairs)
    (q : GenomicProbe) (a : Fin 3) :
    ancestorStep (initialState 3) (.inr (.inl p)) q a =
      if a.val = p.1 ∨ a.val = p.2 then 3 else a.val := by
  have h : p.1 < p.2 ∧ p.2 < 3 := by
    change p ∈ kingmanPairSet 3
    rw [pairSet_three]
    exact hp
  simp [ancestorStep, liveLabelAt, initialState, h.1, h.2, lt_trans h.1 h.2]

noncomputable def initial : AugmentedState := (initialState 3, (0, .inl ()))

/-- Source: kingman1982, pp. 235–248. -/
theorem actual_first_pair_mass (p : ℕ × ℕ) (hp : p ∈ threePairs) :
    eventKernel false 0 initial {y | publicPair (eventPair y) = p} = (1 / 3 : ENNReal) := by
  have hm : 2 ≤ initial.1.2.2.1 := by norm_num [initial, initialState]
  have hmk : Measurable (kingmanMark initial) :=
    kingmanMark_measurable.comp (measurable_const.prodMk measurable_id)
  let : IsProbabilityMeasure (expMeasure (Rhone.Coalescent.coalRate initial.1.2.2.1 : ℝ)) :=
    isProbabilityMeasure_expMeasure (by exact_mod_cast Rhone.Coalescent.coalRate_pos hm)
  have hpair : (eventKernel false 0 initial).map eventPair =
      uniformOn (kingmanPairSet initial.1.2.2.1) := by
    change (eventKernel false 0 initial).map (Prod.fst ∘ kingmanMark initial) = _
    rw [← Measure.map_map measurable_fst hmk, eventKernel_kingmanMark_law initial hm,
      Measure.map_fst_prod, measure_univ, one_smul]
  calc
    _ = ((eventKernel false 0 initial).map eventPair) {q | publicPair q = p} := by
      rw [Measure.map_apply eventPair_measurable MeasurableSet.of_discrete]
      rfl
    _ = uniformOn (kingmanPairSet 3) {q | publicPair q = p} := by rw [hpair]; rfl
    _ = _ := uniform_public_pair_mass p hp

noncomputable def pairIndicator (p : ℕ × ℕ) (y : AugmentedState) : ℝ :=
  if publicPair (eventPair y) = p then 1 else 0

theorem pairIndicator_bounds (p : ℕ × ℕ) (y : AugmentedState) :
    0 ≤ pairIndicator p y ∧ pairIndicator p y ≤ 1 := by
  unfold pairIndicator
  split <;> norm_num

theorem actual_first_pair_mean (p : ℕ × ℕ) (hp : p ∈ threePairs) :
    ∫ y, pairIndicator p y ∂eventKernel false 0 initial = (1 / 3 : ℝ) := by
  have hs : MeasurableSet {y | publicPair (eventPair y) = p} :=
    (show MeasurableSet {q | publicPair q = p} from MeasurableSet.of_discrete).preimage
      eventPair_measurable
  have heq : pairIndicator p = {y | publicPair (eventPair y) = p}.indicator (fun _ => (1 : ℝ)) := by
    funext y
    simp [pairIndicator, Set.indicator_apply]
  rw [heq, integral_indicator_const (1 : ℝ) hs, smul_eq_mul, mul_one,
    measureReal_def, actual_first_pair_mass p hp]
  norm_num

end Rhone.Computation.KingmanThreeSampleFirstPair
