/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Statistics.ConfidenceIntervals.ClopperPearson
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.MeasureTheory.MeasurableSpace.NCard

/-! # Exact fixed-sample confidence coverage under an explicit binomial law -/

@[expose] public section
noncomputable section
namespace Rhone.Statistics.ClopperPearson
open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory unitInterval

theorem binomial_coverage (n : Nat) (p : unitInterval) {alpha : Real}
    (halpha : 0 < alpha ∧ alpha < 1) :
    1-alpha ≤ (binomial n p).real
      {k | lowerEndpoint n alpha k ≤ (p : Real) ∧ (p : Real) ≤ upperEndpoint n alpha k} := by
  classical
  rw [← integral_indicator_one (MeasurableSet.of_discrete), integral_binomial,
    ← Nat.range_succ_eq_Iic]
  simpa [Set.indicator, mass, smul_eq_mul] using coverage n p.property halpha

theorem coverage_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → Nat} {n : Nat} {p : unitInterval} {alpha : Real}
    (hX : HasLaw X (binomial n p) P) (halpha : 0 < alpha ∧ alpha < 1) :
    1-alpha ≤ P.real {ω | lowerEndpoint n alpha (X ω) ≤ (p : Real) ∧
      (p : Real) ≤ upperEndpoint n alpha (X ω)} := by
  rw [hX.measureReal_eq (p := fun k => lowerEndpoint n alpha k ≤ (p : Real) ∧
    (p : Real) ≤ upperEndpoint n alpha k) MeasurableSet.of_discrete]
  exact binomial_coverage n p halpha

theorem masked_count_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (n : Nat) (p : unitInterval) (X : Nat → Ω → Prop)
    (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (bernoulliMeasure (i < n) False p) P) :
    HasLaw (fun ω => Set.ncard {i | X i ω}) (binomial n p) P := by
  have hjoint := hi.hasLaw_infinitePi hlaw (Measurable.of_eval hm).aemeasurable
  have hset : HasLaw (fun ω => {i | X i ω}) (setBernoulli (Set.Iio n) p) P := by
    have hmap := (hasLaw_map (P := Measure.infinitePi
      (fun i : Nat => bernoulliMeasure (i < n) False p))
      (X := fun f : Nat → Prop => {i | f i}) (by fun_prop)).fun_comp hjoint
    simpa [setBernoulli_eq_map] using hmap
  exact (hasLaw_map (P := setBernoulli (Set.Iio n) p)
    (X := Set.ncard) (by fun_prop)).fun_comp hset

theorem iid_count_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (n : Nat) (p : unitInterval) (X : Nat → Ω → Prop)
    (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (bernoulliMeasure True False p) P) :
    HasLaw (fun ω => Set.ncard {i | i < n ∧ X i ω}) (binomial n p) P := by
  let g : Nat → Prop → Prop := fun i b => i < n ∧ b
  have hg : ∀ i, Measurable (g i) := fun _ => Measurable.of_discrete
  apply masked_count_hasLaw n p (fun i ω => g i (X i ω))
    (fun i => (hg i).comp (hm i)) (hi.comp g hg)
  intro i
  have hmap := (hasLaw_map (P := bernoulliMeasure True False p)
    (X := g i) (hg i).aemeasurable).fun_comp (hlaw i)
  simpa [map_bernoulliMeasure, g] using hmap

theorem iid_coverage {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (n : Nat) (p : unitInterval) (X : Nat → Ω → Prop)
    (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (bernoulliMeasure True False p) P)
    {alpha : Real} (halpha : 0 < alpha ∧ alpha < 1) :
    1-alpha ≤ P.real {ω |
      lowerEndpoint n alpha (Set.ncard {i | i < n ∧ X i ω}) ≤ (p : Real) ∧
      (p : Real) ≤ upperEndpoint n alpha (Set.ncard {i | i < n ∧ X i ω})} := by
  exact coverage_of_hasLaw (iid_count_hasLaw n p X hm hi hlaw) halpha

end Rhone.Statistics.ClopperPearson
