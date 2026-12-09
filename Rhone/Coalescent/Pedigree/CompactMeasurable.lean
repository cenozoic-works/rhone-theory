/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Pedigree.QuenchedCompact

/-! # Finite pedigree dependence on compact windows -/

@[expose] public section

namespace Rhone.Coalescent.PedigreeConditioning

open MeasureTheory Rhone.MarkovChain
open External.RandomTrees.Skorokhod

variable {A : Type*} [Fintype A] [DecidableEq A]
  [MetricSpace (MendelPartition A)] [SecondCountableTopology (MendelPartition A)]
  [MeasurableSpace (MendelPartition A)] [DiscreteMeasurableSpace (MendelPartition A)]
  [BorelSpace (MendelPartition A)] {T : ℝ}
  [MeasurableSpace (D T (MendelPartition A))] [BorelSpace (D T (MendelPartition A))]

theorem mendelQuenchedGridPathLaw_eq_of_prefix (hT : 0 < T) (m : ℕ)
    (x : A → GeneSlot (MendelKingmanPop A m))
    {G G' : ℕ → PedigreeLayer (MendelKingmanPop A m)}
    (hG : ∀ n < ⌊T / mendelKingmanStep A m⌋₊ + 1, G n = G' n) :
    mendelQuenchedGridPathLaw hT m x G = mendelQuenchedGridPathLaw hT m x G' := by
  have hp := (measurable_integerGridPath (mendelKingmanStep A m) hT).comp
    (measurable_kerPartitionTrace (A := A) m)
  have hTrace (M : ℕ → SegregationMask (MendelKingmanPop A m)) :
      ∀ n < ⌊T / mendelKingmanStep A m⌋₊ + 1,
        mendelSampleTrace G 0 x M n = mendelSampleTrace G' 0 x M n := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      rw [mendelSampleTrace, mendelSampleTrace, Nat.zero_add, hG n (by omega), ih (by omega)]
  apply Subtype.ext
  change ((mendelMaskLaw _).map (mendelSampleTrace G 0 x)).map
      (integerGridPath (mendelKingmanStep A m) hT ∘ fun w n => kerPartition (w n)) =
    ((mendelMaskLaw _).map (mendelSampleTrace G' 0 x)).map
      (integerGridPath (mendelKingmanStep A m) hT ∘ fun w n => kerPartition (w n))
  rw [Measure.map_map hp (measurable_mendelSampleTrace G 0 x),
    Measure.map_map hp (measurable_mendelSampleTrace G' 0 x)]
  congr 1
  funext M
  simp only [Function.comp_apply]
  unfold integerGridPath
  congr 1
  funext i
  exact congrArg kerPartition (hTrace M i.val i.isLt)

theorem measurableSet_mendelQuenchedGridPathLaw_mem (hT : 0 < T) (m : ℕ)
    (x : A → GeneSlot (MendelKingmanPop A m))
    (U : Set (ProbabilityMeasure (D T (MendelPartition A)))) :
    MeasurableSet {G | mendelQuenchedGridPathLaw hT m x G ∈ U} := by
  let N := ⌊T / mendelKingmanStep A m⌋₊ + 1
  let P (G : ℕ → PedigreeLayer (MendelKingmanPop A m)) (i : Fin N) := G i.val
  let E (z : Fin N → PedigreeLayer (MendelKingmanPop A m)) (n : ℕ) :=
    if hn : n < N then z ⟨n, hn⟩ else z ⟨0, Nat.zero_lt_succ _⟩
  have hP : Measurable P := Measurable.of_eval fun i => measurable_pi_apply i.val
  have hE (G : ℕ → PedigreeLayer (MendelKingmanPop A m)) :
      mendelQuenchedGridPathLaw hT m x G = mendelQuenchedGridPathLaw hT m x (E (P G)) :=
    mendelQuenchedGridPathLaw_eq_of_prefix hT m x fun n hn => by
      have hn' : n < N := hn
      simp only [E, P, dite_eq_left hn']
  have hSet : MeasurableSet {z | mendelQuenchedGridPathLaw hT m x (E z) ∈ U} :=
    MeasurableSet.of_discrete
  convert hP hSet using 1
  ext G
  change (mendelQuenchedGridPathLaw hT m x G ∈ U) ↔
    mendelQuenchedGridPathLaw hT m x (E (P G)) ∈ U
  rw [hE]

theorem measurable_mendelQuenchedGridPathLaw
    [MeasurableSpace (ProbabilityMeasure (D T (MendelPartition A)))]
    (hT : 0 < T) (m : ℕ) (x : A → GeneSlot (MendelKingmanPop A m)) :
    Measurable (mendelQuenchedGridPathLaw hT m x) :=
  fun {_} _ => measurableSet_mendelQuenchedGridPathLaw_mem hT m x _

end Rhone.Coalescent.PedigreeConditioning
