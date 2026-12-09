/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.TwoTypeAncestry.RosterPosterior
public import Mathlib.Probability.Distributions.Binomial

/-! # Binomial projection of independent two-type child arrays -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Rhone.MarkovChain

theorem iidBernoulliRosterCount_eq_binomial (N : ℕ) (p : unitInterval) :
    (Measure.pi (fun _ : Fin N => bernoulliMeasure true false p)).map twoTypeRosterCount =
      binomial N p := by
  classical
  let μ := Measure.pi (fun _ : Fin N => bernoulliMeasure true false p)
  let f (r : Fin N → Bool) (i : Fin N) : Prop := r i = true
  have hdisc : ∀ (g : (Fin N → Bool) → Set (Fin N)), Measurable g := fun _ =>
    measurable_of_countable _
  have hf : Measurable f := measurable_of_countable _
  have hβ (i : Fin N) : (bernoulliMeasure true false p).map (fun b : Bool => b = true) =
      bernoulliMeasure (i ∈ (Set.univ : Set (Fin N))) False p := by
    rw [map_bernoulliMeasure' _ _ Measurable.of_discrete]
    simp
  have hπ : μ.map f =
      Measure.pi (fun i : Fin N => bernoulliMeasure (i ∈ (Set.univ : Set (Fin N))) False p) := by
    rw [Measure.pi_map_pi (f := fun _ b => b = true) (fun _ => Measurable.of_discrete.aemeasurable)]
    congr 1
    funext i
    exact hβ i
  have hs : μ.map (fun r => {i | r i = true}) = setBer((Set.univ : Set (Fin N)), p) := by
    rw [setBernoulli_eq_map, Measure.infinitePi_eq_pi, ← hπ, Measure.map_map]
    · rfl
    · exact MeasurableEquiv.setOfPred.measurable
    · exact hf
  have hc : twoTypeRosterCount =
      (fun s : Set (Fin N) => s.ncard) ∘ (fun r => {i | r i = true}) := by
    funext r
    exact Set.fintypeCard_eq_ncard {i | r i = true}
  rw [hc, ← Measure.map_map (measurable_of_countable _) (hdisc _), hs]
  apply Measure.ext_of_singleton
  intro k
  rw [map_ncard_setBernoulli_singleton Set.finite_univ, binomial_singleton]
  simp

theorem twoTypeRosterCount_map_iidPairs {P : Type*} [MeasurableSpace P] {n : ℕ}
    (μ : Measure (P × Bool)) [IsProbabilityMeasure μ] (p : unitInterval)
    (hμ : μ.map Prod.snd = bernoulliMeasure true false p) :
    (Measure.pi (fun _ : Fin n => μ)).map
      (fun z => twoTypeRosterCount (fun i => (z i).2)) = binomial n p := by
  have hm : Measurable (fun (z : Fin n → P × Bool) i => (z i).2) :=
    Measurable.of_eval (fun i => measurable_snd.comp (measurable_pi_apply i))
  rw [show (fun z : Fin n → P × Bool => twoTypeRosterCount (fun i => (z i).2)) =
    twoTypeRosterCount ∘ (fun z i => (z i).2) from rfl,
    ← Measure.map_map (measurable_of_countable _) hm,
    Measure.pi_map_pi (f := fun _ => Prod.snd) (fun _ => measurable_snd.aemeasurable)]
  simp_rw [hμ]
  exact iidBernoulliRosterCount_eq_binomial n p

theorem twoTypeRosterParentChildPair_map_snd {N j : ℕ} (hj : 0 < j) (hjN : j < N)
    (r : Fin N → Bool) (hr : twoTypeRosterCount r = j) {w : ℝ} (hw : 0 ≤ w)
    (ρ ε : unitInterval) :
    (twoTypeRosterParentChildPair hj hjN r hr
        ⟨highParentFraction N w j, highParentFraction_mem_Icc hjN.le hw⟩ ρ ε).map Prod.snd =
      bernoulliMeasure true false
        ⟨highChildProb N w ρ ε j, highChildProb_mem_Icc hjN.le hw ρ.property ε.property⟩ := by
  let p : unitInterval :=
    ⟨highChildProb N w ρ ε j, highChildProb_mem_Icc hjN.le hw ρ.property ε.property⟩
  apply Measure.ext_of_singleton
  intro b
  rw [Measure.map_apply measurable_snd (measurableSet_singleton b),
    twoTypeRosterParentChildPair_type_prob, twoTypeChildLikelihood_eq_model hjN.le hw]
  have hcoe (q : unitInterval) : ENNReal.ofReal (q : ℝ) = (unitInterval.toNNReal q : ℝ≥0∞) :=
    ENNReal.ofReal_eq_coe_nnreal q.property.1
  cases b with
  | true =>
    rw [bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton true)]
    · simpa [p] using hcoe p
    · simp
    · simp
  | false =>
    rw [bernoulliMeasure_apply_of_notMem_of_mem p (measurableSet_singleton false)]
    · simpa [p, unitInterval.coe_symm_eq] using hcoe (unitInterval.symm p)
    · simp
    · simp

theorem twoTypeRosterNextCount_eq_binomial {N j : ℕ} (hj : 0 < j) (hjN : j < N)
    (r : Fin N → Bool) (hr : twoTypeRosterCount r = j) {w : ℝ} (hw : 0 ≤ w)
    (ρ ε : unitInterval) :
    (Measure.pi (fun _ : Fin N => twoTypeRosterParentChildPair hj hjN r hr
        ⟨highParentFraction N w j, highParentFraction_mem_Icc hjN.le hw⟩ ρ ε)).map
        (fun z => twoTypeRosterCount (fun i => (z i).2)) =
      binomial N ⟨highChildProb N w ρ ε j, highChildProb_mem_Icc hjN.le hw ρ.property ε.property⟩ :=
  twoTypeRosterCount_map_iidPairs _ _ (twoTypeRosterParentChildPair_map_snd hj hjN r hr hw ρ ε)

end Rhone.MarkovChain
