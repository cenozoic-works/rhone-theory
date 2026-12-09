/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.TwoTypeAncestry.RosterPosterior
public import Rhone.MarkovChain.TwoTypeAncestry.LayeredParentAssignment

/-! # Retaining distinct lineage labels from a conditional parent assignment -/

@[expose] public section

noncomputable section

namespace Rhone.MarkovChain

open MeasureTheory ProbabilityTheory

theorem pi_map_precompose_embedding {I J P : Type*} [Fintype I] [Fintype J]
    [MeasurableSpace P] (μ : I → Measure P) [∀ i, IsProbabilityMeasure (μ i)] (e : J ↪ I) :
    (Measure.pi μ).map (fun a j => a (e j)) = Measure.pi (fun j => μ (e j)) := by
  classical
  let E := Equiv.ofInjective e e.injective
  let S := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : I => P) (· ∈ Set.range e)
  let R := MeasurableEquiv.piCongrLeft (fun _ : J => P) E.symm
  have ht : (fun a : I → P => fun j => a (e j)) = R ∘ Prod.fst ∘ S := by
    funext a j
    change a (e j) = R (S a).1 j
    have hj := MeasurableEquiv.piCongrLeft_apply_apply E.symm (β := fun _ => P) (S a).1 (E j)
    rw [E.symm_apply_apply] at hj
    rw [hj]
    rfl
  rw [ht, ← Measure.map_map R.measurable (measurable_fst.comp S.measurable),
    ← Measure.map_map measurable_fst S.measurable]
  rw [(measurePreserving_piEquivPiSubtypeProd μ (· ∈ Set.range e)).map_eq,
    Measure.map_fst_prod, measure_univ, one_smul]
  have hu : (fun i : Set.range e => μ (e (E.symm i))) = (fun i : Set.range e => μ i) := by
    funext i
    exact congrArg μ (Equiv.apply_ofInjective_symm e.injective i)
  rw [← hu]
  exact @Measure.pi_map_piCongrLeft _ _ (Subtype.fintype (· ∈ Set.range e)) _ E.symm
    (fun _ => P) _ (fun j => μ (e j)) _

theorem twoTypeRosterAssignment_retain {N j : ℕ} (hj : 0 < j) (hjN : j < N)
    (r : Fin N → Bool) (hr : twoTypeRosterCount r = j) (c : Fin N → Bool)
    (a ρ ε : unitInterval) (hpos : ∀ i, 0 < twoTypeChildLikelihood a ρ ε (c i))
    {B : Type*} [Fintype B] (e : B ↪ Fin N) :
    (Measure.pi (fun i => twoTypeRosterPosterior hj hjN r hr a ρ ε (c i))).map
        (fun p b => (rosterEnumeration r hr).symm (p (e b))) =
      Measure.pi (fun b => twoTypeParentPosterior (Nat.sub_pos_of_lt hjN) hj a ρ ε (c (e b))) := by
  let μ i := twoTypeRosterPosterior hj hjN r hr a ρ ε (c i)
  let τ := rosterEnumeration r hr
  let _ (i : Fin N) : IsProbabilityMeasure (μ i) := by
    have hne : twoTypeRosterParentChildPair hj hjN r hr a ρ ε (Prod.snd ⁻¹' {c i}) ≠ 0 := by
      rw [twoTypeRosterParentChildPair_type_prob]
      exact ne_of_gt (ENNReal.ofReal_pos.mpr (hpos i))
    let _ := cond_isProbabilityMeasure hne
    change IsProbabilityMeasure (twoTypeRosterPosterior hj hjN r hr a ρ ε (c i))
    rw [← conditional_twoTypeRosterParentChildPair hj hjN r hr a ρ ε _ (hpos i)]
    infer_instance
  have hτ : Measurable τ.symm := Measurable.of_discrete
  have hret : Measurable (fun p : Fin N → Fin N => fun b => p (e b)) :=
    Measurable.of_eval fun b => measurable_pi_apply (e b)
  have hclass : Measurable (fun p : B → Fin N => fun b => τ.symm (p b)) :=
    Measurable.of_eval fun b => hτ.comp (measurable_pi_apply b)
  change (Measure.pi μ).map
      ((fun p : B → Fin N => fun b => τ.symm (p b)) ∘ (fun p b => p (e b))) = _
  rw [← Measure.map_map hclass hret, pi_map_precompose_embedding μ e,
    Measure.pi_map_pi (f := fun _ => τ.symm) (fun _ => hτ.aemeasurable)]
  congr 1
  funext b
  have hτm : Measurable τ := by
    intro s _
    exact measurableSet_sum_iff.mpr ⟨MeasurableSet.of_discrete, MeasurableSet.of_discrete⟩
  change ((twoTypeParentPosterior (Nat.sub_pos_of_lt hjN) hj a ρ ε (c (e b))).map τ).map τ.symm = _
  rw [Measure.map_map hτ hτm, show τ.symm ∘ τ = id from funext τ.symm_apply_apply, Measure.map_id]

theorem rosterEnumeration_preserves_retained_types {N j : ℕ} (r : Fin N → Bool)
    (hr : twoTypeRosterCount r = j) {B : Type*} (p : B → Fin N) (b : B) :
    Sum.elim (fun _ => false) (fun _ => true) ((rosterEnumeration r hr).symm (p b)) = r (p b) := by
  rw [← rosterEnumeration_type r hr, Equiv.apply_symm_apply]

theorem rosterEnumeration_preserves_retained_equality {N j : ℕ} (r : Fin N → Bool)
    (hr : twoTypeRosterCount r = j) {B : Type*} (p : B → Fin N) (b b' : B) :
    (rosterEnumeration r hr).symm (p b) = (rosterEnumeration r hr).symm (p b') ↔ p b = p b' :=
  (rosterEnumeration r hr).symm.injective.eq_iff

theorem conditional_twoTypeRosterRetainedAssignment {N j : ℕ} (hj : 0 < j) (hjN : j < N)
    (r : Fin N → Bool) (hr : twoTypeRosterCount r = j) (c : Fin N → Bool)
    (a ρ ε : unitInterval) (hpos : ∀ i, 0 < twoTypeChildLikelihood a ρ ε (c i))
    {B : Type*} [Fintype B] (e : B ↪ Fin N) :
    (ProbabilityTheory.cond
      (independentParentChildArrays
        (fun _ : Fin N => twoTypeRosterParentChildPair hj hjN r hr a ρ ε))
      (Prod.snd ⁻¹' {c})).map (fun z b => (rosterEnumeration r hr).symm (z.1 (e b))) =
      Measure.pi (fun b => twoTypeParentPosterior (Nat.sub_pos_of_lt hjN) hj a ρ ε (c (e b))) := by
  let μ := fun _ : Fin N => twoTypeRosterParentChildPair hj hjN r hr a ρ ε
  have hne (i : Fin N) : μ i (Prod.snd ⁻¹' {c i}) ≠ 0 := by
    rw [twoTypeRosterParentChildPair_type_prob]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (hpos i))
  let g := fun (p : Fin N → Fin N) b => (rosterEnumeration r hr).symm (p (e b))
  have hg : Measurable g := Measurable.of_eval fun b =>
    Measurable.of_discrete.comp (measurable_pi_apply (e b))
  change (ProbabilityTheory.cond (independentParentChildArrays μ) (Prod.snd ⁻¹' {c})).map
      (g ∘ Prod.fst) = _
  rw [← Measure.map_map hg measurable_fst, conditional_independentParentChildArrays μ c hne]
  have hcols : (fun i => (ProbabilityTheory.cond (μ i) (Prod.snd ⁻¹' {c i})).map Prod.fst) =
      (fun i => twoTypeRosterPosterior hj hjN r hr a ρ ε (c i)) :=
    funext (fun i => conditional_twoTypeRosterParentChildPair hj hjN r hr a ρ ε _ (hpos i))
  rw [hcols]
  exact twoTypeRosterAssignment_retain hj hjN r hr c a ρ ε hpos e

theorem conditional_independentPair_map_parent {P C : Type*}
    [MeasurableSpace P] [MeasurableSpace C] [MeasurableSingletonClass C]
    (μ : Measure P) (ν : Measure C) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (c : C) (hc : ν {c} ≠ 0) :
    (ProbabilityTheory.cond (μ.prod ν) (Prod.snd ⁻¹' {c})).map Prod.fst = μ := by
  ext A hA
  have hC := measurableSet_singleton c
  have h₁ : (Prod.snd ⁻¹' {c}) ∩ (Prod.fst ⁻¹' A) = A ×ˢ {c} := by
    ext p
    simp [and_comm]
  have h₂ : (Prod.snd : P × C → C) ⁻¹' {c} = Set.univ ×ˢ {c} := by
    ext p
    simp
  rw [Measure.map_apply measurable_fst hA, cond_apply (measurable_snd hC), h₁, h₂,
    Measure.prod_prod, Measure.prod_prod, measure_univ, one_mul,
    mul_comm (μ A), ← mul_assoc, ENNReal.inv_mul_cancel hc (measure_ne_top ν _), one_mul]

theorem conditional_independentPairArrays_retain {I P C B : Type*} [Fintype I] [Fintype B]
    [MeasurableSpace P] [MeasurableSpace C] [MeasurableSingletonClass C]
    (μ : Measure P) (ν : Measure C) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (c : I → C) (hpos : ∀ i, ν {c i} ≠ 0) (e : B ↪ I) :
    (ProbabilityTheory.cond (independentParentChildArrays (fun _ : I => μ.prod ν))
      (Prod.snd ⁻¹' {c})).map (fun z b => z.1 (e b)) = Measure.pi (fun _ : B => μ) := by
  have hn (i : I) : (μ.prod ν) (Prod.snd ⁻¹' {c i}) ≠ 0 := by
    have he : (Prod.snd : P × C → C) ⁻¹' {c i} = Set.univ ×ˢ {c i} := by ext p; simp
    rw [he, Measure.prod_prod, measure_univ, one_mul]
    exact hpos i
  have hcond : (fun i => (ProbabilityTheory.cond (μ.prod ν) (Prod.snd ⁻¹' {c i})).map Prod.fst) =
      (fun _ : I => μ) := funext (fun i => conditional_independentPair_map_parent μ ν _ (hpos i))
  have he : Measurable (fun a : I → P => fun b => a (e b)) :=
    Measurable.of_eval fun b => measurable_pi_apply (e b)
  change (ProbabilityTheory.cond (independentParentChildArrays (fun _ : I => μ.prod ν))
      (Prod.snd ⁻¹' {c})).map ((fun a b => a (e b)) ∘ Prod.fst) = _
  rw [← Measure.map_map he measurable_fst,
    conditional_independentParentChildArrays (fun _ : I => μ.prod ν) c hn, hcond]
  exact pi_map_precompose_embedding _ e

end Rhone.MarkovChain
