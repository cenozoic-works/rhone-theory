/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.LinkedSelection.ForwardProjection
public import Rhone.Coalescent.LinkedSelection.RosterGenealogy

/-! # Neutral parent maps after fixation of the linked selected background -/

@[expose] public section
namespace Rhone.MarkovChain.TwoTypeAugmented

open MeasureTheory ProbabilityTheory Set Finset TwoTypeCapture
open scoped ENNReal

variable {N : ℕ}

theorem boundary_parent_uniform (hN : 0<N) (w : ℝ) (hw : 0<w) (j : Fin (N+1))
    (hj : j.val=0 ∨ j.val=N) (e : ParentId j ≃ Fin N) :
    (blockParentMeasure hN j w 1 0 hw.le (by simp) (by simp) false).map e = uniformParent N hN := by
  apply Measure.ext_of_singleton
  intro p
  rw [Measure.map_apply (measurable_of_countable e) (measurableSet_singleton _),uniformParent_singleton]
  have he : e ⁻¹' {p} = {e.symm p} := by ext y; simp only [Set.mem_preimage,Set.mem_singleton_iff,e.eq_symm_apply]
  rw [he]
  rcases hj with h0 | h1
  · rw [blockParentMeasure,dite_eq_left h0,lowParentIdentity]
    cases h : e.symm p with
    | inr v => exact (by have := v.isLt; omega : False).elim
    | inl u =>
      rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
      have hh : (Sum.inl : Fin (N-j.val) → ParentId j) ⁻¹' {Sum.inl u} = {u} := by ext y; simp
      rw [hh,parentClassUniform_singleton,h0,Nat.sub_zero]
  · have h0 : j.val ≠ 0 := by omega
    rw [blockParentMeasure,dite_eq_right h0,dite_eq_left h1,highParentIdentity]
    cases h : e.symm p with
    | inl v => exact (by have := v.isLt; omega : False).elim
    | inr u =>
      rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
      have hh : (Sum.inr : Fin j.val → ParentId j) ⁻¹' {Sum.inr u} = {u} := by ext y; simp
      rw [hh,parentClassUniform_singleton,h1]

theorem physicalLinkedChild_fixed (hN : 0<N) (w : ℝ) (hw : 0<w) (r : unitInterval) (b : Bool) :
    physicalLinkedChild hN w hw r (fun _ => b) = (uniformParent N hN).prod (Measure.dirac b) := by
  let x : Fin N → Bool := fun _ => b
  have hj : twoTypeRosterCount x = (if b then N else 0) := by
    cases b <;> simp [x,twoTypeRosterCount]
  have hj' : ¬(0<twoTypeRosterCount x ∧ twoTypeRosterCount x<N) := by rw [hj]; cases b <;> simp
  have hval : (twoTypeRosterCountIndex x).val=0 ∨ (twoTypeRosterCountIndex x).val=N := by
    change twoTypeRosterCount x=0 ∨ twoTypeRosterCount x=N
    rw [hj]
    cases b <;> simp
  have hprob : rosterChildParameter w hw.le 1 0 x = (if b then 1 else 0) := by
    have hn : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    apply Subtype.ext
    cases b <;> simp [rosterChildParameter,highChildProb,highParentFraction,hj,hn,hw.ne']
  have hphys : physicalRosterPair hN w hw.le 1 0 x = (uniformParent N hN).prod (Measure.dirac b) := by
    rw [physicalRosterPair,dite_eq_right hj',hprob]
    apply congrArg₂ Measure.prod
    · exact boundary_parent_uniform hN w hw _ hval (rosterEnumeration x rfl)
    · cases b <;> simp
  change recombiningChild r (physicalRosterPair hN w hw.le 1 0 x) _ = _
  rw [recombiningChild,hphys,Measure.map_snd_prod]
  simp only [measure_univ,one_smul]
  rw [donorMix,← add_smul,← ENNReal.ofReal_add (sub_nonneg.mpr r.property.2) r.property.1]
  simp

theorem fixed_parent_arrays (hN : 0<N) (w : ℝ) (hw : 0<w) (r : unitInterval) (b : Bool) :
    independentParentChildArrays (fun _ : Fin N => physicalLinkedChild hN w hw r (fun _ => b)) =
      (Measure.pi (fun _ : Fin N => uniformParent N hN)).map (fun p => (p,fun _ : Fin N => b)) := by
  simp only [physicalLinkedChild_fixed,Measure.prod_dirac,independentParentChildArrays]
  rw [← Measure.pi_map_pi (f := fun _ : Fin N => (fun p : Fin N => (p,b))) (fun _ => measurable_prodMk_right.aemeasurable)]
  rw [Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  rfl

theorem selectedLinkedWord_fixed (hN : 0<N) (w : ℕ → ℝ) (hw : ∀ k, 0<w k)
    (r : ℕ → unitInterval) (b : Bool) (m : ℕ) :
    selectedLinkedWord hN w hw r (fun _ => b) m =
      (Measure.pi (fun _ : Fin m => Measure.pi (fun _ : Fin N => uniformParent N hN))).map
        (fun p t => (p t,fun _ : Fin N => b)) := by
  let X := Fin N → Bool
  let P := Fin N → Fin N
  let x : X := fun _ => b
  let μ (t : Fin m) (y : X) := independentParentChildArrays
    (fun _ : Fin N => physicalLinkedChild hN (w t) (hw t) (r t) y)
  let (t : Fin m) (y : X) : IsProbabilityMeasure (μ t y) := by
    let : IsProbabilityMeasure (physicalLinkedChild hN (w t) (hw t) (r t) y) := recombiningChild_probability _ _ _
    unfold μ
    infer_instance
  let U := Measure.pi (fun _ : Fin N => uniformParent N hN)
  let W := Measure.pi (fun _ : Fin m => U)
  let F (p : Fin m → P) (t : Fin m) := (p t,x)
  let A : Set (Fin m → P × X) := {z | ∀ t, (z t).2=x}
  have hμ (t : Fin m) : μ t (precedingAdultArray x (fun _ : Fin m => x) t) =
      U.map (fun p => (p,x)) := by
    have h : precedingAdultArray x (fun _ : Fin m => x) t=x := by unfold precedingAdultArray; split <;> rfl
    rw [h]
    exact fixed_parent_arrays hN (w t) (hw t) (r t) b
  have hW : Measure.pi (fun t : Fin m => μ t (precedingAdultArray x (fun _ : Fin m => x) t)) = W.map F := by
    simp only [hμ]
    exact (Measure.pi_map_pi (f := fun _ : Fin m => fun p : P => (p,x))
      (fun _ => measurable_prodMk_right.aemeasurable)).symm
  have hr := restrict_layeredPairWordLaw_eq_restrict_pi μ x (fun _ => x)
  change (layeredPairWordLaw μ x).restrict A = (Measure.pi _).restrict A at hr
  rw [hW] at hr
  have hF : Measurable F := measurable_of_countable _
  have hA : MeasurableSet A := (Set.to_countable A).measurableSet
  have hfull : ∀ᵐ z ∂W.map F, z ∈ A := (ae_map_iff hF.aemeasurable hA).2 (ae_of_all _ fun _ _ => rfl)
  rw [Measure.restrict_eq_self_of_ae_mem hfull] at hr
  have : IsProbabilityMeasure (layeredPairWordLaw μ x) := layeredPairWordLaw_isProbabilityMeasure μ x
  have : IsProbabilityMeasure (W.map F) := (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance
  have hle : W.map F ≤ layeredPairWordLaw μ x := hr ▸ Measure.restrict_le_self
  exact (Measure.eq_of_le_of_measure_univ_eq hle (by simp)).symm

def linkedPairDistinct : LinkedPairState → ℝ
  | .inl _ => 1
  | .inr _ => 0

private theorem fixed_uniform_pair_step (hN : 0<N) (a b : Fin N) (hab : a≠b) (C : ℝ) :
    (∫ d, (if d a=d b then 0 else C) ∂Measure.pi (fun _ : Fin N => uniformParent N hN)) =
      (1-(N:ℝ)⁻¹)*C := by
  let U := uniformParent N hN
  let e : Fin 2 ↪ Fin N := ⟨![a,b],by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all⟩
  let F (z : Fin N × Fin N) := if z.1=z.2 then 0 else C
  have he := pairAssignment_integral (fun _ : Fin N => U) e F
  change (∫ d, F (d (e 0),d (e 1)) ∂Measure.pi (fun _ : Fin N => U)) = _ at he
  change (∫ d, F (d (e 0),d (e 1)) ∂Measure.pi (fun _ : Fin N => U)) = _
  rw [he,integral_prod _ Integrable.of_finite]
  have hrow (i : Fin N) : (∫ j, F (i,j) ∂U) = (1-(N:ℝ)⁻¹)*C := by
    have hf : (fun j => F (i,j)) = ({i}ᶜ : Set (Fin N)).indicator (fun _ => C) := by
      funext j
      by_cases h : i=j <;> simp [F,h,eq_comm]
    rw [hf,integral_indicator (measurableSet_singleton i).compl,integral_const,
      measureReal_restrict_apply MeasurableSet.univ,Set.univ_inter,
      probReal_compl_eq_one_sub (measurableSet_singleton i)]
    simp [U,measureReal_def,uniformParent_singleton]
  simp only [hrow,integral_const,probReal_univ,one_smul]

private theorem fixed_neutral_trace (hN : 0<N) (b : Bool) (m : ℕ) (a c : Fin N) :
    (∫ p, linkedPairDistinct (actualTrace (fun _ _ => b) m p a c)
      ∂Measure.pi (fun _ : Fin m => Measure.pi (fun _ : Fin N => uniformParent N hN))) =
      if a=c then 0 else (1-(N:ℝ)⁻¹)^m := by
  induction m generalizing a c with
  | zero =>
    by_cases hac : a=c <;> simp [actualTrace,typedPair,linkedPairDistinct,hac]
  | succ m ih =>
    by_cases hac : a=c
    · subst c
      simp [actualTrace,linkedPairDistinct]
    · rw [integral_roster_snoc]
      simp only [actualTrace,ite_eq_right hac,Fin.snoc_castSucc,Fin.snoc_last]
      have h (d : Fin N → Fin N) := ih (d a) (d c)
      simp_rw [h]
      rw [fixed_uniform_pair_step hN a c hac,pow_succ,mul_comm]

theorem selectedLinkedWord_fixed_pair_survival (hN : 0<N) (w : ℕ → ℝ) (hw : ∀ k, 0<w k)
    (r : ℕ → unitInterval) (b : Bool) (m : ℕ) (a c : Fin N) (hac : a≠c) :
    (∫ z, linkedPairDistinct (actualTrace (fun _ _ => b) m (fun t => (z t).1) a c)
      ∂selectedLinkedWord hN w hw r (fun _ => b) m) = (1-(N:ℝ)⁻¹)^m := by
  rw [selectedLinkedWord_fixed,integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable]
  simpa only [ite_eq_right hac] using fixed_neutral_trace hN b m a c

end Rhone.MarkovChain.TwoTypeAugmented
