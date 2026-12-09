/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.LinkedSelection.RosterPath
public import Rhone.Coalescent.LinkedSelection.PairEpoch

/-! # Conditional physical linked parent draws depend on a roster through its high count -/

@[expose] public section

namespace Rhone.MarkovChain.TwoTypeAugmented

open MeasureTheory ProbabilityTheory Finset TwoTypeCapture
open scoped ENNReal

variable {N : ℕ} (hN : 0 < N) (x : Fin N → Bool) (w : ℝ) (hw : 0 < w)

noncomputable def rosterShare : unitInterval :=
  ⟨(twoTypeRosterCount x:ℝ)/N,div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    (div_le_one (show (0:ℝ)<N by exact_mod_cast hN)).mpr (by exact_mod_cast twoTypeRosterCount_le x)⟩

theorem selected_posterior_singleton (b : Bool) (p : Fin N)
    (hj : 0 < twoTypeRosterCount x) (hk : twoTypeRosterCount x < N)
    (hb : 0 < twoTypeChildLikelihood
      ⟨highParentFraction N w (twoTypeRosterCount x),highParentFraction_mem_Icc hk.le hw.le⟩ 1 0 b) :
    ((cond (physicalRosterPair hN w hw.le 1 0 x) (Prod.snd ⁻¹' {b})).map Prod.fst).real {p} =
      if x p then (if b then 1 else 0)/(twoTypeRosterCount x:ℝ)
        else (1-(if b then 1 else 0))/((N-twoTypeRosterCount x:ℕ):ℝ) := by
  let a : unitInterval := ⟨highParentFraction N w (twoTypeRosterCount x),highParentFraction_mem_Icc hk.le hw.le⟩
  have hp : twoTypeHighParentPosterior a 1 0 b = (if b then 1 else 0) := by
    rw [twoTypeHighParentPosterior_eq_model hk.le hw.le]
    have h := posteriorHigh_inherited w hw.le (twoTypeRosterCountIndex x) hw hj hk b
    cases b <;> simpa [posteriorHigh,twoTypeRosterCountIndex] using h
  rw [physicalRosterPair,dite_eq_left ⟨hj,hk⟩,conditional_twoTypeRosterParentChildPair _ _ _ _ _ _ _ _ hb]
  unfold twoTypeRosterPosterior
  rw [measureReal_def,twoTypeRosterPosterior_singleton hj hk x (rosterEnumeration x rfl)
    (rosterEnumeration_type x rfl) a 1 0 b p,hp]
  cases x p <;> cases b <;> simp
  rw [ENNReal.toReal_sub_of_le (by exact_mod_cast hk.le) (by simp),Nat.cast_sub hk.le]
  simp

theorem physical_linked_posterior_singleton (r : unitInterval) (b : Bool) (p : Fin N)
    (hj : 0 < twoTypeRosterCount x) (hk : twoTypeRosterCount x < N)
    (hb : 0 < twoTypeChildLikelihood
      ⟨highParentFraction N w (twoTypeRosterCount x),highParentFraction_mem_Icc hk.le hw.le⟩ 1 0 b) :
    ((cond (physicalLinkedChild hN w hw r x) (Prod.snd ⁻¹' {b})).map Prod.fst).real {p} =
      if x p then linkedHighChance r (rosterShare hN x) b/(twoTypeRosterCount x:ℝ)
      else (1-linkedHighChance r (rosterShare hN x) b)/((N-twoTypeRosterCount x:ℕ):ℝ) := by
  have hpos : physicalRosterPair hN w hw.le 1 0 x (Prod.snd ⁻¹' {b}) ≠ 0 := by
    rw [physicalRosterPair,dite_eq_left ⟨hj,hk⟩,twoTypeRosterParentChildPair_type_prob]
    exact (ENNReal.ofReal_pos.mpr hb).ne'
  let μ := physicalRosterPair hN w hw.le 1 0 x
  let : IsProbabilityMeasure (cond μ (Prod.snd ⁻¹' {b})) := cond_isProbabilityMeasure hpos
  let : IsProbabilityMeasure ((cond μ (Prod.snd ⁻¹' {b})).map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  rw [physicalLinkedChild,recombiningChild_posterior _ _ _ _ hpos]
  change (donorMix r ((cond μ (Prod.snd ⁻¹' {b})).map Prod.fst) (uniformParent N hN)).real {p} = _
  rw [donorMix_real,selected_posterior_singleton hN x w hw b p hj hk hb]
  have hU : (uniformParent N hN).real {p} = (N:ℝ)⁻¹ := by
    simp [measureReal_def,uniformParent_singleton]
  rw [hU]
  have hN' : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hj' : (twoTypeRosterCount x:ℝ) ≠ 0 := by exact_mod_cast hj.ne'
  have hk' : (N:ℝ)-twoTypeRosterCount x ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hk.ne')
  rw [Nat.cast_sub hk.le]
  cases x p <;> cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true,
    linkedHighChance,rosterShare,sub_zero,sub_self,zero_div,mul_zero,mul_one,zero_add] <;>
    field_simp <;> ring

theorem inherited_roster_likelihood_pos (b : Bool) (hj : 0 < twoTypeRosterCount x)
    (hk : twoTypeRosterCount x < N) :
    0 < twoTypeChildLikelihood
      ⟨highParentFraction N w (twoTypeRosterCount x),highParentFraction_mem_Icc hk.le hw.le⟩ 1 0 b := by
  have hu : 0 < (twoTypeRosterCount x:ℝ)*w := mul_pos (by exact_mod_cast hj) hw
  have hv : 0 < (N:ℝ)-twoTypeRosterCount x := sub_pos.mpr (by exact_mod_cast hk)
  have hd := add_pos hu hv
  have hp : 0 < highParentFraction N w (twoTypeRosterCount x) := div_pos hu hd
  have hl : highParentFraction N w (twoTypeRosterCount x) < 1 := by
    apply (div_lt_one hd).mpr
    linarith
  cases b <;> simp [twoTypeChildLikelihood,childTypeLikelihood,hp,hl]

theorem physical_linked_posterior_eq_count (r : unitInterval) (b : Bool)
    (hj : 0 < twoTypeRosterCount x) (hk : twoTypeRosterCount x < N) :
    (cond (physicalLinkedChild hN w hw r x) (Prod.snd ⁻¹' {b})).map Prod.fst =
      (linkedNeutralParent hN w hw (twoTypeRosterCountIndex x) r (rosterShare hN x) b).map
        (rosterEnumeration x rfl) := by
  let j := twoTypeRosterCountIndex x
  let e : ParentId j ≃ Fin N := rosterEnumeration x (show twoTypeRosterCount x=j.val from rfl)
  let ν := linkedNeutralParent hN w hw j r (rosterShare hN x) b
  let : IsProbabilityMeasure ν := linkedNeutralParent_probability _ _ _ _ _ _ _
  let : IsProbabilityMeasure (ν.map e) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_countable e).aemeasurable).mpr inferInstance
  have hb := inherited_roster_likelihood_pos x w hw b hj hk
  have hpos : physicalRosterPair hN w hw.le 1 0 x (Prod.snd ⁻¹' {b}) ≠ 0 := by
    rw [physicalRosterPair,dite_eq_left ⟨hj,hk⟩,twoTypeRosterParentChildPair_type_prob]
    exact (ENNReal.ofReal_pos.mpr hb).ne'
  have hpos' : physicalLinkedChild hN w hw r x (Prod.snd ⁻¹' {b}) ≠ 0 := by
    have he := congrArg (fun m : Measure Bool => m {b}) (recombiningChild_marginal r
      (physicalRosterPair hN w hw.le 1 0 x) (uniformParent N hN))
    simp only [Measure.map_apply measurable_snd (measurableSet_singleton _)] at he
    exact he ▸ hpos
  let : IsProbabilityMeasure (physicalLinkedChild hN w hw r x) := recombiningChild_probability _ _ _
  let : IsProbabilityMeasure (cond (physicalLinkedChild hN w hw r x) (Prod.snd ⁻¹' {b})) := cond_isProbabilityMeasure hpos'
  let : IsProbabilityMeasure ((cond (physicalLinkedChild hN w hw r x) (Prod.snd ⁻¹' {b})).map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  change _ = ν.map e
  apply Measure.ext_of_singleton
  intro p
  obtain ⟨a,rfl⟩ := e.surjective p
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1
  change ((cond (physicalLinkedChild hN w hw r x) (Prod.snd ⁻¹' {b})).map Prod.fst).real {e a} =
    (ν.map e).real {e a}
  rw [physical_linked_posterior_singleton hN x w hw r b _ hj hk hb,
    map_measureReal_apply (measurable_of_countable e) (measurableSet_singleton _)]
  have hpre : e ⁻¹' {e a} = {a} := by ext z; simp
  rw [hpre]
  have ht := rosterEnumeration_type x (show twoTypeRosterCount x=j.val from rfl) a
  change x (e a) = _ at ht
  rw [ht]
  have hf := linkedNeutralParent_singletons hN w hw j r (rosterShare hN x) b hj hk
  cases a with
  | inl a => exact (hf.2 a).symm
  | inr a => exact (hf.1 a).symm

theorem pairAssignment_integral {D : Type*} [Fintype D] [DecidableEq D]
    (μ : D → Measure (Fin N)) [∀ i, IsProbabilityMeasure (μ i)]
    (e : Fin 2 ↪ D) (F : Fin N × Fin N → ℝ) :
    (∫ f, F (f (e 0),f (e 1)) ∂(Measure.pi μ)) = ∫ z, F z ∂((μ (e 0)).prod (μ (e 1))) := by
  let θ := (MeasurableEquiv.piFinTwo (fun _ => Fin N))
  let project (f : D → Fin N) (k : Fin 2) := f (e k)
  have hm : Measurable project := measurable_of_countable _
  have hrow : (Measure.pi μ).map project = Measure.pi (fun k => μ (e k)) :=
    pi_map_precompose_embedding μ e
  have joint : (Measure.pi μ).map (θ ∘ project) = (μ (e 0)).prod (μ (e 1)) := by
    rw [← Measure.map_map θ.measurable hm,hrow]
    exact (measurePreserving_piFinTwo _).map_eq
  rw [← joint,integral_map (θ.measurable.comp hm).aemeasurable (measurable_of_countable F).aestronglyMeasurable]
  rfl

theorem retained_linked_pair_step_of_posterior (r : unitInterval) (c : Fin N → Bool) (e : Fin 2 ↪ Fin N)
    (hparent : ∀ i : Fin N, (cond (physicalLinkedChild hN w hw r x) (Prod.snd ⁻¹' {c i})).map Prod.fst =
      (linkedNeutralParent hN w hw (twoTypeRosterCountIndex x) r (rosterShare hN x) (c i)).map (rosterEnumeration x rfl))
    (f : Bool → Bool → ℝ) (g : Bool → ℝ) :
    (∫ a, (if a (e 0)=a (e 1) then g (x (a (e 0))) else f (x (a (e 0))) (x (a (e 1))))
      ∂(Measure.pi (fun i => (cond (physicalLinkedChild hN w hw r x) (Prod.snd ⁻¹' {c i})).map Prod.fst))) =
      linkedPairExpectation hN w hw (twoTypeRosterCountIndex x) r (rosterShare hN x)
        (c (e 0)) (c (e 1)) f g := by
  classical
  let j := twoTypeRosterCountIndex x
  let θ : ParentId j ≃ Fin N := rosterEnumeration x (show twoTypeRosterCount x=j.val from rfl)
  let ν (b : Bool) := linkedNeutralParent hN w hw j r (rosterShare hN x) b
  let (b : Bool) : IsProbabilityMeasure (ν b) := linkedNeutralParent_probability _ _ _ _ _ _ _
  have hm : Measurable θ := measurable_of_countable _
  let μ (i : Fin N) := (cond (physicalLinkedChild hN w hw r x) (Prod.snd ⁻¹' {c i})).map Prod.fst
  have hμ (i : Fin N) : μ i = (ν (c i)).map θ := hparent i
  let (i : Fin N) : IsProbabilityMeasure (μ i) := hμ i ▸
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  let F (p : Fin N × Fin N) := if p.1=p.2 then g (x p.1) else f (x p.1) (x p.2)
  change (∫ a, F (a (e 0),a (e 1)) ∂(Measure.pi μ)) = _
  rw [pairAssignment_integral μ e F,hμ,hμ,Measure.map_prod_map _ _ hm hm,
    integral_map (hm.prodMap hm).aemeasurable (measurable_of_countable F).aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with z
  have htype (a : ParentId j) : x (θ a) = parentBackground a := rosterEnumeration_type x _ a
  simp [F,htype]

theorem retained_linked_pair_step (r : unitInterval) (c : Fin N → Bool) (e : Fin 2 ↪ Fin N)
    (hj : 0 < twoTypeRosterCount x) (hk : twoTypeRosterCount x < N)
    (f : Bool → Bool → ℝ) (g : Bool → ℝ) :
    (∫ a, (if a (e 0)=a (e 1) then g (x (a (e 0))) else f (x (a (e 0))) (x (a (e 1))))
      ∂(Measure.pi (fun i => (cond (physicalLinkedChild hN w hw r x) (Prod.snd ⁻¹' {c i})).map Prod.fst))) =
      linkedPairExpectation hN w hw (twoTypeRosterCountIndex x) r (rosterShare hN x)
        (c (e 0)) (c (e 1)) f g := by
  exact retained_linked_pair_step_of_posterior hN x w hw r c e
    (fun i => physical_linked_posterior_eq_count hN x w hw r (c i) hj hk) f g

end Rhone.MarkovChain.TwoTypeAugmented
