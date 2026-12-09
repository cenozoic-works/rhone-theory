/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.LinkedSelection.RosterPosterior

/-! # Mutation and recombination in the neutral lineage's background switch -/

@[expose] public section

namespace Rhone.MarkovChain.TwoTypeAugmented

open MeasureTheory ProbabilityTheory Finset Filter Topology TwoTypeCapture
open scoped ENNReal

noncomputable def mutatingParentHigh (a keep gain r d : unitInterval) (b : Bool) : ℝ :=
  (1-(r:ℝ))*twoTypeHighParentPosterior a keep gain b + (r:ℝ)*d

noncomputable def physicalMutatingLinkedChild {N : ℕ} (hN : 0 < N) (w : ℝ) (hw : 0 < w)
    (keep gain r : unitInterval) (x : Fin N → Bool) : Measure (Fin N × Bool) :=
  recombiningChild r (physicalRosterPair hN w hw.le keep gain x) (uniformParent N hN)

variable {N : ℕ} (hN : 0 < N) (x : Fin N → Bool) (w : ℝ) (hw : 0 < w)

noncomputable def rosterFitnessShare : unitInterval :=
  ⟨highParentFraction N w (twoTypeRosterCount x),highParentFraction_mem_Icc (twoTypeRosterCount_le x) hw.le⟩

theorem physical_mutating_posterior (keep gain r : unitInterval) (b : Bool) (p : Fin N)
    (hj : 0 < twoTypeRosterCount x) (hk : twoTypeRosterCount x < N)
    (hb : 0 < twoTypeChildLikelihood (rosterFitnessShare x w hw) keep gain b) :
    ((cond (physicalMutatingLinkedChild hN w hw keep gain r x) (Prod.snd ⁻¹' {b})).map Prod.fst).real {p} =
      let q := mutatingParentHigh (rosterFitnessShare x w hw) keep gain r (rosterShare hN x) b
      if x p then q/(twoTypeRosterCount x:ℝ) else (1-q)/((N-twoTypeRosterCount x:ℕ):ℝ) := by
  let a := rosterFitnessShare x w hw
  let j := twoTypeRosterCount x
  let q := twoTypeHighParentPosterior a keep gain b
  have hq : q ∈ Set.Icc (0:ℝ) 1 := by
    have ha := twoTypeHighParentPosterior_eq_model (N := N) (j := j) hk.le hw.le keep gain b
    change twoTypeHighParentPosterior _ _ _ _ ∈ _
    rw [show twoTypeHighParentPosterior a keep gain b = _ from ha]
    cases b <;> simp only [Bool.false_eq_true,ite_true,ite_false]
    · exact highParentGivenLow_mem_unitInterval hk.le hw.le keep.property gain.property
    · exact highParentGivenHigh_mem_unitInterval hk.le hw.le keep.property gain.property
  let μ := physicalRosterPair hN w hw.le keep gain x
  have hpos : μ (Prod.snd ⁻¹' {b}) ≠ 0 := by
    change physicalRosterPair hN w hw.le keep gain x _ ≠ 0
    rw [physicalRosterPair,dite_eq_left ⟨hj,hk⟩,twoTypeRosterParentChildPair_type_prob]
    exact (ENNReal.ofReal_pos.mpr hb).ne'
  let : IsProbabilityMeasure (cond μ (Prod.snd ⁻¹' {b})) := cond_isProbabilityMeasure hpos
  let : IsProbabilityMeasure ((cond μ (Prod.snd ⁻¹' {b})).map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  have primary : ((cond μ (Prod.snd ⁻¹' {b})).map Prod.fst).real {p} =
      if x p then q/(j:ℝ) else (1-q)/((N-j:ℕ):ℝ) := by
    change ((cond (physicalRosterPair hN w hw.le keep gain x) _).map _).real _ = _
    rw [physicalRosterPair,dite_eq_left ⟨hj,hk⟩]
    change ((cond (twoTypeRosterParentChildPair hj hk x rfl a keep gain) (Prod.snd ⁻¹' {b})).map Prod.fst).real {p} = _
    rw [conditional_twoTypeRosterParentChildPair _ _ _ _ _ _ _ _ hb]
    unfold twoTypeRosterPosterior
    rw [measureReal_def,twoTypeRosterPosterior_singleton hj hk x (rosterEnumeration x rfl)
      (rosterEnumeration_type x rfl) a keep gain b p]
    cases hh : x p <;> simp only [Bool.false_eq_true,ite_true,ite_false,ENNReal.toReal_div,ENNReal.toReal_natCast]
    · rw [ENNReal.toReal_sub_of_le (by exact_mod_cast hk.le) (by simp)]
      simp only [ENNReal.toReal_natCast,Nat.cast_sub (show j ≤ N from hk.le)]
      rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hq.2)]
    · rw [ENNReal.toReal_ofReal hq.1]
  rw [physicalMutatingLinkedChild,recombiningChild_posterior _ _ _ _ hpos]
  change (donorMix r ((cond μ (Prod.snd ⁻¹' {b})).map Prod.fst) (uniformParent N hN)).real {p} = _
  rw [donorMix_real,primary,show (uniformParent N hN).real {p} = (N:ℝ)⁻¹ by simp [measureReal_def,uniformParent_singleton]]
  have hN' : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hj' : (j:ℝ) ≠ 0 := by exact_mod_cast hj.ne'
  have hk' : (N:ℝ)-(j:ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hk.ne')
  change _ = if x p then ((1-(r:ℝ))*q+(r:ℝ)*((j:ℝ)/N))/j
    else (1-((1-(r:ℝ))*q+(r:ℝ)*((j:ℝ)/N)))/((N-j:ℕ):ℝ)
  rw [Nat.cast_sub (show j ≤ N from hk.le)]
  cases x p <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> field_simp
  ring

theorem physical_mutating_background (keep gain r : unitInterval) (b : Bool)
    (hj : 0 < twoTypeRosterCount x) (hk : twoTypeRosterCount x < N)
    (hb : 0 < twoTypeChildLikelihood (rosterFitnessShare x w hw) keep gain b) :
    (∫ p, (if x p then (1:ℝ) else 0)
      ∂((cond (physicalMutatingLinkedChild hN w hw keep gain r x) (Prod.snd ⁻¹' {b})).map Prod.fst)) =
      mutatingParentHigh (rosterFitnessShare x w hw) keep gain r (rosterShare hN x) b := by
  let j := twoTypeRosterCountIndex x
  let e : ParentId j ≃ Fin N := rosterEnumeration x rfl
  let ν := (cond (physicalMutatingLinkedChild hN w hw keep gain r x) (Prod.snd ⁻¹' {b})).map Prod.fst
  let f (p : Fin N) : ℝ := ν.real {p} * (if x p then 1 else 0)
  rw [integral_fintype Integrable.of_finite]
  change ∑ p, f p = _
  rw [← e.sum_comp f,Fintype.sum_sum_type]
  have he (p : ParentId j) : x (e p) = parentBackground p := rosterEnumeration_type x rfl p
  have hmass (p : Fin N) := physical_mutating_posterior hN x w hw keep gain r b p hj hk hb
  simp only [f,ν,hmass,he,parentBackground,Sum.elim_inl,Sum.elim_inr,Bool.false_eq_true,ite_false,ite_true,
    mul_zero,mul_one,sum_const_zero,zero_add,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  change (twoTypeRosterCount x:ℝ) * (_ / (twoTypeRosterCount x:ℝ)) = _
  field_simp [show (twoTypeRosterCount x:ℝ) ≠ 0 by exact_mod_cast hj.ne']

theorem mutatingParentHigh_complement (a keep gain r d : unitInterval)
    (h : twoTypeChildLikelihood a keep gain true ≠ 0) :
    1 - mutatingParentHigh a keep gain r d true =
      (1-(r:ℝ)) * ((1-(a:ℝ)) * gain / twoTypeChildLikelihood a keep gain true) + (r:ℝ)*(1-(d:ℝ)) := by
  unfold mutatingParentHigh twoTypeHighParentPosterior
  simp only [childTypeLikelihood,ite_true]
  field_simp
  simp only [twoTypeChildLikelihood,childTypeLikelihood,ite_true]
  ring

theorem mutatingParentHigh_low (a keep gain r d : unitInterval) :
    mutatingParentHigh a keep gain r d false =
      (1-(r:ℝ)) * ((a:ℝ) * (1-(keep:ℝ)) / twoTypeChildLikelihood a keep gain false) + (r:ℝ)*(d:ℝ) := rfl

theorem scaled_mutating_switch {I : Type*} {L : Filter I} (size : I → ℝ)
    (a keep gain r d : I → unitInterval) {x u v ρ : ℝ} (hx : 0 < x) (hx' : x < 1)
    (ha : Tendsto (fun i => (a i:ℝ)) L (𝓝 x)) (hd : Tendsto (fun i => (d i:ℝ)) L (𝓝 x))
    (hk : Tendsto (fun i => (keep i:ℝ)) L (𝓝 1)) (hg : Tendsto (fun i => (gain i:ℝ)) L (𝓝 0))
    (hr : Tendsto (fun i => (r i:ℝ)) L (𝓝 0))
    (hu : Tendsto (fun i => size i * (1-(keep i:ℝ))) L (𝓝 u))
    (hv : Tendsto (fun i => size i * (gain i:ℝ)) L (𝓝 v))
    (hρ : Tendsto (fun i => size i * (r i:ℝ)) L (𝓝 ρ)) :
    Tendsto (fun i => size i*(1-mutatingParentHigh (a i) (keep i) (gain i) (r i) (d i) true)) L
      (𝓝 ((1-x)*v/x+ρ*(1-x))) ∧
    Tendsto (fun i => size i*mutatingParentHigh (a i) (keep i) (gain i) (r i) (d i) false) L
      (𝓝 (x*u/(1-x)+ρ*x)) := by
  have hca : Tendsto (fun i => twoTypeChildLikelihood (a i) (keep i) (gain i) true) L (𝓝 x) := by
    simpa [twoTypeChildLikelihood,childTypeLikelihood] using (ha.mul hk).add (((tendsto_const_nhds (x := (1:ℝ))).sub ha).mul hg)
  have hcb : Tendsto (fun i => twoTypeChildLikelihood (a i) (keep i) (gain i) false) L (𝓝 (1-x)) := by
    simpa [twoTypeChildLikelihood,childTypeLikelihood] using
      (ha.mul ((tendsto_const_nhds (x := (1:ℝ))).sub hk)).add
        (((tendsto_const_nhds (x := (1:ℝ))).sub ha).mul ((tendsto_const_nhds (x := (1:ℝ))).sub hg))
  constructor
  · have hf := (((tendsto_const_nhds (x := (1:ℝ))).sub hr).mul
      ((((tendsto_const_nhds (x := (1:ℝ))).sub ha).mul hv).div hca hx.ne'))
    have hlim := hf.add (hρ.mul ((tendsto_const_nhds (x := (1:ℝ))).sub hd))
    apply (show Tendsto _ L (𝓝 ((1-x)*v/x+ρ*(1-x))) from by simpa using hlim).congr'
    filter_upwards [hca.eventually_ne hx.ne'] with i hi
    rw [mutatingParentHigh_complement _ _ _ _ _ hi]
    ring
  · have hf := (((tendsto_const_nhds (x := (1:ℝ))).sub hr).mul
      ((ha.mul hu).div hcb (sub_ne_zero.mpr hx'.ne')))
    have hlim := hf.add (hρ.mul hd)
    apply (show Tendsto _ L (𝓝 (x*u/(1-x)+ρ*x)) from by simpa using hlim).congr'
    filter_upwards with i
    rw [mutatingParentHigh_low]
    ring

theorem rosterFitnessShare_fraction :
    (rosterFitnessShare x w hw:ℝ) =
      (rosterShare hN x:ℝ)*w / ((rosterShare hN x:ℝ)*w + (1-(rosterShare hN x:ℝ))) := by
  let j : ℝ := twoTypeRosterCount x
  have hN' : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  change j*w/(j*w+((N:ℝ)-j)) = j/N*w/(j/N*w+(1-j/N))
  have ha : j/N*w = j*w/N := by ring
  have hb : j/N*w+(1-j/N) = (j*w+((N:ℝ)-j))/N := by field_simp
  rw [hb,ha,div_div_div_cancel_right₀ hN']

noncomputable def physicalParentHigh (keep gain r : unitInterval) (b : Bool) : ℝ :=
  ∫ p, (if x p then (1:ℝ) else 0)
    ∂((cond (physicalMutatingLinkedChild hN w hw keep gain r x) (Prod.snd ⁻¹' {b})).map Prod.fst)

theorem physical_mutating_switch_limit {I : Type*} {L : Filter I} (size : I → ℕ)
    (hsize : ∀ i, 0 < size i) (roster : (i : I) → Fin (size i) → Bool)
    (fitness : I → ℝ) (hfit : ∀ i, 0 < fitness i) (keep gain r : I → unitInterval)
    {x u v ρ : ℝ} (hx : 0 < x) (hx' : x < 1)
    (hm : ∀ i, 0 < twoTypeRosterCount (roster i) ∧ twoTypeRosterCount (roster i) < size i)
    (hd : Tendsto (fun i => (rosterShare (hsize i) (roster i):ℝ)) L (𝓝 x))
    (hw : Tendsto fitness L (𝓝 1))
    (hk : Tendsto (fun i => (keep i:ℝ)) L (𝓝 1)) (hg : Tendsto (fun i => (gain i:ℝ)) L (𝓝 0))
    (hr : Tendsto (fun i => (r i:ℝ)) L (𝓝 0))
    (hu : Tendsto (fun i => (size i:ℝ) * (1-(keep i:ℝ))) L (𝓝 u))
    (hv : Tendsto (fun i => (size i:ℝ) * (gain i:ℝ)) L (𝓝 v))
    (hρ : Tendsto (fun i => (size i:ℝ) * (r i:ℝ)) L (𝓝 ρ)) :
    let p i := physicalParentHigh (hsize i) (roster i) (fitness i) (hfit i) (keep i) (gain i) (r i)
    Tendsto (fun i => (size i:ℝ)*(1-p i true)) L (𝓝 ((1-x)*v/x+ρ*(1-x))) ∧
    Tendsto (fun i => (size i:ℝ)*p i false) L (𝓝 (x*u/(1-x)+ρ*x)) := by
  let a i := rosterFitnessShare (roster i) (fitness i) (hfit i)
  let d i := rosterShare (hsize i) (roster i)
  have ha : Tendsto (fun i => (a i:ℝ)) L (𝓝 x) := by
    have hnum := hd.mul hw
    have hden := hnum.add ((tendsto_const_nhds (x := (1:ℝ))).sub hd)
    have h := hnum.div hden (by simp : x*1+(1-x) ≠ 0)
    simp only [mul_one,add_sub_cancel,div_one] at h
    apply h.congr
    intro i
    exact (rosterFitnessShare_fraction (hsize i) (roster i) (fitness i) (hfit i)).symm
  have hl := scaled_mutating_switch (fun i => (size i:ℝ)) a keep gain r d hx hx' ha hd hk hg hr hu hv hρ
  have hp : ∀ᶠ i in L, 0 < twoTypeChildLikelihood (a i) (keep i) (gain i) true := by
    have h := (ha.mul hk).add (((tendsto_const_nhds (x := (1:ℝ))).sub ha).mul hg)
    have hh : Tendsto (fun i => twoTypeChildLikelihood (a i) (keep i) (gain i) true) L (𝓝 x) := by
      simpa [twoTypeChildLikelihood,childTypeLikelihood] using h
    exact hh.eventually_const_lt hx
  have hq : ∀ᶠ i in L, 0 < twoTypeChildLikelihood (a i) (keep i) (gain i) false := by
    have h := (ha.mul ((tendsto_const_nhds (x := (1:ℝ))).sub hk)).add
      (((tendsto_const_nhds (x := (1:ℝ))).sub ha).mul ((tendsto_const_nhds (x := (1:ℝ))).sub hg))
    have hh : Tendsto (fun i => twoTypeChildLikelihood (a i) (keep i) (gain i) false) L (𝓝 (1-x)) := by
      simpa [twoTypeChildLikelihood,childTypeLikelihood] using h
    exact hh.eventually_const_lt (sub_pos.mpr hx')
  constructor
  · apply hl.1.congr'
    filter_upwards [hp] with i hi
    rw [physicalParentHigh,physical_mutating_background _ _ _ _ _ _ _ _ (hm i).1 (hm i).2 hi]
  · apply hl.2.congr'
    filter_upwards [hq] with i hi
    rw [physicalParentHigh,physical_mutating_background _ _ _ _ _ _ _ _ (hm i).1 (hm i).2 hi]

end Rhone.MarkovChain.TwoTypeAugmented
