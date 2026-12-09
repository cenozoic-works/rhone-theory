/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.LinkedSelection.MutatingParent

/-! # Pair mergers and labelled transitions under mutation and recombination -/

@[expose] public section

namespace Rhone.MarkovChain.TwoTypeAugmented

open MeasureTheory ProbabilityTheory Finset Filter Topology TwoTypeCapture

variable {N : ℕ} (hN : 0 < N) (x : Fin N → Bool) (w : ℝ) (hw : 0 < w)
    (keep gain r : unitInterval)

noncomputable def mutatingRow (b : Bool) : Measure (Fin N) :=
  (cond (physicalMutatingLinkedChild hN w hw keep gain r x) (Prod.snd ⁻¹' {b})).map Prod.fst

noncomputable def mutatingPairRead (b c : Bool) (F : LinkedPairState → ℝ) : ℝ :=
  ∫ z : Fin N × Fin N, F (if z.1=z.2 then .inr (x z.1) else .inl (x z.1,x z.2))
    ∂((mutatingRow hN x w hw keep gain r b).prod (mutatingRow hN x w hw keep gain r c))

theorem mutatingRow_group_sum (b : Bool) (F : Bool → ℝ)
    (hj : 0 < twoTypeRosterCount x) (hk : twoTypeRosterCount x < N)
    (hb : 0 < twoTypeChildLikelihood (rosterFitnessShare x w hw) keep gain b) :
    (∑ p, (mutatingRow hN x w hw keep gain r b).real {p} * F (x p)) =
      backgroundAverage (mutatingParentHigh (rosterFitnessShare x w hw) keep gain r (rosterShare hN x) b) F := by
  let j := twoTypeRosterCountIndex x
  let e : ParentId j ≃ Fin N := rosterEnumeration x rfl
  have he (p : ParentId j) : x (e p) = parentBackground p := rosterEnumeration_type x rfl p
  rw [← e.sum_comp (fun p => (mutatingRow hN x w hw keep gain r b).real {p} * F (x p)),Fintype.sum_sum_type]
  simp only [mutatingRow,physical_mutating_posterior hN x w hw keep gain r b _ hj hk hb,he,parentBackground,
    Sum.elim_inl,Sum.elim_inr,Bool.false_eq_true,ite_false,ite_true,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  let q := mutatingParentHigh (rosterFitnessShare x w hw) keep gain r (rosterShare hN x) b
  change ((N-twoTypeRosterCount x:ℕ):ℝ)*((1-q)/((N-twoTypeRosterCount x:ℕ):ℝ)*F false)+
      (twoTypeRosterCount x:ℝ)*(q/(twoTypeRosterCount x:ℝ)*F true) = (1-q)*F false+q*F true
  field_simp [show (twoTypeRosterCount x:ℝ) ≠ 0 by exact_mod_cast hj.ne',
    show ((N-twoTypeRosterCount x:ℕ):ℝ) ≠ 0 by exact_mod_cast (Nat.sub_pos_of_lt hk).ne']

theorem mutatingPairRead_eq (b c : Bool) (F : LinkedPairState → ℝ)
    (hj : 0 < twoTypeRosterCount x) (hk : twoTypeRosterCount x < N)
    (hb : 0 < twoTypeChildLikelihood (rosterFitnessShare x w hw) keep gain b)
    (hc : 0 < twoTypeChildLikelihood (rosterFitnessShare x w hw) keep gain c) :
    let q := mutatingParentHigh (rosterFitnessShare x w hw) keep gain r (rosterShare hN x)
    mutatingPairRead hN x w hw keep gain r b c F =
      backgroundAverage (q b) (fun a => backgroundAverage (q c) (fun d => F (.inl (a,d)))) +
      q b*q c/(twoTypeRosterCount x:ℝ)*(F (.inr true)-F (.inl (true,true))) +
      (1-q b)*(1-q c)/((N-twoTypeRosterCount x:ℕ):ℝ)*(F (.inr false)-F (.inl (false,false))) := by
  classical
  let q := mutatingParentHigh (rosterFitnessShare x w hw) keep gain r (rosterShare hN x)
  let μ := mutatingRow hN x w hw keep gain r b
  let ν := mutatingRow hN x w hw keep gain r c
  let : IsFiniteMeasure μ := by unfold μ mutatingRow; infer_instance
  let : IsFiniteMeasure ν := by unfold ν mutatingRow; infer_instance
  let G (z : Bool) := F (.inr z) - F (.inl (z,z))
  have atom (p d : Fin N) : (μ.prod ν).real {(p,d)} = μ.real {p} * ν.real {d} := by
    rw [← Set.singleton_prod_singleton,measureReal_prod_prod]
  have entry (p d : Fin N) :
      F (if p=d then .inr (x p) else .inl (x p,x d)) =
        F (.inl (x p,x d)) + if d=p then G (x p) else 0 := by
    by_cases he : p=d
    · subst d; simp [G]
    · simp [he,Ne.symm he]
  have inner (p : Fin N) : (∑ d, μ.real {p} * ν.real {d} *
      F (if p=d then .inr (x p) else .inl (x p,x d))) =
      μ.real {p} * backgroundAverage (q c) (fun d => F (.inl (x p,d))) + μ.real {p}*ν.real {p}*G (x p) := by
    simp_rw [entry,mul_add,sum_add_distrib,mul_ite,mul_zero]
    simp only [sum_ite_eq',mem_univ,ite_true]
    rw [show (∑ d, μ.real {p} * ν.real {d} * F (.inl (x p,x d))) =
        μ.real {p} * ∑ d, ν.real {d} * F (.inl (x p,x d)) by simp_rw [mul_assoc,mul_sum]]
    rw [show (∑ d, ν.real {d} * F (.inl (x p,x d))) = _ from
      mutatingRow_group_sum hN x w hw keep gain r c (fun d => F (.inl (x p,d))) hj hk hc]
  have diag : (∑ p, μ.real {p}*ν.real {p}*G (x p)) =
      q b*q c/(twoTypeRosterCount x:ℝ)*G true+(1-q b)*(1-q c)/((N-twoTypeRosterCount x:ℕ):ℝ)*G false := by
    let j := twoTypeRosterCountIndex x
    let e : ParentId j ≃ Fin N := rosterEnumeration x rfl
    have he (p : ParentId j) : x (e p) = parentBackground p := rosterEnumeration_type x rfl p
    rw [← e.sum_comp (fun p => μ.real {p}*ν.real {p}*G (x p)),Fintype.sum_sum_type]
    simp only [μ,ν,mutatingRow,physical_mutating_posterior hN x w hw keep gain r b _ hj hk hb,
      physical_mutating_posterior hN x w hw keep gain r c _ hj hk hc,he,parentBackground,Sum.elim_inl,Sum.elim_inr,
      Bool.false_eq_true,ite_false,ite_true,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    change ((N-twoTypeRosterCount x:ℕ):ℝ)*(((1-q b)/_)*((1-q c)/_)*G false)+
      (twoTypeRosterCount x:ℝ)*((q b/_)*(q c/_)*G true) = _
    field_simp [show (twoTypeRosterCount x:ℝ) ≠ 0 by exact_mod_cast hj.ne',
      show ((N-twoTypeRosterCount x:ℕ):ℝ) ≠ 0 by exact_mod_cast (Nat.sub_pos_of_lt hk).ne']
    ring
  unfold mutatingPairRead
  change (∫ z : Fin N × Fin N, _ ∂(μ.prod ν)) = _
  rw [integral_fintype Integrable.of_finite,Fintype.sum_prod_type]
  simp only [atom,smul_eq_mul,inner,sum_add_distrib,diag,add_assoc]
  rw [show (∑ p, μ.real {p} * backgroundAverage (q c) (fun d => F (.inl (x p,d)))) = _
    from mutatingRow_group_sum hN x w hw keep gain r b (fun a => backgroundAverage (q c) (fun d => F (.inl (a,d)))) hj hk hb]

theorem mutating_child_observation (b : Bool)
    (hj : 0 < twoTypeRosterCount x) (hk : twoTypeRosterCount x < N)
    (hb : 0 < twoTypeChildLikelihood (rosterFitnessShare x w hw) keep gain b) :
    physicalMutatingLinkedChild hN w hw keep gain r x (Prod.snd ⁻¹' {b}) ≠ 0 := by
  have he := congrArg (fun μ : Measure Bool => μ {b}) (recombiningChild_marginal r
    (physicalRosterPair hN w hw.le keep gain x) (uniformParent N hN))
  simp only [Measure.map_apply measurable_snd (measurableSet_singleton _)] at he
  unfold physicalMutatingLinkedChild
  rw [he,physicalRosterPair,dite_eq_left ⟨hj,hk⟩,twoTypeRosterParentChildPair_type_prob]
  exact (ENNReal.ofReal_pos.mpr hb).ne'

theorem physical_mutating_pair_conditional (offspring : Fin N → Bool) (e : Fin 2 ↪ Fin N) (F : LinkedPairState → ℝ)
    (hj : 0 < twoTypeRosterCount x) (hk : twoTypeRosterCount x < N)
    (hobs : ∀ i, 0 < twoTypeChildLikelihood (rosterFitnessShare x w hw) keep gain (offspring i)) :
    let μ := physicalMutatingLinkedChild hN w hw keep gain r x
    (∫ z, F (if z.1 (e 0)=z.1 (e 1) then .inr (x (z.1 (e 0))) else .inl (x (z.1 (e 0)),x (z.1 (e 1))))
      ∂(cond (independentParentChildArrays (fun _ : Fin N => μ)) (Prod.snd ⁻¹' {offspring}))) =
      mutatingPairRead hN x w hw keep gain r (offspring (e 0)) (offspring (e 1)) F := by
  let μ := physicalMutatingLinkedChild hN w hw keep gain r x
  let : IsProbabilityMeasure μ := recombiningChild_probability _ _ _
  let hpos (i : Fin N) : μ (Prod.snd ⁻¹' {offspring i}) ≠ 0 :=
    mutating_child_observation hN x w hw keep gain r _ hj hk (hobs i)
  let row i := mutatingRow hN x w hw keep gain r (offspring i)
  let (i : Fin N) : IsProbabilityMeasure (cond μ (Prod.snd ⁻¹' {offspring i})) := cond_isProbabilityMeasure (hpos i)
  let (i : Fin N) : IsProbabilityMeasure (row i) := (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr
    (inferInstanceAs (IsProbabilityMeasure (cond μ (Prod.snd ⁻¹' {offspring i}))))
  let G (z : Fin N × Fin N) := F (if z.1=z.2 then .inr (x z.1) else .inl (x z.1,x z.2))
  have h := pairAssignment_integral row e G
  rw [← show (cond (independentParentChildArrays (fun _ : Fin N => μ)) (Prod.snd ⁻¹' {offspring})).map Prod.fst =
    Measure.pi row from conditional_independentParentChildArrays _ _ hpos] at h
  rw [integral_map measurable_fst.aemeasurable (measurable_of_countable _).aestronglyMeasurable] at h
  exact h

def parentFlip (q : Bool → ℝ) (b : Bool) : ℝ := if b then 1-q b else q b

noncomputable def mutatingGenerator (x : ℝ) (rate : Bool → ℝ) (b c : Bool) (F : LinkedPairState → ℝ) :=
  rate b*(F (.inl (!b,c))-F (.inl (b,c))) + rate c*(F (.inl (b,!c))-F (.inl (b,c))) +
    if b=c then (F (.inr b)-F (.inl (b,b)))/(if b then x else 1-x) else 0

theorem scaled_mutatingPairRead (b c : Bool) (F : LinkedPairState → ℝ)
    (hj : 0 < twoTypeRosterCount x) (hk : twoTypeRosterCount x < N)
    (hb : 0 < twoTypeChildLikelihood (rosterFitnessShare x w hw) keep gain b)
    (hc : 0 < twoTypeChildLikelihood (rosterFitnessShare x w hw) keep gain c) :
    let q := mutatingParentHigh (rosterFitnessShare x w hw) keep gain r (rosterShare hN x)
    (N:ℝ)*(mutatingPairRead hN x w hw keep gain r b c F - F (.inl (b,c))) =
      ((N:ℝ)*parentFlip q b)*(F (.inl (!b,c))-F (.inl (b,c))) +
      ((N:ℝ)*parentFlip q c)*(F (.inl (b,!c))-F (.inl (b,c))) +
      ((N:ℝ)*parentFlip q b)*parentFlip q c*
        (F (.inl (!b,!c))-F (.inl (!b,c))-F (.inl (b,!c))+F (.inl (b,c))) +
      q b*q c/(rosterShare hN x:ℝ)*(F (.inr true)-F (.inl (true,true))) +
      (1-q b)*(1-q c)/(1-(rosterShare hN x:ℝ))*(F (.inr false)-F (.inl (false,false))) := by
  rw [mutatingPairRead_eq _ _ _ _ _ _ _ _ _ _ hj hk hb hc,Nat.cast_sub hk.le]
  have hN' : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hj' : (twoTypeRosterCount x:ℝ) ≠ 0 := by exact_mod_cast hj.ne'
  have hk' : (N:ℝ)-(twoTypeRosterCount x:ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hk.ne')
  have hlow : 1-(rosterShare hN x:ℝ) = ((N:ℝ)-twoTypeRosterCount x)/N := by
    change 1-(twoTypeRosterCount x:ℝ)/(N:ℝ) = _
    field_simp
  rw [hlow]
  cases b <;> cases c <;> simp only [parentFlip,Bool.false_eq_true,ite_true,ite_false,Bool.not_true,Bool.not_false,
    backgroundAverage,rosterShare] <;> field_simp <;> ring

theorem mutatingPair_generator_limit {I : Type*} {L : Filter I} (size : I → ℕ)
    (hsize : ∀ i, 0 < size i) (roster : (i : I) → Fin (size i) → Bool)
    (fitness : I → ℝ) (hfit : ∀ i, 0 < fitness i) (keep gain r : I → unitInterval)
    {x : ℝ} (hx : 0 < x) (hx' : x < 1) (rate : Bool → ℝ)
    (hm : ∀ i, 0 < twoTypeRosterCount (roster i) ∧ twoTypeRosterCount (roster i) < size i)
    (hobs : ∀ i b, 0 < twoTypeChildLikelihood (rosterFitnessShare (roster i) (fitness i) (hfit i)) (keep i) (gain i) b)
    (hd : Tendsto (fun i => (rosterShare (hsize i) (roster i):ℝ)) L (𝓝 x))
    (hinf : Tendsto (fun i => (size i:ℝ)) L atTop)
    (hflip : ∀ b, Tendsto (fun i => (size i:ℝ)*parentFlip
      (physicalParentHigh (hsize i) (roster i) (fitness i) (hfit i) (keep i) (gain i) (r i)) b) L (𝓝 (rate b)))
    (b c : Bool) (F : LinkedPairState → ℝ) :
    Tendsto (fun i => (size i:ℝ)*(mutatingPairRead (hsize i) (roster i) (fitness i) (hfit i)
      (keep i) (gain i) (r i) b c F-F (.inl (b,c)))) L (𝓝 (mutatingGenerator x rate b c F)) := by
  let q i := mutatingParentHigh (rosterFitnessShare (roster i) (fitness i) (hfit i))
    (keep i) (gain i) (r i) (rosterShare (hsize i) (roster i))
  have he (i k) : physicalParentHigh (hsize i) (roster i) (fitness i) (hfit i) (keep i) (gain i) (r i) k = q i k :=
    physical_mutating_background _ _ _ _ _ _ _ _ (hm i).1 (hm i).2 (hobs i k)
  have hS (k : Bool) : Tendsto (fun i => (size i:ℝ)*parentFlip (q i) k) L (𝓝 (rate k)) := by
    have hf := hflip k
    simp only [parentFlip,he] at hf ⊢
    exact hf
  have h0 (k : Bool) : Tendsto (fun i => parentFlip (q i) k) L (𝓝 0) := by
    apply ((hS k).div_atTop hinf).congr'
    filter_upwards with i
    exact mul_div_cancel_left₀ _ (by exact_mod_cast (hsize i).ne')
  have h1 := tendsto_const_nhds (f := L) (x := (1:ℝ))
  have hq (k : Bool) : Tendsto (fun i => q i k) L (𝓝 (if k then (1:ℝ) else 0)) := by
    cases k with
    | false => exact h0 false
    | true => simpa [parentFlip] using h1.sub (h0 true)
  have e1 := (hS b).mul_const (F (.inl (!b,c))-F (.inl (b,c)))
  have e2 := (hS c).mul_const (F (.inl (b,!c))-F (.inl (b,c)))
  have e3 := ((hS b).mul (h0 c)).mul_const
    (F (.inl (!b,!c))-F (.inl (!b,c))-F (.inl (b,!c))+F (.inl (b,c)))
  have e4 := (((hq b).mul (hq c)).div hd hx.ne').mul_const (F (.inr true)-F (.inl (true,true)))
  have e5 := (((h1.sub (hq b)).mul (h1.sub (hq c))).div (h1.sub hd) (sub_ne_zero.mpr hx'.ne')).mul_const
    (F (.inr false)-F (.inl (false,false)))
  simp_rw [fun i => scaled_mutatingPairRead (hsize i) (roster i) (fitness i) (hfit i)
    (keep i) (gain i) (r i) b c F (hm i).1 (hm i).2 (hobs i b) (hobs i c)]
  have full := (((e1.add e2).add e3).add e4).add e5
  cases b <;> cases c <;> simpa [q,mutatingGenerator,div_eq_mul_inv,mul_comm] using full

theorem physical_mutating_pair_generator {I : Type*} {L : Filter I} (size : I → ℕ)
    (hsize : ∀ i, 0 < size i) (roster : (i : I) → Fin (size i) → Bool)
    (fitness : I → ℝ) (hfit : ∀ i, 0 < fitness i) (keep gain r : I → unitInterval)
    {x u v ρ : ℝ} (hx : 0 < x) (hx' : x < 1) (hinf : Tendsto (fun i => (size i:ℝ)) L atTop)
    (hm : ∀ i, 0 < twoTypeRosterCount (roster i) ∧ twoTypeRosterCount (roster i) < size i)
    (hobs : ∀ i b, 0 < twoTypeChildLikelihood (rosterFitnessShare (roster i) (fitness i) (hfit i)) (keep i) (gain i) b)
    (hd : Tendsto (fun i => (rosterShare (hsize i) (roster i):ℝ)) L (𝓝 x))
    (hw : Tendsto fitness L (𝓝 1)) (hk : Tendsto (fun i => (keep i:ℝ)) L (𝓝 1))
    (hg : Tendsto (fun i => (gain i:ℝ)) L (𝓝 0)) (hr : Tendsto (fun i => (r i:ℝ)) L (𝓝 0))
    (hu : Tendsto (fun i => (size i:ℝ) * (1-(keep i:ℝ))) L (𝓝 u))
    (hv : Tendsto (fun i => (size i:ℝ) * (gain i:ℝ)) L (𝓝 v))
    (hρ : Tendsto (fun i => (size i:ℝ) * (r i:ℝ)) L (𝓝 ρ))
    (b c : Bool) (F : LinkedPairState → ℝ) :
    Tendsto (fun i => (size i:ℝ)*(mutatingPairRead (hsize i) (roster i) (fitness i) (hfit i)
      (keep i) (gain i) (r i) b c F-F (.inl (b,c)))) L
      (𝓝 (mutatingGenerator x (fun z => if z then (1-x)*v/x+ρ*(1-x) else x*u/(1-x)+ρ*x) b c F)) := by
  apply mutatingPair_generator_limit size hsize roster fitness hfit keep gain r hx hx' _ hm hobs hd hinf _ b c F
  have h := physical_mutating_switch_limit size hsize roster fitness hfit keep gain r hx hx' hm hd hw hk hg hr hu hv hρ
  intro z
  cases z with
  | false => exact h.2
  | true => exact h.1

end Rhone.MarkovChain.TwoTypeAugmented
