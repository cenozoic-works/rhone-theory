/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.LinkedSelection.PhasedPartition
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Factorial.Basic

/-! # The square-root census scale of a pooled parentage sample -/

@[expose] public section
namespace Rhone.MarkovChain.TwoTypeAugmented
open MeasureTheory ProbabilityTheory Finset Set TwoTypeCapture Filter Topology
open scoped ENNReal
variable {N : ℕ}

noncomputable def noParentCoincidence (N m : ℕ) : ℝ := N.descFactorial m/(N:ℝ)^m

theorem physicalChild_unit_donor_parent (hN : 0<N) (x : Fin N → Bool) (s : ℝ) :
    (physicalLinkedChild hN (Real.exp s) (Real.exp_pos s) 1 x).map Prod.fst=uniformParent N hN := by
  simp [physicalLinkedChild,recombiningChild,donorMix,Measure.map_fst_prod]
  rw [show ({false,true} : Set Bool)=Set.univ by ext b; cases b <;> simp,
    Measure.map_apply measurable_snd MeasurableSet.univ,Set.preimage_univ,measure_univ,one_smul]

theorem physical_no_parent_coincidence (hN : 0<N) (x : Fin N → Bool) (s : ℝ) (m : ℕ) :
    let μ := physicalLinkedChild hN (Real.exp s) (Real.exp_pos s) 1 x
    (Measure.pi (fun _ : Fin m => μ)).real {y | Function.Injective (fun i => (y i).1)} = noParentCoincidence N m := by
  classical
  let μ := physicalLinkedChild hN (Real.exp s) (Real.exp_pos s) 1 x
  let : IsProbabilityMeasure μ := recombiningChild_probability _ _ _
  let F := fun (y : Fin m → Fin N × Bool) i => (y i).1
  have hmap : (Measure.pi (fun _ : Fin m => μ)).map F = Measure.pi (fun _ : Fin m => uniformParent N hN) := by
    rw [Measure.pi_map_pi (f:=fun _ : Fin m => (Prod.fst : Fin N × Bool → Fin N)) (fun _ => measurable_fst.aemeasurable)]
    simp only [μ,physicalChild_unit_donor_parent]
  let E := fun (e : Fin m ↪ Fin N) => (e : Fin m → Fin N)
  have hE : {y : Fin m → Fin N | Function.Injective y}=↑(Finset.univ.image E) := by
    ext y
    simp only [Finset.mem_coe,Finset.mem_image,Finset.mem_univ,true_and,Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨⟨y,h⟩,rfl⟩,fun ⟨e,he⟩ => he ▸ e.injective⟩
  have hsingle (e : Fin m ↪ Fin N) : (Measure.pi (fun _ : Fin m => uniformParent N hN)).real {E e}=(N:ℝ)⁻¹^m := by
    simp [measureReal_def,Measure.pi_singleton,uniformParent_singleton]
  change (Measure.pi (fun _ : Fin m => μ)).real (F ⁻¹' {y | Function.Injective y})=_
  rw [← map_measureReal_apply (measurable_of_countable F) MeasurableSet.of_discrete,hmap,hE,← sum_measureReal_singleton,
    Finset.sum_image (fun _ _ _ _ hh => Function.Embedding.ext (congrFun hh)),Finset.sum_congr rfl (fun e _ => hsingle e)]
  simp [noParentCoincidence,Fintype.card_embedding_eq,div_eq_mul_inv]

private theorem noParentCoincidence_prod (hN : 0<N) {m : ℕ} (hm : m≤N) :
    noParentCoincidence N m=∏ i ∈ range m, (1-(i:ℝ)/N) := by
  induction m with
  | zero => simp [noParentCoincidence]
  | succ m ih =>
    rw [prod_range_succ,← ih (by omega),noParentCoincidence,noParentCoincidence,Nat.descFactorial_succ,Nat.cast_mul,
      Nat.cast_sub (by omega),pow_succ]
    have hn : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    field_simp

private theorem sum_parent_opportunities (N m : ℕ) :
    (∑ i ∈ range m, (i:ℝ)/N)=((m:ℝ)*(m-1))/(2*N) := by
  rw [← Finset.sum_div]
  have he : (∑ i ∈ range m, (i:ℝ))=(m:ℝ)*(m-1)/2 := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ,ih,Nat.cast_succ]; ring
  rw [he]
  ring

theorem noParentCoincidence_bounds (hN : 0<N) {m : ℕ} (hm : m<N) :
    let t := ((m:ℝ)*(m-1))/(2*N)
    Real.exp (-t/(1-(m:ℝ)/N)) ≤ noParentCoincidence N m ∧
      noParentCoincidence N m ≤ Real.exp (-t) := by
  dsimp only
  let h := fun i : ℕ => (i:ℝ)/N
  have hn : (0:ℝ)<N := Nat.cast_pos.mpr hN
  have hmono {i j : ℕ} (hh : i≤j) : h i≤h j := div_le_div_of_nonneg_right (by exact_mod_cast hh) hn.le
  have hm1 : h m<1 := (div_lt_one hn).2 (by exact_mod_cast hm)
  have hb (i : ℕ) (hi : i∈range m) : 0<1-h i := sub_pos.mpr ((hmono (mem_range.mp hi).le).trans_lt hm1)
  have hneg (i : ℕ) : 0≤h i := div_nonneg (Nat.cast_nonneg _) hn.le
  have hlo (i : ℕ) (hi : i∈range m) : -h i/(1-h m)≤Real.log (1-h i) := by
    have hu := hmono (mem_range.mp hi).le
    have hh := Real.log_le_sub_one_of_pos (inv_pos.mpr (hb i hi))
    rw [Real.log_inv] at hh
    have he : (1-h i)⁻¹-1=h i/(1-h i) := by field_simp [(hb i hi).ne']; ring
    rw [he] at hh
    have hd := div_le_div_of_nonneg_left (hneg i) (sub_pos.mpr hm1) (sub_le_sub_left hu 1)
    rw [neg_div]
    linarith only [hh,hd]
  have hhi (i : ℕ) (hi : i∈range m) : Real.log (1-h i)≤ -h i := by linarith [Real.log_le_sub_one_of_pos (hb i hi)]
  rw [noParentCoincidence_prod hN hm.le]
  have hprod : (∏ i ∈ range m, (1-(i:ℝ)/N))=Real.exp (∑ i ∈ range m, Real.log (1-h i)) := by
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun i hi => (Real.exp_log (hb i hi)).symm
  rw [hprod,Real.exp_le_exp,Real.exp_le_exp]
  have hl := sum_le_sum hlo
  have hr := sum_le_sum hhi
  rw [← Finset.sum_div,Finset.sum_neg_distrib] at hl
  rw [Finset.sum_neg_distrib] at hr
  simpa only [h,sum_parent_opportunities] using And.intro hl hr

theorem noParentCoincidence_limit {c m : ℕ → ℕ} (hc : Tendsto c atTop atTop) {target : ℝ}
    (hsmall : Tendsto (fun n => (m n:ℝ)/c n) atTop (𝓝 0))
    (hop : Tendsto (fun n => (m n:ℝ)*(m n-1)/(2*c n)) atTop (𝓝 target)) :
    Tendsto (fun n => noParentCoincidence (c n) (m n)) atTop (𝓝 (Real.exp (-target))) := by
  have hpos : ∀ᶠ n in atTop, 0<c n := hc.eventually_gt_atTop 0
  have hl := Real.continuous_exp.continuousAt.tendsto.comp (hop.neg.div (tendsto_const_nhds.sub hsmall) (by norm_num : (1:ℝ)-0 ≠ 0))
  have hr := Real.continuous_exp.continuousAt.tendsto.comp hop.neg
  have he : ∀ᶠ n in atTop, m n<c n := by
    filter_upwards [hpos,hsmall.eventually_lt_const zero_lt_one] with n hn hm
    exact_mod_cast (div_lt_one (Nat.cast_pos.mpr hn)).1 hm
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hl) hr
  · filter_upwards [hpos,he] with n hn hm using (noParentCoincidence_bounds hn hm).1
  · filter_upwards [hpos,he] with n hn hm using (noParentCoincidence_bounds hn hm).2

theorem noParentCoincidence_sqrt_limit {c m : ℕ → ℕ} (hc : Tendsto c atTop atTop) {a : ℝ}
    (hm : Tendsto (fun n => (m n:ℝ)/Real.sqrt (c n)) atTop (𝓝 a)) :
    Tendsto (fun n => noParentCoincidence (c n) (m n)) atTop (𝓝 (Real.exp (-(a^2/2)))) := by
  have hn : Tendsto (fun n => (c n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hc
  have hs : Tendsto (fun n => Real.sqrt (c n:ℝ)) atTop atTop := Real.tendsto_sqrt_atTop.comp hn
  have hi : Tendsto (fun n => (Real.sqrt (c n:ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hs
  have hpos := hc.eventually_gt_atTop 0
  have hsmall : Tendsto (fun n => (m n:ℝ)/c n) atTop (𝓝 0) := by
    have H := hm.mul hi
    rw [mul_zero] at H
    refine H.congr' ?_
    filter_upwards [hpos] with n hcn
    have hn' : (0:ℝ)<c n := Nat.cast_pos.mpr hcn
    have he := Real.sq_sqrt hn'.le
    change _*(Real.sqrt (c n:ℝ))⁻¹=_
    rw [← div_eq_mul_inv,div_div,← sq,he]
  apply noParentCoincidence_limit hc hsmall
  have ht := ((hm.pow 2).sub hsmall).div_const 2
  rw [sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [hpos] with n hcn
  have hn' : (0:ℝ)<c n := Nat.cast_pos.mpr hcn
  change (((m n:ℝ)/Real.sqrt (c n))^2-(m n:ℝ)/c n)/2=_
  rw [div_pow,Real.sq_sqrt hn'.le]
  field_simp

private theorem class_word_product {I : Type*} [Fintype I] (a : I → Bool) (f : Bool → ℝ) :
    (∏ i, f (a i))= f false^Fintype.card {i // a i=false} * f true^Fintype.card {i // a i=true} := by
  classical
  have hh (i : I) : f (a i)=(if a i=false then f false else f true) := by cases a i <;> simp
  simp_rw [hh]
  rw [Finset.prod_ite]
  simp [Fintype.card_subtype,Bool.not_eq_false]

theorem phased_sample_no_parent_coincidence {I : Type*} [Fintype I] (hN : 0<N) (x : Fin N → Bool)
    (s : ℝ) (r : unitInterval) (hx : 0<twoTypeRosterCount x) (hx' : twoTypeRosterCount x<N)
    (a b : I → Bool) (hpos : ∀ i, 0<(linkedBackgroundLaw hN x s r).real {(a i,b i)}) :
    let μ := physicalLinkedChild hN (Real.exp s) (Real.exp_pos s) r x
    (cond (Measure.pi (fun _ : I => μ)) (phasedWordEvent x a b)).real {y | Function.Injective (fun i => (y i).1)} =
      noParentCoincidence (parentClassSize x false) (Fintype.card {i // a i=false}) *
      noParentCoincidence (parentClassSize x true) (Fintype.card {i // a i=true}) := by
  classical
  let μ := physicalLinkedChild hN (Real.exp s) (Real.exp_pos s) r x
  let P := Measure.pi (fun _ : I => μ)
  let A := phasedWordEvent x a b
  let D : Set (I → Fin N × Bool) := {y | Function.Injective (fun i => (y i).1)}
  have hE : phasedPartitionEvent x id a b = A ∩ D := by
    ext y
    constructor
    · rintro ⟨hp,hq⟩
      exact ⟨fun i => Prod.ext (hp i).2 (hp i).1,fun i j h => (hq i j).1 h⟩
    · rintro ⟨hp,hq⟩
      exact ⟨fun i => ⟨congrArg Prod.snd (hp i),congrArg Prod.fst (hp i)⟩,fun i j => hq.eq_iff⟩
  have he : (cond P A).real D=(cond P A).real (phasedPartitionEvent x id a b) := by
    simp only [measureReal_def,cond_apply (MeasurableSet.of_discrete (s:=A)),hE,← Set.inter_assoc,Set.inter_self]
  change (cond P A).real D=_
  rw [he]
  refine (phasedPartition_conditional hN x s r hx hx' id a b Function.surjective_id hpos).trans ?_
  simp only [id_eq]
  rw [class_word_product a (fun c => (parentClassSize x c:ℝ))]
  simp only [noParentCoincidence,mul_div_mul_comm]

end Rhone.MarkovChain.TwoTypeAugmented
