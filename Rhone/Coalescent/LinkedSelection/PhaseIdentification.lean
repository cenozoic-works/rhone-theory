/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.LinkedSelection.FitnessIdentification
public import Rhone.Coalescent.LinkedSelection.RosterPosterior

/-! # Linkage information in the selected backgrounds of a child and its neutral parent -/

@[expose] public section
namespace Rhone.MarkovChain.TwoTypeAugmented
open MeasureTheory ProbabilityTheory Finset Set TwoTypeCapture
open scoped ENNReal

variable {N : ℕ}

def linkedBackgroundRead (x : Fin N → Bool) (z : Fin N × Bool) : Bool × Bool := (x z.1,z.2)

noncomputable def linkedBackgroundLaw (hN : 0<N) (x : Fin N → Bool) (s : ℝ) (r : unitInterval) :
    Measure (Bool × Bool) :=
  (physicalLinkedChild hN (Real.exp s) (Real.exp_pos s) r x).map (linkedBackgroundRead x)

theorem linkedBackground_selected_high (hN : 0<N) (x : Fin N → Bool) (s : ℝ) (r : unitInterval) :
    ((linkedBackgroundLaw hN x s r).map Prod.snd).real {true} =
      wfSelectedFrequency s ((twoTypeRosterCount x:ℝ)/N) := by
  rw [linkedBackgroundLaw,Measure.map_map measurable_snd (measurable_of_countable _)]
  change ((physicalLinkedChild hN (Real.exp s) (Real.exp_pos s) r x).map Prod.snd).real {true} = _
  rw [physicalLinkedChild_selected]
  simp only [bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton true) (Set.mem_singleton _) (by decide : false ∉ ({true} : Set Bool))]
  simpa [rosterChildParameter,highChildProb,twoTypeRosterCountIndex] using highParentFraction_exp hN s (twoTypeRosterCountIndex x)

theorem linkedBackground_high_given_child (hN : 0<N) (x : Fin N → Bool) (s : ℝ) (r : unitInterval) (b : Bool)
    (hj : 0<twoTypeRosterCount x) (hk : twoTypeRosterCount x<N) :
    ((cond (linkedBackgroundLaw hN x s r) (Prod.snd ⁻¹' {b})).map Prod.fst).real {true} =
      linkedHighChance r (rosterShare hN x) b := by
  let μ := physicalLinkedChild hN (Real.exp s) (Real.exp_pos s) r x
  let V := (cond μ (Prod.snd ⁻¹' {b})).map Prod.fst
  let T := univ.filter fun i : Fin N => x i=true
  have hT : (T : Set (Fin N)) = x ⁻¹' {true} := by ext i; simp [T]
  have hmaps : ((cond (linkedBackgroundLaw hN x s r) (Prod.snd ⁻¹' {b})).map Prod.fst).real {true} =
      V.real (T : Set (Fin N)) := by
    rw [hT]
    change (((cond (μ.map (linkedBackgroundRead x)) (Prod.snd ⁻¹' {b})).map Prod.fst) {true}).toReal =
      (((cond μ (Prod.snd ⁻¹' {b})).map Prod.fst) (x ⁻¹' {true})).toReal
    congr 1
    rw [Measure.map_apply measurable_fst (measurableSet_singleton _),
      Measure.map_apply measurable_fst ((measurableSet_singleton _).preimage (measurable_of_countable x)),
      cond_apply ((measurableSet_singleton _).preimage measurable_snd),cond_apply ((measurableSet_singleton _).preimage measurable_snd),
      Measure.map_apply (measurable_of_countable _) ((measurableSet_singleton _).preimage measurable_snd),
      Measure.map_apply (measurable_of_countable _) (((measurableSet_singleton _).preimage measurable_snd).inter
        ((measurableSet_singleton _).preimage measurable_fst))]
    rfl
  let : IsFiniteMeasure V := Measure.isFiniteMeasure_map _ _
  have hj' : (twoTypeRosterCount x:ℝ) ≠ 0 := (Nat.cast_pos.mpr hj).ne'
  have hrow (i : Fin N) (hi : i ∈ T) : V.real {i} = linkedHighChance r (rosterShare hN x) b/(twoTypeRosterCount x:ℝ) := by
    have hxi : x i=true := (Finset.mem_filter.mp hi).2
    rw [show V.real {i} = _ from physical_linked_posterior_singleton hN x (Real.exp s) (Real.exp_pos s) r b i hj hk
      (inherited_roster_likelihood_pos x (Real.exp s) (Real.exp_pos s) b hj hk)]
    simp [hxi]
  have hcard : T.card=twoTypeRosterCount x := by simp [T,twoTypeRosterCount,Fintype.card_subtype]
  rw [hmaps,← sum_measureReal_singleton,Finset.sum_congr rfl hrow,Finset.sum_const,nsmul_eq_mul,hcard]
  field_simp

theorem linkedBackground_cross_given_low (hN : 0<N) (x : Fin N → Bool) (s : ℝ) (r : unitInterval)
    (hj : 0<twoTypeRosterCount x) (hk : twoTypeRosterCount x<N) :
    ((cond (linkedBackgroundLaw hN x s r) (Prod.snd ⁻¹' {false})).map Prod.fst).real {true} =
      (r:ℝ)*((twoTypeRosterCount x:ℝ)/N) := by
  simpa [linkedHighChance,rosterShare] using linkedBackground_high_given_child hN x s r false hj hk

theorem linkedBackgroundLaw_identifies (hN : 0<N) (x : Fin N → Bool)
    (hj : 0<twoTypeRosterCount x) (hk : twoTypeRosterCount x<N) (s t : ℝ) (r d : unitInterval) :
    linkedBackgroundLaw hN x s r=linkedBackgroundLaw hN x t d ↔ s=t ∧ r=d := by
  have hn : (0:ℝ)<N := Nat.cast_pos.mpr hN
  have hf : 0<(twoTypeRosterCount x:ℝ)/N := div_pos (Nat.cast_pos.mpr hj) hn
  have hf' : (twoTypeRosterCount x:ℝ)/N<1 := (div_lt_one hn).2 (by exact_mod_cast hk)
  constructor
  · intro he
    have hs := congrArg (fun m : Measure (Bool × Bool) => (m.map Prod.snd).real {true}) he
    have hr := congrArg (fun m : Measure (Bool × Bool) => ((cond m (Prod.snd ⁻¹' {false})).map Prod.fst).real {true}) he
    rw [linkedBackground_selected_high,linkedBackground_selected_high] at hs
    rw [linkedBackground_cross_given_low hN x s r hj hk,linkedBackground_cross_given_low hN x t d hj hk] at hr
    exact ⟨wfSelectedFrequency_injective hf hf' hs,Subtype.ext (mul_right_cancel₀ hf.ne' hr)⟩
  · rintro ⟨rfl,rfl⟩
    rfl

instance (hN : 0<N) (x : Fin N → Bool) (s : ℝ) (r : unitInterval) : IsProbabilityMeasure (linkedBackgroundLaw hN x s r) := by
  let : IsProbabilityMeasure (physicalLinkedChild hN (Real.exp s) (Real.exp_pos s) r x) := recombiningChild_probability _ _ _
  exact (Measure.isProbabilityMeasure_map_iff (measurable_of_countable (linkedBackgroundRead x)).aemeasurable).2 inferInstance

private theorem background_child_positive (hN : 0<N) (x : Fin N → Bool) (s : ℝ) (r : unitInterval)
    (hj : 0<twoTypeRosterCount x) (hk : twoTypeRosterCount x<N) (b : Bool) :
    linkedBackgroundLaw hN x s r (Prod.snd ⁻¹' {b}) ≠ 0 := by
  rw [linkedBackgroundLaw,Measure.map_apply (measurable_of_countable _) ((measurableSet_singleton b).preimage measurable_snd)]
  change physicalLinkedChild hN (Real.exp s) (Real.exp_pos s) r x (Prod.snd ⁻¹' {b}) ≠ 0
  have H := congrArg (fun μ : Measure Bool => μ {b}) (recombiningChild_marginal r
    (physicalRosterPair hN (Real.exp s) (Real.exp_pos s).le 1 0 x) (uniformParent N hN))
  simp only [Measure.map_apply measurable_snd (measurableSet_singleton _)] at H
  change recombiningChild r _ _ _ ≠ 0
  rw [H,physicalRosterPair,dite_eq_left ⟨hj,hk⟩,twoTypeRosterParentChildPair_type_prob]
  exact (ENNReal.ofReal_pos.mpr (inherited_roster_likelihood_pos x (Real.exp s) (Real.exp_pos s) b hj hk)).ne'

private theorem bool_real_atom (μ : Measure Bool) [IsProbabilityMeasure μ] (a : Bool) :
    μ.real {a} = (if a then μ.real {true} else 1-μ.real {true}) := by
  cases a with
  | true => rfl
  | false =>
    rw [show ({false} : Set Bool)={true}ᶜ by ext b; cases b <;> simp,
      probReal_compl_eq_one_sub (measurableSet_singleton _)]
    rfl

theorem linkedBackground_atom (hN : 0<N) (x : Fin N → Bool) (s : ℝ) (r : unitInterval)
    (hj : 0<twoTypeRosterCount x) (hk : twoTypeRosterCount x<N) (a b : Bool) :
    (linkedBackgroundLaw hN x s r).real {(a,b)} =
      let p := wfSelectedFrequency s ((twoTypeRosterCount x:ℝ)/N)
      let h := linkedHighChance r (rosterShare hN x) b
      (if b then p else 1-p)*(if a then h else 1-h) := by
  let μ := linkedBackgroundLaw hN x s r
  let B : Set (Bool × Bool) := Prod.snd ⁻¹' {b}
  let A : Set (Bool × Bool) := Prod.fst ⁻¹' {a}
  have hmB : MeasurableSet B := (measurableSet_singleton b).preimage measurable_snd
  let : IsProbabilityMeasure (cond μ B) := cond_isProbabilityMeasure (background_child_positive hN x s r hj hk b)
  let : IsProbabilityMeasure ((cond μ B).map Prod.fst) := (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure (μ.map Prod.snd) := (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
  have hab : B ∩ A = {(a,b)} := by ext ⟨i,j⟩; simp [B,A,Prod.ext_iff,and_comm]
  have hm := congrArg ENNReal.toReal (cond_mul_eq_inter hmB A μ)
  rw [ENNReal.toReal_mul,hab] at hm
  have he : μ.real {(a,b)}=(μ.map Prod.snd).real {b}*((cond μ B).map Prod.fst).real {a} := by
    rw [map_measureReal_apply measurable_snd (measurableSet_singleton b),map_measureReal_apply measurable_fst (measurableSet_singleton a),mul_comm]
    exact hm.symm
  rw [he,bool_real_atom (μ.map Prod.snd) b,bool_real_atom ((cond μ B).map Prod.fst) a]
  dsimp only [μ,B]
  rw [linkedBackground_selected_high,linkedBackground_high_given_child hN x s r b hj hk]

theorem linkedBackground_unknown_roster_iff {M : ℕ} (hN : 0<N) (hM : 0<M)
    (x : Fin N → Bool) (y : Fin M → Bool) (s t : ℝ) (r d : unitInterval)
    (hx : 0<twoTypeRosterCount x) (hx' : twoTypeRosterCount x<N)
    (hy : 0<twoTypeRosterCount y) (hy' : twoTypeRosterCount y<M) :
    let f := ((twoTypeRosterCount x:ℝ)/N)
    let g := ((twoTypeRosterCount y:ℝ)/M)
    linkedBackgroundLaw hN x s r=linkedBackgroundLaw hM y t d ↔
      r=d ∧ wfSelectedFrequency s f=wfSelectedFrequency t g ∧ ((r:ℝ)=0 ∨ f=g) := by
  dsimp only
  constructor
  · intro he
    have hp := congrArg (fun μ : Measure (Bool × Bool) => (μ.map Prod.snd).real {true}) he
    rw [linkedBackground_selected_high,linkedBackground_selected_high] at hp
    have hu (b : Bool) := congrArg (fun μ : Measure (Bool × Bool) => ((cond μ (Prod.snd ⁻¹' {b})).map Prod.fst).real {true}) he
    have hr (b : Bool) := (linkedBackground_high_given_child hN x s r b hx hx').symm.trans
      ((hu b).trans (linkedBackground_high_given_child hM y t d b hy hy'))
    have h0 := hr false
    have h1 := hr true
    simp only [linkedHighChance,Bool.false_eq_true,ite_false,mul_zero,zero_add,ite_true,mul_one] at h0 h1
    have hd : (r:ℝ)=(d:ℝ) := by linarith
    rw [← hd] at h0
    exact ⟨Subtype.ext hd,hp,or_iff_not_imp_left.mpr fun hn => mul_left_cancel₀ hn h0⟩
  · rintro ⟨rfl,hp,hf⟩
    apply Measure.ext_of_singleton
    rintro ⟨a,b⟩
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1
    change (linkedBackgroundLaw hN x s r).real {(a,b)}=(linkedBackgroundLaw hM y t r).real {(a,b)}
    rw [linkedBackground_atom hN x s r hx hx',linkedBackground_atom hM y t r hy hy']
    rcases hf with hzero | heq
    · simp [linkedHighChance,hp,hzero]
    · simp only [hp]
      simp [linkedHighChance,rosterShare,heq]

theorem linkedBackground_identifies_without_frequency {M : ℕ} (hN : 0<N) (hM : 0<M)
    (x : Fin N → Bool) (y : Fin M → Bool) (s t : ℝ) (r d : unitInterval) (hr : 0<(r:ℝ))
    (hx : 0<twoTypeRosterCount x) (hx' : twoTypeRosterCount x<N)
    (hy : 0<twoTypeRosterCount y) (hy' : twoTypeRosterCount y<M) :
    linkedBackgroundLaw hN x s r=linkedBackgroundLaw hM y t d ↔
      r=d ∧ ((twoTypeRosterCount x:ℝ)/N)=(twoTypeRosterCount y:ℝ)/M ∧ s=t := by
  refine (linkedBackground_unknown_roster_iff hN hM x y s t r d hx hx' hy hy').trans ?_
  constructor
  · rintro ⟨hd,hp,hf⟩
    have he := hf.resolve_left hr.ne'
    rw [he] at hp
    have hg : 0<(twoTypeRosterCount y:ℝ)/M := div_pos (Nat.cast_pos.mpr hy) (Nat.cast_pos.mpr hM)
    have hg' : (twoTypeRosterCount y:ℝ)/M<1 := (div_lt_one (Nat.cast_pos.mpr hM)).2 (by exact_mod_cast hy')
    exact ⟨hd,he,wfSelectedFrequency_injective hg hg' hp⟩
  · rintro ⟨hd,hf,rfl⟩
    exact ⟨hd,congrArg _ hf,Or.inr hf⟩

theorem linkedBackground_donor_inverse (hN : 0<N) (x : Fin N → Bool) (s : ℝ) (r : unitInterval)
    (hx : 0<twoTypeRosterCount x) (hx' : twoTypeRosterCount x<N) :
    let μ := linkedBackgroundLaw hN x s r
    let H (b : Bool) := ((cond μ (Prod.snd ⁻¹' {b})).map Prod.fst).real {true}
    1-H true+H false = (r:ℝ) ∧ (0<(r:ℝ) → H false/(1-H true+H false)=(twoTypeRosterCount x:ℝ)/N) := by
  dsimp only
  rw [linkedBackground_high_given_child hN x s r true hx hx',linkedBackground_high_given_child hN x s r false hx hx']
  simp only [linkedHighChance,Bool.false_eq_true,ite_false,mul_zero,zero_add,ite_true,mul_one]
  have he : 1-(1-(r:ℝ)+(r:ℝ)*(rosterShare hN x))+(r:ℝ)*(rosterShare hN x)=(r:ℝ) := by ring
  rw [he]
  refine ⟨rfl,fun hr => ?_⟩
  change (r:ℝ)*((twoTypeRosterCount x:ℝ)/N)/r=_
  rw [mul_div_cancel_left₀ _ hr.ne']

theorem linkedBackground_zero_donor_alias :
    ∃ x y : Fin 3 → Bool, twoTypeRosterCount x=1 ∧ twoTypeRosterCount y=2 ∧
      linkedBackgroundLaw (by decide) x (Real.log 2) 0 =
        linkedBackgroundLaw (by decide) y (Real.log (1/2)) 0 := by
  obtain ⟨x,hx⟩ := twoTypeRosterCountIndex_surjective 3 (1 : Fin 4)
  obtain ⟨y,hy⟩ := twoTypeRosterCountIndex_surjective 3 (2 : Fin 4)
  have hx' : twoTypeRosterCount x=1 := congrArg Fin.val hx
  have hy' : twoTypeRosterCount y=2 := congrArg Fin.val hy
  refine ⟨x,y,hx',hy',?_⟩
  apply (linkedBackground_unknown_roster_iff (by decide) (by decide) x y _ _ _ _ (by omega) (by omega) (by omega) (by omega)).2
  norm_num [hx',hy',wfSelectedFrequency,wfSelectionNormalizer,Real.exp_log (by norm_num : 0<(2:ℝ)),
    Real.exp_log (by norm_num : 0<(1/2:ℝ))]

end Rhone.MarkovChain.TwoTypeAugmented
