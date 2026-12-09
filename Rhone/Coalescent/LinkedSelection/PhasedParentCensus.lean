/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.LinkedSelection.PhaseIdentification

/-! # Counting parental classes from phased pairs and neutral-parent coincidence -/

@[expose] public section
namespace Rhone.MarkovChain.TwoTypeAugmented
open MeasureTheory ProbabilityTheory Finset Set TwoTypeCapture
open scoped ENNReal
variable {N : ℕ}

abbrev LinkedPhasedPairRead := (Bool × Bool) × (Bool × Bool) × Bool

def phasedPairRead (x : Fin N → Bool) (z : (Fin N × Bool) × (Fin N × Bool)) : LinkedPhasedPairRead :=
  (linkedBackgroundRead x z.1,linkedBackgroundRead x z.2,decide (z.1.1=z.2.1))

noncomputable def phasedPairLaw (hN : 0<N) (x : Fin N → Bool) (s : ℝ) (r : unitInterval) :
    Measure LinkedPhasedPairRead :=
  let μ := physicalLinkedChild hN (Real.exp s) (Real.exp_pos s) r x
  (μ.prod μ).map (phasedPairRead x)

theorem linkedGeneration_two_phased_children (hN : 0<N) (z : LinkedGeneration N) (s : ℝ)
    (r : unitInterval) (e : Fin 2 ↪ Fin N) :
    (linkedGenerationRow hN s r z).map (fun y => phasedPairRead (fun i => (z i).2) (y (e 0),y (e 1))) =
      phasedPairLaw hN (fun i => (z i).2) s r := by
  let x := fun i => (z i).2
  let μ := physicalLinkedChild hN (Real.exp s) (Real.exp_pos s) r x
  let : IsProbabilityMeasure μ := recombiningChild_probability _ _ _
  let P := fun (y : LinkedGeneration N) (k : Fin 2) => y (e k)
  let θ := MeasurableEquiv.piFinTwo (fun _ => Fin N × Bool)
  have hP : (Measure.pi (fun _ : Fin N => μ)).map P=Measure.pi (fun _ : Fin 2 => μ) :=
    pi_map_precompose_embedding (fun _ : Fin N => μ) e
  have hj : (Measure.pi (fun _ : Fin N => μ)).map (θ ∘ P)=μ.prod μ := by
    rw [← Measure.map_map θ.measurable (measurable_of_countable P),hP]
    exact (measurePreserving_piFinTwo _).map_eq
  change (Measure.pi (fun _ : Fin N => μ)).map ((phasedPairRead x) ∘ (θ ∘ P)) = (μ.prod μ).map (phasedPairRead x)
  rw [← Measure.map_map (measurable_of_countable _) (measurable_of_countable _),hj]

theorem phasedPairLaw_marginal (hN : 0<N) (x : Fin N → Bool) (s : ℝ) (r : unitInterval) :
    (phasedPairLaw hN x s r).map Prod.fst = linkedBackgroundLaw hN x s r := by
  let μ := physicalLinkedChild hN (Real.exp s) (Real.exp_pos s) r x
  let : IsProbabilityMeasure μ := recombiningChild_probability _ _ _
  rw [phasedPairLaw,Measure.map_map measurable_fst (measurable_of_countable _)]
  change (μ.prod μ).map (linkedBackgroundRead x ∘ Prod.fst) = _
  rw [← Measure.map_map (measurable_of_countable _) measurable_fst,Measure.map_fst_prod]
  simp [linkedBackgroundLaw,μ]

def parentClassSize (x : Fin N → Bool) (b : Bool) := (univ.filter fun i => x i=b).card

theorem parentClassSize_true (x : Fin N → Bool) : parentClassSize x true=twoTypeRosterCount x := by
  simp [parentClassSize,twoTypeRosterCount,Fintype.card_subtype]

theorem parentClassSize_false (x : Fin N → Bool) : parentClassSize x false=N-twoTypeRosterCount x := by
  simpa [parentClassSize,Fintype.card_subtype] using lowRosterCount x

private theorem joint_atom_eq_cond {I : Type*} [MeasurableSpace I] [MeasurableSingletonClass I]
    (μ : Measure (I × Bool)) [IsFiniteMeasure μ] (i : I) (b : Bool) :
    μ.real {(i,b)}=μ.real (Prod.snd ⁻¹' {b})*((cond μ (Prod.snd ⁻¹' {b})).map Prod.fst).real {i} := by
  let B : Set (I × Bool) := Prod.snd ⁻¹' {b}
  let A : Set (I × Bool) := Prod.fst ⁻¹' {i}
  have hm := congrArg ENNReal.toReal (cond_mul_eq_inter ((measurableSet_singleton b).preimage measurable_snd) A μ)
  have he : B ∩ A = {(i,b)} := by ext ⟨a,c⟩; simp [B,A,Prod.ext_iff,and_comm]
  change (cond μ B A*μ B).toReal = (μ (B ∩ A)).toReal at hm
  rw [ENNReal.toReal_mul,he] at hm
  rw [map_measureReal_apply measurable_fst (measurableSet_singleton i),mul_comm]
  exact hm.symm

theorem phasedPair_collision_identity (hN : 0<N) (x : Fin N → Bool) (s : ℝ) (r : unitInterval)
    (hx : 0<twoTypeRosterCount x) (hx' : twoTypeRosterCount x<N) (b : Bool) :
    (parentClassSize x b:ℝ)*(phasedPairLaw hN x s r).real {((b,b),(b,b),true)} =
      ((linkedBackgroundLaw hN x s r).real {(b,b)})^2 := by
  classical
  let μ := physicalLinkedChild hN (Real.exp s) (Real.exp_pos s) r x
  let : IsProbabilityMeasure μ := recombiningChild_probability _ _ _
  let T := univ.filter fun i : Fin N => x i=b
  let z := fun i : Fin N => (i,b)
  let d := fun i : Fin N => (z i,z i)
  let ν := μ.prod μ
  let k := μ.real (Prod.snd ⁻¹' {b}) * (if b then linkedHighChance r (rosterShare hN x) b/(twoTypeRosterCount x:ℝ)
    else (1-linkedHighChance r (rosterShare hN x) b)/((N-twoTypeRosterCount x:ℕ):ℝ))
  have hk (i : Fin N) (hi : i ∈ T) : μ.real {z i}=k := by
    have he := (mem_filter.mp hi).2
    rw [joint_atom_eq_cond μ i b]
    change _*(((cond (physicalLinkedChild hN (Real.exp s) (Real.exp_pos s) r x) _).map Prod.fst).real {i})=_
    rw [physical_linked_posterior_singleton hN x _ (Real.exp_pos s) r b i hx hx'
      (inherited_roster_likelihood_pos x _ (Real.exp_pos s) b hx hx'),he]
  have hdiag (i : Fin N) (hi : i ∈ T) : ν.real {d i} = k^2 := by
    change (μ.prod μ).real {(z i,z i)}=_
    rw [← Set.singleton_prod_singleton,measureReal_prod_prod,hk i hi,pow_two]
  have hpre : linkedBackgroundRead x ⁻¹' {(b,b)} = ↑(T.image z) := by
    ext a
    rcases a with ⟨i,c⟩
    simp [T,z,linkedBackgroundRead,Prod.ext_iff]
    aesop
  have hdpre : phasedPairRead x ⁻¹' {((b,b),(b,b),true)}=↑(T.image d) := by
    ext a
    rcases a with ⟨⟨i,c⟩,j,e⟩
    simp [T,d,z,phasedPairRead,linkedBackgroundRead,Prod.ext_iff]
    aesop
  have hmass : (linkedBackgroundLaw hN x s r).real {(b,b)}=(T.card:ℝ)*k := by
    rw [linkedBackgroundLaw,map_measureReal_apply (measurable_of_countable _) (measurableSet_singleton _),hpre,← sum_measureReal_singleton]
    change (∑ j ∈ T.image z, μ.real {j})=_
    rw [Finset.sum_image (fun i _ j _ hh => congrArg Prod.fst hh),Finset.sum_congr rfl hk,Finset.sum_const,nsmul_eq_mul]
  have hcollision : (phasedPairLaw hN x s r).real {((b,b),(b,b),true)}=(T.card:ℝ)*k^2 := by
    rw [phasedPairLaw,map_measureReal_apply (measurable_of_countable _) (measurableSet_singleton _),hdpre,← sum_measureReal_singleton]
    change (∑ j ∈ T.image d, ν.real {j})=_
    rw [Finset.sum_image (fun i _ j _ hh => congrArg (fun a : (Fin N × Bool) × (Fin N × Bool) => a.1.1) hh),
      Finset.sum_congr rfl hdiag,Finset.sum_const,nsmul_eq_mul]
  rw [hcollision,hmass]
  change (T.card:ℝ)*(_*k^2)=(_*k)^2
  ring

theorem linkedBackground_concordant_pos (hN : 0<N) (x : Fin N → Bool) (s : ℝ) (r : unitInterval)
    (hx : 0<twoTypeRosterCount x) (hx' : twoTypeRosterCount x<N) (b : Bool) :
    0<(linkedBackgroundLaw hN x s r).real {(b,b)} := by
  let f := (twoTypeRosterCount x:ℝ)/N
  have hf : 0<f := div_pos (Nat.cast_pos.mpr hx) (Nat.cast_pos.mpr hN)
  have hf' : f<1 := (div_lt_one (Nat.cast_pos.mpr hN)).2 (by exact_mod_cast hx')
  have hnorm := wfSelectionNormalizer_pos s ⟨hf.le,hf'.le⟩
  have hp : 0<wfSelectedFrequency s f := div_pos (mul_pos (Real.exp_pos _) hf) hnorm
  have hp' : wfSelectedFrequency s f<1 := (div_lt_one hnorm).2 (by unfold wfSelectionNormalizer; linarith)
  have hr0 := r.property.1
  have hr1 := r.property.2
  have hhigh : 0<1-(r:ℝ)+r*f := by nlinarith [mul_nonneg (sub_nonneg.mpr hr1) (sub_nonneg.mpr hf'.le)]
  have hlow : 0<1-(r:ℝ)*f := by nlinarith [mul_nonneg (sub_nonneg.mpr hr1) hf.le]
  rw [linkedBackground_atom hN x s r hx hx' b b]
  cases b
  · simpa [linkedHighChance,rosterShare,f] using mul_pos (sub_pos.mpr hp') hlow
  · simpa [linkedHighChance,rosterShare,f] using mul_pos hp hhigh

theorem phasedPair_identifies_class_sizes {M : ℕ} (hN : 0<N) (hM : 0<M) (x : Fin N → Bool) (y : Fin M → Bool)
    (s t : ℝ) (r d : unitInterval) (hx : 0<twoTypeRosterCount x) (hx' : twoTypeRosterCount x<N)
    (hy : 0<twoTypeRosterCount y) (hy' : twoTypeRosterCount y<M)
    (hLaw : phasedPairLaw hN x s r=phasedPairLaw hM y t d) (b : Bool) : parentClassSize x b=parentClassSize y b := by
  have hm : linkedBackgroundLaw hN x s r=linkedBackgroundLaw hM y t d := by
    rw [← phasedPairLaw_marginal hN x s r,← phasedPairLaw_marginal hM y t d,hLaw]
  have he := phasedPair_collision_identity hN x s r hx hx' b
  rw [hLaw,hm] at he
  have he' := phasedPair_collision_identity hM y t d hy hy' b
  have ha := linkedBackground_concordant_pos hM y t d hy hy' b
  have hne : (phasedPairLaw hM y t d).real {((b,b),(b,b),true)} ≠ 0 := by
    intro h0
    rw [h0,mul_zero] at he'
    nlinarith [sq_pos_of_pos ha]
  exact_mod_cast (mul_right_cancel₀ hne (he.trans he'.symm))

theorem phasedPair_identifies_census_fitness_donor {M : ℕ} (hN : 0<N) (hM : 0<M)
    (x : Fin N → Bool) (y : Fin M → Bool) (s t : ℝ) (r d : unitInterval)
    (hx : 0<twoTypeRosterCount x) (hx' : twoTypeRosterCount x<N) (hy : 0<twoTypeRosterCount y)
    (hy' : twoTypeRosterCount y<M) (hLaw : phasedPairLaw hN x s r=phasedPairLaw hM y t d) :
    N=M ∧ twoTypeRosterCount x=twoTypeRosterCount y ∧ s=t ∧ r=d := by
  have hh := phasedPair_identifies_class_sizes hN hM x y s t r d hx hx' hy hy' hLaw true
  have hl := phasedPair_identifies_class_sizes hN hM x y s t r d hx hx' hy hy' hLaw false
  rw [parentClassSize_true,parentClassSize_true] at hh
  rw [parentClassSize_false,parentClassSize_false] at hl
  have hn : N=M := by omega
  have hf : ((twoTypeRosterCount x:ℝ)/N)=(twoTypeRosterCount y:ℝ)/M := by rw [hh,hn]
  have hm : linkedBackgroundLaw hN x s r=linkedBackgroundLaw hM y t d := by
    rw [← phasedPairLaw_marginal hN x s r,← phasedPairLaw_marginal hM y t d,hLaw]
  obtain ⟨hd,hp,_⟩ := (linkedBackground_unknown_roster_iff hN hM x y s t r d hx hx' hy hy').1 hm
  rw [hf] at hp
  have hg : 0<(twoTypeRosterCount y:ℝ)/M := div_pos (Nat.cast_pos.mpr hy) (Nat.cast_pos.mpr hM)
  have hg' : (twoTypeRosterCount y:ℝ)/M<1 := (div_lt_one (Nat.cast_pos.mpr hM)).2 (by exact_mod_cast hy')
  exact ⟨hn,hh,wfSelectedFrequency_injective hg hg' hp,hd⟩

private theorem labelled_child_atom_congr (hN : 0<N) (x y : Fin N → Bool)
    (hc : twoTypeRosterCount x=twoTypeRosterCount y) (s : ℝ) (r : unitInterval)
    (hx : 0<twoTypeRosterCount x) (hx' : twoTypeRosterCount x<N) (i j : Fin N) (hij : x i=y j) (b : Bool) :
    (physicalLinkedChild hN (Real.exp s) (Real.exp_pos s) r x).real {(i,b)} =
      (physicalLinkedChild hN (Real.exp s) (Real.exp_pos s) r y).real {(j,b)} := by
  let μ (z : Fin N → Bool) := physicalLinkedChild hN (Real.exp s) (Real.exp_pos s) r z
  let prob (z : Fin N → Bool) : IsProbabilityMeasure (μ z) := recombiningChild_probability _ _ _
  have hy : 0<twoTypeRosterCount y := hc ▸ hx
  have hy' : twoTypeRosterCount y<N := hc ▸ hx'
  have hprob (z : Fin N → Bool) : (μ z).real (Prod.snd ⁻¹' {b}) =
      (bernoulliMeasure true false (rosterChildParameter (Real.exp s) (Real.exp_pos s).le 1 0 z)).real {b} := by
    rw [← physicalLinkedChild_selected hN _ _ r, map_measureReal_apply measurable_snd (measurableSet_singleton b)]
  change (μ x).real {(i,b)}=(μ y).real {(j,b)}
  rw [joint_atom_eq_cond (μ x),joint_atom_eq_cond (μ y),hprob,hprob]
  have he : rosterChildParameter (Real.exp s) (Real.exp_pos s).le 1 0 x =
      rosterChildParameter (Real.exp s) (Real.exp_pos s).le 1 0 y := by apply Subtype.ext; simp [rosterChildParameter,hc]
  rw [he,physical_linked_posterior_singleton hN x _ (Real.exp_pos s) r b i hx hx'
    (inherited_roster_likelihood_pos x _ (Real.exp_pos s) b hx hx'),
    physical_linked_posterior_singleton hN y _ (Real.exp_pos s) r b j hy hy'
    (inherited_roster_likelihood_pos y _ (Real.exp_pos s) b hy hy')]
  simp [rosterShare,hc,hij]

theorem phasedPairLaw_count_congr (hN : 0<N) (x y : Fin N → Bool) (hc : twoTypeRosterCount x=twoTypeRosterCount y)
    (s : ℝ) (r : unitInterval) (hx : 0<twoTypeRosterCount x) (hx' : twoTypeRosterCount x<N) :
    phasedPairLaw hN x s r=phasedPairLaw hN y s r := by
  let ex := rosterEnumeration x rfl
  let ey := rosterEnumeration y hc.symm
  let e := ex.symm.trans ey
  have ht (i : Fin N) : x i=y (e i) := by
    obtain ⟨j,rfl⟩ := ex.surjective i
    change x (ex j)=y (ey (ex.symm (ex j)))
    rw [ex.symm_apply_apply]
    exact (rosterEnumeration_type x rfl j).trans (rosterEnumeration_type y hc.symm j).symm
  let g := e.prodCongr (Equiv.refl Bool)
  let μ (z : Fin N → Bool) := physicalLinkedChild hN (Real.exp s) (Real.exp_pos s) r z
  let prob (z : Fin N → Bool) : IsProbabilityMeasure (μ z) := recombiningChild_probability _ _ _
  have hrow : (μ x).map g=μ y := by
    apply Measure.ext_of_singleton
    intro a
    obtain ⟨⟨i,b⟩,rfl⟩ := g.surjective a
    rw [Measure.map_apply (measurable_of_countable g) (measurableSet_singleton _)]
    have hpre : g ⁻¹' {g (i,b)} = {(i,b)} := by ext j; simp
    rw [hpre]
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1
    exact labelled_child_atom_congr hN x y hc s r hx hx' i (e i) (ht i) b
  have hfun : phasedPairRead y ∘ Prod.map g g = phasedPairRead x := by
    funext z
    rcases z with ⟨⟨i,b⟩,j,c⟩
    simp [Prod.map,phasedPairRead,linkedBackgroundRead,g,← ht,e.injective.eq_iff]
  change ((μ x).prod (μ x)).map _=((μ y).prod (μ y)).map _
  rw [← hrow,Measure.map_prod_map (μ x) (μ x) (measurable_of_countable g) (measurable_of_countable g),
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _),hfun]

theorem phasedPairLaw_eq_iff {M : ℕ} (hN : 0<N) (hM : 0<M) (x : Fin N → Bool) (y : Fin M → Bool)
    (s t : ℝ) (r d : unitInterval) (hx : 0<twoTypeRosterCount x) (hx' : twoTypeRosterCount x<N)
    (hy : 0<twoTypeRosterCount y) (hy' : twoTypeRosterCount y<M) :
    phasedPairLaw hN x s r=phasedPairLaw hM y t d ↔ N=M ∧ twoTypeRosterCount x=twoTypeRosterCount y ∧ s=t ∧ r=d := by
  refine ⟨phasedPair_identifies_census_fitness_donor hN hM x y s t r d hx hx' hy hy',?_⟩
  rintro ⟨rfl,hc,rfl,rfl⟩
  exact phasedPairLaw_count_congr hN x y hc s r hx hx'

end Rhone.MarkovChain.TwoTypeAugmented
