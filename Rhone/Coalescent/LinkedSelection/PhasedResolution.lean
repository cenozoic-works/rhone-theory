/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.LinkedSelection.PhasedParentCensus

/-! # Finite resolution of census from phased offspring pairs -/

@[expose] public section
namespace Rhone.MarkovChain.TwoTypeAugmented
open MeasureTheory ProbabilityTheory Finset Set TwoTypeCapture
open scoped ENNReal
variable {N : ℕ}

private theorem exchangeable_parent_atom (hN : 0<N) (x : Fin N → Bool) (s : ℝ) (r : unitInterval)
    (hx : 0<twoTypeRosterCount x) (hx' : twoTypeRosterCount x<N) (i j : Fin N)
    (hi : x i=x j) (b : Bool) :
    (physicalLinkedChild hN (Real.exp s) (Real.exp_pos s) r x).real {(i,b)} =
      (physicalLinkedChild hN (Real.exp s) (Real.exp_pos s) r x).real {(j,b)} := by
  let μ := physicalLinkedChild hN (Real.exp s) (Real.exp_pos s) r x
  let : IsProbabilityMeasure μ := recombiningChild_probability _ _ _
  let B : Set (Fin N × Bool) := Prod.snd ⁻¹' {b}
  have hm (k : Fin N) : μ.real {(k,b)} =
      ((cond μ B).map Prod.fst).real {k}*μ.real B := by
    let A : Set (Fin N × Bool) := Prod.fst ⁻¹' {k}
    have he : B ∩ A = {(k,b)} := by ext ⟨l,c⟩; simp [A,B,Prod.ext_iff,and_comm]
    have H := congrArg ENNReal.toReal (cond_mul_eq_inter ((measurableSet_singleton b).preimage measurable_snd) A μ)
    change (cond μ B A*μ B).toReal = (μ (B ∩ A)).toReal at H
    rw [ENNReal.toReal_mul,he] at H
    rw [map_measureReal_apply measurable_fst (measurableSet_singleton k)]
    exact H.symm
  have hp := inherited_roster_likelihood_pos x (Real.exp s) (Real.exp_pos s) b hx hx'
  rw [hm,hm,physical_linked_posterior_singleton hN x _ (Real.exp_pos s) r b i hx hx' hp,
    physical_linked_posterior_singleton hN x _ (Real.exp_pos s) r b j hx hx' hp,hi]

private theorem parentClass_pos (x : Fin N → Bool) (hx : 0<twoTypeRosterCount x)
    (hx' : twoTypeRosterCount x<N) (a : Bool) : 0<parentClassSize x a := by
  cases a
  · rw [parentClassSize_false]; omega
  · rw [parentClassSize_true]; exact hx

theorem physical_parent_atom_by_class (hN : 0<N) (x : Fin N → Bool) (s : ℝ) (r : unitInterval)
    (hx : 0<twoTypeRosterCount x) (hx' : twoTypeRosterCount x<N) (i : Fin N) (a b : Bool) (hi : x i=a) :
    (physicalLinkedChild hN (Real.exp s) (Real.exp_pos s) r x).real {(i,b)} =
      (linkedBackgroundLaw hN x s r).real {(a,b)}/parentClassSize x a := by
  classical
  let μ := physicalLinkedChild hN (Real.exp s) (Real.exp_pos s) r x
  let : IsProbabilityMeasure μ := recombiningChild_probability _ _ _
  let T := univ.filter fun j : Fin N => x j=a
  let F := fun j : Fin N => (j,b)
  have pre : linkedBackgroundRead x ⁻¹' {(a,b)}=↑(T.image F) := by
    ext ⟨j,c⟩
    simp [T,F,linkedBackgroundRead,Prod.ext_iff]
    aesop
  have hw (j : Fin N) (hj : j∈T) : μ.real {F j}=μ.real {(i,b)} :=
    exchangeable_parent_atom _ _ _ _ hx hx' _ _ ((mem_filter.mp hj).2.trans hi.symm) _
  apply (eq_div_iff (Nat.cast_pos.mpr (parentClass_pos x hx hx' a)).ne').2
  rw [linkedBackgroundLaw,map_measureReal_apply (measurable_of_countable _) (measurableSet_singleton _),pre,← sum_measureReal_singleton,
    Finset.sum_image (fun j _ k _ hh => congrArg Prod.fst hh),Finset.sum_congr rfl hw,Finset.sum_const,nsmul_eq_mul,mul_comm]
  rfl

theorem phasedPair_same_parent_atom (hN : 0<N) (x : Fin N → Bool) (s : ℝ) (r : unitInterval)
    (hx : 0<twoTypeRosterCount x) (hx' : twoTypeRosterCount x<N) (a b c d : Bool) :
    (phasedPairLaw hN x s r).real {((a,b),(c,d),true)} =
      if a=c then (linkedBackgroundLaw hN x s r).real {(a,b)}*(linkedBackgroundLaw hN x s r).real {(c,d)}/parentClassSize x a else 0 := by
  classical
  let μ := physicalLinkedChild hN (Real.exp s) (Real.exp_pos s) r x
  let : IsProbabilityMeasure μ := recombiningChild_probability _ _ _
  let T := univ.filter fun i : Fin N => x i=a
  let F := fun i : Fin N => ((i,b),(i,d))
  rw [phasedPairLaw,map_measureReal_apply (measurable_of_countable _) (measurableSet_singleton _)]
  by_cases hac : a=c
  · subst c
    rw [ite_eq_left rfl]
    have pre : phasedPairRead x ⁻¹' {((a,b),(a,d),true)}=↑(T.image F) := by
      ext ⟨⟨i,bb⟩,j,dd⟩
      simp [T,F,phasedPairRead,linkedBackgroundRead,Prod.ext_iff]
      aesop
    let U (k : Bool) := (linkedBackgroundLaw hN x s r).real {(a,k)}
    let n := (parentClassSize x a:ℝ)
    have hp (i : Fin N) (hi : i ∈ T) : (μ.prod μ).real {F i}=(U b/n)*(U d/n) := by
      change (μ.prod μ).real {((i,b),(i,d))} = _
      rw [← Set.singleton_prod_singleton,measureReal_prod_prod,physical_parent_atom_by_class hN x s r hx hx' i a b (mem_filter.mp hi).2,
        physical_parent_atom_by_class hN x s r hx hx' i a d (mem_filter.mp hi).2]
    rw [pre,← sum_measureReal_singleton,Finset.sum_image (fun i _ j _ hh => congrArg (fun z : (Fin N × Bool) × (Fin N × Bool) => z.1.1) hh),
      Finset.sum_congr rfl hp,Finset.sum_const,nsmul_eq_mul]
    change n*(U b/n*(U d/n))=U b*U d/n
    have hn : n ≠ 0 := (Nat.cast_pos.mpr (parentClass_pos x hx hx' a)).ne'
    field_simp
  · rw [ite_eq_right hac]
    have pre : phasedPairRead x ⁻¹' {((a,b),(c,d),true)}=∅ := by
      ext ⟨⟨i,bb⟩,j,dd⟩
      simp [phasedPairRead,linkedBackgroundRead,Prod.ext_iff]
      aesop
    rw [pre,measureReal_empty]

theorem phasedPair_backgrounds (hN : 0<N) (x : Fin N → Bool) (s : ℝ) (r : unitInterval) :
    (phasedPairLaw hN x s r).map (fun z => (z.1,z.2.1)) = (linkedBackgroundLaw hN x s r).prod (linkedBackgroundLaw hN x s r) := by
  let μ := physicalLinkedChild hN (Real.exp s) (Real.exp_pos s) r x
  let : IsProbabilityMeasure μ := recombiningChild_probability _ _ _
  rw [phasedPairLaw,Measure.map_map (measurable_of_countable _) (measurable_of_countable _),linkedBackgroundLaw]
  exact (Measure.map_prod_map μ μ (measurable_of_countable (linkedBackgroundRead x)) (measurable_of_countable (linkedBackgroundRead x))).symm

instance (hN : 0<N) (x : Fin N → Bool) (s : ℝ) (r : unitInterval) : IsProbabilityMeasure (phasedPairLaw hN x s r) := by
  let μ := physicalLinkedChild hN (Real.exp s) (Real.exp_pos s) r x
  let : IsProbabilityMeasure μ := recombiningChild_probability _ _ _
  exact (Measure.isProbabilityMeasure_map_iff (measurable_of_countable (phasedPairRead x)).aemeasurable).2
    (inferInstance : IsProbabilityMeasure (μ.prod μ))

private theorem two_flag_total (P : Measure LinkedPhasedPairRead) [IsFiniteMeasure P] (u v : Bool × Bool) :
    P.real {(u,v,false)}+P.real {(u,v,true)}=(P.map (fun z => (z.1,z.2.1))).real {(u,v)} := by
  rw [map_measureReal_apply (measurable_of_countable _) (measurableSet_singleton _),
    ← measureReal_union (by simp : Disjoint ({(u,v,false)} : Set LinkedPhasedPairRead) {(u,v,true)}) (measurableSet_singleton _)]
  congr 1
  ext ⟨a,b,c⟩
  cases c <;> simp [Prod.ext_iff]

def sharedNeutralParent : Set LinkedPhasedPairRead := {z | z.2.2=true}

private theorem finite_event_advantage {D : Type*} [Fintype D] [MeasurableSpace D] [MeasurableSingletonClass D]
    (P Q : Measure D) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (C : Set D)
    (hpos : ∀ z ∈ C, Q.real {z} ≤ P.real {z}) (hneg : ∀ z ∉ C, P.real {z} ≤ Q.real {z})
    (A : Set D) : |P.real A-Q.real A| ≤ P.real C-Q.real C := by
  classical
  let f := fun z => P.real {z}-Q.real {z}
  have parts (S : Set D) : P.real S-Q.real S=∑ z ∈ S.toFinset, f z := by
    rw [Finset.sum_sub_distrib,sum_measureReal_singleton,sum_measureReal_singleton,Set.coe_toFinset]
  have upper (S : Set D) : P.real S-Q.real S ≤ P.real C-Q.real C := by
    rw [parts,parts]
    let I := S.toFinset ∩ C.toFinset
    calc
      _ ≤ ∑ z ∈ I, f z := Finset.sum_le_sum_of_subset_of_nonpos (Finset.inter_subset_left) fun z hz hz' => by
        apply sub_nonpos.mpr
        apply hneg
        intro hc
        exact hz' (Finset.mem_inter.mpr ⟨hz,Set.mem_toFinset.mpr hc⟩)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.inter_subset_right) fun z hz _ =>
        sub_nonneg.mpr (hpos z (Set.mem_toFinset.mp hz))
  apply abs_le.mpr
  have h := upper Aᶜ
  rw [probReal_compl_eq_one_sub MeasurableSet.of_discrete,probReal_compl_eq_one_sub MeasurableSet.of_discrete] at h
  exact ⟨by linarith,upper A⟩

theorem phasedPair_census_testing {M : ℕ} (hN : 0<N) (hM : 0<M) (x : Fin N → Bool) (y : Fin M → Bool)
    (s t : ℝ) (r d : unitInterval) (hx : 0<twoTypeRosterCount x) (hx' : twoTypeRosterCount x<N)
    (hy : 0<twoTypeRosterCount y) (hy' : twoTypeRosterCount y<M)
    (hbg : linkedBackgroundLaw hN x s r=linkedBackgroundLaw hM y t d)
    (K : ℝ) (hK : 1≤K) (hsize : ∀ a, (parentClassSize y a:ℝ)=K*parentClassSize x a) :
    let P := phasedPairLaw hN x s r
    let Q := phasedPairLaw hM y t d
    Q.real sharedNeutralParent=P.real sharedNeutralParent/K ∧
      ∀ A : Set LinkedPhasedPairRead, |P.real A-Q.real A| ≤ (1-1/K)*P.real sharedNeutralParent := by
  dsimp only
  let P := phasedPairLaw hN x s r
  let Q := phasedPairLaw hM y t d
  have hk : 0<K := lt_of_lt_of_le zero_lt_one hK
  have hatom (u v : Bool × Bool) : Q.real {(u,v,true)}=P.real {(u,v,true)}/K := by
    rcases u with ⟨a,b⟩
    rcases v with ⟨c,e⟩
    change (phasedPairLaw hM y t d).real _= (phasedPairLaw hN x s r).real _/K
    rw [phasedPair_same_parent_atom hN x s r hx hx',phasedPair_same_parent_atom hM y t d hy hy',hbg,hsize]
    by_cases ha : a=c
    · simp only [ite_eq_left ha]
      ring
    · simp [ha]
  have htotal : Q.real sharedNeutralParent=P.real sharedNeutralParent/K := by
    classical
    let S := sharedNeutralParent.toFinset
    have hp (μ : Measure LinkedPhasedPairRead) [IsFiniteMeasure μ] : μ.real sharedNeutralParent=∑ z ∈ S, μ.real {z} := by
      rw [sum_measureReal_singleton,Set.coe_toFinset]
    rw [hp,hp,Finset.sum_div]
    apply Finset.sum_congr rfl
    rintro ⟨u,v,c⟩ hz
    have hmem : (u,v,c) ∈ sharedNeutralParent := Set.mem_toFinset.mp hz
    have hc : c=true := hmem
    subst c
    exact hatom _ _
  have hle (u v : Bool × Bool) : Q.real {(u,v,true)} ≤ P.real {(u,v,true)} := by
    rw [hatom]
    exact div_le_self measureReal_nonneg hK
  refine ⟨htotal,fun A => ?_⟩
  have h := finite_event_advantage P Q sharedNeutralParent (by
    rintro ⟨u,v,c⟩ (hc : c=true)
    subst c
    exact hle u v) (by
    rintro ⟨u,v,c⟩ hc
    have hfalse : c=false := by cases c <;> simp_all [sharedNeutralParent]
    subst c
    have hp := two_flag_total P u v
    have hq := two_flag_total Q u v
    rw [phasedPair_backgrounds,hbg] at hp
    rw [phasedPair_backgrounds] at hq
    linarith [hle u v]) A
  rw [htotal] at h
  calc
    _ ≤ _ := h
    _ = _ := by ring

private theorem sum_shared_atoms (P : Measure LinkedPhasedPairRead) [IsFiniteMeasure P] :
    P.real sharedNeutralParent=∑ z : (Bool × Bool) × (Bool × Bool), P.real {(z.1,z.2,true)} := by
  classical
  let f := fun z : (Bool × Bool) × (Bool × Bool) => (z.1,z.2,true)
  have hs : sharedNeutralParent=(↑(Finset.univ.image f) : Set LinkedPhasedPairRead) := by
    ext ⟨a,b,c⟩
    cases c <;> simp [f,sharedNeutralParent]
  rw [hs,← sum_measureReal_singleton,Finset.sum_image]
  intro i _ j _ he
  exact congrArg (fun z : LinkedPhasedPairRead => (z.1,z.2.1)) he

theorem phasedPair_shared_probability (hN : 0<N) (x : Fin N → Bool) (s : ℝ) (r : unitInterval)
    (hx : 0<twoTypeRosterCount x) (hx' : twoTypeRosterCount x<N) :
    let μ := linkedBackgroundLaw hN x s r
    let L := μ.real {(false,false)} + μ.real {(false,true)}
    let H := μ.real {(true,false)} + μ.real {(true,true)}
    (phasedPairLaw hN x s r).real sharedNeutralParent =
      L^2/(parentClassSize x false:ℝ)+H^2/(parentClassSize x true:ℝ) := by
  dsimp only
  rw [sum_shared_atoms]
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,phasedPair_same_parent_atom hN x s r hx hx',
    ite_true,ite_false,Bool.false_eq_true,Bool.true_eq_false]
  ring

theorem phasedPair_shared_probability_bound (hN : 0<N) (x : Fin N → Bool) (s : ℝ) (r : unitInterval)
    (hx : 0<twoTypeRosterCount x) (hx' : twoTypeRosterCount x<N)
    (L : ℝ) (hL : 0<L) (hclass : ∀ a, L≤(parentClassSize x a:ℝ)) :
    (phasedPairLaw hN x s r).real sharedNeutralParent ≤ 1/L := by
  let μ := linkedBackgroundLaw hN x s r
  let f := μ.real {(false,false)}+μ.real {(false,true)}
  let g := μ.real {(true,false)}+μ.real {(true,true)}
  have hf : 0≤f := add_nonneg measureReal_nonneg measureReal_nonneg
  have hg : 0≤g := add_nonneg measureReal_nonneg measureReal_nonneg
  have htot := sum_measureReal_singleton (μ:=μ) (univ : Finset (Bool × Bool))
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,coe_univ,probReal_univ] at htot
  have hone : f+g=1 := by dsimp [f,g]; linarith
  rw [phasedPair_shared_probability hN x s r hx hx']
  change f^2/_+g^2/_ ≤ _
  calc
    _ ≤ f^2/L+g^2/L := add_le_add (div_le_div_of_nonneg_left (sq_nonneg _) hL (hclass false))
      (div_le_div_of_nonneg_left (sq_nonneg _) hL (hclass true))
    _ ≤ _ := by rw [← add_div]; apply div_le_div_of_nonneg_right _ hL.le; nlinarith [mul_nonneg hf hg]

private theorem repeat_test_bound {D : Type*} [Fintype D] [MeasurableSpace D] [MeasurableSingletonClass D]
    (P Q : Measure D) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (δ : ℝ) (hδ : δ≤1)
    (h : ∀ S : Set D, |P.real S-Q.real S| ≤ δ) (m : ℕ) (A : Set (Fin m → D)) :
    |(Measure.pi (fun _ : Fin m => P)).real A-(Measure.pi (fun _ : Fin m => Q)).real A| ≤ 1-(1-δ)^m := by
  classical
  let u (z : D) := min (P.real {z}) (Q.real {z})
  let U (z : Fin m → D) := ∏ i, u (z i)
  let B := univ.filter fun z : D => Q.real {z}<P.real {z}
  have hu (z : D) : 0≤u z := le_min measureReal_nonneg measureReal_nonneg
  have hdiff : (∑ z, (P.real {z}-u z))=P.real (B : Set D)-Q.real (B : Set D) := by
    rw [← sum_measureReal_singleton,← sum_measureReal_singleton,← Finset.sum_sub_distrib]
    change _=∑ z ∈ univ.filter _, _
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro z _
    by_cases hz : Q.real {z}<P.real {z}
    · simp [u,hz,min_eq_right hz.le]
    · simp [u,hz,min_eq_left (le_of_not_gt hz)]
  have hsum : 1-δ≤∑ z, u z := by
    have hb := (le_abs_self _).trans (h (B : Set D))
    rw [Finset.sum_sub_distrib,sum_measureReal_singleton,coe_univ,probReal_univ] at hdiff
    linarith
  have hprods : (∑ z, u z)^m=∑ v : Fin m → D, U v := by
    simpa only [Fintype.piFinset_univ] using Finset.sum_pow' (Finset.univ : Finset D) u m
  have hmass (μ : Measure D) [IsProbabilityMeasure μ] (v : Fin m → D) :
      (Measure.pi (fun _ : Fin m => μ)).real {v} = ∏ i, μ.real {v i} := by
    simp only [measureReal_def,Measure.pi_singleton,ENNReal.toReal_prod]
  have hleft (v : Fin m → D) : U v≤(Measure.pi (fun _ : Fin m => P)).real {v} := by
    rw [hmass]
    exact Finset.prod_le_prod₀ (fun i _ => hu (v i)) (fun i _ => min_le_left _ _)
  have hright (v : Fin m → D) : U v≤(Measure.pi (fun _ : Fin m => Q)).real {v} := by
    rw [hmass]
    exact Finset.prod_le_prod₀ (fun i _ => hu (v i)) (fun i _ => min_le_right _ _)
  have hbound (μ ν : Measure (Fin m → D)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      (hm : ∀ v, U v≤μ.real {v}) (hn : ∀ v,U v≤ν.real {v}) : μ.real A-ν.real A≤1-(∑ z, u z)^m := by
    have hA (M : Measure (Fin m → D)) [IsProbabilityMeasure M] : M.real A=∑ v ∈ A.toFinset, M.real {v} := by
      rw [sum_measureReal_singleton,Set.coe_toFinset]
    rw [hA,hA,← Finset.sum_sub_distrib,hprods]
    calc
      _ ≤ ∑ v ∈ A.toFinset, (μ.real {v}-U v) := Finset.sum_le_sum (fun v _ => sub_le_sub_left (hn v) _)
      _ ≤ ∑ v, (μ.real {v}-U v) := Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun v _ _ => sub_nonneg.mpr (hm v))
      _ = _ := by rw [Finset.sum_sub_distrib,sum_measureReal_singleton,coe_univ,probReal_univ]
  have hl := hbound _ _ hleft hright
  have hr := hbound _ _ hright hleft
  have he := pow_le_pow_left₀ (sub_nonneg.mpr hδ) hsum m
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem phasedPair_replicated_testing {M : ℕ} (hN : 0<N) (hM : 0<M) (x : Fin N → Bool) (y : Fin M → Bool)
    (s t : ℝ) (r d : unitInterval) (hx : 0<twoTypeRosterCount x) (hx' : twoTypeRosterCount x<N)
    (hy : 0<twoTypeRosterCount y) (hy' : twoTypeRosterCount y<M)
    (hbg : linkedBackgroundLaw hN x s r=linkedBackgroundLaw hM y t d)
    (K : ℝ) (hK : 1≤K) (hsize : ∀ a, (parentClassSize y a:ℝ)=K*parentClassSize x a)
    (m : ℕ) (A : Set (Fin m → LinkedPhasedPairRead)) :
    let P := phasedPairLaw hN x s r
    let Q := phasedPairLaw hM y t d
    |(Measure.pi (fun _ : Fin m => P)).real A-(Measure.pi (fun _ : Fin m => Q)).real A| ≤
      1-(1-(1-1/K)*P.real sharedNeutralParent)^m := by
  dsimp only
  have H := (phasedPair_census_testing hN hM x y s t r d hx hx' hy hy' hbg K hK hsize).2
  apply repeat_test_bound _ _ _ _ H
  have hp : (phasedPairLaw hN x s r).real sharedNeutralParent≤1 := measureReal_le_one
  have hfac : 1-1/K≤1 := sub_le_self _ (div_nonneg zero_le_one (zero_le_one.trans hK))
  exact (mul_le_mul_of_nonneg_right hfac measureReal_nonneg).trans (by rwa [one_mul])

theorem linkedGeneration_disjoint_phased_pairs (hN : 0<N) (z : LinkedGeneration N) (s : ℝ)
    (r : unitInterval) {m : ℕ} (e : Fin m × Fin 2 ↪ Fin N) :
    (linkedGenerationRow hN s r z).map (fun y k => phasedPairRead (fun i => (z i).2) (y (e (k,0)),y (e (k,1)))) =
      Measure.pi (fun _ : Fin m => phasedPairLaw hN (fun i => (z i).2) s r) := by
  let X := Fin N × Bool
  let x := fun i => (z i).2
  let μ := physicalLinkedChild hN (Real.exp s) (Real.exp_pos s) r x
  let : IsProbabilityMeasure μ := recombiningChild_probability _ _ _
  let P := fun (y : Fin N → X) (p : Fin m × Fin 2) => y (e p)
  let C := fun (y : Fin m × Fin 2 → X) (k : Fin m) (j : Fin 2) => y (k,j)
  let F := fun (v : Fin 2 → X) => phasedPairRead x (v 0,v 1)
  have hp : (Measure.pi (fun _ : Fin N => μ)).map P=Measure.pi (fun _ : Fin m × Fin 2 => μ) :=
    pi_map_precompose_embedding (fun _ : Fin N => μ) e
  have hc : (Measure.pi (fun _ : Fin m × Fin 2 => μ)).map C =
      Measure.pi (fun _ : Fin m => Measure.pi (fun _ : Fin 2 => μ)) := by
    apply Measure.ext_of_singleton
    intro v
    have hpre : C ⁻¹' {v} = {fun k : Fin m × Fin 2 => v k.1 k.2} := by
      ext y
      change C y=v ↔ y=_
      constructor
      · intro h
        exact funext fun ⟨i,j⟩ => congrFun (congrFun h i) j
      · rintro rfl
        rfl
    rw [Measure.map_apply (measurable_of_countable C) (measurableSet_singleton _),hpre]
    simp only [Measure.pi_singleton,Fintype.prod_prod_type]
  have hF : (Measure.pi (fun _ : Fin 2 => μ)).map F=phasedPairLaw hN x s r := by
    let θ := MeasurableEquiv.piFinTwo (fun _ => X)
    change (Measure.pi (fun _ : Fin 2 => μ)).map (phasedPairRead x ∘ θ) = (μ.prod μ).map _
    rw [← Measure.map_map (measurable_of_countable _) θ.measurable,(measurePreserving_piFinTwo _).map_eq]
  let V := fun (v : Fin m → Fin 2 → X) k => F (v k)
  change (Measure.pi (fun _ : Fin N => μ)).map (V ∘ C ∘ P) = _
  rw [← Measure.map_map (measurable_of_countable V) ((measurable_of_countable C).comp (measurable_of_countable P)),
    ← Measure.map_map (measurable_of_countable C) (measurable_of_countable P),hp,hc]
  change (Measure.pi _).map (fun v k => F (v k))=_
  rw [Measure.pi_map_pi (f:=fun _ : Fin m => F) (fun _ => (measurable_of_countable F).aemeasurable)]
  simp only [hF]
  rfl

theorem phasedPair_rare_collision_bound {M : ℕ} (hN : 0<N) (hM : 0<M) (x : Fin N → Bool) (y : Fin M → Bool)
    (s t : ℝ) (r d : unitInterval) (hx : 0<twoTypeRosterCount x) (hx' : twoTypeRosterCount x<N)
    (hy : 0<twoTypeRosterCount y) (hy' : twoTypeRosterCount y<M)
    (hbg : linkedBackgroundLaw hN x s r=linkedBackgroundLaw hM y t d)
    (K : ℝ) (hK : 1≤K) (hsize : ∀ a, (parentClassSize y a:ℝ)=K*parentClassSize x a)
    (L : ℝ) (hL : 0<L) (hclass : ∀ a, L≤(parentClassSize x a:ℝ)) (m : ℕ) (A : Set (Fin m → LinkedPhasedPairRead)) :
    |(Measure.pi (fun _ : Fin m => phasedPairLaw hN x s r)).real A-(Measure.pi (fun _ : Fin m => phasedPairLaw hM y t d)).real A| ≤
      m*(1-1/K)/L := by
  have h := phasedPair_replicated_testing hN hM x y s t r d hx hx' hy hy' hbg K hK hsize m A
  let c := (phasedPairLaw hN x s r).real sharedNeutralParent
  have hc0 : 0≤c := measureReal_nonneg
  have hc1 : c≤1 := measureReal_le_one
  let e := 1-1/K
  have he0 : 0≤e := sub_nonneg.mpr ((div_le_one (lt_of_lt_of_le zero_lt_one hK)).2 hK)
  have he1 : e≤1 := sub_le_self _ (div_nonneg zero_le_one (zero_le_one.trans hK))
  have hd1 : e*c≤1 := (mul_le_mul_of_nonneg_right he1 hc0).trans (by rwa [one_mul])
  have bern := one_add_mul_le_pow (a:=-(e*c)) (by linarith : -2 ≤ -(e*c)) m
  have hnorm : (1+ -(e*c))=(1-e*c) := by ring
  rw [hnorm] at bern
  have hlim := phasedPair_shared_probability_bound hN x s r hx hx' L hL hclass
  change c≤1/L at hlim
  calc
    _ ≤ 1-(1-e*c)^m := h
    _ ≤ m*(e*c) := by linarith
    _ ≤ m*(e*(1/L)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlim he0) (Nat.cast_nonneg _)
    _ = _ := by change _=(m:ℝ)*e/L; ring

theorem phasedPair_no_shared_replicates (hN : 0<N) (x : Fin N → Bool) (s : ℝ) (r : unitInterval) (m : ℕ) :
    (Measure.pi (fun _ : Fin m => phasedPairLaw hN x s r)).real {v | ∀ i, v i ∉ sharedNeutralParent} =
      (1-(phasedPairLaw hN x s r).real sharedNeutralParent)^m := by
  have he : {v : Fin m → LinkedPhasedPairRead | ∀ i, v i ∉ sharedNeutralParent} =
      Set.univ.pi (fun _ : Fin m => sharedNeutralParentᶜ) := by ext v; simp
  rw [he,measureReal_def,Measure.pi_pi]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,ENNReal.toReal_pow,← measureReal_def,
    probReal_compl_eq_one_sub (MeasurableSet.of_discrete (s:=sharedNeutralParent))]

end Rhone.MarkovChain.TwoTypeAugmented
