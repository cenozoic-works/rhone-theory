/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.LinkedSelection.PhasedResolution
public import Mathlib.Data.Fintype.CardEmbedding

/-! # All neutral-parent coincidences in one phased offspring sample -/

@[expose] public section
namespace Rhone.MarkovChain.TwoTypeAugmented
open MeasureTheory ProbabilityTheory Finset Set TwoTypeCapture
open scoped ENNReal

variable {N : ℕ} {I B : Type*}

def phasedPartitionEvent (x : Fin N → Bool) (block : I → B) (background : B → Bool) (child : I → Bool) :
    Set (I → Fin N × Bool) :=
  {z | (∀ i, (z i).2=child i ∧ x (z i).1=background (block i)) ∧
    ∀ i j, (z i).1=(z j).1 ↔ block i=block j}

private abbrev Assign (x : Fin N → Bool) (a : B → Bool) :=
  ({j // a j=false} ↪ {i // x i=false}) × ({j // a j=true} ↪ {i // x i=true})

private def jointClassAssignment {x : Fin N → Bool} {a : B → Bool} (E : Assign x a) (j : B) : Fin N :=
  if h : a j=true then (E.2 ⟨j,h⟩).val else (E.1 ⟨j,Bool.eq_false_iff.mpr h⟩).val

private theorem jointClassAssignment_type {x : Fin N → Bool} {a : B → Bool} (E : Assign x a) (j : B) :
    x (jointClassAssignment E j)=a j := by
  by_cases h : a j=true
  · simpa [jointClassAssignment,h] using (E.2 ⟨j,h⟩).property
  · have hh : a j=false := Bool.eq_false_iff.mpr h
    simpa [jointClassAssignment,hh] using (E.1 ⟨j,hh⟩).property

private theorem jointClassAssignment_injective {x : Fin N → Bool} {a : B → Bool} (E : Assign x a) :
    Function.Injective (jointClassAssignment E) := by
  intro i j h
  have hab : a i=a j := (jointClassAssignment_type E i).symm.trans ((congrArg x h).trans (jointClassAssignment_type E j))
  cases hi : a i with
  | false =>
    have hj := hab.symm.trans hi
    exact congrArg Subtype.val (E.1.injective (Subtype.ext (by simpa [jointClassAssignment,hi,hj] using h)))
  | true =>
    have hj := hab.symm.trans hi
    exact congrArg Subtype.val (E.2.injective (Subtype.ext (by simpa [jointClassAssignment,hi,hj] using h)))

private def assignedWord {x : Fin N → Bool} {a : B → Bool} (k : I → B) (b : I → Bool) (E : Assign x a) (i : I) :=
  (jointClassAssignment E (k i),b i)

private theorem assignedWord_injective {x : Fin N → Bool} {a : B → Bool} (k : I → B) (b : I → Bool)
    (hk : Function.Surjective k) : Function.Injective (assignedWord (x:=x) (a:=a) k b) := by
  intro E F he
  have hp (j : B) : jointClassAssignment E j=jointClassAssignment F j := by
    obtain ⟨i,rfl⟩ := hk j
    exact congrArg Prod.fst (congrFun he i)
  apply Prod.ext
  · apply Function.Embedding.ext
    rintro ⟨j,hj⟩
    apply Subtype.ext
    simpa [jointClassAssignment,hj] using hp j
  · apply Function.Embedding.ext
    rintro ⟨j,hj⟩
    apply Subtype.ext
    simpa [jointClassAssignment,hj] using hp j

private theorem partition_range (x : Fin N → Bool) (k : I → B) (a : B → Bool) (b : I → Bool)
    (hk : Function.Surjective k) :
    phasedPartitionEvent x k a b = Set.range (assignedWord (x:=x) (a:=a) k b) := by
  ext z
  constructor
  · rintro ⟨hphase,hblock⟩
    let f : B → Fin N := fun j => (z ((hk j).choose)).1
    have hf (i : I) : f (k i)=(z i).1 := (hblock _ _).2 (hk (k i)).choose_spec
    have ht (j : B) : x (f j)=a j := ((hphase _).2).trans (congrArg a (hk j).choose_spec)
    have hinj : Function.Injective f := by
      intro u v h
      exact (hk u).choose_spec.symm.trans (((hblock _ _).1 h).trans (hk v).choose_spec)
    let G (c : Bool) : {j // a j=c} ↪ {i // x i=c} :=
      ⟨fun j => ⟨f j.val,(ht j.val).trans j.property⟩,fun _ _ h => Subtype.ext (hinj (congrArg Subtype.val h))⟩
    let E : Assign x a := (G false,G true)
    have he (j : B) : jointClassAssignment E j=f j := by unfold jointClassAssignment; split <;> rfl
    exact ⟨E,funext fun i => Prod.ext ((he (k i)).trans (hf i)) (hphase i).1.symm⟩
  · rintro ⟨E,rfl⟩
    exact ⟨fun i => ⟨rfl,jointClassAssignment_type E _⟩,fun i j => (jointClassAssignment_injective E).eq_iff⟩

theorem physical_phased_partition_probability [Fintype I] [Fintype B] (hN : 0<N) (x : Fin N → Bool)
    (s : ℝ) (r : unitInterval) (hx : 0<twoTypeRosterCount x) (hx' : twoTypeRosterCount x<N)
    (k : I → B) (a : B → Bool) (b : I → Bool) (hk : Function.Surjective k) :
    let μ := physicalLinkedChild hN (Real.exp s) (Real.exp_pos s) r x
    (Measure.pi (fun _ : I => μ)).real (phasedPartitionEvent x k a b) =
      ((parentClassSize x false).descFactorial (Fintype.card {j // a j=false}):ℝ) *
      ((parentClassSize x true).descFactorial (Fintype.card {j // a j=true}):ℝ) *
      ∏ i, ((linkedBackgroundLaw hN x s r).real {(a (k i),b i)}/parentClassSize x (a (k i))) := by
  classical
  let μ := physicalLinkedChild hN (Real.exp s) (Real.exp_pos s) r x
  let : IsProbabilityMeasure μ := recombiningChild_probability _ _ _
  let F := assignedWord (x:=x) (a:=a) k b
  have hpre : phasedPartitionEvent x k a b=↑(Finset.univ.image F) := by
    rw [partition_range x k a b hk]
    ext v
    simp [F]
  let w := ∏ i, ((linkedBackgroundLaw hN x s r).real {(a (k i),b i)}/parentClassSize x (a (k i)))
  have hw (E : Assign x a) : (Measure.pi (fun _ : I => μ)).real {F E}=w := by
    rw [measureReal_def,Measure.pi_singleton,ENNReal.toReal_prod]
    apply prod_congr rfl
    intro i _
    exact physical_parent_atom_by_class hN x s r hx hx' _ (a (k i)) (b i) (jointClassAssignment_type E _)
  change (Measure.pi (fun _ : I => μ)).real (phasedPartitionEvent x k a b)=_*_*w
  rw [hpre,← sum_measureReal_singleton,Finset.sum_image (fun _ _ _ _ h => assignedWord_injective k b hk h)]
  change (∑ E : Assign x a, (Measure.pi (fun _ : I => μ)).real {F E})=_
  rw [Finset.sum_congr rfl (fun E _ => hw E)]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hn (c : Bool) : Fintype.card {i // x i=c}=parentClassSize x c := by simp [parentClassSize,Fintype.card_subtype]
  simp [Assign,Fintype.card_embedding_eq,hn,Nat.cast_mul]

def phasedWordEvent (x : Fin N → Bool) (a b : I → Bool) : Set (I → Fin N × Bool) :=
  {z | ∀ i, linkedBackgroundRead x (z i)=(a i,b i)}

theorem phasedWord_probability [Fintype I] (hN : 0<N) (x : Fin N → Bool) (s : ℝ) (r : unitInterval)
    (a b : I → Bool) :
    let μ := physicalLinkedChild hN (Real.exp s) (Real.exp_pos s) r x
    (Measure.pi (fun _ : I => μ)).real (phasedWordEvent x a b)=∏ i, (linkedBackgroundLaw hN x s r).real {(a i,b i)} := by
  let μ := physicalLinkedChild hN (Real.exp s) (Real.exp_pos s) r x
  let : IsProbabilityMeasure μ := recombiningChild_probability _ _ _
  have he : phasedWordEvent x a b=Set.univ.pi (fun i => linkedBackgroundRead x ⁻¹' {(a i,b i)}) := by ext v; simp [phasedWordEvent]
  change (Measure.pi (fun _ : I => μ)).real _=_
  rw [he,measureReal_def,Measure.pi_pi,ENNReal.toReal_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [linkedBackgroundLaw,map_measureReal_apply (measurable_of_countable _) (measurableSet_singleton _)]
  rfl

theorem phasedPartition_conditional [Fintype I] [Fintype B] (hN : 0<N) (x : Fin N → Bool)
    (s : ℝ) (r : unitInterval) (hx : 0<twoTypeRosterCount x) (hx' : twoTypeRosterCount x<N)
    (k : I → B) (a : B → Bool) (b : I → Bool) (hk : Function.Surjective k)
    (hpos : ∀ i, 0<(linkedBackgroundLaw hN x s r).real {(a (k i),b i)}) :
    let μ := physicalLinkedChild hN (Real.exp s) (Real.exp_pos s) r x
    (cond (Measure.pi (fun _ : I => μ)) (phasedWordEvent x (a ∘ k) b)).real (phasedPartitionEvent x k a b) =
      ((parentClassSize x false).descFactorial (Fintype.card {j // a j=false}):ℝ) *
      ((parentClassSize x true).descFactorial (Fintype.card {j // a j=true}):ℝ) /
      ∏ i, (parentClassSize x (a (k i)):ℝ) := by
  let μ := physicalLinkedChild hN (Real.exp s) (Real.exp_pos s) r x
  let : IsProbabilityMeasure μ := recombiningChild_probability _ _ _
  let P := Measure.pi (fun _ : I => μ)
  let A := phasedWordEvent x (a ∘ k) b
  let E := phasedPartitionEvent x k a b
  have hsub : E ⊆ A := fun z hz i => Prod.ext (hz.1 i).2 (hz.1 i).1
  have hcut := congrArg ENNReal.toReal (cond_mul_eq_inter (MeasurableSet.of_discrete (s:=A)) E P)
  rw [ENNReal.toReal_mul,Set.inter_eq_right.mpr hsub] at hcut
  change (cond P A).real E*P.real A=P.real E at hcut
  rw [phasedWord_probability,physical_phased_partition_probability hN x s r hx hx' k a b hk] at hcut
  simp only [Function.comp_apply] at hcut
  rw [Finset.prod_div_distrib] at hcut
  let Z := ∏ i, (linkedBackgroundLaw hN x s r).real {(a (k i),b i)}
  have hZ : 0<Z := Finset.prod_pos fun i _ => hpos i
  apply mul_right_cancel₀ (b:=Z) hZ.ne'
  calc
    _ = _ := hcut
    _ = _ := by dsimp [Z]; ring

theorem linkedGeneration_phased_sample [Fintype I] [DecidableEq I] (hN : 0<N) (z : LinkedGeneration N)
    (s : ℝ) (r : unitInterval) (e : I ↪ Fin N) :
    (linkedGenerationRow hN s r z).map (fun v i => v (e i)) =
      Measure.pi (fun _ : I => physicalLinkedChild hN (Real.exp s) (Real.exp_pos s) r (fun j => (z j).2)) := by
  let x := fun j => (z j).2
  let μ := physicalLinkedChild hN (Real.exp s) (Real.exp_pos s) r x
  let : IsProbabilityMeasure μ := recombiningChild_probability _ _ _
  exact pi_map_precompose_embedding (fun _ : Fin N => μ) e

end Rhone.MarkovChain.TwoTypeAugmented
