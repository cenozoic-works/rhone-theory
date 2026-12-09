/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Pedigree.ReplicaMergerEvent

/-! # Independent replica rows off the shared-slot region -/

@[expose] public section

namespace Rhone.Coalescent.PedigreeConditioning

open MeasureTheory ProbabilityTheory Rhone.MarkovChain Finset Matrix

variable {I A B : Type*} [Fintype I] [DecidableEq I] [Nonempty I] [MeasurableSpace I]
  [DiscreteMeasurableSpace I] [Finite A] [Finite B]

private def parentMatch (x y : A → GeneSlot I) : Set (PedigreeLayer I) :=
  {P | ∀ a, P (x a) = (y a).1}

private def maskMatch (x y : A → GeneSlot I) : Set (SegregationMask I) :=
  {M | ∀ a, M (x a) = (y a).2}

private theorem annealed_step_singleton (x y : A → GeneSlot I) :
    annealedMendelSampleStepLaw x {y} =
      (PMF.uniformOfFintype (PedigreeLayer I)).toMeasure (parentMatch x y) *
        (PMF.uniformOfFintype (SegregationMask I)).toMeasure (maskMatch x y) := by
  have hE : (fun p : PedigreeLayer I × SegregationMask I => mendelSampleStep p.1 x p.2) ⁻¹'
      {y} = parentMatch x y ×ˢ maskMatch x y := by
    ext p
    simp [mendelSampleStep, funext_iff, Prod.ext_iff, parentMatch, maskMatch, forall_and]
  rw [annealedMendelSampleStepLaw, Measure.map_apply Measurable.of_discrete, hE,
    Measure.prod_prod]
  exact MeasurableSet.of_discrete

private theorem parentMatch_independent (x y : A → GeneSlot I) (u v : B → GeneSlot I)
    (hDis : ∀ a b, x a ≠ u b) :
    (PMF.uniformOfFintype (PedigreeLayer I)).toMeasure (parentMatch x y ∩ parentMatch u v) =
      (PMF.uniformOfFintype (PedigreeLayer I)).toMeasure (parentMatch x y) *
        (PMF.uniformOfFintype (PedigreeLayer I)).toMeasure (parentMatch u v) := by
  classical
  let : Fintype A := Fintype.ofFinite A
  let : Fintype B := Fintype.ofFinite B
  let μ := (PMF.uniformOfFintype (PedigreeLayer I)).toMeasure
  let L := univ.image x
  let R := univ.image u
  let i (a : A) : L := ⟨x a, mem_image_of_mem x (mem_univ a)⟩
  let j (b : B) : R := ⟨u b, mem_image_of_mem u (mem_univ b)⟩
  have hd : Disjoint L R := disjoint_left.mpr fun _ hl hr => by
    obtain ⟨a, _, ha⟩ := mem_image.mp hl
    obtain ⟨b, _, hb⟩ := mem_image.mp hr
    exact hDis a b (ha.trans hb.symm)
  have hInd : iIndepFun (fun k (P : PedigreeLayer I) => P k) μ := by
    dsimp [μ]
    rw [uniformFun_eq_pi]
    exact iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have hPair := iIndepFun.indepFun_finset L R hd hInd (fun k => measurable_pi_apply k)
  let F (P : L → I) (a : A) := P (i a)
  let G (P : R → I) (b : B) := P (j b)
  have hF : Measurable F := Measurable.of_eval fun a => measurable_pi_apply (i a)
  have hG : Measurable G := Measurable.of_eval fun b => measurable_pi_apply (j b)
  let E : Set (A → I) := {a | ∀ k, a k = (y k).1}
  let F' : Set (B → I) := {a | ∀ k, a k = (v k).1}
  have hE : MeasurableSet E := MeasurableSet.of_discrete
  have hF' : MeasurableSet F' := MeasurableSet.of_discrete
  exact (hPair.comp hF hG).measure_inter_preimage_eq_mul E F' hE hF'

noncomputable def mendelIndependentReplicaStepLaw (s : MendelReplicaState I A B) :
    Measure (MendelReplicaState I A B) :=
  (annealedMendelSampleStepLaw s.1).prod (annealedMendelSampleStepLaw s.2)

theorem mendelReplicaStepLaw_eq_independent_of_disjoint (s : MendelReplicaState I A B)
    (hDis : ∀ a b, s.1 a ≠ s.2 b) :
    mendelReplicaStepLaw s = mendelIndependentReplicaStepLaw s := by
  apply Measure.ext_of_singleton
  intro r
  let E := parentMatch s.1 r.1 ∩ parentMatch s.2 r.2
  let F := maskMatch s.1 r.1 ×ˢ maskMatch s.2 r.2
  have hE : (fun l : MendelReplicaLayer I => mendelReplicaStep l s) ⁻¹' {r} = E ×ˢ F := by
    ext w
    simp only [mendelReplicaStep, mendelSampleStep, Set.mem_preimage, Set.mem_singleton_iff,
      Prod.ext_iff, funext_iff, E, F, Set.mem_prod, Set.mem_inter_iff, parentMatch, maskMatch,
      Set.mem_ofPred_eq, forall_and]
    tauto
  rw [mendelReplicaStepLaw, Measure.map_apply Measurable.of_discrete (measurableSet_singleton r),
    hE, mendelReplicaLayerLaw, Measure.prod_prod]
  dsimp [E, F]
  rw [Measure.prod_prod, parentMatch_independent _ _ _ _ hDis,
    mendelIndependentReplicaStepLaw, ← Set.singleton_prod_singleton, Measure.prod_prod,
    annealed_step_singleton, annealed_step_singleton]
  ac_rfl

end Rhone.Coalescent.PedigreeConditioning
