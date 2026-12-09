/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Pedigree.ThreeCollision
public import Rhone.Coalescent.Pedigree.Consecutive
public import Rhone.MarkovChain.Trajectory

/-! # A shared-pedigree replica step with independent segregation masks -/

@[expose] public section

namespace Rhone.Coalescent.PedigreeConditioning

open MeasureTheory Rhone.MarkovChain Finset Matrix

abbrev MendelReplicaState (I A B : Type*) :=
  (A → GeneSlot I) × (B → GeneSlot I)

abbrev MendelReplicaLayer (I : Type*) :=
  PedigreeLayer I × (SegregationMask I × SegregationMask I)

variable {I A B : Type*}

def mendelReplicaStep (l : MendelReplicaLayer I) (s : MendelReplicaState I A B) :
    MendelReplicaState I A B :=
  (mendelSampleStep l.1 s.1 l.2.1, mendelSampleStep l.1 s.2 l.2.2)

variable [Fintype I] [DecidableEq I] [Nonempty I] [MeasurableSpace I]
  [DiscreteMeasurableSpace I]

noncomputable def mendelReplicaLayerLaw (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I]
    [MeasurableSpace I] : Measure (MendelReplicaLayer I) :=
  (PMF.uniformOfFintype (PedigreeLayer I)).toMeasure.prod
    ((PMF.uniformOfFintype (SegregationMask I)).toMeasure.prod
      (PMF.uniformOfFintype (SegregationMask I)).toMeasure)

noncomputable instance : IsProbabilityMeasure (mendelReplicaLayerLaw I) := by
  unfold mendelReplicaLayerLaw
  infer_instance

noncomputable def mendelReplicaStepLaw (s : MendelReplicaState I A B) :
    Measure (MendelReplicaState I A B) :=
  (mendelReplicaLayerLaw I).map (fun l => mendelReplicaStep l s)

noncomputable instance (s : MendelReplicaState I A B) :
    IsProbabilityMeasure (mendelReplicaStepLaw s) :=
  (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).2 inferInstance

omit [Nonempty I] [MeasurableSpace I] [DiscreteMeasurableSpace I] in
private theorem uniform_independent_masks_real_same_coin (u v : GeneSlot I) :
    ((PMF.uniformOfFintype (SegregationMask I)).toMeasure.prod
      (PMF.uniformOfFintype (SegregationMask I)).toMeasure).real {m | m.1 u = m.2 v} =
      (1 / 2 : ℝ) := by
  let μ := (PMF.uniformOfFintype (SegregationMask I)).toMeasure
  let ν := (PMF.uniformOfFintype (Fin 2)).toMeasure
  let E : Set (Fin 2 × Fin 2) := {c | c.1 = c.2}
  have hEval (z : GeneSlot I) : μ.map (fun w => w z) = ν := by
    dsimp [μ, ν]
    rw [uniformFun_eq_pi]
    simp [Measure.pi_map_eval]
  change (μ.prod μ).real (Prod.map (fun w => w u) (fun w => w v) ⁻¹' E) = _
  rw [← map_measureReal_apply ((measurable_pi_apply u).prodMap (measurable_pi_apply v))
    MeasurableSet.of_discrete, ← Measure.map_prod_map _ _ (measurable_pi_apply u)
    (measurable_pi_apply v), hEval u, hEval v]
  have hE : E = ({0} ×ˢ {0}) ∪ ({1} ×ˢ {1}) := by
    ext c
    rcases c with ⟨c, d⟩
    fin_cases c <;> fin_cases d <;> decide
  have hDisjoint : Disjoint (({0} : Set (Fin 2)) ×ˢ ({0} : Set (Fin 2))) ({1} ×ˢ {1}) := by
    refine Set.disjoint_left.2 ?_
    rintro ⟨i, j⟩ ⟨hi, _⟩ ⟨hj, _⟩
    have hi' : i = 0 := hi
    have hj' : i = 1 := hj
    exact (by decide : (0 : Fin 2) ≠ 1) (hi'.symm.trans hj')
  have hSecond : MeasurableSet (({1} : Set (Fin 2)) ×ˢ ({1} : Set (Fin 2))) :=
    MeasurableSet.of_discrete
  rw [hE, measureReal_union (μ := ν.prod ν) hDisjoint hSecond,
    measureReal_prod_prod, measureReal_prod_prod]
  norm_num [ν, measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformOfFintype_apply]

theorem mendelReplicaStepLaw_real_cross_overlap (s : MendelReplicaState I A B) (a : A) (b : B) :
    (mendelReplicaStepLaw s).real {r | r.1 a = r.2 b} =
      if s.1 a = s.2 b then 1 / 2 else 1 / (2 * (Fintype.card I : ℝ)) := by
  let P : Set (PedigreeLayer I) := {p | p (s.1 a) = p (s.2 b)}
  let M : Set (SegregationMask I × SegregationMask I) := {m | m.1 (s.1 a) = m.2 (s.2 b)}
  have hE : (fun l => mendelReplicaStep l s) ⁻¹' {r | r.1 a = r.2 b} = P ×ˢ M := by
    ext l
    simp [mendelReplicaStep, mendelSampleStep, P, M, Prod.ext_iff]
  have hEvent : MeasurableSet {r : MendelReplicaState I A B | r.1 a = r.2 b} :=
    measurableSet_eq_fun ((measurable_pi_apply a).comp measurable_fst)
      ((measurable_pi_apply b).comp measurable_snd)
  rw [mendelReplicaStepLaw, map_measureReal_apply Measurable.of_discrete hEvent, hE,
    mendelReplicaLayerLaw, measureReal_prod_prod, uniform_independent_masks_real_same_coin]
  split_ifs with h
  · have hP : P = Set.univ := by ext p; simp [P, h]
    rw [hP, probReal_univ, one_mul]
  · change (PMF.uniformOfFintype (PedigreeLayer I)).toMeasure.real
      {p | p (s.1 a) = p (s.2 b)} * (1 / 2) = _
    rw [show (PMF.uniformOfFintype (PedigreeLayer I)).toMeasure.real
      {p | p (s.1 a) = p (s.2 b)} = 1 / (Fintype.card I : ℝ) from
        uniformPedigreeLayer_real_same_parent (s.1 a, s.2 b) h]
    ring

theorem map_mendelReplicaStepLaw_fst (s : MendelReplicaState I A B) :
    (mendelReplicaStepLaw s).map Prod.fst = annealedMendelSampleStepLaw s.1 := by
  let F (l : PedigreeLayer I × SegregationMask I) := mendelSampleStep l.1 s.1 l.2
  have hF : Measurable F := Measurable.of_discrete
  change ((mendelReplicaLayerLaw I).map (fun l => mendelReplicaStep l s)).map Prod.fst = _
  rw [Measure.map_map measurable_fst Measurable.of_discrete]
  change (mendelReplicaLayerLaw I).map (F ∘ Prod.map id Prod.fst) = _
  rw [← Measure.map_map hF (measurable_id.prodMap measurable_fst), mendelReplicaLayerLaw,
    ← Measure.map_prod_map _ _ measurable_id measurable_fst, Measure.map_id,
    Measure.map_fst_prod, measure_univ, one_smul]
  rfl

theorem map_mendelReplicaStepLaw_snd (s : MendelReplicaState I A B) :
    (mendelReplicaStepLaw s).map Prod.snd = annealedMendelSampleStepLaw s.2 := by
  let F (l : PedigreeLayer I × SegregationMask I) := mendelSampleStep l.1 s.2 l.2
  have hF : Measurable F := Measurable.of_discrete
  change ((mendelReplicaLayerLaw I).map (fun l => mendelReplicaStep l s)).map Prod.snd = _
  rw [Measure.map_map measurable_snd Measurable.of_discrete]
  change (mendelReplicaLayerLaw I).map (F ∘ Prod.map id Prod.snd) = _
  rw [← Measure.map_map hF (measurable_id.prodMap measurable_snd), mendelReplicaLayerLaw,
    ← Measure.map_prod_map _ _ measurable_id measurable_snd, Measure.map_id,
    Measure.map_snd_prod, measure_univ, one_smul]
  rfl

section Chain

variable [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

private theorem real_eq_sum_singleton {X : Type*} [Fintype X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (E : Set X) [DecidablePred (· ∈ E)] :
    (∑ y, μ.real {y} * (if y ∈ E then 1 else 0)) = μ.real E := by
  simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
  rw [sum_measureReal_singleton]
  congr 1
  ext y
  simp

noncomputable def mendelReplicaChain (I A B : Type*) [Fintype I] [DecidableEq I]
    [Nonempty I] [MeasurableSpace I] [DiscreteMeasurableSpace I]
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] :
    FinChain (MendelReplicaState I A B) where
  P := Matrix.of fun s r => (mendelReplicaStepLaw s).real {r}
  nonneg := fun _ _ => measureReal_nonneg
  row_sum := by
    intro s
    rw [show (∑ r, Matrix.of (fun s r : MendelReplicaState I A B =>
        (mendelReplicaStepLaw s).real {r}) s r) = ∑ r ∈ univ, (mendelReplicaStepLaw s).real {r}
        from rfl, sum_measureReal_singleton, Finset.coe_univ, probReal_univ]

theorem mendelReplicaChain_expect_indicator (s : MendelReplicaState I A B)
    (E : Set (MendelReplicaState I A B)) [DecidablePred (· ∈ E)] :
    (mendelReplicaChain I A B).expect (fun r => if r ∈ E then 1 else 0) s =
      (mendelReplicaStepLaw s).real E :=
  real_eq_sum_singleton _ E

def mendelCrossSlot (a : A) (b : B) (s : MendelReplicaState I A B) : ℝ :=
  if s.1 a = s.2 b then 1 else 0

theorem mendelReplicaChain_expect_crossSlot (a : A) (b : B) :
    (mendelReplicaChain I A B).expect (mendelCrossSlot a b) =
      fun s => (1 / 2) * mendelCrossSlot a b s +
        (1 / (2 * (Fintype.card I : ℝ))) * (1 - mendelCrossSlot a b s) := by
  funext s
  rw [show (mendelReplicaChain I A B).expect (mendelCrossSlot a b) s =
      (mendelReplicaStepLaw s).real {r | r.1 a = r.2 b} from
      mendelReplicaChain_expect_indicator s {r | r.1 a = r.2 b},
    mendelReplicaStepLaw_real_cross_overlap]
  split_ifs with h <;> simp [mendelCrossSlot, h]

end Chain

end Rhone.Coalescent.PedigreeConditioning
