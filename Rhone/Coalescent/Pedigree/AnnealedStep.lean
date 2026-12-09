/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Pedigree.Sample
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Data.Fintype.CardEmbedding

/-! # Fresh-layer annealed Mendelian sample transition -/

@[expose] public section

namespace Rhone.Coalescent.PedigreeConditioning

open MeasureTheory ProbabilityTheory
open scoped ENNReal

theorem uniformFun_eq_pi {K V : Type*} [Fintype K] [DecidableEq K]
    [Fintype V] [Nonempty V] [MeasurableSpace V] [DiscreteMeasurableSpace V] :
    (PMF.uniformOfFintype (K → V)).toMeasure =
      Measure.pi (fun _ : K => (PMF.uniformOfFintype V).toMeasure) := by
  apply Measure.ext_of_singleton
  intro w
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), Measure.pi_singleton]
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformOfFintype_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fun,
    Nat.cast_pow, ENNReal.inv_pow]

private theorem map_uniformFun_restrict {A K V : Type*} [Fintype A] [DecidableEq A]
    [Fintype K] [DecidableEq K] [Fintype V] [Nonempty V]
    [MeasurableSpace V] [DiscreteMeasurableSpace V] (x : A → K) (hx : Function.Injective x) :
    ((PMF.uniformOfFintype (K → V)).toMeasure).map (fun w a => w (x a)) =
      (PMF.uniformOfFintype (A → V)).toMeasure := by
  let ν := (PMF.uniformOfFintype V).toMeasure
  have hI : iIndepFun (fun k (w : K → V) => w k) (Measure.pi fun _ : K => ν) :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  rw [uniformFun_eq_pi, uniformFun_eq_pi]
  have h := (hI.precomp hx).map_fun_eq_pi_map
    (fun a => (measurable_pi_apply (x a)).aemeasurable)
  simpa [Measure.pi_map_eval, ν] using h

private theorem map_uniformFun_zip {K U V : Type*} [Fintype K] [DecidableEq K]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [DiscreteMeasurableSpace U]
    [Fintype V] [Nonempty V] [MeasurableSpace V] [DiscreteMeasurableSpace V] :
    (((PMF.uniformOfFintype (K → U)).toMeasure).prod
        (PMF.uniformOfFintype (K → V)).toMeasure).map (fun p k => (p.1 k, p.2 k)) =
      (PMF.uniformOfFintype (K → U × V)).toMeasure := by
  apply Measure.ext_of_singleton
  intro y
  have hPre : (fun (p : (K → U) × (K → V)) k => (p.1 k, p.2 k)) ⁻¹' {y} =
      {Prod.fst ∘ y} ×ˢ {Prod.snd ∘ y} := by
    ext p
    constructor
    · intro hp
      exact ⟨funext fun k => congrArg Prod.fst (congrFun hp k),
        funext fun k => congrArg Prod.snd (congrFun hp k)⟩
    · intro hp
      exact funext fun k => Prod.ext (congrFun hp.1 k) (congrFun hp.2 k)
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton y), hPre, Measure.prod_prod]
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_prod, Nat.cast_pow, Nat.cast_mul,
    mul_pow]
  rw [ENNReal.mul_inv (Or.inr (by simp)) (Or.inl (by simp))]

section Step

variable {I A : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
  [MeasurableSpace I] [DiscreteMeasurableSpace I] [Fintype A] [DecidableEq A]

noncomputable def annealedMendelSampleStepLaw (x : A → GeneSlot I) : Measure (A → GeneSlot I) :=
  (((PMF.uniformOfFintype (PedigreeLayer I)).toMeasure).prod
      (PMF.uniformOfFintype (SegregationMask I)).toMeasure).map
    (fun p => mendelSampleStep p.1 x p.2)

omit [Fintype A] [DecidableEq A] in
theorem map_annealedMendelSampleStepLaw_restrict {B : Type*}
    (x : B → GeneSlot I) (g : A → B) :
    (annealedMendelSampleStepLaw x).map (fun z => z ∘ g) =
      annealedMendelSampleStepLaw (x ∘ g) := by
  have hProj : Measurable (fun z : B → GeneSlot I => fun a => z (g a)) :=
    Measurable.of_eval fun a => measurable_pi_apply (g a)
  change ((((PMF.uniformOfFintype (PedigreeLayer I)).toMeasure).prod
      (PMF.uniformOfFintype (SegregationMask I)).toMeasure).map
      (fun p => mendelSampleStep p.1 x p.2)).map (fun z a => z (g a)) = _
  rw [Measure.map_map hProj Measurable.of_discrete]
  rfl

theorem annealedMendelSampleStepLaw_eq_uniform (x : A → GeneSlot I) (hx : Function.Injective x) :
    annealedMendelSampleStepLaw x = (PMF.uniformOfFintype (A → GeneSlot I)).toMeasure := by
  let F (p : PedigreeLayer I × SegregationMask I) (k : GeneSlot I) := (p.1 k, p.2 k)
  let R (w : GeneSlot I → GeneSlot I) (a : A) := w (x a)
  change (((PMF.uniformOfFintype (PedigreeLayer I)).toMeasure).prod
      (PMF.uniformOfFintype (SegregationMask I)).toMeasure).map (R ∘ F) = _
  rw [← Measure.map_map (Measurable.of_discrete (f := R)) (Measurable.of_discrete (f := F))]
  exact (congrArg (Measure.map R) map_uniformFun_zip).trans (map_uniformFun_restrict x hx)

omit [DecidableEq A] in
theorem annealedMendelSampleStepLaw_eq_pi (x : A → GeneSlot I) (hx : Function.Injective x) :
    annealedMendelSampleStepLaw x =
      Measure.pi (fun _ : A => (PMF.uniformOfFintype (GeneSlot I)).toMeasure) := by
  classical
  exact (annealedMendelSampleStepLaw_eq_uniform x hx).trans uniformFun_eq_pi

omit [Fintype A] [DecidableEq A] in
theorem annealedMendelSampleStepLaw_eq_map_occupied {B : Type*}
    [Fintype B] [DecidableEq B] (z : B → GeneSlot I) (hz : Function.Injective z) (g : A → B) :
    annealedMendelSampleStepLaw (z ∘ g) =
      ((PMF.uniformOfFintype (B → GeneSlot I)).toMeasure).map (fun w => w ∘ g) := by
  rw [← annealedMendelSampleStepLaw_eq_uniform z hz, map_annealedMendelSampleStepLaw_restrict]

omit [DecidableEq A] in
theorem annealedMendelSampleStepLaw_real_no_collision
    (x : A → GeneSlot I) (hx : Function.Injective x) :
    (annealedMendelSampleStepLaw x).real {z | Function.Injective z} =
      ((Fintype.card (GeneSlot I)).descFactorial (Fintype.card A) : ℝ) /
        (Fintype.card (GeneSlot I) : ℝ) ^ Fintype.card A := by
  classical
  let E : Set (A → GeneSlot I) := {z | Function.Injective z}
  let : Fintype E := Fintype.ofFinite E
  let e : E ≃ (A ↪ GeneSlot I) :=
    { toFun := fun z => ⟨z.val, z.property⟩
      invFun := fun f => ⟨f, f.injective⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  change (annealedMendelSampleStepLaw x).real E = _
  rw [annealedMendelSampleStepLaw_eq_uniform x hx, measureReal_def,
    PMF.toMeasure_uniformOfFintype_apply E MeasurableSet.of_discrete,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    Fintype.card_congr e, Fintype.card_embedding_eq, Fintype.card_fun, Nat.cast_pow]

omit [Fintype A] [DecidableEq A] in
theorem map_annealedMendelSampleStepLaw_split_of_disjoint {B : Type*} [Finite A] [Finite B]
    (x : A → GeneSlot I) (y : B → GeneSlot I) (hxy : Function.Injective (Sum.elim x y)) :
    (annealedMendelSampleStepLaw (Sum.elim x y)).map
      (fun w => (fun a => w (Sum.inl a), fun b => w (Sum.inr b))) =
      (annealedMendelSampleStepLaw x).prod (annealedMendelSampleStepLaw y) := by
  let : Fintype A := Fintype.ofFinite A
  let : Fintype B := Fintype.ofFinite B
  have hx : Function.Injective x := fun _ _ h => Sum.inl.inj (hxy h)
  have hy : Function.Injective y := fun _ _ h => Sum.inr.inj (hxy h)
  rw [annealedMendelSampleStepLaw_eq_pi _ hxy, annealedMendelSampleStepLaw_eq_pi x hx,
    annealedMendelSampleStepLaw_eq_pi y hy]
  exact (measurePreserving_sumPiEquivProdPi
    (fun _ : A ⊕ B => (PMF.uniformOfFintype (GeneSlot I)).toMeasure)).map_eq

end Step

end Rhone.Coalescent.PedigreeConditioning
