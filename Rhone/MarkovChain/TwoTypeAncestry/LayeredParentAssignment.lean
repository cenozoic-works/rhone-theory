/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.TwoTypeAncestry.ConditionalParentAssignment

/-! # Product posterior along a complete finite type history -/

@[expose] public section

noncomputable section

namespace Rhone.MarkovChain

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

def precedingAdultArray {X : Type*} {m : ℕ} (x₀ : X) (children : Fin m → X) (t : Fin m) : X :=
  if h : t.val = 0 then x₀ else children ⟨t.val - 1, by have := t.isLt; omega⟩

def layeredPairWordWeight {P X : Type*} [MeasurableSpace P] [MeasurableSpace X] {m : ℕ}
    (μ : Fin m → X → Measure (P × X)) (x₀ : X) (z : Fin m → P × X) : ℝ≥0∞ :=
  ∏ t, μ t (precedingAdultArray x₀ (fun u => (z u).2) t) {z t}

def layeredPairWordLaw {P X : Type*} [Fintype P] [Fintype X]
    [MeasurableSpace P] [MeasurableSpace X] {m : ℕ}
    (μ : Fin m → X → Measure (P × X)) (x₀ : X) : Measure (Fin m → P × X) :=
  ∑ z, layeredPairWordWeight μ x₀ z • Measure.dirac z

private theorem layeredPairWordLaw_singleton {P X : Type*} [Fintype P] [Fintype X]
    [MeasurableSpace P] [MeasurableSpace X]
    [MeasurableSingletonClass P] [MeasurableSingletonClass X]
    {m : ℕ} (μ : Fin m → X → Measure (P × X)) (x₀ : X) (z : Fin m → P × X) :
    layeredPairWordLaw μ x₀ {z} = layeredPairWordWeight μ x₀ z := by
  classical
  simp only [layeredPairWordLaw, Measure.finsetSum_apply, Measure.smul_apply,
    Measure.dirac_apply' _ (measurableSet_singleton z), smul_eq_mul, Set.indicator,
    Set.mem_singleton_iff, mul_ite, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte,
    Pi.one_apply, mul_one]

private theorem precedingAdultArray_snoc_castSucc {P X : Type*} {m : ℕ} (x₀ : X)
    (z : Fin m → P × X) (a : P × X) (t : Fin m) :
    precedingAdultArray x₀ (fun u => (Fin.snoc (α := fun _ => P × X) z a u).2) t.castSucc =
      precedingAdultArray x₀ (fun u => (z u).2) t := by
  unfold precedingAdultArray
  by_cases h : t.val = 0
  · simp [h]
  · simp only [Fin.val_castSucc, dite_eq_right h]
    let i : Fin m := ⟨t.val - 1, by have := t.isLt; omega⟩
    exact congrArg Prod.snd (Fin.snoc_castSucc (α := fun _ => P × X) a z i)

private def lastAdultArray {P X : Type*} {m : ℕ} (x₀ : X) (z : Fin m → P × X) : X :=
  if hm : m = 0 then x₀ else (z ⟨m - 1, by omega⟩).2

private theorem precedingAdultArray_snoc_last {P X : Type*} {m : ℕ} (x₀ : X)
    (z : Fin m → P × X) (a : P × X) :
    precedingAdultArray x₀ (fun u => (Fin.snoc (α := fun _ => P × X) z a u).2) (Fin.last m) =
      lastAdultArray x₀ z := by
  unfold precedingAdultArray lastAdultArray
  by_cases h : m = 0
  · simp [h]
  · simp only [Fin.val_last, dite_eq_right h]
    let i : Fin m := ⟨m - 1, by omega⟩
    exact congrArg Prod.snd (Fin.snoc_castSucc (α := fun _ => P × X) a z i)

private theorem layeredPairWordWeight_snoc {P X : Type*} [MeasurableSpace P] [MeasurableSpace X]
    {m : ℕ} (μ : Fin (m + 1) → X → Measure (P × X)) (x₀ : X)
    (z : Fin m → P × X) (a : P × X) :
    layeredPairWordWeight μ x₀ (Fin.snoc z a) =
      layeredPairWordWeight (fun t => μ t.castSucc) x₀ z *
        μ (Fin.last m) (lastAdultArray x₀ z) {a} := by
  rw [layeredPairWordWeight, Fin.prod_univ_castSucc, layeredPairWordWeight,
    precedingAdultArray_snoc_last, Fin.snoc_last]
  congr 1
  apply prod_congr rfl
  intro t _
  rw [precedingAdultArray_snoc_castSucc, Fin.snoc_castSucc]

theorem sum_layeredPairWordWeight_eq_one {P X : Type*} [Fintype P] [Fintype X]
    [MeasurableSpace P] [MeasurableSpace X]
    [MeasurableSingletonClass P] [MeasurableSingletonClass X]
    {m : ℕ} (μ : Fin m → X → Measure (P × X)) [∀ t x, IsProbabilityMeasure (μ t x)]
    (x₀ : X) : ∑ z, layeredPairWordWeight μ x₀ z = 1 := by
  induction m with
  | zero =>
    simp only [layeredPairWordWeight, Finset.univ_eq_empty, prod_empty, sum_const,
      card_univ, Fintype.card_pi, nsmul_eq_mul, Nat.cast_one, one_mul]
  | succ m ih =>
    let e : (Fin m → P × X) × (P × X) ≃ (Fin (m + 1) → P × X) :=
      (Equiv.prodComm _ _).trans (Fin.snocEquiv (fun _ => P × X))
    rw [← e.sum_comp (layeredPairWordWeight μ x₀), Fintype.sum_prod_type]
    calc
      _ = ∑ z, layeredPairWordWeight (fun t => μ t.castSucc) x₀ z := by
        apply sum_congr rfl
        intro z _
        change (∑ a : P × X, layeredPairWordWeight μ x₀ (Fin.snoc z a)) = _
        simp_rw [layeredPairWordWeight_snoc]
        rw [← mul_sum, sum_measure_singleton, Finset.coe_univ, measure_univ, mul_one]
      _ = 1 := ih (fun t => μ t.castSucc)

theorem layeredPairWordLaw_isProbabilityMeasure {P X : Type*} [Fintype P] [Fintype X]
    [MeasurableSpace P] [MeasurableSpace X]
    [MeasurableSingletonClass P] [MeasurableSingletonClass X]
    {m : ℕ} (μ : Fin m → X → Measure (P × X)) [∀ t x, IsProbabilityMeasure (μ t x)]
    (x₀ : X) : IsProbabilityMeasure (layeredPairWordLaw μ x₀) := by
  constructor
  simp only [layeredPairWordLaw, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
  exact sum_layeredPairWordWeight_eq_one μ x₀

theorem restrict_layeredPairWordLaw_eq_restrict_pi {P X : Type*} [Fintype P] [Fintype X]
    [MeasurableSpace P] [MeasurableSpace X]
    [MeasurableSingletonClass P] [MeasurableSingletonClass X]
    {m : ℕ} (μ : Fin m → X → Measure (P × X)) [∀ t x, IsFiniteMeasure (μ t x)]
    (x₀ : X) (children : Fin m → X) :
    let A : Set (Fin m → P × X) := {z | ∀ t, (z t).2 = children t}
    (layeredPairWordLaw μ x₀).restrict A =
      (Measure.pi (fun t => μ t (precedingAdultArray x₀ children t))).restrict A := by
  let A : Set (Fin m → P × X) := {z | ∀ t, (z t).2 = children t}
  change (layeredPairWordLaw μ x₀).restrict A =
    (Measure.pi (fun t => μ t (precedingAdultArray x₀ children t))).restrict A
  apply Measure.ext_of_singleton
  intro z
  rw [Measure.restrict_apply (measurableSet_singleton z),
    Measure.restrict_apply (measurableSet_singleton z)]
  by_cases hz : z ∈ A
  · have hza : {z} ∩ A = {z} := Set.singleton_inter_of_mem hz
    rw [hza, layeredPairWordLaw_singleton, Measure.pi_singleton, layeredPairWordWeight]
    have ha : (fun t => (z t).2) = children := funext hz
    rw [ha]
  · rw [Set.singleton_inter_eq_empty.mpr hz, measure_empty, measure_empty]

theorem conditional_layered_parentAssignment {P X : Type*} [Fintype P] [Fintype X]
    [MeasurableSpace P] [MeasurableSpace X]
    [MeasurableSingletonClass P] [MeasurableSingletonClass X]
    {m : ℕ} (μ : Fin m → X → Measure (P × X)) [∀ t x, IsFiniteMeasure (μ t x)]
    (x₀ : X) (children : Fin m → X)
    (hpos : ∀ t, μ t (precedingAdultArray x₀ children t) (Prod.snd ⁻¹' {children t}) ≠ 0) :
    (ProbabilityTheory.cond (layeredPairWordLaw μ x₀)
      {z | ∀ t, (z t).2 = children t}).map (fun z t => (z t).1) =
      Measure.pi (fun t =>
        (ProbabilityTheory.cond (μ t (precedingAdultArray x₀ children t))
          (Prod.snd ⁻¹' {children t})).map Prod.fst) := by
  let A : Set (Fin m → P × X) := {z | ∀ t, (z t).2 = children t}
  let W := Measure.pi (fun t => μ t (precedingAdultArray x₀ children t))
  have hr : (layeredPairWordLaw μ x₀).restrict A = W.restrict A :=
    restrict_layeredPairWordLaw_eq_restrict_pi μ x₀ children
  have hm : layeredPairWordLaw μ x₀ A = W A := by
    have he := congrArg (fun ρ : Measure (Fin m → P × X) => ρ Set.univ) hr
    simpa only [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] using he
  have hc : ProbabilityTheory.cond (layeredPairWordLaw μ x₀) A = ProbabilityTheory.cond W A := by
    unfold ProbabilityTheory.cond
    rw [hr, hm]
  rw [show {z : Fin m → P × X | ∀ t, (z t).2 = children t} = A from rfl, hc]
  exact conditional_parentAssignment_pi _ children hpos

def independentParentChildArrays {I P C : Type*} [Fintype I]
    [MeasurableSpace P] [MeasurableSpace C] (μ : I → Measure (P × C)) :
    Measure ((I → P) × (I → C)) :=
  (Measure.pi μ).map (fun z => ((fun i => (z i).1), (fun i => (z i).2)))

instance {I P C : Type*} [Fintype I] [MeasurableSpace P] [MeasurableSpace C]
    (μ : I → Measure (P × C)) [∀ i, IsProbabilityMeasure (μ i)] :
    IsProbabilityMeasure (independentParentChildArrays μ) := by
  unfold independentParentChildArrays
  infer_instance

private theorem measurable_parentChildArrays {I P C : Type*}
    [MeasurableSpace P] [MeasurableSpace C] :
    Measurable (fun z : I → P × C => ((fun i => (z i).1), (fun i => (z i).2))) :=
  (Measurable.of_eval (fun i => measurable_fst.comp (measurable_pi_apply i))).prodMk
    (Measurable.of_eval (fun i => measurable_snd.comp (measurable_pi_apply i)))

theorem conditional_independentParentChildArrays {I P C : Type*} [Fintype I]
    [MeasurableSpace P] [MeasurableSpace C] [MeasurableSingletonClass C]
    (μ : I → Measure (P × C)) [∀ i, IsFiniteMeasure (μ i)] (children : I → C)
    (hpos : ∀ i, μ i (Prod.snd ⁻¹' {children i}) ≠ 0) :
    (ProbabilityTheory.cond (independentParentChildArrays μ) (Prod.snd ⁻¹' {children})).map
        Prod.fst =
      Measure.pi (fun i =>
        (ProbabilityTheory.cond (μ i) (Prod.snd ⁻¹' {children i})).map Prod.fst) := by
  rw [← conditional_parentAssignment_pi μ children hpos]
  ext A hA
  have hc : MeasurableSet {z : I → P × C | ∀ i, (z i).2 = children i} := by
    have he : {z : I → P × C | ∀ i, (z i).2 = children i} =
        Set.univ.pi (fun i => (@Prod.snd P C) ⁻¹' {children i}) := by
      ext z
      simp
    rw [he]
    exact MeasurableSet.univ_pi (fun i => measurable_snd (measurableSet_singleton (children i)))
  have hd : MeasurableSet ((Prod.snd : (I → P) × (I → C) → I → C) ⁻¹' {children}) :=
    measurable_snd (measurableSet_singleton _)
  have hp : Measurable (fun (z : I → P × C) i => (z i).1) :=
    Measurable.of_eval (fun i => measurable_fst.comp (measurable_pi_apply i))
  rw [Measure.map_apply measurable_fst hA, Measure.map_apply hp hA, cond_apply hd, cond_apply hc,
    independentParentChildArrays,
    Measure.map_apply measurable_parentChildArrays hd,
    Measure.map_apply measurable_parentChildArrays (hd.inter (measurable_fst hA))]
  have he : (fun z : I → P × C => ((fun i => (z i).1), (fun i => (z i).2))) ⁻¹'
      (Prod.snd ⁻¹' {children}) = {z : I → P × C | ∀ i, (z i).2 = children i} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, funext_iff]
  rw [Set.preimage_inter, he]
  rfl

theorem independentParentChildArrays_child_prob {I P C : Type*} [Fintype I]
    [MeasurableSpace P] [MeasurableSpace C] [MeasurableSingletonClass C]
    (μ : I → Measure (P × C)) [∀ i, IsFiniteMeasure (μ i)] (children : I → C) :
    independentParentChildArrays μ (Prod.snd ⁻¹' {children}) =
      ∏ i, μ i (Prod.snd ⁻¹' {children i}) := by
  rw [independentParentChildArrays, Measure.map_apply measurable_parentChildArrays
    (measurable_snd (measurableSet_singleton children))]
  have he : (fun z : I → P × C => ((fun i => (z i).1), (fun i => (z i).2))) ⁻¹'
      (Prod.snd ⁻¹' {children}) = Set.univ.pi (fun i => (@Prod.snd P C) ⁻¹' {children i}) := by
    ext z
    simp [funext_iff]
  rw [he, Measure.pi_pi]

theorem conditional_layered_independentParents {I P C : Type*}
    [Fintype I] [DecidableEq I] [Fintype P] [Fintype C]
    [MeasurableSpace P] [MeasurableSpace C]
    [MeasurableSingletonClass P] [MeasurableSingletonClass C] {m : ℕ}
    (μ : Fin m → (I → C) → I → Measure (P × C)) [∀ t x i, IsFiniteMeasure (μ t x i)]
    (x₀ : I → C) (children : Fin m → I → C)
    (hpos : ∀ t i, μ t (precedingAdultArray x₀ children t) i (Prod.snd ⁻¹' {children t i}) ≠ 0) :
    (ProbabilityTheory.cond
      (layeredPairWordLaw (fun t x => independentParentChildArrays (μ t x)) x₀)
      {z | ∀ t, (z t).2 = children t}).map (fun z t => (z t).1) =
      Measure.pi (fun t => Measure.pi (fun i =>
        (ProbabilityTheory.cond (μ t (precedingAdultArray x₀ children t) i)
          (Prod.snd ⁻¹' {children t i})).map Prod.fst)) := by
  let ρ t x := independentParentChildArrays (μ t x)
  let _ (t : Fin m) (x : I → C) : IsFiniteMeasure (ρ t x) :=
    Measure.isFiniteMeasure_map _ _
  have hrow : ∀ t, ρ t (precedingAdultArray x₀ children t) (Prod.snd ⁻¹' {children t}) ≠ 0 := by
    intro t
    change independentParentChildArrays _ _ ≠ 0
    rw [independentParentChildArrays_child_prob]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hpos t i)
  rw [conditional_layered_parentAssignment ρ x₀ children hrow]
  congr 1
  funext t
  exact conditional_independentParentChildArrays _ _ (hpos t)

end Rhone.MarkovChain
