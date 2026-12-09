/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.SharedClock.MeshMarkSelection
public import Rhone.Probability.PoissonSingleEvent

/-! # Finite good-word matching for independent and merged Poisson clocks -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent.ExchangeablePartition

open Finset MeasureTheory ProbabilityTheory Rhone.Probability
open scoped ENNReal NNReal

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
def poissonGoodWordCounts {I : Type*} [DecidableEq I] {k : ℕ}
    (w : Fin k → Option I) (j : Fin k) (i : I) : ℕ :=
  if w j = some i then 1 else 0

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
def poissonGoodWordTickCounts {I : Type*} {k : ℕ} (w : Fin k → Option I) (j : Fin k) : ℕ :=
  if (w j).isSome then 1 else 0

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
def poissonGoodWordTickIndex {I : Type*} {k : ℕ} (w : Fin k → Option I) (j : Fin k) : ℕ :=
  ∑ a ∈ range j.val, if h : a < k then poissonGoodWordTickCounts w ⟨a, h⟩ else 0

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem poissonGoodWordTickIndex_injective {I : Type*} {k : ℕ} (w : Fin k → Option I) :
    Function.Injective (fun j : {j // (w j).isSome} => poissonGoodWordTickIndex w j) := by
  apply StrictMono.injective
  intro i j hij
  let f (a : ℕ) := if h : a < k then poissonGoodWordTickCounts w ⟨a, h⟩ else 0
  have hi : f i.val.val = 1 := by
    simp [f, i.val.isLt, poissonGoodWordTickCounts, i.property]
  have hsub : range (i.val.val + 1) ⊆ range j.val.val :=
    range_mono (Nat.succ_le_of_lt hij)
  have hs : ∑ a ∈ range (i.val.val + 1), f a ≤ ∑ a ∈ range j.val.val, f a :=
    sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  rw [sum_range_succ, hi] at hs
  exact Nat.lt_of_succ_le hs

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
def poissonGoodWordTagEvent {I : Type*} {k : ℕ} (w : Fin k → Option I) : Set (ℕ → I) :=
  (fun z (j : {j // (w j).isSome}) => z (poissonGoodWordTickIndex w j)) ⁻¹'
    {fun j : {j // (w j).isSome} => (w j).get j.property}

private theorem pi_real_singleton_general {I β : Type*} [Fintype I] [MeasurableSpace β]
    [MeasurableSingletonClass β] (μ : I → Measure β) [∀ i, IsProbabilityMeasure (μ i)]
    (u : I → β) :
    (Measure.pi μ).real {u} = ∏ i, (μ i).real {u i} := by
  have he : ({u} : Set (I → β)) = Set.pi Set.univ (fun i => {u i}) := by
    ext v
    simp only [Set.mem_singleton_iff, Set.mem_pi, Set.mem_univ, true_implies]
    exact ⟨fun h => congrFun h, funext⟩
  rw [measureReal_def, he, Measure.pi_pi, ENNReal.toReal_prod]
  rfl

private theorem poissonGoodWordTagEvent_measureReal {I : Type*} [MeasurableSpace I]
    [MeasurableSingletonClass I] {k : ℕ} (w : Fin k → Option I) (τ : Measure I)
    [IsProbabilityMeasure τ] :
    (Measure.infinitePi (fun _ : ℕ => τ)).real (poissonGoodWordTagEvent w) =
      ∏ j : Fin k, (w j).elim 1 (fun i => τ.real {i}) := by
  classical
  let J := {j : Fin k // (w j).isSome}
  let f (z : ℕ → I) (j : J) := z (poissonGoodWordTickIndex w j)
  have hf : Measurable f := Measurable.of_eval fun j => measurable_pi_apply _
  let q (j : J) := (w j).get j.property
  change (Measure.infinitePi (fun _ : ℕ => τ)).real (f ⁻¹' {q}) = _
  rw [← map_measureReal_apply hf (measurableSet_singleton q),
    show (Measure.infinitePi (fun _ : ℕ => τ)).map f = _ from
      iidStream_map_injective_selection τ _ (poissonGoodWordTickIndex_injective w),
    Measure.infinitePi_eq_pi, pi_real_singleton_general]
  let g (j : Fin k) := (w j).elim 1 (fun i => τ.real {i})
  have hq : ∀ j : J, τ.real {q j} = g j := by
    intro j
    cases hj : w j.val with
    | none => exact (by simpa [hj] using j.property : False).elim
    | some i => simp [q, g, hj]
  change (∏ j : J, τ.real {q j}) = ∏ j, g j
  rw [prod_congr rfl (fun j _ => hq j),
    ← Finset.prod_subtype (univ.filter fun j => (w j).isSome) (fun j => by simp) g,
    prod_filter]
  apply prod_congr rfl
  intro j _
  cases hj : w j <;> simp [g, hj]

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem poissonGoodWord_independent_eq_merged
    {I : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace I] [MeasurableSingletonClass I]
    {k : ℕ} (w : Fin k → Option I) (r : I → ℝ≥0) (dt : Fin k → ℝ≥0)
    (τ : Measure I) [IsProbabilityMeasure τ]
    (hr : 0 < ∑ i, r i) (hτ : ∀ i, τ.real {i} = (r i : ℝ) / (∑ j, (r j : ℝ))) :
    (Measure.pi (fun j => Measure.pi (fun i => poissonMeasure (r i * dt j)))).real
        {poissonGoodWordCounts w} =
      ((Measure.pi (fun j => poissonMeasure ((∑ i, r i) * dt j))).prod
        (Measure.infinitePi (fun _ : ℕ => τ))).real
        ({poissonGoodWordTickCounts w} ×ˢ poissonGoodWordTagEvent w) := by
  rw [pi_real_singleton_general, measureReal_def, Measure.prod_prod,
    ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, pi_real_singleton_general,
    poissonGoodWordTagEvent_measureReal, ← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  have hsum : ∑ i, ((r i * dt j : ℝ≥0) : ℝ) =
      (((∑ i, r i) * dt j : ℝ≥0) : ℝ) := by
    simp only [NNReal.coe_mul, NNReal.coe_sum, sum_mul]
  cases hw : w j with
  | none =>
    have he : poissonGoodWordCounts w j = fun _ => 0 := by
      funext i
      simp [poissonGoodWordCounts, hw]
    rw [he, pi_poisson_real_zero, hsum, poissonGoodWordTickCounts, hw]
    simp [poissonMeasure_real_singleton]
  | some a =>
    have he : poissonGoodWordCounts w j = fun i => if i = a then 1 else 0 := by
      funext i
      simp [poissonGoodWordCounts, hw, eq_comm]
    rw [he, pi_poisson_real_single_event, hsum, poissonGoodWordTickCounts, hw]
    simp only [Option.isSome_some, ite_true, Option.elim_some, hτ, poissonMeasure_real_singleton,
      pow_one, Nat.factorial_one, Nat.cast_one, div_one, NNReal.coe_mul, NNReal.coe_sum]
    have hne : (∑ i, (r i : ℝ)) ≠ 0 := by exact_mod_cast hr.ne'
    field_simp

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem poissonGoodWordCounts_injective {I : Type*} [DecidableEq I] {k : ℕ} :
    Function.Injective (poissonGoodWordCounts (I := I) (k := k)) := by
  intro u v h
  funext j
  cases hu : u j with
  | none =>
    cases hv : v j with
    | none => rfl
    | some i =>
      have hc := congrFun (congrFun h j) i
      simp [poissonGoodWordCounts, hu, hv] at hc
  | some i =>
    have hc := congrFun (congrFun h j) i
    simp [poissonGoodWordCounts, hu] at hc
    exact hc.symm

private theorem poissonGoodWordMerged_unique {I : Type*} {k : ℕ}
    {u v : Fin k → Option I} {d : Fin k → ℕ} {z : ℕ → I}
    (hu : (d, z) ∈ ({poissonGoodWordTickCounts u} ×ˢ poissonGoodWordTagEvent u))
    (hv : (d, z) ∈ ({poissonGoodWordTickCounts v} ×ˢ poissonGoodWordTagEvent v)) : u = v := by
  have hcount : poissonGoodWordTickCounts u = poissonGoodWordTickCounts v := hu.1.symm.trans hv.1
  have hindex (j : Fin k) : poissonGoodWordTickIndex u j = poissonGoodWordTickIndex v j := by
    simp only [poissonGoodWordTickIndex, hcount]
  funext j
  have hc := congrFun hcount j
  cases hj : u j with
  | none =>
    cases h' : v j with
    | none => rfl
    | some i => simp [poissonGoodWordTickCounts, hj, h'] at hc
  | some a =>
    cases h' : v j with
    | none => simp [poissonGoodWordTickCounts, hj, h'] at hc
    | some b =>
      have hu' := congrFun hu.2 (⟨j, by simp [hj]⟩ : {i // (u i).isSome})
      have hv' := congrFun hv.2 (⟨j, by simp [h']⟩ : {i // (v i).isSome})
      change z (poissonGoodWordTickIndex u j) = (u j).get _ at hu'
      change z (poissonGoodWordTickIndex v j) = (v j).get _ at hv'
      simp only [hj, h', Option.get_some, hindex] at hu' hv'
      exact congrArg some (hu'.symm.trans hv')

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
def poissonIndependentGoodWord {I : Type*} [DecidableEq I] {k : ℕ}
    (c : Fin k → I → ℕ) : Option (Fin k → Option I) := by
  classical
  exact if h : ∃ w, poissonGoodWordCounts w = c then some (Classical.choose h) else none

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
def poissonMergedGoodWord {I : Type*} {k : ℕ}
    (x : (Fin k → ℕ) × (ℕ → I)) : Option (Fin k → Option I) := by
  classical
  exact if h : ∃ w, x ∈ ({poissonGoodWordTickCounts w} ×ˢ poissonGoodWordTagEvent w) then
    some (Classical.choose h) else none

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem poissonIndependentGoodWord_preimage {I : Type*} [DecidableEq I] {k : ℕ}
    (w : Fin k → Option I) :
    poissonIndependentGoodWord ⁻¹' {some w} = {poissonGoodWordCounts w} := by
  classical
  ext c
  simp only [Set.mem_preimage, Set.mem_singleton_iff, poissonIndependentGoodWord]
  split_ifs with h
  · simp only [Option.some.injEq]
    exact ⟨fun he => he ▸ (Classical.choose_spec h).symm,
      fun he => poissonGoodWordCounts_injective ((Classical.choose_spec h).trans he)⟩
  · constructor
    · intro he
      cases he
    · exact fun he => (h ⟨w, he.symm⟩).elim

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem poissonMergedGoodWord_preimage {I : Type*} {k : ℕ} (w : Fin k → Option I) :
    poissonMergedGoodWord ⁻¹' {some w} =
      {poissonGoodWordTickCounts w} ×ˢ poissonGoodWordTagEvent w := by
  classical
  ext x
  obtain ⟨d, z⟩ := x
  simp only [Set.mem_preimage, Set.mem_singleton_iff, poissonMergedGoodWord]
  split_ifs with h
  · simp only [Option.some.injEq]
    exact ⟨fun he => he ▸ Classical.choose_spec h,
      fun he => poissonGoodWordMerged_unique (Classical.choose_spec h) he⟩
  · constructor
    · intro he
      cases he
    · exact fun he => (h ⟨w, he⟩).elim

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem measurable_poissonMergedGoodWord
    {I : Type*} [Countable I] [MeasurableSpace I] [MeasurableSingletonClass I] {k : ℕ} :
    @Measurable ((Fin k → ℕ) × (ℕ → I)) (Option (Fin k → Option I)) _ ⊤
      (poissonMergedGoodWord (k := k)) := by
  let : MeasurableSpace (Option (Fin k → Option I)) := ⊤
  have hs (w : Fin k → Option I) :
      MeasurableSet (poissonMergedGoodWord ⁻¹' ({some w} : Set (Option (Fin k → Option I)))) := by
    rw [poissonMergedGoodWord_preimage]
    exact (measurableSet_singleton _).prod
      (Measurable.of_eval (fun j : {j // (w j).isSome} => measurable_pi_apply
        (poissonGoodWordTickIndex w j)) (measurableSet_singleton _))
  apply measurable_to_countable'
  intro w
  cases w with
  | none =>
    rw [show poissonMergedGoodWord (k := k) ⁻¹' {none} =
          (⋃ w : Fin k → Option I, poissonMergedGoodWord ⁻¹' {some w})ᶜ by
      ext x
      cases hx : poissonMergedGoodWord (k := k) x <;> simp [hx]]
    exact (MeasurableSet.iUnion hs).compl
  | some w => exact hs w

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem poissonGoodWord_map_eq
    {I : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace I] [MeasurableSingletonClass I]
    {k : ℕ} (r : I → ℝ≥0) (dt : Fin k → ℝ≥0)
    (τ : Measure I) [IsProbabilityMeasure τ]
    (hr : 0 < ∑ i, r i) (hτ : ∀ i, τ.real {i} = (r i : ℝ) / (∑ j, (r j : ℝ))) :
    let : MeasurableSpace (Option (Fin k → Option I)) := ⊤
    (Measure.pi (fun j => Measure.pi (fun i => poissonMeasure (r i * dt j)))).map
        poissonIndependentGoodWord =
      ((Measure.pi (fun j => poissonMeasure ((∑ i, r i) * dt j))).prod
        (Measure.infinitePi (fun _ : ℕ => τ))).map poissonMergedGoodWord := by
  classical
  let J := Option (Fin k → Option I)
  let : MeasurableSpace J := ⊤
  let α := Measure.pi (fun j => Measure.pi (fun i => poissonMeasure (r i * dt j)))
  let β := (Measure.pi (fun j => poissonMeasure ((∑ i, r i) * dt j))).prod
    (Measure.infinitePi (fun _ : ℕ => τ))
  let μ : Measure J := α.map poissonIndependentGoodWord
  let ν : Measure J := β.map poissonMergedGoodWord
  have hm : Measurable (poissonIndependentGoodWord (I := I) (k := k)) := measurable_of_countable _
  have hn := measurable_poissonMergedGoodWord (I := I) (k := k)
  let _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hn.aemeasurable).mpr inferInstance
  change μ = ν
  have ho (w : Fin k → Option I) : μ {some w} = ν {some w} := by
    change (α.map poissonIndependentGoodWord) {some w} =
      (β.map poissonMergedGoodWord) {some w}
    rw [Measure.map_apply hm MeasurableSet.of_discrete,
      Measure.map_apply hn MeasurableSet.of_discrete,
      poissonIndependentGoodWord_preimage, poissonMergedGoodWord_preimage]
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
      (poissonGoodWord_independent_eq_merged w r dt τ hr hτ)
  apply Measure.ext_of_singleton
  intro a
  cases a with
  | some w => exact ho w
  | none =>
    have hμ : ∑ w : J, μ {w} = 1 := by rw [sum_measure_singleton, Finset.coe_univ, measure_univ]
    have hν : ∑ w : J, ν {w} = 1 := by rw [sum_measure_singleton, Finset.coe_univ, measure_univ]
    rw [Fintype.sum_option] at hμ hν
    have he : ∑ w : Fin k → Option I, μ {some w} =
        ∑ w : Fin k → Option I, ν {some w} := sum_congr rfl fun w _ => ho w
    rw [he] at hμ
    exact (ENNReal.add_left_inj (ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _)).mp
      (hμ.trans hν.symm)

end Rhone.Coalescent.ExchangeablePartition
