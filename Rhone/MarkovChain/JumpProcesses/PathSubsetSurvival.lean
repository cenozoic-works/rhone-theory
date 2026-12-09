/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.JumpProcesses.FiniteSubsetSurvival
public import Rhone.MarkovChain.JumpProcesses.FiniteRatePathLaw
public import Rhone.Probability.Skorokhod.DyadicStoppingTime
public import Mathlib.Data.Finset.Sort

/-! # A compact path stays in a subset with exponentially bounded probability -/

@[expose] public section

namespace Rhone.MarkovChain.RateChain

open MeasureTheory Filter External.RandomTrees.Skorokhod Finset Topology
open scoped ENNReal NNReal

variable {S : Type*} [Fintype S] [DecidableEq S] [MetricSpace S]
  [MeasurableSpace S] [DiscreteMeasurableSpace S] {T : ℝ}
  [MeasurableSpace (D T S)] [BorelSpace (D T S)]

private theorem pathProbabilityMeasure_real_fdd_subset (R : RateChain S) (C : Finset S)
    {a : S} (hT : 0 < T) {k : ℕ} (t : Fin k → Set.Icc (0 : ℝ) T) (ht : Monotone t) :
    (R.pathProbabilityMeasure a hT : Measure (D T S)).real {p | ∀ i, p (t i) ∈ C} =
      ∑ y with ∀ i, y i ∈ C, R.fddMass a (fun i => (t i : ℝ)) y := by
  classical
  let M : Measure (D T S) := R.pathProbabilityMeasure a hT
  let F (p : D T S) (i : Fin k) : S := p (t i)
  let K := (univ : Finset (Fin k → S)).filter (fun y => ∀ i, y i ∈ C)
  have hF : Measurable F := measurable_pi_iff.2 fun i => measurable_skorokhod_eval_finite (t i)
  have hk : {p : D T S | ∀ i, p (t i) ∈ C} = F ⁻¹' (K : Set (Fin k → S)) := by
    ext p
    simp [K, F]
  have hf (y : Fin k → S) : F ⁻¹' {y} = {p | ∀ i, p (t i) = y i} := by
    ext p
    exact ⟨fun h i => congrFun h i, fun h => funext h⟩
  rw [hk]
  change M.real _ = ∑ y ∈ K, _
  rw [← sum_measureReal_preimage_singleton K (fun y _ => hF (measurableSet_singleton y))]
  exact sum_congr rfl fun y _ => by
    rw [hf]
    exact R.pathProbabilityMeasure_real_cylinder a hT t ht y

theorem exp_neg_mul_le_path_grid_subset (R : RateChain S) (C : Finset S)
    (hT : 0 < T) {δ : ℝ} (hδ₀ : 0 ≤ δ)
    (hδ : ∀ a ∈ C, ∑ b ∈ univ \ C, R.Q a b ≤ δ)
    {a : S} (ha : a ∈ C) (K : Finset (Set.Icc (0 : ℝ) T)) :
    ENNReal.ofReal (Real.exp (-δ * T)) ≤
      (R.pathProbabilityMeasure a hT : Measure (D T S)) {p | ∀ t ∈ K, p t ∈ C} := by
  let t := K.orderEmbOfFin (rfl : K.card = K.card)
  have he : {p : D T S | ∀ u ∈ K, p u ∈ C} = {p | ∀ i, p (t i) ∈ C} := by
    ext p
    constructor
    · intro h i
      exact h _ (K.orderEmbOfFin_mem rfl i)
    · intro h u hu
      have hu' : u ∈ Set.range t := by
        rw [Finset.range_orderEmbOfFin]
        exact hu
      obtain ⟨i, rfl⟩ := hu'
      exact h i
  let M : Measure (D T S) := R.pathProbabilityMeasure a hT
  change ENNReal.ofReal _ ≤ M _
  have h := R.exp_neg_mul_le_sum_fddMass_subset C hδ₀ hδ ha hT.le (fun i => (t i : ℝ))
    (fun _ _ hij => t.monotone hij) (fun i => (t i).property.1) (fun i => (t i).property.2)
  rw [he]
  calc
    _ ≤ ENNReal.ofReal (M.real {p | ∀ i, p (t i) ∈ C}) := by
      apply ENNReal.ofReal_le_ofReal
      rw [pathProbabilityMeasure_real_fdd_subset R C hT t t.monotone]
      exact h
    _ = _ := ENNReal.ofReal_toReal (measure_ne_top _ _)

theorem path_staysIn_measurable_and_bound (R : RateChain S) (C : Finset S)
    (hT : 0 < T) {δ : ℝ} (hδ₀ : 0 ≤ δ)
    (hδ : ∀ a ∈ C, ∑ b ∈ univ \ C, R.Q a b ≤ δ) {a : S} (ha : a ∈ C) :
    MeasurableSet {p : D T S | ∀ t, p t ∈ C} ∧
      ENNReal.ofReal (Real.exp (-δ * T)) ≤
        (R.pathProbabilityMeasure a hT : Measure (D T S)) {p | ∀ t, p t ∈ C} := by
  classical
  let M : Measure (D T S) := R.pathProbabilityMeasure a hT
  let cap (v : ℝ≥0) : Set.Icc (0 : ℝ) T :=
    ⟨min (v : ℝ) T, le_min v.property hT.le, min_le_right _ _⟩
  let toNN (t : Set.Icc (0 : ℝ) T) : ℝ≥0 := ⟨t, t.property.1⟩
  let d (n : ℕ) (t : Set.Icc (0 : ℝ) T) := cap (dyadicCeilTime n (toNN t))
  have hd (n : ℕ) (t : Set.Icc (0 : ℝ) T) : t ≤ d n t := by
    change (t : ℝ) ≤ min ((dyadicCeilTime n (toNN t) : ℝ≥0) : ℝ) T
    exact le_min (NNReal.coe_le_coe.mpr (le_dyadicCeilTime n (toNN t))) t.property.2
  have hlim (t : Set.Icc (0 : ℝ) T) : Tendsto (fun n => d n t) atTop (𝓝 t) := by
    apply tendsto_subtype_rng.2
    change Tendsto (fun n => min ((dyadicCeilTime n (toNN t) : ℝ≥0) : ℝ) T) atTop (𝓝 (t : ℝ))
    have hc := NNReal.continuous_coe.continuousAt.tendsto.comp (tendsto_dyadicCeilTime (toNN t))
    have hc' := hc.min (tendsto_const_nhds (x := T))
    change Tendsto (fun n => min ((dyadicCeilTime n (toNN t) : ℝ≥0) : ℝ) T)
      atTop (𝓝 (min (t : ℝ) T)) at hc'
    rwa [min_eq_left t.property.2] at hc'
  have hf (n : ℕ) : ∃ V : Finset ℝ≥0, ∀ t, dyadicCeilTime n (toNN t) ∈ V :=
    exists_finset_dyadicCeilTime_of_le (b := ⟨T, hT.le⟩) (fun t => t.property.2) n
  choose V hV using hf
  let K (n : ℕ) : Finset (Set.Icc (0 : ℝ) T) := (V n).image cap
  have hK (n : ℕ) (t : Set.Icc (0 : ℝ) T) : d n t ∈ K n := mem_image_of_mem _ (hV n t)
  let E (n : ℕ) := {p : D T S | ∀ t ∈ K n, p t ∈ C}
  have hE (n : ℕ) : MeasurableSet (E n) := by
    have hh (t : Set.Icc (0 : ℝ) T) : MeasurableSet {p : D T S | p t ∈ C} :=
      (measurable_skorokhod_eval_finite t) C.finite_toSet.measurableSet
    convert MeasurableSet.biInter (K n).finite_toSet.countable (fun t _ => hh t) using 1
    ext p
    simp [E]
  have he : {p : D T S | ∀ t, p t ∈ C} = ⋂ n, E n := by
    ext p
    constructor
    · intro hp
      exact Set.mem_iInter.2 fun n t _ => hp t
    · intro hp t
      have hr := (continuousWithinAt_Ioi_iff_Ici.mp ((isCadlag p).isRightContinuous t)).tendsto
      have hh := hr.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hlim t, Eventually.of_forall fun n => hd n t⟩)
      have hm : ∀ᶠ n in atTop, p (d n t) ∈ (C : Set S) :=
        Eventually.of_forall fun n => (Set.mem_iInter.mp hp n) _ (hK n t)
      exact C.finite_toSet.isClosed.mem_of_tendsto hh hm
  refine ⟨he.symm ▸ MeasurableSet.iInter hE, ?_⟩
  change ENNReal.ofReal _ ≤ M _
  rw [he, measure_iInter_eq_iInf_measure_iInter_le (fun n => (hE n).nullMeasurableSet)
    ⟨0, measure_ne_top _ _⟩]
  refine le_iInf fun n => ?_
  let H := (Finset.range (n + 1)).biUnion K
  have hH : (⋂ j ≤ n, E j) = {p : D T S | ∀ t ∈ H, p t ∈ C} := by
    ext p
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, H, mem_biUnion, mem_range, Nat.lt_succ_iff]
    exact ⟨fun h t ht => by obtain ⟨j, hle, hj⟩ := ht; exact h j hle t hj,
      fun h j hle t ht => h t ⟨j, hle, ht⟩⟩
  rw [hH]
  exact R.exp_neg_mul_le_path_grid_subset C hT hδ₀ hδ ha H

end Rhone.MarkovChain.RateChain
