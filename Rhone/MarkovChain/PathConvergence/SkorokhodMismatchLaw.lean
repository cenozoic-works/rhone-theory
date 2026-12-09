/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.JumpProcesses.FiniteRatePathLaw

/-! # Two-time disagreement of finite-state paths -/

@[expose] public section

namespace Rhone.MarkovChain

open Filter Finset MeasureTheory Topology External.RandomTrees.Skorokhod

variable {T : ℝ} {S : Type*} [Fintype S] [DecidableEq S] [MetricSpace S]
  [MeasurableSpace S] [DiscreteMeasurableSpace S]
  [MeasurableSpace (D T S)] [BorelSpace (D T S)]

def pathMismatch (a b : Set.Icc (0 : ℝ) T) : Set (D T S) :=
  {f | f a ≠ f b}

omit [Fintype S] [DecidableEq S] in
theorem measurableSet_pathMismatch [Finite S] (a b : Set.Icc (0 : ℝ) T) :
    MeasurableSet (pathMismatch (S := S) a b) :=
  (measurableSet_eq_fun (measurable_skorokhod_eval_finite a)
    (measurable_skorokhod_eval_finite b)).compl

theorem measureReal_pathMismatch (μ : Measure (D T S)) [IsFiniteMeasure μ]
    (a b : Set.Icc (0 : ℝ) T) :
    μ.real (pathMismatch (S := S) a b) =
      ∑ z ∈ univ.filter (fun z : Fin 2 → S => z 0 ≠ z 1),
        μ.real {f | ∀ i, f (![a, b] i) = z i} := by
  let E (f : D T S) (i : Fin 2) := f (![a, b] i)
  have hE : Measurable E := measurable_pi_iff.2 fun i => measurable_skorokhod_eval_finite _
  let B := univ.filter (fun z : Fin 2 → S => z 0 ≠ z 1)
  have hB : E ⁻¹' (B : Set (Fin 2 → S)) = pathMismatch a b := by
    ext f
    simp [pathMismatch, E, B]
  rw [← hB, ← map_measureReal_apply hE B.finite_toSet.measurableSet,
    ← sum_measureReal_singleton B]
  apply sum_congr rfl
  intro z _
  rw [map_measureReal_apply hE (measurableSet_singleton z)]
  congr 1
  ext f
  simp [E, funext_iff]

omit [Fintype S] [DecidableEq S] in
theorem tendsto_measureReal_pathMismatch {ι : Type*} {L : Filter ι}
    [Finite S]
    (μ : ι → ProbabilityMeasure (D T S)) (ν : ProbabilityMeasure (D T S))
    (a b : Set.Icc (0 : ℝ) T)
    (h : ∀ z : Fin 2 → S, Tendsto
      (fun j => (μ j).toMeasure.real {f | ∀ i, f (![a, b] i) = z i}) L
      (𝓝 (ν.toMeasure.real {f | ∀ i, f (![a, b] i) = z i}))) :
    Tendsto (fun j => (μ j).toMeasure.real (pathMismatch a b)) L
      (𝓝 (ν.toMeasure.real (pathMismatch a b))) := by
  classical
  let := Fintype.ofFinite S
  simp only [measureReal_pathMismatch]
  exact tendsto_finsetSum _ fun z _ => h z

namespace RateChain

theorem tendsto_pathProbabilityMeasure_real_pathMismatch_zero
    (R : RateChain S) (x : S) (hT : 0 < T) {ι : Type*} {L : Filter ι}
    {a b : ι → Set.Icc (0 : ℝ) T} {t : ℝ}
    (ha : Tendsto (fun j => (a j : ℝ)) L (𝓝 t))
    (hb : Tendsto (fun j => (b j : ℝ)) L (𝓝 t))
    (hab : ∀ᶠ j in L, a j ≤ b j) :
    Tendsto (fun j => (R.pathProbabilityMeasure x hT).toMeasure.real
      (pathMismatch (a j) (b j))) L (𝓝 0) := by
  let B := univ.filter (fun z : Fin 2 → S => z 0 ≠ z 1)
  have hz (z : Fin 2 → S) (hzB : z ∈ B) :
      Tendsto (fun j => R.semigroup (a j : ℝ) x (z 0) *
        R.semigroup ((b j : ℝ) - a j) (z 0) (z 1)) L (𝓝 0) := by
    have hne : z 0 ≠ z 1 := (mem_filter.mp hzB).2
    have hgap : Tendsto (fun j => (b j : ℝ) - a j) L (𝓝 0) := by
      simpa using hb.sub ha
    have h₀ := (R.hasDerivAt_semigroup t x (z 0)).continuousAt.tendsto.comp ha
    have h₁ := (R.hasDerivAt_semigroup 0 (z 0) (z 1)).continuousAt.tendsto.comp hgap
    simpa only [Function.comp_def, semigroup_zero, Matrix.one_apply_ne hne, mul_zero]
      using h₀.mul h₁
  have hsum := tendsto_finsetSum B hz
  simp only [sum_const_zero] at hsum
  apply hsum.congr'
  filter_upwards [hab] with j hj
  rw [measureReal_pathMismatch]
  apply sum_congr rfl
  intro z _
  rw [R.pathProbabilityMeasure_real_cylinder x hT ![a j, b j]
    (Fin.monotone_iff_le_succ.2 fun i => Fin.fin_one_eq_zero i ▸ hj) z]
  simp [fddMass, Fin.prod_univ_two]

end RateChain

end Rhone.MarkovChain
