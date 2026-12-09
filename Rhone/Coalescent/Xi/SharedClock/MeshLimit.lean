/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Probability.Skorokhod.JointEval
public import Mathlib.MeasureTheory.Integral.Indicator
public import Rhone.Coalescent.Xi.SharedClock.GraphicalClocks

/-! # Passing dyadic mesh estimates to finite-dimensional path laws -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent.ExchangeablePartition

open Filter MeasureTheory Rhone.MarkovChain Set Topology
open scoped NNReal ENNReal

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem map_observations_eq_of_dyadic_mesh_bound
    {A B S : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [Finite S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (μ : Measure A) (ν : Measure B) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {T : ℝ} (hT : 0 ≤ T) (X : Set.Icc (0 : ℝ) T → A → S)
    (Y : Set.Icc (0 : ℝ) T → B → S)
    (hX : ∀ t, Measurable (X t)) (hY : ∀ t, Measurable (Y t))
    (hXr : ∀ t, ∀ᵐ a ∂μ, ∀ᶠ j in atTop, X (dyadicGridTime hT j (dyadicTimeIndex j t)) a = X t a)
    (hYr : ∀ t, ∀ᵐ b ∂ν, ∀ᶠ j in atTop, Y (dyadicGridTime hT j (dyadicTimeIndex j t)) b = Y t b)
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (hb : ∀ j, ∀ K : Set (Fin (⌈T * (2 : ℝ) ^ j⌉₊ + 1) → S),
      |(μ.map (fun a i => X (dyadicGridTime hT j i) a)).real K -
        (ν.map (fun b i => Y (dyadicGridTime hT j i) b)).real K| ≤ ε j)
    {k : ℕ} (t : Fin k → Set.Icc (0 : ℝ) T) :
    μ.map (fun a i => X (t i) a) = ν.map (fun b i => Y (t i) b) := by
  let P (a : A) (i : Fin k) := X (t i) a
  let Q (b : B) (i : Fin k) := Y (t i) b
  let Xg (j : ℕ) (a : A) (i : Fin (⌈T * (2 : ℝ) ^ j⌉₊ + 1)) := X (dyadicGridTime hT j i) a
  let Yg (j : ℕ) (b : B) (i : Fin (⌈T * (2 : ℝ) ^ j⌉₊ + 1)) := Y (dyadicGridTime hT j i) b
  let f (j : ℕ) (v : Fin (⌈T * (2 : ℝ) ^ j⌉₊ + 1) → S) (i : Fin k) :=
    v (dyadicTimeIndex j (t i))
  have hP : Measurable P := Measurable.of_eval (fun i => hX (t i))
  have hQ : Measurable Q := Measurable.of_eval (fun i => hY (t i))
  have hXm (j : ℕ) : Measurable (Xg j) := Measurable.of_eval fun i => hX (dyadicGridTime hT j i)
  have hYm (j : ℕ) : Measurable (Yg j) := Measurable.of_eval fun i => hY (dyadicGridTime hT j i)
  have hf (j : ℕ) : Measurable (f j) := Measurable.of_eval fun i => measurable_pi_apply _
  have hXa : ∀ᵐ a ∂μ, ∀ᶠ j in atTop, f j (Xg j a) = P a := by
    have h : ∀ᵐ a ∂μ, ∀ i : Fin k, ∀ᶠ j in atTop, f j (Xg j a) i = P a i :=
      ae_all_iff.mpr (fun i => hXr (t i))
    exact h.mono fun _ h => (eventually_all.mpr h).mono fun _ he => funext he
  have hYa : ∀ᵐ b ∂ν, ∀ᶠ j in atTop, f j (Yg j b) = Q b := by
    have h : ∀ᵐ b ∂ν, ∀ i : Fin k, ∀ᶠ j in atTop, f j (Yg j b) i = Q b i :=
      ae_all_iff.mpr (fun i => hYr (t i))
    exact h.mono fun _ h => (eventually_all.mpr h).mono fun _ he => funext he
  apply Measure.ext_of_singleton
  intro q
  let A0 := P ⁻¹' {q}
  let B0 := Q ⁻¹' {q}
  let Ag (j : ℕ) := (f j ∘ Xg j) ⁻¹' {q}
  let Bg (j : ℕ) := (f j ∘ Yg j) ⁻¹' {q}
  have hAg : Tendsto (fun j => μ (Ag j)) atTop (𝓝 (μ A0)) :=
    tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop
      (hP (measurableSet_singleton q))
      (fun j => (hf j).comp (hXm j) (measurableSet_singleton q))
      (hXa.mono fun _ h => h.mono fun _ h => by simp [Ag, A0, h])
  have hBg : Tendsto (fun j => ν (Bg j)) atTop (𝓝 (ν B0)) :=
    tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop
      (hQ (measurableSet_singleton q))
      (fun j => (hf j).comp (hYm j) (measurableSet_singleton q))
      (hYa.mono fun _ h => h.mono fun _ h => by simp [Bg, B0, h])
  have hdiff : Tendsto (fun j => |(μ (Ag j)).toReal - (ν (Bg j)).toReal|) atTop
      (𝓝 |(μ A0).toReal - (ν B0).toReal|) :=
    ((ENNReal.tendsto_toReal (measure_ne_top μ A0)).comp hAg |>.sub
      ((ENNReal.tendsto_toReal (measure_ne_top ν B0)).comp hBg)).abs
  have hdiff' : Tendsto (fun j => |(μ (Ag j)).toReal - (ν (Bg j)).toReal|) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hε
    exact Eventually.of_forall fun j => by
      have h := hb j (f j ⁻¹' {q})
      rw [measureReal_def, measureReal_def,
        Measure.map_apply (hXm j) (hf j (measurableSet_singleton q)),
        Measure.map_apply (hYm j) (hf j (measurableSet_singleton q))] at h
      exact h
  have hz := tendsto_nhds_unique hdiff hdiff'
  rw [Measure.map_apply hP (measurableSet_singleton q),
    Measure.map_apply hQ (measurableSet_singleton q)]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    (sub_eq_zero.mp (abs_eq_zero.mp hz))

end Rhone.Coalescent.ExchangeablePartition
