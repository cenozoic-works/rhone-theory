/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.JumpProcesses.UncappedGridLimit
public import Rhone.MarkovChain.PathConvergence.JointHorizonPath
public import Rhone.MarkovChain.JumpProcesses.UncappedHorizonConsistency

/-! # Joint finite-state path limits on countably many horizons -/

@[expose] public section

namespace Rhone.MarkovChain

open MeasureTheory Filter Topology
open External.RandomTrees.Skorokhod

local notation "Ω" => (ℕ → ℝ) × (ℕ → ℝ)

variable {H S : Type*} [Countable H] [MetricSpace S] [SecondCountableTopology S]
  [MeasurableSpace S] [BorelSpace S] (T : H → ℝ) (hT : ∀ h, 0 < T h)

theorem RateChain.measurable_uncappedJumpHoldPath_family {A : Type*}
    [Fintype A] [MeasurableSpace A] [DiscreteMeasurableSpace A] (R : RateChain A) (label : A → S) :
    @Measurable ((ℕ → A) × (ℕ → ℝ)) (∀ h, D (T h) S) _ (borel _)
      (fun p h => R.uncappedJumpHoldPath (hT h) label p) := by
  apply measurable_pi_of_mem_finiteMeshPaths T
  · intro h
    let : MeasurableSpace (D (T h) S) := borel _
    let : BorelSpace (D (T h) S) := ⟨rfl⟩
    exact R.measurable_uncappedJumpHoldPath (hT h) label
  · intro p h
    rw [RateChain.uncappedJumpHoldPath]
    exact finiteArrivalPath_mem_finiteMeshPaths (hT h) _ _

theorem measurable_integerGridPath_family {A : Type*} [MeasurableSpace A]
    (c : ℝ) (label : A → S) (hlabel : Measurable label) :
    @Measurable (ℕ → A) (∀ h, D (T h) S) _ (borel _)
      (fun w h => integerGridPath c (hT h) (label ∘ w)) := by
  apply measurable_pi_of_mem_finiteMeshPaths T
  · intro h
    let : MeasurableSpace (D (T h) S) := borel _
    let : BorelSpace (D (T h) S) := ⟨rfl⟩
    exact (measurable_integerGridPath c (hT h)).comp
      (Measurable.of_eval fun i : ℕ => hlabel.comp (measurable_pi_apply i))
  · exact fun w h => finiteArrivalPath_mem_finiteMeshPaths (hT h) _ _

private theorem measurable_uncappedScaledJumpClockPath_family {n : ℕ}
    (C : FinChain (Fin (n + 1))) (c : ℝ) (x : Fin (n + 1)) (label : Fin (n + 1) → S) :
    @Measurable Ω (∀ h, D (T h) S) _ (borel _)
      (fun w h => C.uncappedScaledJumpClockPath c (hT h) x label w) := by
  apply measurable_pi_of_mem_finiteMeshPaths T
  · intro h
    let : MeasurableSpace (D (T h) S) := borel _
    let : BorelSpace (D (T h) S) := ⟨rfl⟩
    exact C.measurable_uncappedScaledJumpClockPath c (hT h) x label
  · intro w h
    rw [FinChain.uncappedScaledJumpClockPath]
    exact finiteArrivalPath_mem_finiteMeshPaths (hT h) _ _

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem tendstoInDistribution_integerGridPath_family_uncapped
    {n : ℕ} {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {C : ι → FinChain (Fin (n + 1))} {c : ι → ℝ} {R : RateChain (Fin (n + 1))}
    (hc : ∀ᶠ m in l, 0 < c m) (hc0 : Tendsto c l (𝓝 0))
    (hG : Tendsto (fun m => fun i j => ((C m).P i j - if i = j then 1 else 0) / c m)
      l (𝓝 R.Q)) (x : Fin (n + 1)) (label : Fin (n + 1) → S) :
    let : MeasurableSpace (∀ h, D (T h) S) := borel _
    let : BorelSpace (∀ h, D (T h) S) := ⟨rfl⟩
    TendstoInDistribution (fun m w h => integerGridPath (c m) (hT h) (label ∘ w)) l
      (fun p h => R.uncappedJumpHoldPath (hT h) label p)
      (fun m => (C m).pathLaw x) (R.jumpHoldLaw x) := by
  let : MeasurableSpace (∀ h, D (T h) S) := borel _
  let : BorelSpace (∀ h, D (T h) S) := ⟨rfl⟩
  let F (m : ι) (w : ℕ → Fin (n + 1)) (h : H) := integerGridPath (c m) (hT h) (label ∘ w)
  let Z (p : (ℕ → Fin (n + 1)) × (ℕ → ℝ)) (h : H) := R.uncappedJumpHoldPath (hT h) label p
  let A (m : ι) (w : Ω) (h : H) := (C m).uncappedScaledJumpClockPath (c m) (hT h) x label w
  let B (w : Ω) (h : H) := R.uncappedJumpClockPath (hT h) x label w
  have hF (m : ι) : Measurable (F m) :=
    measurable_integerGridPath_family T hT (c m) label Measurable.of_discrete
  have hZ : Measurable Z := R.measurable_uncappedJumpHoldPath_family T hT label
  have hA (m : ι) : Measurable (A m) :=
    measurable_uncappedScaledJumpClockPath_family T hT (C m) (c m) x label
  let f (w : Ω) := (R.jumpChain.categoricalPath w.1 x, w.2)
  have hf : Measurable f :=
    ((measurable_cdfSkeleton _ _).comp measurable_fst).prodMk measurable_snd
  have hB : Measurable B := hZ.comp hf
  have hExit (y : Fin (n + 1)) :
      Tendsto (fun m => (1 - (C m).P y y) / c m) l (𝓝 (R.rate y)) := by
    have hy := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hG y) y
    simpa [RateChain.rate, ← neg_div, neg_sub] using hy.neg
  have hOff (y z : Fin (n + 1)) (hzy : z ≠ y) :
      Tendsto (fun m => (C m).P y z / c m) l (𝓝 (R.Q y z)) := by
    simpa only [ite_eq_right hzy.symm, sub_zero] using
      tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hG y) z
  have hAll : ∀ᵐ w ∂jumpClockMeasure, ∀ h, Tendsto (fun m => A m w h) l (𝓝 (B w h)) :=
    ae_all_iff.mpr fun h => ae_tendsto_uncappedJumpClockPath (hT h) hc hc0 hExit hOff x label
  have hCommon : TendstoInDistribution A l B (fun _ => jumpClockMeasure) jumpClockMeasure :=
    tendstoInDistribution_of_ae_tendsto (fun m => (hA m).aemeasurable) hB.aemeasurable
      (hAll.mono fun _ hw => tendsto_pi_nhds.mpr hw)
  have hLimitMap : jumpClockMeasure.map B = (R.jumpHoldLaw x).map Z := by
    change jumpClockMeasure.map (Z ∘ f) = _
    rw [← Measure.map_map hZ hf]
    rw [show jumpClockMeasure.map f = R.jumpHoldLaw x from R.map_jumpClockMeasure_jumpHoldLaw x]
  have hGridMap (m : ι) (hm : 0 < c m) :
      jumpClockMeasure.map (A m) = ((C m).pathLaw x).map (F m) := by
    have hEq : A m = F m ∘ (C m).commonClockGenerationPath x := funext fun w => funext fun h =>
      (C m).uncappedScaledJumpClockPath_eq_integerGridPath hm (hT h) x label w
    rw [hEq, ← Measure.map_map (hF m) ((C m).measurable_commonClockGenerationPath x),
      (C m).map_jumpClockMeasure_commonClockGenerationPath x]
  change TendstoInDistribution F l Z (fun m => (C m).pathLaw x) (R.jumpHoldLaw x)
  refine ⟨fun m => (hF m).aemeasurable, hZ.aemeasurable, ?_⟩
  have hLimit := hCommon.tendsto
  have hTarget :
      (⟨jumpClockMeasure.map B, inferInstance⟩ : ProbabilityMeasure (∀ h, D (T h) S)) =
      (⟨(R.jumpHoldLaw x).map Z, inferInstance⟩ : ProbabilityMeasure (∀ h, D (T h) S)) :=
    ProbabilityMeasure.toMeasure_injective hLimitMap
  rw [hTarget] at hLimit
  apply hLimit.congr'
  filter_upwards [hc] with m hm
  exact ProbabilityMeasure.toMeasure_injective (hGridMap m hm)

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem tendstoInDistribution_integerGridPath_positive_integer_horizons_uncapped
    {n : ℕ} {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {C : ι → FinChain (Fin (n + 1))} {c : ι → ℝ} {R : RateChain (Fin (n + 1))}
    (hc : ∀ᶠ m in l, 0 < c m) (hc0 : Tendsto c l (𝓝 0))
    (hG : Tendsto (fun m => fun i j => ((C m).P i j - if i = j then 1 else 0) / c m)
      l (𝓝 R.Q)) (x : Fin (n + 1)) (label : Fin (n + 1) → S) :
    let : MeasurableSpace (∀ k : ℕ, D ((k : ℝ) + 1) S) := borel _
    let : BorelSpace (∀ k : ℕ, D ((k : ℝ) + 1) S) := ⟨rfl⟩
    TendstoInDistribution
      (fun m w (k : ℕ) => integerGridPath (c m) (T := (k : ℝ) + 1) (by positivity) (label ∘ w)) l
      (fun p (k : ℕ) => R.uncappedJumpHoldPath (T := (k : ℝ) + 1) (by positivity) label p)
      (fun m => (C m).pathLaw x) (R.jumpHoldLaw x) :=
  tendstoInDistribution_integerGridPath_family_uncapped
    (fun k : ℕ => (k : ℝ) + 1) (fun _ => by positivity) hc hc0 hG x label

end Rhone.MarkovChain
