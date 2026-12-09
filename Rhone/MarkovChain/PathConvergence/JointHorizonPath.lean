/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.JumpProcesses.GridJumpLaw

/-! # Joint laws on compact Skorokhod horizons -/

@[expose] public section

namespace Rhone.MarkovChain

open Filter Topology TopologicalSpace MeasureTheory
open External.RandomTrees.Skorokhod

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
def finiteMeshPaths (T : ℝ) (S : Type*) [TopologicalSpace S] : Set (D T S) :=
  ⋃ n : ℕ, Set.range (fun p : StrictTimeMesh n T × (Fin (n + 2) → S) => timeMeshPath p.1 p.2)

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem isSeparable_finiteMeshPaths {S : Type*} [MetricSpace S] [SecondCountableTopology S]
    (T : ℝ) : IsSeparable (finiteMeshPaths T S) :=
  IsSeparable.iUnion fun _ => isSeparable_range continuous_timeMeshPath

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem finiteArrivalPath_mem_finiteMeshPaths {T : ℝ} {S : Type*} [TopologicalSpace S]
    {k : ℕ} (hT : 0 < T) (a : Fin k → WithTop ℝ) (z : Fin (k + 1) → S) :
    finiteArrivalPath hT a z ∈ finiteMeshPaths T S := by
  classical
  unfold finiteArrivalPath
  split
  · rename_i h
    exact Set.mem_iUnion.mpr ⟨h.choose.val,
      ⟨⟨arrivalTimeMesh (arrivalPrefixTimes T a h.choose) hT h.choose_spec.2.1 h.choose_spec.2.2,
        arrivalPrefixMarks T a z h.choose⟩, rfl⟩⟩
  · let m : StrictTimeMesh 0 T :=
      arrivalTimeMesh (fun i : Fin 0 => i.elim0) hT (fun i => i.elim0) (fun i => i.elim0)
    refine Set.mem_iUnion.mpr ⟨0, ⟨⟨m, fun _ => z 0⟩, ?_⟩⟩
    exact External.RandomTrees.Skorokhod.ext fun _ => rfl

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem measurable_pi_of_mem_finiteMeshPaths {H Ω S : Type*} [Countable H] [MeasurableSpace Ω]
    [MetricSpace S] [SecondCountableTopology S] (T : H → ℝ)
    {f : Ω → ∀ h, D (T h) S}
    (hm : ∀ h, @Measurable Ω (D (T h) S) _ (borel _) (fun ω => f ω h))
    (hf : ∀ ω h, f ω h ∈ finiteMeshPaths (T h) S) :
    @Measurable Ω (∀ h, D (T h) S) _ (borel _) f := by
  let : ∀ h, MeasurableSpace (D (T h) S) := fun _ => borel _
  let : ∀ h, BorelSpace (D (T h) S) := fun _ => ⟨rfl⟩
  let P (h : H) := ↥(finiteMeshPaths (T h) S)
  let : ∀ h, SeparableSpace (P h) := fun h => (isSeparable_finiteMeshPaths (T h)).separableSpace
  let : ∀ h, SecondCountableTopology (P h) := fun _ => UniformSpace.secondCountable_of_separable _
  let : MeasurableSpace (∀ h, D (T h) S) := borel _
  let : BorelSpace (∀ h, D (T h) S) := ⟨rfl⟩
  let F (ω : Ω) (h : H) : P h := ⟨f ω h, hf ω h⟩
  have hF : Measurable F := Measurable.of_eval fun h => (hm h).subtype_mk
  have hi : Continuous (fun p : ∀ h, P h => fun h => (p h).val) :=
    continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)
  exact hi.measurable.comp hF

private theorem measurable_finiteArrivalPath_family {H Ω S : Type*} [Countable H]
    [MeasurableSpace Ω] [MetricSpace S] [SecondCountableTopology S] [MeasurableSpace S]
    [BorelSpace S] (T : H → ℝ) (hT : ∀ h, 0 < T h) {k : H → ℕ}
    {a : (h : H) → Ω → Fin (k h) → WithTop ℝ}
    {z : (h : H) → Ω → Fin (k h + 1) → S}
    (ha : ∀ h, Measurable (a h)) (hz : ∀ h, Measurable (z h)) :
    @Measurable Ω (∀ h, D (T h) S) _ (borel _)
      (fun ω h => finiteArrivalPath (hT h) (a h ω) (z h ω)) := by
  apply measurable_pi_of_mem_finiteMeshPaths T
  · intro h
    let : MeasurableSpace (D (T h) S) := borel _
    let : BorelSpace (D (T h) S) := ⟨rfl⟩
    exact (measurable_finiteArrivalPath (hT h)).comp ((ha h).prodMk (hz h))
  · exact fun ω h => finiteArrivalPath_mem_finiteMeshPaths (hT h) (a h ω) (z h ω)

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem tendstoInDistribution_finiteJumpClockPath_family {H : Type*} [Countable H] {n k : ℕ}
    {ι S : Type*} {l : Filter ι} [l.IsCountablyGenerated] [MetricSpace S]
    [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    (T : H → ℝ) (hT : ∀ h, 0 < T h) {C : ι → FinChain (Fin (n + 1))}
    {c : ι → ℝ} {R : RateChain (Fin (n + 1))} (hc : ∀ᶠ m in l, 0 < c m)
    (hc0 : Tendsto c l (𝓝 0))
    (hG : Tendsto (fun m => fun i j => ((C m).P i j - if i = j then 1 else 0) / c m)
      l (𝓝 R.Q)) (x : Fin (n + 1)) (label : Fin (n + 1) → S) :
    let : MeasurableSpace (∀ h, D (T h) S) := borel _
    let : BorelSpace (∀ h, D (T h) S) := ⟨rfl⟩
    TendstoInDistribution (fun m w h => (C m).finiteJumpClockPath (k := k) (c m) (hT h) x label w)
      l (fun w h => R.finiteJumpClockPath (k := k) (hT h) x label w)
      (fun _ => jumpClockMeasure) jumpClockMeasure := by
  let : MeasurableSpace (∀ h, D (T h) S) := borel _
  let : BorelSpace (∀ h, D (T h) S) := ⟨rfl⟩
  have hlabel : Measurable label := Measurable.of_discrete
  have hmark (D' : FinChain (Fin (n + 1))) : Measurable
      (fun w : (ℕ → ℝ) × (ℕ → ℝ) => fun i : Fin (k + 1) =>
        label (D'.categoricalPath w.1 x i.val)) :=
    Measurable.of_eval fun i => hlabel.comp ((measurable_pi_apply i.val).comp
      ((measurable_cdfSkeleton _ _).comp measurable_fst))
  have hA (m : ι) :
      Measurable (fun w h => (C m).finiteJumpClockPath (k := k) (c m) (hT h) x label w) :=
    measurable_finiteArrivalPath_family T hT
      (fun _ => Measurable.of_eval fun i : Fin k =>
        measurable_clockArrival _ ((C m).measurable_scaledJumpHold (c m) x) (i.val + 1))
      (fun _ => hmark (C m).discreteGenerator.jumpChain)
  have hB : Measurable (fun w h => R.finiteJumpClockPath (k := k) (hT h) x label w) :=
    measurable_finiteArrivalPath_family T hT
      (fun _ => Measurable.of_eval fun i : Fin k =>
        measurable_clockArrival _ (R.measurable_jumpHold x) (i.val + 1))
      (fun _ => hmark R.jumpChain)
  refine tendstoInDistribution_of_ae_tendsto (fun m => (hA m).aemeasurable) hB.aemeasurable ?_
  have hExit (y : Fin (n + 1)) :
      Tendsto (fun m => (1 - (C m).P y y) / c m) l (𝓝 (R.rate y)) := by
    have h := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hG y) y
    simpa [RateChain.rate, ← neg_div, neg_sub] using h.neg
  have hOff (y z : Fin (n + 1)) (hzy : z ≠ y) :
      Tendsto (fun m => (C m).P y z / c m) l (𝓝 (R.Q y z)) := by
    simpa only [ite_eq_right hzy.symm, sub_zero] using
      tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hG y) z
  have hHit : ∀ᵐ w ∂jumpClockMeasure, ∀ h j,
      clockArrival (R.jumpHold w.1 w.2 x) j ≠ (T h : WithTop ℝ) :=
    ae_all_iff.mpr fun h => R.ae_jumpClockMeasure_arrival_ne x (hT h)
  filter_upwards [ae_jumpClockMeasure_inputs (fun y => cumulativeMass (R.jumpChain.P y)), hHit]
    with w ⟨hu, he⟩ hh
  obtain ⟨htime, hmarks⟩ := tendsto_jumpClock_arrivals hc hc0 hExit hOff w.1 w.2 hu he x
  have hpos (j : ℕ) : 0 < R.jumpHold w.1 w.2 x j :=
    exponentialHold_pos (R.rate_nonneg _) (he j)
  apply tendsto_pi_nhds.mpr
  intro h
  refine tendsto_finiteArrivalPath (hT h)
    (fun i j hij => clockArrival_mono (fun j => (hpos j).le) (Nat.succ_le_succ hij))
    (fun i => clockArrival_succ_pos hpos i.val)
    (fun i j hij hj => clockArrival_strict_before_top hpos (Nat.succ_lt_succ hij) hj)
    (fun i => hh h (i.val + 1)) (fun i => htime (i.val + 1)) tendsto_const_nhds ?_
  intro i hi
  refine tendsto_const_nhds.congr' ?_
  exact (hmarks (i.val + 1) (ne_of_lt (hi.trans_le le_top))).mono fun m hm =>
    congrArg label (hm _ le_rfl).symm

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
theorem tendstoInDistribution_integerGridPath_family_of_strict_labels
    {H : Type*} [Countable H] {n : ℕ} {ι S : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    [MetricSpace S] [PartialOrder S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    (T : H → ℝ) (hT : ∀ h, 0 < T h) {C : ι → FinChain (Fin (n + 1))} {c : ι → ℝ}
    {R : RateChain (Fin (n + 1))} (hc : ∀ᶠ m in l, 0 < c m) (hc0 : Tendsto c l (𝓝 0))
    (hG : Tendsto (fun m => fun i j => ((C m).P i j - if i = j then 1 else 0) / c m)
      l (𝓝 R.Q))
    (x : Fin (n + 1)) (label : Fin (n + 1) → S)
    (hQ : ∀ᶠ m in l, ∀ i j, i ≠ j → (C m).P i j ≠ 0 → label i < label j) :
    let : MeasurableSpace (∀ h, D (T h) S) := borel _
    let : BorelSpace (∀ h, D (T h) S) := ⟨rfl⟩
    TendstoInDistribution (fun m w h => integerGridPath (c m) (hT h) (fun i => label (w i))) l
      (fun p h => R.finiteJumpHoldPath (k := n) (hT h) label p)
      (fun m => (C m).pathLaw x) (R.jumpHoldLaw x) := by
  let : MeasurableSpace (∀ h, D (T h) S) := borel _
  let : BorelSpace (∀ h, D (T h) S) := ⟨rfl⟩
  let F (m : ι) (w : ℕ → Fin (n + 1)) (h : H) :=
    integerGridPath (c m) (hT h) (fun i => label (w i))
  let Z (p : (ℕ → Fin (n + 1)) × (ℕ → ℝ)) (h : H) :=
    R.finiteJumpHoldPath (k := n) (hT h) label p
  have hlabel : Measurable label := Measurable.of_discrete
  have hF (m : ι) : Measurable (F m) := by
    apply measurable_pi_of_mem_finiteMeshPaths T
    · intro h
      let : MeasurableSpace (D (T h) S) := borel _
      let : BorelSpace (D (T h) S) := ⟨rfl⟩
      exact (measurable_integerGridPath (c m) (hT h)).comp
        (Measurable.of_eval fun i : ℕ => hlabel.comp (measurable_pi_apply i))
    · intro w h
      exact finiteArrivalPath_mem_finiteMeshPaths (hT h) _ _
  have hZ : Measurable Z := by
    apply measurable_pi_of_mem_finiteMeshPaths T
    · intro h
      let : MeasurableSpace (D (T h) S) := borel _
      let : BorelSpace (D (T h) S) := ⟨rfl⟩
      exact R.measurable_finiteJumpHoldPath (hT h) label
    · intro p h
      exact finiteArrivalPath_mem_finiteMeshPaths (hT h) _ _
  have hcpl := tendstoInDistribution_finiteJumpClockPath_family (k := n) T hT hc hc0 hG x label
  refine (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun m => (hF m).aemeasurable) hZ.aemeasurable).mpr fun φ => ?_
  have hlim := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    hcpl.forall_aemeasurable hcpl.aemeasurable_limit).mp hcpl φ
  have hMapZ : jumpClockMeasure.map (fun w h => R.finiteJumpClockPath (k := n) (hT h) x label w) =
      (R.jumpHoldLaw x).map Z := by
    let f (w : (ℕ → ℝ) × (ℕ → ℝ)) := (R.jumpChain.categoricalPath w.1 x, w.2)
    have hf : Measurable f :=
      ((measurable_cdfSkeleton _ _).comp measurable_fst).prodMk measurable_snd
    change jumpClockMeasure.map (Z ∘ f) = _
    rw [← Measure.map_map hZ hf]
    rw [show jumpClockMeasure.map f = R.jumpHoldLaw x from R.map_jumpClockMeasure_jumpHoldLaw x]
  have hpres :
      (∫ w, φ (fun h => R.finiteJumpClockPath (k := n) (hT h) x label w) ∂jumpClockMeasure) =
        ∫ w, φ (Z w) ∂R.jumpHoldLaw x := by
    rw [← integral_map hcpl.aemeasurable_limit φ.continuous.aestronglyMeasurable,
      hMapZ, integral_map hZ.aemeasurable φ.continuous.aestronglyMeasurable]
  rw [hpres] at hlim
  apply hlim.congr'
  filter_upwards [hc, hQ] with m hcm hqm
  have hEq : (fun w h => (C m).finiteJumpClockPath (k := n) (c m) (hT h) x label w)
      =ᵐ[jumpClockMeasure] F m ∘ (C m).commonClockGenerationPath x := by
    have hall := ae_all_iff.mpr fun h =>
      (C m).ae_finiteJumpClockPath_eq_integerGridPath hcm (hT h) x label hqm
    exact hall.mono fun _ hw => funext hw
  have hMapF : jumpClockMeasure.map (fun w h => (C m).finiteJumpClockPath (k := n) (c m) (hT h)
      x label w) = ((C m).pathLaw x).map (F m) := by
    rw [Measure.map_congr hEq,
      ← Measure.map_map (hF m) ((C m).measurable_commonClockGenerationPath x),
      (C m).map_jumpClockMeasure_commonClockGenerationPath x]
  rw [← integral_map (hcpl.forall_aemeasurable m) φ.continuous.aestronglyMeasurable,
    hMapF, integral_map (hF m).aemeasurable φ.continuous.aestronglyMeasurable]

end Rhone.MarkovChain
