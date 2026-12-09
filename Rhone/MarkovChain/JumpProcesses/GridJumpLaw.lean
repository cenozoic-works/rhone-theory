/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.JumpProcesses.CoarseningJumpBound
public import Rhone.MarkovChain.JumpProcesses.DiscreteClockPathLaw
public import Rhone.MarkovChain.PathConvergence.IntegerGridPath
public import Rhone.MarkovChain.JumpProcesses.FiniteJumpHoldPath

/-! # Scaled paths of finite monotone chains -/

@[expose] public section

namespace Rhone.MarkovChain

open MeasureTheory Filter Topology
open External.RandomTrees.Skorokhod

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
theorem FinChain.ae_tickRank_le_of_strict_jump_labels {n : ℕ} {A : Type*} [PartialOrder A]
    (C : FinChain (Fin (n + 1))) (x : Fin (n + 1)) (label : Fin (n + 1) → A)
    (hQ : ∀ i j, i ≠ j → C.P i j ≠ 0 → label i < label j) :
    ∀ᵐ w ∂jumpClockMeasure, ∀ t, tickRank (C.jumpTickHold w.1 w.2 x) t ≤ n := by
  filter_upwards [C.discreteGenerator.jumpChain.ae_jumpClockMeasure_categoricalPath_step_pos x]
    with w hw t
  let s := C.discreteGenerator.jumpChain.categoricalPath w.1 x
  let d := C.jumpTickHold w.1 w.2 x
  have hr (i j) (hij : i ≠ j) (hp : C.discreteGenerator.Q i j ≠ 0) :
      label i < label j := by
    apply hQ i j hij
    simpa [FinChain.discreteGenerator, hij] using hp
  obtain ⟨m, hm, hzero⟩ := C.discreteGenerator.exists_zero_rate_of_strict_jump_labels label hr s
    (fun i => (hw i).ne')
  have hm' : m ≤ n := by simpa only [Fintype.card_fin, Nat.lt_succ_iff] using hm
  have ht : d m = ⊤ := by
    rw [C.discreteGenerator_rate] at hzero
    simp [d, s, FinChain.jumpTickHold, geometricTickHold, hzero]
  have hpos (i : ℕ) : 0 < d i := geometricTickHold_pos _ _
  refine (le_of_not_gt fun h => ?_).trans hm'
  have ht' := (tickArrival_le_iff_le_tickRank hpos (m + 1) t).mpr (Nat.succ_le_of_lt h)
  rw [tickArrival, ht, add_top] at ht'
  exact (WithTop.not_top_le_coe t) ht'

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
theorem FinChain.ae_finiteJumpClockPath_eq_integerGridPath {n : ℕ} {T c : ℝ}
    {S : Type*} [TopologicalSpace S] [PartialOrder S] (C : FinChain (Fin (n + 1)))
    (hc : 0 < c) (hT : 0 < T) (x : Fin (n + 1)) (label : Fin (n + 1) → S)
    (hQ : ∀ i j, i ≠ j → C.P i j ≠ 0 → label i < label j) :
    ∀ᵐ w ∂jumpClockMeasure, C.finiteJumpClockPath (k := n) c hT x label w =
      integerGridPath c hT (fun i => label (C.commonClockGenerationPath x w i)) := by
  filter_upwards [C.ae_tickRank_le_of_strict_jump_labels x label hQ] with w hw
  apply External.RandomTrees.Skorokhod.ext
  intro t
  rw [integerGridPath_apply hc]
  let d := C.jumpTickHold w.1 w.2 x
  let r := ⌊(t : ℝ) / c⌋₊
  let p : Fin (n + 1) := ⟨tickRank d r, Nat.lt_succ_of_le (hw r)⟩
  have hpos (i : ℕ) : 0 < d i := geometricTickHold_pos _ _
  rw [C.finiteJumpClockPath_apply_of_tick hc hT x label w t p]
  · rfl
  · intro i
    rw [tickArrival_le_iff_le_tickRank hpos (i.val + 1) r]
    exact Nat.succ_le_iff

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
theorem FinChain.map_finiteJumpClockPath_eq_map_pathLaw_integerGrid {n : ℕ} {T c : ℝ}
    {S : Type*} [MetricSpace S] [PartialOrder S] [SecondCountableTopology S]
    [MeasurableSpace S] [BorelSpace S] [MeasurableSpace (D T S)] [BorelSpace (D T S)]
    (C : FinChain (Fin (n + 1))) (hc : 0 < c) (hT : 0 < T)
    (x : Fin (n + 1)) (label : Fin (n + 1) → S)
    (hQ : ∀ i j, i ≠ j → C.P i j ≠ 0 → label i < label j) :
    jumpClockMeasure.map (C.finiteJumpClockPath (k := n) c hT x label) =
      (C.pathLaw x).map (fun w => integerGridPath c hT (fun i => label (w i))) := by
  let G : (ℕ → Fin (n + 1)) → D T S := fun w =>
    integerGridPath c hT (fun i => label (w i))
  have hlabel : Measurable label := Measurable.of_discrete
  have hG : Measurable G := (measurable_integerGridPath c hT).comp
    (Measurable.of_eval fun i : ℕ => hlabel.comp (measurable_pi_apply i))
  have hpath := C.measurable_commonClockGenerationPath x
  calc
    _ = jumpClockMeasure.map (G ∘ C.commonClockGenerationPath x) :=
      Measure.map_congr (C.ae_finiteJumpClockPath_eq_integerGridPath hc hT x label hQ)
    _ = _ := by rw [← Measure.map_map hG hpath, C.map_jumpClockMeasure_commonClockGenerationPath]

set_option maxHeartbeats 1200000 in
/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
theorem tendstoInDistribution_integerGridPath_of_strict_labels {n : ℕ} {ι S : Type*}
    {l : Filter ι} [l.IsCountablyGenerated] {T : ℝ} (hT : 0 < T)
    [MetricSpace S] [PartialOrder S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    [MeasurableSpace (D T S)] [BorelSpace (D T S)] {C : ι → FinChain (Fin (n + 1))}
    {c : ι → ℝ} {R : RateChain (Fin (n + 1))} (hc : ∀ᶠ m in l, 0 < c m)
    (hc0 : Tendsto c l (𝓝 0))
    (hG : Tendsto (fun m => fun i j => ((C m).P i j - if i = j then 1 else 0) / c m) l (𝓝 R.Q))
    (x : Fin (n + 1)) (label : Fin (n + 1) → S)
    (hQ : ∀ᶠ m in l, ∀ i j, i ≠ j → (C m).P i j ≠ 0 → label i < label j) :
    TendstoInDistribution (fun m w => integerGridPath (c m) hT (fun i => label (w i))) l
      (R.finiteJumpHoldPath (k := n) hT label) (fun m => (C m).pathLaw x) (R.jumpHoldLaw x) := by
  let F (m : ι) (w : ℕ → Fin (n + 1)) := integerGridPath (c m) hT (fun i => label (w i))
  let Z := R.finiteJumpHoldPath (k := n) hT label
  have hlabel : Measurable label := Measurable.of_discrete
  have hF (m : ι) : AEMeasurable (F m) ((C m).pathLaw x) :=
    ((measurable_integerGridPath (c m) hT).comp
      (Measurable.of_eval fun i : ℕ => hlabel.comp (measurable_pi_apply i))).aemeasurable
  have hZ : AEMeasurable Z (R.jumpHoldLaw x) :=
    (R.measurable_finiteJumpHoldPath hT label).aemeasurable
  have hcpl := tendstoInDistribution_finiteJumpClockPath (k := n) hT hc hc0 hG x label
  refine (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hF hZ).mpr fun φ => ?_
  have hlim := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    hcpl.forall_aemeasurable hcpl.aemeasurable_limit).mp hcpl φ
  have hpres : (∫ w, φ (R.finiteJumpClockPath (k := n) hT x label w) ∂jumpClockMeasure) =
      ∫ w, φ (Z w) ∂R.jumpHoldLaw x := by
    rw [← integral_map hcpl.aemeasurable_limit φ.continuous.aestronglyMeasurable,
      R.map_finiteJumpClockPath_eq_map_jumpHoldLaw hT x label,
      integral_map hZ φ.continuous.aestronglyMeasurable]
  rw [hpres] at hlim
  apply hlim.congr'
  filter_upwards [hc, hQ] with m hcm hqm
  rw [← integral_map (hcpl.forall_aemeasurable m) φ.continuous.aestronglyMeasurable,
    (C m).map_finiteJumpClockPath_eq_map_pathLaw_integerGrid hcm hT x label hqm,
    integral_map (hF m) φ.continuous.aestronglyMeasurable]

end Rhone.MarkovChain
