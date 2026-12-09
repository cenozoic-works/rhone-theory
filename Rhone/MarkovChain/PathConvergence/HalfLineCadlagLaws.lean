/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Probability.Skorokhod.HalfLineJ1ContinuousLimit
public import Rhone.MarkovChain.PathConvergence.IntegerGridPath
public import Rhone.MarkovChain.Trajectory

/-! # Cylindrical laws on càdlàg half-line paths -/

@[expose] public section

namespace Rhone.MarkovChain
open Filter Topology MeasureTheory
open scoped NNReal
open External.RandomTrees.Skorokhod

def HalfLineCadlag.eval {E : Type*} [TopologicalSpace E] (t : ℝ≥0)
    (p : HalfLineCadlag E) : E := p.val t

instance {E : Type*} [TopologicalSpace E] [m : MeasurableSpace E] :
    MeasurableSpace (HalfLineCadlag E) :=
  ⨆ t : ℝ≥0, m.comap (HalfLineCadlag.eval t)

theorem HalfLineCadlag.measurable_iff_eval {X E : Type*} [MeasurableSpace X]
    [TopologicalSpace E] [MeasurableSpace E] {f : X → HalfLineCadlag E} :
    Measurable f ↔ ∀ t : ℝ≥0, Measurable (fun x => (f x).eval t) := by
  simp only [measurable_iff_comap_le]
  change ((⨆ t : ℝ≥0, MeasurableSpace.comap (HalfLineCadlag.eval t) _).comap f ≤ _) ↔ _
  rw [MeasurableSpace.comap_iSup, iSup_le_iff]
  simp only [MeasurableSpace.comap_comp, Function.comp_def]

theorem HalfLineCadlag.measurable_eval {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    (t : ℝ≥0) : Measurable (HalfLineCadlag.eval (E := E) t) :=
  HalfLineCadlag.measurable_iff_eval.mp measurable_id t

def HalfLineCadlag.rationalTime (q : ℚ) : ℝ≥0 :=
  ⟨max 0 (q : ℝ), le_max_left _ _⟩

theorem rationals_tendsto_from_right (t : ℝ≥0) :
    ∃ q : ℕ → ℚ, Tendsto (fun n => HalfLineCadlag.rationalTime (q n)) atTop (𝓝[>] t) := by
  have hex (n : ℕ) : ∃ q : ℚ, (t : ℝ) < q ∧ (q : ℝ) < (t : ℝ) + 1 / ((n : ℝ) + 1) :=
    exists_rat_btwn (lt_add_of_pos_right _ (by positivity))
  choose q hlo hhi using hex
  have hval (n : ℕ) : (HalfLineCadlag.rationalTime (q n) : ℝ) = (q n : ℝ) :=
    max_eq_right (t.property.trans (hlo n).le)
  have ht (n : ℕ) : t < HalfLineCadlag.rationalTime (q n) := by
    change (t : ℝ) < (HalfLineCadlag.rationalTime (q n) : ℝ)
    rw [hval]
    exact hlo n
  refine ⟨q, tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall ht⟩⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun n => dist_nonneg) (fun n => ?_)
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  change |(HalfLineCadlag.rationalTime (q n) : ℝ) - (t : ℝ)| ≤ _
  rw [hval, abs_of_nonneg (sub_nonneg.mpr (hlo n).le)]
  linarith [hhi n]

theorem HalfLineCadlag.measurableSpace_eq_rational {E : Type*} [MetricSpace E]
    [MeasurableSpace E] [BorelSpace E] :
    (inferInstance : MeasurableSpace (HalfLineCadlag E)) =
      ⨆ q : ℚ, (inferInstance : MeasurableSpace E).comap
        (HalfLineCadlag.eval (E := E) (HalfLineCadlag.rationalTime q)) := by
  let m : MeasurableSpace (HalfLineCadlag E) :=
    ⨆ q : ℚ, (inferInstance : MeasurableSpace E).comap
      (HalfLineCadlag.eval (E := E) (HalfLineCadlag.rationalTime q))
  change (⨆ t : ℝ≥0, (inferInstance : MeasurableSpace E).comap (HalfLineCadlag.eval t)) = m
  apply le_antisymm
  · apply iSup_le
    intro t
    apply measurable_iff_comap_le.mp
    change @Measurable _ _ m _ (HalfLineCadlag.eval t)
    obtain ⟨q,hq⟩ := rationals_tendsto_from_right t
    exact measurable_of_tendsto_metrizable
      (fun n => measurable_iff_comap_le.mpr (le_iSup (fun q : ℚ =>
        (inferInstance : MeasurableSpace E).comap
          (HalfLineCadlag.eval (E := E) (HalfLineCadlag.rationalTime q))) (q n)))
      (tendsto_pi_nhds.mpr fun p => (show Tendsto p.val (𝓝[>] t) (𝓝 (p.val t)) from
        p.property.isRightContinuous t).comp hq)
  · exact iSup_le fun q => le_iSup (fun t : ℝ≥0 =>
      (inferInstance : MeasurableSpace E).comap (HalfLineCadlag.eval t))
      (HalfLineCadlag.rationalTime q)

theorem HalfLineCadlag.measurable_ofContinuous {E : Type*} [MetricSpace E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace C(ℝ≥0, E)]
    [BorelSpace C(ℝ≥0, E)] : Measurable (HalfLineCadlag.ofContinuous (E := E)) :=
  HalfLineCadlag.measurable_iff_eval.mpr fun t => (continuous_eval_const t).measurable

private def clippedTime (T : ℝ≥0) (t : ℝ≥0) : Set.Icc (0 : ℝ) (T : ℝ) :=
  ⟨min (t : ℝ) (T : ℝ), le_min t.property T.property, min_le_right _ _⟩

private theorem continuous_clippedTime (T : ℝ≥0) : Continuous (clippedTime T) :=
  (continuous_subtype_val.min continuous_const).subtype_mk _

theorem grid_isCadlag {E : Type*} [TopologicalSpace E] {c : ℝ} (hc : 0 < c)
    (w : ℕ → E) : IsCadlag (fun t : ℝ≥0 => w ⌊(t : ℝ) / c⌋₊) := by
  constructor
  · intro t
    let T := t + 1
    have htT : t < T := lt_add_of_pos_right _ (by positivity)
    have hT : 0 < (T : ℝ) := by exact_mod_cast (zero_le.trans_lt htT)
    let p := integerGridPath c hT w
    let k := clippedTime T
    have hk : Continuous k := continuous_clippedTime T
    have hcut : ∀ᶠ s : ℝ≥0 in 𝓝[>] t, s < T :=
      nhdsWithin_le_nhds (gt_mem_nhds htT)
    have hright : ∀ᶠ s : ℝ≥0 in 𝓝[>] t, t < s := self_mem_nhdsWithin
    have hmap : Tendsto k (𝓝[>] t) (𝓝[>] k t) :=
      tendsto_nhdsWithin_iff.mpr ⟨hk.continuousWithinAt,
        (hcut.and hright).mono fun s hs => by
          change min (t : ℝ) (T : ℝ) < min (s : ℝ) (T : ℝ)
          rw [min_eq_left (show (t : ℝ) ≤ T from htT.le), min_eq_left (show (s : ℝ) ≤ T from hs.1.le)]
          exact hs.2⟩
    have halign (s : ℝ≥0) (hs : s ≤ T) : p (k s) = w ⌊(s : ℝ) / c⌋₊ := by
      rw [integerGridPath_apply hc hT]
      change w ⌊min (s : ℝ) (T : ℝ) / c⌋₊ = _
      rw [min_eq_left (show (s : ℝ) ≤ T from hs)]
    have hp : Tendsto (fun s => p (k s)) (𝓝[>] t) (𝓝 (p (k t))) :=
      (show Tendsto p (𝓝[>] k t) (𝓝 (p (k t))) from
        (isCadlag p).isRightContinuous (k t)).comp hmap
    rw [halign t htT.le] at hp
    exact hp.congr' (hcut.mono fun s hs => halign s hs.le)
  · intro t
    let T := t + 1
    have htT : t < T := lt_add_of_pos_right _ (by positivity)
    have hT : 0 < (T : ℝ) := by exact_mod_cast (zero_le.trans_lt htT)
    let p := integerGridPath c hT w
    let k := clippedTime T
    have hk : Continuous k := continuous_clippedTime T
    have hleft : ∀ᶠ s : ℝ≥0 in 𝓝[<] t, s < t := self_mem_nhdsWithin
    have hmap : Tendsto k (𝓝[<] t) (𝓝[<] k t) :=
      tendsto_nhdsWithin_iff.mpr ⟨hk.continuousWithinAt, hleft.mono fun s hs => by
        change min (s : ℝ) (T : ℝ) < min (t : ℝ) (T : ℝ)
        rw [min_eq_left (show (t : ℝ) ≤ T from htT.le), min_eq_left (show (s : ℝ) ≤ T from (hs.trans htT).le)]
        exact hs⟩
    obtain ⟨a, ha⟩ := (isCadlag p).tendsto_nhdsLT (k t)
    refine ⟨a, (ha.comp hmap).congr' (hleft.mono fun s hs => ?_)⟩
    change p (k s) = w ⌊(s : ℝ) / c⌋₊
    rw [integerGridPath_apply hc hT]
    change w ⌊min (s : ℝ) (T : ℝ) / c⌋₊ = _
    rw [min_eq_left (show (s : ℝ) ≤ T from (hs.trans htT).le)]

noncomputable def HalfLineCadlag.grid {E : Type*} [TopologicalSpace E] {c : ℝ}
    (hc : 0 < c) (w : ℕ → E) : HalfLineCadlag E :=
  ⟨fun t => w ⌊(t : ℝ) / c⌋₊, grid_isCadlag hc w⟩

@[simp] theorem HalfLineCadlag.eval_grid {E : Type*} [TopologicalSpace E] {c : ℝ}
    (hc : 0 < c) (w : ℕ → E) (t : ℝ≥0) :
    (HalfLineCadlag.grid hc w).eval t = w ⌊(t : ℝ) / c⌋₊ := rfl

theorem HalfLineCadlag.measurable_grid {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    {c : ℝ} (hc : 0 < c) : Measurable (HalfLineCadlag.grid (E := E) hc) := by
  apply HalfLineCadlag.measurable_iff_eval.mpr
  intro t
  simpa only [HalfLineCadlag.eval_grid] using
    (measurable_pi_apply (X := fun _ : ℕ => E) ⌊(t : ℝ) / c⌋₊)

theorem HalfLineCadlag.restrict_grid {E : Type*} [TopologicalSpace E] {c T : ℝ}
    (hc : 0 < c) (hT : 0 < T) (w : ℕ → E) :
    (HalfLineCadlag.grid hc w).restrict T = integerGridPath c hT w := by
  ext t
  rw [HalfLineCadlag.restrict_apply, integerGridPath_apply hc hT]
  rfl

namespace FinChain

variable {S : Type*} [Fintype S] [DecidableEq S] [TopologicalSpace S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]

noncomputable def halfLineGridPathLaw (C : FinChain S) {c : ℝ} (hc : 0 < c) (x : S) :
    Measure (HalfLineCadlag S) :=
  (C.pathLaw x).map (HalfLineCadlag.grid hc)

instance (C : FinChain S) {c : ℝ} (hc : 0 < c) (x : S) :
    IsProbabilityMeasure (C.halfLineGridPathLaw hc x) :=
  (Measure.isProbabilityMeasure_map_iff (HalfLineCadlag.measurable_grid hc).aemeasurable).2
    inferInstance

theorem halfLineGridPathLaw_eval_singleton (C : FinChain S) {c : ℝ} (hc : 0 < c)
    (x y : S) (t : ℝ≥0) :
    (C.halfLineGridPathLaw hc x).map (HalfLineCadlag.eval t) {y} =
      ENNReal.ofReal (C.stepN ⌊(t : ℝ) / c⌋₊ x y) := by
  rw [halfLineGridPathLaw, Measure.map_map (HalfLineCadlag.measurable_eval t)
    (HalfLineCadlag.measurable_grid hc)]
  exact C.map_eval_singleton _ x y

end FinChain

end Rhone.MarkovChain
