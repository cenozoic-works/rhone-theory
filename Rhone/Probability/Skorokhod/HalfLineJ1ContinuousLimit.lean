/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Probability.Skorokhod.HorizonRestriction
public import Mathlib.Topology.UniformSpace.HeineCantor

/-! # Global J1 time changes at continuous limits -/

@[expose] public section

namespace Rhone.MarkovChain
open Filter Topology
open External.RandomTrees.Skorokhod
open scoped NNReal

abbrev HalfLineCadlag (E : Type*) [TopologicalSpace E] :=
  {f : ℝ≥0 → E // IsCadlag f}

def HalfLineCadlag.ofContinuous {E : Type*} [TopologicalSpace E] (g : C(ℝ≥0, E)) :
    HalfLineCadlag E := ⟨g, g.continuous.isCadlag⟩

def HalfLineCadlag.timeFromCompact {T : ℝ} (t : Set.Icc (0 : ℝ) T) : ℝ≥0 := ⟨t, t.property.1⟩

theorem HalfLineCadlag.continuous_timeFromCompact {T : ℝ} :
    Continuous (HalfLineCadlag.timeFromCompact (T := T)) :=
  continuous_subtype_val.subtype_mk _

noncomputable def HalfLineCadlag.restrict {E : Type*} [TopologicalSpace E] (g : HalfLineCadlag E)
    (T : ℝ) : D T E := by
  refine ⟨g.val ∘ HalfLineCadlag.timeFromCompact, ?_⟩
  constructor
  · intro t
    exact (g.property.isRightContinuous (HalfLineCadlag.timeFromCompact t)).comp
      HalfLineCadlag.continuous_timeFromCompact.continuousWithinAt (fun _ h => h)
  · intro t
    obtain ⟨x, hx⟩ := g.property.tendsto_nhdsLT (HalfLineCadlag.timeFromCompact t)
    have hm : ∀ᶠ s in 𝓝[<] t, s ∈ Set.Iio t := self_mem_nhdsWithin
    exact ⟨x, hx.comp (tendsto_nhdsWithin_iff.mpr
      ⟨HalfLineCadlag.continuous_timeFromCompact.continuousWithinAt, hm.mono fun _ h => h⟩)⟩

@[simp] theorem HalfLineCadlag.restrict_apply {E : Type*} [TopologicalSpace E]
    (g : HalfLineCadlag E) (T : ℝ) (t : Set.Icc (0 : ℝ) T) :
    g.restrict T t = g.val ⟨t, t.property.1⟩ := rfl

def HalfLineJ1Converges {I E : Type*} [MetricSpace E] (l : Filter I)
    (f : I → HalfLineCadlag E) (g : HalfLineCadlag E) : Prop :=
  ∃ clock : I → (ℝ≥0 ≃o ℝ≥0), ∀ R : ℝ≥0, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ i in l, ∀ t ≤ R,
      dist (clock i t) t < ε ∧ dist ((f i).val (clock i t)) (g.val t) < ε

private theorem inverse_time_le {clock : ℝ≥0 ≃o ℝ≥0} {R t : ℝ≥0}
    (hclock : dist (clock (R + 1)) (R + 1) < 1) (ht : t ≤ R) :
    clock.symm t ≤ R + 1 := by
  have hreal : |(clock (R + 1) : ℝ) - (R + 1 : ℝ≥0)| < 1 := hclock
  have hle := (abs_lt.mp hreal).1
  have hR : R < clock (R + 1) := by
    exact_mod_cast (show (R : ℝ) < (clock (R + 1) : ℝ) by
      push_cast at hle
      linarith)
  exact clock.symm_apply_le.mpr (ht.trans hR.le)

theorem HalfLineJ1Converges.tendsto_eval {I E : Type*} [MetricSpace E]
    {l : Filter I} {f : I → HalfLineCadlag E} {g : HalfLineCadlag E} {t : ℝ≥0}
    (h : HalfLineJ1Converges l f g) (hg : ContinuousAt g.val t) :
    Tendsto (fun i => (f i).val t) l (𝓝 (g.val t)) := by
  obtain ⟨clock, hclock⟩ := h
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hε₂ : 0 < ε / 2 := by positivity
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp hg (ε / 2) hε₂
  have hm : 0 < min 1 (min δ (ε / 2)) := lt_min zero_lt_one (lt_min hδ hε₂)
  filter_upwards [hclock (t + 1) (min 1 (min δ (ε / 2))) hm] with i hi
  let q := (clock i).symm t
  have hq : q ≤ t + 1 :=
    inverse_time_le ((hi (t + 1) le_rfl).1.trans_le (min_le_left _ _)) le_rfl
  have hlocal := hi q hq
  rw [(clock i).apply_symm_apply t] at hlocal
  have hdist : dist q t < δ := by
    rw [dist_comm]
    exact hlocal.1.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have h₁ := hlocal.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have h₂ := hd hdist
  exact (dist_triangle ((f i).val t) (g.val q) (g.val t)).trans_lt (by linarith)

theorem halfLineJ1Converges_iff_locallyUniform_of_continuous
    {I E : Type*} [MetricSpace E] {l : Filter I}
    {f : I → HalfLineCadlag E} {g : HalfLineCadlag E} (hg : Continuous g.val) :
    HalfLineJ1Converges l f g ↔
      ∀ R : ℝ≥0, ∀ ε : ℝ, 0 < ε →
        ∀ᶠ i in l, ∀ t ≤ R, dist ((f i).val t) (g.val t) < ε := by
  constructor
  · rintro ⟨clock, hclock⟩ R ε hε
    have hε₂ : 0 < ε / 2 := by positivity
    have huc := (isCompact_Icc (a := (0 : ℝ≥0)) (b := R + 1)).uniformContinuousOn_of_continuous hg.continuousOn
    obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) hε₂
    have hm : 0 < min 1 (min δ (ε / 2)) := lt_min zero_lt_one (lt_min hδ hε₂)
    filter_upwards [hclock (R + 1) (min 1 (min δ (ε / 2))) hm] with i hi
    intro t ht
    let q := (clock i).symm t
    have hq : q ≤ R + 1 :=
      inverse_time_le ((hi (R + 1) le_rfl).1.trans_le (min_le_left _ _)) ht
    have heq : clock i q = t := (clock i).apply_symm_apply t
    have hlocal := hi q hq
    rw [heq] at hlocal
    have hdt : dist q t < δ := by
      rw [dist_comm]
      exact hlocal.1.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hgt : dist (g.val q) (g.val t) < ε / 2 :=
      hd q ⟨zero_le, hq⟩ t ⟨zero_le, ht.trans (by simp)⟩ hdt
    have hft : dist ((f i).val t) (g.val q) < ε / 2 :=
      hlocal.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    calc
      dist ((f i).val t) (g.val t) ≤
          dist ((f i).val t) (g.val q) + dist (g.val q) (g.val t) := dist_triangle _ _ _
      _ < ε := by linarith
  · intro hf
    refine ⟨fun _ => OrderIso.refl _, ?_⟩
    intro R ε hε
    filter_upwards [hf R ε hε] with i hi
    intro t ht
    exact ⟨by simpa using hε, hi t ht⟩

theorem HalfLineJ1Converges.tendsto_restrict_of_continuous {I E : Type*} [MetricSpace E]
    {l : Filter I} {f : I → HalfLineCadlag E} {g : HalfLineCadlag E}
    (h : HalfLineJ1Converges l f g) (hg : Continuous g.val) {T : ℝ} (hT : 0 ≤ T) :
    Tendsto (fun i => (f i).restrict T) l (𝓝 (g.restrict T)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hε₂ : 0 < ε / 2 := by positivity
  filter_upwards [(halfLineJ1Converges_iff_locallyUniform_of_continuous hg).mp h
    ⟨T, hT⟩ (ε / 2) hε₂] with i hi
  have hb : Nonempty (Set.Icc (0 : ℝ) T) := ⟨⟨0, le_rfl, hT⟩⟩
  apply ((dist_le_iSup_dist ((f i).restrict T) (g.restrict T)).trans (ciSup_le ?_)).trans_lt
    (show ε / 2 < ε by linarith)
  intro t
  simpa only [HalfLineCadlag.restrict_apply] using (hi ⟨t, t.property.1⟩ t.property.2).le

theorem halfLineJ1Converges_iff_tendsto_restrict_of_continuous {I E : Type*} [MetricSpace E]
    {l : Filter I} {f : I → HalfLineCadlag E} {g : HalfLineCadlag E} (hg : Continuous g.val) :
    HalfLineJ1Converges l f g ↔
      ∀ T : ℝ, 0 < T → Tendsto (fun i => (f i).restrict T) l (𝓝 (g.restrict T)) := by
  refine ⟨fun h T hT => h.tendsto_restrict_of_continuous hg hT.le, ?_⟩
  intro h
  apply (halfLineJ1Converges_iff_locallyUniform_of_continuous hg).mpr
  intro R ε hε
  let T : ℝ := R + 1
  have hT : 0 < T := by dsimp [T]; positivity
  have hε₂ : 0 < ε / 2 := by positivity
  have huc := (isCompact_Icc (a := (0 : ℝ≥0)) (b := R + 1)).uniformContinuousOn_of_continuous
    hg.continuousOn
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) hε₂
  obtain ⟨clock, hclock, hpath⟩ := tendsto_iff_exists_timeChange.mp (h T hT)
  filter_upwards [hclock.eventually_lt_const hδ, hpath.eventually_lt_const hε₂] with i hi hv
  intro t ht
  let k : Set.Icc (0 : ℝ) T := ⟨(t : ℝ), t.property, by
    exact_mod_cast ht.trans (show R ≤ R + 1 by simp)⟩
  let q := (clock i).symm k
  have hq : clock i q = k := (clock i).apply_symm_apply k
  have hm : dist (HalfLineCadlag.timeFromCompact q) t < δ := by
    have hb : BddAbove (Set.range fun u : Set.Icc (0 : ℝ) T => |(clock i u : ℝ) - u|) :=
      ⟨T, by rintro _ ⟨u, rfl⟩; exact TimeChange.abs_sub_le _ hT.le u⟩
    have he := (le_ciSup hb q).trans_lt hi
    rwa [hq, abs_sub_comm] at he
  have hNear : dist (g.val (HalfLineCadlag.timeFromCompact q)) (g.val t) < ε / 2 :=
    hd _ ⟨zero_le, by exact_mod_cast q.property.2⟩ _ ⟨zero_le, ht.trans (by simp)⟩ hm
  have hAligned : dist ((f i).val t) (g.val (HalfLineCadlag.timeFromCompact q)) < ε / 2 := by
    have hb : BddAbove (Set.range fun u : Set.Icc (0 : ℝ) T =>
        dist (((f i).restrict T) (clock i u)) ((g.restrict T) u)) := by
      simpa only [dist_comm] using bddAbove_range_dist (g.restrict T) ((f i).restrict T) (clock i)
    have he := (le_ciSup hb q).trans_lt hv
    rw [hq] at he
    exact he
  exact (dist_triangle ((f i).val t) (g.val (HalfLineCadlag.timeFromCompact q)) (g.val t)).trans_lt
    (by linarith)

end Rhone.MarkovChain
