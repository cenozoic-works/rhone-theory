/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Probability.Skorokhod.HalfLineJ1Equivalence
public import Rhone.MarkovChain.PathConvergence.HalfLineRateChain
public import Mathlib.Analysis.Real.Cardinality

/-! # Gluing limits from unbounded compact horizons -/

@[expose] public section

namespace Rhone.MarkovChain
open External.RandomTrees.Skorokhod Filter Topology
open scoped NNReal

theorem compactCut_limits_agree_interior {I E : Type*} [MetricSpace E]
    {l : Filter I} [l.NeBot] (f : I → HalfLineCadlag E)
    {H K : ℝ} (p : D H E) (q : D K E)
    (hp : Tendsto (fun i => (f i).restrict H) l (𝓝 p))
    (hq : Tendsto (fun i => (f i).restrict K) l (𝓝 q))
    (t : ℝ) (ht : 0 ≤ t) (htH : t < H) (htK : t < K) :
    p ⟨t,ht,htH.le⟩ = q ⟨t,ht,htK.le⟩ := by
  let x : Set.Icc (0 : ℝ) H := ⟨t,ht,htH.le⟩
  let y : Set.Icc (0 : ℝ) K := ⟨t,ht,htK.le⟩
  change p x = q y
  by_contra! hne
  have hpos : 0 < dist (p x) (q y) := dist_pos.mpr hne
  let ε := dist (p x) (q y) / 3
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨δp,hδp,hdp⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    ((isCadlag p).isRightContinuous x) ε hε
  obtain ⟨δq,hδq,hdq⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    ((isCadlag q).isRightContinuous y) ε hε
  let u := min (min H K) (t + min δp δq)
  have htu : t < u := lt_min (lt_min htH htK) (lt_add_of_pos_right _ (lt_min hδp hδq))
  let badH : Set ℝ := Subtype.val '' {a : Set.Icc (0 : ℝ) H | ¬ ContinuousAt ⇑p a}
  let badK : Set ℝ := Subtype.val '' {a : Set.Icc (0 : ℝ) K | ¬ ContinuousAt ⇑q a}
  have hbH : badH.Countable :=
    (countable_not_continuousAt_of_rightContinuous_on_order (g := ⇑p) (isCadlag p).isRightContinuous).image _
  have hbK : badK.Countable :=
    (countable_not_continuousAt_of_rightContinuous_on_order (g := ⇑q) (isCadlag q).isRightContinuous).image _
  obtain ⟨s,hs,hsbad⟩ : ∃ s ∈ Set.Ioo t u, s ∉ badH ∪ badK := by
    by_contra! h
    exact (not_le_of_gt htu) (Cardinal.Real.Ioo_countable_iff.mp ((hbH.union hbK).mono h))
  have hspos : 0 < s := ht.trans_lt hs.1
  have hsH : s < H := hs.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hsK : s < K := hs.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  let x' : Set.Icc (0 : ℝ) H := ⟨s,hspos.le,hsH.le⟩
  let y' : Set.Icc (0 : ℝ) K := ⟨s,hspos.le,hsK.le⟩
  have hcH : ContinuousAt ⇑p x' := by
    by_contra hc
    exact hsbad (Or.inl ⟨x',hc,rfl⟩)
  have hcK : ContinuousAt ⇑q y' := by
    by_contra hc
    exact hsbad (Or.inr ⟨y',hc,rfl⟩)
  have h1 := (continuousAt_skorokhodHorizonRestrict hspos hsH hcH).tendsto.comp hp
  have h2 := (continuousAt_skorokhodHorizonRestrict hspos hsK hcK).tendsto.comp hq
  have h1' := (continuous_skorokhod_eval_top hspos.le).continuousAt.tendsto.comp h1
  have h2' := (continuous_skorokhod_eval_top hspos.le).continuousAt.tendsto.comp h2
  have hpq : p x' = q y' := by
    have ha : Tendsto (fun i => ((f i).restrict s) ⟨s,hspos.le,le_rfl⟩) l (𝓝 (p x')) := by
      simpa only [Function.comp_def, restrict_restrict, skorokhodHorizonRestrict_apply, liftSkorokhodTime, x', y'] using h1'
    have hb : Tendsto (fun i => ((f i).restrict s) ⟨s,hspos.le,le_rfl⟩) l (𝓝 (q y')) := by
      simpa only [Function.comp_def, restrict_restrict, skorokhodHorizonRestrict_apply, liftSkorokhodTime, x', y'] using h2'
    exact tendsto_nhds_unique ha hb
  have hsδp : dist x' x < δp := by
    change |s - t| < δp
    rw [abs_of_nonneg (sub_nonneg.mpr hs.1.le)]
    have hh := hs.2.trans_le ((min_le_right _ _).trans (add_le_add_right (min_le_left δp δq) t))
    linarith
  have hsδq : dist y' y < δq := by
    change |s - t| < δq
    rw [abs_of_nonneg (sub_nonneg.mpr hs.1.le)]
    have hh := hs.2.trans_le ((min_le_right _ _).trans (add_le_add_right (min_le_right δp δq) t))
    linarith
  have hdp' := hdp (show x' ∈ Set.Ioi x from hs.1) hsδp
  have hdq' := hdq (show y' ∈ Set.Ioi y from hs.1) hsδq
  have he := dist_triangle (p x) (p x') (q y)
  rw [dist_comm (p x) (p x')] at he
  rw [← hpq] at hdq'
  dsimp [ε] at hdp' hdq'
  linarith

theorem exists_tendsto_averagedHalfLine_of_unbounded_compactCut_limits {I E : Type*}
    [MetricSpace E] {l : Filter I} [l.NeBot] [l.IsCountablyGenerated]
    (f : I → HalfLineCadlag E)
    (h : ∀ n : ℕ, ∃ H > windowEnd n, ∃ w : D H E,
      Tendsto (fun i => (f i).restrict H) l (𝓝 w)) :
    ∃ g : HalfLineCadlag E, Tendsto f l (@nhds _ (averagedHalfLineTopology E) g) := by
  classical
  choose H hH w hw using h
  let p : IntegerWindowFamily E := fun n => skorokhodHorizonRestrict (hH n).le (w n)
  have hp : CoherentIntegerWindows p := by
    intro a b t ha hb
    simp only [p,skorokhodHorizonRestrict_apply]
    exact compactCut_limits_agree_interior f (w a) (w b) (hw a) (hw b)
      t t.property (ha.trans_lt (hH a)) (hb.trans_lt (hH b))
  let g := HalfLineCadlag.ofCoherentWindows p hp
  have hg (n : ℕ) (t : Set.Icc (0 : ℝ) (H n)) (ht : (t : ℝ) < H n) :
      g.val ⟨t,t.property.1⟩ = w n t := by
    let u : ℝ≥0 := ⟨t,t.property.1⟩
    let j := timeHorizon u
    have hj : (t : ℝ) < windowEnd j := time_lt_timeHorizon u
    have hg' := HalfLineCadlag.eval_ofCoherentWindows p hp j u (le_of_lt hj)
    change g.val u = _ at hg'
    simp only [p,skorokhodHorizonRestrict_apply] at hg'
    exact hg'.trans (compactCut_limits_agree_interior f (w j) (w n) (hw j) (hw n)
      t t.property.1 (lt_trans hj (hH j)) ht)
  refine ⟨g,averagedHalfLine_iff_compact_continuityCuts.mpr ?_⟩
  intro s hs hsg
  let j := timeHorizon ⟨s,hs.le⟩
  have hj : s < H j := (time_lt_timeHorizon ⟨s,hs.le⟩).trans (hH j)
  let t : Set.Icc (0 : ℝ) (H j) := ⟨s,hs.le,hj.le⟩
  have hc : ContinuousAt ⇑(w j) t := by
    let toNN (v : Set.Icc (0 : ℝ) (H j)) : ℝ≥0 := ⟨v,v.property.1⟩
    have hNN : Continuous toNN := Continuous.subtype_mk continuous_subtype_val _
    have hcmp : ContinuousAt (g.val ∘ toNN) t := hsg.comp hNN.continuousAt
    have he : (g.val ∘ toNN) =ᶠ[𝓝 t] ⇑(w j) := by
      filter_upwards [(isOpen_lt continuous_subtype_val continuous_const).mem_nhds hj] with v hv
      exact hg j v hv
    exact hcmp.congr he
  have ht := (continuousAt_skorokhodHorizonRestrict hs hj hc).tendsto.comp (hw j)
  have he : skorokhodHorizonRestrict hj.le (w j) = g.restrict s := by
    ext v
    rw [skorokhodHorizonRestrict_apply,HalfLineCadlag.restrict_apply]
    exact (hg j ⟨v,v.property.1,v.property.2.trans hj.le⟩ (v.property.2.trans_lt hj)).symm
  simpa only [Function.comp_def,restrict_restrict,he] using ht

end Rhone.MarkovChain
