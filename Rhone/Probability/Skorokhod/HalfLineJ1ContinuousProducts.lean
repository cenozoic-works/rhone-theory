/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Probability.Skorokhod.HalfLineJ1Equivalence

/-! # Local J1 convergence of product paths at continuous limits -/

@[expose] public section

namespace Rhone.MarkovChain
open Filter Topology
open scoped NNReal

theorem tendsto_averagedHalfLine_iff_locallyUniform_of_continuous {I E : Type*}
    [MetricSpace E] {l : Filter I} [l.IsCountablyGenerated]
    {f : I → HalfLineCadlag E} {g : HalfLineCadlag E} (hg : Continuous g.val) :
    Tendsto f l (@nhds _ (averagedHalfLineTopology E) g) ↔
      ∀ R : ℝ≥0, ∀ ε : ℝ, 0 < ε →
        ∀ᶠ i in l, ∀ t ≤ R, dist ((f i).val t) (g.val t) < ε := by
  rw [← halfLineJ1Converges_iff_locallyUniform_of_continuous hg,
    halfLineJ1Converges_iff_tendsto_restrict_of_continuous hg,
    averagedHalfLine_iff_compact_continuityCuts]
  exact ⟨fun h T hT => h T hT hg.continuousAt, fun h T hT _ => h T hT⟩

def HalfLineCadlag.prodMk {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (p : HalfLineCadlag E) (q : HalfLineCadlag F) : HalfLineCadlag (E × F) := by
  refine ⟨fun t => (p.val t, q.val t), ?_⟩
  constructor
  · intro t
    exact (p.property.isRightContinuous t).prodMk (q.property.isRightContinuous t)
  · intro t
    obtain ⟨a,ha⟩ := p.property.tendsto_nhdsLT t
    obtain ⟨b,hb⟩ := q.property.tendsto_nhdsLT t
    exact ⟨(a,b),ha.prodMk_nhds hb⟩

@[simp] theorem HalfLineCadlag.prodMk_apply {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (p : HalfLineCadlag E) (q : HalfLineCadlag F) (t : ℝ≥0) :
    (p.prodMk q).val t = (p.val t, q.val t) := rfl

theorem tendsto_averagedHalfLine_prodMk_iff_of_continuous {I E F : Type*}
    [MetricSpace E] [MetricSpace F] {l : Filter I} [l.IsCountablyGenerated]
    {x : I → HalfLineCadlag E} {y : I → HalfLineCadlag F}
    {p : HalfLineCadlag E} {q : HalfLineCadlag F}
    (hp : Continuous p.val) (hq : Continuous q.val) :
    Tendsto (fun i => (x i).prodMk (y i)) l (@nhds _ (averagedHalfLineTopology (E × F)) (p.prodMk q)) ↔
      Tendsto x l (@nhds _ (averagedHalfLineTopology E) p) ∧
      Tendsto y l (@nhds _ (averagedHalfLineTopology F) q) := by
  have hprod : Continuous (p.prodMk q).val := hp.prodMk hq
  rw [tendsto_averagedHalfLine_iff_locallyUniform_of_continuous hprod,
    tendsto_averagedHalfLine_iff_locallyUniform_of_continuous hp,
    tendsto_averagedHalfLine_iff_locallyUniform_of_continuous hq]
  constructor
  · intro h
    constructor
    · intro R ε hε
      filter_upwards [h R ε hε] with i hi
      intro t ht
      exact (max_lt_iff.mp (hi t ht)).1
    · intro R ε hε
      filter_upwards [h R ε hε] with i hi
      intro t ht
      exact (max_lt_iff.mp (hi t ht)).2
  · rintro ⟨hx,hy⟩ R ε hε
    filter_upwards [hx R ε hε,hy R ε hε] with i hxi hyi
    intro t ht
    exact max_lt (hxi t ht) (hyi t ht)

theorem continuousAt_averagedHalfLine_prodMk_of_continuous {E F : Type*}
    [MetricSpace E] [MetricSpace F] {p : HalfLineCadlag E} {q : HalfLineCadlag F}
    (hp : Continuous p.val) (hq : Continuous q.val) :
    letI : TopologicalSpace (HalfLineCadlag E) := averagedHalfLineTopology E
    letI : TopologicalSpace (HalfLineCadlag F) := averagedHalfLineTopology F
    @ContinuousAt _ _ _ (averagedHalfLineTopology (E × F))
      (fun z : HalfLineCadlag E × HalfLineCadlag F => z.1.prodMk z.2) (p,q) := by
  let : TopologicalSpace (HalfLineCadlag E) := averagedHalfLineTopology E
  let : TopologicalSpace (HalfLineCadlag F) := averagedHalfLineTopology F
  let : FirstCountableTopology (HalfLineCadlag E) := firstCountable_averagedHalfLineTopology E
  let : FirstCountableTopology (HalfLineCadlag F) := firstCountable_averagedHalfLineTopology F
  exact (tendsto_averagedHalfLine_prodMk_iff_of_continuous hp hq).2 ⟨
    continuous_fst.tendsto (p,q), continuous_snd.tendsto (p,q)⟩

end Rhone.MarkovChain
