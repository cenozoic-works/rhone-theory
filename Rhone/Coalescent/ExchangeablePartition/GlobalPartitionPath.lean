/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.Xi.InfiniteSkorokhodPath

/-! # Global càdlàg partition paths from coherent compact windows -/

public section

namespace Rhone.Coalescent.ExchangeablePartition

open Filter MeasureTheory Topology Rhone.MarkovChain
open Rhone.MarkovChain.External.RandomTrees.Skorokhod
open scoped NNReal

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
@[ext]
structure GlobalPartitionPath where
  val : ℝ≥0 → EInf
  property : IsCadlag val

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
@[expose]
def CoherentPartitionPathFamily (p : XiInfinitePathSpace) : Prop :=
  ∀ (h j : ℕ) (t : ℝ≥0) (hh : (t : ℝ) ≤ xiIntegerHorizon h) (hj : (t : ℝ) ≤ xiIntegerHorizon j),
    p h ⟨t, t.property, hh⟩ = p j ⟨t, t.property, hj⟩

private def nonnegativeIntervalTime {T : ℝ} (t : Set.Icc (0 : ℝ) T) : ℝ≥0 :=
  ⟨t, t.property.1⟩

private theorem continuous_nonnegativeIntervalTime {T : ℝ} :
    Continuous (nonnegativeIntervalTime (T := T)) :=
  continuous_subtype_val.subtype_mk _

private theorem restrict_cadlag {T : ℝ} {f : ℝ≥0 → EInf} (hf : IsCadlag f) :
    IsCadlag (f ∘ nonnegativeIntervalTime (T := T)) := by
  constructor
  · intro t
    apply (hf.isRightContinuous (nonnegativeIntervalTime t)).comp
    · exact continuous_nonnegativeIntervalTime.continuousWithinAt
    · exact fun _ h => h
  · intro t
    obtain ⟨x, hx⟩ := hf.tendsto_nhdsLT (nonnegativeIntervalTime t)
    refine ⟨x, hx.comp ?_⟩
    have hm : ∀ᶠ s in 𝓝[<] t, s ∈ Set.Iio t := self_mem_nhdsWithin
    exact tendsto_nhdsWithin_iff.mpr
      ⟨continuous_nonnegativeIntervalTime.continuousWithinAt, hm.mono fun _ h => h⟩

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
noncomputable def globalPartitionRestrictions (f : GlobalPartitionPath) : XiInfinitePathSpace := by
  exact fun _ => ⟨f.val ∘ nonnegativeIntervalTime, restrict_cadlag f.property⟩

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem globalPartitionRestrictions_apply (f : GlobalPartitionPath) (h : ℕ)
    (t : Set.Icc (0 : ℝ) (xiIntegerHorizon h)) :
    globalPartitionRestrictions f h t = f.val ⟨t, t.property.1⟩ := by
  unfold globalPartitionRestrictions nonnegativeIntervalTime
  rfl

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem coherent_globalPartitionRestrictions (f : GlobalPartitionPath) :
    CoherentPartitionPathFamily (globalPartitionRestrictions f) :=
  fun _ _ _ _ _ => rfl

private noncomputable def timeHorizon (t : ℝ≥0) : ℕ := ⌈(t : ℝ)⌉₊

private theorem time_lt_timeHorizon (t : ℝ≥0) : (t : ℝ) < xiIntegerHorizon (timeHorizon t) :=
  (Nat.le_ceil (t : ℝ)).trans_lt (by
    unfold xiIntegerHorizon timeHorizon
    push_cast
    linarith)

@[instance_reducible]
private noncomputable def gluePartitionPath (p : XiInfinitePathSpace) (t : ℝ≥0) : EInf :=
  p (timeHorizon t) ⟨t, t.property, (time_lt_timeHorizon t).le⟩

private theorem gluePartitionPath_eq {p : XiInfinitePathSpace}
    (hp : CoherentPartitionPathFamily p) (h : ℕ) (t : ℝ≥0)
    (ht : (t : ℝ) ≤ xiIntegerHorizon h) :
    gluePartitionPath p t = p h ⟨t, t.property, ht⟩ :=
  hp _ _ t (time_lt_timeHorizon t).le ht

private noncomputable def clipPartitionTime (h : ℕ) (t : ℝ≥0) :
    Set.Icc (0 : ℝ) (xiIntegerHorizon h) :=
  ⟨min (t : ℝ) (xiIntegerHorizon h), le_min t.property (xiIntegerHorizon_pos h).le,
    min_le_right _ _⟩

private theorem continuous_clipPartitionTime (h : ℕ) : Continuous (clipPartitionTime h) :=
  (NNReal.continuous_coe.min continuous_const).subtype_mk _

private theorem clipPartitionTime_of_le {h : ℕ} {t : ℝ≥0}
    (ht : (t : ℝ) ≤ xiIntegerHorizon h) :
    clipPartitionTime h t = ⟨t, t.property, ht⟩ := Subtype.ext (min_eq_left ht)

private theorem gluePartitionPath_cadlag {p : XiInfinitePathSpace}
    (hp : CoherentPartitionPathFamily p) : IsCadlag (gluePartitionPath p) := by
  constructor
  · intro t
    let h := timeHorizon t
    have ht : (t : ℝ) < xiIntegerHorizon h := time_lt_timeHorizon t
    have hn : ∀ᶠ s : ℝ≥0 in 𝓝[>] t, (s : ℝ) < xiIntegerHorizon h :=
      (NNReal.continuous_coe.continuousAt.tendsto.eventually_lt_const ht).filter_mono
        nhdsWithin_le_nhds
    have hs : Tendsto (clipPartitionTime h) (𝓝[>] t) (𝓝[>] clipPartitionTime h t) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨(continuous_clipPartitionTime h).continuousWithinAt, ?_⟩
      filter_upwards [hn, (self_mem_nhdsWithin : Set.Ioi t ∈ 𝓝[>] t)] with s hs hst
      rw [clipPartitionTime_of_le hs.le, clipPartitionTime_of_le ht.le]
      exact hst
    have hright : Tendsto (fun s => p h s) (𝓝[>] clipPartitionTime h t)
        (𝓝 (p h (clipPartitionTime h t))) :=
      (Rhone.MarkovChain.External.RandomTrees.Skorokhod.isCadlag (p h)).isRightContinuous _
    have hlim := hright.comp hs
    rw [clipPartitionTime_of_le ht.le, ← gluePartitionPath_eq hp h t ht.le] at hlim
    apply hlim.congr'
    filter_upwards [hn] with s hst
    rw [Function.comp_apply, clipPartitionTime_of_le hst.le]
    exact (gluePartitionPath_eq hp h s hst.le).symm
  · intro t
    let h := timeHorizon t
    have ht : (t : ℝ) < xiIntegerHorizon h := time_lt_timeHorizon t
    have hs : Tendsto (clipPartitionTime h) (𝓝[<] t) (𝓝[<] clipPartitionTime h t) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨(continuous_clipPartitionTime h).continuousWithinAt, ?_⟩
      filter_upwards [(self_mem_nhdsWithin : Set.Iio t ∈ 𝓝[<] t)] with s hst
      have hst' : (s : ℝ) < t := hst
      rw [clipPartitionTime_of_le (hst'.trans ht).le, clipPartitionTime_of_le ht.le]
      exact hst
    obtain ⟨x, hx⟩ := (Rhone.MarkovChain.External.RandomTrees.Skorokhod.isCadlag
      (p h)).tendsto_nhdsLT (clipPartitionTime h t)
    refine ⟨x, (hx.comp hs).congr' ?_⟩
    filter_upwards [(self_mem_nhdsWithin : Set.Iio t ∈ 𝓝[<] t)] with s hst
    have hst' : (s : ℝ) ≤ xiIntegerHorizon h := (show (s : ℝ) < t from hst).le.trans ht.le
    rw [Function.comp_apply, clipPartitionTime_of_le hst', gluePartitionPath_eq hp h s hst']

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
noncomputable def reconstructGlobalPartitionPath
    (p : XiInfinitePathSpace) (hp : CoherentPartitionPathFamily p) : GlobalPartitionPath := by
  exact ⟨gluePartitionPath p, gluePartitionPath_cadlag hp⟩

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem reconstructGlobalPartitionPath_apply
    (p : XiInfinitePathSpace) (hp : CoherentPartitionPathFamily p)
    (h : ℕ) (t : ℝ≥0) (ht : (t : ℝ) ≤ xiIntegerHorizon h) :
    (reconstructGlobalPartitionPath p hp).val t = p h ⟨t, t.property, ht⟩ :=
  gluePartitionPath_eq hp h t ht

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem globalPartitionRestrictions_reconstruct
    (p : XiInfinitePathSpace) (hp : CoherentPartitionPathFamily p) :
    globalPartitionRestrictions (reconstructGlobalPartitionPath p hp) = p := by
  funext h
  apply Rhone.MarkovChain.External.RandomTrees.Skorokhod.ext
  intro t
  exact reconstructGlobalPartitionPath_apply p hp h ⟨t, t.property.1⟩ t.property.2

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem injective_globalPartitionRestrictions : Function.Injective globalPartitionRestrictions :=
  fun f g h => GlobalPartitionPath.ext (funext fun t => by
    let j := timeHorizon t
    let s : Set.Icc (0 : ℝ) (xiIntegerHorizon j) := ⟨t, t.property, (time_lt_timeHorizon t).le⟩
    exact congrArg (fun q : XiInfinitePathSpace => q j s) h)

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
noncomputable instance globalPartitionPathTopology : TopologicalSpace GlobalPartitionPath :=
  TopologicalSpace.induced globalPartitionRestrictions inferInstance

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
noncomputable instance globalPartitionPathMeasurableSpace : MeasurableSpace GlobalPartitionPath :=
  borel _

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
instance globalPartitionPathBorelSpace : BorelSpace GlobalPartitionPath :=
  ⟨rfl⟩

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem isEmbedding_globalPartitionRestrictions : IsEmbedding globalPartitionRestrictions :=
  ⟨⟨rfl⟩, injective_globalPartitionRestrictions⟩

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
noncomputable def globalPartitionPathHomeomorph :
    GlobalPartitionPath ≃ₜ {p : XiInfinitePathSpace // CoherentPartitionPathFamily p} where
  toFun f := ⟨globalPartitionRestrictions f, coherent_globalPartitionRestrictions f⟩
  invFun p := reconstructGlobalPartitionPath p.val p.property
  left_inv f := injective_globalPartitionRestrictions (globalPartitionRestrictions_reconstruct _ _)
  right_inv p := Subtype.ext (globalPartitionRestrictions_reconstruct _ _)
  continuous_toFun := isEmbedding_globalPartitionRestrictions.continuous.subtype_mk _
  continuous_invFun := by
    apply isEmbedding_globalPartitionRestrictions.isInducing.continuous_iff.mpr
    have h : globalPartitionRestrictions ∘
        (fun p : {p : XiInfinitePathSpace // CoherentPartitionPathFamily p} =>
          reconstructGlobalPartitionPath p.val p.property) = Subtype.val :=
      funext fun p => globalPartitionRestrictions_reconstruct _ _
    rw [h]
    exact continuous_subtype_val

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem measurable_reconstructGlobalPartitionPath :
    let : MeasurableSpace XiInfinitePathSpace := borel _
    Measurable (fun p : {p : XiInfinitePathSpace // CoherentPartitionPathFamily p} =>
      reconstructGlobalPartitionPath p.val p.property) := by
  let : MeasurableSpace XiInfinitePathSpace := borel _
  let : BorelSpace XiInfinitePathSpace := ⟨rfl⟩
  exact globalPartitionPathHomeomorph.symm.continuous.measurable

end Rhone.Coalescent.ExchangeablePartition
