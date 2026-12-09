/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.ExchangeablePartition.FinitePartitionLimit
public import Mathlib.Topology.MetricSpace.PiNat
public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import Mathlib.Topology.Order.Cadlag

/-! # The compatible-prefix ultrametric on infinite partitions -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open Filter MeasureTheory Topology Set

local instance (n : ℕ) : TopologicalSpace (Setoid (Fin n)) := ⊥
local instance (n : ℕ) : DiscreteTopology (Setoid (Fin n)) := ⟨rfl⟩
local instance (n : ℕ) : DiscreteMeasurableSpace (Setoid (Fin n)) := ⟨fun _ => trivial⟩

/-- Source: berestycki2009, sec. 1.1, Definition 1.1. -/
def partitionPrefixes (p : EInf) : ∀ n, Setoid (Fin n) := fun n => restrictInf n p

/-- Source: berestycki2009, sec. 1.1, Definition 1.1. -/
theorem injective_partitionPrefixes : Function.Injective partitionPrefixes :=
  fun _ _ h => eq_ofCompatible fun n => congrFun h n

/-- Source: berestycki2009, sec. 1.1, Definition 1.1. -/
noncomputable scoped instance partitionPrefixMetricSpace : MetricSpace EInf :=
  MetricSpace.induced partitionPrefixes injective_partitionPrefixes
    (PiNat.metricSpace : MetricSpace (∀ n, Setoid (Fin n)))

private theorem inducing_partitionPrefixes : IsInducing partitionPrefixes := ⟨rfl⟩

private theorem closed_range_partitionPrefixes : IsClosed (range partitionPrefixes) := by
  have he :
      range partitionPrefixes =
        ⋂ m : ℕ, ⋂ n : ℕ, ⋂ h : m ≤ n, {p | restrictFinite h (p n) = p m} := by
    ext p
    simp only [mem_range, mem_iInter, mem_ofPred_eq]
    constructor
    · rintro ⟨q, rfl⟩
      exact fun _ _ h => restrictInf_restrictFinite h q
    · intro hp
      exact ⟨ofCompatible p hp, funext fun n => restrictInf_ofCompatible p hp n⟩
  rw [he]
  exact isClosed_iInter fun m => isClosed_iInter fun n => isClosed_iInter fun h =>
    isClosed_eq (continuous_of_discreteTopology.comp (continuous_apply n)) (continuous_apply m)

private theorem closedEmbedding_partitionPrefixes : IsClosedEmbedding partitionPrefixes :=
  ⟨⟨inducing_partitionPrefixes, injective_partitionPrefixes⟩, closed_range_partitionPrefixes⟩

/-- Source: berestycki2009, sec. 1.1, Definition 1.1. -/
scoped instance partitionPrefixCompactSpace : CompactSpace EInf :=
  closedEmbedding_partitionPrefixes.compactSpace

/-- Source: berestycki2009, sec. 1.1, Definition 1.1. -/
scoped instance partitionPrefixUltrametric : IsUltrametricDist EInf :=
  ⟨fun x y z => PiNat.dist_triangle_nonarch (partitionPrefixes x)
    (partitionPrefixes y) (partitionPrefixes z)⟩

/-- Source: berestycki2009, sec. 1.1, Definition 1.1. -/
theorem continuous_restrictInf (n : ℕ) : Continuous (restrictInf n) :=
  (continuous_apply n).comp inducing_partitionPrefixes.continuous

/-- Source: berestycki2009, sec. 1.1, Definition 1.1. -/
theorem dist_le_of_restrictInf_eq {p q : EInf} {n : ℕ}
    (h : restrictInf n p = restrictInf n q) : dist p q ≤ (1 / 2 : ℝ) ^ (n + 1) := by
  apply (PiNat.mem_cylinder_iff_dist_le (x := partitionPrefixes q)
    (y := partitionPrefixes p) (n := n + 1)).mp
  apply PiNat.mem_cylinder_iff.mpr
  intro m hm
  have hmn : m ≤ n := Nat.le_of_lt_succ hm
  exact (restrictInf_restrictFinite hmn p).symm.trans
    ((congrArg (restrictFinite hmn) h).trans (restrictInf_restrictFinite hmn q))

/-- Source: berestycki2009, sec. 1.1, Definition 1.1. -/
theorem restrictInf_eq_of_dist_lt {p q : EInf} {n : ℕ}
    (h : dist p q < (1 / 2 : ℝ) ^ n) : restrictInf n p = restrictInf n q :=
  PiNat.apply_eq_of_dist_lt (x := partitionPrefixes p) (y := partitionPrefixes q) h le_rfl

private theorem continuous_partition_encode : Continuous encode := by
  apply continuous_pi
  intro i
  let n := max i.1 i.2 + 1
  let x : Fin n := ⟨i.1, Nat.lt_succ_of_le (le_max_left _ _)⟩
  let y : Fin n := ⟨i.2, Nat.lt_succ_of_le (le_max_right _ _)⟩
  classical
  exact (continuous_of_discreteTopology : Continuous (fun r : Setoid (Fin n) =>
    decide (r.r x y))).comp (continuous_restrictInf n)

/-- Source: sauers2026_descent, “Descent/Coalescent/Encoding.lean: measurableSpace_EInf”. -/
noncomputable scoped instance partitionPrefixBorelSpace : BorelSpace EInf := by
  constructor
  apply le_antisymm
  · change (inferInstance : MeasurableSpace (ℕ × ℕ → Bool)).comap encode ≤ borel EInf
    rw [BorelSpace.measurable_eq (α := ℕ × ℕ → Bool)]
    exact continuous_partition_encode.borel_measurable.comap_le
  · have hm : Measurable partitionPrefixes := Measurable.of_eval measurable_restrictInf
    calc
      borel EInf = (borel (∀ n, Setoid (Fin n))).comap partitionPrefixes := borel_comap
      _ ≤ measurableSpace_EInf := by
        rw [← BorelSpace.measurable_eq (α := ∀ n, Setoid (Fin n))]
        exact hm.comap_le

/-- Source: berestycki2009, sec. 1.1, Definition 1.1. -/
@[instance_reducible]
noncomputable def extendPartitionPrefix (n : ℕ) (s : Setoid (Fin n)) : EInf :=
  Setoid.ker (fun i : ℕ => if hi : i < n then
    Sum.inl (Quotient.mk s ⟨i, hi⟩) else Sum.inr i)

/-- Source: berestycki2009, sec. 1.1, Definition 1.1. -/
theorem restrictInf_extendPartitionPrefix (n : ℕ) (s : Setoid (Fin n)) :
    restrictInf n (extendPartitionPrefix n s) = s := by
  apply Setoid.ext
  intro x y
  change (if h : x.val < n then Sum.inl (Quotient.mk s ⟨x.val, h⟩) else Sum.inr x.val) =
    (if h : y.val < n then Sum.inl (Quotient.mk s ⟨y.val, h⟩) else Sum.inr y.val) ↔ s.r x y
  simp only [dite_eq_left x.isLt, dite_eq_left y.isLt, Sum.inl.injEq, Quotient.eq]

/-- Source: berestycki2009, sec. 1.1, Definition 1.1. -/
theorem tendsto_partitionPrefix_iff {I : Type*} {l : Filter I} {f : I → EInf} {x : EInf} :
    Tendsto f l (𝓝 x) ↔ ∀ n, Tendsto (fun i => restrictInf n (f i)) l (𝓝 (restrictInf n x)) :=
  inducing_partitionPrefixes.tendsto_nhds_iff.trans tendsto_pi_nhds

/-- Source: berestycki2009, sec. 1.1, Definition 1.1. -/
theorem isCadlag_of_restrictInf {A : Type*} [TopologicalSpace A] [Preorder A] {f : A → EInf}
    (h : ∀ n, IsCadlag (restrictInf n ∘ f)) : IsCadlag f := by
  constructor
  · intro t
    exact tendsto_partitionPrefix_iff.mpr fun n => (h n).isRightContinuous t
  · intro t
    by_cases hb : (𝓝[<] t).NeBot
    · let : (𝓝[<] t).NeBot := hb
      choose u hu using fun n => (h n).tendsto_nhdsLT t
      have hlim : Tendsto (partitionPrefixes ∘ f) (𝓝[<] t) (𝓝 u) := tendsto_pi_nhds.mpr hu
      have hc : u ∈ range partitionPrefixes :=
        closed_range_partitionPrefixes.mem_of_tendsto hlim
          (Eventually.of_forall fun i => mem_range_self (f i))
      obtain ⟨q, hq⟩ := hc
      exact ⟨q, inducing_partitionPrefixes.tendsto_nhds_iff.mpr (hq ▸ hlim)⟩
    · rw [Filter.not_neBot] at hb
      exact ⟨f t, hb.symm ▸ tendsto_bot⟩

end Rhone.Coalescent.ExchangeablePartition
