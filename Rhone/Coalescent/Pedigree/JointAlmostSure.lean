/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Pedigree.JointBounded
public import Rhone.Coalescent.ExchangeablePartition.WeakCountableHorizons

/-! # Almost-sure joint weak limits on countably many compact horizons -/

@[expose] public section

namespace Rhone.Coalescent.PedigreeConditioning

open MeasureTheory Filter Topology TopologicalSpace Rhone.MarkovChain
open External.RandomTrees.Skorokhod

variable {A : Type*} [Fintype A] [DecidableEq A]
  [MetricSpace (MendelPartition A)] [SecondCountableTopology (MendelPartition A)]
  [MeasurableSpace (MendelPartition A)] [DiscreteMeasurableSpace (MendelPartition A)]
  [BorelSpace (MendelPartition A)]
  {H : Type*} [Countable H] (T : H → ℝ) (hT : ∀ h, 0 < T h)
  [MeasurableSpace (∀ h, D (T h) (MendelPartition A))]
  [BorelSpace (∀ h, D (T h) (MendelPartition A))]

theorem ae_tendsto_mendelQuenchedJoint_of_summable
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (p : ℕ → ℕ)
    (hp : Summable (fun n => 1 / (Fintype.card (MendelKingmanPop A (p n)) : ℝ)))
    (x : (n : ℕ) → A → GeneSlot (MendelKingmanPop A (p n)))
    (hx : ∀ n, Function.Injective (x n))
    (G : (n : ℕ) → Ω → ℕ → PedigreeLayer (MendelKingmanPop A (p n)))
    (hG : ∀ n, Measurable (G n))
    (hLaw : ∀ n, μ.map (G n) = mendelPedigreeLaw (MendelKingmanPop A (p n))) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => mendelQuenchedJointGridPathLaw T hT (p n) (x n) (G n ω))
      atTop (𝓝 (mendelKingmanJointCompactLaw (A := A) T hT)) := by
  classical
  let τ (j : ℕ) := (j : ℝ) + 1
  have hτ (j : ℕ) : 0 < τ j := by dsimp [τ]; positivity
  let : ∀ j, MeasurableSpace (D (τ j) (MendelPartition A)) := fun _ => borel _
  let : ∀ j, BorelSpace (D (τ j) (MendelPartition A)) := fun _ => ⟨rfl⟩
  have hAll := ae_tendsto_mendelQuenchedCompact_all_horizons_of_summable τ hτ
    μ p hp x hx G hG hLaw
  filter_upwards [hAll] with ω hω
  let K := Set.univ.pi fun h => closure (finiteMeshPaths (T h) (MendelPartition A))
  let P (h : H) := ↥(closure (finiteMeshPaths (T h) (MendelPartition A)))
  let : ∀ h, SeparableSpace (P h) := fun h =>
    (isSeparable_finiteMeshPaths (S := MendelPartition A) (T h)).closure.separableSpace
  let : ∀ h, SecondCountableTopology (P h) := fun _ =>
    UniformSpace.secondCountable_of_separable _
  let I (v : ∀ h, P h) (h : H) : D (T h) (MendelPartition A) := (v h).val
  have hI : Continuous I := continuous_pi fun h =>
    continuous_subtype_val.comp (continuous_apply h)
  have hKI : Set.range I = K := by
    ext v
    exact ⟨fun ⟨w, hw⟩ h _ => hw ▸ (w h).property,
      fun hv => ⟨fun h => ⟨v h, hv h (Set.mem_univ h)⟩, rfl⟩⟩
  have hL (V : Set (∀ h, D (T h) (MendelPartition A))) :
      IsOpen V → IsLindelof (V ∩ K) := by
    intro _
    have hi : IsLindelof (I ⁻¹' V) := HereditarilyLindelofSpace.isLindelof _
    simpa only [Set.image_preimage_eq_inter_range, hKI] using hi.image hI
  let R : RateChain (MendelPartition A) := partitionChain A
  let Z (w : (ℕ → MendelPartition A) × (ℕ → ℝ)) (h : H) :=
    R.uncappedJumpHoldPath (hT h) id w
  have hZ : Measurable Z := by
    rw [BorelSpace.measurable_eq (α := ∀ h, D (T h) (MendelPartition A))]
    exact R.measurable_uncappedJumpHoldPath_family T hT id
  have hK : ∀ᵐ v ∂(mendelKingmanJointCompactLaw (A := A) T hT : Measure _), v ∈ K := by
    have hKm : MeasurableSet K := by
      apply (isClosed_set_pi fun _ _ => isClosed_closure).measurableSet
    change ∀ᵐ v ∂(R.jumpHoldLaw ⊥).map Z, v ∈ K
    apply (ae_map_iff hZ.aemeasurable hKm).mpr
    apply Eventually.of_forall
    intro w h _
    apply subset_closure
    change R.uncappedJumpHoldPath (hT h) id w ∈ finiteMeshPaths (T h) (MendelPartition A)
    rw [RateChain.uncappedJumpHoldPath]
    exact finiteArrivalPath_mem_finiteMeshPaths (hT h) _ _
  apply tendsto_probabilityMeasure_pi_of_finset_projections _ _ K hK hL
  intro s
  let : MeasurableSpace (∀ j : s, D (T j.val) (MendelPartition A)) := borel _
  let : BorelSpace (∀ j : s, D (T j.val) (MendelPartition A)) := ⟨rfl⟩
  let q (v : ∀ h, D (T h) (MendelPartition A)) (j : s) := v j.val
  have hq : Continuous q := continuous_pi fun j => continuous_apply j.val
  let k : ℕ := s.sup (fun h => ⌈T h⌉₊)
  have hk (j : s) : T j.val < τ k := by
    have ha : T j.val ≤ (⌈T j.val⌉₊ : ℝ) := Nat.le_ceil _
    have hb : ⌈T j.val⌉₊ ≤ k := Finset.le_sup (f := fun h => ⌈T h⌉₊) j.property
    have hb' : (⌈T j.val⌉₊ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hb
    dsimp [τ]
    linarith
  have hFin := tendsto_mendelQuenchedJoint_of_larger_horizon (fun j : s => T j.val)
    (fun j => hT j.val) (hτ k) hk p x (fun n => G n ω) (hω k)
  have hEq (n : ℕ) :
      (mendelQuenchedJointGridPathLaw T hT (p n) (x n) (G n ω)).map q =
        mendelQuenchedJointGridPathLaw (fun j : s => T j.val) (fun j => hT j.val)
          (p n) (x n) (G n ω) := by
    let f (w : ℕ → A → GeneSlot (MendelKingmanPop A (p n))) (h : H) :=
      integerGridPath (mendelKingmanStep A (p n)) (hT h) (fun j => kerPartition (w j))
    have hf : Measurable f := by
      rw [BorelSpace.measurable_eq (α := ∀ h, D (T h) (MendelPartition A))]
      exact (measurable_integerGridPath_family T hT (mendelKingmanStep A (p n))
        id measurable_id).comp (measurable_kerPartitionTrace (p n))
    apply Subtype.ext
    change ((mendelSamplePathLaw (G n ω) 0 (x n)).map f).map q =
      (mendelSamplePathLaw (G n ω) 0 (x n)).map (q ∘ f)
    exact Measure.map_map hq.measurable hf
  have hEq₀ : (mendelKingmanJointCompactLaw (A := A) T hT).map q =
      mendelKingmanJointCompactLaw (A := A) (fun j : s => T j.val) (fun j => hT j.val) := by
    apply Subtype.ext
    change ((R.jumpHoldLaw ⊥).map Z).map q = (R.jumpHoldLaw ⊥).map (q ∘ Z)
    exact Measure.map_map hq.measurable hZ
  change Tendsto (fun n => (mendelQuenchedJointGridPathLaw T hT (p n) (x n) (G n ω)).map q)
    atTop (𝓝 ((mendelKingmanJointCompactLaw (A := A) T hT).map q))
  simpa only [hEq, hEq₀] using hFin

end Rhone.Coalescent.PedigreeConditioning
