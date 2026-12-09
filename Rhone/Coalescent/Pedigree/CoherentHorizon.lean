/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Pedigree.JointAlmostSure
public import Rhone.MarkovChain.PathConvergence.JointHorizonLawDetermination

/-! # Weak convergence within coherent horizon families -/

@[expose] public section

namespace Rhone.MarkovChain

open MeasureTheory Filter Topology
open External.RandomTrees.Skorokhod

theorem measurableSet_sameHorizonOverlap
    {S : Type*} [MetricSpace S] [Finite S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (T : ℕ → ℝ) (hT : ∀ n, 0 ≤ T n) (hMono : Monotone T)
    [MeasurableSpace (∀ n, D (T n) S)] [BorelSpace (∀ n, D (T n) S)] :
    MeasurableSet {f : ∀ n, D (T n) S | SameHorizonOverlap f} := by
  let Q := {p : ℕ × ℕ // p.1 ≤ p.2}
  let cut (p : Q) := SkorokhodEvalIndex (T p.val.1)
  let z (p : Q) (j : cut p) := skorokhodEvalTime (hT p.val.1) j
  let A (p : Q) (j : cut p) (f : ∀ n, D (T n) S) := f p.val.1 (z p j)
  let B (p : Q) (j : cut p) (f : ∀ n, D (T n) S) :=
    f p.val.2 (liftSkorokhodTime (hMono p.property) (z p j))
  have hEq : {f : ∀ n, D (T n) S | SameHorizonOverlap f} =
      ⋂ p : Q, ⋂ j : cut p, {f | A p j f = B p j f} := by
    ext f
    constructor
    · intro hf
      exact Set.mem_iInter.mpr fun p => Set.mem_iInter.mpr fun j =>
        hf p.val.1 p.val.2 (z p j) (liftSkorokhodTime (hMono p.property) (z p j)) rfl
    · intro hf n m t u htu
      have hrestrict {n m : ℕ} (hn : n ≤ m) :
          f n = skorokhodHorizonRestrict (hMono hn) (f m) := by
        let p : Q := ⟨(n, m), hn⟩
        apply injective_skorokhodEvalCoordinates (hT n)
        funext j
        rw [skorokhodEvalCoordinates, skorokhodEvalCoordinates, skorokhodHorizonRestrict_apply]
        exact Set.mem_iInter.mp (Set.mem_iInter.mp hf p) j
      rcases le_total n m with h | h
      · rw [hrestrict h, skorokhodHorizonRestrict_apply]
        exact congrArg (f m) (Subtype.ext htu)
      · rw [hrestrict h, skorokhodHorizonRestrict_apply]
        exact congrArg (f n) (Subtype.ext htu)
  rw [hEq]
  apply MeasurableSet.iInter
  intro p
  apply MeasurableSet.iInter
  intro j
  let : ∀ n, MeasurableSpace (D (T n) S) := fun _ => borel _
  let : ∀ n, BorelSpace (D (T n) S) := fun _ => ⟨rfl⟩
  exact measurableSet_eq_fun
    ((measurable_skorokhod_eval_finite (z p j)).comp (continuous_apply p.val.1).measurable)
    ((measurable_skorokhod_eval_finite (liftSkorokhodTime (hMono p.property) (z p j))).comp
      (continuous_apply p.val.2).measurable)

noncomputable def liftProbabilityMeasureToSupport
    {E : Type*} [MeasurableSpace E] {K : Set E} (hK : MeasurableSet K)
    (ν : ProbabilityMeasure E) (hν : ∀ᵐ w ∂(ν : Measure E), w ∈ K) :
    ProbabilityMeasure K :=
  ⟨(ν : Measure E).comap Subtype.val, ⟨by
    rw [(MeasurableEmbedding.subtype_coe hK).comap_apply, Set.image_univ, Subtype.range_coe]
    have hz : (ν : Measure E) Kᶜ = 0 := by rw [ae_iff] at hν; exact hν
    simpa only [hz, add_zero, measure_univ] using
      measure_add_measure_compl (μ := (ν : Measure E)) hK⟩⟩

theorem tendsto_liftProbabilityMeasureToSupport
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [HasOuterApproxClosed E] {K : Set E} (hK : MeasurableSet K)
    {ν : ℕ → ProbabilityMeasure E} {ν₀ : ProbabilityMeasure E}
    (hν : ∀ n, ∀ᵐ w ∂(ν n : Measure E), w ∈ K)
    (hν₀ : ∀ᵐ w ∂(ν₀ : Measure E), w ∈ K)
    (h : Tendsto ν atTop (𝓝 ν₀)) :
    Tendsto (fun n => liftProbabilityMeasureToSupport hK (ν n) (hν n)) atTop
      (𝓝 (liftProbabilityMeasureToSupport hK ν₀ hν₀)) := by
  apply tendsto_of_forall_isOpen_le_liminf'
  intro V hV
  obtain ⟨U, hU, rfl⟩ := isOpen_induced_iff.mp hV
  have hMeasure (ρ : ProbabilityMeasure E) (hρ : ∀ᵐ w ∂(ρ : Measure E), w ∈ K) :
      (liftProbabilityMeasureToSupport hK ρ hρ : Measure K) (Subtype.val ⁻¹' U) =
        (ρ : Measure E) U := by
    change (Measure.comap Subtype.val (ρ : Measure E)) (Subtype.val ⁻¹' U) = _
    rw [(MeasurableEmbedding.subtype_coe hK).comap_apply, Set.image_preimage_eq_inter_range,
      Subtype.range_coe]
    apply measure_congr
    filter_upwards [hρ] with w hw
    exact propext ⟨And.left, fun hu => ⟨hu, hw⟩⟩
  simp_rw [hMeasure]
  exact ProbabilityMeasure.le_liminf_measure_open_of_tendsto h hU

end Rhone.MarkovChain

namespace Rhone.Coalescent.PedigreeConditioning

open MeasureTheory Filter Topology Rhone.MarkovChain
open External.RandomTrees.Skorokhod

abbrev mendelIntegerHorizon (n : ℕ) : ℝ := (n : ℝ) + 1

theorem mendelIntegerHorizon_pos (n : ℕ) : 0 < mendelIntegerHorizon n := by
  unfold mendelIntegerHorizon
  positivity

theorem monotone_mendelIntegerHorizon : Monotone mendelIntegerHorizon := by
  intro x y h
  have hr : (x : ℝ) ≤ y := Nat.cast_le.mpr h
  dsimp [mendelIntegerHorizon]
  linarith

variable {A : Type*} [Fintype A] [DecidableEq A]
  [MetricSpace (MendelPartition A)] [SecondCountableTopology (MendelPartition A)]
  [MeasurableSpace (MendelPartition A)] [DiscreteMeasurableSpace (MendelPartition A)]
  [BorelSpace (MendelPartition A)]
  [MeasurableSpace (∀ n, D (mendelIntegerHorizon n) (MendelPartition A))]
  [BorelSpace (∀ n, D (mendelIntegerHorizon n) (MendelPartition A))]

abbrev MendelCoherentHorizonPath (A : Type*) [Fintype A] [DecidableEq A]
    [TopologicalSpace (MendelPartition A)] :=
  {v : ∀ n, D (mendelIntegerHorizon n) (MendelPartition A) // SameHorizonOverlap v}

omit [SecondCountableTopology (MendelPartition A)] [BorelSpace (MendelPartition A)] in
theorem measurableSet_mendelCoherentHorizonPath :
    MeasurableSet {v : ∀ n, D (mendelIntegerHorizon n) (MendelPartition A) |
      SameHorizonOverlap v} :=
  measurableSet_sameHorizonOverlap mendelIntegerHorizon
    (fun n => (mendelIntegerHorizon_pos n).le) monotone_mendelIntegerHorizon

theorem ae_mendelQuenchedJointGridPathLaw_overlap (m : ℕ)
    (x : A → GeneSlot (MendelKingmanPop A m)) (G : ℕ → PedigreeLayer (MendelKingmanPop A m)) :
    ∀ᵐ v ∂(mendelQuenchedJointGridPathLaw mendelIntegerHorizon mendelIntegerHorizon_pos m x G :
        Measure (∀ n, D (mendelIntegerHorizon n) (MendelPartition A))), SameHorizonOverlap v := by
  let f (w : ℕ → A → GeneSlot (MendelKingmanPop A m)) (n : ℕ) :=
    integerGridPath (mendelKingmanStep A m) (mendelIntegerHorizon_pos n)
      (fun j => kerPartition (w j))
  have hf : Measurable f := by
    rw [BorelSpace.measurable_eq (α := ∀ n, D (mendelIntegerHorizon n) (MendelPartition A))]
    exact (measurable_integerGridPath_family mendelIntegerHorizon mendelIntegerHorizon_pos
      (mendelKingmanStep A m) id measurable_id).comp (measurable_kerPartitionTrace m)
  change ∀ᵐ v ∂(mendelSamplePathLaw G 0 x).map f, SameHorizonOverlap v
  refine (ae_map_iff hf.aemeasurable measurableSet_mendelCoherentHorizonPath).mpr ?_
  exact Eventually.of_forall fun w h j s t hst =>
    mendel_grid_paths_agree_on_overlap mendelIntegerHorizon mendelIntegerHorizon_pos
      m (fun n => kerPartition (w n)) h j s t hst

theorem ae_mendelKingmanJointCompactLaw_overlap :
    ∀ᵐ v ∂(mendelKingmanJointCompactLaw (A := A) mendelIntegerHorizon mendelIntegerHorizon_pos :
        Measure (∀ n, D (mendelIntegerHorizon n) (MendelPartition A))), SameHorizonOverlap v := by
  let f (w : (ℕ → MendelPartition A) × (ℕ → ℝ)) (n : ℕ) :=
    (partitionChain A).uncappedJumpHoldPath (mendelIntegerHorizon_pos n) id w
  have hf : Measurable f := by
    rw [BorelSpace.measurable_eq (α := ∀ n, D (mendelIntegerHorizon n) (MendelPartition A))]
    exact (partitionChain A).measurable_uncappedJumpHoldPath_family
      mendelIntegerHorizon mendelIntegerHorizon_pos id
  change ∀ᵐ v ∂((partitionChain A).jumpHoldLaw ⊥).map f, SameHorizonOverlap v
  exact (ae_map_iff hf.aemeasurable measurableSet_mendelCoherentHorizonPath).mpr
    (ae_mendel_kingman_paths_agree_on_overlap mendelIntegerHorizon mendelIntegerHorizon_pos)

noncomputable def mendelQuenchedCoherentPathLaw (m : ℕ)
    (x : A → GeneSlot (MendelKingmanPop A m)) (G : ℕ → PedigreeLayer (MendelKingmanPop A m)) :
    ProbabilityMeasure (MendelCoherentHorizonPath A) :=
  liftProbabilityMeasureToSupport measurableSet_mendelCoherentHorizonPath
    (mendelQuenchedJointGridPathLaw mendelIntegerHorizon mendelIntegerHorizon_pos m x G)
    (ae_mendelQuenchedJointGridPathLaw_overlap m x G)

noncomputable def mendelKingmanCoherentPathLaw : ProbabilityMeasure (MendelCoherentHorizonPath A) :=
  liftProbabilityMeasureToSupport measurableSet_mendelCoherentHorizonPath
    (mendelKingmanJointCompactLaw (A := A) mendelIntegerHorizon mendelIntegerHorizon_pos)
    ae_mendelKingmanJointCompactLaw_overlap

theorem ae_tendsto_mendelQuenchedCoherentPath_of_summable
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (p : ℕ → ℕ)
    (hp : Summable (fun n => 1 / (Fintype.card (MendelKingmanPop A (p n)) : ℝ)))
    (x : (n : ℕ) → A → GeneSlot (MendelKingmanPop A (p n)))
    (hx : ∀ n, Function.Injective (x n))
    (G : (n : ℕ) → Ω → ℕ → PedigreeLayer (MendelKingmanPop A (p n)))
    (hG : ∀ n, Measurable (G n))
    (hLaw : ∀ n, μ.map (G n) = mendelPedigreeLaw (MendelKingmanPop A (p n))) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => mendelQuenchedCoherentPathLaw (p n) (x n) (G n ω))
      atTop (𝓝 (mendelKingmanCoherentPathLaw (A := A))) := by
  filter_upwards [ae_tendsto_mendelQuenchedJoint_of_summable mendelIntegerHorizon
    mendelIntegerHorizon_pos μ p hp x hx G hG hLaw] with ω hω
  exact tendsto_liftProbabilityMeasureToSupport measurableSet_mendelCoherentHorizonPath
    (fun n => ae_mendelQuenchedJointGridPathLaw_overlap (p n) (x n) (G n ω))
    ae_mendelKingmanJointCompactLaw_overlap hω

end Rhone.Coalescent.PedigreeConditioning
