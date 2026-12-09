/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Pedigree.AnnealedJ1
public import Rhone.Coalescent.Pedigree.ScoreTransfer
public import Rhone.Coalescent.Pedigree.PedigreeWeakInProbability

/-! # Quenched Mendelian sample laws on compact Skorokhod windows -/

@[expose] public section

namespace Rhone.Coalescent.PedigreeConditioning

open MeasureTheory Filter Topology Rhone.MarkovChain Finset
open External.RandomTrees.Skorokhod
open scoped BoundedContinuousFunction

variable {A : Type*} [Fintype A] [DecidableEq A]

variable [MeasurableSpace (MendelPartition A)]

theorem measurable_kerPartitionTrace [DiscreteMeasurableSpace (MendelPartition A)]
    (m : ℕ) :
    Measurable (fun (w : ℕ → A → GeneSlot (MendelKingmanPop A m)) n => kerPartition (w n)) :=
  Measurable.of_eval fun n =>
    (Measurable.of_discrete (f := kerPartition)).comp (measurable_pi_apply n)

private theorem map_mendelAnnealed_kerPartitionTrace [DiscreteMeasurableSpace (MendelPartition A)]
    (m : ℕ)
    (x : A → GeneSlot (MendelKingmanPop A m)) (hx : Function.Injective x) :
    ((mendelAnnealedSampleChain (MendelKingmanPop A m) A).pathLaw x).map
        (fun w n => kerPartition (w n)) =
      (mendelKingmanWFChain A m).pathLaw ⊥ := by
  have hN : 2 * Fintype.card (MendelKingmanPop A m) = 2 * (m + Fintype.card A + 1) :=
    congrArg (fun r : ℕ => 2 * r) (Fintype.card_fin _)
  have hn : Fintype.card A ≤ 2 * (m + Fintype.card A + 1) := by omega
  have hm : Fintype.card A ≤ 2 * Fintype.card (MendelKingmanPop A m) := hN.symm ▸ hn
  have hl := mendelAnnealedSampleChain_lumps_wf (I := MendelKingmanPop A m) (A := A) hm
  calc
    _ = ((wfModel (2 * Fintype.card (MendelKingmanPop A m))).ancestralChain A hm).pathLaw
        (kerPartition x) := hl.map_pathLaw x
    _ = _ := by
      rw [wfAncestralChain_congr hN hm hn, kerPartition_eq_bot_of_injective _ hx]
      rfl

private noncomputable def mendelGridPrefixLength (T : ℝ) (m : ℕ) :=
  ⌊T / mendelKingmanStep A m⌋₊ + 1

omit [DecidableEq A] [MeasurableSpace (MendelPartition A)] in
private theorem mendelGridPrefixLength_le {T : ℝ} (hT : 0 < T) (m : ℕ) :
    (mendelGridPrefixLength (A := A) T m : ℝ) ≤
      (2 * T + 1) * (Fintype.card (MendelKingmanPop A m) : ℝ) := by
  let M := m + Fintype.card A + 1
  have hM : 1 ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by dsimp [M]; omega)
  have hCard : Fintype.card (MendelKingmanPop A m) = M := Fintype.card_fin _
  have hScale : T / mendelKingmanStep A m = T * (2 * (M : ℝ)) := by
    rw [mendelKingmanStep, one_div, div_inv_eq_mul, Nat.cast_mul]
    norm_num [M]
  simp only [mendelGridPrefixLength, hScale, Nat.cast_add, Nat.cast_one, hCard]
  have hFloor := Nat.floor_le (show 0 ≤ T * (2 * (M : ℝ)) by positivity)
  nlinarith

variable [MetricSpace (MendelPartition A)] [SecondCountableTopology (MendelPartition A)]
  [DiscreteMeasurableSpace (MendelPartition A)]
  [BorelSpace (MendelPartition A)]
  {T : ℝ} [MeasurableSpace (D T (MendelPartition A))] [BorelSpace (D T (MendelPartition A))]

noncomputable def mendelQuenchedGridPathLaw (hT : 0 < T) (m : ℕ)
    (x : A → GeneSlot (MendelKingmanPop A m)) (G : ℕ → PedigreeLayer (MendelKingmanPop A m)) :
    ProbabilityMeasure (D T (MendelPartition A)) :=
  let f (w : ℕ → A → GeneSlot (MendelKingmanPop A m)) :=
    integerGridPath (mendelKingmanStep A m) hT (fun n => kerPartition (w n))
  letI := isProbabilityMeasure_mendelSamplePathLaw G 0 x
  ⟨(mendelSamplePathLaw G 0 x).map f,
    (Measure.isProbabilityMeasure_map_iff
      ((measurable_integerGridPath (mendelKingmanStep A m) hT).comp
        (measurable_kerPartitionTrace m)).aemeasurable).2 inferInstance⟩

noncomputable def mendelKingmanCompactLaw (hT : 0 < T) :
    ProbabilityMeasure (D T (MendelPartition A)) :=
  ⟨((partitionChain A).jumpHoldLaw ⊥).map ((partitionChain A).uncappedJumpHoldPath hT id),
    (Measure.isProbabilityMeasure_map_iff
      ((partitionChain A).measurable_uncappedJumpHoldPath hT id).aemeasurable).2 inferInstance⟩

private noncomputable def mendelGridPrefixScore (hT : 0 < T) (φ : D T (MendelPartition A) →ᵇ ℝ)
    (m : ℕ) (z : Fin (mendelGridPrefixLength (A := A) T m) → Setoid A) : ℝ :=
  φ (integerGridPath (mendelKingmanStep A m) hT (fun n =>
    if hn : n < mendelGridPrefixLength (A := A) T m then partitionOfSetoid (z ⟨n, hn⟩) else ⊥))

omit [MeasurableSpace (MendelPartition A)] [SecondCountableTopology (MendelPartition A)]
  [DiscreteMeasurableSpace (MendelPartition A)] [BorelSpace (MendelPartition A)]
  [MeasurableSpace (D T (MendelPartition A))] [BorelSpace (D T (MendelPartition A))] in
private theorem mendelPrefixScore_grid (hT : 0 < T) (φ : D T (MendelPartition A) →ᵇ ℝ) (m : ℕ)
    (w : ℕ → A → GeneSlot (MendelKingmanPop A m)) :
    mendelPrefixScore (mendelGridPrefixScore hT φ m) w =
      φ (integerGridPath (mendelKingmanStep A m) hT (fun n => kerPartition (w n))) := by
  unfold mendelPrefixScore mendelGridPrefixScore integerGridPath
  congr 2
  funext i
  exact (dite_eq_left i.isLt).trans (partitionOfSetoid_ker (w i.val))

theorem tendsto_mendelQuenchedCompact_integral_in_probability_of_mem_Icc
    (hT : 0 < T) (x : (m : ℕ) → A → GeneSlot (MendelKingmanPop A m))
    (hx : ∀ m, Function.Injective (x m)) (φ : D T (MendelPartition A) →ᵇ ℝ)
    (hφ : ∀ w, φ w ∈ Set.Icc 0 1) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun m => (mendelPedigreeLaw (MendelKingmanPop A m)).real {G | ε ≤
      |(∫ w, φ w ∂(mendelQuenchedGridPathLaw hT m (x m) G : Measure _)) -
        ∫ w, φ w ∂(mendelKingmanCompactLaw (A := A) hT : Measure _)|}) atTop (𝓝 0) := by
  let g := mendelGridPrefixScore hT φ
  have hg (m : ℕ) (z : Fin (mendelGridPrefixLength (A := A) T m) → Setoid A) :
      g m z ∈ Set.Icc 0 1 := hφ _
  have hGrow : Tendsto (fun m : ℕ => m + Fintype.card A + 1) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun m => by dsimp [id]; omega) tendsto_id
  have hPop : Tendsto (fun m => (Fintype.card (MendelKingmanPop A m) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (hGrow.congr (fun m => (Fintype.card_fin _).symm))
  have hVar := tendsto_variance_mendelQuenchedPrefixScore_zero (MendelKingmanPop A) hPop x hx
    (mendelGridPrefixLength (A := A) T) (2 * T + 1) (mendelGridPrefixLength_le hT) g hg
  have hGrid (m : ℕ) :=
    measurable_integerGridPath (S := MendelPartition A) (mendelKingmanStep A m) hT
  have hScore (m : ℕ) (G : ℕ → PedigreeLayer (MendelKingmanPop A m)) :
      mendelQuenchedPrefixScore (x m) (g m) G =
        ∫ w, φ w ∂(mendelQuenchedGridPathLaw hT m (x m) G : Measure _) := by
    rw [mendelQuenchedPrefixScore_eq_integral]
    change (∫ w, mendelPrefixScore (g m) w ∂mendelSamplePathLaw G 0 (x m)) =
      ∫ w, φ w ∂((mendelSamplePathLaw G 0 (x m)).map
        (fun w => integerGridPath (mendelKingmanStep A m) hT (fun n => kerPartition (w n))))
    refine (integral_congr_ae (ae_of_all _ (mendelPrefixScore_grid hT φ m))).trans ?_
    exact (integral_map ((hGrid m).comp (measurable_kerPartitionTrace m)).aemeasurable
      φ.continuous.measurable.aestronglyMeasurable).symm
  have hMean (m : ℕ) :
      (∫ G, mendelQuenchedPrefixScore (x m) (g m) G ∂mendelPedigreeLaw (MendelKingmanPop A m)) =
        ∫ w, φ (integerGridPath (mendelKingmanStep A m) hT w)
          ∂(mendelKingmanWFChain A m).pathLaw ⊥ := by
    rw [integral_mendelQuenchedPrefixScore_eq_annealed (x m) (g m) (hg m),
      ← map_mendelAnnealed_kerPartitionTrace m (x m) (hx m)]
    refine (integral_congr_ae (ae_of_all _ (mendelPrefixScore_grid hT φ m))).trans ?_
    exact (integral_map (measurable_kerPartitionTrace m).aemeasurable
      (φ.continuous.measurable.comp (hGrid m)).aestronglyMeasurable).symm
  have hWeak := tendstoInDistribution_mendelKingmanWFGrid (A := A) hT
  have hInt := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    hWeak.forall_aemeasurable hWeak.aemeasurable_limit).mp hWeak φ
  let L := ∫ w, φ w ∂(mendelKingmanCompactLaw (A := A) hT : Measure _)
  have hAnnealed : Tendsto (fun m =>
      ∫ G, mendelQuenchedPrefixScore (x m) (g m) G ∂mendelPedigreeLaw (MendelKingmanPop A m))
      atTop (𝓝 L) := by
    have hL : L = ∫ p, φ ((partitionChain A).uncappedJumpHoldPath hT id p)
        ∂(partitionChain A).jumpHoldLaw ⊥ :=
      integral_map hWeak.aemeasurable_limit φ.continuous.measurable.aestronglyMeasurable
    rw [hL]
    exact hInt.congr fun m => (hMean m).symm
  have hLp (m : ℕ) :
      MemLp (mendelQuenchedPrefixScore (x m) (g m)) 2 (mendelPedigreeLaw (MendelKingmanPop A m)) :=
    memLp_of_bounded (ae_of_all _ (mendelQuenchedPrefixScore_mem_Icc (x m) (g m) (hg m)))
      (measurable_mendelQuenchedPrefixScore (x m) (g m)).aestronglyMeasurable 2
  have h := tendsto_measureReal_abs_sub_ge_zero_of_variance
    (fun m => mendelPedigreeLaw (MendelKingmanPop A m))
    (fun m => mendelQuenchedPrefixScore (x m) (g m))
    hLp hVar L hAnnealed ε hε
  apply h.congr
  intro m
  congr 1
  ext G
  simp only [Set.mem_ofPred_eq, hScore]
  rfl

theorem tendsto_mendelQuenchedCompact_in_probability
    (hT : 0 < T) (x : (m : ℕ) → A → GeneSlot (MendelKingmanPop A m))
    (hx : ∀ m, Function.Injective (x m))
    {U : Set (ProbabilityMeasure (D T (MendelPartition A)))}
    (hU : U ∈ 𝓝 (mendelKingmanCompactLaw (A := A) hT)) :
    Tendsto (fun m => (mendelPedigreeLaw (MendelKingmanPop A m)).real
      {G | mendelQuenchedGridPathLaw hT m (x m) G ∉ U}) atTop (𝓝 0) :=
  tendsto_measureReal_not_mem_weak_nhds_of_unit_tests
    (fun m => mendelPedigreeLaw (MendelKingmanPop A m))
    (fun m => mendelQuenchedGridPathLaw hT m (x m)) (mendelKingmanCompactLaw (A := A) hT)
    (tendsto_mendelQuenchedCompact_integral_in_probability_of_mem_Icc hT x hx) hU

end Rhone.Coalescent.PedigreeConditioning
