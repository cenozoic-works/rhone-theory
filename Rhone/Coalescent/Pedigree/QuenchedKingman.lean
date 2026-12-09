/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Pedigree.QuenchedTransfer
public import Rhone.Coalescent.Pedigree.WrightFisher
public import Rhone.Coalescent.ScalingLimits.WrightFisherGenealogyFiniteDim
public import Rhone.Coalescent.KingmanRestriction

/-! # Quenched finite-dimensional Kingman convergence for diploid Mendelian samples -/

@[expose] public section

namespace Rhone.Coalescent.PedigreeConditioning

open MeasureTheory Filter Topology Rhone.MarkovChain Finset

variable {A : Type*} [Fintype A] [DecidableEq A]

open scoped Classical in
noncomputable def partitionOfSetoid (R : Setoid A) : Finpartition (univ : Finset A) :=
  Finpartition.ofSetoid R

theorem partitionOfSetoid_ker {V : Type*} [DecidableEq V] (x : A → V) :
    partitionOfSetoid (Setoid.ker x) = kerPartition x := by
  apply finpartition_eq_of_mem_part_iff
  intro a b
  have ho : b ∈ (partitionOfSetoid (Setoid.ker x)).part a ↔ x a = x b :=
    @Finpartition.mem_part_ofSetoid_iff_rel A _ a _ (Setoid.ker x) (Classical.decRel _) b
  exact ho.trans (mem_part_kerPartition x).symm

theorem kerPartition_eq_bot_of_injective {V : Type*} [DecidableEq V]
    (x : A → V) (hx : Function.Injective x) :
    kerPartition x = (⊥ : Finpartition (univ : Finset A)) := by
  apply finpartition_eq_of_mem_part_iff
  intro a b
  rw [mem_part_kerPartition, hx.eq_iff, Rhone.Coalescent.part_bot]
  simp [eq_comm]

abbrev MendelKingmanPop (A : Type*) [Fintype A] (m : ℕ) := Fin (m + Fintype.card A + 1)

noncomputable def mendelKingmanObservationGeneration (A : Type*) [Fintype A] (m : ℕ)
    (t : ℝ) : ℕ :=
  ⌊t * ((2 * (m + Fintype.card A + 1) : ℕ) : ℝ)⌋₊

theorem wfAncestralChain_congr {n n' : ℕ} (h : n = n')
    (hn : Fintype.card A ≤ n) (hn' : Fintype.card A ≤ n') :
    (wfModel n).ancestralChain A hn = (wfModel n').ancestralChain A hn' := by
  subst n'
  rfl

theorem tendsto_mendelQuenchedKingman_fdd_in_probability
    [MeasurableSpace (Finpartition (univ : Finset A))]
    [DiscreteMeasurableSpace (Finpartition (univ : Finset A))]
    {k : ℕ} (t : Fin k → ℝ) (ht : Monotone t) (h0 : ∀ i, 0 ≤ t i)
    (x : (m : ℕ) → A → GeneSlot (MendelKingmanPop A m))
    (hx : ∀ m, Function.Injective (x m))
    (y : Fin k → Finpartition (univ : Finset A)) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun m => (mendelPedigreeLaw (MendelKingmanPop A m)).real {G |
      ε ≤ |(mendelSamplePathLaw G 0 (x m)).real
        {w | ∀ i, kerPartition (w (mendelKingmanObservationGeneration A m (t i))) = y i} -
        ((partitionChain A).fdd ⊥ t {y}).toReal|}) atTop (𝓝 0) := by
  classical
  let I (m : ℕ) := MendelKingmanPop A m
  let M (m : ℕ) := m + Fintype.card A + 1
  let K (m : ℕ) := 2 * M m
  let S : ℝ := ∑ i, t i
  have hS : 0 ≤ S := sum_nonneg fun i _ => h0 i
  have htS (i : Fin k) : t i ≤ S := single_le_sum (fun j _ => h0 j) (mem_univ i)
  let T (m : ℕ) := mendelKingmanObservationGeneration A m S + 1
  have hi (m : ℕ) (i : Fin k) : mendelKingmanObservationGeneration A m (t i) < T m :=
    Nat.lt_succ_of_le (Nat.floor_mono
      (mul_le_mul_of_nonneg_right (htS i) (Nat.cast_nonneg (K m))))
  let j (m : ℕ) (i : Fin k) : Fin (T m) :=
    ⟨mendelKingmanObservationGeneration A m (t i), hi m i⟩
  let E (m : ℕ) : Set (Fin (T m) → Setoid A) :=
    {w | ∀ i, partitionOfSetoid (w (j m i)) = y i}
  let F (m : ℕ) : Set (ℕ → A → GeneSlot (I m)) :=
    {w | ∀ i, kerPartition (w (mendelKingmanObservationGeneration A m (t i))) = y i}
  have hF (m : ℕ) : mendelPartitionPrefixEvent (I := I m) (T m) (E m) = F m := by
    ext w
    simp only [mendelPartitionPrefixEvent, E, F, Set.mem_ofPred_eq,
      partitionOfSetoid_ker, j]
  have hCard (m : ℕ) : Fintype.card (I m) = M m := Fintype.card_fin _
  have hM (m : ℕ) : 1 ≤ (M m : ℝ) := by
    exact_mod_cast (show 1 ≤ M m by dsimp [M]; omega)
  have hGrow : Tendsto (fun m => (M m : ℝ)) atTop atTop := by
    apply tendsto_natCast_atTop_atTop.comp
    simpa only [M, Nat.add_assoc] using tendsto_add_atTop_nat (Fintype.card A + 1)
  have hK : Tendsto (fun m => (K m : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (f := id) (fun m => by dsimp [K, M, id]; omega) tendsto_id)
  have hT (m : ℕ) : (T m : ℝ) ≤ (2 * S + 1) * (Fintype.card (I m) : ℝ) := by
    rw [hCard, show (T m : ℝ) = (⌊S * (K m : ℝ)⌋₊ : ℝ) + 1 by
      simp [T, mendelKingmanObservationGeneration, K, M]]
    have hfl := Nat.floor_le (mul_nonneg hS (Nat.cast_nonneg (K m)))
    have hKreal : (K m : ℝ) = 2 * (M m : ℝ) := by simp [K]
    rw [hKreal] at hfl ⊢
    linarith [hM m]
  have hLarge (m : ℕ) : Fintype.card A ≤ K m := by dsimp [K, M]; omega
  let W (m : ℕ) := (wfModel (K m)).ancestralChain A (hLarge m)
  let proj (w : ℕ → Finpartition (univ : Finset A)) (m : ℕ) (i : Fin k) :=
    w (mendelKingmanObservationGeneration A m (t i))
  have hProj (m : ℕ) : Measurable (fun w => proj w m) :=
    Measurable.of_eval fun i => measurable_pi_apply (mendelKingmanObservationGeneration A m (t i))
  have hMean (m : ℕ) :
      (∫ G, mendelQuenchedPartitionProbability (x m) (T m) (E m) G ∂mendelPedigreeLaw (I m)) =
        (((W m).pathLaw ⊥).map (fun w => proj w m) {y}).toReal := by
    have hSet : MeasurableSet (F m) := hF m ▸ measurableSet_mendelPartitionPrefixEvent _ _
    rw [integral_mendelQuenchedPartitionProbability_eq_input, hF m,
      ← map_measureReal_apply (measurable_mendelSampleTrace_pedigree_mask 0 (x m)) hSet,
      map_mendelAnnealedSampleInput_eq_pathLaw]
    have hN : 2 * Fintype.card (I m) = K m := congrArg (fun r : ℕ => 2 * r) (hCard m)
    have hSmall : Fintype.card A ≤ 2 * Fintype.card (I m) := hN.symm ▸ hLarge m
    have hmap : ((mendelAnnealedSampleChain (I m) A).pathLaw (x m)).map
        (fun w n => kerPartition (w n)) = (W m).pathLaw ⊥ := by
      have hl := mendelAnnealedSampleChain_lumps_wf (I := I m) (A := A) hSmall
      calc
        _ = ((wfModel (2 * Fintype.card (I m))).ancestralChain A hSmall).pathLaw
            (kerPartition (x m)) := hl.map_pathLaw (x m)
        _ = _ := by
          rw [wfAncestralChain_congr hN hSmall (hLarge m),
            kerPartition_eq_bot_of_injective (x m) (hx m)]
    have hMapC : Measurable (fun (w : ℕ → A → GeneSlot (I m)) n => kerPartition (w n)) :=
      Measurable.of_eval fun n =>
        (Measurable.of_discrete (f := kerPartition)).comp (measurable_pi_apply n)
    rw [← hmap, Measure.map_map (hProj m) hMapC, ← measureReal_def,
      map_measureReal_apply ((hProj m).comp hMapC) (measurableSet_singleton y)]
    congr 1
    ext w
    exact ⟨fun h => funext h, fun h i => congrFun h i⟩
  have hKing := wfModel_genealogy_fdd K hK A hLarge t ht h0 ⊥ y
  have hLimit : (((partitionChain A).fdd ⊥ t) {y}) ≠ ⊤ := by
    have := (partitionChain A).isProbabilityMeasure_fdd ⊥ ht h0
    exact measure_ne_top _ _
  have hConv := (ENNReal.tendsto_toReal hLimit).comp hKing
  have hAnnealed : Tendsto (fun m =>
      ∫ G, mendelQuenchedPartitionProbability (x m) (T m) (E m) G ∂mendelPedigreeLaw (I m))
      atTop (𝓝 (((partitionChain A).fdd ⊥ t {y})).toReal) := by
    exact hConv.congr fun m => (hMean m).symm
  have hResult := tendsto_mendelQuenchedPartitionProbability_deviation_of_mean I
    (by simpa only [hCard] using hGrow) x hx T (2 * S + 1) hT E _ hAnnealed ε hε
  simpa only [mendelQuenchedPartitionProbability, hF, I] using hResult

end Rhone.Coalescent.PedigreeConditioning
