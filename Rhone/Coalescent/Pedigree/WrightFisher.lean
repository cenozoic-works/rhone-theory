/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Pedigree.ReplicaRealization
public import Rhone.Coalescent.WrightFisherMoran.WrightFisherIndependentParents

/-! # Exact annealed Mendelian ancestry as the Wright–Fisher partition chain -/

@[expose] public section

namespace Rhone.Coalescent.PedigreeConditioning

open MeasureTheory Rhone.MarkovChain Rhone.Probability Finset Matrix

variable {I A : Type*} [Fintype I] [DecidableEq I] [Nonempty I] [MeasurableSpace I]
  [DiscreteMeasurableSpace I] [Fintype A] [DecidableEq A]

noncomputable def mendelAnnealedSampleChain (I A : Type*) [Fintype I] [DecidableEq I]
    [Nonempty I] [MeasurableSpace I] [DiscreteMeasurableSpace I]
    [Fintype A] [DecidableEq A] : FinChain (A → GeneSlot I) where
  P := Matrix.of fun x y => (annealedMendelSampleStepLaw x).real {y}
  nonneg := fun _ _ => measureReal_nonneg
  row_sum := by
    intro x
    change (∑ y, (annealedMendelSampleStepLaw x).real {y}) = 1
    rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]

theorem mendelAnnealedSampleChain_kernel_eq_stepLaw (x : A → GeneSlot I) :
    (mendelAnnealedSampleChain I A).kernel x = annealedMendelSampleStepLaw x := by
  apply Measure.ext_of_singleton
  intro y
  rw [FinChain.kernel_apply_singleton]
  change ENNReal.ofReal ((annealedMendelSampleStepLaw x).real {y}) = _
  rw [ofReal_measureReal]

theorem map_mendelAnnealedSampleInput_eq_pathLaw (x : A → GeneSlot I) :
    ((mendelPedigreeLaw I).prod (mendelMaskLaw I)).map
        (fun p : MendelSampleInput I => mendelSampleTrace p.1 0 x p.2) =
      (mendelAnnealedSampleChain I A).pathLaw x := by
  let G := (PMF.uniformOfFintype (PedigreeLayer I)).toMeasure
  let M := (PMF.uniformOfFintype (SegregationMask I)).toMeasure
  let u (s : A → GeneSlot I) (l : PedigreeLayer I × SegregationMask I) :=
    mendelSampleStep l.1 s l.2
  have hu (s : A → GeneSlot I) : Measurable (u s) := Measurable.of_discrete
  have hRows (s : A → GeneSlot I) :=
    (mendelAnnealedSampleChain_kernel_eq_stepLaw s).symm
  have hTrace : (fun p : MendelSampleInput I => mendelSampleTrace p.1 0 x p.2) =
      FinChain.iidUpdateTrace u x ∘ zipStreams := by
    funext p t
    induction t with
    | zero => rfl
    | succ t ih =>
      simp only [Function.comp_apply] at ih ⊢
      rw [mendelSampleTrace, FinChain.iidUpdateTrace, ← ih, Nat.zero_add]
      rfl
  rw [hTrace, ← Measure.map_map (FinChain.measurable_iidUpdateTrace u hu x) measurable_zipStreams,
    show ((mendelPedigreeLaw I).prod (mendelMaskLaw I)).map zipStreams = _ from
      map_zipStreams_iid G M]
  exact (mendelAnnealedSampleChain I A).map_iidUpdateTrace_eq_pathLaw (G.prod M) u hu hRows x

omit [DecidableEq I] in
private theorem map_uniformSlot_equiv {n : ℕ} (hn : 0 < n) (e : GeneSlot I ≃ Fin n) :
    ((PMF.uniformOfFintype (GeneSlot I)).toMeasure).map e = TwoTypeCapture.uniformParent n hn := by
  apply Measure.ext_of_singleton
  intro y
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton y)]
  have hPre : e ⁻¹' {y} = {e.symm y} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h => e.injective (h.trans (e.apply_symm_apply y).symm),
      fun h => (congrArg e h).trans (e.apply_symm_apply y)⟩
  rw [hPre, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformOfFintype_apply, TwoTypeCapture.uniformParent_singleton,
    Fintype.card_congr e, Fintype.card_fin]

theorem mendelAnnealedSampleStepLaw_real_partition_eq_wf
    (x : A → GeneSlot I) (σ : Finpartition (univ : Finset A)) :
    (annealedMendelSampleStepLaw x).real {y | kerPartition y = σ} =
      (wfModel (2 * Fintype.card I)).ancestralMatrix A (kerPartition x) σ := by
  classical
  let π := kerPartition x
  let B := {b // b ∈ π.parts}
  let h (b : B) := (exists_blockOf_eq b).choose
  have hh (b : B) : blockOf π (h b) = b := (exists_blockOf_eq b).choose_spec.2
  let y (b : B) := x (h b)
  have hBlock (a b : A) : blockOf π a = blockOf π b ↔ x a = x b := by
    rw [← mem_part_kerPartition x, mem_part_iff_part_eq]
    exact ⟨fun e => (congrArg Subtype.val e).symm, fun e => Subtype.ext e.symm⟩
  have hFactor : y ∘ blockOf π = x := funext fun a => (hBlock _ _).mp (hh _)
  have hy : Function.Injective y := fun b c hybc =>
    (hh b).symm.trans (((hBlock _ _).mpr hybc).trans (hh c))
  let n := 2 * Fintype.card I
  have hCard : Fintype.card (GeneSlot I) = n := by simp [n, Nat.mul_comm]
  have hn : 0 < n := by dsimp [n]; positivity
  have hb : π.parts.card ≤ n := by
    have hk := Fintype.card_le_of_injective y hy
    simpa only [B, Fintype.card_coe, hCard] using hk
  let e : GeneSlot I ≃ Fin n := Fintype.equivFinOfCardEq hCard
  let F (u : B → GeneSlot I) (b : B) := e (u b)
  have hF : Measurable F := Measurable.of_discrete
  let μ := (PMF.uniformOfFintype (B → GeneSlot I)).toMeasure
  let E : Set (B → Fin n) := {z | kerPartition (fun a => z (blockOf π a)) = σ}
  have hMap : μ.map F = Measure.pi (fun _ : B => TwoTypeCapture.uniformParent n hn) := by
    dsimp only [μ]
    rw [uniformFun_eq_pi]
    rw [Measure.pi_map_pi (fun _ => (Measurable.of_discrete (f := e)).aemeasurable)]
    simp_rw [map_uniformSlot_equiv hn e]
  have hPre : (fun u : B → GeneSlot I => u ∘ blockOf π) ⁻¹'
      {z | kerPartition z = σ} = F ⁻¹' E := by
    ext u
    have hker : kerPartition (u ∘ blockOf π) = kerPartition (F u ∘ blockOf π) :=
      finpartition_eq_of_mem_part_iff fun a b => by
        rw [mem_part_kerPartition, mem_part_kerPartition]
        exact e.injective.eq_iff.symm
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, E]
    rw [hker]
    rfl
  change (annealedMendelSampleStepLaw x).real {y | kerPartition y = σ} =
    (wfModel n).ancestralMatrix A π σ
  rw [← hFactor, annealedMendelSampleStepLaw_eq_map_occupied y hy (blockOf π),
    map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete, hPre,
    ← map_measureReal_apply hF (MeasurableSet.of_discrete (s := E)), hMap,
    wfModel_ancestralMatrix_independentParents hn π σ hb]

theorem mendelAnnealedSampleChain_lumps_wf (hA : Fintype.card A ≤ 2 * Fintype.card I) :
    (mendelAnnealedSampleChain I A).Lumps kerPartition
      ((wfModel (2 * Fintype.card I)).ancestralChain A hA) := by
  intro x σ
  change (∑ y with kerPartition y = σ, (annealedMendelSampleStepLaw x).real {y}) =
    (wfModel (2 * Fintype.card I)).ancestralMatrix A (kerPartition x) σ
  rw [sum_measureReal_singleton]
  have hs : ((univ.filter fun (y : A → GeneSlot I) => kerPartition y = σ) :
      Set (A → GeneSlot I)) = {y | kerPartition y = σ} := by ext y; simp
  rw [hs]
  exact mendelAnnealedSampleStepLaw_real_partition_eq_wf x σ

end Rhone.Coalescent.PedigreeConditioning
