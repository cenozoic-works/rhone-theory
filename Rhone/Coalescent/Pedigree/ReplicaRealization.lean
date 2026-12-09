/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Pedigree.ReplicaPrefixTV
public import Rhone.Coalescent.Pedigree.SampleKernel
public import Rhone.MarkovChain.SamplingLaws.IidUpdatePathLaw
public import Rhone.MarkovChain.SamplingLaws.IidStreamZip

/-! # Independent-noise realizations of shared and independent pedigree replica paths -/

@[expose] public section

namespace Rhone.Coalescent.PedigreeConditioning

open MeasureTheory Rhone.MarkovChain Rhone.Probability

variable {I A B : Type*} [Fintype I] [DecidableEq I] [Nonempty I] [MeasurableSpace I]
  [DiscreteMeasurableSpace I] [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

noncomputable def mendelPedigreeLaw (I : Type*) [Fintype I] [DecidableEq I]
    [Nonempty I] [MeasurableSpace I] : Measure (ℕ → PedigreeLayer I) :=
  Measure.infinitePi fun _ : ℕ => (PMF.uniformOfFintype (PedigreeLayer I)).toMeasure

noncomputable instance : IsProbabilityMeasure (mendelPedigreeLaw I) := by
  unfold mendelPedigreeLaw
  infer_instance

abbrev MendelSampleInput (I : Type*) := (ℕ → PedigreeLayer I) × (ℕ → SegregationMask I)

abbrev MendelSharedReplicaInput (I : Type*) :=
  (ℕ → PedigreeLayer I) × ((ℕ → SegregationMask I) × (ℕ → SegregationMask I))

def mendelSharedReplicaPath (s : MendelReplicaState I A B)
    (p : MendelSharedReplicaInput I) (t : ℕ) : MendelReplicaState I A B :=
  (mendelSampleTrace p.1 0 s.1 p.2.1 t, mendelSampleTrace p.1 0 s.2 p.2.2 t)

def mendelIndependentReplicaPath (s : MendelReplicaState I A B)
    (p : MendelSampleInput I × MendelSampleInput I) (t : ℕ) : MendelReplicaState I A B :=
  (mendelSampleTrace p.1.1 0 s.1 p.1.2 t, mendelSampleTrace p.2.1 0 s.2 p.2.2 t)

omit [Fintype I] [DecidableEq I] [Nonempty I] [Fintype A] [Fintype B]
  [DecidableEq A] [DecidableEq B] in
theorem measurable_mendelSharedReplicaPath [Finite I] [Finite A] [Finite B]
    (s : MendelReplicaState I A B) : Measurable (mendelSharedReplicaPath s) := by
  apply Measurable.of_eval
  intro t
  exact ((measurable_pi_apply t).comp ((measurable_mendelSampleTrace_pedigree_mask 0 s.1).comp
    (measurable_fst.prodMk measurable_snd.fst))).prodMk
    ((measurable_pi_apply t).comp ((measurable_mendelSampleTrace_pedigree_mask 0 s.2).comp
      (measurable_fst.prodMk measurable_snd.snd)))

theorem map_mendelSharedReplicaPath_eq_pathLaw (s : MendelReplicaState I A B) :
    ((mendelPedigreeLaw I).prod ((mendelMaskLaw I).prod (mendelMaskLaw I))).map
        (mendelSharedReplicaPath s) = (mendelReplicaChain I A B).pathLaw s := by
  let G := (PMF.uniformOfFintype (PedigreeLayer I)).toMeasure
  let M := (PMF.uniformOfFintype (SegregationMask I)).toMeasure
  let P := (mendelPedigreeLaw I).prod ((mendelMaskLaw I).prod (mendelMaskLaw I))
  let Z : MendelSharedReplicaInput I → ℕ → MendelReplicaLayer I :=
    zipStreams ∘ Prod.map id zipStreams
  have hZ : Measurable Z := measurable_zipStreams.comp
    (measurable_id.prodMap measurable_zipStreams)
  have hMap : P.map Z = Measure.infinitePi (fun _ : ℕ => mendelReplicaLayerLaw I) := by
    change P.map (zipStreams ∘ Prod.map id zipStreams) = _
    rw [← Measure.map_map measurable_zipStreams (measurable_id.prodMap measurable_zipStreams)]
    dsimp only [P]
    rw [← Measure.map_prod_map _ _ measurable_id measurable_zipStreams, Measure.map_id,
      show ((mendelMaskLaw I).prod (mendelMaskLaw I)).map zipStreams = _ from
        map_zipStreams_iid M M]
    exact map_zipStreams_iid G (M.prod M)
  let u (x : MendelReplicaState I A B) (l : MendelReplicaLayer I) := mendelReplicaStep l x
  have hu (x : MendelReplicaState I A B) : Measurable (u x) := Measurable.of_discrete
  have hTrace : mendelSharedReplicaPath s = FinChain.iidUpdateTrace u s ∘ Z := by
    funext p t
    induction t with
    | zero => rfl
    | succ t ih =>
      have hStep : mendelSharedReplicaPath s p (t + 1) =
          u (mendelSharedReplicaPath s p t) (Z p t) := by
        simp [mendelSharedReplicaPath, mendelSampleTrace, u, Z, zipStreams, mendelReplicaStep]
      rw [hStep, ih]
      rfl
  change P.map (mendelSharedReplicaPath s) = _
  rw [hTrace, ← Measure.map_map (FinChain.measurable_iidUpdateTrace u hu s) hZ, hMap]
  exact (mendelReplicaChain I A B).map_iidUpdateTrace_eq_pathLaw (mendelReplicaLayerLaw I)
    u hu (fun x => (mendelReplicaChain_kernel_eq_stepLaw x).symm) s

theorem map_mendelIndependentReplicaPath_eq_pathLaw (s : MendelReplicaState I A B) :
    (((mendelPedigreeLaw I).prod (mendelMaskLaw I)).prod
        ((mendelPedigreeLaw I).prod (mendelMaskLaw I))).map (mendelIndependentReplicaPath s) =
      (mendelIndependentReplicaChain I A B).pathLaw s := by
  let G := (PMF.uniformOfFintype (PedigreeLayer I)).toMeasure
  let M := (PMF.uniformOfFintype (SegregationMask I)).toMeasure
  let P := (mendelPedigreeLaw I).prod (mendelMaskLaw I)
  let L := PedigreeLayer I × SegregationMask I
  let Z : MendelSampleInput I × MendelSampleInput I → ℕ → L × L :=
    zipStreams ∘ Prod.map zipStreams zipStreams
  have hZ : Measurable Z :=
    measurable_zipStreams.comp (measurable_zipStreams.prodMap measurable_zipStreams)
  have hMap : (P.prod P).map Z = Measure.infinitePi (fun _ : ℕ => (G.prod M).prod (G.prod M)) := by
    change (P.prod P).map (zipStreams ∘ Prod.map zipStreams zipStreams) = _
    rw [← Measure.map_map measurable_zipStreams (measurable_zipStreams.prodMap
      measurable_zipStreams), ← Measure.map_prod_map _ _ measurable_zipStreams
      measurable_zipStreams, show P.map zipStreams = _ from map_zipStreams_iid G M]
    exact map_zipStreams_iid (G.prod M) (G.prod M)
  let u (x : MendelReplicaState I A B) (l : L × L) :=
    (mendelSampleStep l.1.1 x.1 l.1.2, mendelSampleStep l.2.1 x.2 l.2.2)
  have hu (x : MendelReplicaState I A B) : Measurable (u x) := Measurable.of_discrete
  have hRows (x : MendelReplicaState I A B) :
      ((G.prod M).prod (G.prod M)).map (u x) = (mendelIndependentReplicaChain I A B).kernel x := by
    have hL : Measurable (fun l : L => mendelSampleStep l.1 x.1 l.2) := Measurable.of_discrete
    have hR : Measurable (fun l : L => mendelSampleStep l.1 x.2 l.2) := Measurable.of_discrete
    rw [mendelIndependentReplicaChain_kernel_eq_stepLaw]
    exact (Measure.map_prod_map _ _ hL hR).symm
  have hTrace : mendelIndependentReplicaPath s = FinChain.iidUpdateTrace u s ∘ Z := by
    funext p t
    induction t with
    | zero => rfl
    | succ t ih =>
      have hStep : mendelIndependentReplicaPath s p (t + 1) =
          u (mendelIndependentReplicaPath s p t) (Z p t) := by
        simp [mendelIndependentReplicaPath, mendelSampleTrace, u, Z, zipStreams]
      rw [hStep, ih]
      rfl
  change (P.prod P).map (mendelIndependentReplicaPath s) = _
  rw [hTrace, ← Measure.map_map (FinChain.measurable_iidUpdateTrace u hu s) hZ, hMap]
  exact (mendelIndependentReplicaChain I A B).map_iidUpdateTrace_eq_pathLaw
    ((G.prod M).prod (G.prod M)) u hu hRows s

end Rhone.Coalescent.PedigreeConditioning
