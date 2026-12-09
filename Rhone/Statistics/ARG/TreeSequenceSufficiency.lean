/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Statistics.ObservationChannel.MeasureChannel
public import Rhone.Probability.FinitePoissonCounts
public import Rhone.Probability.Fisher.KernelGap
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-! # Tree-sequence Blackwell sufficiency, infinite-sites data processing, and Louis Fisher loss -/

@[expose] public section

open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace Rhone.Statistics.ARG.TreeSequenceSufficiency

open MeasureTheory ProbabilityTheory
open Rhone.Statistics.ObservationChannel
open Rhone.Probability
open Rhone.Probability.FiniteDivergence
open Rhone.Probability.Fisher
open Rhone.Probability.Fisher.DeterministicGap

structure TreeSeqEdge (n : ℕ) where
  span : ℝ≥0
  branchLen : ℝ≥0
  clade : Fin n → Bool

def TreeSeqEdge.weight {n : ℕ} (e : TreeSeqEdge n) : ℝ≥0 :=
  e.span * e.branchLen

def TreeSeqEdge.cladeSize {n : ℕ} (e : TreeSeqEdge n) : ℕ :=
  (Finset.univ.filter fun i : Fin n => e.clade i = true).card

instance instMeasurableSpaceTreeSeqEdge (n : ℕ) : MeasurableSpace (TreeSeqEdge n) :=
  MeasurableSpace.comap (fun e : TreeSeqEdge n => (e.span, e.branchLen, e.clade)) inferInstance

private lemma measurable_treeSeqEdge_tuple (n : ℕ) :
    Measurable (fun e : TreeSeqEdge n => (e.span, e.branchLen, e.clade)) :=
  measurable_iff_comap_le.mpr le_rfl

theorem measurable_edge_span (n : ℕ) :
    Measurable (fun e : TreeSeqEdge n => e.span) :=
  measurable_fst.comp (measurable_treeSeqEdge_tuple n)

theorem measurable_edge_branchLen (n : ℕ) :
    Measurable (fun e : TreeSeqEdge n => e.branchLen) :=
  (measurable_fst.comp measurable_snd).comp (measurable_treeSeqEdge_tuple n)

theorem measurable_edge_weight (n : ℕ) :
    Measurable (fun e : TreeSeqEdge n => e.weight) :=
  (measurable_edge_span n).mul (measurable_edge_branchLen n)

theorem measurable_edge_clade (n : ℕ) :
    Measurable (fun e : TreeSeqEdge n => e.clade) :=
  (measurable_snd.comp measurable_snd).comp (measurable_treeSeqEdge_tuple n)

theorem measurable_edge_cladeSize (n : ℕ) :
    Measurable (fun e : TreeSeqEdge n => e.cladeSize) :=
  (Measurable.of_discrete (f := fun c : Fin n → Bool =>
    (Finset.univ.filter fun i : Fin n => c i = true).card)).comp (measurable_edge_clade n)

abbrev TreeSeqObs (n E : ℕ) := Fin E → TreeSeqEdge n

def treeSeqChannel {M : Type*} {n E : ℕ}
    (argLaw : M → Measure (TreeSeqObs n E))
    (hProb : ∀ m, IsProbabilityMeasure (argLaw m)) :
    MeasureObsChannel M (TreeSeqObs n E) where
  law := argLaw
  isProb := hProb

private lemma measurable_edge_weight_real (n E : ℕ) (e : Fin E) :
    Measurable (fun G : TreeSeqObs n E => ((G e).weight : ℝ)) :=
  NNReal.continuous_coe.measurable.comp ((measurable_edge_weight n).comp (measurable_pi_apply e))

noncomputable def cladeSizeWeight (n E : ℕ) (k : ℕ) (G : TreeSeqObs n E) : ℝ :=
  ∑ e : Fin E, if (G e).cladeSize = k then ((G e).weight : ℝ) else 0

theorem measurable_cladeSizeWeight (n E : ℕ) (k : ℕ) :
    Measurable (cladeSizeWeight n E k) := by
  unfold cladeSizeWeight
  refine Finset.measurable_sum Finset.univ fun e _ => ?_
  have hset : MeasurableSet {G : TreeSeqObs n E | (G e).cladeSize = k} :=
    (measurableSet_singleton k).preimage
      ((measurable_edge_cladeSize n).comp (measurable_pi_apply e))
  exact Measurable.ite hset (measurable_edge_weight_real n E e) measurable_const

noncomputable def sfsSummary (n E : ℕ) (G : TreeSeqObs n E) : Fin (n - 1) → ℝ :=
  fun k => cladeSizeWeight n E (k.1 + 1) G

theorem measurable_sfsSummary (n E : ℕ) :
    Measurable (sfsSummary n E) :=
  measurable_pi_iff.mpr fun k => measurable_cladeSizeWeight n E (k.1 + 1)

noncomputable def sfsChannel {M : Type*} {n E : ℕ}
    (argLaw : M → Measure (TreeSeqObs n E))
    (hProb : ∀ m, IsProbabilityMeasure (argLaw m)) :
    MeasureObsChannel M (Fin (n - 1) → ℝ) where
  law := fun m => (argLaw m).map (sfsSummary n E)
  isProb := fun m =>
    letI := hProb m
    inferInstance

noncomputable def pairT2Summary (n E : ℕ) (a b : Fin n) (G : TreeSeqObs n E) : ℝ :=
  (1 / 2 : ℝ) * ∑ e : Fin E,
    if (G e).clade a ≠ (G e).clade b then ((G e).weight : ℝ) else 0

theorem measurable_pairT2Summary (n E : ℕ) (a b : Fin n) :
    Measurable (pairT2Summary n E a b) := by
  unfold pairT2Summary
  refine (Finset.measurable_sum Finset.univ fun e _ => ?_).const_mul (1 / 2 : ℝ)
  have hset : MeasurableSet {G : TreeSeqObs n E | (G e).clade a ≠ (G e).clade b} :=
    (MeasurableSet.of_discrete (s := {c : Fin n → Bool | c a ≠ c b})).preimage
      ((measurable_edge_clade n).comp (measurable_pi_apply e))
  exact Measurable.ite hset (measurable_edge_weight_real n E e) measurable_const

noncomputable def pairT2Channel {M : Type*} {n E : ℕ}
    (argLaw : M → Measure (TreeSeqObs n E))
    (hProb : ∀ m, IsProbabilityMeasure (argLaw m)) (a b : Fin n) :
    MeasureObsChannel M ℝ where
  law := fun m => (argLaw m).map (pairT2Summary n E a b)
  isProb := fun m =>
    letI := hProb m
    inferInstance

noncomputable def meanPairT2Summary (n E : ℕ) (G : TreeSeqObs n E) : ℝ :=
  (1 / ((n * (n - 1) : ℕ) : ℝ)) * ∑ a : Fin n, ∑ b : Fin n, pairT2Summary n E a b G

theorem measurable_meanPairT2Summary (n E : ℕ) :
    Measurable (meanPairT2Summary n E) := by
  unfold meanPairT2Summary
  refine (Finset.measurable_sum Finset.univ fun a _ =>
    Finset.measurable_sum Finset.univ fun b _ =>
      measurable_pairT2Summary n E a b).const_mul _

noncomputable def meanPairT2Channel {M : Type*} {n E : ℕ}
    (argLaw : M → Measure (TreeSeqObs n E))
    (hProb : ∀ m, IsProbabilityMeasure (argLaw m)) :
    MeasureObsChannel M ℝ where
  law := fun m => (argLaw m).map (meanPairT2Summary n E)
  isProb := fun m =>
    letI := hProb m
    inferInstance

noncomputable def fourLeafBalanceSummary (E : ℕ) (G : TreeSeqObs 4 E) : Bool :=
  open Classical in
  if cladeSizeWeight 4 E 3 G = 0 ∧ 0 < cladeSizeWeight 4 E 2 G then true else false

theorem measurable_fourLeafBalanceSummary (E : ℕ) :
    Measurable (fourLeafBalanceSummary E) := by
  classical
  unfold fourLeafBalanceSummary
  have h1 : MeasurableSet {G : TreeSeqObs 4 E | cladeSizeWeight 4 E 3 G = 0} :=
    (measurableSet_singleton (0 : ℝ)).preimage (measurable_cladeSizeWeight 4 E 3)
  have h2 : MeasurableSet {G : TreeSeqObs 4 E | (0 : ℝ) < cladeSizeWeight 4 E 2 G} :=
    measurableSet_Ioi.preimage (measurable_cladeSizeWeight 4 E 2)
  exact Measurable.ite (h1.inter h2) measurable_const measurable_const

noncomputable def fourLeafBalanceChannel {M : Type*} {E : ℕ}
    (argLaw : M → Measure (TreeSeqObs 4 E))
    (hProb : ∀ m, IsProbabilityMeasure (argLaw m)) :
    MeasureObsChannel M Bool where
  law := fun m => (argLaw m).map (fourLeafBalanceSummary E)
  isProb := fun m =>
    letI := hProb m
    inferInstance

def abbaClade : Fin 4 → Bool :=
  fun i => i == 1 || i == 2

def babaClade : Fin 4 → Bool :=
  fun i => i == 0 || i == 2

noncomputable def abbaWeight (E : ℕ) (G : TreeSeqObs 4 E) : ℝ :=
  open Classical in
  ∑ e : Fin E, if (G e).clade = abbaClade then ((G e).weight : ℝ) else 0

noncomputable def babaWeight (E : ℕ) (G : TreeSeqObs 4 E) : ℝ :=
  open Classical in
  ∑ e : Fin E, if (G e).clade = babaClade then ((G e).weight : ℝ) else 0

noncomputable def abbaBabaSummary (E : ℕ) (G : TreeSeqObs 4 E) : ℝ × ℝ :=
  (abbaWeight E G, babaWeight E G)

private lemma measurable_cladeWeight (E : ℕ) (target : Fin 4 → Bool) :
    Measurable (fun G : TreeSeqObs 4 E =>
      open Classical in
      ∑ e : Fin E, if (G e).clade = target then ((G e).weight : ℝ) else 0) := by
  classical
  refine Finset.measurable_sum Finset.univ fun e _ => ?_
  have hset : MeasurableSet {G : TreeSeqObs 4 E | (G e).clade = target} :=
    (MeasurableSet.of_discrete (s := {target})).preimage
      ((measurable_edge_clade 4).comp (measurable_pi_apply e))
  exact Measurable.ite hset (measurable_edge_weight_real 4 E e) measurable_const

theorem measurable_abbaWeight (E : ℕ) :
    Measurable (abbaWeight E) :=
  measurable_cladeWeight E abbaClade

theorem measurable_babaWeight (E : ℕ) :
    Measurable (babaWeight E) :=
  measurable_cladeWeight E babaClade

theorem measurable_abbaBabaSummary (E : ℕ) :
    Measurable (abbaBabaSummary E) :=
  (measurable_abbaWeight E).prodMk (measurable_babaWeight E)

noncomputable def abbaBabaChannel {M : Type*} {E : ℕ}
    (argLaw : M → Measure (TreeSeqObs 4 E))
    (hProb : ∀ m, IsProbabilityMeasure (argLaw m)) :
    MeasureObsChannel M (ℝ × ℝ) where
  law := fun m => (argLaw m).map (abbaBabaSummary E)
  isProb := fun m =>
    letI := hProb m
    inferInstance

theorem treeSeq_refines_sfs {M : Type*} {n E : ℕ}
    (argLaw : M → Measure (TreeSeqObs n E))
    (hProb : ∀ m, IsProbabilityMeasure (argLaw m)) :
    MeasureRefines (treeSeqChannel argLaw hProb) (sfsChannel argLaw hProb) :=
  measureRefines_of_measurable_map (measurable_sfsSummary n E) fun _ => rfl

theorem treeSeq_refines_pairT2 {M : Type*} {n E : ℕ}
    (argLaw : M → Measure (TreeSeqObs n E))
    (hProb : ∀ m, IsProbabilityMeasure (argLaw m)) (a b : Fin n) :
    MeasureRefines (treeSeqChannel argLaw hProb) (pairT2Channel argLaw hProb a b) :=
  measureRefines_of_measurable_map (measurable_pairT2Summary n E a b) fun _ => rfl

theorem treeSeq_refines_meanPairT2 {M : Type*} {n E : ℕ}
    (argLaw : M → Measure (TreeSeqObs n E))
    (hProb : ∀ m, IsProbabilityMeasure (argLaw m)) :
    MeasureRefines (treeSeqChannel argLaw hProb) (meanPairT2Channel argLaw hProb) :=
  measureRefines_of_measurable_map (measurable_meanPairT2Summary n E) fun _ => rfl

theorem treeSeq_refines_fourLeafBalance {M : Type*} {E : ℕ}
    (argLaw : M → Measure (TreeSeqObs 4 E))
    (hProb : ∀ m, IsProbabilityMeasure (argLaw m)) :
    MeasureRefines (treeSeqChannel argLaw hProb) (fourLeafBalanceChannel argLaw hProb) :=
  measureRefines_of_measurable_map (measurable_fourLeafBalanceSummary E) fun _ => rfl

theorem treeSeq_refines_abbaBaba {M : Type*} {E : ℕ}
    (argLaw : M → Measure (TreeSeqObs 4 E))
    (hProb : ∀ m, IsProbabilityMeasure (argLaw m)) :
    MeasureRefines (treeSeqChannel argLaw hProb) (abbaBabaChannel argLaw hProb) :=
  measureRefines_of_measurable_map (measurable_abbaBabaSummary E) fun _ => rfl

inductive FourLeafHistory where
  | abba
  | baba
  | symPair
  | catPair
  deriving DecidableEq

def unitEdge (c : Fin 4 → Bool) : TreeSeqEdge 4 :=
  ⟨1, 1, c⟩

def leafClade (j : Fin 4) : Fin 4 → Bool :=
  fun i => i == j

def pair01Clade : Fin 4 → Bool :=
  fun i => i == 0 || i == 1

def pair23Clade : Fin 4 → Bool :=
  fun i => i == 2 || i == 3

def triple012Clade : Fin 4 → Bool :=
  fun i => i != 3

def fourLeafObs : FourLeafHistory → TreeSeqObs 4 6
  | .abba =>
    ![unitEdge (leafClade 0), unitEdge (leafClade 1), unitEdge (leafClade 2),
      unitEdge (leafClade 3), unitEdge abbaClade, unitEdge triple012Clade]
  | .baba =>
    ![unitEdge (leafClade 0), unitEdge (leafClade 1), unitEdge (leafClade 2),
      unitEdge (leafClade 3), unitEdge babaClade, unitEdge triple012Clade]
  | .symPair =>
    ![unitEdge (leafClade 0), unitEdge (leafClade 1), unitEdge (leafClade 2),
      unitEdge (leafClade 3), unitEdge pair01Clade, unitEdge pair23Clade]
  | .catPair =>
    ![unitEdge (leafClade 0), unitEdge (leafClade 1), unitEdge (leafClade 2),
      unitEdge (leafClade 3), unitEdge pair01Clade, unitEdge triple012Clade]

noncomputable def fourLeafArgLaw (h : FourLeafHistory) : Measure (TreeSeqObs 4 6) :=
  Measure.dirac (fourLeafObs h)

theorem fourLeafArgLaw_isProb (h : FourLeafHistory) :
    IsProbabilityMeasure (fourLeafArgLaw h) := by
  unfold fourLeafArgLaw
  infer_instance

noncomputable def fourLeafTreeSeqChannel : MeasureObsChannel FourLeafHistory (TreeSeqObs 4 6) :=
  treeSeqChannel fourLeafArgLaw fourLeafArgLaw_isProb

noncomputable def fourLeafSfsChannel : MeasureObsChannel FourLeafHistory (Fin 3 → ℝ) :=
  sfsChannel fourLeafArgLaw fourLeafArgLaw_isProb

noncomputable def fourLeafPairT2Channel : MeasureObsChannel FourLeafHistory ℝ :=
  pairT2Channel fourLeafArgLaw fourLeafArgLaw_isProb 0 1

noncomputable def fourLeafMeanPairT2Channel : MeasureObsChannel FourLeafHistory ℝ :=
  meanPairT2Channel fourLeafArgLaw fourLeafArgLaw_isProb

noncomputable def fourLeafModelBalanceChannel : MeasureObsChannel FourLeafHistory Bool :=
  fourLeafBalanceChannel fourLeafArgLaw fourLeafArgLaw_isProb

noncomputable def fourLeafAbbaBabaChannel : MeasureObsChannel FourLeafHistory (ℝ × ℝ) :=
  abbaBabaChannel fourLeafArgLaw fourLeafArgLaw_isProb

private lemma unitEdge_weight (c : Fin 4 → Bool) :
    ((unitEdge c).weight : ℝ) = 1 := by
  simp [unitEdge, TreeSeqEdge.weight]

private lemma cladeSize_leafClade (j : Fin 4) :
    (unitEdge (leafClade j)).cladeSize = 1 := by
  fin_cases j <;> decide

private lemma cladeSize_abbaClade : (unitEdge abbaClade).cladeSize = 2 := by decide
private lemma cladeSize_babaClade : (unitEdge babaClade).cladeSize = 2 := by decide
private lemma cladeSize_pair01Clade : (unitEdge pair01Clade).cladeSize = 2 := by decide
private lemma cladeSize_pair23Clade : (unitEdge pair23Clade).cladeSize = 2 := by decide
private lemma cladeSize_triple012Clade : (unitEdge triple012Clade).cladeSize = 3 := by decide

private lemma sfs_abba_eq_baba :
    sfsSummary 4 6 (fourLeafObs .abba) = sfsSummary 4 6 (fourLeafObs .baba) := by
  funext k
  unfold sfsSummary cladeSizeWeight
  rw [Fin.sum_univ_six, Fin.sum_univ_six]
  simp only [fourLeafObs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    cladeSize_abbaClade, cladeSize_babaClade, unitEdge_weight]

private lemma pairT2_abba_eq_baba :
    pairT2Summary 4 6 0 1 (fourLeafObs .abba) = pairT2Summary 4 6 0 1 (fourLeafObs .baba) := by
  unfold pairT2Summary
  rw [Fin.sum_univ_six, Fin.sum_univ_six]
  simp [fourLeafObs, unitEdge, TreeSeqEdge.weight, leafClade, abbaClade, babaClade,
    triple012Clade]

private lemma meanPairT2_abba_eq_baba :
    meanPairT2Summary 4 6 (fourLeafObs .abba) = meanPairT2Summary 4 6 (fourLeafObs .baba) := by
  unfold meanPairT2Summary pairT2Summary
  simp only [Fin.sum_univ_four, Fin.sum_univ_six, fourLeafObs, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, unitEdge, TreeSeqEdge.weight, leafClade,
    abbaClade, babaClade, triple012Clade]
  norm_num

private lemma balance_abba_eq_baba :
    fourLeafBalanceSummary 6 (fourLeafObs .abba) =
      fourLeafBalanceSummary 6 (fourLeafObs .baba) := by
  have h3 : cladeSizeWeight 4 6 3 (fourLeafObs .abba) =
      cladeSizeWeight 4 6 3 (fourLeafObs .baba) := by
    have := congrFun sfs_abba_eq_baba 2
    simpa [sfsSummary] using this
  have h2 : cladeSizeWeight 4 6 2 (fourLeafObs .abba) =
      cladeSizeWeight 4 6 2 (fourLeafObs .baba) := by
    have := congrFun sfs_abba_eq_baba 1
    simpa [sfsSummary] using this
  simp [fourLeafBalanceSummary, h3, h2]

private lemma clade_ne_abba (c : Fin 4 → Bool) (h : ∃ i, c i ≠ abbaClade i) :
    c ≠ abbaClade := by
  intro heq
  obtain ⟨i, hi⟩ := h
  exact hi (congrFun heq i)

private lemma clade_ne_baba (c : Fin 4 → Bool) (h : ∃ i, c i ≠ babaClade i) :
    c ≠ babaClade := by
  intro heq
  obtain ⟨i, hi⟩ := h
  exact hi (congrFun heq i)

private lemma abbaWeight_symPair : abbaWeight 6 (fourLeafObs .symPair) = 0 := by
  classical
  unfold abbaWeight
  rw [Fin.sum_univ_six]
  have h0 : leafClade 0 ≠ abbaClade := clade_ne_abba _ ⟨0, by decide⟩
  have h1 : leafClade 1 ≠ abbaClade := clade_ne_abba _ ⟨2, by decide⟩
  have h2 : leafClade 2 ≠ abbaClade := clade_ne_abba _ ⟨1, by decide⟩
  have h3 : leafClade 3 ≠ abbaClade := clade_ne_abba _ ⟨1, by decide⟩
  have h4 : pair01Clade ≠ abbaClade := clade_ne_abba _ ⟨0, by decide⟩
  have h5 : pair23Clade ≠ abbaClade := clade_ne_abba _ ⟨1, by decide⟩
  simp [fourLeafObs, unitEdge, h0, h1, h2, h3, h4, h5]

private lemma abbaWeight_catPair : abbaWeight 6 (fourLeafObs .catPair) = 0 := by
  classical
  unfold abbaWeight
  rw [Fin.sum_univ_six]
  have h0 : leafClade 0 ≠ abbaClade := clade_ne_abba _ ⟨0, by decide⟩
  have h1 : leafClade 1 ≠ abbaClade := clade_ne_abba _ ⟨2, by decide⟩
  have h2 : leafClade 2 ≠ abbaClade := clade_ne_abba _ ⟨1, by decide⟩
  have h3 : leafClade 3 ≠ abbaClade := clade_ne_abba _ ⟨1, by decide⟩
  have h4 : pair01Clade ≠ abbaClade := clade_ne_abba _ ⟨0, by decide⟩
  have h5 : triple012Clade ≠ abbaClade := clade_ne_abba _ ⟨0, by decide⟩
  simp [fourLeafObs, unitEdge, h0, h1, h2, h3, h4, h5]

private lemma babaWeight_symPair : babaWeight 6 (fourLeafObs .symPair) = 0 := by
  classical
  unfold babaWeight
  rw [Fin.sum_univ_six]
  have h0 : leafClade 0 ≠ babaClade := clade_ne_baba _ ⟨2, by decide⟩
  have h1 : leafClade 1 ≠ babaClade := clade_ne_baba _ ⟨0, by decide⟩
  have h2 : leafClade 2 ≠ babaClade := clade_ne_baba _ ⟨0, by decide⟩
  have h3 : leafClade 3 ≠ babaClade := clade_ne_baba _ ⟨0, by decide⟩
  have h4 : pair01Clade ≠ babaClade := clade_ne_baba _ ⟨1, by decide⟩
  have h5 : pair23Clade ≠ babaClade := clade_ne_baba _ ⟨0, by decide⟩
  simp [fourLeafObs, unitEdge, h0, h1, h2, h3, h4, h5]

private lemma babaWeight_catPair : babaWeight 6 (fourLeafObs .catPair) = 0 := by
  classical
  unfold babaWeight
  rw [Fin.sum_univ_six]
  have h0 : leafClade 0 ≠ babaClade := clade_ne_baba _ ⟨2, by decide⟩
  have h1 : leafClade 1 ≠ babaClade := clade_ne_baba _ ⟨0, by decide⟩
  have h2 : leafClade 2 ≠ babaClade := clade_ne_baba _ ⟨0, by decide⟩
  have h3 : leafClade 3 ≠ babaClade := clade_ne_baba _ ⟨0, by decide⟩
  have h4 : pair01Clade ≠ babaClade := clade_ne_baba _ ⟨1, by decide⟩
  have h5 : triple012Clade ≠ babaClade := clade_ne_baba _ ⟨1, by decide⟩
  simp [fourLeafObs, unitEdge, h0, h1, h2, h3, h4, h5]

private lemma abbaBaba_symPair_eq_catPair :
    abbaBabaSummary 6 (fourLeafObs .symPair) = abbaBabaSummary 6 (fourLeafObs .catPair) := by
  simp [abbaBabaSummary, abbaWeight_symPair, abbaWeight_catPair,
    babaWeight_symPair, babaWeight_catPair]

private lemma fourLeafArgLaw_abba_ne_baba :
    fourLeafArgLaw .abba ≠ fourLeafArgLaw .baba := by
  intro heq
  let S : Set (TreeSeqObs 4 6) := {G | (G 4).clade 0 = true}
  have hS : MeasurableSet S :=
    (MeasurableSet.of_discrete (s := {c : Fin 4 → Bool | c 0 = true})).preimage
      ((measurable_edge_clade 4).comp (measurable_pi_apply (4 : Fin 6)))
  have hval := congrArg (fun μ : Measure (TreeSeqObs 4 6) => μ S) heq
  rw [fourLeafArgLaw, fourLeafArgLaw, Measure.dirac_apply' _ hS, Measure.dirac_apply' _ hS] at hval
  have hnotin : fourLeafObs .abba ∉ S := by
    change abbaClade 0 ≠ true
    decide
  have hin : fourLeafObs .baba ∈ S := by
    change babaClade 0 = true
    decide
  simp [Set.indicator_of_notMem hnotin, Set.indicator_of_mem hin] at hval

private lemma fourLeafArgLaw_symPair_ne_catPair :
    fourLeafArgLaw .symPair ≠ fourLeafArgLaw .catPair := by
  intro heq
  let S : Set (TreeSeqObs 4 6) := {G | (G 5).clade 0 = true}
  have hS : MeasurableSet S :=
    (MeasurableSet.of_discrete (s := {c : Fin 4 → Bool | c 0 = true})).preimage
      ((measurable_edge_clade 4).comp (measurable_pi_apply (5 : Fin 6)))
  have hval := congrArg (fun μ : Measure (TreeSeqObs 4 6) => μ S) heq
  rw [fourLeafArgLaw, fourLeafArgLaw, Measure.dirac_apply' _ hS, Measure.dirac_apply' _ hS] at hval
  have hnotin : fourLeafObs .symPair ∉ S := by
    change pair23Clade 0 ≠ true
    decide
  have hin : fourLeafObs .catPair ∈ S := by
    change triple012Clade 0 = true
    decide
  simp [Set.indicator_of_notMem hnotin, Set.indicator_of_mem hin] at hval

private lemma map_dirac_eq_of_eq {Ω : Type*} [MeasurableSpace Ω]
    {f : TreeSeqObs 4 6 → Ω} (hf : Measurable f) {h₁ h₂ : FourLeafHistory}
    (heq : f (fourLeafObs h₁) = f (fourLeafObs h₂)) :
    (fourLeafArgLaw h₁).map f = (fourLeafArgLaw h₂).map f := by
  rw [fourLeafArgLaw, fourLeafArgLaw, Measure.map_dirac' hf, Measure.map_dirac' hf, heq]

theorem treeSeq_strictRefines_sfs :
    MeasureStrictRefines fourLeafTreeSeqChannel fourLeafSfsChannel := by
  refine measure_strictRefinement_of_splits_base_fiber
    (F := {.abba, .baba})
    (treeSeq_refines_sfs fourLeafArgLaw fourLeafArgLaw_isProb) ?_ ?_
  · intro m₁ hm₁ m₂ hm₂
    rcases hm₁ with rfl | rfl <;> rcases hm₂ with rfl | rfl
    · rfl
    · exact map_dirac_eq_of_eq (measurable_sfsSummary 4 6) sfs_abba_eq_baba
    · exact map_dirac_eq_of_eq (measurable_sfsSummary 4 6) sfs_abba_eq_baba.symm
    · rfl
  · exact ⟨.abba, by simp, .baba, by simp, fourLeafArgLaw_abba_ne_baba⟩

theorem treeSeq_strictRefines_pairT2 :
    MeasureStrictRefines fourLeafTreeSeqChannel fourLeafPairT2Channel := by
  refine measure_strictRefinement_of_splits_base_fiber
    (F := {.abba, .baba})
    (treeSeq_refines_pairT2 fourLeafArgLaw fourLeafArgLaw_isProb 0 1) ?_ ?_
  · intro m₁ hm₁ m₂ hm₂
    rcases hm₁ with rfl | rfl <;> rcases hm₂ with rfl | rfl
    · rfl
    · exact map_dirac_eq_of_eq (measurable_pairT2Summary 4 6 0 1) pairT2_abba_eq_baba
    · exact map_dirac_eq_of_eq (measurable_pairT2Summary 4 6 0 1) pairT2_abba_eq_baba.symm
    · rfl
  · exact ⟨.abba, by simp, .baba, by simp, fourLeafArgLaw_abba_ne_baba⟩

theorem treeSeq_strictRefines_meanPairT2 :
    MeasureStrictRefines fourLeafTreeSeqChannel fourLeafMeanPairT2Channel := by
  refine measure_strictRefinement_of_splits_base_fiber
    (F := {.abba, .baba})
    (treeSeq_refines_meanPairT2 fourLeafArgLaw fourLeafArgLaw_isProb) ?_ ?_
  · intro m₁ hm₁ m₂ hm₂
    rcases hm₁ with rfl | rfl <;> rcases hm₂ with rfl | rfl
    · rfl
    · exact map_dirac_eq_of_eq (measurable_meanPairT2Summary 4 6) meanPairT2_abba_eq_baba
    · exact map_dirac_eq_of_eq (measurable_meanPairT2Summary 4 6) meanPairT2_abba_eq_baba.symm
    · rfl
  · exact ⟨.abba, by simp, .baba, by simp, fourLeafArgLaw_abba_ne_baba⟩

theorem treeSeq_strictRefines_fourLeafBalance :
    MeasureStrictRefines fourLeafTreeSeqChannel fourLeafModelBalanceChannel := by
  refine measure_strictRefinement_of_splits_base_fiber
    (F := {.abba, .baba})
    (treeSeq_refines_fourLeafBalance fourLeafArgLaw fourLeafArgLaw_isProb) ?_ ?_
  · intro m₁ hm₁ m₂ hm₂
    rcases hm₁ with rfl | rfl <;> rcases hm₂ with rfl | rfl
    · rfl
    · exact map_dirac_eq_of_eq (measurable_fourLeafBalanceSummary 6) balance_abba_eq_baba
    · exact map_dirac_eq_of_eq (measurable_fourLeafBalanceSummary 6) balance_abba_eq_baba.symm
    · rfl
  · exact ⟨.abba, by simp, .baba, by simp, fourLeafArgLaw_abba_ne_baba⟩

theorem treeSeq_strictRefines_abbaBaba :
    MeasureStrictRefines fourLeafTreeSeqChannel fourLeafAbbaBabaChannel := by
  refine measure_strictRefinement_of_splits_base_fiber
    (F := {.symPair, .catPair})
    (treeSeq_refines_abbaBaba fourLeafArgLaw fourLeafArgLaw_isProb) ?_ ?_
  · intro m₁ hm₁ m₂ hm₂
    rcases hm₁ with rfl | rfl <;> rcases hm₂ with rfl | rfl
    · rfl
    · exact map_dirac_eq_of_eq (measurable_abbaBabaSummary 6) abbaBaba_symPair_eq_catPair
    · exact map_dirac_eq_of_eq (measurable_abbaBabaSummary 6) abbaBaba_symPair_eq_catPair.symm
    · rfl
  · exact ⟨.symPair, by simp, .catPair, by simp, fourLeafArgLaw_symPair_ne_catPair⟩

noncomputable def mutationKernel (n E : ℕ) (μ : ℝ≥0) :
    Kernel (TreeSeqObs n E) (Fin E → ℕ) where
  toFun := fun G => Measure.pi fun e : Fin E => poissonMeasure (μ * (G e).weight)
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro s _
    have hseq : s = ⋃ x : s, ({x.1} : Set (Fin E → ℕ)) := by
      ext y
      simp
    have hdisj : Pairwise (Function.onFun Disjoint fun x : s => ({x.1} : Set (Fin E → ℕ))) :=
      fun a b hab => Set.disjoint_singleton.mpr (Subtype.coe_ne_coe.mpr hab)
    have hrew : (fun G : TreeSeqObs n E =>
        (Measure.pi fun e : Fin E => poissonMeasure (μ * (G e).weight)) s) =
        fun G => ∑' x : s, ∏ e : Fin E, poissonMeasure (μ * (G e).weight) {x.1 e} := by
      funext G
      conv_lhs => rw [hseq]
      rw [measure_iUnion hdisj fun x => measurableSet_singleton x.1]
      congr 1
      ext x
      exact Measure.pi_singleton _ x.1
    rw [hrew]
    refine Measurable.tsum fun x => ?_
    refine Finset.measurable_prod Finset.univ fun e _ => ?_
    exact (Measure.measurable_coe (measurableSet_singleton (x.1 e))).comp
      (measurable_poissonMeasure.comp
        (measurable_const.mul ((measurable_edge_weight n).comp (measurable_pi_apply e))))

instance mutationKernel_isMarkovKernel (n E : ℕ) (μ : ℝ≥0) :
    IsMarkovKernel (mutationKernel n E μ) where
  isProbabilityMeasure G := by
    change IsProbabilityMeasure (Measure.pi fun e : Fin E => poissonMeasure (μ * (G e).weight))
    infer_instance

noncomputable def mutatedSiteChannel {M : Type*} {n E : ℕ}
    (argLaw : M → Measure (TreeSeqObs n E))
    (hProb : ∀ m, IsProbabilityMeasure (argLaw m))
    (μ : ℝ≥0) :
    MeasureObsChannel M (Fin E → ℕ) where
  law := fun m => mutationKernel n E μ ∘ₘ argLaw m
  isProb := fun m =>
    letI := hProb m
    inferInstance

noncomputable def genotypeStatChannel {M Ω' : Type*} [MeasurableSpace Ω'] {n E : ℕ}
    (argLaw : M → Measure (TreeSeqObs n E))
    (hProb : ∀ m, IsProbabilityMeasure (argLaw m))
    (μ : ℝ≥0) (T : (Fin E → ℕ) → Ω') (hT : Measurable T) :
    MeasureObsChannel M Ω' where
  law := fun m => (mutationKernel n E μ ∘ₘ argLaw m).map T
  isProb := fun m =>
    have := hProb m
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr inferInstance

theorem mutation_channel_refines_by_treeSeq {M : Type*} {n E : ℕ}
    (argLaw : M → Measure (TreeSeqObs n E))
    (hProb : ∀ m, IsProbabilityMeasure (argLaw m))
    (μ : ℝ≥0) :
    MeasureRefines (treeSeqChannel argLaw hProb) (mutatedSiteChannel argLaw hProb μ) :=
  ⟨mutationKernel n E μ, inferInstance, fun _ => rfl⟩

theorem genotypeStat_refines_by_treeSeq {M Ω' : Type*} [MeasurableSpace Ω'] {n E : ℕ}
    (argLaw : M → Measure (TreeSeqObs n E))
    (hProb : ∀ m, IsProbabilityMeasure (argLaw m))
    (μ : ℝ≥0) (T : (Fin E → ℕ) → Ω') (hT : Measurable T) :
    MeasureRefines (treeSeqChannel argLaw hProb)
      (genotypeStatChannel argLaw hProb μ T hT) :=
  measureRefines_trans
    (mutation_channel_refines_by_treeSeq argLaw hProb μ)
    (measureRefines_of_measurable_map hT fun _ => rfl)

theorem site_tv_le_arg_tv {M : Type*} {n E : ℕ}
    (argLaw : M → Measure (TreeSeqObs n E))
    (hProb : ∀ m, IsProbabilityMeasure (argLaw m))
    (μ : ℝ≥0) (m₁ m₂ : M) :
    tvMeasure ((mutatedSiteChannel argLaw hProb μ).law m₁)
      ((mutatedSiteChannel argLaw hProb μ).law m₂) ≤
    tvMeasure ((treeSeqChannel argLaw hProb).law m₁)
      ((treeSeqChannel argLaw hProb).law m₂) :=
  measureRefines_tv_le (mutation_channel_refines_by_treeSeq argLaw hProb μ) m₁ m₂

theorem genotypeStat_tv_le_arg_tv {M Ω' : Type*} [MeasurableSpace Ω'] {n E : ℕ}
    (argLaw : M → Measure (TreeSeqObs n E))
    (hProb : ∀ m, IsProbabilityMeasure (argLaw m))
    (μ : ℝ≥0) (T : (Fin E → ℕ) → Ω') (hT : Measurable T) (m₁ m₂ : M) :
    tvMeasure ((genotypeStatChannel argLaw hProb μ T hT).law m₁)
      ((genotypeStatChannel argLaw hProb μ T hT).law m₂) ≤
    tvMeasure ((treeSeqChannel argLaw hProb).law m₁)
      ((treeSeqChannel argLaw hProb).law m₂) :=
  measureRefines_tv_le (genotypeStat_refines_by_treeSeq argLaw hProb μ T hT) m₁ m₂

theorem site_kl_le_arg_kl {M : Type*} {n E : ℕ}
    (argLaw : M → Measure (TreeSeqObs n E))
    (hProb : ∀ m, IsProbabilityMeasure (argLaw m))
    (μ : ℝ≥0) (m₁ m₂ : M) :
    InformationTheory.klDiv ((mutatedSiteChannel argLaw hProb μ).law m₁)
      ((mutatedSiteChannel argLaw hProb μ).law m₂) ≤
    InformationTheory.klDiv ((treeSeqChannel argLaw hProb).law m₁)
      ((treeSeqChannel argLaw hProb).law m₂) := by
  have := hProb m₁
  have := hProb m₂
  exact InformationTheory.klDiv_comp_right_le (argLaw m₁) (argLaw m₂) (mutationKernel n E μ)

theorem genotypeStat_kl_le_arg_kl {M Ω' : Type*} [MeasurableSpace Ω'] {n E : ℕ}
    (argLaw : M → Measure (TreeSeqObs n E))
    (hProb : ∀ m, IsProbabilityMeasure (argLaw m))
    (μ : ℝ≥0) (T : (Fin E → ℕ) → Ω') (hT : Measurable T) (m₁ m₂ : M) :
    InformationTheory.klDiv ((genotypeStatChannel argLaw hProb μ T hT).law m₁)
      ((genotypeStatChannel argLaw hProb μ T hT).law m₂) ≤
    InformationTheory.klDiv ((treeSeqChannel argLaw hProb).law m₁)
      ((treeSeqChannel argLaw hProb).law m₂) := by
  have := hProb m₁
  have := hProb m₂
  calc
    InformationTheory.klDiv ((genotypeStatChannel argLaw hProb μ T hT).law m₁)
        ((genotypeStatChannel argLaw hProb μ T hT).law m₂)
      ≤ InformationTheory.klDiv ((mutatedSiteChannel argLaw hProb μ).law m₁)
          ((mutatedSiteChannel argLaw hProb μ).law m₂) :=
        InformationTheory.klDiv_map_le _ _ hT
    _ ≤ InformationTheory.klDiv ((treeSeqChannel argLaw hProb).law m₁)
          ((treeSeqChannel argLaw hProb).law m₂) :=
        site_kl_le_arg_kl argLaw hProb μ m₁ m₂

abbrev SiteMutationObs (n E : ℕ) := Fin E → ((Fin n → Bool) × ℕ)

noncomputable def cladeMutationKernel (n E : ℕ) (μ : ℝ≥0) :
    Kernel (TreeSeqObs n E) (SiteMutationObs n E) where
  toFun := fun G =>
    Measure.pi fun e : Fin E =>
      (Measure.dirac (G e).clade).prod (poissonMeasure (μ * (G e).weight))
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro s _
    have hseq : s = ⋃ x : s, ({x.1} : Set (SiteMutationObs n E)) := by
      ext y
      simp
    have hdisj : Pairwise
        (Function.onFun Disjoint fun x : s => ({x.1} : Set (SiteMutationObs n E))) :=
      fun a b hab => Set.disjoint_singleton.mpr (Subtype.coe_ne_coe.mpr hab)
    have hrew : (fun G : TreeSeqObs n E =>
        (Measure.pi fun e : Fin E =>
          (Measure.dirac (G e).clade).prod (poissonMeasure (μ * (G e).weight))) s) =
        fun G => ∑' x : s, ∏ e : Fin E,
          Measure.dirac (G e).clade {(x.1 e).1} *
            poissonMeasure (μ * (G e).weight) {(x.1 e).2} := by
      funext G
      conv_lhs => rw [hseq]
      rw [measure_iUnion hdisj fun x => measurableSet_singleton x.1]
      congr 1
      ext x
      rw [Measure.pi_singleton]
      refine Finset.prod_congr rfl fun e _ => ?_
      have hsing : ({x.1 e} : Set ((Fin n → Bool) × ℕ)) = {(x.1 e).1} ×ˢ {(x.1 e).2} := by
        ext p
        simp [Prod.ext_iff]
      rw [hsing, Measure.prod_prod]
    rw [hrew]
    refine Measurable.tsum fun x => ?_
    refine Finset.measurable_prod Finset.univ fun e _ => ?_
    have h1 : Measurable (fun G : TreeSeqObs n E => Measure.dirac (G e).clade {(x.1 e).1}) :=
      (Measurable.of_discrete (f := fun c : Fin n → Bool =>
        Measure.dirac c {(x.1 e).1})).comp
        ((measurable_edge_clade n).comp (measurable_pi_apply e))
    have h2 : Measurable (fun G : TreeSeqObs n E =>
        poissonMeasure (μ * (G e).weight) {(x.1 e).2}) :=
      (Measure.measurable_coe (measurableSet_singleton (x.1 e).2)).comp
        (measurable_poissonMeasure.comp
          (measurable_const.mul ((measurable_edge_weight n).comp (measurable_pi_apply e))))
    exact h1.mul h2

instance cladeMutationKernel_isMarkovKernel (n E : ℕ) (μ : ℝ≥0) :
    IsMarkovKernel (cladeMutationKernel n E μ) where
  isProbabilityMeasure G := by
    change IsProbabilityMeasure
      (Measure.pi fun e : Fin E =>
        (Measure.dirac (G e).clade).prod (poissonMeasure (μ * (G e).weight)))
    infer_instance

noncomputable def cladeMutatedSiteChannel {M : Type*} {n E : ℕ}
    (argLaw : M → Measure (TreeSeqObs n E))
    (hProb : ∀ m, IsProbabilityMeasure (argLaw m))
    (μ : ℝ≥0) :
    MeasureObsChannel M (SiteMutationObs n E) where
  law := fun m => cladeMutationKernel n E μ ∘ₘ argLaw m
  isProb := fun m =>
    letI := hProb m
    inferInstance

noncomputable def cladeGenotypeStatChannel {M Ω' : Type*} [MeasurableSpace Ω'] {n E : ℕ}
    (argLaw : M → Measure (TreeSeqObs n E))
    (hProb : ∀ m, IsProbabilityMeasure (argLaw m))
    (μ : ℝ≥0) (T : SiteMutationObs n E → Ω') (hT : Measurable T) :
    MeasureObsChannel M Ω' where
  law := fun m => (cladeMutationKernel n E μ ∘ₘ argLaw m).map T
  isProb := fun m =>
    have := hProb m
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr inferInstance

def siteCladeSizeCount (n E : ℕ) (k : ℕ) (X : SiteMutationObs n E) : ℕ :=
  ∑ e : Fin E,
    if (Finset.univ.filter fun i : Fin n => (X e).1 i = true).card = k then (X e).2 else 0

def siteSfsSummary (n E : ℕ) (X : SiteMutationObs n E) : Fin (n - 1) → ℕ :=
  fun k => siteCladeSizeCount n E (k.1 + 1) X

theorem measurable_siteCladeSizeCount (n E : ℕ) (k : ℕ) :
    Measurable (siteCladeSizeCount n E k) := by
  unfold siteCladeSizeCount
  refine Finset.measurable_sum Finset.univ fun e _ => ?_
  have hclade : Measurable (fun X : SiteMutationObs n E => (X e).1) :=
    measurable_fst.comp (measurable_pi_apply e)
  have hcount : Measurable (fun X : SiteMutationObs n E => (X e).2) :=
    measurable_snd.comp (measurable_pi_apply e)
  have hset : MeasurableSet
      {X : SiteMutationObs n E |
        (Finset.univ.filter fun i : Fin n => (X e).1 i = true).card = k} :=
    (MeasurableSet.of_discrete (s := {c : Fin n → Bool |
      (Finset.univ.filter fun i : Fin n => c i = true).card = k})).preimage hclade
  exact Measurable.ite hset hcount measurable_const

theorem measurable_siteSfsSummary (n E : ℕ) :
    Measurable (siteSfsSummary n E) :=
  measurable_pi_iff.mpr fun k => measurable_siteCladeSizeCount n E (k.1 + 1)

def siteAbbaCount (E : ℕ) (X : SiteMutationObs 4 E) : ℕ :=
  open Classical in
  ∑ e : Fin E, if (X e).1 = abbaClade then (X e).2 else 0

def siteBabaCount (E : ℕ) (X : SiteMutationObs 4 E) : ℕ :=
  open Classical in
  ∑ e : Fin E, if (X e).1 = babaClade then (X e).2 else 0

def siteAbbaBabaSummary (E : ℕ) (X : SiteMutationObs 4 E) : ℕ × ℕ :=
  (siteAbbaCount E X, siteBabaCount E X)

private lemma measurable_siteCladeCount (E : ℕ) (target : Fin 4 → Bool) :
    Measurable (fun X : SiteMutationObs 4 E =>
      open Classical in
      ∑ e : Fin E, if (X e).1 = target then (X e).2 else 0) := by
  classical
  refine Finset.measurable_sum Finset.univ fun e _ => ?_
  have hclade : Measurable (fun X : SiteMutationObs 4 E => (X e).1) :=
    measurable_fst.comp (measurable_pi_apply e)
  have hcount : Measurable (fun X : SiteMutationObs 4 E => (X e).2) :=
    measurable_snd.comp (measurable_pi_apply e)
  have hset : MeasurableSet {X : SiteMutationObs 4 E | (X e).1 = target} :=
    (MeasurableSet.of_discrete (s := {target})).preimage hclade
  exact Measurable.ite hset hcount measurable_const

theorem measurable_siteAbbaCount (E : ℕ) :
    Measurable (siteAbbaCount E) :=
  measurable_siteCladeCount E abbaClade

theorem measurable_siteBabaCount (E : ℕ) :
    Measurable (siteBabaCount E) :=
  measurable_siteCladeCount E babaClade

theorem measurable_siteAbbaBabaSummary (E : ℕ) :
    Measurable (siteAbbaBabaSummary E) :=
  (measurable_siteAbbaCount E).prodMk (measurable_siteBabaCount E)

theorem cladeMutation_channel_refines_by_treeSeq {M : Type*} {n E : ℕ}
    (argLaw : M → Measure (TreeSeqObs n E))
    (hProb : ∀ m, IsProbabilityMeasure (argLaw m))
    (μ : ℝ≥0) :
    MeasureRefines (treeSeqChannel argLaw hProb)
      (cladeMutatedSiteChannel argLaw hProb μ) :=
  ⟨cladeMutationKernel n E μ, inferInstance, fun _ => rfl⟩

private lemma map_cladeMutationKernel_forgetClades (n E : ℕ) (μ : ℝ≥0) (G : TreeSeqObs n E) :
    (cladeMutationKernel n E μ G).map (fun X e => (X e).2) = mutationKernel n E μ G := by
  have hmeas : Measurable (fun X : SiteMutationObs n E => fun e : Fin E => (X e).2) :=
    measurable_pi_iff.mpr fun e => measurable_snd.comp (measurable_pi_apply e)
  apply Measure.ext
  intro s _
  have hseq : s = ⋃ y : s, ({y.1} : Set (Fin E → ℕ)) := by
    ext z
    simp
  have hdisj : Pairwise (Function.onFun Disjoint fun y : s => ({y.1} : Set (Fin E → ℕ))) :=
    fun a b hab => Set.disjoint_singleton.mpr (Subtype.coe_ne_coe.mpr hab)
  rw [hseq, measure_iUnion hdisj fun y => measurableSet_singleton y.1,
    measure_iUnion hdisj fun y => measurableSet_singleton y.1]
  congr 1
  ext y
  rw [Measure.map_apply hmeas (measurableSet_singleton y.1)]
  have hpre : (fun X : SiteMutationObs n E => fun e : Fin E => (X e).2) ⁻¹' {y.1} =
      Set.univ.pi fun e : Fin E => (Set.univ : Set (Fin n → Bool)) ×ˢ {y.1 e} := by
    ext X
    simp [funext_iff]
  change (Measure.pi fun e : Fin E =>
    (Measure.dirac (G e).clade).prod (poissonMeasure (μ * (G e).weight)))
    ((fun X : SiteMutationObs n E => fun e : Fin E => (X e).2) ⁻¹' {y.1}) =
    (Measure.pi fun e : Fin E => poissonMeasure (μ * (G e).weight)) {y.1}
  rw [hpre, Measure.pi_pi, Measure.pi_singleton]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [Measure.prod_prod, measure_univ, one_mul]

theorem cladeMutatedSite_refines_mutatedSite {M : Type*} {n E : ℕ}
    (argLaw : M → Measure (TreeSeqObs n E))
    (hProb : ∀ m, IsProbabilityMeasure (argLaw m))
    (μ : ℝ≥0) :
    MeasureRefines (cladeMutatedSiteChannel argLaw hProb μ)
      (mutatedSiteChannel argLaw hProb μ) := by
  have hmeas : Measurable (fun X : SiteMutationObs n E => fun e : Fin E => (X e).2) :=
    measurable_pi_iff.mpr fun e => measurable_snd.comp (measurable_pi_apply e)
  refine measureRefines_of_measurable_map hmeas fun m => ?_
  change (cladeMutationKernel n E μ ∘ₘ argLaw m).map (fun X e => (X e).2) =
    mutationKernel n E μ ∘ₘ argLaw m
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hmeas hs,
    Measure.bind_apply (hmeas hs) (Kernel.aemeasurable _),
    Measure.bind_apply hs (Kernel.aemeasurable _)]
  refine lintegral_congr fun G => ?_
  rw [← Measure.map_apply hmeas hs, map_cladeMutationKernel_forgetClades]

theorem cladeGenotypeStat_refines_by_treeSeq {M Ω' : Type*} [MeasurableSpace Ω'] {n E : ℕ}
    (argLaw : M → Measure (TreeSeqObs n E))
    (hProb : ∀ m, IsProbabilityMeasure (argLaw m))
    (μ : ℝ≥0) (T : SiteMutationObs n E → Ω') (hT : Measurable T) :
    MeasureRefines (treeSeqChannel argLaw hProb)
      (cladeGenotypeStatChannel argLaw hProb μ T hT) :=
  measureRefines_trans
    (cladeMutation_channel_refines_by_treeSeq argLaw hProb μ)
    (measureRefines_of_measurable_map hT fun _ => rfl)

theorem cladeSite_tv_le_arg_tv {M : Type*} {n E : ℕ}
    (argLaw : M → Measure (TreeSeqObs n E))
    (hProb : ∀ m, IsProbabilityMeasure (argLaw m))
    (μ : ℝ≥0) (m₁ m₂ : M) :
    tvMeasure ((cladeMutatedSiteChannel argLaw hProb μ).law m₁)
      ((cladeMutatedSiteChannel argLaw hProb μ).law m₂) ≤
    tvMeasure ((treeSeqChannel argLaw hProb).law m₁)
      ((treeSeqChannel argLaw hProb).law m₂) :=
  measureRefines_tv_le (cladeMutation_channel_refines_by_treeSeq argLaw hProb μ) m₁ m₂

theorem cladeGenotypeStat_tv_le_arg_tv {M Ω' : Type*} [MeasurableSpace Ω'] {n E : ℕ}
    (argLaw : M → Measure (TreeSeqObs n E))
    (hProb : ∀ m, IsProbabilityMeasure (argLaw m))
    (μ : ℝ≥0) (T : SiteMutationObs n E → Ω') (hT : Measurable T) (m₁ m₂ : M) :
    tvMeasure ((cladeGenotypeStatChannel argLaw hProb μ T hT).law m₁)
      ((cladeGenotypeStatChannel argLaw hProb μ T hT).law m₂) ≤
    tvMeasure ((treeSeqChannel argLaw hProb).law m₁)
      ((treeSeqChannel argLaw hProb).law m₂) :=
  measureRefines_tv_le (cladeGenotypeStat_refines_by_treeSeq argLaw hProb μ T hT) m₁ m₂

theorem cladeSite_kl_le_arg_kl {M : Type*} {n E : ℕ}
    (argLaw : M → Measure (TreeSeqObs n E))
    (hProb : ∀ m, IsProbabilityMeasure (argLaw m))
    (μ : ℝ≥0) (m₁ m₂ : M) :
    InformationTheory.klDiv ((cladeMutatedSiteChannel argLaw hProb μ).law m₁)
      ((cladeMutatedSiteChannel argLaw hProb μ).law m₂) ≤
    InformationTheory.klDiv ((treeSeqChannel argLaw hProb).law m₁)
      ((treeSeqChannel argLaw hProb).law m₂) := by
  have := hProb m₁
  have := hProb m₂
  exact InformationTheory.klDiv_comp_right_le (argLaw m₁) (argLaw m₂)
    (cladeMutationKernel n E μ)

theorem cladeGenotypeStat_kl_le_arg_kl {M Ω' : Type*} [MeasurableSpace Ω'] {n E : ℕ}
    (argLaw : M → Measure (TreeSeqObs n E))
    (hProb : ∀ m, IsProbabilityMeasure (argLaw m))
    (μ : ℝ≥0) (T : SiteMutationObs n E → Ω') (hT : Measurable T) (m₁ m₂ : M) :
    InformationTheory.klDiv ((cladeGenotypeStatChannel argLaw hProb μ T hT).law m₁)
      ((cladeGenotypeStatChannel argLaw hProb μ T hT).law m₂) ≤
    InformationTheory.klDiv ((treeSeqChannel argLaw hProb).law m₁)
      ((treeSeqChannel argLaw hProb).law m₂) := by
  have := hProb m₁
  have := hProb m₂
  calc
    InformationTheory.klDiv ((cladeGenotypeStatChannel argLaw hProb μ T hT).law m₁)
        ((cladeGenotypeStatChannel argLaw hProb μ T hT).law m₂)
      ≤ InformationTheory.klDiv ((cladeMutatedSiteChannel argLaw hProb μ).law m₁)
          ((cladeMutatedSiteChannel argLaw hProb μ).law m₂) :=
        InformationTheory.klDiv_map_le _ _ hT
    _ ≤ InformationTheory.klDiv ((treeSeqChannel argLaw hProb).law m₁)
          ((treeSeqChannel argLaw hProb).law m₂) :=
        cladeSite_kl_le_arg_kl argLaw hProb μ m₁ m₂

noncomputable def edgePresenceProb (r : ℝ≥0) (b : Bool) : ℝ :=
  if b then 1 - Real.exp (-(r : ℝ)) else Real.exp (-(r : ℝ))

theorem edgePresenceProb_nonneg (r : ℝ≥0) (b : Bool) :
    0 ≤ edgePresenceProb r b := by
  cases b
  · simp [edgePresenceProb, Real.exp_nonneg]
  · simp only [edgePresenceProb, ↓reduceIte, sub_nonneg]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr r.coe_nonneg)

theorem edgePresenceProb_sum (r : ℝ≥0) :
    ∑ b : Bool, edgePresenceProb r b = 1 := by
  simp [edgePresenceProb]

theorem poissonMeasure_real_zero_eq_edgePresenceProb (r : ℝ≥0) :
    (poissonMeasure r).real {0} = edgePresenceProb r false := by
  rw [poissonMeasure_real_singleton]
  simp [edgePresenceProb]

theorem poissonMeasure_real_pos_eq_edgePresenceProb (r : ℝ≥0) :
    (poissonMeasure r).real {k : ℕ | 0 < k} = edgePresenceProb r true := by
  have hset : ({k : ℕ | 0 < k} : Set ℕ) = ({0} : Set ℕ)ᶜ := by
    ext k
    simp [Nat.pos_iff_ne_zero]
  rw [hset, probReal_compl_eq_one_sub (measurableSet_singleton 0),
    poissonMeasure_real_zero_eq_edgePresenceProb]
  simp [edgePresenceProb]

noncomputable def poissonPresenceKernel {G : Type*} [Fintype G] {n E : ℕ}
    (edges : G → TreeSeqObs n E) (μ : ℝ≥0) (g : G) :
    FiniteLaw (Fin E → Bool) where
  mass := fun x => ∏ e : Fin E, edgePresenceProb (μ * (edges g e).weight) (x e)
  nonneg := fun x => Finset.prod_nonneg fun e _ => edgePresenceProb_nonneg _ _
  total := by
    rw [← Fintype.prod_sum]
    simp_rw [edgePresenceProb_sum, Finset.prod_const_one]

theorem poissonPresenceKernel_allFalse_pos {G : Type*} [Fintype G] {n E : ℕ}
    (edges : G → TreeSeqObs n E) (μ : ℝ≥0) (g : G) :
    0 < (poissonPresenceKernel edges μ g).mass (fun _ => false) := by
  change 0 < ∏ e : Fin E, edgePresenceProb (μ * (edges g e).weight) false
  refine Finset.prod_pos fun e _ => ?_
  simp [edgePresenceProb, Real.exp_pos]

theorem arg_fisher_eq_site_fisher_add_louis_loss {G : Type*} [Fintype G] {n E : ℕ}
    (p : ℝ → FiniteLaw G) (edges : G → TreeSeqObs n E) (μ : ℝ≥0) (θ : ℝ)
    (hd : ∀ g, DifferentiableAt ℝ (fun t => (p t).mass g) θ) :
    fisherScore (fun t g => (p t).mass g) θ =
      fisherScore (fun t x => (pushK (p t) (poissonPresenceKernel edges μ)).mass x) θ +
        kernelScoreLoss (p θ) (poissonPresenceKernel edges μ) (parameterScore p θ) :=
  fisherScore_eq_pushK_add_loss p (poissonPresenceKernel edges μ) θ hd

theorem site_fisher_le_arg_fisher {G : Type*} [Fintype G] {n E : ℕ}
    (p : ℝ → FiniteLaw G) (edges : G → TreeSeqObs n E) (μ : ℝ≥0) (θ : ℝ)
    (hd : ∀ g, DifferentiableAt ℝ (fun t => (p t).mass g) θ) :
    fisherScore (fun t x => (pushK (p t) (poissonPresenceKernel edges μ)).mass x) θ ≤
      fisherScore (fun t g => (p t).mass g) θ :=
  fisherScore_pushK_le p (poissonPresenceKernel edges μ) θ hd

theorem site_fisher_lt_arg_fisher_of_finite_mu {G : Type*} [Fintype G] {n E : ℕ}
    (p : ℝ → FiniteLaw G) (edges : G → TreeSeqObs n E) (μ : ℝ≥0) (θ : ℝ)
    (hd : ∀ g, DifferentiableAt ℝ (fun t => (p t).mass g) θ)
    {g₁ g₂ : G} (hg₁ : 0 < (p θ).mass g₁) (hg₂ : 0 < (p θ).mass g₂)
    (hscore : parameterScore p θ g₁ ≠ parameterScore p θ g₂) :
    fisherScore (fun t x => (pushK (p t) (poissonPresenceKernel edges μ)).mass x) θ <
      fisherScore (fun t g => (p t).mass g) θ ∧
    0 < kernelScoreLoss (p θ) (poissonPresenceKernel edges μ) (parameterScore p θ) := by
  let K := poissonPresenceKernel edges μ
  have hle : fisherScore (fun t x => (pushK (p t) K).mass x) θ ≤
      fisherScore (fun t g => (p t).mass g) θ :=
    fisherScore_pushK_le p K θ hd
  have hne : fisherScore (fun t x => (pushK (p t) K).mass x) θ ≠
      fisherScore (fun t g => (p t).mass g) θ := by
    intro heq
    have hall := (fisherScore_pushK_eq_iff p K θ hd).mp heq
    have h1 : 0 < (jointLaw (p θ) K).mass (g₁, fun _ => false) :=
      mul_pos hg₁ (poissonPresenceKernel_allFalse_pos edges μ g₁)
    have h2 : 0 < (jointLaw (p θ) K).mass (g₂, fun _ => false) :=
      mul_pos hg₂ (poissonPresenceKernel_allFalse_pos edges μ g₂)
    exact hscore (hall g₁ g₂ (fun _ => false) h1 h2)
  have hlt : fisherScore (fun t x => (pushK (p t) K).mass x) θ <
      fisherScore (fun t g => (p t).mass g) θ :=
    lt_of_le_of_ne hle hne
  have hdeq := arg_fisher_eq_site_fisher_add_louis_loss p edges μ θ hd
  exact ⟨hlt, by linarith⟩

end Rhone.Statistics.ARG.TreeSequenceSufficiency
