/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.NumberTheory.Harmonic.Int
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Tactic
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.Probability.Independence.Integration
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.Order.Cadlag
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Order.Real
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed
public import Mathlib.Algebra.Order.GroupWithZero.OrderIso
public import Mathlib.Data.Fin.SuccPred
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Monotone.Union
public import Mathlib.Topology.Order.MonotoneContinuity
public import Mathlib.Tactic.FinCases
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Topology.Order.WithTop
public import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.FiniteMeasureExt
public import Mathlib.Probability.Process.FiniteDimensionalLaws
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Topology.Instances.NNReal.Lemmas

/-! # Selected Ξ-Fleming–Viot martingale problem and Ξ-ASG moment duality -/

set_option maxSynthPendingDepth 3

@[expose] public section

elab "clear_aux_proof_cache" : command =>
  Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

elab "set_main_module " m:ident : command =>
  Lean.modifyEnv fun env => env.setMainModule m.getId

-- namespaces opened by the copied modules
namespace Rhone.Combinatorics
end Rhone.Combinatorics
namespace Rhone.MarkovChain.PhaseType
end Rhone.MarkovChain.PhaseType

clear_aux_proof_cache
set_main_module Rhone.Coalescent.Kingman
namespace Rhone.Coalescent
open Finset Rhone.Combinatorics
def coalRate (k : ℕ) : ℚ := k * (k - 1) / 2
end Rhone.Coalescent

clear_aux_proof_cache
set_main_module Rhone.MarkovChain.RateChain
namespace Rhone.MarkovChain
open Finset
structure RateChain (S : Type*) [Fintype S] where
  Q : Matrix S S ℝ
  off_diag_nonneg : ∀ x y, x ≠ y → 0 ≤ Q x y
  row_sum : ∀ x, ∑ y, Q x y = 0
end Rhone.MarkovChain

clear_aux_proof_cache
set_main_module Rhone.Coalescent.KingmanChain
namespace Rhone.Coalescent
open Finset MeasureTheory MarkovChain
open scoped ENNReal
noncomputable def blockQ (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun k j =>
  (coalRate k : ℝ) * ((if (j : ℕ) + 1 = k then 1 else 0) - (if j = k then 1 else 0))
variable (n : ℕ)
end Rhone.Coalescent

clear_aux_proof_cache
set_main_module Rhone.Coalescent.ExchangeablePartition.PaintboxMeasure
namespace Rhone.Coalescent.ExchangeablePartition
open MeasureTheory ProbabilityTheory
noncomputable def iidColourMeasure (p : PMF ℕ) : Measure (ℕ → ℕ) :=
  Measure.infinitePi (fun _ : ℕ => p.toMeasure)

instance iidColourMeasure_isProbabilityMeasure (p : PMF ℕ) :
    IsProbabilityMeasure (iidColourMeasure p) := by
  unfold iidColourMeasure
  infer_instance
end Rhone.Coalescent.ExchangeablePartition

clear_aux_proof_cache
set_main_module Rhone.Coalescent.ExchangeablePartition.RankedPaintbox
namespace Rhone.Coalescent.ExchangeablePartition
open MeasureTheory ProbabilityTheory Set
def RankedMass := {p : PMF ℕ // Antitone (fun n => p (n + 1))}

instance rankedMassMeasurableSpace : MeasurableSpace RankedMass :=
  MeasurableSpace.comap (fun s : RankedMass => fun n => s.1 n) inferInstance
end Rhone.Coalescent.ExchangeablePartition

clear_aux_proof_cache
set_main_module Rhone.Coalescent.Xi.PaintboxCollision
namespace Rhone.Coalescent.ExchangeablePartition
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable def paintboxCollisionMass (p : RankedMass) : ℝ≥0∞ :=
  ∑' n, (p.1 (n + 1)) ^ 2
end Rhone.Coalescent.ExchangeablePartition

clear_aux_proof_cache
set_main_module Rhone.MarkovChain.Semigroup
namespace Rhone.MarkovChain.RateChain
open Finset NormedSpace
variable {S : Type*} [Fintype S] [DecidableEq S] (R : RateChain S)
noncomputable def semigroup (t : ℝ) : Matrix S S ℝ := exp (t • R.Q)
end Rhone.MarkovChain.RateChain

clear_aux_proof_cache
set_main_module Rhone.Coalescent.Xi.PaintboxCoagulation
namespace Rhone.Coalescent.ExchangeablePartition
open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal
variable {α : Type*} [Fintype α] [DecidableEq α]
def xiColourTag {b : ℕ} (x : Fin b → ℕ) (i : Fin b) : Sum (Fin b) ℕ :=
  if x i = 0 then Sum.inl i else Sum.inr (x i)

scoped instance xiPartitionMeasurableSpace :
    MeasurableSpace (Finpartition (Finset.univ : Finset α)) := ⊤

scoped instance xiPartitionDiscreteMeasurableSpace :
    DiscreteMeasurableSpace (Finpartition (Finset.univ : Finset α)) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩
attribute [local instance] xiPartitionMeasurableSpace xiPartitionDiscreteMeasurableSpace
end Rhone.Coalescent.ExchangeablePartition

clear_aux_proof_cache
set_main_module Rhone.Coalescent.Xi.BlockCountTreeMoments
namespace Rhone.Coalescent
open MeasureTheory ProbabilityTheory Set Finset Matrix MarkovChain MarkovChain.PhaseType
  Rhone.Coalescent.ExchangeablePartition
open scoped ENNReal
attribute [local instance] xiPartitionMeasurableSpace xiPartitionDiscreteMeasurableSpace
variable {Ξ : Measure RankedMass} [IsFiniteMeasure Ξ]
noncomputable def xiColourCount (k : ℕ) (z : ℕ → ℕ) : ℕ :=
  (Finset.univ.image (fun i : Fin k => xiColourTag (fun j : Fin k => z j.val) i)).card

open Classical in
noncomputable def xiBlockQ (p : RankedMass) {n : ℕ} (k j : Fin (n + 1)) : ℝ :=
  if paintboxCollisionMass p = 0 then blockQ n k j else
    ((iidColourMeasure p.1 {z | xiColourCount k z = j}).toReal - if j = k then 1 else 0) /
      (paintboxCollisionMass p).toReal

noncomputable def xiBlockRate (Ξ : Measure RankedMass) {n : ℕ} (k j : Fin (n + 1)) : ℝ :=
  ∫ p, xiBlockQ p k j ∂Ξ
end Rhone.Coalescent

clear_aux_proof_cache
set_main_module Rhone.External.RandomTrees.Skorokhod.TimeChange
section
open Set
namespace Rhone.MarkovChain.External.RandomTrees.Skorokhod
abbrev TimeChange (T : ℝ) := Set.Icc (0 : ℝ) T ≃o Set.Icc (0 : ℝ) T
variable {T : ℝ}
theorem TimeChange.apply_top (σ : TimeChange T) (hT : 0 ≤ T) :
    σ ⟨T, by simp [hT]⟩ = ⟨T, by simp [hT]⟩ := by
  apply Subtype.ext
  have hpre : (σ.symm ⟨T, by simp [hT]⟩ : ℝ) ≤ T :=
    (σ.symm ⟨T, by simp [hT]⟩).property.2
  have hpre' : σ.symm ⟨T, by simp [hT]⟩ ≤ (⟨T, by simp [hT]⟩ : Set.Icc (0 : ℝ) T) := by
    exact hpre
  have hmono := σ.monotone hpre'
  have hmono' : T ≤ (σ ⟨T, by simp [hT]⟩ : ℝ) := by
    exact (Subtype.coe_le_coe).2 (by simpa only [OrderIso.apply_symm_apply] using hmono)
  have hle : T ≤ (σ ⟨T, by simp [hT]⟩ : ℝ) := hmono'
  exact le_antisymm (σ ⟨T, by simp [hT]⟩).property.2 hle

theorem TimeChange.abs_sub_le (σ : TimeChange T) (_hT : 0 ≤ T) (t : Set.Icc (0 : ℝ) T) :
    |(σ t : ℝ) - t| ≤ T := by
  have ht := t.property
  have hσ := (σ t).property
  rw [abs_le]
  rcases ht with ⟨ht0, htT⟩
  rcases hσ with ⟨hσ0, hσT⟩
  constructor <;> linarith

theorem TimeChange.iSup_abs_sub_symm (σ : TimeChange T) :
    (⨆ t : Set.Icc (0 : ℝ) T, |(σ.symm t : ℝ) - t|) =
      ⨆ t : Set.Icc (0 : ℝ) T, |(σ t : ℝ) - t| := by
  calc
    (⨆ t : Set.Icc (0 : ℝ) T, |(σ.symm t : ℝ) - t|) =
        ⨆ t : Set.Icc (0 : ℝ) T, |(σ (σ.symm t) : ℝ) - σ.symm t| := by
          apply iSup_congr
          intro t
          rw [σ.apply_symm_apply]
          simp only [abs_sub_comm]
    _ = ⨆ t : Set.Icc (0 : ℝ) T, |(σ t : ℝ) - t| := by
          exact Equiv.iSup_comp
            (g := fun t : Set.Icc (0 : ℝ) T => |(σ t : ℝ) - t|) σ.symm.toEquiv
end Rhone.MarkovChain.External.RandomTrees.Skorokhod
end

clear_aux_proof_cache
set_main_module Rhone.External.RandomTrees.Skorokhod.Basic
section
open Set Filter Topology
namespace Rhone.MarkovChain.External.RandomTrees.Skorokhod
structure D (T : ℝ) (E : Type*) [TopologicalSpace E] where
  toFun : Set.Icc (0 : ℝ) T → E
  isCadlag' : IsCadlag toFun
variable {T : ℝ} {E : Type*}
instance [TopologicalSpace E] : FunLike (D T E) (Set.Icc (0 : ℝ) T) E where
  coe := D.toFun
  coe_injective f g h := by cases f; cases g; congr

theorem isCadlag [TopologicalSpace E] (f : D T E) : IsCadlag f := f.isCadlag'

@[ext] theorem ext [TopologicalSpace E] {f g : D T E} (h : ∀ t, f t = g t) : f = g :=
  DFunLike.ext f g h

noncomputable def j1Dist [PseudoMetricSpace E] (f g : D T E) : ℝ :=
  ⨅ σ : TimeChange T, max (⨆ t, |((σ t : ℝ)) - t|) (⨆ t, dist (f t) (g (σ t)))

private noncomputable def j1Cost [PseudoMetricSpace E] (f g : D T E) (σ : TimeChange T) : ℝ :=
  max (⨆ t, |((σ t : ℝ)) - t|) (⨆ t, dist (f t) (g (σ t)))

private instance : Nonempty (TimeChange T) := ⟨OrderIso.refl _⟩

private theorem iSup_eq_zero_of_neg (hT : T < 0) (u : Set.Icc (0 : ℝ) T → ℝ) :
    (⨆ t, u t) = 0 := by
  have hempty : IsEmpty (Set.Icc (0 : ℝ) T) :=
    ⟨fun t => (not_le_of_gt hT) (le_trans t.property.1 t.property.2)⟩
  rw [@iSup_of_empty' ℝ _ _ hempty]
  simp

private theorem bddAbove_displacement (hT : 0 ≤ T) (σ : TimeChange T) :
    BddAbove (Set.range fun t : Set.Icc (0 : ℝ) T => |((σ t : ℝ)) - t|) := by
  refine ⟨T, ?_⟩
  rintro x ⟨t, rfl⟩
  exact TimeChange.abs_sub_le σ hT t

theorem bddAbove_range_dist [PseudoMetricSpace E] (f g : D T E) (σ : TimeChange T) :
    BddAbove (Set.range fun t => dist (f t) (g (σ t))) := by
  by_cases hT : 0 ≤ T
  · have hcompactSpace : CompactSpace (Set.Icc (0 : ℝ) T) := inferInstance
    have hcompact : IsCompact (Set.univ : Set (Set.Icc (0 : ℝ) T)) :=
      @isCompact_univ (Set.Icc (0 : ℝ) T) _ hcompactSpace
    have hfBound : Bornology.IsBounded (f '' Set.univ) :=
      isBounded_image_of_isCadlag_of_isCompact (isCadlag f) hcompact
    have hgBound : Bornology.IsBounded (g '' Set.univ) :=
      isBounded_image_of_isCadlag_of_isCompact (isCadlag g) hcompact
    obtain ⟨Cf, hCf⟩ := Metric.isBounded_image_iff.mp hfBound
    obtain ⟨Cg, hCg⟩ := Metric.isBounded_image_iff.mp hgBound
    let t₀ : Set.Icc (0 : ℝ) T := ⟨0, by simp [hT]⟩
    refine ⟨Cf + dist (f t₀) (g t₀) + Cg, ?_⟩
    rintro x ⟨t, rfl⟩
    have hleft := hCf t (Set.mem_univ _) t₀ (Set.mem_univ _)
    have hright := hCg t₀ (Set.mem_univ _) (σ t) (Set.mem_univ _)
    calc
      dist (f t) (g (σ t)) ≤ dist (f t) (f t₀) + dist (f t₀) (g t₀) +
          dist (g t₀) (g (σ t)) := dist_triangle4 _ _ _ _
      _ ≤ Cf + dist (f t₀) (g t₀) + Cg := by linarith
  · refine ⟨0, ?_⟩
    rintro x ⟨t, rfl⟩
    exact (hT (le_trans t.property.1 t.property.2)).elim

private theorem j1Cost_nonneg [PseudoMetricSpace E] (f g : D T E) (σ : TimeChange T) :
    0 ≤ j1Cost f g σ := by
  by_cases hT : 0 ≤ T
  · have htime : 0 ≤ ⨆ t : Set.Icc (0 : ℝ) T, |((σ t : ℝ)) - t| :=
      le_ciSup_of_le (bddAbove_displacement hT σ) ⟨0, by simp [hT]⟩ (abs_nonneg _)
    have hpath : 0 ≤ ⨆ t : Set.Icc (0 : ℝ) T, dist (f t) (g (σ t)) :=
      le_ciSup_of_le (bddAbove_range_dist f g σ) ⟨0, by simp [hT]⟩ (dist_nonneg)
    exact le_max_of_le_left htime
  · have hneg : T < 0 := lt_of_not_ge hT
    simp [j1Cost, iSup_eq_zero_of_neg hneg]

private theorem j1Dist_nonneg [PseudoMetricSpace E] (f g : D T E) : 0 ≤ j1Dist f g := by
  change 0 ≤ ⨅ σ : TimeChange T, j1Cost f g σ
  exact le_ciInf fun σ => j1Cost_nonneg f g σ

private theorem j1Dist_le_cost [PseudoMetricSpace E] (f g : D T E) (σ : TimeChange T) :
    j1Dist f g ≤ j1Cost f g σ := by
  have hbelow : BddBelow (Set.range fun τ : TimeChange T => j1Cost f g τ) := by
    refine ⟨0, ?_⟩
    rintro x ⟨τ, rfl⟩
    exact j1Cost_nonneg f g τ
  change (⨅ τ : TimeChange T, j1Cost f g τ) ≤ j1Cost f g σ
  exact ciInf_le hbelow σ

private theorem j1Cost_refl [PseudoMetricSpace E] (f : D T E) :
    j1Cost f f (OrderIso.refl _) = 0 := by
  by_cases hT : 0 ≤ T
  · simp [j1Cost]
  · have hneg : T < 0 := lt_of_not_ge hT
    simp [j1Cost, iSup_eq_zero_of_neg hneg]

private theorem j1Cost_symm [PseudoMetricSpace E] (f g : D T E) (σ : TimeChange T) :
    j1Cost g f σ.symm = j1Cost f g σ := by
  unfold j1Cost
  rw [TimeChange.iSup_abs_sub_symm]
  congr 1
  calc
    (⨆ t : Set.Icc (0 : ℝ) T, dist (g t) (f (σ.symm t))) =
        ⨆ t : Set.Icc (0 : ℝ) T, dist (g (σ t)) (f (σ.symm (σ t))) :=
          (Equiv.iSup_comp
            (g := fun t : Set.Icc (0 : ℝ) T => dist (g t) (f (σ.symm t))) σ.toEquiv).symm
    _ = ⨆ t : Set.Icc (0 : ℝ) T, dist (f t) (g (σ t)) := by
          apply iSup_congr
          intro t
          rw [σ.symm_apply_apply, dist_comm]

private theorem j1Cost_trans_le [MetricSpace E] (hT : 0 ≤ T) (f g h : D T E)
    (σ τ : TimeChange T) :
    j1Cost f h (σ.trans τ) ≤ j1Cost f g σ + j1Cost g h τ := by
  have hσdisp := bddAbove_displacement hT σ
  have hτdisp := bddAbove_displacement hT τ
  have hσpath := bddAbove_range_dist f g σ
  have hτpath := bddAbove_range_dist g h τ
  have hrangeTime :
      (Set.range fun t : Set.Icc (0 : ℝ) T => |((σ.trans τ t : ℝ)) - t|).Nonempty :=
    ⟨_, ⟨⟨0, by simp [hT]⟩, rfl⟩⟩
  have htime :
      (⨆ t : Set.Icc (0 : ℝ) T, |((σ.trans τ t : ℝ)) - t|) ≤
        (⨆ t : Set.Icc (0 : ℝ) T, |((σ t : ℝ)) - t|) +
          (⨆ t : Set.Icc (0 : ℝ) T, |((τ t : ℝ)) - t|) := by
    refine csSup_le hrangeTime ?_
    rintro x ⟨t, rfl⟩
    have h₁ : |((σ t : ℝ)) - t| ≤ ⨆ s : Set.Icc (0 : ℝ) T, |((σ s : ℝ)) - s| :=
      le_ciSup_of_le hσdisp t le_rfl
    have h₂ : |((τ (σ t) : ℝ)) - σ t| ≤ ⨆ s : Set.Icc (0 : ℝ) T, |((τ s : ℝ)) - s| :=
      le_ciSup_of_le hτdisp (σ t) le_rfl
    have htri : |((τ (σ t) : ℝ) - (t : ℝ))| ≤
        |((τ (σ t) : ℝ) - (σ t : ℝ))| + |((σ t : ℝ) - (t : ℝ))| := by
      calc
        |((τ (σ t) : ℝ) - (t : ℝ))| =
            |(((τ (σ t) : ℝ) - (σ t : ℝ)) + ((σ t : ℝ) - (t : ℝ)))| := by congr 1; ring
        _ ≤ |((τ (σ t) : ℝ) - (σ t : ℝ))| + |((σ t : ℝ) - (t : ℝ))| := abs_add_le _ _
    calc
      |((σ.trans τ t : ℝ)) - t| = |((τ (σ t) : ℝ)) - t| := rfl
      _ ≤ |((τ (σ t) : ℝ)) - σ t| + |((σ t : ℝ)) - t| := htri
      _ ≤ (⨆ s : Set.Icc (0 : ℝ) T, |((τ s : ℝ)) - s|) +
          (⨆ s : Set.Icc (0 : ℝ) T, |((σ s : ℝ)) - s|) := add_le_add h₂ h₁
      _ = _ := by ring
  have hpath :
      (⨆ t : Set.Icc (0 : ℝ) T, dist (f t) (h (σ.trans τ t))) ≤
        (⨆ t : Set.Icc (0 : ℝ) T, dist (f t) (g (σ t))) +
          (⨆ t : Set.Icc (0 : ℝ) T, dist (g t) (h (τ t))) := by
    have hrangePath :
        (Set.range fun t : Set.Icc (0 : ℝ) T => dist (f t) (h (σ.trans τ t))).Nonempty :=
      ⟨_, ⟨⟨0, by simp [hT]⟩, rfl⟩⟩
    refine csSup_le hrangePath ?_
    rintro x ⟨t, rfl⟩
    have h₁ : dist (f t) (g (σ t)) ≤ ⨆ s : Set.Icc (0 : ℝ) T, dist (f s) (g (σ s)) :=
      le_ciSup_of_le hσpath t le_rfl
    have h₂ : dist (g (σ t)) (h (τ (σ t))) ≤
        ⨆ s : Set.Icc (0 : ℝ) T, dist (g s) (h (τ s)) :=
      le_ciSup_of_le hτpath (σ t) le_rfl
    calc
      dist (f t) (h (σ.trans τ t)) = dist (f t) (h (τ (σ t))) := rfl
      _ ≤ dist (f t) (g (σ t)) + dist (g (σ t)) (h (τ (σ t))) := dist_triangle _ _ _
      _ ≤ _ := add_le_add h₁ h₂
  unfold j1Cost
  calc
    max (⨆ t, |((σ.trans τ t : ℝ)) - t|) (⨆ t, dist (f t) (h (σ.trans τ t))) ≤
        max ((⨆ t, |((σ t : ℝ)) - t|) + (⨆ t, |((τ t : ℝ)) - t|))
          ((⨆ t, dist (f t) (g (σ t))) + (⨆ t, dist (g t) (h (τ t)))) :=
            max_le_max htime hpath
    _ ≤ max (⨆ t, |((σ t : ℝ)) - t|) (⨆ t, dist (f t) (g (σ t))) +
          max (⨆ t, |((τ t : ℝ)) - t|) (⨆ t, dist (g t) (h (τ t))) := by
          refine max_le ?_ ?_
          · exact add_le_add (le_max_left _ _) (le_max_left _ _)
          · exact add_le_add (le_max_right _ _) (le_max_right _ _)

private theorem exists_j1Cost_lt_of_j1Dist_eq_zero [PseudoMetricSpace E]
    (f g : D T E) (_hT : 0 ≤ T) (hzero : j1Dist f g = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ σ : TimeChange T, j1Cost f g σ < ε := by
  have hlt : (⨅ σ : TimeChange T, j1Cost f g σ) < ε := by
    change j1Dist f g < ε
    rw [hzero]
    exact hε
  exact exists_lt_of_ciInf_lt hlt

noncomputable instance instMetricSpace [MetricSpace E] : MetricSpace (D T E) where
  dist := j1Dist
  dist_self f := by
    have hnonneg := j1Dist_nonneg f f
    have hle : j1Dist f f ≤ 0 := by
      have := j1Dist_le_cost f f (OrderIso.refl _)
      simpa [j1Cost_refl] using this
    exact le_antisymm hle hnonneg
  dist_comm f g := by
    apply le_antisymm
    · apply le_ciInf
      intro σ
      calc
        j1Dist f g ≤ j1Cost f g σ.symm := j1Dist_le_cost _ _ _
        _ = j1Cost g f σ := j1Cost_symm g f σ
    · apply le_ciInf
      intro σ
      calc
        j1Dist g f ≤ j1Cost g f σ.symm := j1Dist_le_cost _ _ _
        _ = j1Cost f g σ := j1Cost_symm f g σ
  dist_triangle f g h := by
    by_cases hT : 0 ≤ T
    · have hε : ∀ ε > 0, j1Dist f h ≤ j1Dist f g + j1Dist g h + ε := by
        intro ε hε
        have hex₁ : j1Dist f g < j1Dist f g + ε / 2 := by linarith
        have hex₂ : j1Dist g h < j1Dist g h + ε / 2 := by linarith
        obtain ⟨σ, hσ⟩ := exists_lt_of_ciInf_lt (f := fun σ : TimeChange T => j1Cost f g σ) <| by
          change (⨅ σ : TimeChange T, j1Cost f g σ) < j1Dist f g + ε / 2
          simpa [j1Dist, j1Cost] using hex₁
        obtain ⟨τ, hτ⟩ := exists_lt_of_ciInf_lt (f := fun τ : TimeChange T => j1Cost g h τ) <| by
          change (⨅ τ : TimeChange T, j1Cost g h τ) < j1Dist g h + ε / 2
          simpa [j1Dist, j1Cost] using hex₂
        exact (calc
          j1Dist f h ≤ j1Cost f h (σ.trans τ) := j1Dist_le_cost _ _ _
          _ ≤ j1Cost f g σ + j1Cost g h τ := j1Cost_trans_le hT f g h σ τ
          _ < j1Dist f g + j1Dist g h + ε := by linarith).le
      exact le_of_forall_pos_le_add hε
    · have hneg : T < 0 := lt_of_not_ge hT
      simp [j1Dist, hneg]
  eq_of_dist_eq_zero := by
    intro f g hzero
    by_cases hT : 0 ≤ T
    · apply ext
      intro t
      by_cases htT : (t : ℝ) = T
      · have htop : t = (⟨T, by simp [hT]⟩ : Set.Icc (0 : ℝ) T) := Subtype.ext htT
        subst t
        apply eq_of_forall_dist_le
        intro ε hε
        obtain ⟨σ, hσ⟩ := exists_j1Cost_lt_of_j1Dist_eq_zero f g hT hzero (ε := ε) hε
        have hpath := le_ciSup_of_le (bddAbove_range_dist f g σ)
          ⟨T, by simp [hT]⟩ le_rfl
        have htopfix := TimeChange.apply_top σ hT
        calc
          dist (f ⟨T, by simp [hT]⟩) (g ⟨T, by simp [hT]⟩) =
              dist (f ⟨T, by simp [hT]⟩) (g (σ ⟨T, by simp [hT]⟩)) := by rw [htopfix]
          _ ≤ ⨆ s : Set.Icc (0 : ℝ) T, dist (f s) (g (σ s)) := hpath
          _ ≤ j1Cost f g σ := le_max_of_le_right le_rfl
          _ ≤ ε := hσ.le
      · have htlt : (t : ℝ) < T := lt_of_le_of_ne t.property.2 htT
        apply eq_of_forall_dist_le
        intro ε hε
        let ε₀ := ε / 3
        have hε₀ : 0 < ε₀ := by dsimp [ε₀]; positivity
        obtain ⟨δf, hδf, hfclose⟩ :=
          Metric.continuousWithinAt_iff.mp ((isCadlag f).isRightContinuous t) ε₀ hε₀
        obtain ⟨δg, hδg, hgclose⟩ :=
          Metric.continuousWithinAt_iff.mp ((isCadlag g).isRightContinuous t) ε₀ hε₀
        let η := min ((T - (t : ℝ)) / 4) (min ε₀ (min δf δg / 4))
        have hη : 0 < η := by
          dsimp [η]
          refine lt_min (by linarith) ?_
          refine lt_min hε₀ ?_
          exact div_pos (lt_min hδf hδg) (by norm_num)
        have hηT : η ≤ (T - (t : ℝ)) / 4 := (min_le_left _ _).trans le_rfl
        have hηε : η ≤ ε₀ := (min_le_right _ _).trans (min_le_left _ _)
        have hηδ : η ≤ min δf δg / 4 := (min_le_right _ _).trans (min_le_right _ _)
        obtain ⟨σ, hσ⟩ := exists_j1Cost_lt_of_j1Dist_eq_zero f g hT hzero (ε := η) hη
        let u : Set.Icc (0 : ℝ) T := ⟨(t : ℝ) + 2 * η, by
          constructor
          · have ht0 : 0 ≤ (t : ℝ) := t.property.1
            positivity
          · have : 2 * η ≤ (T - (t : ℝ)) / 2 := by linarith
            linarith⟩
        let s := σ.symm u
        have hmove : |(s : ℝ) - u| < η := by
          have hbdd := bddAbove_displacement hT σ.symm
          have hle : |(σ.symm u : ℝ) - u| ≤
              ⨆ r : Set.Icc (0 : ℝ) T, |(σ.symm r : ℝ) - r| := le_ciSup_of_le hbdd u le_rfl
          have hinv := TimeChange.iSup_abs_sub_symm σ
          dsimp [s]
          calc
            |(σ.symm u : ℝ) - u| ≤ ⨆ r : Set.Icc (0 : ℝ) T, |(σ.symm r : ℝ) - r| := hle
            _ = ⨆ r : Set.Icc (0 : ℝ) T, |(σ r : ℝ) - r| := hinv
            _ ≤ j1Cost f g σ := le_max_left _ _
            _ < η := hσ
        have hs_gt : (t : ℝ) < (s : ℝ) := by
          have := (abs_lt.mp hmove).1
          dsimp [s, u] at this ⊢
          linarith
        have hs_dist : dist s t < δf := by
          rw [Subtype.dist_eq, Real.dist_eq]
          have hsmall : |(s : ℝ) - t| < δf := by
            have hηδ' : η ≤ δf / 4 := by
              linarith [hηδ, min_le_left δf δg]
            have hsu : (s : ℝ) - t < 3 * η := by
              have := (abs_lt.mp hmove).2
              dsimp [s, u] at this ⊢
              linarith
            have hsleft : 0 < (s : ℝ) - t := sub_pos.mpr hs_gt
            rw [abs_of_nonneg hsleft.le]
            linarith
          exact hsmall
        have hu_gt : (t : ℝ) < (u : ℝ) := by
          dsimp [u]
          linarith
        have hu_dist : dist u t < δg := by
          rw [Subtype.dist_eq, Real.dist_eq]
          have hηδ' : η ≤ δg / 4 := by
            linarith [hηδ, min_le_right δf δg]
          have : |(u : ℝ) - t| = 2 * η := by
            dsimp [u]
            rw [abs_of_nonneg (by positivity)]
            ring
          rw [this]
          linarith
        have hsIoi : s ∈ Set.Ioi t := by
          change (t : ℝ) < (s : ℝ)
          exact hs_gt
        have huIoi : u ∈ Set.Ioi t := by
          change (t : ℝ) < (u : ℝ)
          exact hu_gt
        have hfε := hfclose hsIoi hs_dist
        have hgε := hgclose huIoi hu_dist
        have hpath := le_ciSup_of_le (bddAbove_range_dist f g σ) s le_rfl
        have hpathε : dist (f s) (g u) < ε₀ := by
          have hbound : dist (f s) (g (σ s)) ≤
              ⨆ r : Set.Icc (0 : ℝ) T, dist (f r) (g (σ r)) := hpath
          have hσs : σ s = u := σ.apply_symm_apply u
          rw [hσs] at hbound
          have hmax : (⨆ r : Set.Icc (0 : ℝ) T, dist (f r) (g (σ r))) ≤ j1Cost f g σ :=
            le_max_of_le_right le_rfl
          exact lt_of_le_of_lt (hbound.trans hmax) (lt_of_lt_of_le hσ hηε)
        have htriangle := dist_triangle4 (f t) (f s) (g u) (g t)
        have hdist₁ : dist (f t) (f s) < ε₀ := by
          simpa only [dist_comm] using hfε
        calc
          dist (f t) (g t) ≤ dist (f t) (f s) + dist (f s) (g u) + dist (g u) (g t) := htriangle
          _ ≤ ε₀ + ε₀ + ε₀ := by
            have hdist₃ : dist (g u) (g t) = dist (g t) (g u) := dist_comm _ _
            rw [hdist₃]
            linarith [hdist₁.le, hpathε.le, hgε.le]
          _ = ε := by dsimp [ε₀]; ring
    · have hneg : T < 0 := lt_of_not_ge hT
      apply ext
      intro t
      exact (hT (le_trans t.property.1 t.property.2)).elim

theorem dist_eq_j1Dist [MetricSpace E] (f g : D T E) : dist f g = j1Dist f g := rfl

theorem dist_le_iSup_dist [MetricSpace E] (f g : D T E) :
    dist f g ≤ ⨆ t, dist (f t) (g t) := by
  rw [dist_eq_j1Dist]
  by_cases hT : 0 ≤ T
  · have hsup : 0 ≤ ⨆ t : Set.Icc (0 : ℝ) T, dist (f t) (g t) :=
      le_ciSup_of_le (bddAbove_range_dist f g (OrderIso.refl _)) ⟨0, by simp [hT]⟩ dist_nonneg
    calc
      j1Dist f g ≤ j1Cost f g (OrderIso.refl _) := j1Dist_le_cost _ _ _
      _ = max 0 (⨆ t, dist (f t) (g t)) := by simp [j1Cost]
      _ = ⨆ t, dist (f t) (g t) := max_eq_right hsup
  · have hneg : T < 0 := lt_of_not_ge hT
    simp [j1Dist, hneg]
end Rhone.MarkovChain.External.RandomTrees.Skorokhod
end

clear_aux_proof_cache
set_main_module Rhone.Probability.Skorokhod.HalfLineJ1ContinuousLimit
set_option linter.style.longLine false
namespace Rhone.MarkovChain
open Filter Topology
open External.RandomTrees.Skorokhod
open scoped NNReal
abbrev HalfLineCadlag (E : Type*) [TopologicalSpace E] :=
  {f : ℝ≥0 → E // IsCadlag f}

def HalfLineCadlag.timeFromCompact {T : ℝ} (t : Set.Icc (0 : ℝ) T) : ℝ≥0 := ⟨t, t.property.1⟩

theorem HalfLineCadlag.continuous_timeFromCompact {T : ℝ} :
    Continuous (HalfLineCadlag.timeFromCompact (T := T)) :=
  continuous_subtype_val.subtype_mk _

noncomputable def HalfLineCadlag.restrict {E : Type*} [TopologicalSpace E] (g : HalfLineCadlag E)
    (T : ℝ) : D T E := by
  refine ⟨g.val ∘ HalfLineCadlag.timeFromCompact, ?_⟩
  constructor
  · intro t
    exact (g.property.isRightContinuous (HalfLineCadlag.timeFromCompact t)).comp
      HalfLineCadlag.continuous_timeFromCompact.continuousWithinAt (fun _ h => h)
  · intro t
    obtain ⟨x, hx⟩ := g.property.tendsto_nhdsLT (HalfLineCadlag.timeFromCompact t)
    have hm : ∀ᶠ s in 𝓝[<] t, s ∈ Set.Iio t := self_mem_nhdsWithin
    exact ⟨x, hx.comp (tendsto_nhdsWithin_iff.mpr
      ⟨HalfLineCadlag.continuous_timeFromCompact.continuousWithinAt, hm.mono fun _ h => h⟩)⟩
end Rhone.MarkovChain

clear_aux_proof_cache
set_main_module Rhone.MarkovChain.PathConvergence.HalfLineCadlagLaws
namespace Rhone.MarkovChain
open Filter Topology MeasureTheory
open scoped NNReal
open External.RandomTrees.Skorokhod
def HalfLineCadlag.eval {E : Type*} [TopologicalSpace E] (t : ℝ≥0)
    (p : HalfLineCadlag E) : E := p.val t

instance {E : Type*} [TopologicalSpace E] [m : MeasurableSpace E] :
    MeasurableSpace (HalfLineCadlag E) :=
  ⨆ t : ℝ≥0, m.comap (HalfLineCadlag.eval t)
end Rhone.MarkovChain

clear_aux_proof_cache
set_main_module Rhone.Probability.Skorokhod.StoppedWindows
namespace Rhone.MarkovChain.External.RandomTrees.Skorokhod
attribute [-instance] StarOrderedRing.toIsOrderedRing
open Filter Topology MeasureTheory
variable {T : ℝ} {E : Type*}
theorem min_cut_cadlag [TopologicalSpace E] (f : D T E)
    (cut : Set.Icc (0 : ℝ) T) : IsCadlag (fun s => f (min s cut)) := by
  constructor
  · intro a
    change Tendsto (fun s => f (min s cut)) (𝓝[>] a) (𝓝 (f (min a cut)))
    by_cases ha : a < cut
    · have hf : Tendsto f (𝓝[>] a) (𝓝 (f a)) := (isCadlag f).isRightContinuous a
      rw [min_eq_left ha.le]
      exact hf.congr' ((show ∀ᶠ s in 𝓝[>] a, s < cut from nhdsWithin_le_nhds (gt_mem_nhds ha)).mono fun s hs =>
        (congrArg f (min_eq_left hs.le)).symm)
    · have hca := le_of_not_gt ha
      rw [min_eq_right hca]
      exact tendsto_const_nhds.congr'
        ((show ∀ᶠ s in 𝓝[>] a, a < s from self_mem_nhdsWithin).mono fun s hs =>
          (congrArg f (min_eq_right (hca.trans hs.le))).symm)
  · intro a
    by_cases ha : a ≤ cut
    · obtain ⟨y,hy⟩ := (isCadlag f).tendsto_nhdsLT a
      exact ⟨y, hy.congr' ((show ∀ᶠ s in 𝓝[<] a, s < a from self_mem_nhdsWithin).mono fun s hs =>
        (congrArg f (min_eq_left (hs.le.trans ha))).symm)⟩
    · have hca : cut < a := lt_of_not_ge ha
      exact ⟨f cut, tendsto_const_nhds.congr'
        ((show ∀ᶠ s in 𝓝[<] a, cut < s from nhdsWithin_le_nhds (lt_mem_nhds hca)).mono fun s hs =>
          (congrArg f (min_eq_right hs.le)).symm)⟩

noncomputable def stopAt [TopologicalSpace E]
    (f : D T E) (cut : Set.Icc (0 : ℝ) T) : D T E :=
  ⟨fun s => f (min s cut), min_cut_cadlag f cut⟩

@[simp] theorem stopAt_apply [TopologicalSpace E]
    (f : D T E) (cut s : Set.Icc (0 : ℝ) T) :
    stopAt f cut s = f (min s cut) := rfl

private theorem stopped_state_dist_le [MetricSpace E] (f : D T E)
    (a b : Set.Icc (0 : ℝ) T) {ε : ℝ} (hε : 0 ≤ ε)
    (hlocal : ∀ u ∈ Set.Icc (min a b) (max a b), dist (f u) (f a) ≤ ε / 2) :
    dist (stopAt f b) (stopAt f a) ≤ ε := by
  have hne : Nonempty (Set.Icc (0 : ℝ) T) := ⟨a⟩
  refine (dist_le_iSup_dist _ _).trans (ciSup_le fun s => ?_)
  simp only [stopAt_apply]
  by_cases hs : s ≤ min a b
  · rw [min_eq_left (hs.trans (min_le_right _ _)), min_eq_left (hs.trans (min_le_left _ _)),
      dist_self]
    exact hε
  · have ha : min s a ∈ Set.Icc (min a b) (max a b) :=
      ⟨le_min (le_of_not_ge hs) (min_le_left _ _), (min_le_right _ _).trans (le_max_left _ _)⟩
    have hb : min s b ∈ Set.Icc (min a b) (max a b) :=
      ⟨le_min (le_of_not_ge hs) (min_le_right _ _), (min_le_right _ _).trans (le_max_right _ _)⟩
    calc
      dist (f (min s b)) (f (min s a)) ≤
          dist (f (min s b)) (f a) + dist (f a) (f (min s a)) := dist_triangle _ _ _
      _ ≤ ε := by rw [dist_comm (f a)]; linarith [hlocal _ ha, hlocal _ hb]

theorem rightContinuous_stopAt [MetricSpace E] (f : D T E) :
    IsRightContinuous (stopAt f) := by
  intro a
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hcont : Tendsto f (𝓝[>] a) (𝓝 (f a)) := (isCadlag f).isRightContinuous a
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousWithinAt_iff.mp hcont (ε / 4) (by positivity)
  have hnear : ∀ᶠ b in 𝓝[>] a, dist b a < δ :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds a hδ)
  filter_upwards [hnear, (self_mem_nhdsWithin : Set.Ioi a ∈ 𝓝[>] a)] with b hb hab
  apply (stopped_state_dist_le f a b (show 0 ≤ ε / 2 by positivity) ?_).trans_lt (by linarith)
  intro u hu
  have hab' : a ≤ b := le_of_lt hab
  rw [min_eq_left hab', max_eq_right hab'] at hu
  rcases hu.1.eq_or_lt with he | hau
  · subst u
    rw [dist_self]
    positivity
  · have hh : dist (f u) (f a) < ε / 4 := hd hau ?_
    · linarith
    have hdu : dist u a ≤ dist b a := by
      change |(u : ℝ) - a| ≤ |(b : ℝ) - a|
      rw [abs_of_nonneg (sub_nonneg.mpr (show (a : ℝ) ≤ u from hu.1)), abs_of_nonneg (sub_nonneg.mpr (show (a : ℝ) ≤ b from hab.le))]
      exact sub_le_sub_right (show (u : ℝ) ≤ b from hu.2) _
    exact hdu.trans_lt hb

theorem measurable_of_cutoff_rightContinuous {M : Type*}
    [TopologicalSpace M] [TopologicalSpace.PseudoMetrizableSpace M] [MeasurableSpace M] [BorelSpace M]
    (hT : 0 ≤ T) {F : Set.Icc (0 : ℝ) T → M} (hF : IsRightContinuous F) : Measurable F := by
  let A := Set.Icc (0 : ℝ) T
  let step (n : ℕ) : ℝ := (n : ℝ) + 1
  have hstep (n : ℕ) : 0 < step n := by dsimp [step]; positivity
  let q (n k : ℕ) : A := ⟨min T ((k + 1 : ℕ) / step n),
    le_min hT (by positivity), min_le_left _ _⟩
  let r (n : ℕ) (a : A) : A := q n ⌊(a : ℝ) * step n⌋₊
  have hrs (n : ℕ) : Measurable (fun a : A => F (r n a)) := by
    exact (Measurable.of_discrete (f := fun k => F (q n k))).comp
      (Nat.measurable_floor.comp (continuous_subtype_val.mul continuous_const).measurable)
  apply measurable_of_tendsto_metrizable (fun n => hrs n)
  apply tendsto_pi_nhds.mpr
  intro a
  have hle (n : ℕ) : a ≤ r n a := by
    change (a : ℝ) ≤ min T ((⌊(a : ℝ) * step n⌋₊ + 1 : ℕ) / step n)
    apply le_min a.property.2
    apply (le_div_iff₀ (hstep n)).mpr
    exact_mod_cast (Nat.lt_floor_add_one ((a : ℝ) * step n)).le
  have huv (n : ℕ) : dist (r n a) a ≤ 1 / step n := by
    change |min T ((⌊(a : ℝ) * step n⌋₊ + 1 : ℕ) / step n) - (a : ℝ)| ≤ _
    have hreal : (a : ℝ) ≤ (r n a : ℝ) := hle n
    rw [abs_of_nonneg (sub_nonneg.mpr hreal)]
    have hfloor := Nat.floor_le (mul_nonneg a.property.1 (hstep n).le)
    have hu : ((⌊(a : ℝ) * step n⌋₊ + 1 : ℕ) : ℝ) / step n ≤ (a : ℝ) + 1 / step n := by
      apply (div_le_iff₀ (hstep n)).2
      rw [add_mul, div_mul_cancel₀ _ (hstep n).ne']
      push_cast
      linarith
    exact (sub_le_sub_right ((min_le_right _ _).trans hu) _).trans_eq (by ring)
  have ht : Tendsto (fun n => r n a) atTop (𝓝[≥] a) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_iff_dist_tendsto_zero.mpr ?_, Eventually.of_forall hle⟩
    exact squeeze_zero (fun _ => dist_nonneg) huv
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hcont : ContinuousWithinAt F (Set.Ici a) a := by
    rw [← continuousWithinAt_Ioi_iff_Ici]
    exact hF a
  exact hcont.tendsto.comp ht
open scoped ENNReal
def cutoffOfReal {T : ℝ} (hT : 0 ≤ T) (r : ℝ) : Set.Icc (0 : ℝ) T :=
  ⟨max 0 (min r T), le_max_left _ _, max_le hT (min_le_right _ _)⟩

private theorem continuous_cutoffOfReal {T : ℝ} (hT : 0 ≤ T) :
    Continuous (cutoffOfReal hT) :=
  (continuous_const.max (continuous_id.min continuous_const)).subtype_mk _

noncomputable def stoppedCost [MetricSpace E] (hT : 0 ≤ T) (f g : D T E) (r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (min 1 (dist (stopAt f (cutoffOfReal hT r)) (stopAt g (cutoffOfReal hT r))))

theorem measurable_stoppedCost [MetricSpace E] (hT : 0 ≤ T) (f g : D T E) :
    Measurable (stoppedCost hT f g) := by
  have hr : IsRightContinuous (fun a => dist (stopAt f a) (stopAt g a)) := by
    intro a
    exact (rightContinuous_stopAt f a).dist (rightContinuous_stopAt g a)
  exact (measurable_const.min ((measurable_of_cutoff_rightContinuous hT hr).comp
    (continuous_cutoffOfReal hT).measurable)).ennreal_ofReal

noncomputable def costIntegral [MetricSpace E] (hT : 0 ≤ T) (f g : D T E) : ℝ≥0∞ :=
  ∫⁻ r in Set.Icc 0 T, stoppedCost hT f g r

theorem costIntegral_ne_top [MetricSpace E] (hT : 0 ≤ T) (f g : D T E) :
    costIntegral hT f g ≠ ⊤ := by
  have h : costIntegral hT f g ≤ ∫⁻ _ : ℝ in Set.Icc 0 T, 1 := by
    apply lintegral_mono
    intro r
    exact (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans (by simp)
  exact ne_top_of_le_ne_top (by simp [Real.volume_Icc]) h

noncomputable def averagedStoppedDist [MetricSpace E] (hT : 0 ≤ T) (f g : D T E) : ℝ :=
  (costIntegral hT f g).toReal

theorem averagedStoppedDist_self [MetricSpace E] (hT : 0 ≤ T) (f : D T E) :
    averagedStoppedDist hT f f = 0 := by
  simp [averagedStoppedDist, costIntegral, stoppedCost]

theorem averagedStoppedDist_comm [MetricSpace E] (hT : 0 ≤ T) (f g : D T E) :
    averagedStoppedDist hT f g = averagedStoppedDist hT g f := by
  simp only [averagedStoppedDist, costIntegral, stoppedCost, dist_comm]

theorem averagedStoppedDist_triangle [MetricSpace E] (hT : 0 ≤ T) (f g k : D T E) :
    averagedStoppedDist hT f k ≤ averagedStoppedDist hT f g + averagedStoppedDist hT g k := by
  have hle : costIntegral hT f k ≤ costIntegral hT f g + costIntegral hT g k := by
    rw [costIntegral, costIntegral, costIntegral, ← lintegral_add_left (measurable_stoppedCost hT f g)]
    apply lintegral_mono
    intro r
    dsimp only [stoppedCost]
    rw [← ENNReal.ofReal_add (le_min zero_le_one dist_nonneg) (le_min zero_le_one dist_nonneg)]
    apply ENNReal.ofReal_le_ofReal
    let a := cutoffOfReal hT r
    by_cases hf : dist (stopAt f a) (stopAt g a) ≤ 1
    · rw [min_eq_right hf]
      by_cases hg : dist (stopAt g a) (stopAt k a) ≤ 1
      · rw [min_eq_right hg]
        exact (min_le_right _ _).trans (dist_triangle _ _ _)
      · rw [min_eq_left (le_of_not_ge hg)]
        linarith [min_le_left 1 (dist (stopAt f a) (stopAt k a)),
          (show 0 ≤ dist (stopAt f a) (stopAt g a) from dist_nonneg)]
    · rw [min_eq_left (le_of_not_ge hf)]
      exact (min_le_left _ _).trans (le_add_of_nonneg_right (le_min zero_le_one dist_nonneg))
  unfold averagedStoppedDist
  rw [← ENNReal.toReal_add (costIntegral_ne_top hT f g) (costIntegral_ne_top hT g k)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2
    ⟨costIntegral_ne_top hT f g, costIntegral_ne_top hT g k⟩) hle

@[instance_reducible]
noncomputable def averagedStoppedPseudoMetric [MetricSpace E]
    (hT : 0 ≤ T) : PseudoMetricSpace (D T E) where
  dist := averagedStoppedDist hT
  dist_self := averagedStoppedDist_self hT
  dist_comm := averagedStoppedDist_comm hT
  dist_triangle := averagedStoppedDist_triangle hT
end Rhone.MarkovChain.External.RandomTrees.Skorokhod
namespace Rhone.MarkovChain
attribute [-instance] StarOrderedRing.toIsOrderedRing
open External.RandomTrees.Skorokhod
open Filter Topology
open scoped NNReal
@[instance_reducible]
noncomputable def averagedHalfLineTopology (E : Type*) [MetricSpace E] :
    TopologicalSpace (HalfLineCadlag E) :=
  ⨅ n : ℕ, TopologicalSpace.induced (fun p : HalfLineCadlag E => p.restrict ((n : ℝ) + 1))
    ((averagedStoppedPseudoMetric (E := E) (show 0 ≤ (n : ℝ) + 1 by positivity)).toUniformSpace.toTopologicalSpace)
end Rhone.MarkovChain

clear_aux_proof_cache
set_main_module Rhone.Probability.ContinuousPathMoments
namespace Rhone.Probability
open MeasureTheory ProbabilityTheory BoundedContinuousFunction
open scoped NNReal
noncomputable def clampUnit (y : ℝ) : ℝ := (Set.projIcc (0 : ℝ) 1 zero_le_one y : ℝ)
end Rhone.Probability

clear_aux_proof_cache

set_main_module Palomar.SelectedXiFlemingViotLimit.Challenge

namespace Rhone.Coalescent

open MeasureTheory ProbabilityTheory Filter Topology Set Polynomial
open Rhone.MarkovChain Rhone.Probability Rhone.Coalescent.ExchangeablePartition
open scoped NNReal ENNReal BoundedContinuousFunction

section XiBlockRates

/-- Source: schweinsberg2000, sec. 3, pp. 10–11. -/
noncomputable def xiBlockRateNat (Ξ : Measure RankedMass) (n j : ℕ) : ℝ :=
  if hj : j ≤ n then
    xiBlockRate Ξ (n := n) ⟨n, Nat.lt_succ_self n⟩ ⟨j, Nat.lt_succ_of_le hj⟩
  else 0

end XiBlockRates

section SelectionGenerator

/-- Source: gonzalez_casanova_spano2018, Proposition 3.4, Eqs. 23–24, pp. 17–18. -/
noncomputable def selectedXiFVMonomialGen (Ξ : Measure RankedMass) (s : ℕ → ℝ)
    (n : ℕ) (x : ℝ) : ℝ :=
  (∑ j ∈ Finset.range (n + 1), xiBlockRateNat Ξ n j * x ^ j) +
    ∑' m : ℕ, (n : ℝ) * s m * (x ^ (n + m) - x ^ n)

/-- Source: gonzalez_casanova_spano2018, Proposition 3.4, Eqs. 23–24, pp. 17–18. -/
noncomputable def selectedXiFVPolyGen (Ξ : Measure RankedMass) (s : ℕ → ℝ)
    (q : ℝ[X]) (x : ℝ) : ℝ :=
  q.sum fun n a => a * selectedXiFVMonomialGen Ξ s n x

end SelectionGenerator

section DualChain

variable (Ξ : Measure RankedMass) (s : ℕ → ℝ)

/-- Source: gonzalez_casanova_spano2018, Proposition 2.9, Eq. 17, p. 15. -/
noncomputable def xiASGCappedQ (K : ℕ) :
    Matrix (Option (Fin (K + 1))) (Option (Fin (K + 1))) ℝ
  | none, _ => 0
  | some j, none => (j.val : ℝ) * ∑' m : ℕ, if K < j.val + m then s m else 0
  | some j, some k =>
    if k.val < j.val then xiBlockRateNat Ξ j.val k.val
    else if j.val < k.val then (j.val : ℝ) * s (k.val - j.val)
    else xiBlockRateNat Ξ j.val j.val - (j.val : ℝ) * ∑' m : ℕ, s m

end DualChain

section MartingaleProblemAndUniqueness

/-- Source: gonzalez_casanova_spano2018, Proposition 3.4, Eqs. 23–24, pp. 17–18. -/
structure IsSelectedXiFVMartingaleLaw (Ξ : Measure RankedMass) (s : ℕ → ℝ) (x : ℝ)
    (P : @Measure (HalfLineCadlag ℝ) (@borel _ (averagedHalfLineTopology ℝ))) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure P
  mem : ∀ᵐ p ∂P, ∀ t : ℝ≥0, p.val t ∈ Icc (0 : ℝ) 1
  start : ∀ᵐ p ∂P, p.val 0 = x
  martingale : ∀ (q : ℝ[X]) (s0 t0 : ℝ≥0), s0 ≤ t0 →
    ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s0) → ∀ (h : (Fin k → ℝ) →ᵇ ℝ),
      ∫ p, (q.eval (clampUnit (p.val t0)) - q.eval (clampUnit (p.val s0)) -
        ∫ u in (s0 : ℝ)..(t0 : ℝ), selectedXiFVPolyGen Ξ s q (clampUnit (p.val u.toNNReal))) *
        h (fun j => p.val (r j)) ∂P = 0

end MartingaleProblemAndUniqueness

section MartingaleClosureAndConvergence

noncomputable local instance ppXiMeas : MeasurableSpace (HalfLineCadlag ℝ) :=
  @borel _ (averagedHalfLineTopology ℝ)

/-- Source: gonzalez_casanova_spano2018, Remark 3.5, Eq. 24, p. 18 and Lemma 3.6, p. 19.
Background: ethier_kurtz1986, ch. 4, sec. 4. -/
theorem existsUnique_selectedXiFVMartingaleLaw
    (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (sRate : ℕ → ℝ) (hs0 : sRate 0 = 0) (hs_nn : ∀ k, 0 ≤ sRate k)
    (hs_sum : Summable fun k : ℕ => (k : ℝ) * sRate k)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∃! W : ProbabilityMeasure (HalfLineCadlag ℝ),
      IsSelectedXiFVMartingaleLaw Ξ sRate x (W : Measure (HalfLineCadlag ℝ)) := by
  sorry

end MartingaleClosureAndConvergence

end Rhone.Coalescent

namespace Rhone.Palomar.SelectedXiFlemingViotLimit

open MeasureTheory ProbabilityTheory Filter Topology Set
open Rhone.MarkovChain Rhone.Coalescent Rhone.Coalescent.ExchangeablePartition
open scoped NNReal ENNReal

attribute [local instance] Rhone.Coalescent.ppXiMeas

/-- Source: gonzalez_casanova_spano2018, Definition 3.7, Eqs. 35–36, pp. 24–25 and
Proposition 3.8, p. 25. Method: gonzalez_casanova_spano2018, Proposition 2.9, Eq. 17, p. 15. -/
theorem exists_selectedXiFV_moment_duality
    {Ξ : Measure RankedMass} [IsFiniteMeasure Ξ]
    {s : ℕ → ℝ} (hs0 : s 0 = 0) (hs_nn : ∀ m, 0 ≤ s m)
    (hs_sum : Summable fun m : ℕ => (m : ℝ) * s m) :
    ∃ (R : ∀ K : ℕ, RateChain (Option (Fin (K + 1)))) (p : ℝ → ℕ → ℕ → ℝ),
      (∀ K, (R K).Q = xiASGCappedQ Ξ s K) ∧
      (∀ {t : ℝ}, 0 ≤ t → ∀ n m : ℕ,
        0 ≤ p t n m ∧
        Tendsto (fun K =>
          if h : n ≤ K ∧ m ≤ K then
            (R K).semigroup t (some ⟨n, Nat.lt_succ_of_le h.1⟩) (some ⟨m, Nat.lt_succ_of_le h.2⟩)
          else 0) atTop (𝓝 (p t n m))) ∧
      (∀ {t : ℝ}, 0 ≤ t → ∀ n : ℕ, HasSum (fun m => p t n m) 1) ∧
      (∀ {x : ℝ}, x ∈ Set.Icc (0 : ℝ) 1 →
        ∀ {P : @Measure (HalfLineCadlag ℝ) (@borel _ (averagedHalfLineTopology ℝ))},
          IsSelectedXiFVMartingaleLaw Ξ s x P →
          ∀ (n : ℕ) (t : ℝ≥0),
            ∫ q, (q.val t) ^ n ∂P = ∑' m, p t n m * x ^ m) := by
  sorry

end Rhone.Palomar.SelectedXiFlemingViotLimit
