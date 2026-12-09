/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.MvPolynomial.Coeff
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.GeomSum
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Polynomial.Derivation
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finsupp.Order
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Lattice
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.FiniteMeasureExt
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Probability.Kernel.MeasurableLIntegral
public import Mathlib.Probability.Martingale.OptionalStopping
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.Process.FiniteDimensionalLaws
public import Mathlib.Probability.Process.HittingTime
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Topology.MetricSpace.Equicontinuity
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.UniformSpace.Ascoli

set_option maxSynthPendingDepth 3

@[expose] public section

elab "clear_aux_proof_cache" : command => do
  Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
  let ext ← unsafe Lean.Elab.Command.liftCoreM
    (Lean.evalConst (Lean.EnvExtension (Lean.PersistentHashMap Nat Nat))
      (Lean.Name.mkNum `_private.Lean.Meta.Match.Match 0 ++ `Lean.Meta.Match.matcherExt))
  Lean.modifyEnv fun env => ext.setState env {}

elab "set_main_module " m:ident : command =>
  Lean.modifyEnv fun env => env.setMainModule m.getId

namespace Rhone.Combinatorics
end Rhone.Combinatorics

namespace Rhone.Probability
end Rhone.Probability

namespace Rhone.LinearAlgebra.Recursion
end Rhone.LinearAlgebra.Recursion

namespace Rhone.Analysis.TruncationRemainder
end Rhone.Analysis.TruncationRemainder

clear_aux_proof_cache
set_main_module Rhone.Diffusion.TwoLocusGenerator

namespace Rhone.Diffusion
open MvPolynomial Finset LinearAlgebra.Recursion Analysis.TruncationRemainder
variable {KA KB : ℕ}

def gameteSimplex (KA KB : ℕ) : Set (Fin KA × Fin KB → ℝ) :=
  {x | (∀ g, 0 ≤ x g) ∧ ∑ g, x g = 1}

end Rhone.Diffusion

clear_aux_proof_cache
set_main_module Rhone.MarkovChain.FinChain

namespace Rhone.MarkovChain
open Finset Matrix

structure FinChain (S : Type*) [Fintype S] where
  P : Matrix S S ℝ
  nonneg : ∀ x y, 0 ≤ P x y
  row_sum : ∀ x, ∑ y, P x y = 1

end Rhone.MarkovChain

clear_aux_proof_cache
set_main_module Rhone.MarkovChain.Process

namespace Rhone.MarkovChain
open MeasureTheory ProbabilityTheory Finset Preorder

structure DiscreteProcess (S : Type*) [MeasurableSpace S] where
  step : Kernel S S
  [isMarkov : IsMarkovKernel step]

namespace DiscreteProcess
variable {S : Type*} [MeasurableSpace S] (P : DiscreteProcess S)

instance : IsMarkovKernel P.step := P.isMarkov

noncomputable def stepSeq (m : ℕ) : Kernel ((_ : Iic m) → S) S :=
  P.step.comap (fun x => x ⟨m, mem_Iic.2 le_rfl⟩) (measurable_pi_apply _)

instance (m : ℕ) : IsMarkovKernel (P.stepSeq m) := by
  rw [stepSeq]
  infer_instance

noncomputable def traj : Kernel S (ℕ → S) :=
  (Kernel.traj (X := fun _ => S) P.stepSeq 0).comap (fun x _ => x)
    (measurable_pi_iff.2 fun _ => measurable_id)

instance : IsMarkovKernel P.traj := by
  rw [traj]
  infer_instance

noncomputable def pathLaw (x : S) : Measure (ℕ → S) := P.traj x

instance (x : S) : IsProbabilityMeasure (P.pathLaw x) := by
  rw [pathLaw]
  infer_instance

end DiscreteProcess
end Rhone.MarkovChain

clear_aux_proof_cache
set_main_module Rhone.MarkovChain.Trajectory

namespace Rhone.MarkovChain.FinChain
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal
variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
  (C : FinChain S)

omit [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S] in
theorem sum_ofReal_P (x : S) : ∑ y, ENNReal.ofReal (C.P x y) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg fun y _ => C.nonneg x y, C.row_sum, ENNReal.ofReal_one]

noncomputable def stepPMF (x : S) : PMF S :=
  PMF.ofFintype (fun y => ENNReal.ofReal (C.P x y)) (C.sum_ofReal_P x)

noncomputable def kernel : Kernel S S where
  toFun x := (C.stepPMF x).toMeasure
  measurable' := Measurable.of_discrete

instance : IsMarkovKernel C.kernel :=
  ⟨fun x => by change IsProbabilityMeasure (C.stepPMF x).toMeasure; infer_instance⟩

noncomputable def toProcess : DiscreteProcess S := ⟨C.kernel⟩

noncomputable def pathLaw (x : S) : Measure (ℕ → S) := C.toProcess.pathLaw x

instance (x : S) : IsProbabilityMeasure (C.pathLaw x) := by
  rw [pathLaw]
  infer_instance

end Rhone.MarkovChain.FinChain

section InterpolatedPathCopy

attribute [-instance] HasSolidNorm.orderClosedTopology

clear_aux_proof_cache
set_main_module Rhone.Diffusion.InterpolatedPath

namespace Rhone.Diffusion

open scoped NNReal

noncomputable def interpolatePrefix (a : ℕ → ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  a 0 + ∑ k ∈ Finset.range n, (a (k + 1) - a k) * max 0 (min 1 (s - k))

theorem continuous_interpolatePrefix (a : ℕ → ℝ) (n : ℕ) :
    Continuous (interpolatePrefix a n) := by
  unfold interpolatePrefix
  refine Continuous.const_add
    (f := fun x : ℝ => ∑ k ∈ Finset.range n, (a (k + 1) - a k) * max 0 (min 1 (x - k))) ?_ (a 0)
  refine continuous_finsetSum (Finset.range n)
    (f := fun (i : ℕ) (a_1 : ℝ) => (a (i + 1) - a i) * max 0 (min 1 (a_1 - i))) fun i a_1 => ?_
  exact Continuous.comp' (f := fun a : ℝ => max 0 (min 1 (a - i)))
    (g := fun a5 : ℝ => (a (i + 1) - a i) * a5) (continuous_const_mul (a (i + 1) - a i))
    (Continuous.max (f := fun b : ℝ => (0 : ℝ)) (g := fun b : ℝ => min 1 (b - i)) continuous_const
      (Continuous.min (f := fun b : ℝ => (1 : ℝ)) (g := fun b : ℝ => b - i) continuous_const
        (Continuous.fun_sub (f := fun i : ℝ => i) (g := fun i_1 : ℝ => (i : ℝ)) continuous_id'
          (continuous_const (y := (NatCast.natCast i : ℝ))))))

theorem interpolatePrefix_of_le (a : ℕ → ℝ) {n m : ℕ} {s : ℝ} (hs : s ≤ n) (hnm : n ≤ m) :
    interpolatePrefix a m s = interpolatePrefix a n s := by
  unfold interpolatePrefix
  congr 1
  symm
  refine Finset.sum_subset (Finset.range_mono hnm) fun k _ hk => ?_
  have hk' : (n : ℝ) ≤ k := by exact_mod_cast not_lt.1 (by simpa using hk)
  have h0 : min 1 (s - k) ≤ 0 := (min_le_right _ _).trans (by linarith)
  rw [max_eq_left h0, mul_zero]

noncomputable def interpolate (a : ℕ → ℝ) (s : ℝ) : ℝ := interpolatePrefix a ⌈s⌉₊ s

theorem interpolate_eq_interpolatePrefix (a : ℕ → ℝ) {n : ℕ} {s : ℝ} (hs : s ≤ n) :
    interpolate a s = interpolatePrefix a n s :=
  (interpolatePrefix_of_le a (Nat.le_ceil s) (Nat.ceil_le.2 hs)).symm

theorem continuous_interpolate (a : ℕ → ℝ) : Continuous (interpolate a) := by
  refine continuous_iff_continuousAt.2 fun s => ?_
  have hlt : s < ((⌈s⌉₊ + 1 : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.le_ceil s]
  refine ((continuous_interpolatePrefix a (⌈s⌉₊ + 1)).continuousAt).congr ?_
  filter_upwards [Iio_mem_nhds hlt] with u hu
  exact (interpolate_eq_interpolatePrefix a (le_of_lt hu)).symm

noncomputable def rescaledPath (τ : ℝ) (a : ℕ → ℝ) : C(ℝ≥0, ℝ) where
  toFun t := interpolate a (τ * t)
  continuous_toFun := by
    have h := continuous_interpolate a
    exact Continuous.comp' (f := fun t : ℝ≥0 => τ * (t : ℝ)) (g := fun t1 : ℝ => interpolate a t1) h
      (Continuous.comp' (f := fun t : ℝ≥0 => (t : ℝ)) (g := fun t5 : ℝ => τ * t5)
        (continuous_const_mul τ) NNReal.continuous_coe)

end Rhone.Diffusion

end InterpolatedPathCopy

clear_aux_proof_cache
set_main_module Rhone.Diffusion.VectorChainLimit

namespace Rhone.Diffusion
open MeasureTheory Filter Topology Set MarkovChain Analysis Probability
open scoped NNReal BoundedContinuousFunction ENNReal
variable {G : Type*}

noncomputable def vint (a : ℕ → G → ℝ) (u : ℝ) : G → ℝ := fun i => interpolate (fun m => a m i) u

noncomputable def vecPath (τ : ℝ) (a : ℕ → G → ℝ) : C(ℝ≥0, G → ℝ) where
  toFun t := vint a (τ * t)
  continuous_toFun := continuous_pi fun i => (rescaledPath τ fun m => a m i).continuous

end Rhone.Diffusion

clear_aux_proof_cache
set_main_module Rhone.MarkovChain.WrightFisherMultiallele

namespace Rhone.MarkovChain
open Finset

abbrev AlleleCounts (N K : ℕ) :=
  ↥(Finset.piAntidiag (Finset.univ : Finset (Fin K)) N)

namespace AlleleCounts

theorem sum {N K : ℕ} (a : AlleleCounts N K) : ∑ l : Fin K, a.val l = N :=
  (Finset.mem_piAntidiag.mp a.property).1

theorem sum_real {N K : ℕ} (a : AlleleCounts N K) :
    ∑ l : Fin K, (a.val l : ℝ) = N := by
  exact_mod_cast a.sum

end AlleleCounts

noncomputable def wfAlleleAllocationCounts (N K : ℕ) (ω : Fin N → Fin K) :
    AlleleCounts N K := by
  refine ⟨(fun l => (Finset.univ.filter (fun t => ω t = l)).card),
    Finset.mem_piAntidiag.mpr ⟨?_, by simp⟩⟩
  simpa using Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ : Finset (Fin N)) (Finset.univ : Finset (Fin K)) ω

end Rhone.MarkovChain

clear_aux_proof_cache
set_main_module Rhone.Dynamics.LDDecay

namespace Rhone.Dynamics

structure Gametes (F : Type*) where
  x11 : F
  x12 : F
  x21 : F
  x22 : F

namespace Gametes
variable {F : Type*} [Field F]

def total (g : Gametes F) : F := g.x11 + g.x12 + g.x21 + g.x22

def pA (g : Gametes F) : F := g.x11 + g.x12

def pB (g : Gametes F) : F := g.x11 + g.x21

def pA' (g : Gametes F) : F := g.x21 + g.x22

def pB' (g : Gametes F) : F := g.x12 + g.x22

def recombine (r : F) (g : Gametes F) : Gametes F where
  x11 := (1 - r) * g.x11 + r * g.pA * g.pB
  x12 := (1 - r) * g.x12 + r * g.pA * g.pB'
  x21 := (1 - r) * g.x21 + r * g.pA' * g.pB
  x22 := (1 - r) * g.x22 + r * g.pA' * g.pB'

theorem total_recombine {g : Gametes F} (r : F) (h : g.total = 1) :
    (recombine r g).total = 1 := by
  have h1 : g.x22 = 1 - g.x11 - g.x12 - g.x21 := by
    simp only [total] at h; linear_combination h
  simp only [total, recombine, pA, pB, pA', pB', h1]; ring

theorem recombine_nonneg [LinearOrder F] [IsStrictOrderedRing F] {g : Gametes F} {r : F}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (h11 : 0 ≤ g.x11) (h12 : 0 ≤ g.x12) (h21 : 0 ≤ g.x21)
    (h22 : 0 ≤ g.x22) :
    0 ≤ (recombine r g).x11 ∧ 0 ≤ (recombine r g).x12 ∧ 0 ≤ (recombine r g).x21 ∧
      0 ≤ (recombine r g).x22 := by
  have hs : 0 ≤ 1 - r := sub_nonneg.mpr hr1
  simp only [recombine, pA, pB, pA', pB']
  refine ⟨?_, ?_, ?_, ?_⟩ <;> positivity

end Gametes
end Rhone.Dynamics

clear_aux_proof_cache
set_main_module Rhone.Dynamics.TwoLocusSelection

namespace Rhone.Dynamics.TwoLocusSelection

noncomputable def vector (g : Gametes ℝ) : Fin 4 → ℝ :=
  ![g.x11, g.x12, g.x21, g.x22]

noncomputable def fromVector (x : Fin 4 → ℝ) : Gametes ℝ :=
  ⟨x 0, x 1, x 2, x 3⟩


end Rhone.Dynamics.TwoLocusSelection

clear_aux_proof_cache
set_main_module Rhone.MarkovChain.WFAllocationLD

noncomputable section
namespace Rhone.MarkovChain.WFAllocationLD
open Finset

def countGametes (M : ℕ) (a : AlleleCounts M 4) : Dynamics.Gametes ℝ :=
  Dynamics.TwoLocusSelection.fromVector (fun i => (a.val i : ℝ)/M)

def allocationWeight (M : ℕ) (g : Dynamics.Gametes ℝ) (ω : Fin M → Fin 4) : ℝ :=
  ∏ t : Fin M, Dynamics.TwoLocusSelection.vector g (ω t)

def samplingKernel (M : ℕ) (g : Dynamics.Gametes ℝ) (b : AlleleCounts M 4) : ℝ :=
  ∑ ω : Fin M → Fin 4,
    if wfAlleleAllocationCounts M 4 ω = b then allocationWeight M g ω else 0

theorem sampling_kernel_distribution (M : ℕ) (g : Dynamics.Gametes ℝ)
    (hg : ∀ i, 0 ≤ Dynamics.TwoLocusSelection.vector g i) (ht : g.total = 1) :
    (∀ b, 0 ≤ samplingKernel M g b) ∧ ∑ b, samplingKernel M g b = 1 := by
  classical
  have hv : ∑ i, Dynamics.TwoLocusSelection.vector g i = 1 := ?hv
  constructor
  · intro b
    apply sum_nonneg
    intro ω _
    split_ifs
    · exact prod_nonneg fun t _ => hg (ω t)
    · exact le_refl 0
  · unfold samplingKernel allocationWeight
    rw [sum_comm]
    simp only [sum_ite_eq, mem_univ, ite_eq_left]
    rw [← Fintype.prod_sum]
    simp [hv]
  case hv =>
    simpa [Dynamics.TwoLocusSelection.vector, Fin.sum_univ_succ, Dynamics.Gametes.total, add_assoc]
        using ht

end Rhone.MarkovChain.WFAllocationLD

clear_aux_proof_cache
set_main_module Rhone.MarkovChain.WFSamplingLDMoments

noncomputable section
namespace Rhone.MarkovChain.WFAllocationLD
open Finset
open scoped Matrix

theorem count_gametes_total (M : ℕ) (hM : 0 < M) (a : AlleleCounts M 4) :
    (countGametes M a).total = 1 := by
  have hsum := a.sum_real
  norm_num [Fin.sum_univ_succ, ← add_assoc] at hsum
  unfold countGametes Dynamics.TwoLocusSelection.fromVector Dynamics.Gametes.total
  norm_num
  rw [← add_div, ← add_div, ← add_div, hsum]
  exact div_self (Nat.cast_ne_zero.mpr hM.ne')

end Rhone.MarkovChain.WFAllocationLD

clear_aux_proof_cache
set_main_module Rhone.Dynamics.MutationModels

namespace Rhone.Dynamics.MutationModels
open Finset
variable {A : Type*} [Fintype A] [DecidableEq A]

def pimTransition (u : ℝ) (π : A → ℝ) (i j : A) : ℝ :=
  (1-u)*(if i=j then 1 else 0)+u*π j

theorem pim_markov (u : ℝ) (π : A → ℝ) (hπ0 : ∀ i, 0 ≤ π i)
    (hπ : ∑ i, π i = 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (∀ i j, 0 ≤ pimTransition u π i j) ∧ (∀ i, ∑ j, pimTransition u π i j = 1) := by
  constructor
  · intro i j
    unfold pimTransition
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hu1) (by positivity))
      (mul_nonneg hu0 (hπ0 j))
  · intro i
    simp [pimTransition, sum_add_distrib, ← mul_sum, hπ]

end Rhone.Dynamics.MutationModels

clear_aux_proof_cache
set_main_module Rhone.MarkovChain.WFMutationRecombination

noncomputable section
namespace Rhone.MarkovChain.WFAllocationLD
open Finset
open scoped Matrix

def firstIndex : Fin 4 → Fin 2 := ![0,0,1,1]

def secondIndex : Fin 4 → Fin 2 := ![0,1,0,1]

def independentMutation (u : ℝ) (g : Dynamics.Gametes ℝ) : Dynamics.Gametes ℝ :=
  Dynamics.TwoLocusSelection.fromVector (fun j => ∑ i : Fin 4,
    Dynamics.TwoLocusSelection.vector g i*
      Rhone.Dynamics.MutationModels.pimTransition (2*u) (fun _ : Fin 2 => 1/2)
        (firstIndex i) (firstIndex j)*
      Rhone.Dynamics.MutationModels.pimTransition (2*u) (fun _ : Fin 2 => 1/2)
        (secondIndex i) (secondIndex j))

def forcedGametes (c u : ℝ) (g : Dynamics.Gametes ℝ) : Dynamics.Gametes ℝ :=
  independentMutation u (g.recombine c)

def forcedCountKernel (M : ℕ) (c u : ℝ) (a b : Rhone.MarkovChain.AlleleCounts M 4) : ℝ :=
  samplingKernel M (forcedGametes c u (countGametes M a)) b

theorem independent_mutation_distribution (u : ℝ) (g : Dynamics.Gametes ℝ)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2)
    (hg : ∀ i, 0 ≤ Dynamics.TwoLocusSelection.vector g i) (ht : g.total = 1) :
    (∀ i, 0 ≤ Dynamics.TwoLocusSelection.vector (independentMutation u g) i) ∧
      (independentMutation u g).total = 1 := by
  have hm := Rhone.Dynamics.MutationModels.pim_markov (2*u)
    (fun _ : Fin 2 => (1:ℝ)/2) (by intro i; norm_num)
    (by norm_num [Fin.sum_univ_succ]) (by linarith) (by linarith)
  constructor
  · intro j
    have hv : Dynamics.TwoLocusSelection.vector (independentMutation u g) j =
        ∑ i : Fin 4, Dynamics.TwoLocusSelection.vector g i *
          Rhone.Dynamics.MutationModels.pimTransition (2*u) (fun _ : Fin 2 => 1/2)
            (firstIndex i) (firstIndex j) *
          Rhone.Dynamics.MutationModels.pimTransition (2*u) (fun _ : Fin 2 => 1/2)
            (secondIndex i) (secondIndex j) := by
      fin_cases j <;> rfl
    rw [hv]
    exact sum_nonneg fun i _ => mul_nonneg (mul_nonneg (hg i) (hm.1 _ _)) (hm.1 _ _)
  · have hh : g.x22 = 1-g.x11-g.x12-g.x21 := by
      unfold Dynamics.Gametes.total at ht
      linarith
    norm_num [independentMutation, Dynamics.TwoLocusSelection.fromVector,
        Dynamics.TwoLocusSelection.vector,
      Dynamics.Gametes.total, Fin.sum_univ_four, firstIndex, secondIndex,
      Rhone.Dynamics.MutationModels.pimTransition]
    rw [hh]
    ring

theorem forced_gametes_distribution (c u : ℝ) (g : Dynamics.Gametes ℝ)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2)
    (hg : ∀ i, 0 ≤ Dynamics.TwoLocusSelection.vector g i) (ht : g.total = 1) :
    (∀ i, 0 ≤ Dynamics.TwoLocusSelection.vector (forcedGametes c u g) i) ∧
      (forcedGametes c u g).total = 1 := by
  have hn := Dynamics.Gametes.recombine_nonneg hc0 hc1
    (hg 0) (hg 1) (hg 2) (hg 3)
  apply independent_mutation_distribution u (g.recombine c) hu0 hu1
  · intro i
    fin_cases i
    · exact hn.1
    · exact hn.2.1
    · exact hn.2.2.1
    · exact hn.2.2.2
  · exact Dynamics.Gametes.total_recombine c ht

theorem forced_count_kernel_distribution (M : ℕ) (hM : 0 < M) (c u : ℝ)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2)
    (a : Rhone.MarkovChain.AlleleCounts M 4) :
    (∀ b, 0 ≤ forcedCountKernel M c u a b) ∧ ∑ b, forcedCountKernel M c u a b = 1 := by
  have hg : ∀ i, 0 ≤ Dynamics.TwoLocusSelection.vector (countGametes M a) i := by
    intro i
    fin_cases i <;>
      change 0 ≤ (_ : ℝ) / M <;> positivity
  have hf := forced_gametes_distribution c u (countGametes M a)
    hc0 hc1 hu0 hu1 hg (count_gametes_total M hM a)
  exact sampling_kernel_distribution M _ hf.1 hf.2

def ldWFChain (M : ℕ) (hM : 0 < M) (c u : ℝ)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Rhone.MarkovChain.FinChain (Rhone.MarkovChain.AlleleCounts M 4) where
  P := forcedCountKernel M c u
  nonneg := fun a b => (forced_count_kernel_distribution M hM c u hc0 hc1 hu0 hu1 a).1 b
  row_sum := fun a => (forced_count_kernel_distribution M hM c u hc0 hc1 hu0 hu1 a).2

end Rhone.MarkovChain.WFAllocationLD

clear_aux_proof_cache
set_main_module Rhone.Diffusion.TwoLocus.DurrettFourGameteClock

namespace Rhone.Diffusion
open Finset MvPolynomial
local notation "G" => Fin 2 × Fin 2

def durrettFourGameteLD (z : G → ℝ) : ℝ :=
  z (0, 0) * z (1, 1) - z (0, 1) * z (1, 0)

def durrettRecombinationSign (g : G) : ℝ := if g.1 = g.2 then 1 else -1

end Rhone.Diffusion

clear_aux_proof_cache
set_main_module Rhone.Coalescent.TwoLocus.HaploidRecombinationClockCounterexample

noncomputable section
namespace Rhone.Coalescent
open Filter Finset MeasureTheory MvPolynomial Topology
open Diffusion MarkovChain MarkovChain.WFAllocationLD Probability
open scoped NNReal BoundedContinuousFunction
local notation "GametePath" => C(ℝ≥0, Fin 2 × Fin 2 → ℝ)

def durrettFourGameteGeneratorAt (R : ℝ) (f : MvPolynomial (Fin 2 × Fin 2) ℝ)
    (z : Fin 2 × Fin 2 → ℝ) : ℝ :=
  (∑ g, (-durrettRecombinationSign g * R * durrettFourGameteLD z) * eval z (pderiv g f)) +
  (1 / 2 : ℝ) * ∑ g, ∑ h, z g * ((if h = g then 1 else 0) - z h) *
    eval z (pderiv g (pderiv h f))

structure IsDurrettFourGameteProcessLaw (R : ℝ) (x : gameteSimplex 2 2)
    (Q : Measure GametePath) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure Q
  initial : Q.map (fun w => w 0) = Measure.dirac x.val
  mem : ∀ᵐ w ∂Q, ∀ t, w t ∈ gameteSimplex 2 2
  martingale : ∀ f : MvPolynomial (Fin 2 × Fin 2) ℝ, ∀ s t : ℝ≥0, s ≤ t →
    ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s) →
    ∀ h : (Fin k → Fin 2 × Fin 2 → ℝ) →ᵇ ℝ,
    ∫ w, (eval (w t) f - eval (w s) f -
        ∫ u in (s : ℝ)..t, durrettFourGameteGeneratorAt R f (w u.toNNReal)) *
      h (fun j => w (r j)) ∂Q = 0

end Rhone.Coalescent

clear_aux_proof_cache
set_main_module Rhone.Coalescent.TwoLocus.DurrettTwoLocusLaw

noncomputable section
namespace Rhone.Diffusion.DurrettTwoLocusLaw
open MeasureTheory MvPolynomial Filter Topology Rhone.Coalescent Rhone.Diffusion
open scoped NNReal BoundedContinuousFunction

abbrev GametePath := C(ℝ≥0, Fin 2 × Fin 2 → ℝ)

end Rhone.Diffusion.DurrettTwoLocusLaw

clear_aux_proof_cache
set_main_module Palomar.DurrettTwoLocusDiffusionLimit.Challenge

section DiploidLimitSection

namespace Rhone.Diffusion

open Filter Finset MeasureTheory MvPolynomial Set Topology
open Rhone.MarkovChain Rhone.MarkovChain.WFAllocationLD Rhone.Coalescent
open scoped NNReal BoundedContinuousFunction

local notation "GametePath" => C(ℝ≥0, Fin 2 × Fin 2 → ℝ)

/-- Existence and uniqueness of the Durrett four-gamete diffusion law for every `0 ≤ R` and
initial gamete distribution `x ∈ gameteSimplex 2 2`.

Source: durrett2008, sec. 8.2, Theorem 8.6, pp. 322–323. -/
theorem existsUnique_isDurrettFourGameteProcessLaw {R : ℝ} (hR : 0 ≤ R)
    (x : gameteSimplex 2 2) :
    ∃! Q : Measure GametePath, IsDurrettFourGameteProcessLaw R x Q := by
  sorry

end Rhone.Diffusion

end DiploidLimitSection

section PalomarWrappers

namespace Rhone.Palomar.DurrettTwoLocusDiffusionLimit

open Finset Filter MeasureTheory MvPolynomial Topology Set
open Rhone.MarkovChain Rhone.MarkovChain.WFAllocationLD Rhone.Coalescent Rhone.Diffusion
open Rhone.Diffusion.DurrettTwoLocusLaw
open scoped NNReal BoundedContinuousFunction

local notation "G" => Fin 2 × Fin 2

/-- Canonical index in `Fin 4` for two-locus biallelic gametes in `(AB, Ab, aB, ab)` order:
`(0, 0) ↦ 0`, `(0, 1) ↦ 1`, `(1, 0) ↦ 2`, `(1, 1) ↦ 3`. -/
def gameteIndex (g : G) : Fin 4 :=
  if g.1 = 0 then (if g.2 = 0 then 0 else 1) else (if g.2 = 0 then 2 else 3)

/-- Haplotype frequency vector in `Fin 2 × Fin 2 → ℝ` for an `M`-copy count state. -/
def wfGameteFreq (M : ℕ) (a : AlleleCounts M 4) (g : G) : ℝ :=
  ((a.val (gameteIndex g) : ℕ) : ℝ) / M

/-- General Durrett four-gamete diffusion path-law convergence (existence, uniqueness, and
convergence of all bounded continuous path expectations) for `ldWFChain (M N) _ (r N) 0` on
`M N` gene copies accelerated by `M N` with `(M N : ℝ) * r N → R`.
Source: durrett2008, sec. 8.2, Theorem 8.6, pp. 322–323. -/
theorem ldWFChain_durrett_pathLaw_converges
    (M : ℕ → ℕ) (hM : ∀ N, 0 < M N) (hMdiv : Tendsto (fun N => (M N : ℝ)) atTop atTop)
    (r : ℕ → ℝ) (hr0 : ∀ N, 0 ≤ r N) (hr1 : ∀ N, r N ≤ 1)
    (hmu0 : (0 : ℝ) ≤ 0) (hmu1 : (0 : ℝ) ≤ 1 / 2) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : Tendsto (fun N => (M N : ℝ) * r N) atTop (𝓝 R))
    (a : ∀ N, AlleleCounts (M N) 4) (z₀ : gameteSimplex 2 2)
    (hz : Tendsto (fun N => wfGameteFreq (M N) (a N)) atTop (𝓝 (z₀ : G → ℝ))) :
    ∃! Q : Measure GametePath, IsDurrettFourGameteProcessLaw R z₀ Q ∧
      ∀ F : GametePath →ᵇ ℝ,
        Tendsto (fun N : ℕ =>
          ∫ ω, F (vecPath (M N : ℝ) fun m => wfGameteFreq (M N) (ω m))
            ∂((ldWFChain (M N) (hM N) (r N) 0 (hr0 N) (hr1 N) hmu0 hmu1).pathLaw (a N)))
          atTop (𝓝 (∫ w, F w ∂Q)) := by
  sorry

/-- Diploid two-locus Wright–Fisher recombination scaling limit (`N + 1` diploid individuals,
`M = 2 * (N + 1)` gene copies, time accelerated by `2 * (N + 1)`, `2 * (N + 1) * r N → R`):
rescaled haplotype-frequency paths converge weakly in `C(ℝ≥0, Fin 2 × Fin 2 → ℝ)` to the unique
four-haplotype diffusion with drift `-η_i R D` and covariance `z_i (δ_{ij} - z_j)`.
Source: durrett2008, sec. 8.2, Theorem 8.6, pp. 322–323. -/
theorem wf_diploid_recombination_durrett_path_limit
    (hM : ∀ N, 0 < 2 * (N + 1))
    (r : ℕ → ℝ) (hr0 : ∀ N, 0 ≤ r N) (hr1 : ∀ N, r N ≤ 1)
    (hmu0 : (0 : ℝ) ≤ 0) (hmu1 : (0 : ℝ) ≤ 1 / 2) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : Tendsto (fun N : ℕ => ((2 * (N + 1) : ℕ) : ℝ) * r N) atTop (𝓝 R))
    (a : ∀ N, AlleleCounts (2 * (N + 1)) 4) (z₀ : gameteSimplex 2 2)
    (hz : Tendsto (fun N => wfGameteFreq (2 * (N + 1)) (a N)) atTop (𝓝 (z₀ : G → ℝ))) :
    ∃! Q : Measure GametePath, IsDurrettFourGameteProcessLaw R z₀ Q ∧
      ∀ F : GametePath →ᵇ ℝ,
        Tendsto (fun N : ℕ =>
          ∫ ω, F (vecPath ((2 * (N + 1) : ℕ) : ℝ) fun m => wfGameteFreq (2 * (N + 1)) (ω m))
            ∂((ldWFChain (2 * (N + 1)) (hM N) (r N) 0 (hr0 N) (hr1 N) hmu0 hmu1).pathLaw (a N)))
          atTop (𝓝 (∫ w, F w ∂Q)) := by
  sorry

end Rhone.Palomar.DurrettTwoLocusDiffusionLimit

end PalomarWrappers
