/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Polynomial.Sequence
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finsupp.Order
public import Mathlib.Data.List.Sort
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Measure.FiniteMeasureExt
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Independence.Conditional
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Probability.Martingale.OptionalStopping
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Probability.Process.FiniteDimensionalLaws
public import Mathlib.Probability.Process.HittingTime
public import Mathlib.RingTheory.Polynomial.Bernstein
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Topology.MetricSpace.Equicontinuity
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.Monotone
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Topology.UniformSpace.CompactConvergence

/-! # One-dimensional Wright–Fisher diffusion theory -/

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

clear_aux_proof_cache
set_main_module Rhone.Diffusion.Generator

namespace Rhone.Diffusion

open Polynomial Finset

noncomputable def wfGenerator (f : ℝ → ℝ) (x : ℝ) : ℝ := x * (1 - x) / 2 * deriv (deriv f) x

def polynomialFunctions : Set (ℝ → ℝ) := Set.range fun (p : ℝ[X]) (x : ℝ) => p.eval x

end Rhone.Diffusion

clear_aux_proof_cache
set_main_module Rhone.Diffusion.MartingaleProblem

namespace Rhone.Diffusion

open MeasureTheory Polynomial
open scoped NNReal BoundedContinuousFunction

/-- Background: ethier_kurtz1986, ch. 4. -/
structure IsMartingaleSolution (A : (ℝ → ℝ) → ℝ → ℝ) (D : Set (ℝ → ℝ)) (K : Set ℝ) (x : ℝ)
    (P : Measure C(ℝ≥0, ℝ)) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure P
  start : ∀ᵐ w ∂P, w 0 = x
  mem : ∀ᵐ w ∂P, ∀ t, w t ∈ K
  martingale : ∀ f ∈ D, ∀ s t : ℝ≥0, s ≤ t → ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s) →
    ∀ h : (Fin k → ℝ) →ᵇ ℝ,
      ∫ w, (f (w t) - f (w s) - ∫ u in (s : ℝ)..t, A f (w u.toNNReal)) * h (fun j => w (r j)) ∂P
        = 0

end Rhone.Diffusion

clear_aux_proof_cache
set_main_module Rhone.Diffusion.WrightFisher.Selection.Mutation

namespace Rhone.Diffusion

open MeasureTheory
open scoped NNReal

/-- Source: durrett2008, sec. 7.2. -/
noncomputable def wfSelectionMutationGenerator (s theta1 theta2 : ℝ)
    (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  wfGenerator f x +
    (s * x * (1 - x) + (theta1 * (1 - x) - theta2 * x) / 2) * deriv f x

/-- Source: durrett2008, sec. 7.2. Background: ethier_kurtz1986, ch. 4. -/
def IsWrightFisherSelectionMutationDiffusionLaw (s theta1 theta2 x : ℝ)
    (P : Measure C(ℝ≥0, ℝ)) : Prop :=
  IsMartingaleSolution (wfSelectionMutationGenerator s theta1 theta2)
    polynomialFunctions (Set.Icc 0 1) x P

end Rhone.Diffusion

clear_aux_proof_cache
set_main_module Rhone.Diffusion.Boundary.ContinuousPathHitting

namespace Rhone.Diffusion

open MeasureTheory Filter Topology Set
open scoped NNReal

def wfHitsBy (c : ℝ) (T : ℝ≥0) : Set C(ℝ≥0, ℝ) :=
  {w | ∃ u : ℝ≥0, u ≤ T ∧ w u = c}

end Rhone.Diffusion

clear_aux_proof_cache
set_main_module Rhone.Diffusion.Boundary.FirstBoundaryTime

namespace Rhone.Diffusion

open MeasureTheory Set
open scoped NNReal ENNReal

noncomputable def wfFirstBoundaryTime (w : C(ℝ≥0, ℝ)) : ℝ≥0∞ :=
  sInf ((fun t : ℝ≥0 => (t : ℝ≥0∞)) '' {t | w t = 0 ∨ w t = 1})

end Rhone.Diffusion

clear_aux_proof_cache
set_main_module Rhone.Diffusion.KimuraBoundaryProblem

namespace Rhone.Diffusion

open Set Filter Topology

noncomputable def kimuraFixation (σ x : ℝ) : ℝ :=
  (1 - Real.exp (-(2 * σ * x))) / (1 - Real.exp (-(2 * σ)))

noncomputable def kimuraFixationFn (σ x : ℝ) : ℝ := if σ = 0 then x else kimuraFixation σ x

end Rhone.Diffusion

clear_aux_proof_cache
set_main_module Rhone.Diffusion.WrightFisher.Selection.StationaryMeasure

namespace Rhone.Diffusion

open MeasureTheory Polynomial Set

/-- Source: durrett2008, sec. 7.5, eq. (7.27). -/
noncomputable def wrightMeasureSel (sigma theta1 theta2 : ℝ) : Measure ℝ :=
  (ProbabilityTheory.betaMeasure theta1 theta2).tilted
    (fun x => 2 * sigma * x)

end Rhone.Diffusion

clear_aux_proof_cache
set_main_module Rhone.Diffusion.WrightFisher.StationaryPathLaw

namespace Rhone.Diffusion

open MeasureTheory Polynomial Filter Topology Set
open scoped NNReal BoundedContinuousFunction

def IsWrightFisherSelectionMutationInitialLaw (sigma theta1 theta2 : ℝ)
    (mu : Measure ℝ) (P : Measure C(ℝ≥0, ℝ)) : Prop :=
  IsProbabilityMeasure P ∧ P.map (fun w => w (0 : ℝ≥0)) = mu ∧
    (∀ᵐ w ∂P, ∀ t, w t ∈ Set.Icc (0 : ℝ) 1) ∧
    ∀ f ∈ polynomialFunctions, ∀ s t : ℝ≥0, s ≤ t →
      ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s) →
      ∀ h : (Fin k → ℝ) →ᵇ ℝ,
        (∫ w, (f (w t) - f (w s) -
          ∫ u in (s : ℝ)..t,
            wfSelectionMutationGenerator sigma theta1 theta2 f (w u.toNNReal)) *
              h (fun j => w (r j)) ∂P) = 0

noncomputable def wfSMShiftPath (a : ℝ≥0) (w : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) :=
  w.comp ⟨fun u : ℝ≥0 => a + u, continuous_const.add continuous_id⟩

end Rhone.Diffusion

clear_aux_proof_cache
set_main_module Rhone.Diffusion.WrightFisher.Mutation.PathReversibility

namespace Rhone.Diffusion

open MeasureTheory Polynomial Set Module
open scoped NNReal BoundedContinuousFunction

noncomputable def wfStoppedPath (T : ℝ≥0) (w : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) :=
  w.comp ⟨fun u : ℝ≥0 => min u T, continuous_id.min continuous_const⟩

noncomputable def wfReversedStoppedPath (T : ℝ≥0) (w : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) :=
  w.comp ⟨fun u : ℝ≥0 => T - min u T,
    continuous_const.sub (continuous_id.min continuous_const)⟩

end Rhone.Diffusion

clear_aux_proof_cache
set_main_module Palomar.WrightFisherDiffusionTheory.Challenge

namespace Rhone.Diffusion

open MeasureTheory Polynomial Filter Topology Set
open scoped NNReal ENNReal BoundedContinuousFunction

/-! ## Boundary behaviour at 0 -/

/-- Source: durrett2008, sec. 7.10, Thms 7.18–7.19 and Example 7.33, pp. 293–296.
Background: feller1952. -/
theorem IsWrightFisherSelectionMutationDiffusionLaw.lower_boundary_accessible
    {sigma theta1 theta2 x : ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationDiffusionLaw sigma theta1 theta2 x P)
    (h1 : 0 ≤ theta1) (h1lt : theta1 < 1) (h2 : 0 ≤ theta2)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ T : ℝ≥0, 0 < P (wfHitsBy 0 T) := by
  sorry

/-- Source: durrett2008, sec. 7.10, Thms 7.18–7.19 and Example 7.33, pp. 293–296.
Background: feller1952. -/
theorem IsWrightFisherSelectionMutationDiffusionLaw.lower_positive_no_return_ae
    {s theta1 theta2 x : ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationDiffusionLaw s theta1 theta2 x P)
    (h1 : 1 ≤ theta1) (h2 : 0 ≤ theta2) (a : ℝ≥0) :
    ∀ᵐ w ∂P, 0 < w a → ∀ t : ℝ≥0, a ≤ t → 0 < w t := by
  sorry

/-! ## Spectral gap, reversibility, mixing, and ergodic averages -/

/-- Source: saumard2018_weighted_poincare, Thm 6, eq. (22), pp. 9–11. -/
theorem beta_polynomial_poincare
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (p : ℝ[X]) :
    (a + b) * (∫ x,
      (p.eval x - ∫ y, p.eval y ∂ProbabilityTheory.betaMeasure a b) ^ 2
        ∂ProbabilityTheory.betaMeasure a b) ≤
      ∫ x, x * (1 - x) * (p.derivative.eval x) ^ 2
        ∂ProbabilityTheory.betaMeasure a b := by
  sorry

/-- Source: saumard2018_weighted_poincare, Thm 6, eq. (22), pp. 9–11. -/
theorem beta_polynomial_poincare_optimal
    {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : ∀ p : ℝ[X], c * (∫ x,
      (p.eval x - ∫ y, p.eval y ∂ProbabilityTheory.betaMeasure a b) ^ 2
        ∂ProbabilityTheory.betaMeasure a b) ≤
      ∫ x, x * (1 - x) * (p.derivative.eval x) ^ 2
        ∂ProbabilityTheory.betaMeasure a b) : c ≤ a + b := by
  sorry

/-- Source: saumard2018_weighted_poincare, Thm 6, eq. (22), pp. 9–11. Background: ewens2004,
ch. 4–5. -/
theorem beta_polynomial_generator_spectral_gap
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (p : ℝ[X]) :
    (a + b) / 2 * (∫ x,
      (p.eval x - ∫ y, p.eval y ∂ProbabilityTheory.betaMeasure a b) ^ 2
        ∂ProbabilityTheory.betaMeasure a b) ≤
      -(∫ x, p.eval x * wfSelectionMutationGenerator 0 a b
        (fun z => p.eval z) x ∂ProbabilityTheory.betaMeasure a b) := by
  sorry

/-- Background: ethier_kurtz1986, ch. 10; ewens2004, ch. 4–5; wright1937. -/
theorem wrightFisherMutation_stationaryReversiblePathLaw_exists
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ P : Measure C(ℝ≥0, ℝ),
      IsWrightFisherSelectionMutationInitialLaw 0 a b
        (ProbabilityTheory.betaMeasure a b) P ∧
      (∀ u : ℝ≥0, P.map (fun w => w u) = ProbabilityTheory.betaMeasure a b) ∧
      (∀ u : ℝ≥0, P.map (wfSMShiftPath u) = P) ∧
      ∀ T : ℝ≥0, P.map (wfStoppedPath T) = P.map (wfReversedStoppedPath T) := by
  sorry

/-- Background: ethier_kurtz1986, ch. 10; ewens2004, ch. 4–5. -/
theorem wrightFisherMutation_continuous_cylinder_uniform_mixing
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (f : ℝ → ℝ) (hf : Continuous f) {eps : ℝ} (heps : 0 < eps) :
    ∃ T : ℝ≥0, ∀ {mu0 : Measure ℝ} {P : Measure C(ℝ≥0, ℝ)},
      IsWrightFisherSelectionMutationInitialLaw 0 a b mu0 P →
      ∀ s u : ℝ≥0, T ≤ u → ∀ k : ℕ, ∀ r : Fin k → ℝ≥0,
      (∀ j, r j ≤ s) → ∀ h : (Fin k → ℝ) →ᵇ ℝ, ‖h‖ ≤ 1 →
      |(∫ w, f (w (s + u)) * h (fun j => w (r j)) ∂P) -
        (∫ z, f z ∂ProbabilityTheory.betaMeasure a b) *
          ∫ w, h (fun j => w (r j)) ∂P| < eps := by
  sorry

/-- Background: ethier_kurtz1986, ch. 10; ewens2004, ch. 4–5. -/
theorem IsWrightFisherSelectionMutationInitialLaw.mutation_stationary_continuous_time_averages
    {theta1 theta2 : ℝ} (h1 : 0 < theta1) (h2 : 0 < theta2)
    {mu0 : Measure ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationInitialLaw 0 theta1 theta2 mu0 P)
    (hstat : ∀ t : ℝ≥0, P.map (fun w => w t) = mu0) :
    ∀ᵐ w ∂P, ∀ f : ℝ → ℝ, Continuous f →
      Filter.Tendsto
        (fun T : ℝ≥0 => (1 / (T : ℝ)) *
          ∫ u in (0 : ℝ)..(T : ℝ), f (w u.toNNReal))
        Filter.atTop
        (nhds (∫ z, f z ∂ProbabilityTheory.betaMeasure theta1 theta2)) := by
  sorry

/-! ## Conditioning on fixation, absorption time, and strong selection -/

/-- Model: durrett2008, sec. 7.9. Background: durrett2008, sec. 7.9, Example 7.30,
pp. 291–292; maruyama1974_age; maruyama_kimura1974; ewens2004, ch. 4–5. -/
theorem IsWrightFisherSelectionMutationDiffusionLaw.cond_first_one_eq_neg_selection
    {sigma x : ℝ} {P Q : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationDiffusionLaw sigma 0 0 x P)
    (hQ : IsWrightFisherSelectionMutationDiffusionLaw (-sigma) 0 0 x Q)
    (hx : 0 < x) :
    ProbabilityTheory.cond P
        {w | ∃ t : ℝ≥0, w t = 1 ∧ ∀ u : ℝ≥0, u ≤ t → w u ≠ 0} =
      ProbabilityTheory.cond Q
        {w | ∃ t : ℝ≥0, w t = 1 ∧ ∀ u : ℝ≥0, u ≤ t → w u ≠ 0} := by
  sorry

/-- Method: durrett2008, sec. 7.6, Thm 7.13, pp. 275–276. Background: kimura_ohta1969;
ewens2004, ch. 4–5. -/
theorem IsWrightFisherSelectionMutationDiffusionLaw.variance_firstBoundaryTime_eq_green
    {sigma x : ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationDiffusionLaw sigma 0 0 x P) :
    let K : ℝ → ℝ → ℝ := fun z y =>
      (2 * kimuraFixationFn sigma (min z y) *
        (1 - kimuraFixationFn sigma (max z y))) /
        (y * (1 - y) * deriv (kimuraFixationFn sigma) y)
    let M1 : ℝ → ℝ := fun z => ∫ y in (0 : ℝ)..1, K z y
    ProbabilityTheory.variance (fun w => (wfFirstBoundaryTime w).toReal) P =
      (2 * ∫ y in (0 : ℝ)..1, K x y * M1 y) - (M1 x) ^ 2 := by
  sorry

/-- Model: wright1937; durrett2008, sec. 7.5, eq. (7.27). -/
theorem rescaled_wrightMeasureSel_uniform_measurable_gamma_atTop
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {eps : ℝ} (heps : 0 < eps) :
    ∀ᶠ sigma : ℝ in Filter.atTop, ∀ f : ℝ → ℝ,
      Measurable f → (∀ y : ℝ, |f y| ≤ 1) →
      |(∫ x, f (2 * sigma * (1 - x)) ∂wrightMeasureSel sigma a b) -
        ∫ y, f y ∂ProbabilityTheory.gammaMeasure b 1| < eps := by
  sorry

end Rhone.Diffusion
