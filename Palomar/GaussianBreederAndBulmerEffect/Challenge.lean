/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.CharacteristicFunction
public import Mathlib.Probability.Moments.Variance

/-! # Multivariate Gaussian Stein identities, nonlinear Breeder's equation, and the Bulmer effect -/

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section

elab "clear_aux_proof_cache" : command => do
  Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
  let ext ← unsafe Lean.Elab.Command.liftCoreM
    (Lean.evalConst (Lean.EnvExtension (Lean.PersistentHashMap Nat Nat))
      (Lean.Name.mkNum `_private.Lean.Meta.Match.Match 0 ++ `Lean.Meta.Match.matcherExt))
  Lean.modifyEnv fun env => ext.setState env {}

elab "set_main_module " m:ident : command =>
  Lean.modifyEnv fun env => env.setMainModule m.getId

set_main_module Rhone.Probability.DiploidMendelianMarginal

namespace Rhone.Probability.DiploidMarginalSelection
open MeasureTheory
open scoped ENNReal
noncomputable def meiosisMaskLaw (n : ℕ) : Measure (Fin n → Fin 2) :=
  Measure.pi (fun _ => (PMF.uniformOfFintype (Fin 2)).toMeasure)
instance (n : ℕ) : IsProbabilityMeasure (meiosisMaskLaw n) := by
  unfold meiosisMaskLaw; infer_instance

end Rhone.Probability.DiploidMarginalSelection

clear_aux_proof_cache

set_main_module Rhone.Dynamics.TraitBalance

namespace Rhone.Dynamics.TraitBalance
open ProbabilityTheory MeasureTheory
open scoped ENNReal NNReal MeasureTheory

def stabilizingFitness (S : ℝ≥0) (z : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-z^2/(2*(S : ℝ))))

def selectionMass (V S : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ z, stabilizingFitness S z ∂(gaussianReal 0 V)

end Rhone.Dynamics.TraitBalance

clear_aux_proof_cache

set_main_module Rhone.MarkovChain.GaussianHouseOfCards

namespace Rhone.MarkovChain.GaussianHouseOfCards
open ProbabilityTheory MeasureTheory
open scoped ENNReal NNReal
def gaussianFitness (S : ℝ) (z : ℝ) : ℝ := Real.exp (-z^2/(2*S))

end Rhone.MarkovChain.GaussianHouseOfCards

clear_aux_proof_cache

set_main_module Rhone.Statistics.QuantitativeGenetics.GaussianBreederSource

namespace Rhone.Statistics.GaussianBreeder
open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix.Norms.L2Operator RealInnerProductSpace
abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev GaussianParent (n : ℕ) := (V n × V n) × V n

noncomputable def gaussianParentLaw (n : ℕ) (G E : Matrix (Fin n) (Fin n) ℝ) :
    Measure (GaussianParent n) :=
  ((multivariateGaussian 0 ((1 / 2 : ℝ) • G)).prod
    (multivariateGaussian 0 ((1 / 2 : ℝ) • G))).prod
      (multivariateGaussian 0 E)

def gaussianBreedingValue {n : ℕ} (q : GaussianParent n) : V n := q.1.1 + q.1.2
def gaussianPhenotype {n : ℕ} (m : V n) (q : GaussianParent n) : V n :=
  m + gaussianBreedingValue q + q.2

noncomputable def gaussianMeanFitness (n : ℕ) (G E : Matrix (Fin n) (Fin n) ℝ)
    (w : V n → ℝ) (m : V n) : ℝ :=
  ∫ q, w (gaussianPhenotype m q) ∂gaussianParentLaw n G E

noncomputable def gaussianSelectedParentLaw (n : ℕ)
    (G E : Matrix (Fin n) (Fin n) ℝ) (w : V n → ℝ) (m : V n) :
    Measure (GaussianParent n) :=
  (ENNReal.ofReal (gaussianMeanFitness n G E w m))⁻¹ •
    (gaussianParentLaw n G E).withDensity
      (fun q => ENNReal.ofReal (w (gaussianPhenotype m q)))

def gaussianTransmittedHomologue {n : ℕ} (q : GaussianParent n) (b : Fin 2) : V n :=
  if b = 0 then q.1.1 else q.1.2

noncomputable def gaussianOffspringLaw (n : ℕ)
    (G E : Matrix (Fin n) (Fin n) ℝ) (w : V n → ℝ) (m : V n) : Measure (V n) :=
  let sel := gaussianSelectedParentLaw n G E w m
  let coin := (PMF.uniformOfFintype (Fin 2)).toMeasure
  ((sel.prod sel).prod ((coin.prod coin).prod (multivariateGaussian 0 E))).map
    (fun p => m + gaussianTransmittedHomologue p.1.1 p.2.1.1 +
      gaussianTransmittedHomologue p.1.2 p.2.1.2 + p.2.2)

noncomputable def gaussianSelectionDifferential (n : ℕ)
    (G E : Matrix (Fin n) (Fin n) ℝ) (w : V n → ℝ) (m : V n) : V n :=
  (∫ q, gaussianPhenotype m q ∂gaussianSelectedParentLaw n G E w m) - m

noncomputable def gaussianSelectionGradient (n : ℕ)
    (G E : Matrix (Fin n) (Fin n) ℝ) (w : V n → ℝ) (m : V n) : V n :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (G + E)⁻¹
    (gaussianSelectionDifferential n G E w m)

end Rhone.Statistics.GaussianBreeder

clear_aux_proof_cache

set_main_module Palomar.GaussianBreederAndBulmerEffect.Challenge

namespace Rhone.Statistics.GaussianBreeder

open MeasureTheory ProbabilityTheory

section SteinAndGradient

open scoped RealInnerProductSpace Matrix.Norms.L2Operator

/-- Source: lande_arnold1983, pp. 1212–1213, eq. 5b–9. -/
theorem multivariateGaussian_stein_direction (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ)
    (hS : S.PosSemidef) (w : V n → ℝ) (hw : ContDiff ℝ 1 w) (m : V n)
    (C D : ℝ) (hwbound : ∀ x, |w x| ≤ C) (hdbound : ∀ x, ‖fderiv ℝ w x‖ ≤ D) (v : V n) :
    (∫ x, ⟪v, x⟫ * w (m + x) ∂multivariateGaussian 0 S) =
      ∫ x, fderiv ℝ w (m + x) (Matrix.toEuclideanCLM (𝕜 := ℝ) S v) ∂multivariateGaussian 0 S := by
  sorry

/-- Source: lande_arnold1983, pp. 1212–1213, eq. 5b–9. -/
theorem phenotypeGaussian_stein_score (n : ℕ) (G E : Matrix (Fin n) (Fin n) ℝ)
    (hG : G.PosSemidef) (hE : E.PosSemidef) (hP : Matrix.det (G + E) ≠ 0)
    (w : V n → ℝ) (hw : ContDiff ℝ 1 w) (m : V n) (C : ℝ)
    (hwbound : ∀ z, |w z| ≤ C) (hdbound : ∀ z, ‖fderiv ℝ w z‖ ≤ C) (v : V n) :
    (∫ q, ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (G + E)⁻¹ v, gaussianPhenotype m q - m⟫ *
      w (gaussianPhenotype m q) ∂gaussianParentLaw n G E) =
      ∫ q, fderiv ℝ w (gaussianPhenotype m q) v ∂gaussianParentLaw n G E := by
  sorry

/-- Source: lande_arnold1983, pp. 1212–1213, eq. 5b–9. -/
theorem gaussian_nonlinear_average_fitness_gradient (n : ℕ)
    (G E : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosSemidef) (hE : E.PosSemidef)
    (hP : Matrix.det (G + E) ≠ 0) (w : V n → ℝ) (hw : ContDiff ℝ 1 w)
    (hw0 : ∀ z, 0 ≤ w z) (C : ℝ) (hC : 0 ≤ C)
    (hwbound : ∀ z, |w z| ≤ C) (hdbound : ∀ z, ‖fderiv ℝ w z‖ ≤ C)
    (m : V n) (hbar : 0 < gaussianMeanFitness n G E w m) :
    innerSL ℝ (gaussianSelectionGradient n G E w m) =
      (gaussianMeanFitness n G E w m)⁻¹ •
        (∫ q, fderiv ℝ w (gaussianPhenotype m q) ∂gaussianParentLaw n G E) := by
  sorry

/-- Source: lande_arnold1983, pp. 1212–1213, eq. 5b–9; lande1979, eq. 7, p. 404. -/
theorem gaussian_nonlinear_log_mean_fitness_derivative (n : ℕ)
    (G E : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosSemidef) (hE : E.PosSemidef)
    (hP : Matrix.det (G + E) ≠ 0) (w : V n → ℝ) (hw : ContDiff ℝ 1 w)
    (hw0 : ∀ z, 0 ≤ w z) (C : ℝ) (hC : 0 ≤ C)
    (hwbound : ∀ z, |w z| ≤ C) (hdbound : ∀ z, ‖fderiv ℝ w z‖ ≤ C)
    (m : V n) (hbar : 0 < gaussianMeanFitness n G E w m) :
    HasFDerivAt (fun a => Real.log (gaussianMeanFitness n G E w a))
      (innerSL ℝ (gaussianSelectionGradient n G E w m)) m := by
  sorry

end SteinAndGradient

section BreederResponse

open scoped ENNReal

/-- Source: lande_arnold1983, p. 1212, eq. 5b. -/
theorem gaussian_conditional_breeding_mean (n : ℕ)
    (G E : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosSemidef) (hE : E.PosSemidef)
    (hP : Matrix.det (G + E) ≠ 0) (m : V n) :
    (gaussianParentLaw n G E)[gaussianBreedingValue |
      MeasurableSpace.comap (gaussianPhenotype m) inferInstance] =ᵐ[gaussianParentLaw n G E]
      fun q => Matrix.toEuclideanCLM (𝕜 := ℝ) (G * (G + E)⁻¹)
        (gaussianPhenotype m q - m) := by
  sorry

/-- Source: lande_arnold1983, p. 1212, eq. 2a–6a. -/
theorem selectedParent_linear_mean (n : ℕ)
    (G E C : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosSemidef) (hE : E.PosSemidef)
    (hP : Matrix.det (G + E) ≠ 0) (L : GaussianParent n →L[ℝ] V n)
    (hLC : ∀ i j, cov[fun q => L q i, fun q : GaussianParent n =>
      (gaussianBreedingValue q + q.2) j; gaussianParentLaw n G E] = C i j)
    (w : V n → ℝ) (hw : Measurable w) (hw0 : ∀ z, 0 ≤ w z) (m : V n)
    (hwint : Integrable (fun q => w (gaussianPhenotype m q)) (gaussianParentLaw n G E))
    (hzwint : Integrable (fun q => w (gaussianPhenotype m q) • gaussianPhenotype m q)
      (gaussianParentLaw n G E)) (hbar : 0 < gaussianMeanFitness n G E w m) :
    Integrable L (gaussianSelectedParentLaw n G E w m) ∧
      (∫ q, L q ∂gaussianSelectedParentLaw n G E w m) =
        Matrix.toEuclideanCLM (𝕜 := ℝ) (C * (G + E)⁻¹)
          (gaussianSelectionDifferential n G E w m) := by
  sorry

abbrev mendelianCoin := (PMF.uniformOfFintype (Fin 2)).toMeasure

abbrev offspringNoiseLaw {n : ℕ} (E : Matrix (Fin n) (Fin n) ℝ) :=
  (mendelianCoin.prod mendelianCoin).prod (multivariateGaussian 0 E)

/-- Source: lande_arnold1983, p. 1212, eq. 6b. -/
theorem gaussian_mendelian_nonlinear_response (n : ℕ)
    (G E : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosSemidef) (hE : E.PosSemidef)
    (hP : Matrix.det (G + E) ≠ 0) (w : V n → ℝ) (hw : Measurable w)
    (hw0 : ∀ z, 0 ≤ w z) (m : V n)
    (hwint : Integrable (fun q => w (gaussianPhenotype m q))
      (gaussianParentLaw n G E))
    (hzwint : Integrable (fun q => w (gaussianPhenotype m q) • gaussianPhenotype m q)
      (gaussianParentLaw n G E))
    (hbar : 0 < gaussianMeanFitness n G E w m) :
    (∫ z, z ∂gaussianOffspringLaw n G E w m) - m =
      Matrix.toEuclideanCLM (𝕜 := ℝ) G (gaussianSelectionGradient n G E w m) := by
  sorry

def scalarHeritability (G E : Matrix (Fin 1) (Fin 1) Real) : Real :=
  variance (fun q : GaussianParent 1 => gaussianBreedingValue q 0)
      (gaussianParentLaw 1 G E) /
    variance (fun q : GaussianParent 1 => (gaussianBreedingValue q + q.2) 0)
      (gaussianParentLaw 1 G E)

/-- Source: lande_arnold1983, pp. 1212–1213, eq. 5a–6b; lush1937; falconer_mackay1996, ch. 10. -/
theorem gaussian_mendelian_scalar_response (G E : Matrix (Fin 1) (Fin 1) Real)
    (hG : G.PosSemidef) (hE : E.PosSemidef) (hP : Matrix.det (G + E) ≠ 0)
    (w : V 1 → Real) (hw : Measurable w) (hw0 : ∀ z, 0 ≤ w z) (m : V 1)
    (hwint : Integrable (fun q => w (gaussianPhenotype m q)) (gaussianParentLaw 1 G E))
    (hzwint : Integrable (fun q => w (gaussianPhenotype m q) • gaussianPhenotype m q)
      (gaussianParentLaw 1 G E))
    (hbar : 0 < gaussianMeanFitness 1 G E w m) :
    ((∫ z, z ∂gaussianOffspringLaw 1 G E w m) - m) 0 =
      scalarHeritability G E * (gaussianSelectionDifferential 1 G E w m) 0 := by
  sorry

end BreederResponse

end Rhone.Statistics.GaussianBreeder

namespace Rhone.Statistics.GaussianBulmer

open MeasureTheory ProbabilityTheory GaussianBreeder Probability.DiploidMarginalSelection
open scoped ENNReal

section FreeAssortmentBulmer

def homologueDifference {n : ℕ} (q : GaussianParent n) : V n := q.1.1-q.1.2

def maskSign {n : ℕ} (b : Fin n → Fin 2) (i : Fin n) : ℝ := if b i=0 then 1 else -1

def freelyTransmitted {n : ℕ} (q : GaussianParent n) (b : Fin n → Fin 2) : V n :=
  WithLp.toLp 2 (fun i => if b i=0 then q.1.1 i else q.1.2 i)

def maskQuadratic (n : ℕ) (G : Matrix (Fin n) (Fin n) ℝ)
    (b : Fin n → Fin 2) : ℝ :=
  ∑ i, ∑ j, G i j * maskSign b i * maskSign b j

noncomputable def freelyAssortingGameteLaw (n : ℕ)
    (G E : Matrix (Fin n) (Fin n) ℝ) (w : V n → ℝ) (m : V n) : Measure (V n) :=
  ((gaussianSelectedParentLaw n G E w m).prod (meiosisMaskLaw n)).map
    (fun p => freelyTransmitted p.1 p.2)

noncomputable def freelyAssortingOffspringLaw (n : ℕ)
    (G E : Matrix (Fin n) (Fin n) ℝ) (w : V n → ℝ) (m : V n) : Measure (V n) :=
  ((freelyAssortingGameteLaw n G E w m).prod
    (freelyAssortingGameteLaw n G E w m)).map (fun p => p.1+p.2)

def stabilizingFitness (n : ℕ) (S : ℝ) (z : V n) : ℝ :=
  MarkovChain.GaussianHouseOfCards.gaussianFitness S (∑ i, z i)

/--
Source: bulmer1971, eq. (17), p. 206; bulmer1974, p. 282; turelli2017_infinitesimal, sec. 4, p. 48.
-/
theorem selected_difference_covariance (n : ℕ) (G E : Matrix (Fin n) (Fin n) ℝ)
    (hG : G.PosSemidef) (w : V n → ℝ) (hw : Measurable w) (hw0 : ∀ z, 0 ≤ w z)
    (m : V n) (hbar : 0 < gaussianMeanFitness n G E w m) (i j : Fin n) :
    cov[fun q => homologueDifference q i, fun q => homologueDifference q j;
      gaussianSelectedParentLaw n G E w m] = G i j := by
  sorry

/--
Source: bulmer1971, eq. (17), p. 206; bulmer1974, p. 282; turelli2017_infinitesimal, sec. 4, p. 48.
-/
theorem selected_breeding_difference_covariance_zero (n : ℕ)
    (G E : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosSemidef)
    (w : V n → ℝ) (hw : Measurable w) (hw0 : ∀ z, 0 ≤ w z)
    (C : ℝ) (hwC : ∀ z, w z ≤ C) (m : V n)
    (hbar : 0 < gaussianMeanFitness n G E w m) (i j : Fin n) :
    cov[fun q => gaussianBreedingValue q i, fun q => homologueDifference q j;
      gaussianSelectedParentLaw n G E w m] = 0 := by
  sorry

/--
Source: bulmer1971, eq. (17), p. 206; bulmer1974, p. 282; turelli2017_infinitesimal, sec. 4, p. 48.
-/
theorem gaussian_input_gamete_covariance (n : ℕ)
    (G E : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosSemidef)
    (w : V n → ℝ) (hw : Measurable w) (hw0 : ∀ z, 0 ≤ w z)
    (C : ℝ) (hwC : ∀ z, w z ≤ C) (m : V n)
    (hbar : 0 < gaussianMeanFitness n G E w m) (i j : Fin n) :
    cov[fun z => z i, fun z => z j; freelyAssortingGameteLaw n G E w m] =
      cov[fun q => gaussianBreedingValue q i, fun q => gaussianBreedingValue q j;
        gaussianSelectedParentLaw n G E w m]/4 + if i=j then G i i/4 else 0 := by
  sorry

/--
Source: bulmer1971, eq. (17), p. 206; bulmer1974, p. 282; turelli2017_infinitesimal, sec. 4, p. 48.
-/
theorem gaussian_input_free_assortment_covariance (n : ℕ)
    (G E : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosSemidef) (hE : E.PosSemidef)
    (w : V n → ℝ) (hw : Measurable w) (hw0 : ∀ z, 0 ≤ w z)
    (C : ℝ) (hC : 0 ≤ C) (hwC : ∀ z, w z ≤ C) (m : V n)
    (hbar : 0 < gaussianMeanFitness n G E w m) (i j : Fin n) :
    cov[fun z => z i, fun z => z j; freelyAssortingOffspringLaw n G E w m] =
      cov[fun q => gaussianBreedingValue q i, fun q => gaussianBreedingValue q j;
        gaussianSelectedParentLaw n G E w m]/2 + if i=j then G i i/2 else 0 := by
  sorry

/--
Source: bulmer1971, eq. (17), p. 206; bulmer1974, p. 282; turelli2017_infinitesimal, sec. 4, p. 48.
-/
theorem gaussian_input_free_assortment_variance (n : ℕ)
    (G E : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosSemidef) (hE : E.PosSemidef)
    (w : V n → ℝ) (hw : Measurable w) (hw0 : ∀ z, 0 ≤ w z)
    (C : ℝ) (hC : 0 ≤ C) (hwC : ∀ z, w z ≤ C) (m : V n)
    (hbar : 0 < gaussianMeanFitness n G E w m) :
    Var[fun z => ∑ i, z i; freelyAssortingOffspringLaw n G E w m] =
      Var[fun q => ∑ i, gaussianBreedingValue q i;
        gaussianSelectedParentLaw n G E w m]/2 + (∑ i, G i i)/2 := by
  sorry

/-- Source: bulmer1971, eq. (17), (22), pp. 206, 208; bulmer1974, p. 282; turelli2017_infinitesimal,
sec. 4, p. 48. -/
theorem gaussian_stabilizing_free_assortment_variance (n : ℕ)
    (G E : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosSemidef) (hE : E.PosSemidef)
    (S : ℝ) (hS : 0 < S) (m : V n) :
    Var[fun z => ∑ i, z i;
      freelyAssortingOffspringLaw n G E (stabilizingFitness n S) m] =
      Var[fun q => ∑ i, gaussianBreedingValue q i;
        gaussianSelectedParentLaw n G E (stabilizingFitness n S) m]/2 +
        (∑ i, G i i)/2 := by
  sorry

end FreeAssortmentBulmer

end Rhone.Statistics.GaussianBulmer

namespace Rhone.Statistics.BulmerEffect

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal ProbabilityTheory

section ClassicalBulmer

/-- Source: bulmer1971, eq. (19), p. 207. -/
def selectionIntensity (x : ℝ) : ℝ :=
  gaussianPDFReal 0 1 x / (gaussianReal 0 1).real (Ioi x)

/-- Source: bulmer1971, eq. (20), p. 207. -/
def truncationK (x : ℝ) : ℝ :=
  selectionIntensity x * (selectionIntensity x - x)

/-- Source: bulmer1971, eq. (20), p. 207. -/
theorem truncation_variance_reduction_factor_mem_Ioo (x : ℝ) :
    truncationK x ∈ Ioo 0 1 := by
  sorry

/-- Source: bulmer1971, eq. (22), p. 208; lande1975, p. 225, eq. 2–4. -/
def stabilizingK (VP ωSq : ℝ) : ℝ :=
  VP / (VP + ωSq)

/-- Source: bulmer1971, eq. (1)–(3), (17)–(20), pp. 201–207. -/
theorem breeding_value_truncation_shift {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A E : Ω → ℝ} {vA vE : ℝ≥0}
    (hP : 0 < vA + vE) (hA : HasLaw A (gaussianReal 0 vA) μ)
    (hE : HasLaw E (gaussianReal 0 vE) μ) (hAE : A ⟂ᵢ[μ] E) (x : ℝ) :
    let P := A + E
    let VP : ℝ := (vA : ℝ) + (vE : ℝ)
    let h2 : ℝ := (vA : ℝ) / VP
    Var[A; μ[|P ⁻¹' Ioi (x * Real.sqrt VP)]] - (vA : ℝ) =
      -truncationK x * h2 * (vA : ℝ) := by
  sorry

/-- Source: bulmer1971, eq. (22), p. 208; lande1975, p. 225, eq. 2–4. -/
theorem breeding_value_stabilizing_shift {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A E : Ω → ℝ} {vA vE ωSq : ℝ≥0}
    (hP : 0 < vA + vE) (hω : 0 < ωSq)
    (hA : HasLaw A (gaussianReal 0 vA) μ)
    (hE : HasLaw E (gaussianReal 0 vE) μ) (hAE : A ⟂ᵢ[μ] E) :
    let P := A + E
    let VP : ℝ := (vA : ℝ) + (vE : ℝ)
    let h2 : ℝ := (vA : ℝ) / VP
    let μStab : Measure Ω :=
      (Dynamics.TraitBalance.selectionMass (vA + vE) ωSq)⁻¹ •
        μ.withDensity (fun ω => Dynamics.TraitBalance.stabilizingFitness ωSq (P ω))
    Var[A; μStab] - (vA : ℝ) =
      -stabilizingK VP (ωSq : ℝ) * h2 * (vA : ℝ) := by
  sorry

clear_aux_proof_cache

/-- Source: bulmer1971, eq. (17)–(18), p. 206; bulmer1974, eq. (11), p. 285. -/
def bulmerStep (Vg VE k r d : ℝ) : ℝ :=
  (1 - r) * d - (k / 2) * (Vg + d) ^ 2 / (Vg + d + VE)

/-- Source: bulmer1971, eq. (21), p. 207; bulmer1974, eq. (12), p. 285. -/
def bulmerEquilibriumVA (Vg VE k r : ℝ) : ℝ :=
  (r * (Vg - VE) + Real.sqrt (r ^ 2 * (Vg + VE) ^ 2 + 2 * r * k * Vg * VE)) / (2 * r + k)

/-- Source: bulmer1971, eq. (21), p. 207; bulmer1974, eq. (12), p. 285. -/
def bulmerEquilibriumD (Vg VE k r : ℝ) : ℝ :=
  bulmerEquilibriumVA Vg VE k r - Vg

/-- Source: bulmer1971, eq. (21), p. 207; bulmer1974, eq. (12), p. 285. -/
theorem bulmer_equilibrium_strict_reduction {Vg VE k r : ℝ}
    (hVg : 0 < Vg) (hVE : 0 ≤ VE) (hk : k ∈ Ioo 0 1) (hr : r ∈ Ioc 0 (1 / 2)) :
    bulmerEquilibriumD Vg VE k r < 0 ∧
      Vg + bulmerEquilibriumD Vg VE k r = bulmerEquilibriumVA Vg VE k r ∧
      0 < bulmerEquilibriumVA Vg VE k r ∧
      bulmerEquilibriumVA Vg VE k r < Vg := by
  sorry

/-- Source: bulmer1971, eq. (21), p. 207; bulmer1974, eq. (12), p. 285. -/
theorem bulmer_equilibrium_unique {Vg VE k r : ℝ}
    (hVg : 0 < Vg) (hVE : 0 ≤ VE) (hk : k ∈ Ioo 0 1) (hr : r ∈ Ioc 0 (1 / 2)) :
    ∃! d, -Vg < d ∧ bulmerStep Vg VE k r d = d := by
  sorry

end ClassicalBulmer

end Rhone.Statistics.BulmerEffect
