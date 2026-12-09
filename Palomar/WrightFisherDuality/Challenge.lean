module

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential

set_option maxSynthPendingDepth 3

@[expose] public section

elab "clear_aux_proof_cache" : command =>
  Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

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

structure IsMartingaleSolution (A : (ℝ → ℝ) → ℝ → ℝ) (D : Set (ℝ → ℝ)) (K : Set ℝ) (x : ℝ)
    (P : Measure C(ℝ≥0, ℝ)) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure P
  start : ∀ᵐ w ∂P, w 0 = x
  mem : ∀ᵐ w ∂P, ∀ t, w t ∈ K
  martingale : ∀ f ∈ D, ∀ s t : ℝ≥0, s ≤ t → ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s) →
    ∀ h : (Fin k → ℝ) →ᵇ ℝ,
      ∫ w, (f (w t) - f (w s) - ∫ u in (s : ℝ)..t, A f (w u.toNNReal)) * h (fun j => w (r j)) ∂P
        = 0

def IsWrightFisherDiffusionLaw (x : ℝ) (P : Measure C(ℝ≥0, ℝ)) : Prop :=
  IsMartingaleSolution wfGenerator polynomialFunctions (Set.Icc 0 1) x P

end Rhone.Diffusion

clear_aux_proof_cache
set_main_module Rhone.Coalescent.Kingman

namespace Rhone.Coalescent

open Finset

def coalRate (k : ℕ) : ℚ := k * (k - 1) / 2

end Rhone.Coalescent

clear_aux_proof_cache
set_main_module Rhone.Coalescent.KingmanChain

namespace Rhone.Coalescent

open Finset

noncomputable def blockQ (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun k j =>
  (coalRate k : ℝ) * ((if (j : ℕ) + 1 = k then 1 else 0) - (if j = k then 1 else 0))

end Rhone.Coalescent

clear_aux_proof_cache
set_main_module Palomar.WrightFisherDuality.Challenge

namespace Rhone.Palomar.WrightFisherDuality

open MeasureTheory Rhone.Diffusion Rhone.Coalescent
open scoped NNReal

theorem existsUnique_wfLaw_moment_duality {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∃! P : Measure C(ℝ≥0, ℝ), IsWrightFisherDiffusionLaw x P ∧
      ∀ (n : ℕ) (k : Fin (n + 1)) (t : ℝ≥0),
        ∫ w, w t ^ (k : ℕ) ∂P =
          ∑ j, NormedSpace.exp ((t : ℝ) • blockQ n) k j * x ^ (j : ℕ) := by
  sorry

theorem wfLaw_unique {x : ℝ} {P Q : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherDiffusionLaw x P) (hQ : IsWrightFisherDiffusionLaw x Q) : P = Q := by
  sorry

theorem wfLaw_moment_duality_markov {x : ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherDiffusionLaw x P) (S : Finset ℝ≥0) (e : ℝ≥0 → ℕ) {s t : ℝ≥0}
    (hS : ∀ r ∈ S, r ≤ s) (hst : s ≤ t) (n m : ℕ) (hm : m < n + 1) :
    ∫ w, w t ^ m * ∏ r ∈ S, w r ^ e r ∂P =
      ∑ j : Fin (n + 1), NormedSpace.exp (((t : ℝ) - s) • blockQ n) ⟨m, hm⟩ j *
        ∫ w, w s ^ (j : ℕ) * ∏ r ∈ S, w r ^ e r ∂P := by
  sorry

end Rhone.Palomar.WrightFisherDuality
