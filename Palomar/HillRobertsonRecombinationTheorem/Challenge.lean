/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib

/-! # Hill–Robertson Interference and Recombination Diffusion Theory -/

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
set_main_module Rhone.MarkovChain.FinChain

namespace Rhone.MarkovChain

open Finset Matrix

structure FinChain (S : Type*) [Fintype S] where
  P : Matrix S S ℝ
  nonneg : ∀ x y, 0 ≤ P x y
  row_sum : ∀ x, ∑ y, P x y = 1

namespace FinChain

variable {S : Type*} [Fintype S] [DecidableEq S] (C : FinChain S)

def stepN (n : ℕ) : Matrix S S ℝ := C.P ^ n

end FinChain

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

clear_aux_proof_cache
set_main_module Rhone.MarkovChain.ClosedSet

namespace Rhone.MarkovChain.FinChain

open Finset Filter Topology

variable {S : Type*} [Fintype S] [DecidableEq S] (C : FinChain S)

noncomputable def enterProb (A : Finset S) (x : S) : ℝ := ⨆ n, ∑ a ∈ A, C.stepN n x a

end Rhone.MarkovChain.FinChain

clear_aux_proof_cache
set_main_module Rhone.MarkovChain.WrightFisher

namespace Rhone.MarkovChain

open Finset

def binomRow (n : ℕ) (p : ℝ) (j : ℕ) : ℝ := (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j)

end Rhone.MarkovChain

clear_aux_proof_cache
set_main_module Rhone.MarkovChain.WrightFisher.Information

namespace Rhone.MarkovChain

open Finset

noncomputable def wfSelectionNormalizer (s x : ℝ) : ℝ := 1 - x + Real.exp s * x

noncomputable def wfSelectedFrequency (s x : ℝ) : ℝ :=
  Real.exp s * x / wfSelectionNormalizer s x

noncomputable def wfSelectedRow (N : ℕ) (s : ℝ) (i j : Fin (N + 1)) : ℝ :=
  binomRow N (wfSelectedFrequency s ((i : ℝ) / N)) j

end Rhone.MarkovChain

clear_aux_proof_cache
set_main_module Rhone.MarkovChain.LinkedSelection.HillRobertsonDiploid

namespace Rhone.MarkovChain

open MeasureTheory

abbrev EqualEffectCount (M : ℕ) := Σ k : Fin (M + 1), Fin (k.val + 1)

instance instMeasurableSpaceEqualEffectCount (M : ℕ) : MeasurableSpace (EqualEffectCount M) := ⊤

instance instDiscreteMeasurableSpaceEqualEffectCount (M : ℕ) :
    DiscreteMeasurableSpace (EqualEffectCount M) := ⟨fun _ => trivial⟩

noncomputable def equalEffectRatio {M : ℕ} (i : EqualEffectCount M) : ℝ :=
  (i.2.val : ℝ) / i.1.val

def equalEffectAllFocal (M : ℕ) : EqualEffectCount M := ⟨Fin.last M, Fin.last M⟩

end Rhone.MarkovChain

clear_aux_proof_cache
set_main_module Rhone.Dynamics.DiploidSelection

namespace Rhone.Dynamics

variable {F : Type*} [Field F]

def meanFit (w11 w12 w22 p : F) : F :=
  p ^ 2 * w11 + 2 * p * (1 - p) * w12 + (1 - p) ^ 2 * w22

def selStep (w11 w12 w22 p : F) : F :=
  (p ^ 2 * w11 + p * (1 - p) * w12) / meanFit w11 w12 w22 p

end Rhone.Dynamics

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

end Rhone.Diffusion

clear_aux_proof_cache
set_main_module Rhone.Diffusion.WrightFisher.Selection.Mutation

namespace Rhone.Diffusion

open MeasureTheory
open scoped NNReal

noncomputable def wfSelectionMutationGenerator (s theta1 theta2 : ℝ)
    (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  wfGenerator f x +
    (s * x * (1 - x) + (theta1 * (1 - x) - theta2 * x) / 2) * deriv f x

def IsWrightFisherSelectionMutationDiffusionLaw (s theta1 theta2 x : ℝ)
    (P : Measure C(ℝ≥0, ℝ)) : Prop :=
  IsMartingaleSolution (wfSelectionMutationGenerator s theta1 theta2)
    polynomialFunctions (Set.Icc 0 1) x P

end Rhone.Diffusion

clear_aux_proof_cache
set_main_module Rhone.Diffusion.KimuraBoundaryProblem

namespace Rhone.Diffusion

open MarkovChain Set Filter Topology

noncomputable def kimuraFixation (σ x : ℝ) : ℝ :=
  (1 - Real.exp (-(2 * σ * x))) / (1 - Real.exp (-(2 * σ)))

noncomputable def kimuraFixationFn (σ x : ℝ) : ℝ := if σ = 0 then x else kimuraFixation σ x

end Rhone.Diffusion

clear_aux_proof_cache
set_main_module Rhone.Diffusion.TwoLocus.HillRobertson

namespace Rhone.Diffusion

open Set

noncomputable def hillRobertsonGenerator (σ : ℝ) (f : ℝ → ℝ → ℝ) (p q : ℝ) : ℝ :=
  p * (1 - p) / 2 * deriv (fun x => deriv (fun y => f y q) x) p +
    p * (1 - q) * deriv (fun x => deriv (f x) q) p +
    q * (1 - q) / 2 * deriv (deriv (f p)) q +
    σ * p * (1 - q) * deriv (fun x => f x q) p +
    σ * q * (1 - q) * deriv (f p) q

noncomputable def hillRobertsonFixation (σ p q : ℝ) : ℝ :=
  if q = 0 then 0 else p / q * kimuraFixationFn σ q

end Rhone.Diffusion

clear_aux_proof_cache
set_main_module Rhone.Diffusion.TwoLocus.HillRobertsonFixationPath

namespace Rhone.Diffusion

open MeasureTheory Filter Topology Set
open scoped NNReal BoundedContinuousFunction

structure IsHillRobertsonDiffusionLaw (σ p q : ℝ) (P : Measure C(ℝ≥0, ℝ × ℝ)) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure P
  start : ∀ᵐ w ∂P, w 0 = (p, q)
  mem : ∀ᵐ w ∂P, ∀ t, 0 ≤ (w t).1 ∧ (w t).1 ≤ (w t).2 ∧ (w t).2 ≤ 1
  martingale : ∀ f : ℝ → ℝ → ℝ, ContDiff ℝ 2 (fun z : ℝ × ℝ => f z.1 z.2) →
    ∀ s t : ℝ≥0, s ≤ t → ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s) →
      ∀ h : (Fin k → ℝ × ℝ) →ᵇ ℝ,
        (∫ w, (f (w t).1 (w t).2 - f (w s).1 (w s).2 -
          (∫ u in (s : ℝ)..(t : ℝ), hillRobertsonGenerator σ f (w u.toNNReal).1 (w u.toNNReal).2)) *
            h (fun j => w (r j)) ∂P) = 0

end Rhone.Diffusion

clear_aux_proof_cache
set_main_module Palomar.HillRobertsonRecombinationTheorem.Challenge

namespace Rhone.Diffusion

open MeasureTheory Filter Topology Set
open scoped NNReal BoundedContinuousFunction

/-- Smooth `C²` harmonic extension of `hillRobertsonFixation σ` on `0 ≤ p ≤ q ≤ 1`.
Source: durrett2008, §8.3, Theorem 8.15. -/
theorem exists_hillRobertsonFixation_contDiff_harmonic (σ : ℝ) :
    ∃ f : ℝ → ℝ → ℝ, ContDiff ℝ 2 (fun z : ℝ × ℝ => f z.1 z.2) ∧
      (∀ p q : ℝ, q = 0 → p = 0 → f p q = hillRobertsonFixation σ p q) ∧
      (∀ p q : ℝ, q ≠ 0 → f p q = hillRobertsonFixation σ p q) ∧
      ∀ p q : ℝ, 0 ≤ p → p ≤ q → q ≤ 1 → hillRobertsonGenerator σ f p q = 0 := by
  sorry

/-- Strict complete-linkage Hill–Robertson interference below Kimura's isolated fixation formula.
Source: durrett2008, §8.3, Theorem 8.15 and p. 337. Background: hill_robertson1966; kimura1962. -/
theorem hillRobertsonFixation_lt_isolated {σ p q : ℝ}
    (hσ : 0 < σ) (hp : 0 < p) (hpq : p < q) :
    hillRobertsonFixation σ p q < kimuraFixationFn σ p := by
  sorry

/-- Almost-sure finite-time hitting of the focal boundary `{0, 1}` in the complete-linkage
Hill–Robertson diffusion. Source: durrett2008, §8.3, Theorem 8.14. -/
theorem IsHillRobertsonDiffusionLaw.boundary_hit_ae
    {σ p q : ℝ} (hσ : 0 ≤ σ) {P : Measure C(ℝ≥0, ℝ × ℝ)}
    (hP : IsHillRobertsonDiffusionLaw σ p q P) :
    ∀ᵐ w ∂P, ∃ t, (w t).1 = 0 ∨ (w t).1 = 1 := by
  sorry

/-- Almost-sure focal boundary absorption at `{0, 1}` in the complete-linkage Hill–Robertson
diffusion. Source: durrett2008, §8.3, Theorem 8.14. -/
theorem IsHillRobertsonDiffusionLaw.boundary_absorbing_ae
    {σ p q : ℝ} {P : Measure C(ℝ≥0, ℝ × ℝ)} (hP : IsHillRobertsonDiffusionLaw σ p q P) :
    ∀ᵐ w ∂P, ∀ s t, s ≤ t → ((w s).1 = 0 ∨ (w s).1 = 1) → (w t).1 = (w s).1 := by
  sorry

/-- Exact path-measure fixation probability of the equal-effect complete-linkage Hill–Robertson
diffusion. Source: durrett2008, §8.3, Theorems 8.14–8.15. -/
theorem IsHillRobertsonDiffusionLaw.first_one_before_zero_probability
    {σ p q : ℝ} (hσ : 0 ≤ σ) {P : Measure C(ℝ≥0, ℝ × ℝ)}
    (hP : IsHillRobertsonDiffusionLaw σ p q P) :
    P {w | ∃ t : ℝ≥0, (w t).1 = 1 ∧ ∀ s : ℝ≥0, s ≤ t → (w s).1 ≠ 0} =
      ENNReal.ofReal (hillRobertsonFixation σ p q) := by
  sorry

/-- Path-measure strict Hill–Robertson interference comparing a complete-linkage diffusion law
strictly below an isolated Wright–Fisher selection diffusion law.
Source: durrett2008, §8.3, Theorem 8.15 and p. 337. Background: hill_robertson1966. -/
theorem IsHillRobertsonDiffusionLaw.first_one_before_zero_lt_isolated
    {σ p q : ℝ} (hσ : 0 < σ) (hp : 0 < p) (hpq : p < q)
    {P : Measure C(ℝ≥0, ℝ × ℝ)} {Q : Measure C(ℝ≥0, ℝ)}
    (hP : IsHillRobertsonDiffusionLaw σ p q P)
    (hQ : IsWrightFisherSelectionMutationDiffusionLaw σ 0 0 p Q) :
    P {w | ∃ t : ℝ≥0, (w t).1 = 1 ∧ ∀ s : ℝ≥0, s ≤ t → (w s).1 ≠ 0} <
      Q {w | ∃ t : ℝ≥0, w t = 1 ∧ ∀ s : ℝ≥0, s ≤ t → w s ≠ 0} := by
  sorry

end Rhone.Diffusion

namespace Rhone.Palomar.HillRobertsonRecombinationTheorem

open MeasureTheory
open scoped NNReal

/-! ### Finite complete-linkage haploid and diploid interference characterizations -/

/-- Exact finite haploid complete-linkage Hill–Robertson factorization and strict interference
characterization: for every haploid census `N ≥ 1` and selection `s ≥ 0`, focal fixation in the
equal-effect labelled chain factorizes as `C.enterProb {Fin.last N} i.1 * equalEffectRatio i`,
never exceeds isolated focal fixation, and is strictly smaller if and only if both competing
beneficial haplotypes and selection are strictly positive (`0 < i.2.val ∧ i.2.val < i.1.val ∧ 0 < s`).
Method: durrett2008, §8.3, Theorem 8.15, pp. 334–337. Background: hill_robertson1966. -/
theorem haploid_completeLinkage_interference_iff {N : ℕ} (hN : 0 < N) {s : ℝ} (hs : 0 ≤ s) :
    ∃ (C : Rhone.MarkovChain.FinChain (Fin (N + 1)))
      (K : Rhone.MarkovChain.FinChain (Rhone.MarkovChain.EqualEffectCount N)),
      (∀ a b, C.P a b = Rhone.MarkovChain.wfSelectedRow N s a b) ∧
      (∀ a b, K.P a b = C.P a.1 b.1 *
        Rhone.MarkovChain.binomRow b.1.val (Rhone.MarkovChain.equalEffectRatio a) b.2.val) ∧
      (∀ i : Rhone.MarkovChain.EqualEffectCount N,
        (K.pathLaw i).real {ω | ∃ t, ω t = Rhone.MarkovChain.equalEffectAllFocal N} =
          C.enterProb {Fin.last N} i.1 * Rhone.MarkovChain.equalEffectRatio i) ∧
      (∀ (i : Rhone.MarkovChain.EqualEffectCount N) (f : Fin (N + 1)), f.val = i.2.val →
        (K.pathLaw i).real {ω | ∃ t, ω t = Rhone.MarkovChain.equalEffectAllFocal N} ≤
          C.enterProb {Fin.last N} f ∧
        ((K.pathLaw i).real {ω | ∃ t, ω t = Rhone.MarkovChain.equalEffectAllFocal N} <
            C.enterProb {Fin.last N} f ↔
          0 < i.2.val ∧ i.2.val < i.1.val ∧ 0 < s)) := by
  sorry

/-- Exact finite additive diploid complete-linkage Hill–Robertson factorization and strict
interference characterization: for every diploid census `N ≥ 1` and additive selection `s ≥ 0`
(genotype viabilities `1 + 2s, 1 + s, 1`), focal fixation in the equal-effect labelled chain
factorizes as `C.enterProb {Fin.last (2 * N)} i.1 * equalEffectRatio i`, never exceeds isolated
focal fixation, and is strictly smaller if and only if `0 < i.2.val ∧ i.2.val < i.1.val ∧ 0 < s`.
Method: durrett2008, §8.3, Theorem 8.15, pp. 334–337.
Background: hill_robertson1966. -/
theorem diploid_completeLinkage_interference_iff {N : ℕ} (hN : 0 < N) {s : ℝ} (hs : 0 ≤ s) :
    ∃ (C : Rhone.MarkovChain.FinChain (Fin (2 * N + 1)))
      (K : Rhone.MarkovChain.FinChain (Rhone.MarkovChain.EqualEffectCount (2 * N))),
      (∀ a b, C.P a b = Rhone.MarkovChain.binomRow (2 * N)
        (Rhone.Dynamics.selStep (1 + 2 * s) (1 + s) 1 ((a : ℝ) / (2 * N : ℕ))) b) ∧
      (∀ a b, K.P a b = C.P a.1 b.1 *
        Rhone.MarkovChain.binomRow b.1.val (Rhone.MarkovChain.equalEffectRatio a) b.2.val) ∧
      (∀ i : Rhone.MarkovChain.EqualEffectCount (2 * N),
        (K.pathLaw i).real {ω | ∃ t, ω t = Rhone.MarkovChain.equalEffectAllFocal (2 * N)} =
          C.enterProb {Fin.last (2 * N)} i.1 * Rhone.MarkovChain.equalEffectRatio i) ∧
      (∀ (i : Rhone.MarkovChain.EqualEffectCount (2 * N)) (f : Fin (2 * N + 1)),
        f.val = i.2.val →
        (K.pathLaw i).real {ω | ∃ t, ω t = Rhone.MarkovChain.equalEffectAllFocal (2 * N)} ≤
          C.enterProb {Fin.last (2 * N)} f ∧
        ((K.pathLaw i).real {ω | ∃ t, ω t = Rhone.MarkovChain.equalEffectAllFocal (2 * N)} <
            C.enterProb {Fin.last (2 * N)} f ↔
          0 < i.2.val ∧ i.2.val < i.1.val ∧ 0 < s)) := by
  sorry

/-! ### Diploid weak-selection scaling: quantitative `O(1/N)` comparison with the diffusion -/

/-- Quantitative `4 σ² / (2N)` error bound between finite additive diploid focal fixation under
`s = σ / (2N)` (`σ / (2N) ≤ 1/8`) and any complete-linkage Hill–Robertson diffusion law started at
the same grid frequencies `(i.2 / (2N), i.1 / (2N))`.
Model: durrett2008, §8.3, Theorems 8.14–8.15, eq. (8.12), pp. 334–336. -/
theorem diploid_diffusion_focal_error {N : ℕ} (hN : 0 < N) {σ : ℝ} (hσ : 0 < σ)
    (hσ8 : σ / (2 * N : ℕ) ≤ 1 / 8) (i : Rhone.MarkovChain.EqualEffectCount (2 * N))
    {P : Measure C(ℝ≥0, ℝ × ℝ)}
    (hP : Rhone.Diffusion.IsHillRobertsonDiffusionLaw σ
      ((i.2.val : ℝ) / (2 * N : ℕ)) ((i.1 : ℝ) / (2 * N : ℕ)) P) :
    ∃ (C : Rhone.MarkovChain.FinChain (Fin (2 * N + 1)))
      (K : Rhone.MarkovChain.FinChain (Rhone.MarkovChain.EqualEffectCount (2 * N))),
      (∀ a b, C.P a b = Rhone.MarkovChain.binomRow (2 * N)
        (Rhone.Dynamics.selStep (1 + 2 * (σ / (2 * N : ℕ))) (1 + σ / (2 * N : ℕ)) 1
          ((a : ℝ) / (2 * N : ℕ))) b) ∧
      (∀ a b, K.P a b = C.P a.1 b.1 *
        Rhone.MarkovChain.binomRow b.1.val (Rhone.MarkovChain.equalEffectRatio a) b.2.val) ∧
      |(K.pathLaw i).real {w | ∃ n, w n = Rhone.MarkovChain.equalEffectAllFocal (2 * N)} -
        P.real {w | ∃ t : ℝ≥0, (w t).1 = 1 ∧ ∀ u : ℝ≥0, u ≤ t → (w u).1 ≠ 0}| ≤
          4 * σ ^ 2 / (2 * N : ℕ) := by
  sorry

end Rhone.Palomar.HillRobertsonRecombinationTheorem
