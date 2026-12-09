/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.MvPolynomial.Coeff
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.NumberTheory.FrobeniusNumber
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Order.Compact

/-!
# Age-structured diploid effective size: Felsenstein's formula as a limit, periodic obstruction
-/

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

def expect (f : S → ℝ) : S → ℝ := C.P *ᵥ f

def expectN (n : ℕ) (f : S → ℝ) : S → ℝ := C.stepN n *ᵥ f

end FinChain

end Rhone.MarkovChain

clear_aux_proof_cache
set_main_module Rhone.MarkovChain.EffectiveSize

namespace Rhone.MarkovChain.EffectiveSize

open Finset

/-- Source: felsenstein1971, pp. 584–585. -/
noncomputable def coalescenceEffective (c : ℝ) : ℝ := 1 / (2 * c)

/-- Source: felsenstein1971, pp. 584–585. -/
noncomputable def inbreedingEffective (F0 F1 : ℝ) : ℝ :=
  coalescenceEffective ((F1 - F0) / (1 - F0))

/-- Source: ewens1982, eq. (5). -/
noncomputable def eigenvalueEffective (lam : ℝ) : ℝ := coalescenceEffective (1 - lam)

end Rhone.MarkovChain.EffectiveSize

clear_aux_proof_cache
set_main_module Rhone.MarkovChain.HouseOfCards.EffectiveSpectrum

namespace Rhone.MarkovChain.EffectiveSpectrum

open Finset Matrix Rhone.MarkovChain Rhone.MarkovChain.EffectiveSize
open scoped Matrix.Norms.Operator

def IsPerronRoot {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ) (lam : ℝ) : Prop :=
  (∃ v : ι → ℝ, (∀ i, 0 < v i) ∧ K *ᵥ v = lam • v) ∧
    ∀ μ ∈ spectrum ℂ (K.map (algebraMap ℝ ℂ)), ‖μ‖ ≤ lam

end Rhone.MarkovChain.EffectiveSpectrum

clear_aux_proof_cache
set_main_module Rhone.MarkovChain.AgeStructure.DiploidAgePhases

namespace Rhone.MarkovChain.DiploidAgePhases

open Finset Matrix

abbrev Age (L : ℕ) := Fin (L+1)
abbrev Phase (L : ℕ) := Age L × Age L

def ageRow {L : ℕ} (p : Age L → ℝ) (i j : Age L) : ℝ :=
  if i = 0 then p j else if j.val + 1 = i.val then 1 else 0

def liveStep {L : ℕ} (p : Age L → ℝ) (x y : Phase L) : ℝ :=
  ageRow p x.1 y.1 * ageRow p x.2 y.2

def collisionEligible {L : ℕ} (x y : Phase L) : Prop :=
  y.1 = y.2 ∧ (x.1 = 0 ∨ x.2 = 0)

instance {L : ℕ} (x y : Phase L) : Decidable (collisionEligible x y) :=
  inferInstanceAs (Decidable (y.1 = y.2 ∧ (x.1 = 0 ∨ x.2 = 0)))

def eligibleStep {L : ℕ} (p : Age L → ℝ) (x y : Phase L) : ℝ :=
  if collisionEligible x y then liveStep p x y else 0

def killedStep {L : ℕ} (p q : Age L → ℝ) (x y : Phase L) : ℝ :=
  liveStep p x y - q y.1 * eligibleStep p x y

def deathProb {L : ℕ} (p q : Age L → ℝ) (x : Phase L) : ℝ :=
  ∑ y, q y.1 * eligibleStep p x y

noncomputable def diploidCollision {L : ℕ} (N : Age L → ℕ) (j : Age L) : ℝ :=
  1 / (2 * (N j : ℝ))

def generationLength {L : ℕ} (p : Age L → ℝ) : ℝ :=
  ∑ i, p i * ((i.val : ℝ) + 1)

def AgeStationary {L : ℕ} (p u : Age L → ℝ) : Prop :=
  ∀ j, ∑ i, u i * ageRow p i j = u j

def survivorMass {L : ℕ} (p u : Age L → ℝ) (j : Age L) : ℝ :=
  ∑ i, if i = 0 then 0 else u i * ageRow p i j

end Rhone.MarkovChain.DiploidAgePhases

clear_aux_proof_cache
set_main_module Rhone.MarkovChain.AgeStructure.DiploidAgeRenewalPhases

namespace Rhone.MarkovChain.DiploidAgePhases

open Finset Matrix

def reproductiveLengths {L : ℕ} (p : Age L → ℝ) : Set ℕ :=
  {n | ∃ i : Age L, 0 < p i ∧ n = i.val+1}

def unalignedIndicator {L : ℕ} (d : ℕ) : Option (Phase L) → ℝ
  | none => 0
  | some x => if Nat.ModEq d x.1.val x.2.val then 0 else 1

def pairAlive {L : ℕ} : Option (Phase L) → ℝ
  | none => 0
  | some _ => 1

end Rhone.MarkovChain.DiploidAgePhases

clear_aux_proof_cache
set_main_module Rhone.MarkovChain.AgeStructure.DiploidLifeTableInbreeding

namespace Rhone.MarkovChain.DiploidAgePhases

open Finset

variable {L : ℕ} (p : Age L → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (N : Age L → ℕ) (hN : ∀ i, 0 < N i) (hSurvival : Antitone N)

def founderIdentity (f : Phase L → ℝ) : Option (Phase L) → ℝ
  | none => 1
  | some x => f x

end Rhone.MarkovChain.DiploidAgePhases

clear_aux_proof_cache
set_main_module Rhone.MarkovChain.AgeStructure.DiploidAgeEffectiveLimit

noncomputable section

namespace Rhone.MarkovChain.DiploidAgePhases
open Finset Filter Matrix
open scoped Topology

def tailMass {L : ℕ} (p : Age L → ℝ) (j : Age L) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Age L => j.val ≤ i.val), p i

end Rhone.MarkovChain.DiploidAgePhases

end

clear_aux_proof_cache
set_main_module Rhone.MarkovChain.AgeStructure.DiploidLifeTableInbreedingEffective

namespace Rhone.MarkovChain.DiploidAgePhases

open Finset Filter Matrix
open scoped Topology

/-- Left-Perron phase-weighted scalar inbreeding observable across diploid age pairs. -/
def weightedIdentity {L : ℕ} (v F : Phase L → ℝ) : ℝ :=
  ∑ x, v x * F x

/-- Relative survivorship `l_j = c_j / c_0` of cohort age `j` in a constant life table. -/
noncomputable def survivorship {L : ℕ} (c : Age L → ℕ) (j : Age L) : ℝ :=
  (c j : ℝ) / (c 0 : ℝ)

/-- Integer cohort census schedule `N_j(n) = (n + 1) * c_j`. -/
def scaledCohort {L : ℕ} (c : Age L → ℕ) (n : ℕ) (j : Age L) : ℕ :=
  (n + 1) * c j

/-- Felsenstein's (1971) Eq. (10) ratio `N_e / N_0` in terms of generation length `T`,
survivorship `l_j`, and reproductive tail mass `v_j = tailMass p j`. -/
noncomputable def felsensteinRatio {L : ℕ} (p : Age L → ℝ) (c : Age L → ℕ) : ℝ :=
  generationLength p /
    (1 + ∑ j : Fin L,
      (1 / survivorship c j.succ - 1 / survivorship c j.castSucc) * (tailMass p j.succ) ^ 2)

end Rhone.MarkovChain.DiploidAgePhases

clear_aux_proof_cache
set_main_module Palomar.DiploidAgeEffectiveSize.Challenge

namespace Rhone.MarkovChain.DiploidAgePhases

open Finset Filter Matrix
open scoped Topology

theorem age_stationary_tail_normalized {L : ℕ} (p u : Age L → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ j, p j = 1) (hu1 : ∑ j,u j=1)
    (hu : AgeStationary p u) (j : Age L) :
    u j = tailMass p j / generationLength p := by
  sorry

theorem felsenstein_coefficient {L : ℕ} (p u κ : Age L → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (hu1 : ∑ i,u i=1)
    (hu : AgeStationary p u) :
    generationLength p * (∑ j, κ j*((u j)^2-(survivorMass p u j)^2)) =
      (κ 0+∑ j : Fin L, (κ j.succ-κ j.castSucc)*(tailMass p j.succ)^2)/generationLength p := by
  sorry

theorem generation_effective_limit_of_gcd_one {L : ℕ} (p κ : Age L → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (hκ : ∀ i, 0 < κ i)
    (hLast : 0 < p (Fin.last L)) (hg : Nat.setGcd (reproductiveLengths p) = 1)
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0)) (heps : ∀ n, 0 < ε n)
    (hscale : ∀ n j, ε n * κ j < 1) :
    ∃ u : Age L → ℝ, ∃ r : ℕ → ℝ, (∀ i, 0 ≤ u i) ∧ (∑ i, u i = 1) ∧ AgeStationary p u ∧
      (∀ n, r n ∈ Set.Ioo 0 1 ∧ EffectiveSpectrum.IsPerronRoot
        (killedStep p (fun j => ε n*κ j)) (r n)) ∧
      Tendsto (fun n => 2*ε n*EffectiveSize.eigenvalueEffective ((r n)^(generationLength p)))
        atTop (𝓝 ((generationLength p * ∑ j, κ j*((u j)^2-(survivorMass p u j)^2))⁻¹)) := by
  sorry

theorem weightedIdentity_inbreedingEffective {L : ℕ} (p q : Age L → ℝ) (hs : ∑ i, p i = 1)
    (v F0 F1 : Phase L → ℝ) (r : ℝ)
    (hv1 : ∑ x, v x = 1)
    (heig : ∀ y, ∑ x, v x * killedStep p q x y = r * v y)
    (hstep : ∀ x, F1 x = deathProb p q x + ∑ y, killedStep p q x y * F0 y)
    (hF0 : weightedIdentity v F0 ≠ 1) (hr : r ≠ 1) :
    EffectiveSize.inbreedingEffective (weightedIdentity v F0) (weightedIdentity v F1) =
      EffectiveSize.eigenvalueEffective r := by
  sorry

/-- Source: felsenstein1971, pp. 582–586, 595–596, eq. (10). -/
theorem felsenstein_generation_inbreeding_effective_limit {L : ℕ} (p : Age L → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hLast : 0 < p (Fin.last L)) (hg : Nat.setGcd (reproductiveLengths p) = 1)
    (c : Age L → ℕ) (hc : ∀ j, 0 < c j) :
    ∃ u : Age L → ℝ, ∃ r : ℕ → ℝ,
      (∀ i, 0 ≤ u i) ∧ (∑ i, u i = 1) ∧ AgeStationary p u ∧
      (∀ n, r n ∈ Set.Ioo 0 1 ∧ EffectiveSpectrum.IsPerronRoot
        (killedStep p (diploidCollision (scaledCohort c n))) (r n)) ∧
      Tendsto
        (fun n => EffectiveSize.inbreedingEffective 0 (1 - (r n) ^ (generationLength p)) /
          ((scaledCohort c n 0 : ℕ) : ℝ))
        atTop (𝓝 (felsensteinRatio p c)) := by
  sorry

end Rhone.MarkovChain.DiploidAgePhases

clear_aux_proof_cache
set_main_module Palomar.DiploidAgeEffectiveSize.Solution

namespace Rhone.Palomar.DiploidAgeEffectiveSize

open Finset Matrix Rhone.MarkovChain Rhone.MarkovChain.DiploidAgePhases

def pairRow {L : ℕ} (p q : Age L → ℝ) :
    Matrix (Option (Phase L)) (Option (Phase L)) ℝ
  | none, none => 1
  | none, some _ => 0
  | some x, none => deathProb p q x
  | some x, some y => killedStep p q x y

clear_aux_proof_cache
set_main_module Palomar.DiploidAgeEffectiveSize.Challenge

/-- Source: felsenstein1971, pp. 582–585, 595–596. -/
theorem diploid_annual_identity {L : ℕ} (p : Age L → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (N : Age L → ℕ) (hN : ∀ i, 0 < N i) (hSurvival : Antitone N)
    (C : FinChain (Option (Phase L))) (hC : C.P = pairRow p (diploidCollision N))
    (f : Phase L → ℝ) (x : Phase L) :
    C.expect (founderIdentity f) (some x) =
      deathProb p (diploidCollision N) x +
        ∑ y, killedStep p (diploidCollision N) x y * f y := by
  sorry

/-- Source: felsenstein1971, pp. 582–586, 595–596. -/
theorem periodic_phase_obstruction {L d : ℕ} (p : Age L → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) (N : Age L → ℕ) (hN : ∀ i, 0 < N i) (hSurvival : Antitone N)
    (C : FinChain (Option (Phase L))) (hC : C.P = pairRow p (diploidCollision N))
    (hd : ∀ n ∈ reproductiveLengths p, d ∣ n) (t : ℕ) (x : Phase L)
    (hx : ¬ Nat.ModEq d x.1.val x.2.val) :
    C.expectN t pairAlive (some x) = 1 := by
  sorry

end Rhone.Palomar.DiploidAgeEffectiveSize
