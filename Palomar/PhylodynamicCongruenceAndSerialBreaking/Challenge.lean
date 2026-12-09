/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.NumberTheory.Harmonic.Int
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Stadler birth–death–sampling ODE, Louca–Pennell congruence, FBD identifiability breaking, and D-optimal ancient DNA allocation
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

open Filter Finset
open scoped BigOperators Topology

clear_aux_proof_cache
set_main_module Rhone.Statistics.Phylogenetics.Phylodynamics

namespace Rhone.Statistics.Phylogenetics.Phylodynamics

section StadlerBirthDeathSampling

noncomputable def bdsC1 (lam mu psi : ℝ) : ℝ :=
  Real.sqrt ((lam - mu - psi) ^ 2 + 4 * lam * psi)

noncomputable def bdsRootMinus (lam mu psi : ℝ) : ℝ :=
  ((lam + mu + psi) - bdsC1 lam mu psi) / (2 * lam)

noncomputable def bdsRootPlus (lam mu psi : ℝ) : ℝ :=
  ((lam + mu + psi) + bdsC1 lam mu psi) / (2 * lam)

def bdsRiccatiRHS (lam mu psi p : ℝ) : ℝ :=
  mu - (lam + mu + psi) * p + lam * p ^ 2

noncomputable def stadlerP0 (lam mu psi rho t : ℝ) : ℝ :=
  let rM := bdsRootMinus lam mu psi
  let rP := bdsRootPlus lam mu psi
  let c1 := bdsC1 lam mu psi
  let A := (1 - rho) - rM
  let B := rP - (1 - rho)
  (rM * B + rP * A * Real.exp (-c1 * t)) / (B + A * Real.exp (-c1 * t))

noncomputable def stadlerQ (lam mu psi rho t : ℝ) : ℝ :=
  let rM := bdsRootMinus lam mu psi
  let rP := bdsRootPlus lam mu psi
  let c1 := bdsC1 lam mu psi
  let A := (1 - rho) - rM
  let B := rP - (1 - rho)
  ((rP - rM) / (B + A * Real.exp (-c1 * t))) ^ 2 * Real.exp (-c1 * t)

end StadlerBirthDeathSampling

section LoucaPennellCongruence

def pulledSpeciation (lam E : ℝ → ℝ) (t : ℝ) : ℝ :=
  lam t * E t

noncomputable def pulledDiversification (lam lam' mu : ℝ → ℝ) (t : ℝ) : ℝ :=
  lam t - mu t + (1 / lam t) * lam' t

noncomputable def congruentMu (lam0 lam0' mu0 lam1 lam1' : ℝ → ℝ) (t : ℝ) : ℝ :=
  lam1 t - pulledDiversification lam0 lam0' mu0 t + (1 / lam1 t) * lam1' t

noncomputable def congruentE (lam0 lam1 E0 : ℝ → ℝ) (t : ℝ) : ℝ :=
  (lam0 t / lam1 t) * E0 t

noncomputable def congruentQ (lam0 lam1 q0 : ℝ → ℝ) (t : ℝ) : ℝ :=
  (lam0 t / lam1 t) * q0 t

noncomputable def extantBranchFactor (rho : ℝ) (E q : ℝ → ℝ) (t : ℝ) : ℝ :=
  rho * q t / E t

noncomputable def extantCrownTimetreeLik {m : ℕ} (rho : ℝ) (lam E q : ℝ → ℝ)
    (tRoot : ℝ) (nodes : Fin m → ℝ) : ℝ :=
  (extantBranchFactor rho E q tRoot) ^ 2 *
    ∏ i : Fin m, pulledSpeciation lam E (nodes i) * extantBranchFactor rho E q (nodes i)

noncomputable def extantStemTimetreeLik {m : ℕ} (rho : ℝ) (lam E q : ℝ → ℝ)
    (tStem : ℝ) (nodes : Fin m → ℝ) : ℝ :=
  extantBranchFactor rho E q tStem *
    ∏ i : Fin m, pulledSpeciation lam E (nodes i) * extantBranchFactor rho E q (nodes i)

end LoucaPennellCongruence

end Rhone.Statistics.Phylogenetics.Phylodynamics

clear_aux_proof_cache
set_main_module Rhone.Statistics.Identifiability.SamplingDesign

namespace Rhone.Statistics.Identifiability.SamplingDesign

section FbdIdentifiabilityBreaking

open Rhone.Statistics.Phylogenetics.Phylodynamics

def fbdSampledAncestorRate (psi E : ℝ → ℝ) (t : ℝ) : ℝ :=
  psi t * E t

def fbdSerialTipRate (psi E : ℝ → ℝ) (t : ℝ) : ℝ :=
  psi t * (1 - E t)

noncomputable def fbdRecoverE (psi rSA : ℝ → ℝ) (t : ℝ) : ℝ :=
  rSA t / psi t

noncomputable def fbdRecoverLambda (psi lp rSA : ℝ → ℝ) (t : ℝ) : ℝ :=
  psi t * lp t / rSA t

noncomputable def fbdRecoverMu (psi psi' lp rSA rSA' rTip : ℝ → ℝ) (t : ℝ) : ℝ :=
  (psi t + lp t) * (rTip t / rSA t) - rSA' t / rSA t + psi' t / psi t

end FbdIdentifiabilityBreaking

end Rhone.Statistics.Identifiability.SamplingDesign

clear_aux_proof_cache
set_main_module Palomar.PhylodynamicCongruenceAndSerialBreaking.Challenge

namespace Rhone.Statistics.Phylogenetics.Phylodynamics

section StadlerBirthDeathSampling

/-- Model: stadler2010_bds. -/
theorem bdsRoots_bounds {lam mu psi : ℝ} (hlam : 0 < lam) (hmu : 0 ≤ mu) (hpsi : 0 < psi) :
    0 ≤ bdsRootMinus lam mu psi ∧
      bdsRootMinus lam mu psi < 1 ∧
      1 < bdsRootPlus lam mu psi := by
  sorry

/-- Model: stadler2010_bds. -/
theorem bdsRootMinus_pure_bd {lam mu : ℝ} (hlam : 0 < lam) (_hmu : 0 ≤ mu) :
    bdsRootMinus lam mu 0 = min 1 (mu / lam) := by
  sorry

/-- Model: stadler2010_bds. -/
theorem stadlerP0_mem_Icc {lam mu psi rho t : ℝ} (hlam : 0 < lam) (hmu : 0 ≤ mu)
    (hpsi : 0 < psi) (hrho0 : 0 ≤ rho) (hrho1 : rho ≤ 1) (ht : 0 ≤ t) :
    0 ≤ stadlerP0 lam mu psi rho t ∧ stadlerP0 lam mu psi rho t ≤ 1 := by
  sorry

/-- Source: stadler2010_bds. -/
theorem hasDerivAt_stadlerP0 {lam mu psi rho t : ℝ} (hlam : 0 < lam) (hmu : 0 ≤ mu)
    (hpsi : 0 < psi) (hrho0 : 0 ≤ rho) (hrho1 : rho ≤ 1) (ht : 0 ≤ t) :
    HasDerivAt (stadlerP0 lam mu psi rho)
      (bdsRiccatiRHS lam mu psi (stadlerP0 lam mu psi rho t)) t := by
  sorry

/-- Source: stadler2010_bds. -/
theorem hasDerivAt_stadlerQ {lam mu psi rho t : ℝ} (hlam : 0 < lam) (hmu : 0 ≤ mu)
    (hpsi : 0 < psi) (hrho0 : 0 ≤ rho) (hrho1 : rho ≤ 1) (ht : 0 ≤ t) :
    HasDerivAt (stadlerQ lam mu psi rho)
      (-(lam + mu + psi - 2 * lam * stadlerP0 lam mu psi rho t) *
        stadlerQ lam mu psi rho t) t := by
  sorry

/-- Model: stadler2010_bds. -/
theorem stadlerP0_tendsto_rootMinus {lam mu psi rho : ℝ} (hlam : 0 < lam) (hmu : 0 ≤ mu)
    (hpsi : 0 < psi) (hrho0 : 0 ≤ rho) (_hrho1 : rho ≤ 1) :
    Tendsto (stadlerP0 lam mu psi rho) atTop (nhds (bdsRootMinus lam mu psi)) := by
  sorry

/-- Model: stadler2010_bds. Background: gavryushkina2014_sampled_ancestors, Text S1,
Thm 2. -/
theorem stadler_constant_rate_biological_congruence
    {lam mu psi rho c : ℝ} (hlam : 0 < lam) (hmu : 0 ≤ mu) (hpsi : 0 < psi)
    (hrho0 : 0 ≤ rho) (hrho1 : rho ≤ 1) (hc : 1 ≤ c) :
    let lam' := c * lam
    let psi' := psi / c
    let rho' := rho / c
    let mu' := mu + (c - 1) * lam + (1 - 1 / c) * psi
    (0 < lam' ∧ 0 ≤ mu' ∧ 0 < psi' ∧ 0 ≤ rho' ∧ rho' ≤ 1) ∧
      (∀ t, stadlerQ lam' mu' psi' rho' t = stadlerQ lam mu psi rho t) ∧
      (∀ t, 0 ≤ t →
        lam' * (1 - stadlerP0 lam' mu' psi' rho' t) =
          lam * (1 - stadlerP0 lam mu psi rho t)) := by
  sorry

end StadlerBirthDeathSampling

section LoucaPennellCongruence

/-- Source: louca_pennell2020. -/
theorem hasDerivAt_pulledSpeciation {lam lam' mu E : ℝ → ℝ} {t : ℝ}
    (hlam_ne : lam t ≠ 0)
    (hlam_d : HasDerivAt lam (lam' t) t)
    (hE_d : HasDerivAt E ((lam t - mu t) * E t - lam t * (E t) ^ 2) t) :
    HasDerivAt (pulledSpeciation lam E)
      (pulledDiversification lam lam' mu t * pulledSpeciation lam E t -
        (pulledSpeciation lam E t) ^ 2) t := by
  sorry

/-- Source: louca_pennell2020. -/
theorem hasDerivAt_extantBranchFactor {rho : ℝ} {lam mu E q : ℝ → ℝ} {t : ℝ}
    (hE_ne : E t ≠ 0)
    (hE_d : HasDerivAt E ((lam t - mu t) * E t - lam t * (E t) ^ 2) t)
    (hq_d : HasDerivAt q ((lam t - mu t - 2 * lam t * E t) * q t) t) :
    HasDerivAt (extantBranchFactor rho E q)
      (-pulledSpeciation lam E t * extantBranchFactor rho E q t) t := by
  sorry

/-- Source: louca_pennell2020. -/
theorem louca_pennell_congruence_nonidentifiable
    {rho : ℝ} {lam0 lam0' mu0 E0 q0 lam1 lam1' : ℝ → ℝ}
    (hlam0_pos : ∀ t, 0 < lam0 t)
    (hlam0_d : ∀ t, HasDerivAt lam0 (lam0' t) t)
    (hE0_init : E0 0 = rho)
    (hq0_init : q0 0 = 1)
    (hE0_d : ∀ t, HasDerivAt E0 ((lam0 t - mu0 t) * E0 t - lam0 t * (E0 t) ^ 2) t)
    (hq0_d : ∀ t, HasDerivAt q0 ((lam0 t - mu0 t - 2 * lam0 t * E0 t) * q0 t) t)
    (hlam1_pos : ∀ t, 0 < lam1 t)
    (hlam1_d : ∀ t, HasDerivAt lam1 (lam1' t) t)
    (hlam1_init : lam1 0 = lam0 0) :
    let mu1 := congruentMu lam0 lam0' mu0 lam1 lam1'
    let E1 := congruentE lam0 lam1 E0
    let q1 := congruentQ lam0 lam1 q0
    (∀ t, pulledDiversification lam1 lam1' mu1 t = pulledDiversification lam0 lam0' mu0 t) ∧
      (E1 0 = rho ∧ q1 0 = 1) ∧
      (∀ t, HasDerivAt E1 ((lam1 t - mu1 t) * E1 t - lam1 t * (E1 t) ^ 2) t) ∧
      (∀ t, HasDerivAt q1 ((lam1 t - mu1 t - 2 * lam1 t * E1 t) * q1 t) t) ∧
      (∀ t, pulledSpeciation lam1 E1 t = pulledSpeciation lam0 E0 t) ∧
      (∀ t, extantBranchFactor rho E1 q1 t = extantBranchFactor rho E0 q0 t) ∧
      (∀ {m : ℕ} (tRoot : ℝ) (nodes : Fin m → ℝ),
        extantCrownTimetreeLik rho lam1 E1 q1 tRoot nodes =
          extantCrownTimetreeLik rho lam0 E0 q0 tRoot nodes ∧
        extantStemTimetreeLik rho lam1 E1 q1 tRoot nodes =
          extantStemTimetreeLik rho lam0 E0 q0 tRoot nodes) := by
  sorry

/-- Source: louca_pennell2020. -/
theorem pulledSpeciation_unique_of_eq_pulledDiversification
    {rp Rp lp0 lp1 : ℝ → ℝ}
    (hRp : ∀ t, HasDerivAt Rp (rp t) t)
    (hlp0_pos : ∀ t, 0 < lp0 t)
    (hlp1_pos : ∀ t, 0 < lp1 t)
    (hlp0_d : ∀ t, HasDerivAt lp0 (rp t * lp0 t - (lp0 t) ^ 2) t)
    (hlp1_d : ∀ t, HasDerivAt lp1 (rp t * lp1 t - (lp1 t) ^ 2) t)
    (hinit : lp0 0 = lp1 0) :
    ∀ t, lp1 t = lp0 t := by
  sorry

/-- Model: louca_pennell2020. -/
theorem louca_pennell_yule_vs_accelerating_bd_witness {rho : ℝ}
    (hrho0 : 0 < rho) (hrho1 : rho ≤ 1) :
    let lam0 : ℝ → ℝ := fun _ => 1
    let lam0' : ℝ → ℝ := fun _ => 0
    let mu0 : ℝ → ℝ := fun _ => 0
    let E0 : ℝ → ℝ := fun t => rho / (rho + (1 - rho) * Real.exp (-t))
    let q0 : ℝ → ℝ := fun t => Real.exp (-t) / (rho + (1 - rho) * Real.exp (-t)) ^ 2
    let lam1 : ℝ → ℝ := fun t => 1 + t
    let lam1' : ℝ → ℝ := fun _ => 1
    let mu1 : ℝ → ℝ := fun t => t + 1 / (1 + t)
    let E1 := congruentE lam0 lam1 E0
    let q1 := congruentQ lam0 lam1 q0
    (∀ t, 0 ≤ t → mu1 t = congruentMu lam0 lam0' mu0 lam1 lam1' t) ∧
      (∀ t, 0 ≤ t → 0 < lam1 t ∧ 1 ≤ mu1 t) ∧
      (E0 0 = rho ∧ q0 0 = 1 ∧ E1 0 = rho ∧ q1 0 = 1) ∧
      (∀ t, 0 ≤ t → HasDerivAt E0 ((lam0 t - mu0 t) * E0 t - lam0 t * (E0 t) ^ 2) t) ∧
      (∀ t, 0 ≤ t → HasDerivAt q0 ((lam0 t - mu0 t - 2 * lam0 t * E0 t) * q0 t) t) ∧
      (∀ t, 0 ≤ t → HasDerivAt E1 ((lam1 t - mu1 t) * E1 t - lam1 t * (E1 t) ^ 2) t) ∧
      (∀ t, 0 ≤ t → HasDerivAt q1 ((lam1 t - mu1 t - 2 * lam1 t * E1 t) * q1 t) t) ∧
      (∀ t, 0 ≤ t →
        pulledDiversification lam1 lam1' mu1 t = pulledDiversification lam0 lam0' mu0 t) ∧
      (∀ t, 0 ≤ t → pulledSpeciation lam1 E1 t = pulledSpeciation lam0 E0 t) ∧
      (∀ {m : ℕ} (tRoot : ℝ) (nodes : Fin m → ℝ), 0 ≤ tRoot → (∀ i, 0 ≤ nodes i) →
        extantCrownTimetreeLik rho lam1 E1 q1 tRoot nodes =
          extantCrownTimetreeLik rho lam0 E0 q0 tRoot nodes ∧
        extantStemTimetreeLik rho lam1 E1 q1 tRoot nodes =
          extantStemTimetreeLik rho lam0 E0 q0 tRoot nodes) := by
  sorry

end LoucaPennellCongruence

end Rhone.Statistics.Phylogenetics.Phylodynamics

namespace Rhone.Statistics.Identifiability.SamplingDesign

section FbdIdentifiabilityBreaking

open Rhone.Statistics.Phylogenetics.Phylodynamics

/-- Model: heath2014_fbd; stadler2010_bds. Method: louca_pennell2020.
Background: louca2021_identifiability, Results. -/
theorem hasDerivAt_fbd_pulledSpeciation {lam lam' mu psi E : ℝ → ℝ} {t : ℝ}
    (hlam_ne : lam t ≠ 0)
    (hlam_d : HasDerivAt lam (lam' t) t)
    (hE_d : HasDerivAt (fun s => 1 - E s)
      (bdsRiccatiRHS (lam t) (mu t) (psi t) (1 - E t)) t) :
    HasDerivAt (pulledSpeciation lam E)
      ((pulledDiversification lam lam' mu t - psi t) * pulledSpeciation lam E t -
        (pulledSpeciation lam E t) ^ 2 + psi t * lam t) t := by
  sorry

/-- Source: louca2021_identifiability, Results and Supplementary S.1.5. Model: heath2014_fbd.
Method: louca_pennell2020. -/
theorem fbd_pulledSpeciation_breaks_congruence
    {lam1 lam1' mu1 E1 lam2 lam2' mu2 E2 psi : ℝ → ℝ}
    (hlam1_pos : ∀ t, 0 ≤ t → 0 < lam1 t)
    (hlam2_pos : ∀ t, 0 ≤ t → 0 < lam2 t)
    (hpsi_pos : ∀ t, 0 ≤ t → 0 < psi t)
    (hlam1_d : ∀ t, 0 ≤ t → HasDerivAt lam1 (lam1' t) t)
    (hlam2_d : ∀ t, 0 ≤ t → HasDerivAt lam2 (lam2' t) t)
    (hE1_d : ∀ t, 0 ≤ t → HasDerivAt (fun s => 1 - E1 s)
      (bdsRiccatiRHS (lam1 t) (mu1 t) (psi t) (1 - E1 t)) t)
    (hE2_d : ∀ t, 0 ≤ t → HasDerivAt (fun s => 1 - E2 s)
      (bdsRiccatiRHS (lam2 t) (mu2 t) (psi t) (1 - E2 t)) t)
    (hrp_eq : ∀ t, 0 ≤ t → pulledDiversification lam1 lam1' mu1 t =
      pulledDiversification lam2 lam2' mu2 t)
    (hlp_eq : ∀ t, 0 ≤ t → pulledSpeciation lam1 E1 t = pulledSpeciation lam2 E2 t) :
    ∀ t, 0 ≤ t → lam1 t = lam2 t ∧ mu1 t = mu2 t := by
  sorry

/-- Model: heath2014_fbd; stadler2010_bds. Background: louca2021_identifiability,
Results. -/
theorem fbd_serial_sampling_recovers_rates
    {lam mu psi psi' E rSA' : ℝ → ℝ} {t : ℝ}
    (hpsi_ne : psi t ≠ 0)
    (hE_ne : E t ≠ 0)
    (hpsi_d : HasDerivAt psi (psi' t) t)
    (hE_d : HasDerivAt (fun s => 1 - E s)
      (bdsRiccatiRHS (lam t) (mu t) (psi t) (1 - E t)) t)
    (hrSA_d : HasDerivAt (fbdSampledAncestorRate psi E) (rSA' t) t) :
    let lp := pulledSpeciation lam E
    let rSA := fbdSampledAncestorRate psi E
    let rTip := fbdSerialTipRate psi E
    fbdRecoverE psi rSA t = E t ∧
      fbdRecoverLambda psi lp rSA t = lam t ∧
      fbdRecoverMu psi psi' lp rSA rSA' rTip t = mu t := by
  sorry

/-- Source: louca2021_identifiability, Results. Model: heath2014_fbd.
Method: louca_pennell2020. -/
theorem fbd_serial_sampling_breaks_louca_pennell
    {lam1 mu1 E1 lam2 mu2 E2 psi psi' : ℝ → ℝ}
    (hpsi_pos : ∀ t, 0 ≤ t → 0 < psi t)
    (hpsi_d : ∀ t, 0 ≤ t → HasDerivAt psi (psi' t) t)
    (hE1_pos : ∀ t, 0 ≤ t → 0 < E1 t)
    (hE2_pos : ∀ t, 0 ≤ t → 0 < E2 t)
    (hE1_d : ∀ t, 0 ≤ t → HasDerivAt (fun s => 1 - E1 s)
      (bdsRiccatiRHS (lam1 t) (mu1 t) (psi t) (1 - E1 t)) t)
    (hE2_d : ∀ t, 0 ≤ t → HasDerivAt (fun s => 1 - E2 s)
      (bdsRiccatiRHS (lam2 t) (mu2 t) (psi t) (1 - E2 t)) t)
    (hlp_eq : ∀ t, 0 ≤ t → pulledSpeciation lam1 E1 t = pulledSpeciation lam2 E2 t)
    (hser : (∀ t, 0 ≤ t → fbdSampledAncestorRate psi E1 t = fbdSampledAncestorRate psi E2 t) ∨
      (∀ t, 0 ≤ t → fbdSerialTipRate psi E1 t = fbdSerialTipRate psi E2 t)) :
    ∀ t, 0 ≤ t → E1 t = E2 t ∧ lam1 t = lam2 t ∧ mu1 t = mu2 t := by
  sorry

/-- Model: heath2014_fbd; louca_pennell2020. Background: louca2021_identifiability,
Results. -/
theorem louca_pennell_congruent_separated_by_serial_sampling
    {rho : ℝ} {lam0 lam0' mu0 E0 q0 lam1 lam1' psi p0_0 p0_1 : ℝ → ℝ}
    (hrho_pos : 0 < rho)
    (hlam0_pos : ∀ t, 0 ≤ t → 0 < lam0 t)
    (hlam0_d : ∀ t, 0 ≤ t → HasDerivAt lam0 (lam0' t) t)
    (hlam1_pos : ∀ t, 0 ≤ t → 0 < lam1 t)
    (hlam1_d : ∀ t, 0 ≤ t → HasDerivAt lam1 (lam1' t) t)
    (hlam1_init : lam1 0 = lam0 0)
    (hlam_diff : ∃ t₀, 0 ≤ t₀ ∧ lam1 t₀ ≠ lam0 t₀)
    (hpsi_pos : ∀ t, 0 ≤ t → 0 < psi t)
    (hp0_0_init : p0_0 0 = 1 - rho)
    (hp0_1_init : p0_1 0 = 1 - rho)
    (hp0_0_d : ∀ t, 0 ≤ t →
      HasDerivAt p0_0 (bdsRiccatiRHS (lam0 t) (mu0 t) (psi t) (p0_0 t)) t)
    (hp0_1_d : ∀ t, 0 ≤ t →
      HasDerivAt p0_1
        (bdsRiccatiRHS (lam1 t) (congruentMu lam0 lam0' mu0 lam1 lam1' t) (psi t) (p0_1 t)) t) :
    let mu1 := congruentMu lam0 lam0' mu0 lam1 lam1'
    let E1 := congruentE lam0 lam1 E0
    let q1 := congruentQ lam0 lam1 q0
    let E0_fbd := fun t => 1 - p0_0 t
    let E1_fbd := fun t => 1 - p0_1 t
    (∀ {m : ℕ} (tRoot : ℝ) (nodes : Fin m → ℝ), 0 ≤ tRoot → (∀ i, 0 ≤ nodes i) →
      extantCrownTimetreeLik rho lam1 E1 q1 tRoot nodes =
        extantCrownTimetreeLik rho lam0 E0 q0 tRoot nodes ∧
      extantStemTimetreeLik rho lam1 E1 q1 tRoot nodes =
        extantStemTimetreeLik rho lam0 E0 q0 tRoot nodes) ∧
    (∃ t, 0 ≤ t ∧ pulledSpeciation lam1 E1_fbd t ≠ pulledSpeciation lam0 E0_fbd t) ∧
    (mu1 0 ≠ mu0 0 →
      bdsRiccatiRHS (lam1 0) (mu1 0) (psi 0) (p0_1 0) -
          bdsRiccatiRHS (lam0 0) (mu0 0) (psi 0) (p0_0 0) = (mu1 0 - mu0 0) * rho ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ t, 0 < t → t < δ →
        p0_1 t ≠ p0_0 t ∧
        fbdSampledAncestorRate psi E1_fbd t ≠ fbdSampledAncestorRate psi E0_fbd t ∧
        fbdSerialTipRate psi E1_fbd t ≠ fbdSerialTipRate psi E0_fbd t) := by
  sorry

/-- Model: heath2014_fbd; louca_pennell2020. Background: louca2021_identifiability,
Results. -/
theorem louca_pennell_yule_vs_accelerating_bd_separated_by_fbd {rho psi : ℝ}
    {p0_0 p0_1 : ℝ → ℝ}
    (hrho0 : 0 < rho) (hrho1 : rho ≤ 1) (hpsi : 0 < psi)
    (hp0_0_init : p0_0 0 = 1 - rho) (hp0_1_init : p0_1 0 = 1 - rho)
    (hp0_0_d : ∀ t, 0 ≤ t → HasDerivAt p0_0 (bdsRiccatiRHS 1 0 psi (p0_0 t)) t)
    (hp0_1_d : ∀ t, 0 ≤ t →
      HasDerivAt p0_1 (bdsRiccatiRHS (1 + t) (t + 1 / (1 + t)) psi (p0_1 t)) t) :
    let lam0 : ℝ → ℝ := fun _ => 1
    let E0 : ℝ → ℝ := fun t => rho / (rho + (1 - rho) * Real.exp (-t))
    let q0 : ℝ → ℝ := fun t => Real.exp (-t) / (rho + (1 - rho) * Real.exp (-t)) ^ 2
    let lam1 : ℝ → ℝ := fun t => 1 + t
    let E1 := congruentE lam0 lam1 E0
    let q1 := congruentQ lam0 lam1 q0
    let E0_fbd := fun t => 1 - p0_0 t
    let E1_fbd := fun t => 1 - p0_1 t
    (∀ {m : ℕ} (tRoot : ℝ) (nodes : Fin m → ℝ), 0 ≤ tRoot → (∀ i, 0 ≤ nodes i) →
      extantCrownTimetreeLik rho lam1 E1 q1 tRoot nodes =
        extantCrownTimetreeLik rho lam0 E0 q0 tRoot nodes ∧
      extantStemTimetreeLik rho lam1 E1 q1 tRoot nodes =
        extantStemTimetreeLik rho lam0 E0 q0 tRoot nodes) ∧
    bdsRiccatiRHS 1 0 psi (p0_0 0) + rho =
      bdsRiccatiRHS (1 + 0) (0 + 1 / (1 + 0)) psi (p0_1 0) ∧
    (∃ δ : ℝ, 0 < δ ∧ ∀ t, 0 < t → t < δ →
      p0_0 t < p0_1 t ∧
      fbdSampledAncestorRate (fun _ => psi) E1_fbd t <
        fbdSampledAncestorRate (fun _ => psi) E0_fbd t ∧
      fbdSerialTipRate (fun _ => psi) E0_fbd t <
        fbdSerialTipRate (fun _ => psi) E1_fbd t) ∧
    (∃ t, 0 ≤ t ∧ pulledSpeciation lam1 E1_fbd t ≠ pulledSpeciation lam0 E0_fbd t) := by
  sorry

end FbdIdentifiabilityBreaking

end Rhone.Statistics.Identifiability.SamplingDesign
