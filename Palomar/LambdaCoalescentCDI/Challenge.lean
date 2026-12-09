/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.Tactic
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.NumberTheory.Harmonic.Int
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.FieldSimp

/-! # Schweinsberg's coming-down-from-infinity criterion for Λ-coalescents -/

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

end Rhone.MarkovChain.FinChain

clear_aux_proof_cache
set_main_module Rhone.MarkovChain.RateChain

namespace Rhone.MarkovChain

open Finset

structure RateChain (S : Type*) [Fintype S] where
  Q : Matrix S S ℝ
  off_diag_nonneg : ∀ x y, x ≠ y → 0 ≤ Q x y
  row_sum : ∀ x, ∑ y, Q x y = 0

namespace RateChain

variable {S : Type*} [Fintype S] [DecidableEq S] (R : RateChain S)

omit [DecidableEq S] in
def rate (x : S) : ℝ := -R.Q x x

theorem rate_eq_sum (x : S) : R.rate x = ∑ y ∈ univ.erase x, R.Q x y := by
  have h := R.row_sum x
  rw [← Finset.add_sum_erase univ _ (mem_univ x)] at h
  rw [rate]
  linarith

omit [DecidableEq S] in
theorem rate_nonneg (x : S) : 0 ≤ R.rate x := by
  classical
  rw [rate_eq_sum]
  exact Finset.sum_nonneg fun y hy => R.off_diag_nonneg x y (Finset.ne_of_mem_erase hy).symm

end RateChain

end Rhone.MarkovChain

clear_aux_proof_cache
set_main_module Rhone.MarkovChain.Semigroup

namespace Rhone.MarkovChain.RateChain
attribute [-instance] Module.free_of_finite_type_torsion_free'

open Finset NormedSpace

variable {S : Type*} [Fintype S] [DecidableEq S] (R : RateChain S)

noncomputable def semigroup (t : ℝ) : Matrix S S ℝ := exp (t • R.Q)

theorem semigroup_zero : R.semigroup 0 = 1 := by
  simp [semigroup]

theorem hasDerivAt_semigroup (t : ℝ) (x y : S) :
    HasDerivAt (fun s => R.semigroup s x y) ((R.semigroup t * R.Q) x y) t := by
  open scoped Matrix.Norms.Operator in
  exact ((LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ x y)).hasFDerivAt
    (x := exp (t • R.Q))).comp_hasDerivAt t (hasDerivAt_exp_smul_const (𝕂 := ℝ) R.Q t)

theorem semigroup_row_sum (t : ℝ) (x : S) : ∑ y, R.semigroup t x y = 1 := by
  have hd : ∀ s, HasDerivAt (fun s => ∑ y, R.semigroup s x y) 0 s := by
    intro s
    have h := HasDerivAt.fun_sum (u := univ) fun y _ => R.hasDerivAt_semigroup s x y
    have h0 : ∑ y, (R.semigroup s * R.Q) x y = 0 := by
      simp only [Matrix.mul_apply]
      rw [Finset.sum_comm]
      simp [← Finset.mul_sum, R.row_sum]
    rwa [h0] at h
  have hconst := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  rw [hconst]
  simp [semigroup_zero, Matrix.one_apply]

private theorem exp_apply_nonneg {B : Matrix S S ℝ} (hB : ∀ u v, 0 ≤ B u v) (x y : S) :
    0 ≤ (exp B) x y := by
  open scoped Matrix.Norms.Operator in
  have hs := (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ x y)).hasSum
    (exp_series_hasSum_exp' (𝕂 := ℝ) B)
  refine hasSum_le (fun n => ?_) hasSum_zero hs
  change 0 ≤ (((n.factorial : ℝ)⁻¹) • B ^ n) x y
  rw [Matrix.smul_apply, smul_eq_mul]
  exact mul_nonneg (by positivity) (Matrix.pow_apply_nonneg hB n x y)

theorem semigroup_nonneg {t : ℝ} (ht : 0 ≤ t) (x y : S) : 0 ≤ R.semigroup t x y := by
  set c : ℝ := ∑ z, R.rate z with hc
  set B : Matrix S S ℝ := R.Q + c • (1 : Matrix S S ℝ) with hB
  have hBnn : ∀ u v, 0 ≤ (t • B) u v := by
    intro u v
    rw [Matrix.smul_apply, smul_eq_mul]
    refine mul_nonneg ht ?_
    by_cases huv : u = v
    · subst huv
      have hle : R.rate u ≤ c :=
        Finset.single_le_sum (f := R.rate) (fun z _ => R.rate_nonneg z) (mem_univ u)
      have hq : R.Q u u = -R.rate u := by simp [rate]
      simp only [hB, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
        mul_one, hq]
      linarith
    · simp only [hB, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne huv, smul_eq_mul,
        mul_zero, add_zero]
      exact R.off_diag_nonneg u v huv
  have hdecomp : t • R.Q = t • B + algebraMap ℝ (Matrix S S ℝ) (-(t * c)) := by
    rw [Algebra.algebraMap_eq_smul_one, hB, smul_add, smul_smul, add_assoc, ← add_smul]
    simp
  have hpos : (0 : ℝ) ≤ exp (-(t * c)) := by
    rw [← Real.exp_eq_exp_ℝ]
    exact (Real.exp_pos _).le
  have halg : exp (algebraMap ℝ (Matrix S S ℝ) (-(t * c))) =
      exp (-(t * c)) • (1 : Matrix S S ℝ) := by
    open scoped Matrix.Norms.Operator in
    exact (algebraMap_exp_comm (𝕂 := ℝ) (𝔸 := Matrix S S ℝ) (-(t * c))).symm.trans
      (Algebra.algebraMap_eq_smul_one _)
  rw [semigroup, hdecomp, Matrix.exp_add_of_commute _ _ (Algebra.commute_algebraMap_right _ _),
    halg, mul_smul_comm, mul_one, Matrix.smul_apply, smul_eq_mul]
  exact mul_nonneg hpos (exp_apply_nonneg hBnn x y)

noncomputable def semigroupChain (t : ℝ) (ht : 0 ≤ t) : FinChain S where
  P := R.semigroup t
  nonneg := R.semigroup_nonneg ht
  row_sum := R.semigroup_row_sum t

end Rhone.MarkovChain.RateChain

clear_aux_proof_cache
set_main_module Rhone.Coalescent.LambdaRates

namespace Rhone.Coalescent

open MeasureTheory Set

noncomputable def lambdaRate (Λ : Measure ℝ) (b k : ℕ) : ℝ :=
  ∫ x in Icc (0 : ℝ) 1, x ^ (k - 2) * (1 - x) ^ (b - k) ∂Λ

variable {Λ : Measure ℝ}

theorem lambdaIntegrand_mem {m n : ℕ} {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    0 ≤ x ^ m * (1 - x) ^ n ∧ x ^ m * (1 - x) ^ n ≤ 1 := by
  obtain ⟨h0, h1⟩ := hx
  have hb : 0 ≤ (1 - x) ^ n := pow_nonneg (by linarith) n
  refine ⟨mul_nonneg (pow_nonneg h0 m) hb, ?_⟩
  have h2 := pow_le_one₀ h0 h1 (n := m)
  have h3 := pow_le_one₀ (by linarith : 0 ≤ 1 - x) (by linarith : 1 - x ≤ 1) (n := n)
  calc x ^ m * (1 - x) ^ n ≤ 1 * 1 := mul_le_mul h2 h3 hb zero_le_one
    _ = 1 := by norm_num

theorem lambdaRate_nonneg (b k : ℕ) : 0 ≤ lambdaRate Λ b k :=
  setIntegral_nonneg measurableSet_Icc fun _ hx => (lambdaIntegrand_mem hx).1

end Rhone.Coalescent

clear_aux_proof_cache
set_main_module Rhone.Coalescent.Lambda.SchweinsbergBound

namespace Rhone.Coalescent.ExchangeablePartition

open Finset

noncomputable def decreaseRate (lam : ℕ → ℕ → ℝ) (b : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 2 b, ((k : ℝ) - 1) * (b.choose k : ℝ) * lam b k

end Rhone.Coalescent.ExchangeablePartition

clear_aux_proof_cache
set_main_module Rhone.Coalescent.LambdaBlockChain

namespace Rhone.Coalescent

open MeasureTheory Set Finset MarkovChain

variable (Λ : Measure ℝ)

noncomputable def lambdaMergeRate (b j : ℕ) : ℝ :=
  if 1 ≤ j ∧ j < b then (b.choose (b - j + 1) : ℝ) * lambdaRate Λ b (b - j + 1) else 0

theorem lambdaMergeRate_nonneg (b j : ℕ) : 0 ≤ lambdaMergeRate Λ b j := by
  unfold lambdaMergeRate
  split_ifs
  · exact mul_nonneg (Nat.cast_nonneg _) (lambdaRate_nonneg _ _)
  · exact le_rfl

noncomputable def lambdaBlockQ (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun b j =>
  lambdaMergeRate Λ b j - if j = b then ∑ i : Fin (n + 1), lambdaMergeRate Λ b i else 0

noncomputable def lambdaBlockChain (n : ℕ) : RateChain (Fin (n + 1)) where
  Q := lambdaBlockQ Λ n
  off_diag_nonneg b j h := by
    unfold lambdaBlockQ
    rw [ite_eq_right (Ne.symm h), sub_zero]
    exact lambdaMergeRate_nonneg Λ _ _
  row_sum b := by
    unfold lambdaBlockQ
    rw [Finset.sum_sub_distrib]
    simp

end Rhone.Coalescent

clear_aux_proof_cache
set_main_module Palomar.LambdaCoalescentCDI.Challenge

namespace Rhone.Coalescent

open MeasureTheory Rhone.MarkovChain Finset Set ExchangeablePartition
open scoped ENNReal NNReal ExchangeablePartition

/-- Source: berestycki2009, Thm 3.7, pp. 76–77. -/
theorem lambda_semigroup_kernel_uniform_tightness (Λ : Measure ℝ)
    (hΛ : Λ (Set.Icc 0 1) ≠ ⊤)
    (hcriterion : (∑' b : ℕ, (ENNReal.ofReal (decreaseRate (lambdaRate Λ) (b + 2)))⁻¹) < ⊤)
    (t ε : ℝ) (ht : 0 < t) (hε : 0 < ε) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ (n : ℕ) (b : Fin (n + 1)),
      ((lambdaBlockChain Λ n).semigroupChain t ht.le).kernel b {j | 2 * m < (j : ℕ)} ≤
        ENNReal.ofReal ε := by
  sorry

/-- Source: berestycki2009, Thm 3.7, pp. 76–77. -/
theorem lambda_reciprocalCriterion_of_tight_tails (Λ : Measure ℝ)
    (hΛ : Λ (Set.Icc 0 1) ≠ ⊤) (t : ℝ) (ht : 0 ≤ t)
    (htight : ∀ ε : ℝ, 0 < ε → ∃ B : ℕ, ∀ n : ℕ,
      (∑ y, (lambdaBlockChain Λ n).semigroup t (Fin.last n) y *
        (if B < (y : ℕ) then 1 else 0)) ≤ ε) :
    (∑' b : ℕ, (ENNReal.ofReal (decreaseRate (lambdaRate Λ) (b + 2)))⁻¹) < ⊤ := by
  sorry

/-- Source: berestycki2009, Cor. 3.2, p. 79. -/
theorem reciprocal_decreaseRate_lebesgue_tsum_eq_top :
    (∑' b : ℕ, (ENNReal.ofReal
      (decreaseRate (lambdaRate (volume.restrict (Icc 0 1))) (b + 2)))⁻¹) = ⊤ := by
  sorry

end Rhone.Coalescent
