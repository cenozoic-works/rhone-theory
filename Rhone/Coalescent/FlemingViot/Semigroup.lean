/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.FlemingViot.Transition
public import Rhone.Coalescent.FlemingViot.CountSemigroup
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! # Chapman–Kolmogorov for the neutral Λ-Fleming–Viot transitions -/

@[expose] public section

open MeasureTheory ProbabilityTheory Rhone.MarkovChain Finset
open scoped Matrix NNReal ENNReal

namespace Rhone.Coalescent

local notation "I" => Set.Icc (0 : ℝ) 1

theorem lambdaFVMoment_eq_blockCountOperator (Λ : Measure ℝ) (t : ℝ≥0) (x : ℝ) (n : ℕ) :
    lambdaFVMoment Λ t x n =
      ((lambdaBlockChain Λ n).semigroup t *ᵥ (fun j => x ^ j.val)) (Fin.last n) := by
  have hmap := (lambdaPartitionChain_lumps Λ (α := Fin n)).map_semigroupChain_kernel
    t t.coe_nonneg (⊥ : Finpartition (univ : Finset (Fin n)))
  rw [blockCount_bot] at hmap
  unfold lambdaFVMoment
  have hm := integral_map (Measurable.of_discrete (f := blockCount (α := Fin n))).aemeasurable
    (Measurable.of_discrete (f := fun j : Fin (Fintype.card (Fin n) + 1) =>
      x ^ j.val)).aestronglyMeasurable (μ :=
      ((lambdaPartitionChain (Fin n) Λ).semigroupChain t t.coe_nonneg).kernel ⊥)
  rw [hmap] at hm
  calc
    _ = (∫ j : Fin (Fintype.card (Fin n) + 1), x ^ j.val
      ∂((lambdaBlockChain Λ (Fintype.card (Fin n))).semigroupChain t t.coe_nonneg).kernel
        (Fin.last (Fintype.card (Fin n)))) := hm.symm
    _ = _ := by
      rw [Fintype.card_fin, integral_fintype Integrable.of_finite]
      apply sum_congr rfl
      intro j _
      rw [measureReal_def, FinChain.kernel_apply_singleton, smul_eq_mul]
      change (ENNReal.ofReal ((lambdaBlockChain Λ n).semigroup t (Fin.last n) j)).toReal *
        x ^ j.val = (lambdaBlockChain Λ n).semigroup t (Fin.last n) j * x ^ j.val
      rw [ENNReal.toReal_ofReal ((lambdaBlockChain Λ n).semigroup_nonneg t.coe_nonneg _ _)]

private theorem integrable_interval_pow {μ : Measure I} [IsFiniteMeasure μ] (n : ℕ) :
    Integrable (fun y : I => (y : ℝ) ^ n) μ :=
  (continuous_subtype_val.pow n).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

variable {Λ : Measure ℝ} (hΛ : Λ I ≠ ⊤)

theorem integral_lambdaFVMoments_add (s t : ℝ≥0) (x : I) (n : ℕ) :
    (∫ y : I, lambdaFVMoment Λ t y n ∂(lambdaFVIntervalTransition hΛ s x)) =
      lambdaFVMoment Λ (s + t) x n := by
  let R := lambdaBlockChain Λ n
  let g : Fin (n + 1) → ℝ := fun k => (x : ℝ) ^ k.val
  have hk (k : Fin (n + 1)) :
      lambdaFVMoment Λ s x k.val = (R.semigroup s *ᵥ g) k := by
    have hkn : k.val ≤ n := Nat.lt_succ_iff.mp k.isLt
    have he : Fin.castLE (Nat.succ_le_succ hkn) (Fin.last k.val) = k := Fin.ext rfl
    calc
      _ = ((lambdaBlockChain Λ k.val).semigroup s *ᵥ
          (g ∘ Fin.castLE (Nat.succ_le_succ hkn))) (Fin.last k.val) :=
        lambdaFVMoment_eq_blockCountOperator Λ s x k.val
      _ = (R.semigroup s *ᵥ g) (Fin.castLE (Nat.succ_le_succ hkn) (Fin.last k.val)) :=
        (lambdaBlockChain_semigroup_castLE Λ hkn s g (Fin.last k.val)).symm
      _ = _ := by rw [he]
  conv_lhs =>
    simp only [lambdaFVMoment_eq_blockCountOperator Λ t _ n, Matrix.mulVec, dotProduct]
  rw [integral_finsetSum _ (fun k _ => (integrable_interval_pow k.val).const_mul
    ((lambdaBlockChain Λ n).semigroup t (Fin.last n) k))]
  simp_rw [integral_const_mul, integral_lambdaFVIntervalTransition_pow, hk]
  change (R.semigroup t *ᵥ (R.semigroup s *ᵥ g)) (Fin.last n) = _
  rw [Matrix.mulVec_mulVec, ← R.semigroup_add, add_comm (t : ℝ) (s : ℝ), ← NNReal.coe_add,
    lambdaFVMoment_eq_blockCountOperator]

private theorem interval_measure_eq_of_moment_eq (μ ν : Measure I) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (h : ∀ n : ℕ, (∫ y : I, (y : ℝ) ^ n ∂μ) = ∫ y : I, (y : ℝ) ^ n ∂ν) :
    μ = ν := by
  have he := MeasurableEmbedding.subtype_coe (s := I) measurableSet_Icc
  apply he.map_injective
  apply Rhone.Analysis.HausdorffMoment.eq_of_moments_eq
  · rw [he.map_apply, show Subtype.val ⁻¹' Iᶜ = (∅ : Set I) by ext y; simp, measure_empty]
  · rw [he.map_apply, show Subtype.val ⁻¹' Iᶜ = (∅ : Set I) by ext y; simp, measure_empty]
  · intro n
    rw [he.integral_map, he.integral_map]
    exact h n

theorem lambdaFVIntervalTransition_add (s t : ℝ≥0) :
    lambdaFVIntervalTransition hΛ (s + t) =
      lambdaFVIntervalTransition hΛ t ∘ₖ lambdaFVIntervalTransition hΛ s := by
  ext x : 1
  apply interval_measure_eq_of_moment_eq
  intro n
  rw [integral_lambdaFVIntervalTransition_pow, Kernel.integral_comp (integrable_interval_pow n)]
  simp_rw [integral_lambdaFVIntervalTransition_pow]
  exact (integral_lambdaFVMoments_add hΛ s t x n).symm

theorem lambdaFVIntervalTransition_zero :
    lambdaFVIntervalTransition hΛ 0 = Kernel.id := by
  ext x : 1
  apply interval_measure_eq_of_moment_eq
  intro n
  rw [integral_lambdaFVIntervalTransition_pow, Kernel.id_apply, integral_dirac,
    lambdaFVMoment_eq_blockCountOperator]
  simp [RateChain.semigroup_zero]

end Rhone.Coalescent
