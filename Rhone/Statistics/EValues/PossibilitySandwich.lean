/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Statistics.DependenceBudget.Transfer
public import Rhone.Statistics.DependentPairedTest.FiniteProbability
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Tactic

/-! # Certified possibility sandwiches, Le Cam modulus, and DFE resolution floor -/

@[expose] public section

open scoped BigOperators
open MeasureTheory
open Rhone.Statistics.DependenceBudget
open Rhone.Statistics.DependentPairedTest

namespace Rhone.Statistics.EValues

section CertifiedSandwich

structure CertifiedSandwich {Θ : Type*} (P : Set Θ) where
  outer : Set Θ
  inner : Finset Θ
  subset_outer : P ⊆ outer
  inner_subset : (inner : Set Θ) ⊆ P

theorem outer_enclosure_valid_coverage {Θ Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (P O : Ω → Set Θ)
    (hPO : ∀ ω, P ω ⊆ O ω) (θ : Θ) :
    μ.real {ω | θ ∉ O ω} ≤ μ.real {ω | θ ∉ P ω} :=
  measureReal_mono fun ω hω hP => hω (hPO ω hP)

theorem outer_enclosure_valid_coverage_finite {Θ X : Type*} [Fintype X]
    (L : Law X) (P O : X → Set Θ) (hPO : ∀ x, P x ⊆ O x) (θ : Θ) :
    probability L (fun x => θ ∉ O x) ≤ probability L (fun x => θ ∉ P x) :=
  probability_mono L fun x hx hP => hx (hPO x hP)

theorem query_interval_sandwich {Θ : Type*} {P : Set Θ} (S : CertifiedSandwich P)
    (q : Θ → ℝ) (hAbove : BddAbove (q '' S.outer)) (hBelow : BddBelow (q '' S.outer)) :
    (∀ w₁ ∈ S.inner, ∀ w₂ ∈ S.inner,
      q w₂ - q w₁ ≤ sSup (q '' P) - sInf (q '' P) ∧
      sSup (q '' P) - sInf (q '' P) ≤ sSup (q '' S.outer) - sInf (q '' S.outer)) ∧
    (∀ θ ∈ P, sInf (q '' S.outer) ≤ q θ ∧ q θ ≤ sSup (q '' S.outer)) := by
  have himg : q '' P ⊆ q '' S.outer := Set.image_mono S.subset_outer
  have hPAbove : BddAbove (q '' P) := hAbove.mono himg
  have hPBelow : BddBelow (q '' P) := hBelow.mono himg
  constructor
  · intro w₁ hw₁ w₂ hw₂
    have hw₁P : w₁ ∈ P := S.inner_subset hw₁
    have hw₂P : w₂ ∈ P := S.inner_subset hw₂
    have hne : (q '' P).Nonempty := ⟨q w₁, w₁, hw₁P, rfl⟩
    have h1 : sInf (q '' P) ≤ q w₁ := csInf_le hPBelow ⟨w₁, hw₁P, rfl⟩
    have h2 : q w₂ ≤ sSup (q '' P) := le_csSup hPAbove ⟨w₂, hw₂P, rfl⟩
    have h3 : sSup (q '' P) ≤ sSup (q '' S.outer) := csSup_le_csSup hAbove hne himg
    have h4 : sInf (q '' S.outer) ≤ sInf (q '' P) := csInf_le_csInf hBelow hne himg
    exact ⟨by linarith, by linarith⟩
  · intro θ hθ
    have hmem : q θ ∈ q '' S.outer := ⟨θ, S.subset_outer hθ, rfl⟩
    exact ⟨csInf_le hBelow hmem, le_csSup hAbove hmem⟩

theorem query_interval_miscoverage_le {Θ Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (P : Ω → Set Θ)
    (S : ∀ ω, CertifiedSandwich (P ω)) (q : Θ → ℝ)
    (hAbove : ∀ ω, BddAbove (q '' (S ω).outer))
    (hBelow : ∀ ω, BddBelow (q '' (S ω).outer))
    (θ : Θ) {α : ℝ} (hcov : μ.real {ω | θ ∉ P ω} ≤ α) :
    μ.real {ω | ¬ (sInf (q '' (S ω).outer) ≤ q θ ∧ q θ ≤ sSup (q '' (S ω).outer))} ≤ α := by
  have hmono :
      μ.real {ω | ¬ (sInf (q '' (S ω).outer) ≤ q θ ∧ q θ ≤ sSup (q '' (S ω).outer))} ≤
        μ.real {ω | θ ∉ P ω} :=
    measureReal_mono fun ω hω hP =>
      hω ((query_interval_sandwich (S ω) q (hAbove ω) (hBelow ω)).2 θ hP)
  exact hmono.trans hcov

theorem query_interval_coverage {Θ Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (P : Ω → Set Θ)
    (S : ∀ ω, CertifiedSandwich (P ω)) (q : Θ → ℝ)
    (hAbove : ∀ ω, BddAbove (q '' (S ω).outer))
    (hBelow : ∀ ω, BddBelow (q '' (S ω).outer))
    (θ : Θ) {α : ℝ} (hcov : μ.real {ω | θ ∉ P ω} ≤ α)
    (hmeas : MeasurableSet
      {ω | sInf (q '' (S ω).outer) ≤ q θ ∧ q θ ≤ sSup (q '' (S ω).outer)}) :
    1 - α ≤ μ.real {ω | sInf (q '' (S ω).outer) ≤ q θ ∧ q θ ≤ sSup (q '' (S ω).outer)} := by
  let E : Set Ω := {ω | sInf (q '' (S ω).outer) ≤ q θ ∧ q θ ≤ sSup (q '' (S ω).outer)}
  have hmisc : μ.real Eᶜ ≤ α :=
    query_interval_miscoverage_le μ P S q hAbove hBelow θ hcov
  have hcomp : μ.real Eᶜ = 1 - μ.real E := by
    rw [measureReal_compl hmeas, probReal_univ]
  linarith

theorem query_interval_coverage_finite {Θ X : Type*} [Fintype X]
    (L : Law X) (P : X → Set Θ) (S : ∀ x, CertifiedSandwich (P x)) (q : Θ → ℝ)
    (hAbove : ∀ x, BddAbove (q '' (S x).outer))
    (hBelow : ∀ x, BddBelow (q '' (S x).outer))
    (θ : Θ) {α : ℝ} (hcov : probability L (fun x => θ ∉ P x) ≤ α) :
    1 - α ≤ probability L
      (fun x => sInf (q '' (S x).outer) ≤ q θ ∧ q θ ≤ sSup (q '' (S x).outer)) := by
  have hmisc :
      probability L
        (fun x => ¬ (sInf (q '' (S x).outer) ≤ q θ ∧ q θ ≤ sSup (q '' (S x).outer))) ≤ α :=
    (probability_mono L fun x hx hP =>
      hx ((query_interval_sandwich (S x) q (hAbove x) (hBelow x)).2 θ hP)).trans hcov
  have hcomp := probability_complement L
    (fun x => sInf (q '' (S x).outer) ≤ q θ ∧ q θ ≤ sSup (q '' (S x).outer))
  linarith

end CertifiedSandwich

section FiniteModulus

def tvPreimageBall {Θ X : Type*} [Fintype X] (M : Set Θ) (Φ : Θ → Law X)
    (P₀ : Law X) (r : ℝ) : Set Θ :=
  {θ ∈ M | totalVariation (Φ θ) P₀ ≤ r}

theorem leCam_two_point_error_sum {X : Type*} [Fintype X] (P Q : Law X) (φ : X → ℝ)
    (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) :
    1 - totalVariation P Q ≤ rejection Q φ + (1 - rejection P φ) := by
  have h := (abs_le.mp (rejection_difference_le P Q φ hφ)).2
  linarith

noncomputable def bhattacharyya {X : Type*} [Fintype X] (P Q : Law X) : ℝ :=
  ∑ x, Real.sqrt (P.mass x * Q.mass x)

noncomputable def hellingerSq {X : Type*} [Fintype X] (P Q : Law X) : ℝ :=
  (1 / 2) * ∑ x, (Real.sqrt (P.mass x) - Real.sqrt (Q.mass x)) ^ 2

noncomputable def finiteKL {X : Type*} [Fintype X] (P Q : Law X) : ℝ :=
  ∑ x, if P.mass x = 0 then 0 else P.mass x * Real.log (P.mass x / Q.mass x)

theorem hellingerSq_eq_one_sub_bhattacharyya {X : Type*} [Fintype X] (P Q : Law X) :
    hellingerSq P Q = 1 - bhattacharyya P Q := by
  unfold hellingerSq bhattacharyya
  have hsum :
      ∑ x, (Real.sqrt (P.mass x) - Real.sqrt (Q.mass x)) ^ 2 =
        (∑ x, P.mass x) - 2 * (∑ x, Real.sqrt (P.mass x * Q.mass x)) + (∑ x, Q.mass x) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    have hp : Real.sqrt (P.mass x) ^ 2 = P.mass x := Real.sq_sqrt (P.nonneg x)
    have hq : Real.sqrt (Q.mass x) ^ 2 = Q.mass x := Real.sq_sqrt (Q.nonneg x)
    have hmul : Real.sqrt (P.mass x * Q.mass x) =
        Real.sqrt (P.mass x) * Real.sqrt (Q.mass x) := Real.sqrt_mul (P.nonneg x) (Q.mass x)
    nlinarith
  rw [hsum, P.total, Q.total]
  ring

theorem bhattacharyya_mem_Icc {X : Type*} [Fintype X] (P Q : Law X) :
    bhattacharyya P Q ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact Finset.sum_nonneg fun x _ => Real.sqrt_nonneg _
  · have hH : 0 ≤ hellingerSq P Q := by
      unfold hellingerSq
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ => sq_nonneg _)
    rw [hellingerSq_eq_one_sub_bhattacharyya] at hH
    linarith

theorem tv_le_sqrt_one_sub_bc_sq {X : Type*} [Fintype X] (P Q : Law X) :
    totalVariation P Q ≤ Real.sqrt (1 - (bhattacharyya P Q) ^ 2) := by
  have htv0 : 0 ≤ totalVariation P Q := by
    unfold totalVariation
    exact div_nonneg (Finset.sum_nonneg fun x _ => abs_nonneg _) (by norm_num)
  apply Real.le_sqrt_of_sq_le
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun x : X => |Real.sqrt (P.mass x) - Real.sqrt (Q.mass x)|)
    (fun x : X => Real.sqrt (P.mass x) + Real.sqrt (Q.mass x))
  have hlhs :
      ∑ x : X, |P.mass x - Q.mass x| =
        ∑ x : X, |Real.sqrt (P.mass x) - Real.sqrt (Q.mass x)| *
          (Real.sqrt (P.mass x) + Real.sqrt (Q.mass x)) := by
    apply Finset.sum_congr rfl
    intro x _
    have hnonneg : 0 ≤ Real.sqrt (P.mass x) + Real.sqrt (Q.mass x) :=
      add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hdiff :
        P.mass x - Q.mass x =
          (Real.sqrt (P.mass x) - Real.sqrt (Q.mass x)) *
            (Real.sqrt (P.mass x) + Real.sqrt (Q.mass x)) := by
      have hp : Real.sqrt (P.mass x) ^ 2 = P.mass x := Real.sq_sqrt (P.nonneg x)
      have hq : Real.sqrt (Q.mass x) ^ 2 = Q.mass x := Real.sq_sqrt (Q.nonneg x)
      nlinarith
    rw [hdiff, abs_mul, abs_of_nonneg hnonneg]
  have h1 :
      ∑ x : X, |Real.sqrt (P.mass x) - Real.sqrt (Q.mass x)| ^ 2 =
        2 * (1 - bhattacharyya P Q) := by
    have hsq := hellingerSq_eq_one_sub_bhattacharyya P Q
    unfold hellingerSq at hsq
    have heq :
        ∑ x : X, |Real.sqrt (P.mass x) - Real.sqrt (Q.mass x)| ^ 2 =
          ∑ x : X, (Real.sqrt (P.mass x) - Real.sqrt (Q.mass x)) ^ 2 := by
      apply Finset.sum_congr rfl
      intro x _
      exact sq_abs _
    rw [heq]
    linarith
  have h2 :
      ∑ x : X, (Real.sqrt (P.mass x) + Real.sqrt (Q.mass x)) ^ 2 =
        2 * (1 + bhattacharyya P Q) := by
    unfold bhattacharyya
    have hsum :
        ∑ x : X, (Real.sqrt (P.mass x) + Real.sqrt (Q.mass x)) ^ 2 =
          (∑ x, P.mass x) + 2 * (∑ x, Real.sqrt (P.mass x * Q.mass x)) + (∑ x, Q.mass x) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      have hp : Real.sqrt (P.mass x) ^ 2 = P.mass x := Real.sq_sqrt (P.nonneg x)
      have hq : Real.sqrt (Q.mass x) ^ 2 = Q.mass x := Real.sq_sqrt (Q.nonneg x)
      have hmul : Real.sqrt (P.mass x * Q.mass x) =
          Real.sqrt (P.mass x) * Real.sqrt (Q.mass x) := Real.sqrt_mul (P.nonneg x) (Q.mass x)
      nlinarith
    rw [hsum, P.total, Q.total]
    ring
  rw [h1, h2] at hcs
  rw [← hlhs] at hcs
  have htv_def : totalVariation P Q = (∑ x, |P.mass x - Q.mass x|) / 2 := rfl
  rw [htv_def]
  nlinarith

theorem one_sub_tv_ge_half_bc_sq {X : Type*} [Fintype X] (P Q : Law X) :
    (1 / 2) * (bhattacharyya P Q) ^ 2 ≤ 1 - totalVariation P Q := by
  have hbc := bhattacharyya_mem_Icc P Q
  have hsqrt : Real.sqrt (1 - (bhattacharyya P Q) ^ 2) ≤ 1 - (1 / 2) * (bhattacharyya P Q) ^ 2 := by
    rw [Real.sqrt_le_iff]
    constructor
    · nlinarith [hbc.1, hbc.2]
    · nlinarith [sq_nonneg ((bhattacharyya P Q) ^ 2)]
  have htv := tv_le_sqrt_one_sub_bc_sq P Q
  linarith

theorem bretagnolle_huber_finite {X : Type*} [Fintype X] (P Q : Law X)
    (habs : ∀ x, P.mass x ≠ 0 → 0 < Q.mass x) :
    (1 / 2) * Real.exp (-finiteKL P Q) ≤ 1 - totalVariation P Q := by
  have hBpos : 0 < bhattacharyya P Q := by
    have hex : ∃ x : X, P.mass x ≠ 0 := by
      by_contra hall
      push Not at hall
      have hzero : ∑ x : X, P.mass x = 0 := Finset.sum_eq_zero fun x _ => hall x
      linarith [P.total]
    obtain ⟨x₀, hx₀⟩ := hex
    have hp₀ : 0 < P.mass x₀ := lt_of_le_of_ne (P.nonneg x₀) (Ne.symm hx₀)
    have hq₀ : 0 < Q.mass x₀ := habs x₀ hx₀
    have hterm : 0 < Real.sqrt (P.mass x₀ * Q.mass x₀) :=
      Real.sqrt_pos.mpr (mul_pos hp₀ hq₀)
    unfold bhattacharyya
    exact Finset.sum_pos' (fun x _ => Real.sqrt_nonneg _) ⟨x₀, Finset.mem_univ x₀, hterm⟩
  have hpoint :
      ∀ x : X,
        -(1 / 2) * (if P.mass x = 0 then 0 else P.mass x * Real.log (P.mass x / Q.mass x)) -
          P.mass x * Real.log (bhattacharyya P Q) ≤
          Real.sqrt (P.mass x * Q.mass x) / bhattacharyya P Q - P.mass x := by
    intro x
    by_cases hpx : P.mass x = 0
    · simp [hpx]
    · have hp : 0 < P.mass x := lt_of_le_of_ne (P.nonneg x) (Ne.symm hpx)
      have hq : 0 < Q.mass x := habs x hpx
      have hr : 0 < Real.sqrt (Q.mass x / P.mass x) / bhattacharyya P Q :=
        div_pos (Real.sqrt_pos.mpr (div_pos hq hp)) hBpos
      have hlog := Real.log_le_sub_one_of_pos hr
      rw [Real.log_div (Real.sqrt_pos.mpr (div_pos hq hp)).ne' hBpos.ne',
        Real.log_sqrt (div_pos hq hp).le,
        Real.log_div hq.ne' hp.ne'] at hlog
      have hlog_pq : Real.log (P.mass x / Q.mass x) = Real.log (P.mass x) - Real.log (Q.mass x) :=
        Real.log_div hp.ne' hq.ne'
      have hmul := mul_le_mul_of_nonneg_left hlog hp.le
      have hsqrt_id :
          P.mass x * Real.sqrt (Q.mass x / P.mass x) = Real.sqrt (P.mass x * Q.mass x) := by
        calc
          P.mass x * Real.sqrt (Q.mass x / P.mass x)
              = Real.sqrt (P.mass x ^ 2) * Real.sqrt (Q.mass x / P.mass x) := by
            rw [Real.sqrt_sq hp.le]
          _ = Real.sqrt (P.mass x ^ 2 * (Q.mass x / P.mass x)) :=
            (Real.sqrt_mul (sq_nonneg (P.mass x)) (Q.mass x / P.mass x)).symm
          _ = Real.sqrt (P.mass x * Q.mass x) := by
            congr 1
            field_simp [hp.ne']
      simp only [hpx, ↓reduceIte]
      rw [hlog_pq]
      have hrhs :
          P.mass x * (Real.sqrt (Q.mass x / P.mass x) / bhattacharyya P Q - 1) =
            Real.sqrt (P.mass x * Q.mass x) / bhattacharyya P Q - P.mass x := by
        rw [mul_sub, mul_one, ← mul_div_assoc, hsqrt_id]
      rw [hrhs] at hmul
      linarith
  have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hpoint x
  have hlhs_sum :
      (∑ x : X,
        (-(1 / 2) * (if P.mass x = 0 then 0 else P.mass x * Real.log (P.mass x / Q.mass x)) -
          P.mass x * Real.log (bhattacharyya P Q))) =
        -(1 / 2) * finiteKL P Q - Real.log (bhattacharyya P Q) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, P.total, one_mul]
    rfl
  have hrhs_sum :
      (∑ x : X, (Real.sqrt (P.mass x * Q.mass x) / bhattacharyya P Q - P.mass x)) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, P.total]
    change bhattacharyya P Q / bhattacharyya P Q - 1 = 0
    rw [div_self hBpos.ne', sub_self]
  rw [hlhs_sum, hrhs_sum] at hsum
  have hexp : Real.exp (-finiteKL P Q) ≤ (bhattacharyya P Q) ^ 2 := by
    have hlog2 : -finiteKL P Q ≤ Real.log ((bhattacharyya P Q) ^ 2) := by
      rw [Real.log_pow]
      push_cast
      linarith
    calc
      Real.exp (-finiteKL P Q) ≤ Real.exp (Real.log ((bhattacharyya P Q) ^ 2)) :=
        Real.exp_le_exp.mpr hlog2
      _ = (bhattacharyya P Q) ^ 2 := Real.exp_log (sq_pos_of_pos hBpos)
  have hhalf := one_sub_tv_ge_half_bc_sq P Q
  linarith

end FiniteModulus

section DFEResolutionFloor

private noncomputable def expTaylorRem (n : ℕ) (x : ℝ) : ℝ :=
  Real.exp x - ∑ j ∈ Finset.range n, x ^ j / (j.factorial : ℝ)

private theorem hasDerivAt_expTaylorRem_succ (n : ℕ) (x : ℝ) :
    HasDerivAt (expTaylorRem (n + 1)) (expTaylorRem n x) x := by
  unfold expTaylorRem
  have hsum :
      HasDerivAt (fun y : ℝ => ∑ j ∈ Finset.range (n + 1), y ^ j / (j.factorial : ℝ))
        (∑ j ∈ Finset.range n, x ^ j / (j.factorial : ℝ)) x := by
    have hsplit :
        (fun y : ℝ => ∑ j ∈ Finset.range (n + 1), y ^ j / (j.factorial : ℝ)) =
          (fun y : ℝ => (1 : ℝ) + ∑ j ∈ Finset.range n,
            y ^ (j + 1) / ((j + 1).factorial : ℝ)) := by
      ext y
      rw [Finset.sum_range_succ']
      simp [add_comm]
    rw [hsplit]
    have htail :
        HasDerivAt
          (fun y : ℝ => ∑ j ∈ Finset.range n, y ^ (j + 1) / ((j + 1).factorial : ℝ))
          (∑ j ∈ Finset.range n, x ^ j / (j.factorial : ℝ)) x := by
      have hterm :
          ∀ j ∈ Finset.range n,
            HasDerivAt (fun y : ℝ => y ^ (j + 1) / ((j + 1).factorial : ℝ))
              (x ^ j / (j.factorial : ℝ)) x := by
        intro j _
        have hp := (hasDerivAt_pow (j + 1) x).div_const (((j + 1).factorial : ℝ))
        convert hp using 1
        rw [Nat.factorial_succ]
        push_cast
        have hj1 : ((j : ℝ) + 1) ≠ 0 := by positivity
        have hjf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
        field_simp [hj1, hjf]
      simpa using HasDerivAt.fun_sum hterm
    exact htail.const_add (1 : ℝ)
  exact (Real.hasDerivAt_exp x).sub hsum

private theorem expTaylorRem_succ_zero (n : ℕ) : expTaylorRem (n + 1) 0 = 0 := by
  unfold expTaylorRem
  rw [Finset.sum_range_succ']
  simp

private theorem abs_expTaylorRem_le :
    ∀ (n : ℕ) {A x : ℝ}, 0 ≤ A → |x| ≤ A →
      |expTaylorRem n x| ≤ (|x| ^ n / (n.factorial : ℝ)) * Real.exp A
  | 0, A, x, _, hx => by
    unfold expTaylorRem
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, one_mul, abs_of_pos (Real.exp_pos x)]
    exact Real.exp_le_exp.mpr ((le_abs_self x).trans hx)
  | n + 1, A, x, hA, hx => by
    have hsign :
        ∀ (s : ℝ), |s| = 1 → ∀ t ∈ Set.Icc (0 : ℝ) A,
          |expTaylorRem (n + 1) (s * t)| ≤
            (t ^ (n + 1) / ((n + 1).factorial : ℝ)) * Real.exp A := by
      intro s hs t ht
      let gPos : ℝ → ℝ := fun τ =>
        (τ ^ (n + 1) / ((n + 1).factorial : ℝ)) * Real.exp A - expTaylorRem (n + 1) (s * τ)
      let gNeg : ℝ → ℝ := fun τ =>
        (τ ^ (n + 1) / ((n + 1).factorial : ℝ)) * Real.exp A + expTaylorRem (n + 1) (s * τ)
      have hterm_deriv :
          ∀ τ : ℝ,
            HasDerivAt (fun u : ℝ => (u ^ (n + 1) / ((n + 1).factorial : ℝ)) * Real.exp A)
              ((τ ^ n / (n.factorial : ℝ)) * Real.exp A) τ := by
        intro τ
        have h1 := ((hasDerivAt_pow (n + 1) τ).div_const (((n + 1).factorial : ℝ))).mul_const
          (Real.exp A)
        convert h1 using 1
        rw [Nat.factorial_succ]
        push_cast
        have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
        have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        field_simp [hn1, hnf]
      have hrem_deriv :
          ∀ τ : ℝ,
            HasDerivAt (fun u : ℝ => expTaylorRem (n + 1) (s * u))
              (expTaylorRem n (s * τ) * s) τ := by
        intro τ
        have hlin : HasDerivAt (fun u : ℝ => s * u) s τ := by
          simpa using (hasDerivAt_id τ).const_mul s
        exact (hasDerivAt_expTaylorRem_succ n (s * τ)).comp τ hlin
      have hIH_step :
          ∀ τ ∈ Set.Icc (0 : ℝ) A,
            |expTaylorRem n (s * τ) * s| ≤ (τ ^ n / (n.factorial : ℝ)) * Real.exp A := by
        intro τ hτ
        have hst : |s * τ| = τ := by
          rw [abs_mul, hs, one_mul, abs_of_nonneg hτ.1]
        have hbound := abs_expTaylorRem_le n hA (hst.le.trans hτ.2)
        rw [hst] at hbound
        rw [abs_mul, hs, mul_one]
        exact hbound
      have hgPos_deriv :
          ∀ τ : ℝ,
            HasDerivAt gPos
              ((τ ^ n / (n.factorial : ℝ)) * Real.exp A - expTaylorRem n (s * τ) * s) τ :=
        fun τ => (hterm_deriv τ).sub (hrem_deriv τ)
      have hgNeg_deriv :
          ∀ τ : ℝ,
            HasDerivAt gNeg
              ((τ ^ n / (n.factorial : ℝ)) * Real.exp A + expTaylorRem n (s * τ) * s) τ :=
        fun τ => (hterm_deriv τ).add (hrem_deriv τ)
      have hmonoPos : MonotoneOn gPos (Set.Icc 0 A) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 A)
        · exact (continuous_iff_continuousAt.mpr
            fun τ => (hgPos_deriv τ).continuousAt).continuousOn
        · exact fun τ _ => (hgPos_deriv τ).differentiableAt.differentiableWithinAt
        · intro τ hτ
          rw [(hgPos_deriv τ).deriv]
          have hbound := (abs_le.mp (hIH_step τ (interior_subset hτ))).2
          linarith
      have hmonoNeg : MonotoneOn gNeg (Set.Icc 0 A) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 A)
        · exact (continuous_iff_continuousAt.mpr
            fun τ => (hgNeg_deriv τ).continuousAt).continuousOn
        · exact fun τ _ => (hgNeg_deriv τ).differentiableAt.differentiableWithinAt
        · intro τ hτ
          rw [(hgNeg_deriv τ).deriv]
          have hbound := (abs_le.mp (hIH_step τ (interior_subset hτ))).1
          linarith
      have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) A := Set.left_mem_Icc.mpr hA
      have hgPos0 : gPos 0 = 0 := by
        simp [gPos, expTaylorRem_succ_zero]
      have hgNeg0 : gNeg 0 = 0 := by
        simp [gNeg, expTaylorRem_succ_zero]
      have hpos_le : 0 ≤ gPos t := by
        rw [← hgPos0]
        exact hmonoPos h0mem ht ht.1
      have hneg_le : 0 ≤ gNeg t := by
        rw [← hgNeg0]
        exact hmonoNeg h0mem ht ht.1
      exact abs_le.mpr ⟨by linarith [hneg_le], by linarith [hpos_le]⟩
    by_cases hx0 : 0 ≤ x
    · have ht : x ∈ Set.Icc (0 : ℝ) A := ⟨hx0, (le_abs_self x).trans hx⟩
      have h1 := hsign 1 (by norm_num) x ht
      simpa [abs_of_nonneg hx0] using h1
    · push Not at hx0
      have ht : -x ∈ Set.Icc (0 : ℝ) A := ⟨by linarith, by rw [← abs_of_neg hx0]; exact hx⟩
      have h1 := hsign (-1) (by norm_num) (-x) ht
      simpa [abs_of_neg hx0] using h1

theorem exp_sub_taylor_abs_le {A x : ℝ} (hA : 0 ≤ A) (hx : |x| ≤ A) (k : ℕ) :
    |Real.exp x - ∑ j ∈ Finset.range (k + 1), x ^ j / (j.factorial : ℝ)| ≤
      (|x| ^ (k + 1) / ((k + 1).factorial : ℝ)) * Real.exp A :=
  abs_expTaylorRem_le (k + 1) hA hx

noncomputable def dfeResolutionConst (A : ℝ) : ℝ :=
  A / (2 * (Real.exp A - 1) * (1 + A) ^ 2 * Real.exp (2 * A))

theorem dfeResolutionConst_pos {A : ℝ} (hA : 0 < A) : 0 < dfeResolutionConst A := by
  unfold dfeResolutionConst
  have hexp : 0 < Real.exp A - 1 := by
    have h1 : (1 : ℝ) < Real.exp A := by
      simpa using Real.exp_lt_exp.mpr hA
    linarith
  positivity

noncomputable def poissonKL {m : ℕ} (μ ν : Fin m → ℝ) : ℝ :=
  ∑ i, (μ i * Real.log (μ i / ν i) - μ i + ν i)

theorem poissonKL_le_chisq {m : ℕ} (μ ν : Fin m → ℝ)
    (hμ : ∀ i, 0 < μ i) (hν : ∀ i, 0 < ν i) :
    poissonKL μ ν ≤ ∑ i, (μ i - ν i) ^ 2 / ν i := by
  unfold poissonKL
  apply Finset.sum_le_sum
  intro i _
  have hlog := Real.log_le_sub_one_of_pos (div_pos (hμ i) (hν i))
  have hmul := mul_le_mul_of_nonneg_left hlog (hμ i).le
  have halg : μ i * (μ i / ν i - 1) - μ i + ν i = (μ i - ν i) ^ 2 / ν i := by
    have hne : ν i ≠ 0 := (hν i).ne'
    field_simp [hne]
    ring
  linarith

theorem dfe_finite_data_resolution_floor {m : ℕ} {X : Type*} [Fintype X]
    (μ ν : Fin m → ℝ) (hμ : ∀ i, 0 < μ i) (hν : ∀ i, 0 < ν i)
    (P Q : Law X) (habs : ∀ x, P.mass x ≠ 0 → 0 < Q.mass x)
    (hKL : finiteKL P Q ≤ poissonKL μ ν)
    (φ : X → ℝ) (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1)
    {A θ : ℝ} {k : ℕ} (hA : 0 < A)
    (hchisq : ∑ i, (μ i - ν i) ^ 2 / ν i ≤
      θ / (dfeResolutionConst A * (((k + 1).factorial : ℝ) / A ^ (k + 1)) ^ 2))
    (hθ : θ ≤ dfeResolutionConst A * (((k + 1).factorial : ℝ) / A ^ (k + 1)) ^ 2) :
    poissonKL μ ν ≤ 1 ∧ Real.exp (-1) / 2 ≤ rejection Q φ + (1 - rejection P φ) := by
  have hcpos : 0 < dfeResolutionConst A := dfeResolutionConst_pos hA
  have hfac : 0 < ((k + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (k + 1))
  have hpow : 0 < A ^ (k + 1) := pow_pos hA (k + 1)
  have hCpos : 0 < dfeResolutionConst A * (((k + 1).factorial : ℝ) / A ^ (k + 1)) ^ 2 := by
    positivity
  have hKL1 : poissonKL μ ν ≤ 1 := by
    calc
      poissonKL μ ν ≤ ∑ i, (μ i - ν i) ^ 2 / ν i := poissonKL_le_chisq μ ν hμ hν
      _ ≤ θ / (dfeResolutionConst A * (((k + 1).factorial : ℝ) / A ^ (k + 1)) ^ 2) := hchisq
      _ ≤ 1 := (div_le_one hCpos).mpr hθ
  refine ⟨hKL1, ?_⟩
  have hPQL : finiteKL P Q ≤ 1 := hKL.trans hKL1
  have hexp : Real.exp (-1) ≤ Real.exp (-finiteKL P Q) :=
    Real.exp_le_exp.mpr (by linarith)
  have hbh := bretagnolle_huber_finite P Q habs
  have hlc := leCam_two_point_error_sum P Q φ hφ
  linarith

theorem dfe_moment_match_remainder_sq_le {S : Type*} [Fintype S]
    (ρ₁ ρ₂ : Law S) (γ : S → ℝ) {A t : ℝ} {k : ℕ}
    (hA : 0 ≤ A) (hγ : ∀ s, |γ s| ≤ A) (ht : |t| ≤ 1)
    (hmom : ∀ j ≤ k, ∑ s, ρ₁.mass s * (γ s) ^ j = ∑ s, ρ₂.mass s * (γ s) ^ j) :
    ((∑ s, ρ₁.mass s * Real.exp (t * γ s)) - (∑ s, ρ₂.mass s * Real.exp (t * γ s))) ^ 2 ≤
      4 * Real.exp (2 * A) * (A ^ (k + 1) / ((k + 1).factorial : ℝ)) ^ 2 := by
  let T : ℝ → ℝ := fun x => ∑ j ∈ Finset.range (k + 1), x ^ j / (j.factorial : ℝ)
  have hT_eq : ∑ s, ρ₁.mass s * T (t * γ s) = ∑ s, ρ₂.mass s * T (t * γ s) := by
    have hrew : ∀ ρ : Law S,
        ∑ s, ρ.mass s * T (t * γ s) =
          ∑ j ∈ Finset.range (k + 1),
            (t ^ j / (j.factorial : ℝ)) * (∑ s, ρ.mass s * (γ s) ^ j) := by
      intro ρ
      simp only [T, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro s _
      rw [mul_pow]
      ring
    rw [hrew ρ₁, hrew ρ₂]
    apply Finset.sum_congr rfl
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [hmom j hjk]
  have hrem_bound :
      ∀ ρ : Law S,
        |∑ s, ρ.mass s * (Real.exp (t * γ s) - T (t * γ s))| ≤
          (A ^ (k + 1) / ((k + 1).factorial : ℝ)) * Real.exp A := by
    intro ρ
    calc
      |∑ s, ρ.mass s * (Real.exp (t * γ s) - T (t * γ s))|
          ≤ ∑ s, |ρ.mass s * (Real.exp (t * γ s) - T (t * γ s))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ s, ρ.mass s * ((A ^ (k + 1) / ((k + 1).factorial : ℝ)) * Real.exp A) := by
        apply Finset.sum_le_sum
        intro s _
        rw [abs_mul, abs_of_nonneg (ρ.nonneg s)]
        apply mul_le_mul_of_nonneg_left _ (ρ.nonneg s)
        have htγ : |t * γ s| ≤ A := by
          calc
            |t * γ s| = |t| * |γ s| := abs_mul t (γ s)
            _ ≤ 1 * A := mul_le_mul ht (hγ s) (abs_nonneg _) zero_le_one
            _ = A := one_mul A
        have h1 := exp_sub_taylor_abs_le hA htγ k
        have hpow : |t * γ s| ^ (k + 1) ≤ A ^ (k + 1) :=
          pow_le_pow_left₀ (abs_nonneg _) htγ (k + 1)
        have h2 :
            (|t * γ s| ^ (k + 1) / ((k + 1).factorial : ℝ)) * Real.exp A ≤
              (A ^ (k + 1) / ((k + 1).factorial : ℝ)) * Real.exp A := by
          gcongr
        exact h1.trans h2
      _ = (A ^ (k + 1) / ((k + 1).factorial : ℝ)) * Real.exp A := by
        rw [← Finset.sum_mul, ρ.total, one_mul]
  have hdiff :
      (∑ s, ρ₁.mass s * Real.exp (t * γ s)) - (∑ s, ρ₂.mass s * Real.exp (t * γ s)) =
        (∑ s, ρ₁.mass s * (Real.exp (t * γ s) - T (t * γ s))) -
        (∑ s, ρ₂.mass s * (Real.exp (t * γ s) - T (t * γ s))) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    linarith
  have habs :
      |(∑ s, ρ₁.mass s * Real.exp (t * γ s)) - (∑ s, ρ₂.mass s * Real.exp (t * γ s))| ≤
        2 * ((A ^ (k + 1) / ((k + 1).factorial : ℝ)) * Real.exp A) := by
    rw [hdiff]
    have htri := abs_sub
      (∑ s, ρ₁.mass s * (Real.exp (t * γ s) - T (t * γ s)))
      (∑ s, ρ₂.mass s * (Real.exp (t * γ s) - T (t * γ s)))
    have h1 := hrem_bound ρ₁
    have h2 := hrem_bound ρ₂
    linarith
  have hnonneg : 0 ≤ 2 * ((A ^ (k + 1) / ((k + 1).factorial : ℝ)) * Real.exp A) := by
    positivity
  have hsq :
      ((∑ s, ρ₁.mass s * Real.exp (t * γ s)) - (∑ s, ρ₂.mass s * Real.exp (t * γ s))) ^ 2 ≤
        (2 * ((A ^ (k + 1) / ((k + 1).factorial : ℝ)) * Real.exp A)) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hexp2 : Real.exp (2 * A) = (Real.exp A) ^ 2 := by
    rw [two_mul, Real.exp_add, sq]
  rw [hexp2]
  linarith

end DFEResolutionFloor

end Rhone.Statistics.EValues
