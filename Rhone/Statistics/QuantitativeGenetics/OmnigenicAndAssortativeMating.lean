/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Statistics.QuantitativeGenetics.PolygenicSelectionTests

/-! # Omnigenic architecture, assortative-mating phantom r_g, and linked Bulmer deviations -/

@[expose] public section

open Filter Finset
open scoped BigOperators Topology

namespace Rhone.Statistics.QuantitativeGenetics.Omnigenic

section OmnigenicArchitecture

structure OmnigenicModel (Mc Mp : ℕ) where
  γ : Fin Mc → ℝ
  W : Fin Mc → Fin Mp → ℝ
  varCis : Fin Mc → ℝ
  varPeriph : Fin Mp → ℝ
  varEnv : ℝ
  varCis_nonneg : ∀ j, 0 ≤ varCis j
  varPeriph_nonneg : ∀ k, 0 ≤ varPeriph k
  varEnv_nonneg : 0 ≤ varEnv

noncomputable def OmnigenicModel.coreExpr {Mc Mp : ℕ} (M : OmnigenicModel Mc Mp)
    (c : Fin Mc → ℝ) (P : Fin Mp → ℝ) (j : Fin Mc) : ℝ :=
  c j + ∑ k : Fin Mp, M.W j k * P k

noncomputable def OmnigenicModel.traitValue {Mc Mp : ℕ} (M : OmnigenicModel Mc Mp)
    (c : Fin Mc → ℝ) (P : Fin Mp → ℝ) (ε : ℝ) : ℝ :=
  ∑ j : Fin Mc, M.γ j * M.coreExpr c P j + ε

noncomputable def OmnigenicModel.transEffect {Mc Mp : ℕ} (M : OmnigenicModel Mc Mp)
    (k : Fin Mp) : ℝ :=
  ∑ j : Fin Mc, M.γ j * M.W j k

noncomputable def OmnigenicModel.cisTrait {Mc Mp : ℕ} (M : OmnigenicModel Mc Mp)
    (c : Fin Mc → ℝ) : ℝ :=
  ∑ j : Fin Mc, M.γ j * c j

noncomputable def OmnigenicModel.transTrait {Mc Mp : ℕ} (M : OmnigenicModel Mc Mp)
    (P : Fin Mp → ℝ) : ℝ :=
  ∑ k : Fin Mp, M.transEffect k * P k

noncomputable def OmnigenicModel.cisLocusVar {Mc Mp : ℕ} (M : OmnigenicModel Mc Mp)
    (j : Fin Mc) : ℝ :=
  (M.γ j) ^ 2 * M.varCis j

noncomputable def OmnigenicModel.transLocusVar {Mc Mp : ℕ} (M : OmnigenicModel Mc Mp)
    (k : Fin Mp) : ℝ :=
  (M.transEffect k) ^ 2 * M.varPeriph k

noncomputable def OmnigenicModel.cisVar {Mc Mp : ℕ} (M : OmnigenicModel Mc Mp) : ℝ :=
  ∑ j : Fin Mc, M.cisLocusVar j

noncomputable def OmnigenicModel.transVar {Mc Mp : ℕ} (M : OmnigenicModel Mc Mp) : ℝ :=
  ∑ k : Fin Mp, M.transLocusVar k

noncomputable def OmnigenicModel.geneticVar {Mc Mp : ℕ} (M : OmnigenicModel Mc Mp) : ℝ :=
  M.cisVar + M.transVar

noncomputable def OmnigenicModel.phenoVar {Mc Mp : ℕ} (M : OmnigenicModel Mc Mp) : ℝ :=
  M.geneticVar + M.varEnv

noncomputable def OmnigenicModel.heritability {Mc Mp : ℕ} (M : OmnigenicModel Mc Mp) : ℝ :=
  M.geneticVar / M.phenoVar

noncomputable def OmnigenicModel.cisHeritability {Mc Mp : ℕ} (M : OmnigenicModel Mc Mp) : ℝ :=
  M.cisVar / M.phenoVar

noncomputable def OmnigenicModel.transHeritability {Mc Mp : ℕ} (M : OmnigenicModel Mc Mp) : ℝ :=
  M.transVar / M.phenoVar

noncomputable def OmnigenicModel.transShare {Mc Mp : ℕ} (M : OmnigenicModel Mc Mp) : ℝ :=
  M.transVar / M.geneticVar

noncomputable def OmnigenicModel.periphLocusShare {Mc Mp : ℕ} (M : OmnigenicModel Mc Mp)
    (k : Fin Mp) : ℝ :=
  M.transLocusVar k / M.geneticVar

theorem omnigenic_trait_decomp {Mc Mp : ℕ} (M : OmnigenicModel Mc Mp)
    (c : Fin Mc → ℝ) (P : Fin Mp → ℝ) (ε : ℝ) :
    M.traitValue c P ε = M.cisTrait c + M.transTrait P + ε := by
  unfold OmnigenicModel.traitValue OmnigenicModel.coreExpr
    OmnigenicModel.cisTrait OmnigenicModel.transTrait OmnigenicModel.transEffect
  have hsum :
      ∑ j : Fin Mc, M.γ j * (c j + ∑ k : Fin Mp, M.W j k * P k) =
        (∑ j : Fin Mc, M.γ j * c j) +
          ∑ k : Fin Mp, (∑ j : Fin Mc, M.γ j * M.W j k) * P k := by
    calc
      ∑ j : Fin Mc, M.γ j * (c j + ∑ k : Fin Mp, M.W j k * P k)
          = ∑ j : Fin Mc, (M.γ j * c j + M.γ j * ∑ k : Fin Mp, M.W j k * P k) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              ring
      _ = (∑ j : Fin Mc, M.γ j * c j) +
            ∑ j : Fin Mc, M.γ j * ∑ k : Fin Mp, M.W j k * P k := by
              rw [Finset.sum_add_distrib]
      _ = (∑ j : Fin Mc, M.γ j * c j) +
            ∑ j : Fin Mc, ∑ k : Fin Mp, M.γ j * M.W j k * P k := by
              congr 1
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              ring
      _ = (∑ j : Fin Mc, M.γ j * c j) +
            ∑ k : Fin Mp, ∑ j : Fin Mc, M.γ j * M.W j k * P k := by
              congr 1
              exact Finset.sum_comm
      _ = (∑ j : Fin Mc, M.γ j * c j) +
            ∑ k : Fin Mp, (∑ j : Fin Mc, M.γ j * M.W j k) * P k := by
              congr 1
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.sum_mul]
  rw [hsum]

theorem OmnigenicModel.cisLocusVar_nonneg {Mc Mp : ℕ} (M : OmnigenicModel Mc Mp)
    (j : Fin Mc) :
    0 ≤ M.cisLocusVar j := by
  exact mul_nonneg (sq_nonneg _) (M.varCis_nonneg j)

theorem OmnigenicModel.transLocusVar_nonneg {Mc Mp : ℕ} (M : OmnigenicModel Mc Mp)
    (k : Fin Mp) :
    0 ≤ M.transLocusVar k := by
  exact mul_nonneg (sq_nonneg _) (M.varPeriph_nonneg k)

theorem OmnigenicModel.cisVar_nonneg {Mc Mp : ℕ} (M : OmnigenicModel Mc Mp) :
    0 ≤ M.cisVar := by
  exact Finset.sum_nonneg fun j _ => M.cisLocusVar_nonneg j

theorem OmnigenicModel.transVar_nonneg {Mc Mp : ℕ} (M : OmnigenicModel Mc Mp) :
    0 ≤ M.transVar := by
  exact Finset.sum_nonneg fun k _ => M.transLocusVar_nonneg k

theorem OmnigenicModel.geneticVar_nonneg {Mc Mp : ℕ} (M : OmnigenicModel Mc Mp) :
    0 ≤ M.geneticVar := by
  exact add_nonneg M.cisVar_nonneg M.transVar_nonneg

theorem OmnigenicModel.phenoVar_nonneg {Mc Mp : ℕ} (M : OmnigenicModel Mc Mp) :
    0 ≤ M.phenoVar := by
  exact add_nonneg M.geneticVar_nonneg M.varEnv_nonneg

structure UncorrelatedOmnigenicSample {Mc Mp : ℕ} (M : OmnigenicModel Mc Mp) (N : ℕ) where
  w : Fin N → ℝ
  c : Fin N → Fin Mc → ℝ
  P : Fin N → Fin Mp → ℝ
  ε : Fin N → ℝ
  w_nonneg : ∀ n, 0 ≤ w n
  w_sum_one : ∑ n : Fin N, w n = 1
  c_mean_zero : ∀ j, ∑ n : Fin N, w n * c n j = 0
  P_mean_zero : ∀ k, ∑ n : Fin N, w n * P n k = 0
  ε_mean_zero : ∑ n : Fin N, w n * ε n = 0
  c_cov : ∀ j₁ j₂, ∑ n : Fin N, w n * c n j₁ * c n j₂ = if j₁ = j₂ then M.varCis j₁ else 0
  P_cov : ∀ k₁ k₂, ∑ n : Fin N, w n * P n k₁ * P n k₂ = if k₁ = k₂ then M.varPeriph k₁ else 0
  ε_var : ∑ n : Fin N, w n * (ε n) ^ 2 = M.varEnv
  cP_uncorr : ∀ j k, ∑ n : Fin N, w n * c n j * P n k = 0
  cε_uncorr : ∀ j, ∑ n : Fin N, w n * c n j * ε n = 0
  Pε_uncorr : ∀ k, ∑ n : Fin N, w n * P n k * ε n = 0

theorem omnigenic_sample_trait_mean_zero {Mc Mp N : ℕ} (M : OmnigenicModel Mc Mp)
    (S : UncorrelatedOmnigenicSample M N) :
    ∑ n : Fin N, S.w n * M.traitValue (S.c n) (S.P n) (S.ε n) = 0 := by
  simp_rw [omnigenic_trait_decomp]
  have hcis : ∑ n : Fin N, S.w n * M.cisTrait (S.c n) = 0 := by
    unfold OmnigenicModel.cisTrait
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    calc
      ∑ n : Fin N, S.w n * (M.γ j * S.c n j)
          = M.γ j * ∑ n : Fin N, S.w n * S.c n j := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun n _ => ?_
              ring
      _ = 0 := by rw [S.c_mean_zero j, mul_zero]
  have htrans : ∑ n : Fin N, S.w n * M.transTrait (S.P n) = 0 := by
    unfold OmnigenicModel.transTrait
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    calc
      ∑ n : Fin N, S.w n * (M.transEffect k * S.P n k)
          = M.transEffect k * ∑ n : Fin N, S.w n * S.P n k := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun n _ => ?_
              ring
      _ = 0 := by rw [S.P_mean_zero k, mul_zero]
  calc
    ∑ n : Fin N, S.w n * (M.cisTrait (S.c n) + M.transTrait (S.P n) + S.ε n)
        = (∑ n : Fin N, S.w n * M.cisTrait (S.c n)) +
            (∑ n : Fin N, S.w n * M.transTrait (S.P n)) +
            ∑ n : Fin N, S.w n * S.ε n := by
            simp_rw [mul_add, Finset.sum_add_distrib]
    _ = 0 := by rw [hcis, htrans, S.ε_mean_zero]; ring

theorem omnigenic_sample_cisTrait_var {Mc Mp N : ℕ} (M : OmnigenicModel Mc Mp)
    (S : UncorrelatedOmnigenicSample M N) :
    ∑ n : Fin N, S.w n * (M.cisTrait (S.c n)) ^ 2 = M.cisVar := by
  unfold OmnigenicModel.cisTrait OmnigenicModel.cisVar OmnigenicModel.cisLocusVar
  have hsq : ∀ n : Fin N,
      S.w n * (∑ j : Fin Mc, M.γ j * S.c n j) ^ 2 =
        ∑ j₁ : Fin Mc, ∑ j₂ : Fin Mc,
          M.γ j₁ * M.γ j₂ * (S.w n * S.c n j₁ * S.c n j₂) := by
    intro n
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₂ _ => ?_
    ring
  simp_rw [hsq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j₁ _ => ?_
  rw [Finset.sum_comm]
  have hinner : ∀ j₂ : Fin Mc,
      ∑ n : Fin N, M.γ j₁ * M.γ j₂ * (S.w n * S.c n j₁ * S.c n j₂) =
        M.γ j₁ * M.γ j₂ * (if j₁ = j₂ then M.varCis j₁ else 0) := by
    intro j₂
    rw [← Finset.mul_sum, S.c_cov j₁ j₂]
  simp_rw [hinner, mul_ite, mul_zero]
  simp [sq]

theorem omnigenic_sample_transTrait_var {Mc Mp N : ℕ} (M : OmnigenicModel Mc Mp)
    (S : UncorrelatedOmnigenicSample M N) :
    ∑ n : Fin N, S.w n * (M.transTrait (S.P n)) ^ 2 = M.transVar := by
  unfold OmnigenicModel.transTrait OmnigenicModel.transVar OmnigenicModel.transLocusVar
  have hsq : ∀ n : Fin N,
      S.w n * (∑ k : Fin Mp, M.transEffect k * S.P n k) ^ 2 =
        ∑ k₁ : Fin Mp, ∑ k₂ : Fin Mp,
          M.transEffect k₁ * M.transEffect k₂ * (S.w n * S.P n k₁ * S.P n k₂) := by
    intro n
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₂ _ => ?_
    ring
  simp_rw [hsq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k₁ _ => ?_
  rw [Finset.sum_comm]
  have hinner : ∀ k₂ : Fin Mp,
      ∑ n : Fin N,
          M.transEffect k₁ * M.transEffect k₂ * (S.w n * S.P n k₁ * S.P n k₂) =
        M.transEffect k₁ * M.transEffect k₂ * (if k₁ = k₂ then M.varPeriph k₁ else 0) := by
    intro k₂
    rw [← Finset.mul_sum, S.P_cov k₁ k₂]
  simp_rw [hinner, mul_ite, mul_zero]
  simp [sq]

theorem omnigenic_sample_cis_trans_cov {Mc Mp N : ℕ} (M : OmnigenicModel Mc Mp)
    (S : UncorrelatedOmnigenicSample M N) :
    ∑ n : Fin N, S.w n * M.cisTrait (S.c n) * M.transTrait (S.P n) = 0 := by
  unfold OmnigenicModel.cisTrait OmnigenicModel.transTrait
  have hprod : ∀ n : Fin N,
      S.w n * (∑ j : Fin Mc, M.γ j * S.c n j) *
          (∑ k : Fin Mp, M.transEffect k * S.P n k) =
        ∑ j : Fin Mc, ∑ k : Fin Mp,
          M.γ j * M.transEffect k * (S.w n * S.c n j * S.P n k) := by
    intro n
    rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  simp_rw [hprod]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [← Finset.mul_sum, S.cP_uncorr j k, mul_zero]

theorem omnigenic_sample_genetic_env_cov {Mc Mp N : ℕ} (M : OmnigenicModel Mc Mp)
    (S : UncorrelatedOmnigenicSample M N) :
    ∑ n : Fin N, S.w n * (M.cisTrait (S.c n) + M.transTrait (S.P n)) * S.ε n = 0 := by
  have hcis : ∑ n : Fin N, S.w n * M.cisTrait (S.c n) * S.ε n = 0 := by
    unfold OmnigenicModel.cisTrait
    have hexp : ∀ n : Fin N,
        S.w n * (∑ j : Fin Mc, M.γ j * S.c n j) * S.ε n =
          ∑ j : Fin Mc, M.γ j * (S.w n * S.c n j * S.ε n) := by
      intro n
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.mul_sum, S.cε_uncorr j, mul_zero]
  have htrans : ∑ n : Fin N, S.w n * M.transTrait (S.P n) * S.ε n = 0 := by
    unfold OmnigenicModel.transTrait
    have hexp : ∀ n : Fin N,
        S.w n * (∑ k : Fin Mp, M.transEffect k * S.P n k) * S.ε n =
          ∑ k : Fin Mp, M.transEffect k * (S.w n * S.P n k * S.ε n) := by
      intro n
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [← Finset.mul_sum, S.Pε_uncorr k, mul_zero]
  calc
    ∑ n : Fin N, S.w n * (M.cisTrait (S.c n) + M.transTrait (S.P n)) * S.ε n
        = (∑ n : Fin N, S.w n * M.cisTrait (S.c n) * S.ε n) +
            ∑ n : Fin N, S.w n * M.transTrait (S.P n) * S.ε n := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun n _ => ?_
            ring
    _ = 0 := by rw [hcis, htrans, add_zero]

theorem omnigenic_exact_genetic_variance_from_uncorrelated {Mc Mp N : ℕ}
    (M : OmnigenicModel Mc Mp) (S : UncorrelatedOmnigenicSample M N) :
    ∑ n : Fin N, S.w n * (M.cisTrait (S.c n) + M.transTrait (S.P n)) ^ 2 = M.geneticVar := by
  unfold OmnigenicModel.geneticVar
  calc
    ∑ n : Fin N, S.w n * (M.cisTrait (S.c n) + M.transTrait (S.P n)) ^ 2
        = (∑ n : Fin N, S.w n * (M.cisTrait (S.c n)) ^ 2) +
            2 * (∑ n : Fin N, S.w n * M.cisTrait (S.c n) * M.transTrait (S.P n)) +
            ∑ n : Fin N, S.w n * (M.transTrait (S.P n)) ^ 2 := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun n _ => ?_
            ring
    _ = M.cisVar + M.transVar := by
            rw [omnigenic_sample_cisTrait_var M S, omnigenic_sample_cis_trans_cov M S,
              omnigenic_sample_transTrait_var M S]
            ring

theorem omnigenic_exact_variance_from_uncorrelated {Mc Mp N : ℕ}
    (M : OmnigenicModel Mc Mp) (S : UncorrelatedOmnigenicSample M N) :
    ∑ n : Fin N, S.w n * (M.traitValue (S.c n) (S.P n) (S.ε n)) ^ 2 = M.phenoVar := by
  unfold OmnigenicModel.phenoVar
  simp_rw [omnigenic_trait_decomp]
  calc
    ∑ n : Fin N, S.w n * (M.cisTrait (S.c n) + M.transTrait (S.P n) + S.ε n) ^ 2
        = (∑ n : Fin N, S.w n * (M.cisTrait (S.c n) + M.transTrait (S.P n)) ^ 2) +
            2 * (∑ n : Fin N,
              S.w n * (M.cisTrait (S.c n) + M.transTrait (S.P n)) * S.ε n) +
            ∑ n : Fin N, S.w n * (S.ε n) ^ 2 := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun n _ => ?_
            ring
    _ = M.geneticVar + M.varEnv := by
            rw [omnigenic_exact_genetic_variance_from_uncorrelated M S,
              omnigenic_sample_genetic_env_cov M S, S.ε_var]
            ring

theorem omnigenic_heritability_decomp {Mc Mp : ℕ} (M : OmnigenicModel Mc Mp) :
    M.geneticVar = M.cisVar + M.transVar ∧
      M.heritability = M.cisHeritability + M.transHeritability := by
  exact ⟨rfl, add_div M.cisVar M.transVar M.phenoVar⟩

theorem omnigenic_transShare_mem_Icc {Mc Mp : ℕ} (M : OmnigenicModel Mc Mp)
    (hG : 0 < M.geneticVar) :
    0 ≤ M.transShare ∧ M.transShare ≤ 1 := by
  refine ⟨div_nonneg M.transVar_nonneg hG.le, (div_le_one hG).mpr ?_⟩
  exact le_add_of_nonneg_left M.cisVar_nonneg

theorem omnigenic_peripheral_dominates_variance {Mc Mp : ℕ} (M : OmnigenicModel Mc Mp)
    (v_c v_p : ℝ)
    (hcis : ∀ j, M.cisLocusVar j ≤ v_c)
    (hperiph : ∀ k, v_p ≤ M.transLocusVar k)
    (hG : 0 < M.geneticVar)
    (hdom : (Mc : ℝ) * v_c < (Mp : ℝ) * v_p) :
    1 / 2 < M.transShare := by
  have hcis_le : M.cisVar ≤ (Mc : ℝ) * v_c := by
    calc
      M.cisVar = ∑ j : Fin Mc, M.cisLocusVar j := rfl
      _ ≤ ∑ _j : Fin Mc, v_c := Finset.sum_le_sum fun j _ => hcis j
      _ = (Mc : ℝ) * v_c := by simp
  have htrans_ge : (Mp : ℝ) * v_p ≤ M.transVar := by
    calc
      (Mp : ℝ) * v_p = ∑ _k : Fin Mp, v_p := by simp
      _ ≤ ∑ k : Fin Mp, M.transLocusVar k := Finset.sum_le_sum fun k _ => hperiph k
      _ = M.transVar := rfl
  unfold OmnigenicModel.transShare
  rw [lt_div_iff₀ hG]
  have hGeq : M.geneticVar = M.cisVar + M.transVar := rfl
  linarith

theorem omnigenic_uniform_peripheral_dominance {Mc Mp : ℕ} (M : OmnigenicModel Mc Mp)
    (v_c v_p : ℝ)
    (hcis : ∀ j, M.cisLocusVar j = v_c)
    (hperiph : ∀ k, M.transLocusVar k = v_p)
    (hG : 0 < M.geneticVar) :
    M.transShare = ((Mp : ℝ) * v_p) / ((Mc : ℝ) * v_c + (Mp : ℝ) * v_p) ∧
      (1 / 2 < M.transShare ↔ (Mc : ℝ) * v_c < (Mp : ℝ) * v_p) := by
  have hcis_eq : M.cisVar = (Mc : ℝ) * v_c := by
    unfold OmnigenicModel.cisVar
    simp [hcis]
  have htrans_eq : M.transVar = (Mp : ℝ) * v_p := by
    unfold OmnigenicModel.transVar
    simp [hperiph]
  have hG_eq : M.geneticVar = (Mc : ℝ) * v_c + (Mp : ℝ) * v_p := by
    unfold OmnigenicModel.geneticVar
    rw [hcis_eq, htrans_eq]
  refine ⟨?_, ?_⟩
  · unfold OmnigenicModel.transShare
    rw [htrans_eq, hG_eq]
  · unfold OmnigenicModel.transShare
    rw [lt_div_iff₀ hG, htrans_eq, hG_eq]
    constructor <;> intro h <;> linarith

theorem omnigenic_small_periph_dominates_large_core {Mc Mp : ℕ} (M : OmnigenicModel Mc Mp)
    (v_c v_p : ℝ)
    (hvp : 0 < v_p)
    (_hsmall : v_p < v_c)
    (hcis : ∀ j, M.cisLocusVar j ≤ v_c)
    (hperiph : ∀ k, v_p ≤ M.transLocusVar k)
    (hMp : 0 < Mp)
    (hcount : (Mc : ℝ) * (v_c / v_p) < (Mp : ℝ)) :
    1 / 2 < M.transShare := by
  have htrans_pos : 0 < M.transVar := by
    have hMp_pos : (0 : ℝ) < (Mp : ℝ) := Nat.cast_pos.mpr hMp
    have htrans_ge : (Mp : ℝ) * v_p ≤ M.transVar := by
      calc
        (Mp : ℝ) * v_p = ∑ _k : Fin Mp, v_p := by simp
        _ ≤ ∑ k : Fin Mp, M.transLocusVar k := Finset.sum_le_sum fun k _ => hperiph k
        _ = M.transVar := rfl
    exact lt_of_lt_of_le (mul_pos hMp_pos hvp) htrans_ge
  have hG : 0 < M.geneticVar := add_pos_of_nonneg_of_pos M.cisVar_nonneg htrans_pos
  have hdom : (Mc : ℝ) * v_c < (Mp : ℝ) * v_p := by
    have hmul : (Mc : ℝ) * (v_c / v_p) * v_p < (Mp : ℝ) * v_p :=
      mul_lt_mul_of_pos_right hcount hvp
    rwa [mul_assoc, div_mul_cancel₀ v_c hvp.ne'] at hmul
  exact omnigenic_peripheral_dominates_variance M v_c v_p hcis hperiph hG hdom

theorem omnigenic_uniform_paradox_tendsto {Vcis vp : ℝ} (hVcis : 0 < Vcis) (hvp : 0 < vp) :
    Tendsto (fun Mp : ℕ => ((Mp : ℝ) * vp) / (Vcis + (Mp : ℝ) * vp)) atTop (𝓝 1) ∧
      Tendsto (fun Mp : ℕ => vp / (Vcis + (Mp : ℝ) * vp)) atTop (𝓝 0) := by
  have hdenom : Tendsto (fun Mp : ℕ => Vcis + (Mp : ℝ) * vp) atTop atTop := by
    have hmul : Tendsto (fun Mp : ℕ => (Mp : ℝ) * vp) atTop atTop :=
      Filter.Tendsto.atTop_mul_const hvp tendsto_natCast_atTop_atTop
    simpa [add_comm] using Filter.Tendsto.atTop_add hmul tendsto_const_nhds
  have hperiph : Tendsto (fun Mp : ℕ => vp / (Vcis + (Mp : ℝ) * vp)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hdenom
  have hcis_zero : Tendsto (fun Mp : ℕ => Vcis / (Vcis + (Mp : ℝ) * vp)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hdenom
  have htrans :
      Tendsto (fun Mp : ℕ => ((Mp : ℝ) * vp) / (Vcis + (Mp : ℝ) * vp)) atTop (𝓝 1) := by
    have hsub :
        Tendsto (fun Mp : ℕ => 1 - Vcis / (Vcis + (Mp : ℝ) * vp)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hcis_zero
    refine hsub.congr fun Mp => ?_
    have hpos : 0 < Vcis + (Mp : ℝ) * vp := by positivity
    field_simp [hpos.ne']
    ring
  exact ⟨htrans, hperiph⟩

theorem omnigenic_infinitesimal_peripheral_paradox {Mc : ℕ}
    (F : (Mp : ℕ) → OmnigenicModel Mc Mp)
    {Ccis vlo vhi : ℝ} (hCcis : 0 ≤ Ccis) (hvlo : 0 < vlo) (hlo_hi : vlo ≤ vhi)
    (hcis : ∀ Mp, (F Mp).cisVar ≤ Ccis)
    (hperiph : ∀ Mp k, vlo ≤ (F Mp).transLocusVar k ∧ (F Mp).transLocusVar k ≤ vhi) :
    Tendsto (fun Mp => (F Mp).transShare) atTop (𝓝 1) ∧
      Tendsto (fun Mp =>
        if h : 0 < Mp then
          Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩)
            (fun k => (F Mp).periphLocusShare k)
        else 0) atTop (𝓝 0) := by
  have hlin : Tendsto (fun Mp : ℕ => (Mp : ℝ) * vlo) atTop atTop :=
    Filter.Tendsto.atTop_mul_const hvlo tendsto_natCast_atTop_atTop
  have htrans_ge : ∀ Mp : ℕ, (Mp : ℝ) * vlo ≤ (F Mp).transVar := by
    intro Mp
    calc
      (Mp : ℝ) * vlo = ∑ _k : Fin Mp, vlo := by simp
      _ ≤ ∑ k : Fin Mp, (F Mp).transLocusVar k :=
          Finset.sum_le_sum fun k _ => (hperiph Mp k).1
      _ = (F Mp).transVar := rfl
  have hG_ge : ∀ Mp : ℕ, (Mp : ℝ) * vlo ≤ (F Mp).geneticVar := by
    intro Mp
    exact (htrans_ge Mp).trans (le_add_of_nonneg_left (F Mp).cisVar_nonneg)
  have htrans_lim : Tendsto (fun Mp => (F Mp).transShare) atTop (𝓝 1) := by
    have hlow_lim : Tendsto (fun Mp : ℕ => 1 - Ccis / ((Mp : ℝ) * vlo)) atTop (𝓝 1) := by
      have hzero : Tendsto (fun Mp : ℕ => Ccis / ((Mp : ℝ) * vlo)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hlin
      simpa using tendsto_const_nhds.sub hzero
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with Mp hMp
      have hMp_pos : (0 : ℝ) < (Mp : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hMp)
      have hden_pos : 0 < (Mp : ℝ) * vlo := mul_pos hMp_pos hvlo
      have hG_pos : 0 < (F Mp).geneticVar := lt_of_lt_of_le hden_pos (hG_ge Mp)
      have hratio : (F Mp).cisVar / (F Mp).geneticVar ≤ Ccis / ((Mp : ℝ) * vlo) :=
        div_le_div₀ hCcis (hcis Mp) hden_pos (hG_ge Mp)
      have hsplit : (F Mp).transShare = 1 - (F Mp).cisVar / (F Mp).geneticVar := by
        unfold OmnigenicModel.transShare OmnigenicModel.geneticVar
        have hne : (F Mp).cisVar + (F Mp).transVar ≠ 0 := hG_pos.ne'
        field_simp [hne]
        ring
      rw [hsplit]
      linarith
    · filter_upwards [eventually_ge_atTop 1] with Mp hMp
      have hMp_pos : (0 : ℝ) < (Mp : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hMp)
      have hG_pos : 0 < (F Mp).geneticVar := lt_of_lt_of_le (mul_pos hMp_pos hvlo) (hG_ge Mp)
      exact (omnigenic_transShare_mem_Icc (F Mp) hG_pos).2
  have hmax_lim :
      Tendsto (fun Mp =>
        if h : 0 < Mp then
          Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩)
            (fun k => (F Mp).periphLocusShare k)
        else 0) atTop (𝓝 0) := by
    have hup_lim : Tendsto (fun Mp : ℕ => vhi / ((Mp : ℝ) * vlo)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlin
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup_lim ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with Mp hMp
      have hpos : 0 < Mp := lt_of_lt_of_le Nat.zero_lt_one hMp
      rw [dite_eq_left hpos]
      have hG_pos : 0 < (F Mp).geneticVar :=
        lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr hpos) hvlo) (hG_ge Mp)
      have h0 : 0 ≤ (F Mp).periphLocusShare ⟨0, hpos⟩ :=
        div_nonneg ((F Mp).transLocusVar_nonneg ⟨0, hpos⟩) hG_pos.le
      exact h0.trans (Finset.le_sup' (fun k => (F Mp).periphLocusShare k) (Finset.mem_univ _))
    · filter_upwards [eventually_ge_atTop 1] with Mp hMp
      have hpos : 0 < Mp := lt_of_lt_of_le Nat.zero_lt_one hMp
      rw [dite_eq_left hpos]
      have hden_pos : 0 < (Mp : ℝ) * vlo := mul_pos (Nat.cast_pos.mpr hpos) hvlo
      refine Finset.sup'_le _ _ fun k _ => ?_
      unfold OmnigenicModel.periphLocusShare
      exact div_le_div₀ (hvlo.le.trans hlo_hi) (hperiph Mp k).2 hden_pos (hG_ge Mp)
  exact ⟨htrans_lim, hmax_lim⟩

end OmnigenicArchitecture

section BorderAssortativeMating

noncomputable def crossTraitCovStep (ρ h1 h2 VG1 VG2 C : ℝ) : ℝ :=
  (1 / 2) * C + (1 / 2) * ρ * h1 * h2 * Real.sqrt (VG1 * VG2)

noncomputable def crossTraitCovSeq (ρ h1 h2 VG1 VG2 C0 : ℝ) : ℕ → ℝ
  | 0 => C0
  | t + 1 => crossTraitCovStep ρ h1 h2 VG1 VG2 (crossTraitCovSeq ρ h1 h2 VG1 VG2 C0 t)

noncomputable def crossTraitEquilCov (ρ h1 h2 VG1 VG2 : ℝ) : ℝ :=
  ρ * h1 * h2 * Real.sqrt (VG1 * VG2)

def phantomRg (ρ h1 h2 : ℝ) : ℝ :=
  ρ * h1 * h2

theorem border_assortative_fixed_point (ρ h1 h2 VG1 VG2 : ℝ) :
    crossTraitCovStep ρ h1 h2 VG1 VG2 (crossTraitEquilCov ρ h1 h2 VG1 VG2) =
      crossTraitEquilCov ρ h1 h2 VG1 VG2 := by
  unfold crossTraitCovStep crossTraitEquilCov
  ring

theorem border_assortative_closed_form (ρ h1 h2 VG1 VG2 C0 : ℝ) (t : ℕ) :
    crossTraitCovSeq ρ h1 h2 VG1 VG2 C0 t =
      crossTraitEquilCov ρ h1 h2 VG1 VG2 +
        (1 / 2 : ℝ) ^ t * (C0 - crossTraitEquilCov ρ h1 h2 VG1 VG2) := by
  induction t with
  | zero =>
    simp [crossTraitCovSeq]
  | succ t ih =>
    simp only [crossTraitCovSeq, ih, crossTraitCovStep, crossTraitEquilCov, pow_succ]
    ring

theorem border_assortative_phantom_rg_eq {ρ h1 h2 VG1 VG2 : ℝ}
    (hVG1 : 0 < VG1) (hVG2 : 0 < VG2) :
    crossTraitEquilCov ρ h1 h2 VG1 VG2 / Real.sqrt (VG1 * VG2) = phantomRg ρ h1 h2 := by
  have hsq : Real.sqrt (VG1 * VG2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (mul_pos hVG1 hVG2))
  unfold crossTraitEquilCov phantomRg
  exact mul_div_cancel_right₀ _ hsq

theorem border_assortative_phantom_rg_pos {ρ h1 h2 : ℝ}
    (hh1 : 0 < h1) (hh2 : 0 < h2) (hρ : 0 < ρ) :
    0 < phantomRg ρ h1 h2 := by
  unfold phantomRg
  exact mul_pos (mul_pos hρ hh1) hh2

theorem border_assortative_phantom_rg_neg {ρ h1 h2 : ℝ}
    (hh1 : 0 < h1) (hh2 : 0 < h2) (hρ : ρ < 0) :
    phantomRg ρ h1 h2 < 0 := by
  unfold phantomRg
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hρ hh1) hh2

theorem border_assortative_phantom_rg_ne_zero {ρ h1 h2 : ℝ}
    (hh1 : 0 < h1) (hh2 : 0 < h2) (hρ : ρ ≠ 0) :
    phantomRg ρ h1 h2 ≠ 0 := by
  unfold phantomRg
  exact mul_ne_zero (mul_ne_zero hρ (ne_of_gt hh1)) (ne_of_gt hh2)

theorem border_assortative_dist (ρ h1 h2 VG1 VG2 C0 : ℝ) (t : ℕ) :
    |crossTraitCovSeq ρ h1 h2 VG1 VG2 C0 t - crossTraitEquilCov ρ h1 h2 VG1 VG2| =
      (1 / 2 : ℝ) ^ t * |C0 - crossTraitEquilCov ρ h1 h2 VG1 VG2| := by
  rw [border_assortative_closed_form, add_sub_cancel_left, abs_mul,
    abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) t)]

theorem border_assortative_tendsto (ρ h1 h2 VG1 VG2 C0 : ℝ) :
    Tendsto (crossTraitCovSeq ρ h1 h2 VG1 VG2 C0) atTop
      (𝓝 (crossTraitEquilCov ρ h1 h2 VG1 VG2)) := by
  have hfun : crossTraitCovSeq ρ h1 h2 VG1 VG2 C0 =
      fun t => crossTraitEquilCov ρ h1 h2 VG1 VG2 +
        (1 / 2 : ℝ) ^ t * (C0 - crossTraitEquilCov ρ h1 h2 VG1 VG2) := by
    funext t
    exact border_assortative_closed_form ρ h1 h2 VG1 VG2 C0 t
  rw [hfun]
  have hpow : Tendsto (fun t : ℕ => (1 / 2 : ℝ) ^ t) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hmul := hpow.mul_const (C0 - crossTraitEquilCov ρ h1 h2 VG1 VG2)
  have hadd := hmul.const_add (crossTraitEquilCov ρ h1 h2 VG1 VG2)
  simpa using hadd

theorem border_assortative_convergence (ρ h1 h2 VG1 VG2 C0 : ℝ) :
    (∀ t : ℕ,
      |crossTraitCovSeq ρ h1 h2 VG1 VG2 C0 t - crossTraitEquilCov ρ h1 h2 VG1 VG2| =
        (1 / 2 : ℝ) ^ t * |C0 - crossTraitEquilCov ρ h1 h2 VG1 VG2|) ∧
    Tendsto (crossTraitCovSeq ρ h1 h2 VG1 VG2 C0) atTop
      (𝓝 (crossTraitEquilCov ρ h1 h2 VG1 VG2)) :=
  ⟨border_assortative_dist ρ h1 h2 VG1 VG2 C0,
    border_assortative_tendsto ρ h1 h2 VG1 VG2 C0⟩

noncomputable def withinTraitEquilVar (V0 r hSq : ℝ) : ℝ :=
  V0 / (1 - r * hSq)

theorem withinTraitEquilVar_gt_random {V0 r hSq : ℝ}
    (hV0 : 0 < V0) (hr : 0 < r) (hhSq : 0 < hSq) (hlt : r * hSq < 1) :
    V0 < withinTraitEquilVar V0 r hSq := by
  unfold withinTraitEquilVar
  rw [lt_div_iff₀ (sub_pos.mpr hlt)]
  have hprod : 0 < V0 * (r * hSq) := mul_pos hV0 (mul_pos hr hhSq)
  linarith

def bivAmDet (r1 r2 ρ h1 h2 : ℝ) : ℝ :=
  (1 - r1 * h1 ^ 2) * (1 - r2 * h2 ^ 2) - (ρ * h1 * h2) ^ 2

noncomputable def bivAmEquilVar1 (V01 r1 r2 ρ h1 h2 : ℝ) : ℝ :=
  V01 * (1 - r2 * h2 ^ 2) / bivAmDet r1 r2 ρ h1 h2

noncomputable def bivAmEquilVar2 (V02 r1 r2 ρ h1 h2 : ℝ) : ℝ :=
  V02 * (1 - r1 * h1 ^ 2) / bivAmDet r1 r2 ρ h1 h2

noncomputable def bivAmEquilCov (V01 V02 r1 r2 ρ h1 h2 : ℝ) : ℝ :=
  Real.sqrt (V01 * V02) * (ρ * h1 * h2) / bivAmDet r1 r2 ρ h1 h2

noncomputable def withinTraitAmp (r1 r2 h1 h2 : ℝ) : ℝ :=
  1 - Real.sqrt ((1 - r1 * h1 ^ 2) * (1 - r2 * h2 ^ 2))

noncomputable def jointAmCovStep (ρ r1 r2 h1 h2 VG1 VG2 C : ℝ) : ℝ :=
  ((1 + withinTraitAmp r1 r2 h1 h2) / 2) * C +
    (1 / 2) * ρ * h1 * h2 * Real.sqrt (VG1 * VG2)

noncomputable def jointAmCovSeq (ρ r1 r2 h1 h2 VG1 VG2 C0 : ℝ) : ℕ → ℝ
  | 0 => C0
  | t + 1 =>
    jointAmCovStep ρ r1 r2 h1 h2 VG1 VG2 (jointAmCovSeq ρ r1 r2 h1 h2 VG1 VG2 C0 t)

noncomputable def jointAmPhantomRg (ρ r1 r2 h1 h2 : ℝ) : ℝ :=
  (ρ * h1 * h2) / Real.sqrt ((1 - r1 * h1 ^ 2) * (1 - r2 * h2 ^ 2))

noncomputable def jointAmEquilCov (ρ r1 r2 h1 h2 VG1 VG2 : ℝ) : ℝ :=
  jointAmPhantomRg ρ r1 r2 h1 h2 * Real.sqrt (VG1 * VG2)

theorem bivAmDet_pos_of_psd {r1 r2 ρ h1 h2 : ℝ}
    (hh1_pos : 0 < h1) (hh1_le : h1 ≤ 1) (hh2_pos : 0 < h2) (hh2_le : h2 ≤ 1)
    (hr1 : r1 < 1) (hr2 : r2 < 1) (hpsd : ρ ^ 2 < (1 - r1) * (1 - r2)) :
    0 < 1 - r1 * h1 ^ 2 ∧ 0 < 1 - r2 * h2 ^ 2 ∧ 0 < bivAmDet r1 r2 ρ h1 h2 := by
  have hh1_sq_pos : 0 < h1 ^ 2 := sq_pos_of_pos hh1_pos
  have hh2_sq_pos : 0 < h2 ^ 2 := sq_pos_of_pos hh2_pos
  have hh1_sq_le : h1 ^ 2 ≤ 1 := by nlinarith
  have hh2_sq_le : h2 ^ 2 ≤ 1 := by nlinarith
  have h1m1 : 0 < 1 - r1 * h1 ^ 2 := by
    have : 1 - r1 * h1 ^ 2 = (1 - h1 ^ 2) + h1 ^ 2 * (1 - r1) := by ring
    nlinarith
  have h1m2 : 0 < 1 - r2 * h2 ^ 2 := by
    have : 1 - r2 * h2 ^ 2 = (1 - h2 ^ 2) + h2 ^ 2 * (1 - r2) := by ring
    nlinarith
  have hdecomp :
      bivAmDet r1 r2 ρ h1 h2 =
        (1 - h1 ^ 2) * (1 - h2 ^ 2) + (1 - h1 ^ 2) * h2 ^ 2 * (1 - r2) +
          (1 - h2 ^ 2) * h1 ^ 2 * (1 - r1) +
          h1 ^ 2 * h2 ^ 2 * ((1 - r1) * (1 - r2) - ρ ^ 2) := by
    unfold bivAmDet
    ring
  have ht1 : 0 ≤ (1 - h1 ^ 2) * (1 - h2 ^ 2) := mul_nonneg (by linarith) (by linarith)
  have ht2 : 0 ≤ (1 - h1 ^ 2) * h2 ^ 2 * (1 - r2) :=
    mul_nonneg (mul_nonneg (by linarith) hh2_sq_pos.le) (by linarith)
  have ht3 : 0 ≤ (1 - h2 ^ 2) * h1 ^ 2 * (1 - r1) :=
    mul_nonneg (mul_nonneg (by linarith) hh1_sq_pos.le) (by linarith)
  have ht4 : 0 < h1 ^ 2 * h2 ^ 2 * ((1 - r1) * (1 - r2) - ρ ^ 2) :=
    mul_pos (mul_pos hh1_sq_pos hh2_sq_pos) (sub_pos.mpr hpsd)
  exact ⟨h1m1, h1m2, by linarith⟩

theorem bivAm_matrix_fixed_point {V01 V02 r1 r2 ρ h1 h2 : ℝ}
    (hV01 : 0 < V01) (hV02 : 0 < V02) (hdet : bivAmDet r1 r2 ρ h1 h2 ≠ 0) :
    let V1 := bivAmEquilVar1 V01 r1 r2 ρ h1 h2
    let V2 := bivAmEquilVar2 V02 r1 r2 ρ h1 h2
    let C := bivAmEquilCov V01 V02 r1 r2 ρ h1 h2
    let a1 := r1 * h1 ^ 2
    let a2 := r2 * h2 ^ 2
    let b := ρ * h1 * h2
    V1 = (1 / 2) * V01 + (1 / 2) * V1 +
        (1 / 2) * (a1 * V1 + b * (Real.sqrt V01 / Real.sqrt V02) * C) ∧
    V2 = (1 / 2) * V02 + (1 / 2) * V2 +
        (1 / 2) * (a2 * V2 + b * (Real.sqrt V02 / Real.sqrt V01) * C) ∧
    C = (1 / 2) * C + (1 / 2) * (((a1 + a2) / 2) * C +
        (1 / 2) * b * ((Real.sqrt V02 / Real.sqrt V01) * V1 +
          (Real.sqrt V01 / Real.sqrt V02) * V2)) := by
  dsimp only
  have hs1 : Real.sqrt V01 ≠ 0 := (Real.sqrt_pos.mpr hV01).ne'
  have hs2 : Real.sqrt V02 ≠ 0 := (Real.sqrt_pos.mpr hV02).ne'
  have hsq1 : Real.sqrt V01 ^ 2 = V01 := Real.sq_sqrt hV01.le
  have hsq2 : Real.sqrt V02 ^ 2 = V02 := Real.sq_sqrt hV02.le
  have hmul : Real.sqrt (V01 * V02) = Real.sqrt V01 * Real.sqrt V02 := Real.sqrt_mul hV01.le V02
  unfold bivAmEquilVar1 bivAmEquilVar2 bivAmEquilCov
  rw [hmul]
  refine ⟨?_, ?_, ?_⟩
  · field_simp [hdet, hs2]
    unfold bivAmDet
    nlinarith [hsq1]
  · field_simp [hdet, hs1]
    unfold bivAmDet
    nlinarith [hsq2]
  · field_simp [hdet, hs1, hs2]
    rw [hsq1, hsq2]
    ring

theorem bivAm_reduces_to_withinTrait {V01 V02 r1 r2 h1 h2 : ℝ}
    (h1m : 1 - r1 * h1 ^ 2 ≠ 0) (h2m : 1 - r2 * h2 ^ 2 ≠ 0) :
    bivAmEquilVar1 V01 r1 r2 0 h1 h2 = withinTraitEquilVar V01 r1 (h1 ^ 2) ∧
    bivAmEquilVar2 V02 r1 r2 0 h1 h2 = withinTraitEquilVar V02 r2 (h2 ^ 2) ∧
    bivAmEquilCov V01 V02 r1 r2 0 h1 h2 = 0 := by
  unfold bivAmEquilVar1 bivAmEquilVar2 bivAmEquilCov bivAmDet withinTraitEquilVar
  refine ⟨?_, ?_, ?_⟩
  · field_simp [h1m, h2m]
    ring
  · field_simp [h1m, h2m]
    ring
  · simp

theorem bivAmEquilCorr_eq_jointAmPhantomRg {V01 V02 r1 r2 ρ h1 h2 : ℝ}
    (hV01 : 0 < V01) (hV02 : 0 < V02)
    (h1m : 0 < 1 - r1 * h1 ^ 2) (h2m : 0 < 1 - r2 * h2 ^ 2)
    (hdet : 0 < bivAmDet r1 r2 ρ h1 h2) :
    bivAmEquilCov V01 V02 r1 r2 ρ h1 h2 /
        Real.sqrt (bivAmEquilVar1 V01 r1 r2 ρ h1 h2 * bivAmEquilVar2 V02 r1 r2 ρ h1 h2) =
      jointAmPhantomRg ρ r1 r2 h1 h2 := by
  unfold bivAmEquilCov bivAmEquilVar1 bivAmEquilVar2 jointAmPhantomRg
  have hprod :
      V01 * (1 - r2 * h2 ^ 2) / bivAmDet r1 r2 ρ h1 h2 *
          (V02 * (1 - r1 * h1 ^ 2) / bivAmDet r1 r2 ρ h1 h2) =
        (V01 * V02) * ((1 - r1 * h1 ^ 2) * (1 - r2 * h2 ^ 2)) /
          (bivAmDet r1 r2 ρ h1 h2) ^ 2 := by
    ring
  rw [hprod, Real.sqrt_div (by positivity), Real.sqrt_sq hdet.le,
    Real.sqrt_mul (mul_pos hV01 hV02).le]
  have hsqV : Real.sqrt (V01 * V02) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hV01 hV02)).ne'
  have hsqA : Real.sqrt ((1 - r1 * h1 ^ 2) * (1 - r2 * h2 ^ 2)) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos h1m h2m)).ne'
  field_simp [hdet.ne', hsqV, hsqA]

theorem jointAmPhantomRg_abs_lt_one {ρ r1 r2 h1 h2 : ℝ}
    (hh1_pos : 0 < h1) (hh1_le : h1 ≤ 1) (hh2_pos : 0 < h2) (hh2_le : h2 ≤ 1)
    (hr1 : r1 < 1) (hr2 : r2 < 1) (hpsd : ρ ^ 2 < (1 - r1) * (1 - r2)) :
    |jointAmPhantomRg ρ r1 r2 h1 h2| < 1 := by
  obtain ⟨h1m, h2m, hdet⟩ := bivAmDet_pos_of_psd hh1_pos hh1_le hh2_pos hh2_le hr1 hr2 hpsd
  set D := Real.sqrt ((1 - r1 * h1 ^ 2) * (1 - r2 * h2 ^ 2))
  have hD_pos : 0 < D := Real.sqrt_pos.mpr (mul_pos h1m h2m)
  have hD_sq : D ^ 2 = (1 - r1 * h1 ^ 2) * (1 - r2 * h2 ^ 2) :=
    Real.sq_sqrt (mul_pos h1m h2m).le
  have hlt_sq : |ρ * h1 * h2| ^ 2 < D ^ 2 := by
    rw [sq_abs, hD_sq]
    unfold bivAmDet at hdet
    linarith
  have hlt : |ρ * h1 * h2| < D := by nlinarith [abs_nonneg (ρ * h1 * h2), hD_pos]
  unfold jointAmPhantomRg
  rw [abs_div, abs_of_pos hD_pos, div_lt_one hD_pos]
  exact hlt

theorem jointAm_reduces_to_pure_cross (ρ h1 h2 VG1 VG2 C : ℝ) :
    jointAmPhantomRg ρ 0 0 h1 h2 = phantomRg ρ h1 h2 ∧
    jointAmCovStep ρ 0 0 h1 h2 VG1 VG2 C = crossTraitCovStep ρ h1 h2 VG1 VG2 C := by
  unfold jointAmPhantomRg phantomRg jointAmCovStep crossTraitCovStep withinTraitAmp
  constructor <;> simp

theorem jointAm_fixed_point {ρ r1 r2 h1 h2 VG1 VG2 : ℝ}
    (hα : withinTraitAmp r1 r2 h1 h2 ≠ 1) :
    jointAmCovStep ρ r1 r2 h1 h2 VG1 VG2 (jointAmEquilCov ρ r1 r2 h1 h2 VG1 VG2) =
      jointAmEquilCov ρ r1 r2 h1 h2 VG1 VG2 := by
  have hsub : 1 - withinTraitAmp r1 r2 h1 h2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hα)
  have hsq : Real.sqrt ((1 - r1 * h1 ^ 2) * (1 - r2 * h2 ^ 2)) =
      1 - withinTraitAmp r1 r2 h1 h2 := by
    unfold withinTraitAmp
    ring
  unfold jointAmCovStep jointAmEquilCov jointAmPhantomRg
  rw [hsq]
  field_simp [hsub]
  ring

theorem jointAm_closed_form {ρ r1 r2 h1 h2 VG1 VG2 C0 : ℝ}
    (hα : withinTraitAmp r1 r2 h1 h2 ≠ 1) (t : ℕ) :
    jointAmCovSeq ρ r1 r2 h1 h2 VG1 VG2 C0 t =
      jointAmEquilCov ρ r1 r2 h1 h2 VG1 VG2 +
        ((1 + withinTraitAmp r1 r2 h1 h2) / 2) ^ t *
          (C0 - jointAmEquilCov ρ r1 r2 h1 h2 VG1 VG2) := by
  induction t with
  | zero =>
    simp [jointAmCovSeq]
  | succ t ih =>
    have hfix := jointAm_fixed_point (ρ := ρ) (VG1 := VG1) (VG2 := VG2) hα
    rw [jointAmCovSeq, ih]
    unfold jointAmCovStep at hfix ⊢
    rw [pow_succ]
    linarith

theorem jointAm_convergence {ρ r1 r2 h1 h2 VG1 VG2 C0 : ℝ}
    (hα : |withinTraitAmp r1 r2 h1 h2| < 1) :
    (∀ t : ℕ,
      |jointAmCovSeq ρ r1 r2 h1 h2 VG1 VG2 C0 t -
          jointAmEquilCov ρ r1 r2 h1 h2 VG1 VG2| =
        ((1 + withinTraitAmp r1 r2 h1 h2) / 2) ^ t *
          |C0 - jointAmEquilCov ρ r1 r2 h1 h2 VG1 VG2|) ∧
    Tendsto (jointAmCovSeq ρ r1 r2 h1 h2 VG1 VG2 C0) atTop
      (𝓝 (jointAmEquilCov ρ r1 r2 h1 h2 VG1 VG2)) := by
  have hbounds := abs_lt.mp hα
  have hne : withinTraitAmp r1 r2 h1 h2 ≠ 1 := ne_of_lt hbounds.2
  have hq0 : 0 ≤ (1 + withinTraitAmp r1 r2 h1 h2) / 2 := by linarith
  have hq1 : (1 + withinTraitAmp r1 r2 h1 h2) / 2 < 1 := by linarith
  constructor
  · intro t
    rw [jointAm_closed_form hne t, add_sub_cancel_left, abs_mul,
      abs_of_nonneg (pow_nonneg hq0 t)]
  · have hfun : jointAmCovSeq ρ r1 r2 h1 h2 VG1 VG2 C0 =
        fun t => jointAmEquilCov ρ r1 r2 h1 h2 VG1 VG2 +
          ((1 + withinTraitAmp r1 r2 h1 h2) / 2) ^ t *
            (C0 - jointAmEquilCov ρ r1 r2 h1 h2 VG1 VG2) := by
      funext t
      exact jointAm_closed_form hne t
    rw [hfun]
    have hpow : Tendsto (fun t : ℕ => ((1 + withinTraitAmp r1 r2 h1 h2) / 2) ^ t)
        atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
    have hmul := hpow.mul_const (C0 - jointAmEquilCov ρ r1 r2 h1 h2 VG1 VG2)
    have hadd := hmul.const_add (jointAmEquilCov ρ r1 r2 h1 h2 VG1 VG2)
    simpa using hadd

theorem jointAm_amplifies_phantom_rg {ρ r1 r2 h1 h2 : ℝ}
    (hρ : 0 < ρ) (hh1 : 0 < h1) (hh2 : 0 < h2)
    (hα0 : 0 < withinTraitAmp r1 r2 h1 h2) (hα1 : withinTraitAmp r1 r2 h1 h2 < 1) :
    phantomRg ρ h1 h2 < jointAmPhantomRg ρ r1 r2 h1 h2 := by
  have hsq : Real.sqrt ((1 - r1 * h1 ^ 2) * (1 - r2 * h2 ^ 2)) =
      1 - withinTraitAmp r1 r2 h1 h2 := by
    unfold withinTraitAmp
    ring
  unfold phantomRg jointAmPhantomRg
  rw [hsq, lt_div_iff₀ (sub_pos.mpr hα1)]
  have hprod : 0 < ρ * h1 * h2 := mul_pos (mul_pos hρ hh1) hh2
  nlinarith

theorem assortative_mating_mimics_pleiotropy {h1 h2 rg : ℝ}
    (hh1 : 0 < h1) (hh2 : 0 < h2) (hrg : |rg| < h1 * h2) :
    ∃ ρ : ℝ, |ρ| < 1 ∧ phantomRg ρ h1 h2 = rg := by
  have hprod : 0 < h1 * h2 := mul_pos hh1 hh2
  refine ⟨rg / (h1 * h2), ?_, ?_⟩
  · rw [abs_div, abs_of_pos hprod, div_lt_one hprod]
    exact hrg
  · unfold phantomRg
    field_simp [ne_of_gt hh1, ne_of_gt hh2]

structure SiblingSegregationModel (L N : ℕ) where
  w : Fin N → ℝ
  M1 : Fin N → ℝ
  M2 : Fin N → ℝ
  α : Fin L → ℝ
  β : Fin L → ℝ
  segA : Fin N → Fin L → ℝ
  segB : Fin N → Fin L → ℝ
  segVar : Fin L → ℝ
  segVar_nonneg : ∀ ℓ, 0 ≤ segVar ℓ
  unlinked_orth : ∀ ℓ₁ ℓ₂,
    ∑ n : Fin N, w n * (segA n ℓ₁ - segB n ℓ₁) * (segA n ℓ₂ - segB n ℓ₂) =
      if ℓ₁ = ℓ₂ then segVar ℓ₁ else 0

noncomputable def SiblingSegregationModel.sibTrait1A {L N : ℕ}
    (S : SiblingSegregationModel L N) (n : Fin N) : ℝ :=
  S.M1 n + ∑ ℓ : Fin L, S.α ℓ * S.segA n ℓ

noncomputable def SiblingSegregationModel.sibTrait1B {L N : ℕ}
    (S : SiblingSegregationModel L N) (n : Fin N) : ℝ :=
  S.M1 n + ∑ ℓ : Fin L, S.α ℓ * S.segB n ℓ

noncomputable def SiblingSegregationModel.sibTrait2A {L N : ℕ}
    (S : SiblingSegregationModel L N) (n : Fin N) : ℝ :=
  S.M2 n + ∑ ℓ : Fin L, S.β ℓ * S.segA n ℓ

noncomputable def SiblingSegregationModel.sibTrait2B {L N : ℕ}
    (S : SiblingSegregationModel L N) (n : Fin N) : ℝ :=
  S.M2 n + ∑ ℓ : Fin L, S.β ℓ * S.segB n ℓ

noncomputable def SiblingSegregationModel.sibDiff1 {L N : ℕ}
    (S : SiblingSegregationModel L N) (n : Fin N) : ℝ :=
  S.sibTrait1A n - S.sibTrait1B n

noncomputable def SiblingSegregationModel.sibDiff2 {L N : ℕ}
    (S : SiblingSegregationModel L N) (n : Fin N) : ℝ :=
  S.sibTrait2A n - S.sibTrait2B n

noncomputable def SiblingSegregationModel.sibDiffCov {L N : ℕ}
    (S : SiblingSegregationModel L N) : ℝ :=
  ∑ n : Fin N, S.w n * S.sibDiff1 n * S.sibDiff2 n

theorem sibDiff_cancels_midparent {L N : ℕ}
    (S : SiblingSegregationModel L N) (n : Fin N) :
    S.sibDiff1 n = ∑ ℓ : Fin L, S.α ℓ * (S.segA n ℓ - S.segB n ℓ) ∧
    S.sibDiff2 n = ∑ ℓ : Fin L, S.β ℓ * (S.segA n ℓ - S.segB n ℓ) := by
  constructor
  · unfold SiblingSegregationModel.sibDiff1 SiblingSegregationModel.sibTrait1A
      SiblingSegregationModel.sibTrait1B
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    ring
  · unfold SiblingSegregationModel.sibDiff2 SiblingSegregationModel.sibTrait2A
      SiblingSegregationModel.sibTrait2B
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    ring

theorem sibDiffCov_eq_sum_shared {L N : ℕ} (S : SiblingSegregationModel L N) :
    S.sibDiffCov = ∑ ℓ : Fin L, S.α ℓ * S.β ℓ * S.segVar ℓ := by
  unfold SiblingSegregationModel.sibDiffCov
  have hrew : ∀ n : Fin N,
      S.w n * S.sibDiff1 n * S.sibDiff2 n =
        ∑ ℓ₁ : Fin L, ∑ ℓ₂ : Fin L,
          S.α ℓ₁ * S.β ℓ₂ *
            (S.w n * (S.segA n ℓ₁ - S.segB n ℓ₁) * (S.segA n ℓ₂ - S.segB n ℓ₂)) := by
    intro n
    rw [(sibDiff_cancels_midparent S n).1, (sibDiff_cancels_midparent S n).2]
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ℓ₁ _ => Finset.sum_congr rfl fun ℓ₂ _ => ?_
    ring
  simp_rw [hrew]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ₁ _ => ?_
  rw [Finset.sum_comm]
  have hinner : ∀ ℓ₂ : Fin L,
      ∑ n : Fin N, S.α ℓ₁ * S.β ℓ₂ *
        (S.w n * (S.segA n ℓ₁ - S.segB n ℓ₁) * (S.segA n ℓ₂ - S.segB n ℓ₂)) =
        S.α ℓ₁ * S.β ℓ₂ * (if ℓ₁ = ℓ₂ then S.segVar ℓ₁ else 0) := by
    intro ℓ₂
    rw [← Finset.mul_sum, S.unlinked_orth ℓ₁ ℓ₂]
  simp_rw [hinner, mul_ite, mul_zero]
  simp

theorem sibDiffCov_zero_of_disjoint {L N : ℕ} (S : SiblingSegregationModel L N)
    (hdisj : ∀ ℓ, S.α ℓ = 0 ∨ S.β ℓ = 0) :
    S.sibDiffCov = 0 := by
  rw [sibDiffCov_eq_sum_shared]
  refine Finset.sum_eq_zero fun ℓ _ => ?_
  rcases hdisj ℓ with hα | hβ
  · simp [hα]
  · simp [hβ]

theorem sibDiffCov_pos_of_aligned_pleiotropy {L N : ℕ} (S : SiblingSegregationModel L N)
    (halign : ∀ ℓ, 0 ≤ S.α ℓ * S.β ℓ)
    (hex : ∃ ℓ₀, 0 < S.α ℓ₀ * S.β ℓ₀ * S.segVar ℓ₀) :
    0 < S.sibDiffCov := by
  rw [sibDiffCov_eq_sum_shared]
  rcases hex with ⟨ℓ₀, hℓ₀⟩
  refine Finset.sum_pos' (fun ℓ _ => mul_nonneg (halign ℓ) (S.segVar_nonneg ℓ))
    ⟨ℓ₀, Finset.mem_univ ℓ₀, hℓ₀⟩

theorem sib_segregation_separates_pleiotropy_from_assortative {L N : ℕ}
    {h1 h2 rg : ℝ} (hh1 : 0 < h1) (hh2 : 0 < h2) (hrg0 : 0 < rg) (hrg1 : rg < h1 * h2)
    (S_am S_pleio : SiblingSegregationModel L N)
    (hdisj : ∀ ℓ, S_am.α ℓ = 0 ∨ S_am.β ℓ = 0)
    (halign : ∀ ℓ, 0 ≤ S_pleio.α ℓ * S_pleio.β ℓ)
    (hshared : ∃ ℓ₀, 0 < S_pleio.α ℓ₀ * S_pleio.β ℓ₀ * S_pleio.segVar ℓ₀) :
    ∃ ρ : ℝ, |ρ| < 1 ∧ phantomRg ρ h1 h2 = rg ∧
      S_am.sibDiffCov = 0 ∧ 0 < S_pleio.sibDiffCov ∧
      S_am.sibDiffCov < S_pleio.sibDiffCov := by
  have habs : |rg| < h1 * h2 := by
    rw [abs_of_pos hrg0]
    exact hrg1
  rcases assortative_mating_mimics_pleiotropy hh1 hh2 habs with ⟨ρ, hρ, hrg⟩
  have hzero : S_am.sibDiffCov = 0 := sibDiffCov_zero_of_disjoint S_am hdisj
  have hpos : 0 < S_pleio.sibDiffCov :=
    sibDiffCov_pos_of_aligned_pleiotropy S_pleio halign hshared
  exact ⟨ρ, hρ, hrg, hzero, hpos, by linarith⟩

theorem sibOlsBeta_cancels_assortative_midparent {L N : ℕ}
    (S : SiblingSegregationModel L N) (dG : Fin N → ℝ) :
    Rhone.Statistics.QuantitativeGenetics.PolygenicSelection.sibOlsBeta dG S.sibTrait2A S.sibTrait2B =
      Rhone.Statistics.QuantitativeGenetics.PolygenicSelection.sibOlsBeta dG
        (fun n => ∑ ℓ : Fin L, S.β ℓ * S.segA n ℓ)
        (fun n => ∑ ℓ : Fin L, S.β ℓ * S.segB n ℓ) := by
  have hA : S.sibTrait2A =
      fun n => (∑ ℓ : Fin L, S.β ℓ * S.segA n ℓ) + 1 * S.M2 n := by
    funext n
    unfold SiblingSegregationModel.sibTrait2A
    ring
  have hB : S.sibTrait2B =
      fun n => (∑ ℓ : Fin L, S.β ℓ * S.segB n ℓ) + 1 * S.M2 n := by
    funext n
    unfold SiblingSegregationModel.sibTrait2B
    ring
  rw [hA, hB]
  exact Rhone.Statistics.QuantitativeGenetics.PolygenicSelection.sibOlsBeta_cancels_stratification dG
    (fun n => ∑ ℓ : Fin L, S.β ℓ * S.segA n ℓ)
    (fun n => ∑ ℓ : Fin L, S.β ℓ * S.segB n ℓ) S.M2 1

theorem sibOlsBeta_zero_of_disjoint {L N : ℕ} (S : SiblingSegregationModel L N)
    (hw : ∀ n, S.w n = 1) (hdisj : ∀ ℓ, S.α ℓ = 0 ∨ S.β ℓ = 0) :
    Rhone.Statistics.QuantitativeGenetics.PolygenicSelection.sibOlsBeta S.sibDiff1 S.sibTrait2A S.sibTrait2B = 0 := by
  unfold Rhone.Statistics.QuantitativeGenetics.PolygenicSelection.sibOlsBeta
  have hnum : ∑ n : Fin N, S.sibDiff1 n * (S.sibTrait2A n - S.sibTrait2B n) = S.sibDiffCov := by
    unfold SiblingSegregationModel.sibDiffCov SiblingSegregationModel.sibDiff2
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [hw n, one_mul]
  rw [hnum, sibDiffCov_zero_of_disjoint S hdisj, zero_div]

end BorderAssortativeMating

section LinkedPolygenicDeviations

noncomputable def twoLocusLd (D0 r : ℝ) (t : ℕ) : ℝ :=
  (1 - r) ^ t * D0

noncomputable def twoLocusVar (Vgenic D0 r : ℝ) (t : ℕ) : ℝ :=
  Vgenic + twoLocusLd D0 r t

theorem twoLocusLd_step (D0 r : ℝ) (t : ℕ) :
    twoLocusLd D0 r (t + 1) = (1 - r) * twoLocusLd D0 r t := by
  unfold twoLocusLd
  rw [pow_succ']
  ring

theorem twoLocus_linked_bulmer_slower_restoration {Vgenic D0 r : ℝ} {t : ℕ}
    (_hr0 : 0 < r) (hr : r < 1 / 2) (hD0 : D0 < 0) (ht : 1 ≤ t) :
    twoLocusLd D0 r t < twoLocusLd D0 (1 / 2) t ∧
    twoLocusLd D0 (1 / 2) t < 0 ∧
    twoLocusVar Vgenic D0 r t < twoLocusVar Vgenic D0 (1 / 2) t ∧
    twoLocusVar Vgenic D0 (1 / 2) t < Vgenic := by
  have hhalf_pos : (0 : ℝ) ≤ 1 - 1 / 2 := by norm_num
  have hlt_base : (1 - 1 / 2 : ℝ) < 1 - r := by linarith
  have ht_ne : t ≠ 0 := Nat.one_le_iff_ne_zero.mp ht
  have hpow_lt : (1 - 1 / 2 : ℝ) ^ t < (1 - r) ^ t :=
    pow_lt_pow_left₀ hlt_base hhalf_pos ht_ne
  have hpow_half_pos : (0 : ℝ) < (1 - 1 / 2 : ℝ) ^ t := by
    have : (0 : ℝ) < 1 - 1 / 2 := by norm_num
    exact pow_pos this t
  have hld_lt : twoLocusLd D0 r t < twoLocusLd D0 (1 / 2) t := by
    unfold twoLocusLd
    exact mul_lt_mul_of_neg_right hpow_lt hD0
  have hld_neg : twoLocusLd D0 (1 / 2) t < 0 := by
    unfold twoLocusLd
    exact mul_neg_of_pos_of_neg hpow_half_pos hD0
  have hvar_lt : twoLocusVar Vgenic D0 r t < twoLocusVar Vgenic D0 (1 / 2) t := by
    unfold twoLocusVar
    linarith
  have hvar_lt_genic : twoLocusVar Vgenic D0 (1 / 2) t < Vgenic := by
    unfold twoLocusVar
    linarith
  exact ⟨hld_lt, hld_neg, hvar_lt, hvar_lt_genic⟩

theorem twoLocus_ld_ratio_tendsto_atTop {D0 r : ℝ}
    (_hr0 : 0 ≤ r) (hr : r < 1 / 2) (hD0 : D0 ≠ 0) :
    (∀ t : ℕ, twoLocusLd D0 r t / twoLocusLd D0 (1 / 2) t = (2 * (1 - r)) ^ t) ∧
    Tendsto (fun t : ℕ => twoLocusLd D0 r t / twoLocusLd D0 (1 / 2) t) atTop atTop := by
  have hratio : ∀ t : ℕ, twoLocusLd D0 r t / twoLocusLd D0 (1 / 2) t = (2 * (1 - r)) ^ t := by
    intro t
    unfold twoLocusLd
    rw [mul_div_mul_right _ _ hD0, ← div_pow]
    congr 1
    ring
  have hgt : (1 : ℝ) < 2 * (1 - r) := by linarith
  have htend : Tendsto (fun t : ℕ => (2 * (1 - r)) ^ t) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hgt
  refine ⟨hratio, ?_⟩
  exact htend.congr fun t => (hratio t).symm

theorem linked_bulmer_tendsto_genic {Vgenic D0 r : ℝ}
    (hr0 : 0 < r) (hr : r ≤ 1 / 2) :
    Tendsto (fun t : ℕ => twoLocusVar Vgenic D0 r t) atTop (𝓝 Vgenic) := by
  have hpow : Tendsto (fun t : ℕ => (1 - r) ^ t) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
  have hmul : Tendsto (fun t : ℕ => (1 - r) ^ t * D0) atTop (𝓝 (0 * D0)) :=
    hpow.mul tendsto_const_nhds
  have hadd : Tendsto (fun t : ℕ => Vgenic + (1 - r) ^ t * D0) atTop (𝓝 (Vgenic + 0 * D0)) :=
    tendsto_const_nhds.add hmul
  simpa [twoLocusVar, twoLocusLd] using hadd

theorem linked_bulmer_complete_linkage_frozen (Vgenic D0 : ℝ) (t : ℕ) :
    twoLocusLd D0 0 t = D0 ∧ twoLocusVar Vgenic D0 0 t = Vgenic + D0 := by
  simp [twoLocusLd, twoLocusVar]

structure LinkedPolygenicArch (L : ℕ) where
  genicVar : Fin L → ℝ
  genicVar_nonneg : ∀ i, 0 ≤ genicVar i
  initLd : Fin L → Fin L → ℝ
  initLd_diag : ∀ i, initLd i i = 0
  recomb : Fin L → Fin L → ℝ
  recomb_pos : ∀ i j, i ≠ j → 0 < recomb i j
  recomb_le_half : ∀ i j, i ≠ j → recomb i j ≤ 1 / 2

noncomputable def LinkedPolygenicArch.totalGenicVar {L : ℕ}
    (A : LinkedPolygenicArch L) : ℝ :=
  ∑ i : Fin L, A.genicVar i

noncomputable def LinkedPolygenicArch.linkedLdAt {L : ℕ}
    (A : LinkedPolygenicArch L) (t : ℕ) : ℝ :=
  ∑ i : Fin L, ∑ j : Fin L, (1 - A.recomb i j) ^ t * A.initLd i j

noncomputable def LinkedPolygenicArch.unlinkedLdAt {L : ℕ}
    (A : LinkedPolygenicArch L) (t : ℕ) : ℝ :=
  ∑ i : Fin L, ∑ j : Fin L, (1 / 2 : ℝ) ^ t * A.initLd i j

noncomputable def LinkedPolygenicArch.linkedVarAt {L : ℕ}
    (A : LinkedPolygenicArch L) (t : ℕ) : ℝ :=
  A.totalGenicVar + A.linkedLdAt t

noncomputable def LinkedPolygenicArch.unlinkedVarAt {L : ℕ}
    (A : LinkedPolygenicArch L) (t : ℕ) : ℝ :=
  A.totalGenicVar + A.unlinkedLdAt t

theorem linked_bulmer_slower_restoration {L : ℕ} (A : LinkedPolygenicArch L)
    (hneg : ∀ i j, A.initLd i j ≤ 0)
    (hstrict : ∃ i0 j0, i0 ≠ j0 ∧ A.recomb i0 j0 < 1 / 2 ∧ A.initLd i0 j0 < 0)
    {t : ℕ} (ht : 1 ≤ t) :
    A.linkedVarAt t < A.unlinkedVarAt t ∧ A.unlinkedVarAt t < A.totalGenicVar := by
  rcases hstrict with ⟨i0, j0, hne0, hr0, hld0⟩
  have ht_ne : t ≠ 0 := Nat.one_le_iff_ne_zero.mp ht
  have hterm_le : ∀ i j : Fin L,
      (1 - A.recomb i j) ^ t * A.initLd i j ≤ (1 / 2 : ℝ) ^ t * A.initLd i j := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp [A.initLd_diag]
    · have hr_le : A.recomb i j ≤ 1 / 2 := A.recomb_le_half i j hij
      have hpow_le : (1 / 2 : ℝ) ^ t ≤ (1 - A.recomb i j) ^ t :=
        pow_le_pow_left₀ (by norm_num) (by linarith) t
      exact mul_le_mul_of_nonpos_right hpow_le (hneg i j)
  have hterm_lt :
      (1 - A.recomb i0 j0) ^ t * A.initLd i0 j0 < (1 / 2 : ℝ) ^ t * A.initLd i0 j0 := by
    have hpow_lt : (1 / 2 : ℝ) ^ t < (1 - A.recomb i0 j0) ^ t :=
      pow_lt_pow_left₀ (by linarith) (by norm_num) ht_ne
    exact mul_lt_mul_of_neg_right hpow_lt hld0
  have hld_lt : A.linkedLdAt t < A.unlinkedLdAt t := by
    unfold LinkedPolygenicArch.linkedLdAt LinkedPolygenicArch.unlinkedLdAt
    refine Finset.sum_lt_sum (fun i _ => Finset.sum_le_sum fun j _ => hterm_le i j) ?_
    refine ⟨i0, Finset.mem_univ i0, ?_⟩
    exact Finset.sum_lt_sum (fun j _ => hterm_le i0 j) ⟨j0, Finset.mem_univ j0, hterm_lt⟩
  have hunlinked_neg : A.unlinkedLdAt t < 0 := by
    unfold LinkedPolygenicArch.unlinkedLdAt
    have hzero : (0 : ℝ) = ∑ _i : Fin L, ∑ _j : Fin L, (0 : ℝ) := by simp
    rw [hzero]
    have hpos_half : (0 : ℝ) < (1 / 2 : ℝ) ^ t := pow_pos (by norm_num) t
    have hle0 : ∀ i j : Fin L, (1 / 2 : ℝ) ^ t * A.initLd i j ≤ 0 := fun i j =>
      mul_nonpos_of_nonneg_of_nonpos hpos_half.le (hneg i j)
    refine Finset.sum_lt_sum (fun i _ => Finset.sum_le_sum fun j _ => hle0 i j) ?_
    refine ⟨i0, Finset.mem_univ i0, ?_⟩
    refine Finset.sum_lt_sum (fun j _ => hle0 i0 j)
      ⟨j0, Finset.mem_univ j0, mul_neg_of_pos_of_neg hpos_half hld0⟩
  unfold LinkedPolygenicArch.linkedVarAt LinkedPolygenicArch.unlinkedVarAt
  exact ⟨by linarith, by linarith⟩

noncomputable def cumulativeBulmerDeficit (D0 r : ℝ) : ℝ :=
  (-D0) / r

theorem hasSum_linked_bulmer_deficit {D0 r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1 / 2) :
    HasSum (fun t : ℕ => (-D0) * (1 - r) ^ t) (cumulativeBulmerDeficit D0 r) := by
  have hgeom : HasSum (fun t : ℕ => (1 - r) ^ t) (1 - (1 - r))⁻¹ :=
    hasSum_geometric_of_lt_one (by linarith) (by linarith)
  have hmul := hgeom.mul_left (-D0)
  have hval : (-D0) * (1 - (1 - r))⁻¹ = cumulativeBulmerDeficit D0 r := by
    unfold cumulativeBulmerDeficit
    rw [sub_sub_cancel, div_eq_mul_inv]
  rw [hval] at hmul
  exact hmul

theorem linked_bulmer_cumulative_deficit_gt_unlinked {D0 r : ℝ}
    (hr0 : 0 < r) (hr : r < 1 / 2) (hD0 : D0 < 0) :
    cumulativeBulmerDeficit D0 (1 / 2) < cumulativeBulmerDeficit D0 r ∧
    cumulativeBulmerDeficit D0 r / cumulativeBulmerDeficit D0 (1 / 2) = 1 / (2 * r) := by
  unfold cumulativeBulmerDeficit
  have hnegD : 0 < -D0 := neg_pos.mpr hD0
  have hlt : (-D0) / (1 / 2 : ℝ) < (-D0) / r :=
    div_lt_div_of_pos_left hnegD hr0 hr
  have hratio : ((-D0) / r) / ((-D0) / (1 / 2 : ℝ)) = 1 / (2 * r) := by
    have hr_ne : r ≠ 0 := ne_of_gt hr0
    have hD_ne : D0 ≠ 0 := ne_of_lt hD0
    field_simp
  exact ⟨hlt, hratio⟩

noncomputable def bulmerSelectionStep (r Δ D : ℝ) : ℝ :=
  (1 - r) * D - Δ

noncomputable def bulmerSelectionSeq (r Δ D0 : ℝ) : ℕ → ℝ
  | 0 => D0
  | t + 1 => bulmerSelectionStep r Δ (bulmerSelectionSeq r Δ D0 t)

noncomputable def bulmerSelectionEquil (r Δ : ℝ) : ℝ :=
  -Δ / r

theorem bulmerSelection_fixed_point {r Δ : ℝ} (hr : r ≠ 0) :
    bulmerSelectionStep r Δ (bulmerSelectionEquil r Δ) = bulmerSelectionEquil r Δ := by
  unfold bulmerSelectionStep bulmerSelectionEquil
  field_simp
  ring

theorem bulmerSelection_closed_form {r Δ D0 : ℝ} (hr : r ≠ 0) (t : ℕ) :
    bulmerSelectionSeq r Δ D0 t =
      bulmerSelectionEquil r Δ + (1 - r) ^ t * (D0 - bulmerSelectionEquil r Δ) := by
  induction t with
  | zero =>
      simp [bulmerSelectionSeq]
  | succ t ih =>
      simp only [bulmerSelectionSeq, ih, bulmerSelectionStep, bulmerSelectionEquil]
      rw [pow_succ']
      field_simp
      ring

theorem bulmerSelection_tendsto_equil {r Δ D0 : ℝ} (hr0 : 0 < r) (hr : r ≤ 1 / 2) :
    Tendsto (bulmerSelectionSeq r Δ D0) atTop (𝓝 (bulmerSelectionEquil r Δ)) := by
  have hpow : Tendsto (fun t : ℕ => (1 - r) ^ t) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
  have hmul :
      Tendsto (fun t : ℕ => (1 - r) ^ t * (D0 - bulmerSelectionEquil r Δ))
        atTop (𝓝 (0 * (D0 - bulmerSelectionEquil r Δ))) :=
    hpow.mul tendsto_const_nhds
  have hadd :
      Tendsto
        (fun t : ℕ =>
          bulmerSelectionEquil r Δ + (1 - r) ^ t * (D0 - bulmerSelectionEquil r Δ))
        atTop (𝓝 (bulmerSelectionEquil r Δ + 0 * (D0 - bulmerSelectionEquil r Δ))) :=
    tendsto_const_nhds.add hmul
  have hclosed :
      bulmerSelectionSeq r Δ D0 =
        fun t : ℕ =>
          bulmerSelectionEquil r Δ + (1 - r) ^ t * (D0 - bulmerSelectionEquil r Δ) := by
    funext t
    exact bulmerSelection_closed_form (ne_of_gt hr0) t
  rw [hclosed]
  simpa using hadd

theorem linked_bulmer_equil_stronger_depression {r Δ : ℝ}
    (hr0 : 0 < r) (hr : r < 1 / 2) (hΔ : 0 < Δ) :
    bulmerSelectionEquil r Δ < bulmerSelectionEquil (1 / 2) Δ ∧
    bulmerSelectionEquil (1 / 2) Δ < 0 := by
  unfold bulmerSelectionEquil
  have hlt : Δ / (1 / 2 : ℝ) < Δ / r := div_lt_div_of_pos_left hΔ hr0 hr
  have h1 : -Δ / r < -Δ / (1 / 2 : ℝ) := by
    rw [neg_div, neg_div]
    linarith
  have h2 : -Δ / (1 / 2 : ℝ) < 0 := by
    rw [neg_div]
    have : 0 < Δ / (1 / 2 : ℝ) := div_pos hΔ (by norm_num)
    linarith
  exact ⟨h1, h2⟩

end LinkedPolygenicDeviations

section RationalWitness

def omnigenicTransShareRat (Mc Mp : ℕ) (vc vp : ℚ) : ℚ :=
  ((Mp : ℚ) * vp) / ((Mc : ℚ) * vc + (Mp : ℚ) * vp)

def omnigenicSingleShareRat (Mc Mp : ℕ) (vc vp : ℚ) : ℚ :=
  vp / ((Mc : ℚ) * vc + (Mp : ℚ) * vp)

def borderPhantomRgRat (ρ h1 h2 : ℚ) : ℚ :=
  ρ * h1 * h2

def borderJointAmRgSqRat (ρ r1 r2 h1 h2 : ℚ) : ℚ :=
  (ρ * h1 * h2) ^ 2 / ((1 - r1 * h1 ^ 2) * (1 - r2 * h2 ^ 2))

def twoLocusVarRat (Vgenic D0 r : ℚ) (t : ℕ) : ℚ :=
  Vgenic + (1 - r) ^ t * D0

def cumulativeDeficitRat (D0 r : ℚ) : ℚ :=
  (-D0) / r

theorem witness_omnigenic_assortative_rat :
    omnigenicTransShareRat 10 1000 1 (1 / 20) = 5 / 6 ∧
    (1 / 2 : ℚ) < omnigenicTransShareRat 10 1000 1 (1 / 20) ∧
    omnigenicSingleShareRat 10 1000 1 (1 / 20) = 1 / 1200 ∧
    omnigenicSingleShareRat 10 1000 1 (1 / 20) < 1 / 1000 ∧
    borderPhantomRgRat (1 / 2) (3 / 4) (4 / 5) = 3 / 10 ∧
    (0 : ℚ) < borderPhantomRgRat (1 / 2) (3 / 4) (4 / 5) ∧
    (2 / 5 : ℚ) ^ 2 < (1 - 1 / 2) * (1 - 1 / 2) ∧
    (borderPhantomRgRat (2 / 5) (3 / 4) (4 / 5)) ^ 2 <
      borderJointAmRgSqRat (2 / 5) (1 / 2) (1 / 2) (3 / 4) (4 / 5) ∧
    borderJointAmRgSqRat (2 / 5) (1 / 2) (1 / 2) (3 / 4) (4 / 5) < 1 ∧
    twoLocusVarRat 1 (-1 / 4) (1 / 10) 3 = 3271 / 4000 ∧
    twoLocusVarRat 1 (-1 / 4) (1 / 2) 3 = 31 / 32 ∧
    twoLocusVarRat 1 (-1 / 4) (1 / 10) 3 < twoLocusVarRat 1 (-1 / 4) (1 / 2) 3 ∧
    cumulativeDeficitRat (-1 / 4) (1 / 10) = 5 / 2 ∧
    cumulativeDeficitRat (-1 / 4) (1 / 2) = 1 / 2 ∧
    cumulativeDeficitRat (-1 / 4) (1 / 2) < cumulativeDeficitRat (-1 / 4) (1 / 10) := by
  decide +kernel

end RationalWitness

end Rhone.Statistics.QuantitativeGenetics.Omnigenic
