/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Statistics.Gwas.LdScoreRegression

/-! # Bivariate LD score regression, genetic correlation, and Mendelian randomization -/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory
open Rhone.Statistics.Gwas.LdScore
open Rhone.Statistics.DependenceBudget Rhone.Statistics.DependentPairedTest
open Rhone.Statistics.EValues
open scoped BigOperators ENNReal MeasureTheory Topology

namespace Rhone.Statistics.Gwas.GeneticCorrelation

private lemma rejection_add {Ω : Type*} [Fintype Ω] (Q : Law Ω) (f g : Ω → ℝ) :
    rejection Q (fun ω => f ω + g ω) = rejection Q f + rejection Q g := by
  unfold rejection
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  ring

private lemma rejection_sub {Ω : Type*} [Fintype Ω] (Q : Law Ω) (f g : Ω → ℝ) :
    rejection Q (fun ω => f ω - g ω) = rejection Q f - rejection Q g := by
  unfold rejection
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  ring

private lemma rejection_const {Ω : Type*} [Fintype Ω] (Q : Law Ω) (c : ℝ) :
    rejection Q (fun _ => c) = c := by
  unfold rejection
  rw [← Finset.sum_mul, Q.total, one_mul]

private lemma rejection_const_mul {Ω : Type*} [Fintype Ω] (Q : Law Ω) (c : ℝ) (f : Ω → ℝ) :
    rejection Q (fun ω => c * f ω) = c * rejection Q f := by
  unfold rejection
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  ring

private lemma rejection_sum {Ω ι : Type*} [Fintype Ω] (Q : Law Ω) (s : Finset ι)
    (f : ι → Ω → ℝ) :
    rejection Q (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, rejection Q (f i) := by
  unfold rejection
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

section BivariateLDSC

noncomputable def bivGwasZProd {M : ℕ} {Ω : Type*} (N₁ N₂ : ℝ) (r : Fin M → Fin M → ℝ)
    (β₁ β₂ ε₁ ε₂ : Fin M → Ω → ℝ) (j : Fin M) (ω : Ω) : ℝ :=
  (Real.sqrt N₁ * (∑ k : Fin M, r j k * β₁ k ω) + ε₁ j ω) *
    (Real.sqrt N₂ * (∑ k : Fin M, r j k * β₂ k ω) + ε₂ j ω)

theorem bivLdsc_zProd_expect_general {M : ℕ} {Ω : Type*} [Fintype Ω] (Q : Law Ω)
    {N₁ N₂ : ℝ} (hN₁ : 0 ≤ N₁) (r : Fin M → Fin M → ℝ)
    (β₁ β₂ ε₁ ε₂ : Fin M → Ω → ℝ) (j : Fin M) (c : Fin M → ℝ) (covε : ℝ)
    (hβ_uncorr : ∀ k₁ k₂, k₁ ≠ k₂ → rejection Q (fun ω => β₁ k₁ ω * β₂ k₂ ω) = 0)
    (hβ_cov : ∀ k, rejection Q (fun ω => β₁ k ω * β₂ k ω) = c k)
    (hβ₁ε₂ : ∀ k, rejection Q (fun ω => β₁ k ω * ε₂ j ω) = 0)
    (hβ₂ε₁ : ∀ k, rejection Q (fun ω => β₂ k ω * ε₁ j ω) = 0)
    (hε_cov : rejection Q (fun ω => ε₁ j ω * ε₂ j ω) = covε) :
    rejection Q (bivGwasZProd N₁ N₂ r β₁ β₂ ε₁ ε₂ j) =
      covε + Real.sqrt (N₁ * N₂) * ∑ k : Fin M, (r j k) ^ 2 * c k := by
  let S₁ : Ω → ℝ := fun ω => ∑ k : Fin M, r j k * β₁ k ω
  let S₂ : Ω → ℝ := fun ω => ∑ k : Fin M, r j k * β₂ k ω
  have hsqrt : Real.sqrt N₁ * Real.sqrt N₂ = Real.sqrt (N₁ * N₂) :=
    (Real.sqrt_mul hN₁ N₂).symm
  have hexpand : bivGwasZProd N₁ N₂ r β₁ β₂ ε₁ ε₂ j = fun ω =>
      Real.sqrt (N₁ * N₂) * (S₁ ω * S₂ ω) + Real.sqrt N₁ * (S₁ ω * ε₂ j ω) +
        Real.sqrt N₂ * (S₂ ω * ε₁ j ω) + ε₁ j ω * ε₂ j ω := by
    funext ω
    unfold bivGwasZProd
    dsimp only [S₁, S₂]
    calc
      (Real.sqrt N₁ * (∑ k : Fin M, r j k * β₁ k ω) + ε₁ j ω) *
          (Real.sqrt N₂ * (∑ k : Fin M, r j k * β₂ k ω) + ε₂ j ω)
        = (Real.sqrt N₁ * Real.sqrt N₂) *
            ((∑ k : Fin M, r j k * β₁ k ω) * (∑ k : Fin M, r j k * β₂ k ω)) +
          Real.sqrt N₁ * ((∑ k : Fin M, r j k * β₁ k ω) * ε₂ j ω) +
          Real.sqrt N₂ * ((∑ k : Fin M, r j k * β₂ k ω) * ε₁ j ω) +
          ε₁ j ω * ε₂ j ω := by ring
      _ = Real.sqrt (N₁ * N₂) *
            ((∑ k : Fin M, r j k * β₁ k ω) * (∑ k : Fin M, r j k * β₂ k ω)) +
          Real.sqrt N₁ * ((∑ k : Fin M, r j k * β₁ k ω) * ε₂ j ω) +
          Real.sqrt N₂ * ((∑ k : Fin M, r j k * β₂ k ω) * ε₁ j ω) +
          ε₁ j ω * ε₂ j ω := by rw [hsqrt]
  have hS₁S₂ : rejection Q (fun ω => S₁ ω * S₂ ω) = ∑ k : Fin M, (r j k) ^ 2 * c k := by
    have hfun : (fun ω => S₁ ω * S₂ ω) = fun ω =>
        ∑ k₁ : Fin M, ∑ k₂ : Fin M, (r j k₁ * r j k₂) * (β₁ k₁ ω * β₂ k₂ ω) := by
      funext ω
      dsimp only [S₁, S₂]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₂ _ => ?_
      ring
    rw [hfun, rejection_sum]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [rejection_sum]
    rw [Finset.sum_eq_single k₁]
    · rw [rejection_const_mul, hβ_cov k₁, sq]
    · intro k₂ _ hne
      rw [rejection_const_mul, hβ_uncorr k₁ k₂ hne.symm, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_univ k₁) hnot
  have hS₁ε₂ : rejection Q (fun ω => S₁ ω * ε₂ j ω) = 0 := by
    have hfun : (fun ω => S₁ ω * ε₂ j ω) = fun ω => ∑ k : Fin M, r j k * (β₁ k ω * ε₂ j ω) := by
      funext ω
      dsimp only [S₁]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hfun, rejection_sum]
    exact Finset.sum_eq_zero fun k _ => by rw [rejection_const_mul, hβ₁ε₂ k, mul_zero]
  have hS₂ε₁ : rejection Q (fun ω => S₂ ω * ε₁ j ω) = 0 := by
    have hfun : (fun ω => S₂ ω * ε₁ j ω) = fun ω => ∑ k : Fin M, r j k * (β₂ k ω * ε₁ j ω) := by
      funext ω
      dsimp only [S₂]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hfun, rejection_sum]
    exact Finset.sum_eq_zero fun k _ => by rw [rejection_const_mul, hβ₂ε₁ k, mul_zero]
  rw [hexpand, rejection_add, rejection_add, rejection_add,
    rejection_const_mul, rejection_const_mul, rejection_const_mul,
    hS₁S₂, hS₁ε₂, hS₂ε₁, hε_cov]
  ring

theorem bivLdsc_zProd_expect {M : ℕ} {Ω : Type*} [Fintype Ω] (Q : Law Ω)
    {N₁ N₂ : ℝ} (hN₁ : 0 ≤ N₁) (r : Fin M → Fin M → ℝ)
    (β₁ β₂ ε₁ ε₂ : Fin M → Ω → ℝ) (j : Fin M) (N_s ρ_s ρ_g : ℝ)
    (hβ_uncorr : ∀ k₁ k₂, k₁ ≠ k₂ → rejection Q (fun ω => β₁ k₁ ω * β₂ k₂ ω) = 0)
    (hβ_cov : ∀ k, rejection Q (fun ω => β₁ k ω * β₂ k ω) = ρ_g / (M : ℝ))
    (hβ₁ε₂ : ∀ k, rejection Q (fun ω => β₁ k ω * ε₂ j ω) = 0)
    (hβ₂ε₁ : ∀ k, rejection Q (fun ω => β₂ k ω * ε₁ j ω) = 0)
    (hε_cov : rejection Q (fun ω => ε₁ j ω * ε₂ j ω) = ρ_s * N_s / Real.sqrt (N₁ * N₂)) :
    rejection Q (bivGwasZProd N₁ N₂ r β₁ β₂ ε₁ ε₂ j) =
      ρ_s * N_s / Real.sqrt (N₁ * N₂) +
        (Real.sqrt (N₁ * N₂) * ρ_g / (M : ℝ)) * ldScore r j := by
  rw [bivLdsc_zProd_expect_general Q hN₁ r β₁ β₂ ε₁ ε₂ j (fun _ => ρ_g / (M : ℝ))
    (ρ_s * N_s / Real.sqrt (N₁ * N₂)) hβ_uncorr hβ_cov hβ₁ε₂ hβ₂ε₁ hε_cov]
  rw [← Finset.sum_mul]
  unfold ldScore
  ring

noncomputable def bivLdscExpect (N₁ N₂ N_s ρ_s ρ_g : ℝ) (M : ℕ) (ℓ : ℝ) : ℝ :=
  ρ_s * N_s / Real.sqrt (N₁ * N₂) + (Real.sqrt (N₁ * N₂) * ρ_g / (M : ℝ)) * ℓ

theorem bivLdsc_slope_identifies_rg (N₁ N₂ N_s ρ_s ρ_g : ℝ) (M : ℕ) {ℓ₁ ℓ₂ : ℝ}
    (hne : ℓ₁ ≠ ℓ₂) :
    (bivLdscExpect N₁ N₂ N_s ρ_s ρ_g M ℓ₁ - bivLdscExpect N₁ N₂ N_s ρ_s ρ_g M ℓ₂) /
      (ℓ₁ - ℓ₂) = Real.sqrt (N₁ * N₂) * ρ_g / (M : ℝ) := by
  have hsub : ℓ₁ - ℓ₂ ≠ 0 := sub_ne_zero.mpr hne
  unfold bivLdscExpect
  have hnum :
      (ρ_s * N_s / Real.sqrt (N₁ * N₂) + Real.sqrt (N₁ * N₂) * ρ_g / (M : ℝ) * ℓ₁) -
        (ρ_s * N_s / Real.sqrt (N₁ * N₂) + Real.sqrt (N₁ * N₂) * ρ_g / (M : ℝ) * ℓ₂) =
      (Real.sqrt (N₁ * N₂) * ρ_g / (M : ℝ)) * (ℓ₁ - ℓ₂) := by
    ring
  rw [hnum, mul_div_cancel_right₀ _ hsub]

theorem bivLdsc_recover_rhog {N₁ N₂ : ℝ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (N_s ρ_s ρ_g : ℝ) {M : ℕ} (hM : 0 < M) {ℓ₁ ℓ₂ : ℝ} (hne : ℓ₁ ≠ ℓ₂) :
    ((M : ℝ) / Real.sqrt (N₁ * N₂)) *
      ((bivLdscExpect N₁ N₂ N_s ρ_s ρ_g M ℓ₁ - bivLdscExpect N₁ N₂ N_s ρ_s ρ_g M ℓ₂) /
        (ℓ₁ - ℓ₂)) = ρ_g := by
  rw [bivLdsc_slope_identifies_rg N₁ N₂ N_s ρ_s ρ_g M hne]
  have hMr : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hM)
  have hsq : Real.sqrt (N₁ * N₂) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hN₁ hN₂)).ne'
  field_simp [hMr, hsq]

theorem bivLdsc_intercept_identifies_overlap (N₁ N₂ N_s ρ_s ρ_g : ℝ) (M : ℕ) {ℓ₁ ℓ₂ : ℝ}
    (hne : ℓ₁ ≠ ℓ₂) :
    bivLdscExpect N₁ N₂ N_s ρ_s ρ_g M ℓ₁ -
      ((bivLdscExpect N₁ N₂ N_s ρ_s ρ_g M ℓ₁ - bivLdscExpect N₁ N₂ N_s ρ_s ρ_g M ℓ₂) /
        (ℓ₁ - ℓ₂)) * ℓ₁ = ρ_s * N_s / Real.sqrt (N₁ * N₂) := by
  rw [bivLdsc_slope_identifies_rg N₁ N₂ N_s ρ_s ρ_g M hne]
  unfold bivLdscExpect
  ring

noncomputable def geneticCorr (ρ_g h1sq h2sq : ℝ) : ℝ :=
  ρ_g / Real.sqrt (h1sq * h2sq)

theorem abs_geneticCorr_le_one {M : ℕ} {Ω : Type*} [Fintype Ω] (Q : Law Ω)
    (β₁ β₂ : Fin M → Ω → ℝ) {ρ_g h1sq h2sq : ℝ}
    (hρ : ρ_g = ∑ k : Fin M, rejection Q (fun ω => β₁ k ω * β₂ k ω))
    (hh1 : h1sq = ∑ k : Fin M, rejection Q (fun ω => (β₁ k ω) ^ 2))
    (hh2 : h2sq = ∑ k : Fin M, rejection Q (fun ω => (β₂ k ω) ^ 2))
    (hh1_pos : 0 < h1sq) (hh2_pos : 0 < h2sq) :
    |geneticCorr ρ_g h1sq h2sq| ≤ 1 := by
  let f : Fin M × Ω → ℝ := fun p => Real.sqrt (Q.mass p.2) * β₁ p.1 p.2
  let g : Fin M × Ω → ℝ := fun p => Real.sqrt (Q.mass p.2) * β₂ p.1 p.2
  have hcs : (∑ p : Fin M × Ω, f p * g p) ^ 2 ≤
      (∑ p : Fin M × Ω, (f p) ^ 2) * (∑ p : Fin M × Ω, (g p) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  have hfg : ∑ p : Fin M × Ω, f p * g p = ρ_g := by
    rw [hρ, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold rejection
    refine Finset.sum_congr rfl fun ω _ => ?_
    dsimp only [f, g]
    calc
      Real.sqrt (Q.mass ω) * β₁ k ω * (Real.sqrt (Q.mass ω) * β₂ k ω)
        = (Real.sqrt (Q.mass ω) * Real.sqrt (Q.mass ω)) * (β₁ k ω * β₂ k ω) := by ring
      _ = Q.mass ω * (β₁ k ω * β₂ k ω) := by rw [Real.mul_self_sqrt (Q.nonneg ω)]
  have hf2 : ∑ p : Fin M × Ω, (f p) ^ 2 = h1sq := by
    rw [hh1, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold rejection
    refine Finset.sum_congr rfl fun ω _ => ?_
    dsimp only [f]
    rw [mul_pow, Real.sq_sqrt (Q.nonneg ω)]
  have hg2 : ∑ p : Fin M × Ω, (g p) ^ 2 = h2sq := by
    rw [hh2, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold rejection
    refine Finset.sum_congr rfl fun ω _ => ?_
    dsimp only [g]
    rw [mul_pow, Real.sq_sqrt (Q.nonneg ω)]
  rw [hfg, hf2, hg2] at hcs
  have hprod_pos : 0 < h1sq * h2sq := mul_pos hh1_pos hh2_pos
  have hsqrt_pos : 0 < Real.sqrt (h1sq * h2sq) := Real.sqrt_pos.mpr hprod_pos
  have habs : |ρ_g| ≤ Real.sqrt (h1sq * h2sq) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hcs
  unfold geneticCorr
  rw [abs_div, abs_of_pos hsqrt_pos, div_le_one hsqrt_pos]
  exact habs

end BivariateLDSC

section BivariateLDSCBetting

noncomputable def bivLdscContrastScore {X : Type*} (zProdHi zProdLo : X → ℝ) (B : ℝ)
    (x : X) : ℝ :=
  (zProdHi x - zProdLo x) / (2 * B)

theorem abs_bivLdscContrastScore_le_one {X : Type*} {zProdHi zProdLo : X → ℝ} {B : ℝ}
    (hB : 0 < B)
    (hhi : ∀ x, |zProdHi x| ≤ B) (hlo : ∀ x, |zProdLo x| ≤ B) (x : X) :
    |bivLdscContrastScore zProdHi zProdLo B x| ≤ 1 := by
  have h2B : 0 < 2 * B := by linarith
  unfold bivLdscContrastScore
  rw [abs_div, abs_of_pos h2B, div_le_one h2B]
  calc
    |zProdHi x - zProdLo x| ≤ |zProdHi x| + |zProdLo x| := abs_sub _ _
    _ ≤ B + B := add_le_add (hhi x) (hlo x)
    _ = 2 * B := by ring

theorem rejection_bivLdscContrastScore {X : Type*} [Fintype X] (Q : Law X)
    {zProdHi zProdLo : X → ℝ} {N₁ N₂ N_s ρ_s ρ_g ℓ_hi ℓ_lo B : ℝ} {M : ℕ}
    (hhi : rejection Q zProdHi = bivLdscExpect N₁ N₂ N_s ρ_s ρ_g M ℓ_hi)
    (hlo : rejection Q zProdLo = bivLdscExpect N₁ N₂ N_s ρ_s ρ_g M ℓ_lo) :
    rejection Q (bivLdscContrastScore zProdHi zProdLo B) =
      ((Real.sqrt (N₁ * N₂) * ρ_g / (M : ℝ)) * (ℓ_hi - ℓ_lo)) / (2 * B) := by
  have hfun : bivLdscContrastScore zProdHi zProdLo B =
      fun x => (2 * B)⁻¹ * (zProdHi x - zProdLo x) := by
    funext x
    unfold bivLdscContrastScore
    rw [div_eq_inv_mul]
  rw [hfun, rejection_const_mul, rejection_sub, hhi, hlo]
  unfold bivLdscExpect
  ring

noncomputable def bivLdscBettingProcess {X : Type*} (zProdHi zProdLo : X → ℝ) (B lam : ℝ) :
    ℕ → (ℕ → X) → ℝ :=
  bettingProcess (bivLdscContrastScore zProdHi zProdLo B) lam

noncomputable def bivLdscBettingTestSupermartingale {X : Type*} [Fintype X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] (Q : Law X)
    {zProdHi zProdLo : X → ℝ} {N₁ N₂ N_s ρ_s ρ_g ℓ_hi ℓ_lo B lam : ℝ} {M : ℕ}
    (hB : 0 < B)
    (hhi_bnd : ∀ x, |zProdHi x| ≤ B) (hlo_bnd : ∀ x, |zProdLo x| ≤ B)
    (hhi_mean : rejection Q zProdHi = bivLdscExpect N₁ N₂ N_s ρ_s ρ_g M ℓ_hi)
    (hlo_mean : rejection Q zProdLo = bivLdscExpect N₁ N₂ N_s ρ_s ρ_g M ℓ_lo)
    (hρg : ρ_g = 0) (hlam : |lam| ≤ 1) :
    TestSupermartingale (coordFiltration X) (iidStreamMeasure Q) :=
  bettingProcess_testSupermartingale Q (bivLdscContrastScore zProdHi zProdLo B) lam
    (fun x => one_add_mul_nonneg_of_abs_le_one hlam
      (abs_bivLdscContrastScore_le_one hB hhi_bnd hlo_bnd x))
    (by
      rw [rejection_bivLdscContrastScore Q hhi_mean hlo_mean, hρg]
      simp)

noncomputable def bivLdscBettingFiniteEValue {X : Type*} [Fintype X] (Q : Law X)
    {zProdHi zProdLo : X → ℝ} {N₁ N₂ N_s ρ_s ρ_g ℓ_hi ℓ_lo B lam : ℝ} {M : ℕ}
    (hB : 0 < B)
    (hhi_bnd : ∀ x, |zProdHi x| ≤ B) (hlo_bnd : ∀ x, |zProdLo x| ≤ B)
    (hhi_mean : rejection Q zProdHi = bivLdscExpect N₁ N₂ N_s ρ_s ρ_g M ℓ_hi)
    (hlo_mean : rejection Q zProdLo = bivLdscExpect N₁ N₂ N_s ρ_s ρ_g M ℓ_lo)
    (hρg : ρ_g = 0) (hlam : |lam| ≤ 1) (L : ℕ) :
    FiniteEValue (iid Q L) :=
  bettingProcess_finiteEValue Q (bivLdscContrastScore zProdHi zProdLo B) lam L
    (fun x => one_add_mul_nonneg_of_abs_le_one hlam
      (abs_bivLdscContrastScore_le_one hB hhi_bnd hlo_bnd x))
    (by
      rw [rejection_bivLdscContrastScore Q hhi_mean hlo_mean, hρg]
      simp)

theorem bivLdscBetting_composite_null_valid {X : Type*} [Fintype X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] (Q : Law X)
    {zProdHi zProdLo : X → ℝ} {N₁ N₂ N_s ρ_s ρ_g ℓ_hi ℓ_lo B lam : ℝ} {M : ℕ}
    (hB : 0 < B)
    (hhi_bnd : ∀ x, |zProdHi x| ≤ B) (hlo_bnd : ∀ x, |zProdLo x| ≤ B)
    (hhi_mean : rejection Q zProdHi = bivLdscExpect N₁ N₂ N_s ρ_s ρ_g M ℓ_hi)
    (hlo_mean : rejection Q zProdLo = bivLdscExpect N₁ N₂ N_s ρ_s ρ_g M ℓ_lo)
    (hρg : ρ_g = 0) (hlam : |lam| ≤ 1) :
    (∀ {α : ℝ}, 0 < α →
      (iidStreamMeasure Q).real
        {ω | ∃ t : ℕ, 1 / α ≤ bivLdscBettingProcess zProdHi zProdLo B lam t ω} ≤ α) ∧
    (∀ (τ : (ℕ → X) → ℕ) {α : ℝ}, 0 < α →
      (iidStreamMeasure Q).real
        {ω | 1 / α ≤ bivLdscBettingProcess zProdHi zProdLo B lam (τ ω) ω} ≤ α) ∧
    (∀ L : ℕ,
      rejection (iid Q L) (bettingFiniteVal (bivLdscContrastScore zProdHi zProdLo B) lam L) =
        1) := by
  let M_mart := bivLdscBettingTestSupermartingale Q hB hhi_bnd hlo_bnd hhi_mean hlo_mean
    hρg hlam
  refine ⟨fun {_α} hα => supermartingale_anytime_ville M_mart hα,
    fun τ {_α} hα => supermartingale_anytime_ville_stopped M_mart τ hα, fun L => ?_⟩
  refine bettingProcess_finite_expect_eq_one Q (bivLdscContrastScore zProdHi zProdLo B) lam L ?_
  rw [rejection_bivLdscContrastScore Q hhi_mean hlo_mean, hρg]
  simp

theorem bivLdscBetting_pos_log_growth {X : Type*} [Fintype X] (Q : Law X)
    {zProdHi zProdLo : X → ℝ} {N₁ N₂ N_s ρ_s ρ_g ℓ_hi ℓ_lo B : ℝ} {M : ℕ}
    (hB : 0 < B) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hρg : ρ_g ≠ 0) (hM : 0 < M)
    (hℓ : ℓ_hi ≠ ℓ_lo)
    (hhi_bnd : ∀ x, |zProdHi x| ≤ B) (hlo_bnd : ∀ x, |zProdLo x| ≤ B)
    (hhi_mean : rejection Q zProdHi = bivLdscExpect N₁ N₂ N_s ρ_s ρ_g M ℓ_hi)
    (hlo_mean : rejection Q zProdLo = bivLdscExpect N₁ N₂ N_s ρ_s ρ_g M ℓ_lo) :
    let μ := ((Real.sqrt (N₁ * N₂) * ρ_g / (M : ℝ)) * (ℓ_hi - ℓ_lo)) / (2 * B)
    let lam := μ / 2
    |lam| ≤ 1 ∧
    (∀ x, 0 < 1 + lam * bivLdscContrastScore zProdHi zProdLo B x) ∧
    0 < μ ^ 2 / 4 ∧
    μ ^ 2 / 4 ≤
      rejection Q (fun x => Real.log (1 + lam * bivLdscContrastScore zProdHi zProdLo B x)) ∧
    ∀ L : ℕ, (L : ℝ) * (μ ^ 2 / 4) ≤
      rejection (iid Q L)
        (fun ω =>
          Real.log (bettingFiniteVal (bivLdscContrastScore zProdHi zProdLo B) lam L ω)) := by
  intro μ lam
  have hZ : ∀ x, |bivLdscContrastScore zProdHi zProdLo B x| ≤ 1 :=
    abs_bivLdscContrastScore_le_one hB hhi_bnd hlo_bnd
  have hμ : rejection Q (bivLdscContrastScore zProdHi zProdLo B) = μ :=
    rejection_bivLdscContrastScore Q hhi_mean hlo_mean
  have hsq_ne : Real.sqrt (N₁ * N₂) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hN₁ hN₂)).ne'
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hM)
  have h2B_ne : (2 * B : ℝ) ≠ 0 := by linarith
  have hℓ_ne : ℓ_hi - ℓ_lo ≠ 0 := sub_ne_zero.mpr hℓ
  have hμ_ne_val : μ ≠ 0 :=
    div_ne_zero (mul_ne_zero (div_ne_zero (mul_ne_zero hsq_ne hρg) hM_ne) hℓ_ne) h2B_ne
  have hμ_ne : rejection Q (bivLdscContrastScore zProdHi zProdLo B) ≠ 0 := by
    rw [hμ]
    exact hμ_ne_val
  have hkelly := bettingProcess_kelly_log_growth Q hZ hμ_ne
  have hμ_abs : |μ| ≤ 1 := by
    rw [← hμ]
    exact abs_rejection_le_one Q hZ
  have hlam : |lam| ≤ 1 := by
    dsimp only [lam]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  rw [hμ] at hkelly
  exact ⟨hlam, fun x => (hkelly.1 x).2, hkelly.2.1, hkelly.2.2.1, hkelly.2.2.2⟩

def bivLdscContrastScoreRat (B zHi zLo : ℚ) : ℚ :=
  (zHi - zLo) / (2 * B)

theorem bivLdscContrastScoreRat_cast (B zHi zLo : ℚ) :
    (bivLdscContrastScoreRat B zHi zLo : ℝ) =
      bivLdscContrastScore (fun p : ℚ × ℚ => (p.1 : ℝ)) (fun p : ℚ × ℚ => (p.2 : ℝ))
        (B : ℝ) (zHi, zLo) := by
  simp [bivLdscContrastScoreRat, bivLdscContrastScore]

def evalBivLdscBettingRat (B lam : ℚ) (obs : List (ℚ × ℚ)) : RatInterval :=
  evalBettingWealthRat
    (obs.map fun p => (lam, RatInterval.point (bivLdscContrastScoreRat B p.1 p.2)))

theorem evalBivLdscBettingRat_mem (B lam : ℚ) (obs : List (ℚ × ℚ)) :
    (evalBivLdscBettingRat B lam obs).containsReal
      (obs.map fun p => 1 + (lam : ℝ) * (((p.1 : ℝ) - (p.2 : ℝ)) / (2 * (B : ℝ)))).prod := by
  unfold evalBivLdscBettingRat
  have hzip :
      List.zipWith (fun p z => 1 + (p.1 : ℝ) * z)
        (obs.map fun p => (lam, RatInterval.point (bivLdscContrastScoreRat B p.1 p.2)))
        (obs.map fun p => (bivLdscContrastScoreRat B p.1 p.2 : ℝ)) =
      obs.map fun p => 1 + (lam : ℝ) * (((p.1 : ℝ) - (p.2 : ℝ)) / (2 * (B : ℝ))) := by
    induction obs with
    | nil => rfl
    | cons _ _ _ =>
      simp [bivLdscContrastScoreRat]
  rw [← hzip]
  clear hzip
  apply evalBettingWealthRat_mem
  induction obs with
  | nil => exact List.Forall₂.nil
  | cons p rest ih => exact List.Forall₂.cons (RatInterval.point_mem _) ih

theorem evalBivLdscBettingRat_ofFn_mem {X : Type*} {L : ℕ} (zHiRat zLoRat : X → ℚ)
    (B lam : ℚ) (obs : Fin L → X) :
    (evalBivLdscBettingRat B lam (List.ofFn fun t => (zHiRat (obs t), zLoRat (obs t)))).containsReal
      (bettingFiniteVal
        (bivLdscContrastScore (fun x => (zHiRat x : ℝ)) (fun x => (zLoRat x : ℝ)) (B : ℝ))
        (lam : ℝ) L obs) := by
  unfold evalBivLdscBettingRat bettingFiniteVal
  rw [List.map_ofFn]
  dsimp only [Function.comp_def]
  simpa only [bivLdscContrastScoreRat, bivLdscContrastScore, Rat.cast_div, Rat.cast_sub,
    Rat.cast_mul, Rat.cast_ofNat] using
    evalBettingWealthRat_ofFn_mem
      (fun t =>
        (lam, RatInterval.point (bivLdscContrastScoreRat B (zHiRat (obs t)) (zLoRat (obs t)))))
      (fun t => (bivLdscContrastScoreRat B (zHiRat (obs t)) (zLoRat (obs t)) : ℝ))
      (fun t => RatInterval.point_mem (bivLdscContrastScoreRat B (zHiRat (obs t)) (zLoRat (obs t))))

theorem bivLdscBetting_computable_ball_confidence_set_sound {X : Type*} [Fintype X] {M L : ℕ}
    (P : Law (Fin L → X)) (Q : Law X) (zHiRat zLoRat : X → ℚ)
    {N₁ N₂ N_s ρ_s ρ_g ℓ_hi ℓ_lo : ℝ} {B lam α δ : ℚ}
    (hB : 0 < B)
    (hhi_bnd : ∀ x, |(zHiRat x : ℝ)| ≤ (B : ℝ))
    (hlo_bnd : ∀ x, |(zLoRat x : ℝ)| ≤ (B : ℝ))
    (hhi_mean : rejection Q (fun x => (zHiRat x : ℝ)) = bivLdscExpect N₁ N₂ N_s ρ_s ρ_g M ℓ_hi)
    (hlo_mean : rejection Q (fun x => (zLoRat x : ℝ)) = bivLdscExpect N₁ N₂ N_s ρ_s ρ_g M ℓ_lo)
    (hρg : ρ_g = 0) (hlam : |(lam : ℝ)| ≤ 1)
    (hα : 0 ≤ α) (hTV : totalVariation P (iid Q L) ≤ (δ : ℝ)) :
    1 - (α : ℝ) ≤ probability P (fun obs =>
      decideConfidenceSetMembershipRat α δ
        (evalBivLdscBettingRat B lam
          (List.ofFn fun t => (zHiRat (obs t), zLoRat (obs t)))) = true) ∧
    probability P (fun obs =>
      decideConfidenceSetRejectionRat α δ
        (evalBivLdscBettingRat B lam
          (List.ofFn fun t => (zHiRat (obs t), zLoRat (obs t)))) = true) ≤ (α : ℝ) := by
  let E := bivLdscBettingFiniteEValue Q (Rat.cast_pos.mpr hB) hhi_bnd hlo_bnd
    hhi_mean hlo_mean hρg hlam L
  exact computable_ball_confidence_set_sound (Θ := Unit)
    (fun _ => E.val)
    (fun _ obs => evalBivLdscBettingRat B lam
      (List.ofFn fun t => (zHiRat (obs t), zLoRat (obs t))))
    P (iid Q L) (θ := ())
    (fun obs => evalBivLdscBettingRat_ofFn_mem zHiRat zLoRat B lam obs)
    E.nonneg E.expect_le_one hα hTV

theorem witness_bivLdsc_betting_rejects_null :
    decideConfidenceSetRejectionRat (1 / 20) (1 / 100)
      (evalBivLdscBettingRat 10 1
        [(9, -3), (8, -2), (7, -3), (10, -2), (4, 6),
         (9, -1), (8, -4), (7, -1), (9, -3), (8, -2)]) = true := by
  decide +kernel

end BivariateLDSCBetting

section MendelianRandomization

noncomputable def mrWald (γ Γ : ℝ) : ℝ :=
  Γ / γ

noncomputable def mrIVW {K : ℕ} (w γ Γ : Fin K → ℝ) : ℝ :=
  (∑ k : Fin K, w k * γ k * Γ k) / (∑ k : Fin K, w k * (γ k) ^ 2)

noncomputable def mrWMean {K : ℕ} (w x : Fin K → ℝ) : ℝ :=
  (∑ k : Fin K, w k * x k) / (∑ k : Fin K, w k)

noncomputable def mrEggerSlope {K : ℕ} (w γ Γ : Fin K → ℝ) : ℝ :=
  (∑ k : Fin K, w k * (γ k - mrWMean w γ) * (Γ k - mrWMean w Γ)) /
    (∑ k : Fin K, w k * (γ k - mrWMean w γ) ^ 2)

noncomputable def mrEggerIntercept {K : ℕ} (w γ Γ : Fin K → ℝ) : ℝ :=
  mrWMean w Γ - mrEggerSlope w γ Γ * mrWMean w γ

noncomputable def cochranQ {K : ℕ} (w γ Γ : Fin K → ℝ) (βHat : ℝ) : ℝ :=
  ∑ k : Fin K, w k * (Γ k - βHat * γ k) ^ 2

theorem cochranQ_nonneg {K : ℕ} {w : Fin K → ℝ} (hw : ∀ k, 0 ≤ w k)
    (γ Γ : Fin K → ℝ) (βHat : ℝ) :
    0 ≤ cochranQ w γ Γ βHat := by
  unfold cochranQ
  exact Finset.sum_nonneg fun k _ => mul_nonneg (hw k) (sq_nonneg _)

theorem cochranQ_eq_zero_iff {K : ℕ} {w : Fin K → ℝ} (hw : ∀ k, 0 < w k)
    (γ Γ : Fin K → ℝ) (βHat : ℝ) :
    cochranQ w γ Γ βHat = 0 ↔ ∀ k : Fin K, Γ k = βHat * γ k := by
  unfold cochranQ
  rw [Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_nonneg (hw k).le (sq_nonneg _)]
  constructor
  · intro h k
    have hk := h k (Finset.mem_univ k)
    rcases mul_eq_zero.mp hk with hwk | hsq
    · exact absurd hwk (hw k).ne'
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · intro h k _
    rw [h k, sub_self, sq, mul_zero, mul_zero]

theorem mrWald_consistent {γ Γ β : ℝ} (hγ : γ ≠ 0) (hΓ : Γ = β * γ) :
    mrWald γ Γ = β := by
  unfold mrWald
  rw [hΓ, mul_div_cancel_right₀ β hγ]

theorem mrIVW_consistent_no_pleiotropy {K : ℕ} (w γ Γ : Fin K → ℝ) (β : ℝ)
    (hdenom : ∑ k : Fin K, w k * (γ k) ^ 2 ≠ 0)
    (hΓ : ∀ k, Γ k = β * γ k) :
    mrIVW w γ Γ = β := by
  unfold mrIVW
  have hnum : ∑ k : Fin K, w k * γ k * Γ k = β * ∑ k : Fin K, w k * (γ k) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hΓ k]
    ring
  rw [hnum, mul_div_cancel_right₀ β hdenom]

theorem mrIVW_biased_under_directional_pleiotropy {K : ℕ} (w γ Γ α_p : Fin K → ℝ) (β : ℝ)
    (hΓ : ∀ k, Γ k = α_p k + β * γ k)
    (hdenom : ∑ k : Fin K, w k * (γ k) ^ 2 ≠ 0) :
    mrIVW w γ Γ =
      β + (∑ k : Fin K, w k * γ k * α_p k) / (∑ k : Fin K, w k * (γ k) ^ 2) ∧
    (∀ α₀ : ℝ, α₀ ≠ 0 → (∀ k, α_p k = α₀) → (∑ k : Fin K, w k * γ k ≠ 0) →
      mrIVW w γ Γ ≠ β) := by
  have hdecomp :
      mrIVW w γ Γ =
        β + (∑ k : Fin K, w k * γ k * α_p k) / (∑ k : Fin K, w k * (γ k) ^ 2) := by
    unfold mrIVW
    have hnum : ∑ k : Fin K, w k * γ k * Γ k =
        (∑ k : Fin K, w k * γ k * α_p k) + β * ∑ k : Fin K, w k * (γ k) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hΓ k]
      ring
    rw [hnum, add_div, mul_div_cancel_right₀ β hdenom, add_comm]
  refine ⟨hdecomp, fun α₀ hα₀ hconst hwg => ?_⟩
  rw [hdecomp]
  have hnum_ne : ∑ k : Fin K, w k * γ k * α_p k ≠ 0 := by
    have hfact : ∑ k : Fin K, w k * γ k * α_p k = (∑ k : Fin K, w k * γ k) * α₀ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hconst k]
    rw [hfact]
    exact mul_ne_zero hwg hα₀
  have hbias_ne :
      (∑ k : Fin K, w k * γ k * α_p k) / (∑ k : Fin K, w k * (γ k) ^ 2) ≠ 0 :=
    div_ne_zero hnum_ne hdenom
  intro heq
  apply hbias_ne
  linarith

theorem mrEgger_consistent_under_InSIDE {K : ℕ} (w γ Γ α_p : Fin K → ℝ) (β : ℝ)
    (hΓ : ∀ k, Γ k = α_p k + β * γ k)
    (hvar : ∑ k : Fin K, w k * (γ k - mrWMean w γ) ^ 2 ≠ 0)
    (hwsum : ∑ k : Fin K, w k ≠ 0)
    (hInSIDE : ∑ k : Fin K, w k * (γ k - mrWMean w γ) * (α_p k - mrWMean w α_p) = 0) :
    mrEggerSlope w γ Γ = β ∧ mrEggerIntercept w γ Γ = mrWMean w α_p := by
  have hmean : mrWMean w Γ = mrWMean w α_p + β * mrWMean w γ := by
    unfold mrWMean
    have hnum : ∑ k : Fin K, w k * Γ k =
        (∑ k : Fin K, w k * α_p k) + β * ∑ k : Fin K, w k * γ k := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hΓ k]
      ring
    rw [hnum]
    field_simp [hwsum]
  have hslope : mrEggerSlope w γ Γ = β := by
    unfold mrEggerSlope
    have hnum : ∑ k : Fin K, w k * (γ k - mrWMean w γ) * (Γ k - mrWMean w Γ) =
        (∑ k : Fin K, w k * (γ k - mrWMean w γ) * (α_p k - mrWMean w α_p)) +
          β * ∑ k : Fin K, w k * (γ k - mrWMean w γ) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hΓ k, hmean]
      ring
    rw [hnum, hInSIDE, zero_add, mul_div_cancel_right₀ β hvar]
  refine ⟨hslope, ?_⟩
  unfold mrEggerIntercept
  rw [hmean, hslope]
  ring

noncomputable def weakIvRatio (β F : ℝ) : ℝ :=
  β * F / (F + 1)

theorem abs_weakIvRatio_lt {β F : ℝ} (hβ : β ≠ 0) (hF : 0 < F) :
    |weakIvRatio β F| < |β| := by
  have hF1 : 0 < F + 1 := by linarith
  have hfrac_lt : F / (F + 1) < 1 := (div_lt_one hF1).mpr (by linarith)
  have hβ_pos : 0 < |β| := abs_pos.mpr hβ
  unfold weakIvRatio
  rw [mul_div_assoc, abs_mul, abs_of_pos (div_pos hF hF1)]
  calc
    |β| * (F / (F + 1)) < |β| * 1 := mul_lt_mul_of_pos_left hfrac_lt hβ_pos
    _ = |β| := mul_one _

theorem mrIVW_weak_instrument_attenuation {K : ℕ} {Ω : Type*} [Fintype Ω] (Q : Law Ω)
    (w γ σ_u : Fin K → ℝ) (u v : Fin K → Ω → ℝ) (β : ℝ)
    (hu_mean : ∀ k, rejection Q (u k) = 0)
    (hv_mean : ∀ k, rejection Q (v k) = 0)
    (huv : ∀ k, rejection Q (fun ω => u k ω * v k ω) = 0)
    (hu_var : ∀ k, rejection Q (fun ω => (u k ω) ^ 2) = (σ_u k) ^ 2)
    (hnoise_pos : 0 < ∑ k : Fin K, w k * (σ_u k) ^ 2)
    (hsig_pos : 0 < ∑ k : Fin K, w k * (γ k) ^ 2) :
    let F := (∑ k : Fin K, w k * (γ k) ^ 2) / (∑ k : Fin K, w k * (σ_u k) ^ 2)
    rejection Q (fun ω => ∑ k : Fin K, w k * (γ k + u k ω) * (β * γ k + v k ω)) /
      rejection Q (fun ω => ∑ k : Fin K, w k * (γ k + u k ω) ^ 2) = weakIvRatio β F ∧
    (β ≠ 0 → |weakIvRatio β F| < |β|) := by
  intro F
  have hnum :
      rejection Q (fun ω => ∑ k : Fin K, w k * (γ k + u k ω) * (β * γ k + v k ω)) =
        β * ∑ k : Fin K, w k * (γ k) ^ 2 := by
    rw [rejection_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hexp : (fun ω => w k * (γ k + u k ω) * (β * γ k + v k ω)) = fun ω =>
        w k * β * (γ k) ^ 2 + (w k * γ k) * v k ω + (w k * β * γ k) * u k ω +
          w k * (u k ω * v k ω) := by
      funext ω
      ring
    rw [hexp, rejection_add, rejection_add, rejection_add, rejection_const,
      rejection_const_mul, rejection_const_mul, rejection_const_mul,
      hv_mean k, hu_mean k, huv k]
    ring
  have hden :
      rejection Q (fun ω => ∑ k : Fin K, w k * (γ k + u k ω) ^ 2) =
        (∑ k : Fin K, w k * (γ k) ^ 2) + (∑ k : Fin K, w k * (σ_u k) ^ 2) := by
    rw [rejection_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hexp : (fun ω => w k * (γ k + u k ω) ^ 2) = fun ω =>
        w k * (γ k) ^ 2 + (2 * w k * γ k) * u k ω + w k * (u k ω) ^ 2 := by
      funext ω
      ring
    rw [hexp, rejection_add, rejection_add, rejection_const,
      rejection_const_mul, rejection_const_mul, hu_mean k, hu_var k]
    ring
  have hF_pos : 0 < F := div_pos hsig_pos hnoise_pos
  have hsum_ne : (∑ k : Fin K, w k * (γ k) ^ 2) + (∑ k : Fin K, w k * (σ_u k) ^ 2) ≠ 0 := by
    linarith
  have hF1_ne : F + 1 ≠ 0 := by linarith
  have hratio :
      rejection Q (fun ω => ∑ k : Fin K, w k * (γ k + u k ω) * (β * γ k + v k ω)) /
        rejection Q (fun ω => ∑ k : Fin K, w k * (γ k + u k ω) ^ 2) = weakIvRatio β F := by
    rw [hnum, hden]
    unfold weakIvRatio
    dsimp only [F]
    field_simp [hnoise_pos.ne', hsum_ne, hF1_ne]
  exact ⟨hratio, fun hβ => abs_weakIvRatio_lt hβ hF_pos⟩

end MendelianRandomization

section MREggerBetting

noncomputable def mrEggerCausalScore {X : Type*} (γ Γ : X → ℝ) (μ_γ μ_Γ B : ℝ) (x : X) : ℝ :=
  ((γ x - μ_γ) * (Γ x - μ_Γ)) / B

theorem abs_mrEggerCausalScore_le_one {X : Type*} {γ Γ : X → ℝ} {μ_γ μ_Γ B : ℝ}
    (hB : 0 < B) (hbnd : ∀ x, |(γ x - μ_γ) * (Γ x - μ_Γ)| ≤ B) (x : X) :
    |mrEggerCausalScore γ Γ μ_γ μ_Γ B x| ≤ 1 := by
  unfold mrEggerCausalScore
  rw [abs_div, abs_of_pos hB, div_le_one hB]
  exact hbnd x

theorem rejection_mrEggerCausalScore {X : Type*} [Fintype X] (Q : Law X)
    {γ Γ α_p : X → ℝ} {μ_γ μ_Γ β B : ℝ}
    (hμγ : rejection Q γ = μ_γ)
    (hΓ : ∀ x, Γ x = α_p x + β * γ x)
    (hInSIDE : rejection Q (fun x => (γ x - μ_γ) * (α_p x - rejection Q α_p)) = 0) :
    rejection Q (mrEggerCausalScore γ Γ μ_γ μ_Γ B) =
      (β * rejection Q (fun x => (γ x - μ_γ) ^ 2)) / B := by
  have hfun : mrEggerCausalScore γ Γ μ_γ μ_Γ B = fun x =>
      B⁻¹ * ((γ x - μ_γ) * (α_p x - rejection Q α_p) +
        β * (γ x - μ_γ) ^ 2 + (rejection Q α_p + β * μ_γ - μ_Γ) * (γ x - μ_γ)) := by
    funext x
    unfold mrEggerCausalScore
    rw [hΓ x, div_eq_inv_mul]
    ring
  have hcent : rejection Q (fun x => γ x - μ_γ) = 0 := by
    rw [rejection_sub, rejection_const, hμγ, sub_self]
  rw [hfun, rejection_const_mul, rejection_add, rejection_add,
    rejection_const_mul, rejection_const_mul, hInSIDE, hcent]
  ring

noncomputable def mrEggerBettingProcess {X : Type*} (γ Γ : X → ℝ) (μ_γ μ_Γ B lam : ℝ) :
    ℕ → (ℕ → X) → ℝ :=
  bettingProcess (mrEggerCausalScore γ Γ μ_γ μ_Γ B) lam

noncomputable def mrEggerBettingTestSupermartingale {X : Type*} [Fintype X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] (Q : Law X)
    {γ Γ α_p : X → ℝ} {μ_γ μ_Γ β B lam : ℝ}
    (hB : 0 < B) (hbnd : ∀ x, |(γ x - μ_γ) * (Γ x - μ_Γ)| ≤ B)
    (hμγ : rejection Q γ = μ_γ) (hΓ : ∀ x, Γ x = α_p x + β * γ x)
    (hInSIDE : rejection Q (fun x => (γ x - μ_γ) * (α_p x - rejection Q α_p)) = 0)
    (hβ : β = 0) (hlam : |lam| ≤ 1) :
    TestSupermartingale (coordFiltration X) (iidStreamMeasure Q) :=
  bettingProcess_testSupermartingale Q (mrEggerCausalScore γ Γ μ_γ μ_Γ B) lam
    (fun x => one_add_mul_nonneg_of_abs_le_one hlam
      (abs_mrEggerCausalScore_le_one hB hbnd x))
    (by
      rw [rejection_mrEggerCausalScore Q hμγ hΓ hInSIDE, hβ]
      simp)

noncomputable def mrEggerBettingFiniteEValue {X : Type*} [Fintype X] (Q : Law X)
    {γ Γ α_p : X → ℝ} {μ_γ μ_Γ β B lam : ℝ}
    (hB : 0 < B) (hbnd : ∀ x, |(γ x - μ_γ) * (Γ x - μ_Γ)| ≤ B)
    (hμγ : rejection Q γ = μ_γ) (hΓ : ∀ x, Γ x = α_p x + β * γ x)
    (hInSIDE : rejection Q (fun x => (γ x - μ_γ) * (α_p x - rejection Q α_p)) = 0)
    (hβ : β = 0) (hlam : |lam| ≤ 1) (L : ℕ) :
    FiniteEValue (iid Q L) :=
  bettingProcess_finiteEValue Q (mrEggerCausalScore γ Γ μ_γ μ_Γ B) lam L
    (fun x => one_add_mul_nonneg_of_abs_le_one hlam
      (abs_mrEggerCausalScore_le_one hB hbnd x))
    (by
      rw [rejection_mrEggerCausalScore Q hμγ hΓ hInSIDE, hβ]
      simp)

theorem mrEggerBetting_null_valid {X : Type*} [Fintype X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] (Q : Law X)
    {γ Γ α_p : X → ℝ} {μ_γ μ_Γ β B lam : ℝ}
    (hB : 0 < B) (hbnd : ∀ x, |(γ x - μ_γ) * (Γ x - μ_Γ)| ≤ B)
    (hμγ : rejection Q γ = μ_γ) (hΓ : ∀ x, Γ x = α_p x + β * γ x)
    (hInSIDE : rejection Q (fun x => (γ x - μ_γ) * (α_p x - rejection Q α_p)) = 0)
    (hβ : β = 0) (hlam : |lam| ≤ 1) :
    (∀ {α : ℝ}, 0 < α →
      (iidStreamMeasure Q).real
        {ω | ∃ t : ℕ, 1 / α ≤ mrEggerBettingProcess γ Γ μ_γ μ_Γ B lam t ω} ≤ α) ∧
    (∀ (τ : (ℕ → X) → ℕ) {α : ℝ}, 0 < α →
      (iidStreamMeasure Q).real
        {ω | 1 / α ≤ mrEggerBettingProcess γ Γ μ_γ μ_Γ B lam (τ ω) ω} ≤ α) ∧
    (∀ L : ℕ,
      rejection (iid Q L) (bettingFiniteVal (mrEggerCausalScore γ Γ μ_γ μ_Γ B) lam L) =
        1) := by
  let M_mart := mrEggerBettingTestSupermartingale Q hB hbnd hμγ hΓ hInSIDE hβ hlam
  refine ⟨fun {_α} hα => supermartingale_anytime_ville M_mart hα,
    fun τ {_α} hα => supermartingale_anytime_ville_stopped M_mart τ hα, fun L => ?_⟩
  refine bettingProcess_finite_expect_eq_one Q (mrEggerCausalScore γ Γ μ_γ μ_Γ B) lam L ?_
  rw [rejection_mrEggerCausalScore Q hμγ hΓ hInSIDE, hβ]
  simp

theorem mrEggerBetting_pos_log_growth {X : Type*} [Fintype X] (Q : Law X)
    {γ Γ α_p : X → ℝ} {μ_γ μ_Γ β B : ℝ}
    (hB : 0 < B) (hβ : β ≠ 0)
    (hvar : 0 < rejection Q (fun x => (γ x - μ_γ) ^ 2))
    (hbnd : ∀ x, |(γ x - μ_γ) * (Γ x - μ_Γ)| ≤ B)
    (hμγ : rejection Q γ = μ_γ) (hΓ : ∀ x, Γ x = α_p x + β * γ x)
    (hInSIDE : rejection Q (fun x => (γ x - μ_γ) * (α_p x - rejection Q α_p)) = 0) :
    let μ := (β * rejection Q (fun x => (γ x - μ_γ) ^ 2)) / B
    let lam := μ / 2
    |lam| ≤ 1 ∧
    (∀ x, 0 < 1 + lam * mrEggerCausalScore γ Γ μ_γ μ_Γ B x) ∧
    0 < μ ^ 2 / 4 ∧
    μ ^ 2 / 4 ≤ rejection Q (fun x => Real.log (1 + lam * mrEggerCausalScore γ Γ μ_γ μ_Γ B x)) ∧
    ∀ L : ℕ, (L : ℝ) * (μ ^ 2 / 4) ≤
      rejection (iid Q L)
        (fun ω => Real.log (bettingFiniteVal (mrEggerCausalScore γ Γ μ_γ μ_Γ B) lam L ω)) := by
  intro μ lam
  have hZ : ∀ x, |mrEggerCausalScore γ Γ μ_γ μ_Γ B x| ≤ 1 :=
    abs_mrEggerCausalScore_le_one hB hbnd
  have hμ : rejection Q (mrEggerCausalScore γ Γ μ_γ μ_Γ B) = μ :=
    rejection_mrEggerCausalScore Q hμγ hΓ hInSIDE
  have hμ_ne_val : μ ≠ 0 := div_ne_zero (mul_ne_zero hβ hvar.ne') hB.ne'
  have hμ_ne : rejection Q (mrEggerCausalScore γ Γ μ_γ μ_Γ B) ≠ 0 := by
    rw [hμ]
    exact hμ_ne_val
  have hkelly := bettingProcess_kelly_log_growth Q hZ hμ_ne
  have hμ_abs : |μ| ≤ 1 := by
    rw [← hμ]
    exact abs_rejection_le_one Q hZ
  have hlam : |lam| ≤ 1 := by
    dsimp only [lam]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  rw [hμ] at hkelly
  exact ⟨hlam, fun x => (hkelly.1 x).2, hkelly.2.1, hkelly.2.2.1, hkelly.2.2.2⟩

def mrEggerCausalScoreRat (B μγ μΓ γ Γ : ℚ) : ℚ :=
  ((γ - μγ) * (Γ - μΓ)) / B

theorem mrEggerCausalScoreRat_cast (B μγ μΓ γ Γ : ℚ) :
    (mrEggerCausalScoreRat B μγ μΓ γ Γ : ℝ) =
      mrEggerCausalScore (fun p : ℚ × ℚ => (p.1 : ℝ)) (fun p : ℚ × ℚ => (p.2 : ℝ))
        (μγ : ℝ) (μΓ : ℝ) (B : ℝ) (γ, Γ) := by
  simp [mrEggerCausalScoreRat, mrEggerCausalScore]

def evalMrEggerBettingRat (B μγ μΓ lam : ℚ) (obs : List (ℚ × ℚ)) : RatInterval :=
  evalBettingWealthRat
    (obs.map fun p => (lam, RatInterval.point (mrEggerCausalScoreRat B μγ μΓ p.1 p.2)))

theorem evalMrEggerBettingRat_mem (B μγ μΓ lam : ℚ) (obs : List (ℚ × ℚ)) :
    (evalMrEggerBettingRat B μγ μΓ lam obs).containsReal
      (obs.map fun p =>
        1 + (lam : ℝ) * ((((p.1 : ℝ) - (μγ : ℝ)) * ((p.2 : ℝ) - (μΓ : ℝ))) / (B : ℝ))).prod := by
  unfold evalMrEggerBettingRat
  have hzip :
      List.zipWith (fun p z => 1 + (p.1 : ℝ) * z)
        (obs.map fun p => (lam, RatInterval.point (mrEggerCausalScoreRat B μγ μΓ p.1 p.2)))
        (obs.map fun p => (mrEggerCausalScoreRat B μγ μΓ p.1 p.2 : ℝ)) =
      obs.map fun p =>
        1 + (lam : ℝ) * ((((p.1 : ℝ) - (μγ : ℝ)) * ((p.2 : ℝ) - (μΓ : ℝ))) / (B : ℝ)) := by
    induction obs with
    | nil => rfl
    | cons _ _ _ =>
      simp [mrEggerCausalScoreRat]
  rw [← hzip]
  clear hzip
  apply evalBettingWealthRat_mem
  induction obs with
  | nil => exact List.Forall₂.nil
  | cons p rest ih => exact List.Forall₂.cons (RatInterval.point_mem _) ih

theorem evalMrEggerBettingRat_ofFn_mem {X : Type*} {L : ℕ} (γRat ΓRat : X → ℚ)
    (B μγ μΓ lam : ℚ) (obs : Fin L → X) :
    (evalMrEggerBettingRat B μγ μΓ lam
      (List.ofFn fun t => (γRat (obs t), ΓRat (obs t)))).containsReal
      (bettingFiniteVal
        (mrEggerCausalScore (fun x => (γRat x : ℝ)) (fun x => (ΓRat x : ℝ))
          (μγ : ℝ) (μΓ : ℝ) (B : ℝ))
        (lam : ℝ) L obs) := by
  unfold evalMrEggerBettingRat bettingFiniteVal
  rw [List.map_ofFn]
  dsimp only [Function.comp_def]
  simpa only [mrEggerCausalScoreRat, mrEggerCausalScore, Rat.cast_div, Rat.cast_mul,
    Rat.cast_sub] using
    evalBettingWealthRat_ofFn_mem
      (fun t =>
        (lam, RatInterval.point (mrEggerCausalScoreRat B μγ μΓ (γRat (obs t)) (ΓRat (obs t)))))
      (fun t => (mrEggerCausalScoreRat B μγ μΓ (γRat (obs t)) (ΓRat (obs t)) : ℝ))
      (fun t =>
        RatInterval.point_mem (mrEggerCausalScoreRat B μγ μΓ (γRat (obs t)) (ΓRat (obs t))))

theorem mrEggerBetting_computable_ball_confidence_set_sound {X : Type*} [Fintype X] {L : ℕ}
    (P : Law (Fin L → X)) (Q : Law X) (γRat ΓRat : X → ℚ) (α_p : X → ℝ)
    {β : ℝ} {B μγ μΓ lam α δ : ℚ}
    (hB : 0 < B)
    (hbnd : ∀ x, |((γRat x : ℝ) - (μγ : ℝ)) * ((ΓRat x : ℝ) - (μΓ : ℝ))| ≤ (B : ℝ))
    (hμγ : rejection Q (fun x => (γRat x : ℝ)) = (μγ : ℝ))
    (hΓ : ∀ x, (ΓRat x : ℝ) = α_p x + β * (γRat x : ℝ))
    (hInSIDE : rejection Q (fun x => ((γRat x : ℝ) - (μγ : ℝ)) * (α_p x - rejection Q α_p)) = 0)
    (hβ : β = 0) (hlam : |(lam : ℝ)| ≤ 1)
    (hα : 0 ≤ α) (hTV : totalVariation P (iid Q L) ≤ (δ : ℝ)) :
    1 - (α : ℝ) ≤ probability P (fun obs =>
      decideConfidenceSetMembershipRat α δ
        (evalMrEggerBettingRat B μγ μΓ lam
          (List.ofFn fun t => (γRat (obs t), ΓRat (obs t)))) = true) ∧
    probability P (fun obs =>
      decideConfidenceSetRejectionRat α δ
        (evalMrEggerBettingRat B μγ μΓ lam
          (List.ofFn fun t => (γRat (obs t), ΓRat (obs t)))) = true) ≤ (α : ℝ) := by
  let E := mrEggerBettingFiniteEValue Q (Rat.cast_pos.mpr hB) hbnd hμγ hΓ hInSIDE hβ hlam L
  exact computable_ball_confidence_set_sound (Θ := Unit)
    (fun _ => E.val)
    (fun _ obs => evalMrEggerBettingRat B μγ μΓ lam
      (List.ofFn fun t => (γRat (obs t), ΓRat (obs t))))
    P (iid Q L) (θ := ())
    (fun obs => evalMrEggerBettingRat_ofFn_mem γRat ΓRat B μγ μΓ lam obs)
    E.nonneg E.expect_le_one hα hTV

theorem witness_mrEgger_betting_rejects_null :
    decideConfidenceSetRejectionRat (1 / 20) (1 / 100)
      (evalMrEggerBettingRat 4 0 1 1
        [(2, 5 / 2), (-2, -1 / 2), (3 / 2, 5 / 2), (-3 / 2, -1 / 2),
         (1, 2), (-1, 0), (1, 1 / 2), (2, 5 / 2), (-2, -1 / 2),
         (3 / 2, 5 / 2), (-3 / 2, -1 / 2)]) = true := by
  decide +kernel

end MREggerBetting

end Rhone.Statistics.Gwas.GeneticCorrelation
