/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Statistics.EValues.BallEnclosure
public import Rhone.Statistics.EValues.CompositeNullBetting

/-! # LD score regression, stratified heritability, polygenic portability, and LDSC betting -/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory
open Rhone.Statistics.DependenceBudget Rhone.Statistics.DependentPairedTest
open Rhone.Statistics.EValues
open scoped BigOperators ENNReal MeasureTheory Topology

namespace Rhone.Statistics.Gwas.LdScore

section LDScoreRegression

def ldScore {M : ℕ} (r : Fin M → Fin M → ℝ) (j : Fin M) : ℝ :=
  ∑ k : Fin M, (r j k) ^ 2

def stratLdScore {M C : ℕ} (r : Fin M → Fin M → ℝ) (annot : Fin M → Fin C → ℝ)
    (j : Fin M) (c : Fin C) : ℝ :=
  ∑ k : Fin M, annot k c * (r j k) ^ 2

theorem one_le_ldScore {M : ℕ} (r : Fin M → Fin M → ℝ) (j : Fin M) (hdiag : r j j = 1) :
    1 ≤ ldScore r j := by
  unfold ldScore
  calc
    (1 : ℝ) = (r j j) ^ 2 := by rw [hdiag]; norm_num
    _ ≤ ∑ k : Fin M, (r j k) ^ 2 :=
      Finset.single_le_sum (fun k _ => sq_nonneg (r j k)) (Finset.mem_univ j)

theorem stratLdScore_universal_eq_ldScore {M : ℕ} (r : Fin M → Fin M → ℝ) (j : Fin M) :
    stratLdScore r (fun _ (_ : Fin 1) => 1) j 0 = ldScore r j := by
  simp [stratLdScore, ldScore]

noncomputable def gwasZ {M : ℕ} {Ω : Type*} (N : ℝ) (r : Fin M → Fin M → ℝ)
    (β δ ε : Fin M → Ω → ℝ) (j : Fin M) (ω : Ω) : ℝ :=
  Real.sqrt N * (∑ k : Fin M, r j k * β k ω) + Real.sqrt N * δ j ω + ε j ω

noncomputable def gwasChiSq {M : ℕ} {Ω : Type*} (N : ℝ) (r : Fin M → Fin M → ℝ)
    (β δ ε : Fin M → Ω → ℝ) (j : Fin M) (ω : Ω) : ℝ :=
  (gwasZ N r β δ ε j ω) ^ 2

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

theorem gwasChiSq_expect_general {M : ℕ} {Ω : Type*} [Fintype Ω] (Q : Law Ω)
    {N : ℝ} (hN : 0 ≤ N) (r : Fin M → Fin M → ℝ) (β δ ε : Fin M → Ω → ℝ)
    (j : Fin M) (v : Fin M → ℝ) (a : ℝ)
    (hβ_uncorr : ∀ k₁ k₂, k₁ ≠ k₂ → rejection Q (fun ω => β k₁ ω * β k₂ ω) = 0)
    (hβ_var : ∀ k, rejection Q (fun ω => (β k ω) ^ 2) = v k)
    (hβδ : ∀ k, rejection Q (fun ω => β k ω * δ j ω) = 0)
    (hβε : ∀ k, rejection Q (fun ω => β k ω * ε j ω) = 0)
    (hδε : rejection Q (fun ω => δ j ω * ε j ω) = 0)
    (hδ_var : rejection Q (fun ω => (δ j ω) ^ 2) = a)
    (hε_var : rejection Q (fun ω => (ε j ω) ^ 2) = 1) :
    rejection Q (gwasChiSq N r β δ ε j) =
      1 + N * a + N * ∑ k : Fin M, (r j k) ^ 2 * v k := by
  let S : Ω → ℝ := fun ω => ∑ k : Fin M, r j k * β k ω
  have hsqN : (Real.sqrt N) ^ 2 = N := Real.sq_sqrt hN
  have hexpand : gwasChiSq N r β δ ε j = fun ω =>
      N * (S ω) ^ 2 + N * (δ j ω) ^ 2 + (ε j ω) ^ 2 +
        (2 * N) * (S ω * δ j ω) + (2 * Real.sqrt N) * (S ω * ε j ω) +
        (2 * Real.sqrt N) * (δ j ω * ε j ω) := by
    funext ω
    unfold gwasChiSq gwasZ
    dsimp only [S]
    calc
      (Real.sqrt N * (∑ k : Fin M, r j k * β k ω) + Real.sqrt N * δ j ω + ε j ω) ^ 2
        = (Real.sqrt N) ^ 2 * (∑ k : Fin M, r j k * β k ω) ^ 2 +
            (Real.sqrt N) ^ 2 * (δ j ω) ^ 2 + (ε j ω) ^ 2 +
            (2 * (Real.sqrt N) ^ 2) * ((∑ k : Fin M, r j k * β k ω) * δ j ω) +
            (2 * Real.sqrt N) * ((∑ k : Fin M, r j k * β k ω) * ε j ω) +
            (2 * Real.sqrt N) * (δ j ω * ε j ω) := by ring
      _ = N * (∑ k : Fin M, r j k * β k ω) ^ 2 + N * (δ j ω) ^ 2 + (ε j ω) ^ 2 +
            (2 * N) * ((∑ k : Fin M, r j k * β k ω) * δ j ω) +
            (2 * Real.sqrt N) * ((∑ k : Fin M, r j k * β k ω) * ε j ω) +
            (2 * Real.sqrt N) * (δ j ω * ε j ω) := by rw [hsqN]
  have hS_sq : rejection Q (fun ω => (S ω) ^ 2) = ∑ k : Fin M, (r j k) ^ 2 * v k := by
    have hfun : (fun ω => (S ω) ^ 2) = fun ω =>
        ∑ k₁ : Fin M, ∑ k₂ : Fin M, (r j k₁ * r j k₂) * (β k₁ ω * β k₂ ω) := by
      funext ω
      dsimp only [S]
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₂ _ => ?_
      ring
    rw [hfun, rejection_sum]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [rejection_sum]
    rw [Finset.sum_eq_single k₁]
    · rw [rejection_const_mul]
      have hsqβ : (fun ω => β k₁ ω * β k₁ ω) = fun ω => (β k₁ ω) ^ 2 := by
        funext ω
        exact (sq (β k₁ ω)).symm
      rw [hsqβ, hβ_var k₁, sq]
    · intro k₂ _ hne
      rw [rejection_const_mul, hβ_uncorr k₁ k₂ hne.symm, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_univ k₁) hnot
  have hSδ : rejection Q (fun ω => S ω * δ j ω) = 0 := by
    have hfun : (fun ω => S ω * δ j ω) = fun ω => ∑ k : Fin M, r j k * (β k ω * δ j ω) := by
      funext ω
      dsimp only [S]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hfun, rejection_sum]
    exact Finset.sum_eq_zero fun k _ => by rw [rejection_const_mul, hβδ k, mul_zero]
  have hSε : rejection Q (fun ω => S ω * ε j ω) = 0 := by
    have hfun : (fun ω => S ω * ε j ω) = fun ω => ∑ k : Fin M, r j k * (β k ω * ε j ω) := by
      funext ω
      dsimp only [S]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hfun, rejection_sum]
    exact Finset.sum_eq_zero fun k _ => by rw [rejection_const_mul, hβε k, mul_zero]
  rw [hexpand, rejection_add, rejection_add, rejection_add, rejection_add, rejection_add,
    rejection_const_mul, rejection_const_mul, rejection_const_mul, rejection_const_mul,
    rejection_const_mul, hS_sq, hδ_var, hε_var, hSδ, hSε, hδε]
  ring

theorem ldsc_chiSq_expect {M : ℕ} {Ω : Type*} [Fintype Ω] (Q : Law Ω)
    {N : ℝ} (hN : 0 ≤ N) (r : Fin M → Fin M → ℝ) (β δ ε : Fin M → Ω → ℝ)
    (j : Fin M) (h2 a : ℝ)
    (hβ_uncorr : ∀ k₁ k₂, k₁ ≠ k₂ → rejection Q (fun ω => β k₁ ω * β k₂ ω) = 0)
    (hβ_var : ∀ k, rejection Q (fun ω => (β k ω) ^ 2) = h2 / (M : ℝ))
    (hβδ : ∀ k, rejection Q (fun ω => β k ω * δ j ω) = 0)
    (hβε : ∀ k, rejection Q (fun ω => β k ω * ε j ω) = 0)
    (hδε : rejection Q (fun ω => δ j ω * ε j ω) = 0)
    (hδ_var : rejection Q (fun ω => (δ j ω) ^ 2) = a)
    (hε_var : rejection Q (fun ω => (ε j ω) ^ 2) = 1) :
    rejection Q (gwasChiSq N r β δ ε j) =
      1 + N * a + (N * h2 / (M : ℝ)) * ldScore r j := by
  rw [gwasChiSq_expect_general Q hN r β δ ε j (fun _ => h2 / (M : ℝ)) a
    hβ_uncorr hβ_var hβδ hβε hδε hδ_var hε_var]
  rw [← Finset.sum_mul]
  unfold ldScore
  ring

theorem stratLdsc_chiSq_expect {M C : ℕ} {Ω : Type*} [Fintype Ω] (Q : Law Ω)
    {N : ℝ} (hN : 0 ≤ N) (r : Fin M → Fin M → ℝ) (annot : Fin M → Fin C → ℝ)
    (β δ ε : Fin M → Ω → ℝ) (j : Fin M) (τ : Fin C → ℝ) (a : ℝ)
    (hβ_uncorr : ∀ k₁ k₂, k₁ ≠ k₂ → rejection Q (fun ω => β k₁ ω * β k₂ ω) = 0)
    (hβ_var : ∀ k, rejection Q (fun ω => (β k ω) ^ 2) = ∑ c : Fin C, annot k c * τ c)
    (hβδ : ∀ k, rejection Q (fun ω => β k ω * δ j ω) = 0)
    (hβε : ∀ k, rejection Q (fun ω => β k ω * ε j ω) = 0)
    (hδε : rejection Q (fun ω => δ j ω * ε j ω) = 0)
    (hδ_var : rejection Q (fun ω => (δ j ω) ^ 2) = a)
    (hε_var : rejection Q (fun ω => (ε j ω) ^ 2) = 1) :
    rejection Q (gwasChiSq N r β δ ε j) =
      1 + N * a + N * ∑ c : Fin C, τ c * stratLdScore r annot j c := by
  rw [gwasChiSq_expect_general Q hN r β δ ε j (fun k => ∑ c : Fin C, annot k c * τ c) a
    hβ_uncorr hβ_var hβδ hβε hδε hδ_var hε_var]
  congr 1
  congr 1
  calc
    ∑ k : Fin M, (r j k) ^ 2 * ∑ c : Fin C, annot k c * τ c
      = ∑ k : Fin M, ∑ c : Fin C, τ c * (annot k c * (r j k) ^ 2) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          ring
    _ = ∑ c : Fin C, ∑ k : Fin M, τ c * (annot k c * (r j k) ^ 2) := Finset.sum_comm
    _ = ∑ c : Fin C, τ c * stratLdScore r annot j c := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [← Finset.mul_sum]
          rfl

theorem stratLdsc_reduces_to_ldsc {M : ℕ} (N h2 a : ℝ) (r : Fin M → Fin M → ℝ) (j : Fin M) :
    1 + N * a + N * ∑ c : Fin 1, (fun _ => h2 / (M : ℝ)) c *
      stratLdScore r (fun _ (_ : Fin 1) => 1) j c =
    1 + N * a + (N * h2 / (M : ℝ)) * ldScore r j := by
  simp only [Fin.sum_univ_one, stratLdScore_universal_eq_ldScore]
  ring

noncomputable def ldscExpect (N h2 a : ℝ) {M : ℕ} (r : Fin M → Fin M → ℝ) (j : Fin M) : ℝ :=
  1 + N * a + (N * h2 / (M : ℝ)) * ldScore r j

theorem ldsc_slope_identifies_heritability {M : ℕ} (N h2 a : ℝ)
    (r : Fin M → Fin M → ℝ) {j₁ j₂ : Fin M}
    (hne : ldScore r j₁ ≠ ldScore r j₂) :
    (ldscExpect N h2 a r j₂ - ldscExpect N h2 a r j₁) / (ldScore r j₂ - ldScore r j₁) =
      N * h2 / (M : ℝ) := by
  have hsub : ldScore r j₂ - ldScore r j₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  unfold ldscExpect
  field_simp [hsub]
  ring

theorem ldsc_recover_h2 {M : ℕ} {N : ℝ} (hN : N ≠ 0) (hM : M ≠ 0) (h2 a : ℝ)
    (r : Fin M → Fin M → ℝ) {j₁ j₂ : Fin M}
    (hne : ldScore r j₁ ≠ ldScore r j₂) :
    ((M : ℝ) / N) *
      ((ldscExpect N h2 a r j₂ - ldscExpect N h2 a r j₁) / (ldScore r j₂ - ldScore r j₁)) =
      h2 := by
  rw [ldsc_slope_identifies_heritability N h2 a r hne]
  have hMr : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  field_simp [hN, hMr]

theorem ldsc_intercept_identifies_confounding {M : ℕ} (N h2 a : ℝ)
    (r : Fin M → Fin M → ℝ) {j₁ j₂ : Fin M}
    (hne : ldScore r j₁ ≠ ldScore r j₂) :
    ldscExpect N h2 a r j₁ -
      ((ldscExpect N h2 a r j₂ - ldscExpect N h2 a r j₁) / (ldScore r j₂ - ldScore r j₁)) *
        ldScore r j₁ =
      1 + N * a := by
  rw [ldsc_slope_identifies_heritability N h2 a r hne]
  unfold ldscExpect
  ring

end LDScoreRegression

section PolygenicPortability

noncomputable def pgsR2 (h2 M_eff N : ℝ) : ℝ :=
  h2 ^ 2 / (h2 + M_eff / N)

theorem pgsR2_eq_daetwyler {h2 M_eff N : ℝ} (hh2 : 0 < h2) (hN : 0 < N) :
    pgsR2 h2 M_eff N = h2 / (1 + M_eff / (N * h2)) := by
  unfold pgsR2
  by_cases hden : h2 + M_eff / N = 0
  · have hden2 : 1 + M_eff / (N * h2) = 0 := by
      have hmul : (1 + M_eff / (N * h2)) * h2 = h2 + M_eff / N := by
        field_simp [hh2.ne', hN.ne']
      have h0 : (1 + M_eff / (N * h2)) * h2 = 0 := by rw [hmul, hden]
      exact (mul_eq_zero.mp h0).resolve_right hh2.ne'
    rw [hden, hden2, div_zero, div_zero]
  · have hden2 : 1 + M_eff / (N * h2) ≠ 0 := by
      intro h0
      apply hden
      have hmul : (1 + M_eff / (N * h2)) * h2 = h2 + M_eff / N := by
        field_simp [hh2.ne', hN.ne']
      rw [← hmul, h0, zero_mul]
    field_simp [hh2.ne', hN.ne', hden, hden2]

theorem pgsR2_nonneg {h2 M_eff N : ℝ} (hh2 : 0 ≤ h2) (hM : 0 ≤ M_eff) (hN : 0 < N) :
    0 ≤ pgsR2 h2 M_eff N := by
  unfold pgsR2
  exact div_nonneg (sq_nonneg h2) (add_nonneg hh2 (div_nonneg hM hN.le))

theorem pgsR2_lt_h2 {h2 M_eff N : ℝ} (hh2 : 0 < h2) (hM : 0 < M_eff) (hN : 0 < N) :
    pgsR2 h2 M_eff N < h2 := by
  unfold pgsR2
  have hfrac : 0 < M_eff / N := div_pos hM hN
  have hden : 0 < h2 + M_eff / N := add_pos hh2 hfrac
  rw [div_lt_iff₀ hden]
  nlinarith

theorem pgsR2_strictMono_in_N {h2 M_eff : ℝ} (hh2 : 0 < h2) (hM : 0 < M_eff) :
    StrictMonoOn (fun N => pgsR2 h2 M_eff N) (Set.Ioi 0) := by
  intro N₁ hN₁ N₂ hN₂ hlt
  have h1 : 0 < N₁ := hN₁
  have h2p : 0 < N₂ := hN₂
  have hd2 : 0 < h2 + M_eff / N₂ := add_pos hh2 (div_pos hM h2p)
  have hlt_frac : M_eff / N₂ < M_eff / N₁ := div_lt_div_of_pos_left hM h1 hlt
  unfold pgsR2
  exact div_lt_div_of_pos_left (sq_pos_of_pos hh2) hd2 (by linarith)

theorem pgsR2_strictMono_in_h2 {M_eff N : ℝ} (hM : 0 < M_eff) (hN : 0 < N) :
    StrictMonoOn (fun h2 => pgsR2 h2 M_eff N) (Set.Ioi 0) := by
  intro x hx y hy hlt
  have hx0 : 0 < x := hx
  have hy0 : 0 < y := hy
  have hc : 0 < M_eff / N := div_pos hM hN
  have hdx : 0 < x + M_eff / N := add_pos hx0 hc
  have hdy : 0 < y + M_eff / N := add_pos hy0 hc
  unfold pgsR2
  rw [div_lt_div_iff₀ hdx hdy]
  have hpos : 0 < (y - x) * (x * y + (M_eff / N) * (x + y)) :=
    mul_pos (sub_pos.mpr hlt) (add_pos (mul_pos hx0 hy0) (mul_pos hc (add_pos hx0 hy0)))
  linarith

theorem pgsR2_tendsto_h2 {h2 M_eff : ℝ} (hh2 : 0 < h2) (_hM : 0 < M_eff) :
    Tendsto (fun N : ℝ => pgsR2 h2 M_eff N) atTop (nhds h2) := by
  have hdiv : Tendsto (fun N : ℝ => M_eff / N) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hden : Tendsto (fun N : ℝ => h2 + M_eff / N) atTop (nhds h2) := by
    simpa [add_zero] using tendsto_const_nhds.add hdiv
  have hlim : Tendsto (fun N : ℝ => h2 ^ 2 / (h2 + M_eff / N)) atTop (nhds (h2 ^ 2 / h2)) :=
    tendsto_const_nhds.div hden hh2.ne'
  have hsimp : h2 ^ 2 / h2 = h2 := by
    field_simp [hh2.ne']
  simpa only [pgsR2, hsimp] using hlim

theorem expected_target_het_eq {Ω : Type*} [Fintype Ω] (Q : Law Ω) (pt : Ω → ℝ)
    (p0 F_ST : ℝ)
    (hmean : rejection Q pt = p0)
    (hvar : rejection Q (fun ω => (pt ω - p0) ^ 2) = F_ST * p0 * (1 - p0)) :
    rejection Q (fun ω => 2 * pt ω * (1 - pt ω)) = (1 - F_ST) * (2 * p0 * (1 - p0)) := by
  have hid : (fun ω => 2 * pt ω * (1 - pt ω)) = fun ω =>
      2 * p0 * (1 - p0) + (2 * (1 - 2 * p0)) * (pt ω - p0) + (-2) * (pt ω - p0) ^ 2 := by
    funext ω
    ring
  have hdiff : rejection Q (fun ω => pt ω - p0) = 0 := by
    rw [rejection_sub, hmean, rejection_const, sub_self]
  rw [hid, rejection_add, rejection_add, rejection_const, rejection_const_mul,
    rejection_const_mul, hdiff, hvar]
  ring

def sourceCausalVar (p_s β : ℝ) : ℝ :=
  2 * p_s * (1 - p_s) * β ^ 2

def targetCausalVar (p_s F_ST β : ℝ) : ℝ :=
  2 * (1 - F_ST) * p_s * (1 - p_s) * β ^ 2

def tagPredictorCov (α β ρ_LD σ_T σ_c : ℝ) : ℝ :=
  α * β * ρ_LD * σ_T * σ_c

noncomputable def tagExplainedVar (α β ρ_LD σ_T σ_c : ℝ) : ℝ :=
  (tagPredictorCov α β ρ_LD σ_T σ_c) ^ 2 / (α * σ_T) ^ 2

theorem expected_targetCausalVar_eq {Ω : Type*} [Fintype Ω] (Q : Law Ω) (pt : Ω → ℝ)
    (p_s F_ST β : ℝ)
    (hmean : rejection Q pt = p_s)
    (hvar : rejection Q (fun ω => (pt ω - p_s) ^ 2) = F_ST * p_s * (1 - p_s)) :
    rejection Q (fun ω => 2 * pt ω * (1 - pt ω) * β ^ 2) = targetCausalVar p_s F_ST β := by
  have hfun : (fun ω => 2 * pt ω * (1 - pt ω) * β ^ 2) =
      fun ω => β ^ 2 * (2 * pt ω * (1 - pt ω)) := by
    funext ω
    ring
  rw [hfun, rejection_const_mul, expected_target_het_eq Q pt p_s F_ST hmean hvar]
  unfold targetCausalVar
  ring

def portabilityRatio (F_ST ρ_LD : ℝ) : ℝ :=
  (1 - F_ST) * ρ_LD ^ 2

theorem portabilityRatio_derived_from_ld_and_fst {p_s F_ST α β ρ_LD σ_T σ_c : ℝ}
    (hp0 : 0 < p_s) (hp1 : p_s < 1) (hβ : β ≠ 0) (hα : α ≠ 0) (hσT : σ_T ≠ 0)
    (hσc : σ_c ^ 2 = 2 * (1 - F_ST) * p_s * (1 - p_s)) :
    tagExplainedVar α β ρ_LD σ_T σ_c / sourceCausalVar p_s β = portabilityRatio F_ST ρ_LD := by
  have h1p : 1 - p_s ≠ 0 := by linarith
  have hden1 : (α * σ_T) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero hα hσT)
  have hden2 : 2 * p_s * (1 - p_s) * β ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hp0.ne') h1p) (pow_ne_zero 2 hβ)
  unfold tagExplainedVar tagPredictorCov sourceCausalVar portabilityRatio
  have hnum1 : (α * β * ρ_LD * σ_T * σ_c) ^ 2 =
      (α * σ_T) ^ 2 * (β ^ 2 * ρ_LD ^ 2 * σ_c ^ 2) := by ring
  rw [hnum1, mul_div_cancel_left₀ _ hden1, hσc]
  have hnum2 : β ^ 2 * ρ_LD ^ 2 * (2 * (1 - F_ST) * p_s * (1 - p_s)) =
      (1 - F_ST) * ρ_LD ^ 2 * (2 * p_s * (1 - p_s) * β ^ 2) := by ring
  rw [hnum2, mul_div_cancel_right₀ _ hden2]

theorem portabilityRatio_derived_from_drift_law {Ω : Type*} [Fintype Ω] (Q : Law Ω) (pt : Ω → ℝ)
    {p_s F_ST α β ρ_LD σ_T σ_c : ℝ}
    (hp0 : 0 < p_s) (hp1 : p_s < 1) (hβ : β ≠ 0) (hα : α ≠ 0) (hσT : σ_T ≠ 0)
    (hmean : rejection Q pt = p_s)
    (hvar : rejection Q (fun ω => (pt ω - p_s) ^ 2) = F_ST * p_s * (1 - p_s))
    (hσc : σ_c ^ 2 = rejection Q (fun ω => 2 * pt ω * (1 - pt ω))) :
    tagExplainedVar α β ρ_LD σ_T σ_c / sourceCausalVar p_s β = portabilityRatio F_ST ρ_LD := by
  refine portabilityRatio_derived_from_ld_and_fst hp0 hp1 hβ hα hσT ?_
  rw [hσc, expected_target_het_eq Q pt p_s F_ST hmean hvar]
  ring

noncomputable def targetPgsR2 (h2 M_eff N F_ST ρ_LD : ℝ) : ℝ :=
  portabilityRatio F_ST ρ_LD * pgsR2 h2 M_eff N

theorem pgs_portability_nonneg {F_ST ρ_LD : ℝ} (_hF0 : 0 ≤ F_ST) (hF1 : F_ST ≤ 1) :
    0 ≤ portabilityRatio F_ST ρ_LD := by
  unfold portabilityRatio
  exact mul_nonneg (by linarith) (sq_nonneg ρ_LD)

theorem pgs_portability_le_one {F_ST ρ_LD : ℝ} (hF0 : 0 ≤ F_ST) (_hF1 : F_ST < 1)
    (hρ0 : 0 ≤ ρ_LD) (hρ1 : ρ_LD ≤ 1) :
    portabilityRatio F_ST ρ_LD ≤ 1 := by
  unfold portabilityRatio
  have hsq : ρ_LD ^ 2 ≤ 1 := by nlinarith
  nlinarith

theorem pgs_portability_lt_one_of_fst_pos {F_ST ρ_LD : ℝ} (hF0 : 0 < F_ST) (hF1 : F_ST < 1)
    (hρ0 : 0 ≤ ρ_LD) (hρ1 : ρ_LD ≤ 1) :
    portabilityRatio F_ST ρ_LD < 1 := by
  unfold portabilityRatio
  have hsq : ρ_LD ^ 2 ≤ 1 := by nlinarith
  nlinarith

theorem pgs_portability_lt_one_of_ld_lt_one {F_ST ρ_LD : ℝ} (hF0 : 0 ≤ F_ST) (_hF1 : F_ST < 1)
    (hρ0 : 0 ≤ ρ_LD) (hρ1 : ρ_LD < 1) :
    portabilityRatio F_ST ρ_LD < 1 := by
  unfold portabilityRatio
  have hsq : ρ_LD ^ 2 < 1 := by nlinarith
  nlinarith

theorem pgs_portability_lt_one {F_ST ρ_LD : ℝ} (hF0 : 0 ≤ F_ST) (hF1 : F_ST < 1)
    (hρ0 : 0 ≤ ρ_LD) (hρ1 : ρ_LD ≤ 1) (hstrict : 0 < F_ST ∨ ρ_LD < 1) :
    portabilityRatio F_ST ρ_LD < 1 := by
  rcases hstrict with hF | hρ
  · exact pgs_portability_lt_one_of_fst_pos hF hF1 hρ0 hρ1
  · exact pgs_portability_lt_one_of_ld_lt_one hF0 hF1 hρ0 hρ

theorem targetPgsR2_lt_source {h2 M_eff N F_ST ρ_LD : ℝ}
    (hh2 : 0 < h2) (hM : 0 < M_eff) (hN : 0 < N)
    (hF0 : 0 ≤ F_ST) (hF1 : F_ST < 1) (hρ0 : 0 ≤ ρ_LD) (hρ1 : ρ_LD ≤ 1)
    (hstrict : 0 < F_ST ∨ ρ_LD < 1) :
    targetPgsR2 h2 M_eff N F_ST ρ_LD < pgsR2 h2 M_eff N := by
  unfold targetPgsR2
  have hR2_pos : 0 < pgsR2 h2 M_eff N :=
    div_pos (sq_pos_of_pos hh2) (add_pos hh2 (div_pos hM hN))
  have hport : portabilityRatio F_ST ρ_LD < 1 :=
    pgs_portability_lt_one hF0 hF1 hρ0 hρ1 hstrict
  nlinarith

end PolygenicPortability

section LDSCBetting

noncomputable def ldscContrastScore {X : Type*} (χ_hi χ_lo : X → ℝ) (B : ℝ) (x : X) : ℝ :=
  (χ_hi x - χ_lo x) / B

theorem abs_ldscContrastScore_le_one {X : Type*} {χ_hi χ_lo : X → ℝ} {B : ℝ}
    (hB : 0 < B)
    (hhi : ∀ x, 0 ≤ χ_hi x ∧ χ_hi x ≤ B)
    (hlo : ∀ x, 0 ≤ χ_lo x ∧ χ_lo x ≤ B) (x : X) :
    |ldscContrastScore χ_hi χ_lo B x| ≤ 1 := by
  unfold ldscContrastScore
  rw [abs_div, abs_of_pos hB, div_le_one hB, abs_le]
  exact ⟨by linarith [(hhi x).1, (hlo x).2], by linarith [(hhi x).2, (hlo x).1]⟩

theorem rejection_ldscContrastScore {X : Type*} [Fintype X] (Q : Law X)
    {χ_hi χ_lo : X → ℝ} {N h2 a ℓ_hi ℓ_lo B : ℝ} {M : ℕ}
    (hhi : rejection Q χ_hi = 1 + N * a + (N * h2 / (M : ℝ)) * ℓ_hi)
    (hlo : rejection Q χ_lo = 1 + N * a + (N * h2 / (M : ℝ)) * ℓ_lo) :
    rejection Q (ldscContrastScore χ_hi χ_lo B) =
      ((N * h2 / (M : ℝ)) * (ℓ_hi - ℓ_lo)) / B := by
  have hfun : ldscContrastScore χ_hi χ_lo B = fun x => B⁻¹ * (χ_hi x - χ_lo x) := by
    funext x
    unfold ldscContrastScore
    rw [div_eq_inv_mul]
  rw [hfun, rejection_const_mul, rejection_sub, hhi, hlo]
  ring

noncomputable def ldscBettingProcess {X : Type*} (χ_hi χ_lo : X → ℝ) (B lam : ℝ) :
    ℕ → (ℕ → X) → ℝ :=
  bettingProcess (ldscContrastScore χ_hi χ_lo B) lam

noncomputable def ldscBettingTestSupermartingale {X : Type*} [Fintype X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (Q : Law X) {χ_hi χ_lo : X → ℝ}
    {N h2 a ℓ_hi ℓ_lo B lam : ℝ} {M : ℕ}
    (hB : 0 < B)
    (hhi_bnd : ∀ x, 0 ≤ χ_hi x ∧ χ_hi x ≤ B)
    (hlo_bnd : ∀ x, 0 ≤ χ_lo x ∧ χ_lo x ≤ B)
    (hhi_mean : rejection Q χ_hi = 1 + N * a + (N * h2 / (M : ℝ)) * ℓ_hi)
    (hlo_mean : rejection Q χ_lo = 1 + N * a + (N * h2 / (M : ℝ)) * ℓ_lo)
    (hh2 : h2 = 0) (hlam : |lam| ≤ 1) :
    TestSupermartingale (coordFiltration X) (iidStreamMeasure Q) :=
  bettingProcess_testSupermartingale Q (ldscContrastScore χ_hi χ_lo B) lam
    (fun x => one_add_mul_nonneg_of_abs_le_one hlam
      (abs_ldscContrastScore_le_one hB hhi_bnd hlo_bnd x))
    (by
      rw [rejection_ldscContrastScore Q hhi_mean hlo_mean, hh2]
      simp)

noncomputable def ldscBettingFiniteEValue {X : Type*} [Fintype X] (Q : Law X)
    {χ_hi χ_lo : X → ℝ} {N h2 a ℓ_hi ℓ_lo B lam : ℝ} {M : ℕ}
    (hB : 0 < B)
    (hhi_bnd : ∀ x, 0 ≤ χ_hi x ∧ χ_hi x ≤ B)
    (hlo_bnd : ∀ x, 0 ≤ χ_lo x ∧ χ_lo x ≤ B)
    (hhi_mean : rejection Q χ_hi = 1 + N * a + (N * h2 / (M : ℝ)) * ℓ_hi)
    (hlo_mean : rejection Q χ_lo = 1 + N * a + (N * h2 / (M : ℝ)) * ℓ_lo)
    (hh2 : h2 = 0) (hlam : |lam| ≤ 1) (L : ℕ) :
    FiniteEValue (iid Q L) :=
  bettingProcess_finiteEValue Q (ldscContrastScore χ_hi χ_lo B) lam L
    (fun x => one_add_mul_nonneg_of_abs_le_one hlam
      (abs_ldscContrastScore_le_one hB hhi_bnd hlo_bnd x))
    (by
      rw [rejection_ldscContrastScore Q hhi_mean hlo_mean, hh2]
      simp)

theorem ldscBetting_composite_null_valid {X : Type*} [Fintype X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (Q : Law X) {χ_hi χ_lo : X → ℝ}
    {N h2 a ℓ_hi ℓ_lo B lam : ℝ} {M : ℕ}
    (hB : 0 < B)
    (hhi_bnd : ∀ x, 0 ≤ χ_hi x ∧ χ_hi x ≤ B)
    (hlo_bnd : ∀ x, 0 ≤ χ_lo x ∧ χ_lo x ≤ B)
    (hhi_mean : rejection Q χ_hi = 1 + N * a + (N * h2 / (M : ℝ)) * ℓ_hi)
    (hlo_mean : rejection Q χ_lo = 1 + N * a + (N * h2 / (M : ℝ)) * ℓ_lo)
    (hh2 : h2 = 0) (hlam : |lam| ≤ 1) :
    (∀ {α : ℝ}, 0 < α →
      (iidStreamMeasure Q).real
        {ω | ∃ t : ℕ, 1 / α ≤ ldscBettingProcess χ_hi χ_lo B lam t ω} ≤ α) ∧
    (∀ (τ : (ℕ → X) → ℕ) {α : ℝ}, 0 < α →
      (iidStreamMeasure Q).real
        {ω | 1 / α ≤ ldscBettingProcess χ_hi χ_lo B lam (τ ω) ω} ≤ α) ∧
    (∀ L : ℕ,
      rejection (iid Q L) (bettingFiniteVal (ldscContrastScore χ_hi χ_lo B) lam L) = 1) := by
  let M_mart := ldscBettingTestSupermartingale Q hB hhi_bnd hlo_bnd hhi_mean hlo_mean hh2 hlam
  refine ⟨fun {_α} hα => supermartingale_anytime_ville M_mart hα,
    fun τ {_α} hα => supermartingale_anytime_ville_stopped M_mart τ hα, fun L => ?_⟩
  refine bettingProcess_finite_expect_eq_one Q (ldscContrastScore χ_hi χ_lo B) lam L ?_
  rw [rejection_ldscContrastScore Q hhi_mean hlo_mean, hh2]
  simp

theorem ldscBetting_pos_log_growth {X : Type*} [Fintype X] (Q : Law X)
    {χ_hi χ_lo : X → ℝ} {N h2 a ℓ_hi ℓ_lo B : ℝ} {M : ℕ}
    (hB : 0 < B) (hN : 0 < N) (hh2 : 0 < h2) (hM : 0 < M) (hℓ : ℓ_lo < ℓ_hi)
    (hhi_bnd : ∀ x, 0 ≤ χ_hi x ∧ χ_hi x ≤ B)
    (hlo_bnd : ∀ x, 0 ≤ χ_lo x ∧ χ_lo x ≤ B)
    (hhi_mean : rejection Q χ_hi = 1 + N * a + (N * h2 / (M : ℝ)) * ℓ_hi)
    (hlo_mean : rejection Q χ_lo = 1 + N * a + (N * h2 / (M : ℝ)) * ℓ_lo) :
    let μ := ((N * h2 / (M : ℝ)) * (ℓ_hi - ℓ_lo)) / B
    let lam := μ / 2
    |lam| ≤ 1 ∧
    (∀ x, 0 < 1 + lam * ldscContrastScore χ_hi χ_lo B x) ∧
    0 < μ ^ 2 / 4 ∧
    μ ^ 2 / 4 ≤ rejection Q (fun x => Real.log (1 + lam * ldscContrastScore χ_hi χ_lo B x)) ∧
    ∀ L : ℕ, (L : ℝ) * (μ ^ 2 / 4) ≤
      rejection (iid Q L)
        (fun ω => Real.log (bettingFiniteVal (ldscContrastScore χ_hi χ_lo B) lam L ω)) := by
  intro μ lam
  have hZ : ∀ x, |ldscContrastScore χ_hi χ_lo B x| ≤ 1 :=
    abs_ldscContrastScore_le_one hB hhi_bnd hlo_bnd
  have hμ : rejection Q (ldscContrastScore χ_hi χ_lo B) = μ :=
    rejection_ldscContrastScore Q hhi_mean hlo_mean
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hμ_pos : 0 < μ :=
    div_pos (mul_pos (div_pos (mul_pos hN hh2) hMpos) (sub_pos.mpr hℓ)) hB
  have hμ_ne : rejection Q (ldscContrastScore χ_hi χ_lo B) ≠ 0 := by
    rw [hμ]
    exact hμ_pos.ne'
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

noncomputable def pairedLdscLaw (μ_hi μ_lo B : ℝ) (hB : 0 < B)
    (hhi0 : 0 ≤ μ_hi) (hhiB : μ_hi ≤ B) (hlo0 : 0 ≤ μ_lo) (hloB : μ_lo ≤ B) :
    Law (Bool × Bool) where
  mass obs :=
    (if obs.1 then μ_hi / B else 1 - μ_hi / B) *
    (if obs.2 then μ_lo / B else 1 - μ_lo / B)
  nonneg obs := by
    rcases obs with ⟨b1, b2⟩
    have h1 : 0 ≤ μ_hi / B := div_nonneg hhi0 hB.le
    have h2 : μ_hi / B ≤ 1 := (div_le_one hB).mpr hhiB
    have h3 : 0 ≤ μ_lo / B := div_nonneg hlo0 hB.le
    have h4 : μ_lo / B ≤ 1 := (div_le_one hB).mpr hloB
    refine mul_nonneg ?_ ?_
    · cases b1 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> linarith
    · cases b2 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> linarith
  total := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    ring

def ldscPairHi (B : ℝ) (obs : Bool × Bool) : ℝ :=
  if obs.1 then B else 0

def ldscPairLo (B : ℝ) (obs : Bool × Bool) : ℝ :=
  if obs.2 then B else 0

def ldscPairScore (obs : Bool × Bool) : ℝ :=
  (if obs.1 then 1 else 0) - (if obs.2 then 1 else 0)

theorem rejection_ldscPairHi (μ_hi μ_lo B : ℝ) (hB : 0 < B)
    (hhi0 : 0 ≤ μ_hi) (hhiB : μ_hi ≤ B) (hlo0 : 0 ≤ μ_lo) (hloB : μ_lo ≤ B) :
    rejection (pairedLdscLaw μ_hi μ_lo B hB hhi0 hhiB hlo0 hloB) (ldscPairHi B) = μ_hi := by
  unfold rejection pairedLdscLaw ldscPairHi
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
  field_simp [hB.ne']
  ring

theorem rejection_ldscPairLo (μ_hi μ_lo B : ℝ) (hB : 0 < B)
    (hhi0 : 0 ≤ μ_hi) (hhiB : μ_hi ≤ B) (hlo0 : 0 ≤ μ_lo) (hloB : μ_lo ≤ B) :
    rejection (pairedLdscLaw μ_hi μ_lo B hB hhi0 hhiB hlo0 hloB) (ldscPairLo B) = μ_lo := by
  unfold rejection pairedLdscLaw ldscPairLo
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
  field_simp [hB.ne']
  ring

theorem ldscContrastScore_pair_eq {B : ℝ} (hB : B ≠ 0) (obs : Bool × Bool) :
    ldscContrastScore (ldscPairHi B) (ldscPairLo B) B obs = ldscPairScore obs := by
  rcases obs with ⟨b1, b2⟩
  cases b1 <;> cases b2 <;>
    simp [ldscContrastScore, ldscPairHi, ldscPairLo, ldscPairScore, hB]

theorem pairedLdsc_composite_null_valid {N a B lam : ℝ}
    (hN : 0 ≤ N) (ha : 0 ≤ a) (hB : 0 < B) (haB : 1 + N * a ≤ B) (hlam : |lam| ≤ 1) :
    let h0 : 0 ≤ 1 + N * a := by nlinarith
    let Q := pairedLdscLaw (1 + N * a) (1 + N * a) B hB h0 haB h0 haB
    (∀ {α : ℝ}, 0 < α →
      (iidStreamMeasure Q).real
        {ω | ∃ t : ℕ, 1 / α ≤ bettingProcess ldscPairScore lam t ω} ≤ α) ∧
    (∀ (τ : (ℕ → Bool × Bool) → ℕ) {α : ℝ}, 0 < α →
      (iidStreamMeasure Q).real
        {ω | 1 / α ≤ bettingProcess ldscPairScore lam (τ ω) ω} ≤ α) ∧
    (∀ L : ℕ, rejection (iid Q L) (bettingFiniteVal ldscPairScore lam L) = 1) := by
  intro h0 Q
  have hhi_bnd : ∀ obs, 0 ≤ ldscPairHi B obs ∧ ldscPairHi B obs ≤ B := by
    rintro ⟨b1, b2⟩
    cases b1 <;> simp [ldscPairHi, hB.le]
  have hlo_bnd : ∀ obs, 0 ≤ ldscPairLo B obs ∧ ldscPairLo B obs ≤ B := by
    rintro ⟨b1, b2⟩
    cases b2 <;> simp [ldscPairLo, hB.le]
  have hhi_mean : rejection Q (ldscPairHi B) = 1 + N * a + (N * 0 / (1 : ℕ)) * 1 := by
    rw [rejection_ldscPairHi]
    ring
  have hlo_mean : rejection Q (ldscPairLo B) = 1 + N * a + (N * 0 / (1 : ℕ)) * 0 := by
    rw [rejection_ldscPairLo]
    ring
  have hscore_eq : ldscContrastScore (ldscPairHi B) (ldscPairLo B) B = ldscPairScore :=
    funext (ldscContrastScore_pair_eq hB.ne')
  have hvalid := ldscBetting_composite_null_valid Q hB hhi_bnd hlo_bnd hhi_mean hlo_mean rfl hlam
  simpa only [ldscBettingProcess, hscore_eq] using hvalid

theorem pairedLdsc_pos_log_growth {N h2 a ℓ_hi ℓ_lo B : ℝ} {M : ℕ}
    (hB : 0 < B) (hN : 0 < N) (hh2 : 0 < h2) (hM : 0 < M) (hℓ : ℓ_lo < ℓ_hi)
    (hhi0 : 0 ≤ 1 + N * a + (N * h2 / (M : ℝ)) * ℓ_hi)
    (hhiB : 1 + N * a + (N * h2 / (M : ℝ)) * ℓ_hi ≤ B)
    (hlo0 : 0 ≤ 1 + N * a + (N * h2 / (M : ℝ)) * ℓ_lo)
    (hloB : 1 + N * a + (N * h2 / (M : ℝ)) * ℓ_lo ≤ B) :
    let Q := pairedLdscLaw
      (1 + N * a + (N * h2 / (M : ℝ)) * ℓ_hi)
      (1 + N * a + (N * h2 / (M : ℝ)) * ℓ_lo) B hB hhi0 hhiB hlo0 hloB
    let μ := ((N * h2 / (M : ℝ)) * (ℓ_hi - ℓ_lo)) / B
    let lam := μ / 2
    |lam| ≤ 1 ∧
    (∀ obs, 0 < 1 + lam * ldscPairScore obs) ∧
    0 < μ ^ 2 / 4 ∧
    μ ^ 2 / 4 ≤ rejection Q (fun obs => Real.log (1 + lam * ldscPairScore obs)) ∧
    ∀ L : ℕ, (L : ℝ) * (μ ^ 2 / 4) ≤
      rejection (iid Q L) (fun ω => Real.log (bettingFiniteVal ldscPairScore lam L ω)) := by
  intro Q μ lam
  have hhi_bnd : ∀ obs, 0 ≤ ldscPairHi B obs ∧ ldscPairHi B obs ≤ B := by
    rintro ⟨b1, b2⟩
    cases b1 <;> simp [ldscPairHi, hB.le]
  have hlo_bnd : ∀ obs, 0 ≤ ldscPairLo B obs ∧ ldscPairLo B obs ≤ B := by
    rintro ⟨b1, b2⟩
    cases b2 <;> simp [ldscPairLo, hB.le]
  have hhi_mean : rejection Q (ldscPairHi B) = 1 + N * a + (N * h2 / (M : ℝ)) * ℓ_hi :=
    rejection_ldscPairHi _ _ B hB hhi0 hhiB hlo0 hloB
  have hlo_mean : rejection Q (ldscPairLo B) = 1 + N * a + (N * h2 / (M : ℝ)) * ℓ_lo :=
    rejection_ldscPairLo _ _ B hB hhi0 hhiB hlo0 hloB
  have hscore_eq : ldscContrastScore (ldscPairHi B) (ldscPairLo B) B = ldscPairScore :=
    funext (ldscContrastScore_pair_eq hB.ne')
  have hgrow := ldscBetting_pos_log_growth Q hB hN hh2 hM hℓ hhi_bnd hlo_bnd hhi_mean hlo_mean
  simpa only [hscore_eq] using hgrow

abbrev NullGwasState := (Bool × Bool) × (Bool × Bool)

noncomputable def nullGwasUniformLaw : Law NullGwasState where
  mass _ := 1 / 16
  nonneg _ := by norm_num
  total := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    norm_num

def radSign (b : Bool) : ℝ :=
  if b then 1 else -1

def nullBeta {M : ℕ} (_ : Fin M) (_ : NullGwasState) : ℝ := 0

noncomputable def nullDelta {M : ℕ} (j_hi : Fin M) (a : ℝ) (j : Fin M) (ω : NullGwasState) : ℝ :=
  if j = j_hi then radSign ω.1.1 * Real.sqrt a else radSign ω.2.1 * Real.sqrt a

def nullEps {M : ℕ} (j_hi : Fin M) (j : Fin M) (ω : NullGwasState) : ℝ :=
  if j = j_hi then radSign ω.1.2 else radSign ω.2.2

private lemma radSign_sq (b : Bool) : (radSign b) ^ 2 = 1 := by
  cases b <;> norm_num [radSign]

theorem nullGwas_chiSq_expect {M : ℕ} {N a : ℝ} (hN : 0 ≤ N) (ha : 0 ≤ a)
    (r : Fin M → Fin M → ℝ) (j_hi j : Fin M) :
    rejection nullGwasUniformLaw (gwasChiSq N r nullBeta (nullDelta j_hi a) (nullEps j_hi) j) =
      1 + N * a + (N * 0 / (M : ℝ)) * ldScore r j := by
  refine ldsc_chiSq_expect nullGwasUniformLaw hN r nullBeta (nullDelta j_hi a) (nullEps j_hi)
    j 0 a ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _ _
    simp [nullBeta, rejection]
  · intro _
    simp [nullBeta, rejection]
  · intro _
    simp [nullBeta, rejection]
  · intro _
    simp [nullBeta, rejection]
  · unfold rejection nullGwasUniformLaw nullDelta nullEps
    by_cases h : j = j_hi
    · simp only [h, ↓reduceIte]
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, radSign, ↓reduceIte, Bool.false_eq_true]
      ring
    · simp only [h, ↓reduceIte]
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, radSign, ↓reduceIte, Bool.false_eq_true]
      ring
  · have hsq : (fun ω : NullGwasState => (nullDelta j_hi a j ω) ^ 2) = fun _ => a := by
      funext ω
      unfold nullDelta
      split_ifs <;> rw [mul_pow, radSign_sq, one_mul, Real.sq_sqrt ha]
    rw [hsq, rejection_const]
  · have hsq : (fun ω : NullGwasState => (nullEps j_hi j ω) ^ 2) = fun _ => 1 := by
      funext ω
      unfold nullEps
      split_ifs <;> exact radSign_sq _
    rw [hsq, rejection_const]

theorem nullGwas_chiSq_bounds {M : ℕ} {N a B : ℝ} (hN : 0 ≤ N) (ha : 0 ≤ a)
    (hB : 2 * (1 + N * a) ≤ B) (r : Fin M → Fin M → ℝ) (j_hi j : Fin M) (ω : NullGwasState) :
    0 ≤ gwasChiSq N r nullBeta (nullDelta j_hi a) (nullEps j_hi) j ω ∧
    gwasChiSq N r nullBeta (nullDelta j_hi a) (nullEps j_hi) j ω ≤ B := by
  refine ⟨sq_nonneg _, ?_⟩
  unfold gwasChiSq gwasZ
  have hsum0 : (∑ k : Fin M, r j k * nullBeta k ω) = 0 := by
    simp [nullBeta]
  rw [hsum0, mul_zero, zero_add]
  have hδsq : (nullDelta j_hi a j ω) ^ 2 = a := by
    unfold nullDelta
    split_ifs <;> rw [mul_pow, radSign_sq, one_mul, Real.sq_sqrt ha]
  have hεsq : (nullEps j_hi j ω) ^ 2 = 1 := by
    unfold nullEps
    split_ifs <;> exact radSign_sq _
  have hu : (Real.sqrt N * nullDelta j_hi a j ω) ^ 2 = N * a := by
    rw [mul_pow, Real.sq_sqrt hN, hδsq]
  have hquad : (Real.sqrt N * nullDelta j_hi a j ω + nullEps j_hi j ω) ^ 2 ≤
      2 * ((Real.sqrt N * nullDelta j_hi a j ω) ^ 2 + (nullEps j_hi j ω) ^ 2) := by
    nlinarith [sq_nonneg (Real.sqrt N * nullDelta j_hi a j ω - nullEps j_hi j ω)]
  linarith [hquad, hu, hεsq, hB]

theorem gwasLdscBetting_composite_null_valid {M : ℕ} (j_hi j_lo : Fin M)
    (r : Fin M → Fin M → ℝ) {N a B lam : ℝ}
    (hN : 0 ≤ N) (ha : 0 ≤ a) (hB : 2 * (1 + N * a) ≤ B) (hlam : |lam| ≤ 1) :
    let χ_hi := gwasChiSq N r nullBeta (nullDelta j_hi a) (nullEps j_hi) j_hi
    let χ_lo := gwasChiSq N r nullBeta (nullDelta j_hi a) (nullEps j_hi) j_lo
    (∀ {α : ℝ}, 0 < α →
      (iidStreamMeasure nullGwasUniformLaw).real
        {ω | ∃ t : ℕ, 1 / α ≤ ldscBettingProcess χ_hi χ_lo B lam t ω} ≤ α) ∧
    (∀ (τ : (ℕ → NullGwasState) → ℕ) {α : ℝ}, 0 < α →
      (iidStreamMeasure nullGwasUniformLaw).real
        {ω | 1 / α ≤ ldscBettingProcess χ_hi χ_lo B lam (τ ω) ω} ≤ α) ∧
    (∀ L : ℕ,
      rejection (iid nullGwasUniformLaw L)
        (bettingFiniteVal (ldscContrastScore χ_hi χ_lo B) lam L) = 1) := by
  intro χ_hi χ_lo
  have hBpos : 0 < B := by nlinarith
  exact ldscBetting_composite_null_valid nullGwasUniformLaw hBpos
    (nullGwas_chiSq_bounds hN ha hB r j_hi j_hi)
    (nullGwas_chiSq_bounds hN ha hB r j_hi j_lo)
    (nullGwas_chiSq_expect hN ha r j_hi j_hi)
    (nullGwas_chiSq_expect hN ha r j_hi j_lo)
    rfl hlam

end LDSCBetting

section ComputableWitness

def ldscContrastScoreRat (B χHi χLo : ℚ) : ℚ :=
  (χHi - χLo) / B

theorem ldscContrastScoreRat_cast (B χHi χLo : ℚ) :
    (ldscContrastScoreRat B χHi χLo : ℝ) =
      ldscContrastScore (fun p : ℚ × ℚ => (p.1 : ℝ)) (fun p : ℚ × ℚ => (p.2 : ℝ))
        (B : ℝ) (χHi, χLo) := by
  simp [ldscContrastScoreRat, ldscContrastScore]

def evalLdscBettingRat (B lam : ℚ) (obs : List (ℚ × ℚ)) : RatInterval :=
  evalBettingWealthRat
    (obs.map fun p => (lam, RatInterval.point (ldscContrastScoreRat B p.1 p.2)))

theorem evalLdscBettingRat_mem (B lam : ℚ) (obs : List (ℚ × ℚ)) :
    (evalLdscBettingRat B lam obs).containsReal
      (obs.map fun p => 1 + (lam : ℝ) * (((p.1 : ℝ) - (p.2 : ℝ)) / (B : ℝ))).prod := by
  unfold evalLdscBettingRat
  have hzip :
      List.zipWith (fun p z => 1 + (p.1 : ℝ) * z)
        (obs.map fun p => (lam, RatInterval.point (ldscContrastScoreRat B p.1 p.2)))
        (obs.map fun p => (ldscContrastScoreRat B p.1 p.2 : ℝ)) =
      obs.map fun p => 1 + (lam : ℝ) * (((p.1 : ℝ) - (p.2 : ℝ)) / (B : ℝ)) := by
    induction obs with
    | nil => rfl
    | cons _ _ _ =>
      simp [ldscContrastScoreRat]
  rw [← hzip]
  clear hzip
  apply evalBettingWealthRat_mem
  induction obs with
  | nil => exact List.Forall₂.nil
  | cons p rest ih => exact List.Forall₂.cons (RatInterval.point_mem _) ih

theorem evalLdscBettingRat_ofFn_mem {X : Type*} {L : ℕ} (χHiRat χLoRat : X → ℚ)
    (B lam : ℚ) (obs : Fin L → X) :
    (evalLdscBettingRat B lam (List.ofFn fun t => (χHiRat (obs t), χLoRat (obs t)))).containsReal
      (bettingFiniteVal
        (ldscContrastScore (fun x => (χHiRat x : ℝ)) (fun x => (χLoRat x : ℝ)) (B : ℝ))
        (lam : ℝ) L obs) := by
  unfold evalLdscBettingRat bettingFiniteVal
  rw [List.map_ofFn]
  dsimp only [Function.comp_def]
  simpa only [ldscContrastScoreRat, ldscContrastScore, Rat.cast_div, Rat.cast_sub] using
    evalBettingWealthRat_ofFn_mem
      (fun t =>
        (lam, RatInterval.point (ldscContrastScoreRat B (χHiRat (obs t)) (χLoRat (obs t)))))
      (fun t => (ldscContrastScoreRat B (χHiRat (obs t)) (χLoRat (obs t)) : ℝ))
      (fun t => RatInterval.point_mem (ldscContrastScoreRat B (χHiRat (obs t)) (χLoRat (obs t))))

theorem ldscBetting_computable_ball_confidence_set_sound {X : Type*} [Fintype X] {M L : ℕ}
    (P : Law (Fin L → X)) (Q : Law X) (χHiRat χLoRat : X → ℚ)
    {N h2 a ℓ_hi ℓ_lo : ℝ} {B lam α δ : ℚ}
    (hB : 0 < B)
    (hhi_bnd : ∀ x, 0 ≤ (χHiRat x : ℝ) ∧ (χHiRat x : ℝ) ≤ (B : ℝ))
    (hlo_bnd : ∀ x, 0 ≤ (χLoRat x : ℝ) ∧ (χLoRat x : ℝ) ≤ (B : ℝ))
    (hhi_mean : rejection Q (fun x => (χHiRat x : ℝ)) = 1 + N * a + (N * h2 / (M : ℝ)) * ℓ_hi)
    (hlo_mean : rejection Q (fun x => (χLoRat x : ℝ)) = 1 + N * a + (N * h2 / (M : ℝ)) * ℓ_lo)
    (hh2 : h2 = 0) (hlam : |(lam : ℝ)| ≤ 1)
    (hα : 0 ≤ α) (hTV : totalVariation P (iid Q L) ≤ (δ : ℝ)) :
    1 - (α : ℝ) ≤ probability P (fun obs =>
      decideConfidenceSetMembershipRat α δ
        (evalLdscBettingRat B lam
          (List.ofFn fun t => (χHiRat (obs t), χLoRat (obs t)))) = true) ∧
    probability P (fun obs =>
      decideConfidenceSetRejectionRat α δ
        (evalLdscBettingRat B lam
          (List.ofFn fun t => (χHiRat (obs t), χLoRat (obs t)))) = true) ≤ (α : ℝ) := by
  let E := ldscBettingFiniteEValue Q (Rat.cast_pos.mpr hB) hhi_bnd hlo_bnd
    hhi_mean hlo_mean hh2 hlam L
  exact computable_ball_confidence_set_sound (Θ := Unit)
    (fun _ => E.val)
    (fun _ obs => evalLdscBettingRat B lam
      (List.ofFn fun t => (χHiRat (obs t), χLoRat (obs t))))
    P (iid Q L) (θ := ())
    (fun obs => evalLdscBettingRat_ofFn_mem χHiRat χLoRat B lam obs)
    E.nonneg E.expect_le_one hα hTV

theorem witness_ldsc_betting_rejects_null :
    decideConfidenceSetRejectionRat (1 / 20) (1 / 100)
      (evalLdscBettingRat 10 1
        [(15 / 2, 5 / 2), (9, 3), (7 / 2, 7 / 2), (8, 2),
         (13 / 2, 3 / 2), (2, 4), (9, 2), (11 / 2, 3 / 2),
         (3, 7 / 2), (17 / 2, 3 / 2), (7, 3), (10, 4)]) = true := by
  decide +kernel

end ComputableWitness

end Rhone.Statistics.Gwas.LdScore
