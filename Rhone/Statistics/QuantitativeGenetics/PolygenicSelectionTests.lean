/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Statistics.ARG.SelectionLocalization

/-! # Berg-Coop Q_X, GWAS stratification collapse, and genealogy-conditioned polygenic betting -/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

namespace Rhone.Statistics.QuantitativeGenetics.PolygenicSelection

section BergCoopQX

structure CoalescentSpectralCov (M : ℕ) where
  eigvals : Fin (M - 1) → ℝ
  eigvecs : Fin (M - 1) → Fin M → ℝ
  eigvals_pos : ∀ k, 0 < eigvals k
  eigvecs_centered : ∀ k, ∑ m : Fin M, eigvecs k m = 0
  eigvecs_orthonormal : ∀ j k, ∑ m : Fin M, eigvecs j m * eigvecs k m = if j = k then 1 else 0

noncomputable def CoalescentSpectralCov.proj {M : ℕ} (F : CoalescentSpectralCov M)
    (k : Fin (M - 1)) (z : Fin M → ℝ) : ℝ :=
  ∑ m : Fin M, F.eigvecs k m * z m

noncomputable def CoalescentSpectralCov.covMatrix {M : ℕ} (F : CoalescentSpectralCov M)
    (i j : Fin M) : ℝ :=
  ∑ k : Fin (M - 1), F.eigvals k * F.eigvecs k i * F.eigvecs k j

noncomputable def CoalescentSpectralCov.covMatrixPinv {M : ℕ} (F : CoalescentSpectralCov M)
    (i j : Fin M) : ℝ :=
  ∑ k : Fin (M - 1), (F.eigvals k)⁻¹ * F.eigvecs k i * F.eigvecs k j

theorem CoalescentSpectralCov.covMatrix_symm {M : ℕ} (F : CoalescentSpectralCov M)
    (i j : Fin M) :
    F.covMatrix i j = F.covMatrix j i := by
  unfold covMatrix
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem CoalescentSpectralCov.covMatrix_mulVec_eigvec {M : ℕ} (F : CoalescentSpectralCov M)
    (k : Fin (M - 1)) (i : Fin M) :
    ∑ j : Fin M, F.covMatrix i j * F.eigvecs k j = F.eigvals k * F.eigvecs k i := by
  unfold covMatrix
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm : ∀ r : Fin (M - 1),
      ∑ j : Fin M, F.eigvals r * F.eigvecs r i * F.eigvecs r j * F.eigvecs k j =
        F.eigvals r * F.eigvecs r i * (if r = k then 1 else 0) := by
    intro r
    calc
      ∑ j : Fin M, F.eigvals r * F.eigvecs r i * F.eigvecs r j * F.eigvecs k j
          = ∑ j : Fin M, F.eigvals r * F.eigvecs r i * (F.eigvecs r j * F.eigvecs k j) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              ring
      _ = F.eigvals r * F.eigvecs r i * ∑ j : Fin M, F.eigvecs r j * F.eigvecs k j := by
              rw [← Finset.mul_sum]
      _ = F.eigvals r * F.eigvecs r i * (if r = k then 1 else 0) := by
              rw [F.eigvecs_orthonormal r k]
  simp_rw [hterm, mul_ite, mul_one, mul_zero]
  simp

theorem CoalescentSpectralCov.covMatrix_mulVec_ones {M : ℕ} (F : CoalescentSpectralCov M)
    (i : Fin M) :
    ∑ j : Fin M, F.covMatrix i j = 0 := by
  unfold covMatrix
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ => ?_
  calc
    ∑ j : Fin M, F.eigvals k * F.eigvecs k i * F.eigvecs k j
        = F.eigvals k * F.eigvecs k i * ∑ j : Fin M, F.eigvecs k j := by
            rw [← Finset.mul_sum]
    _ = 0 := by
            rw [F.eigvecs_centered k, mul_zero]

theorem CoalescentSpectralCov.covMatrix_trace_eq {M : ℕ} (F : CoalescentSpectralCov M) :
    ∑ i : Fin M, F.covMatrix i i = ∑ k : Fin (M - 1), F.eigvals k := by
  unfold covMatrix
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  calc
    ∑ i : Fin M, F.eigvals k * F.eigvecs k i * F.eigvecs k i
        = ∑ i : Fin M, F.eigvals k * (F.eigvecs k i * F.eigvecs k i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            ring
    _ = F.eigvals k * ∑ i : Fin M, F.eigvecs k i * F.eigvecs k i := by
            rw [← Finset.mul_sum]
    _ = F.eigvals k := by
            rw [F.eigvecs_orthonormal k k]
            simp

theorem CoalescentSpectralCov.covMatrix_psd {M : ℕ} (F : CoalescentSpectralCov M)
    (u : Fin M → ℝ) :
    0 ≤ ∑ i : Fin M, ∑ j : Fin M, u i * F.covMatrix i j * u j := by
  have hquad :
      ∑ i : Fin M, ∑ j : Fin M, u i * F.covMatrix i j * u j =
        ∑ k : Fin (M - 1), F.eigvals k * (F.proj k u) ^ 2 := by
    unfold covMatrix proj
    calc
      ∑ i : Fin M, ∑ j : Fin M,
          u i * (∑ k : Fin (M - 1), F.eigvals k * F.eigvecs k i * F.eigvecs k j) * u j
          = ∑ i : Fin M, ∑ j : Fin M, ∑ k : Fin (M - 1),
              u i * (F.eigvals k * F.eigvecs k i * F.eigvecs k j) * u j := by
                refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.mul_sum, Finset.sum_mul]
      _ = ∑ i : Fin M, ∑ k : Fin (M - 1), ∑ j : Fin M,
              u i * (F.eigvals k * F.eigvecs k i * F.eigvecs k j) * u j := by
                refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ k : Fin (M - 1), ∑ i : Fin M, ∑ j : Fin M,
              u i * (F.eigvals k * F.eigvecs k i * F.eigvecs k j) * u j := Finset.sum_comm
      _ = ∑ k : Fin (M - 1), F.eigvals k * (∑ m : Fin M, F.eigvecs k m * u m) ^ 2 := by
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [sq, Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => ?_
                ring
  rw [hquad]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (le_of_lt (F.eigvals_pos k)) (sq_nonneg _)

theorem CoalescentSpectralCov.proj_add_const {M : ℕ} (F : CoalescentSpectralCov M)
    (k : Fin (M - 1)) (z : Fin M → ℝ) (c : ℝ) :
    F.proj k (fun m => z m + c) = F.proj k z := by
  unfold proj
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, F.eigvecs_centered k, zero_mul, add_zero]

theorem CoalescentSpectralCov.proj_smul {M : ℕ} (F : CoalescentSpectralCov M)
    (k : Fin (M - 1)) (c : ℝ) (z : Fin M → ℝ) :
    F.proj k (fun m => c * z m) = c * F.proj k z := by
  unfold proj
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

theorem CoalescentSpectralCov.proj_add {M : ℕ} (F : CoalescentSpectralCov M)
    (k : Fin (M - 1)) (z₁ z₂ : Fin M → ℝ) :
    F.proj k (fun m => z₁ m + z₂ m) = F.proj k z₁ + F.proj k z₂ := by
  unfold proj
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib]

theorem CoalescentSpectralCov.proj_sum {M : ℕ} {ι : Type*} (F : CoalescentSpectralCov M)
    (s : Finset ι) (k : Fin (M - 1)) (f : ι → Fin M → ℝ) :
    F.proj k (fun m => ∑ i ∈ s, f i m) = ∑ i ∈ s, F.proj k (f i) := by
  unfold proj
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

noncomputable def polygenicScore {L M : ℕ} (β : Fin L → ℝ) (p : Fin L → Fin M → ℝ)
    (m : Fin M) : ℝ :=
  ∑ ℓ : Fin L, β ℓ * p ℓ m

noncomputable def geneticVariance {L : ℕ} (β pbar : Fin L → ℝ) : ℝ :=
  2 * ∑ ℓ : Fin L, (β ℓ) ^ 2 * pbar ℓ * (1 - pbar ℓ)

theorem geneticVariance_nonneg {L : ℕ} (β pbar : Fin L → ℝ)
    (hp : ∀ ℓ, 0 ≤ pbar ℓ ∧ pbar ℓ ≤ 1) :
    0 ≤ geneticVariance β pbar := by
  unfold geneticVariance
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun ℓ _ => ?_)
  have h0 : 0 ≤ pbar ℓ := (hp ℓ).1
  have h1 : 0 ≤ 1 - pbar ℓ := sub_nonneg.mpr (hp ℓ).2
  exact mul_nonneg (mul_nonneg (sq_nonneg _) h0) h1

theorem geneticVariance_pos {L : ℕ} (β pbar : Fin L → ℝ)
    (hp : ∀ ℓ, 0 ≤ pbar ℓ ∧ pbar ℓ ≤ 1)
    (hex : ∃ ℓ, β ℓ ≠ 0 ∧ 0 < pbar ℓ ∧ pbar ℓ < 1) :
    0 < geneticVariance β pbar := by
  unfold geneticVariance
  refine mul_pos (by positivity) ?_
  rcases hex with ⟨ℓ0, hβ, hp0, hp1⟩
  refine Finset.sum_pos' (fun ℓ _ => ?_) ⟨ℓ0, Finset.mem_univ ℓ0, ?_⟩
  · have h0 : 0 ≤ pbar ℓ := (hp ℓ).1
    have h1 : 0 ≤ 1 - pbar ℓ := sub_nonneg.mpr (hp ℓ).2
    exact mul_nonneg (mul_nonneg (sq_nonneg _) h0) h1
  · exact mul_pos (mul_pos (sq_pos_of_ne_zero hβ) hp0) (sub_pos.mpr hp1)

theorem geneticVariance_scale {L : ℕ} (c : ℝ) (β pbar : Fin L → ℝ) :
    geneticVariance (fun ℓ => c * β ℓ) pbar = c ^ 2 * geneticVariance β pbar := by
  unfold geneticVariance
  have hsum :
      ∑ ℓ : Fin L, (c * β ℓ) ^ 2 * pbar ℓ * (1 - pbar ℓ) =
        c ^ 2 * ∑ ℓ : Fin L, (β ℓ) ^ 2 * pbar ℓ * (1 - pbar ℓ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    ring
  rw [hsum]
  ring

noncomputable def bergCoopQX {L M : ℕ} (F : CoalescentSpectralCov M) (β pbar : Fin L → ℝ)
    (p : Fin L → Fin M → ℝ) : ℝ :=
  (2 / geneticVariance β pbar) *
    ∑ k : Fin (M - 1), (F.proj k (polygenicScore β p)) ^ 2 / F.eigvals k

theorem bergCoopQX_nonneg {L M : ℕ} (F : CoalescentSpectralCov M) (β pbar : Fin L → ℝ)
    (p : Fin L → Fin M → ℝ) (hV : 0 ≤ geneticVariance β pbar) :
    0 ≤ bergCoopQX F β pbar p := by
  unfold bergCoopQX
  refine mul_nonneg (div_nonneg (by positivity) hV) (Finset.sum_nonneg fun k _ => ?_)
  exact div_nonneg (sq_nonneg _) (le_of_lt (F.eigvals_pos k))

theorem bergCoopQX_eq_quadForm {L M : ℕ} (F : CoalescentSpectralCov M) (β pbar : Fin L → ℝ)
    (p : Fin L → Fin M → ℝ) :
    bergCoopQX F β pbar p =
      (2 / geneticVariance β pbar) *
        ∑ i : Fin M, ∑ j : Fin M,
          polygenicScore β p i * F.covMatrixPinv i j * polygenicScore β p j := by
  unfold bergCoopQX
  congr 1
  set z : Fin M → ℝ := polygenicScore β p
  unfold CoalescentSpectralCov.covMatrixPinv CoalescentSpectralCov.proj
  symm
  calc
    ∑ i : Fin M, ∑ j : Fin M,
        z i * (∑ k : Fin (M - 1), (F.eigvals k)⁻¹ * F.eigvecs k i * F.eigvecs k j) * z j
        = ∑ i : Fin M, ∑ j : Fin M, ∑ k : Fin (M - 1),
            z i * ((F.eigvals k)⁻¹ * F.eigvecs k i * F.eigvecs k j) * z j := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum, Finset.sum_mul]
    _ = ∑ i : Fin M, ∑ k : Fin (M - 1), ∑ j : Fin M,
            z i * ((F.eigvals k)⁻¹ * F.eigvecs k i * F.eigvecs k j) * z j := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ k : Fin (M - 1), ∑ i : Fin M, ∑ j : Fin M,
            z i * ((F.eigvals k)⁻¹ * F.eigvecs k i * F.eigvecs k j) * z j := Finset.sum_comm
    _ = ∑ k : Fin (M - 1), (∑ m : Fin M, F.eigvecs k m * z m) ^ 2 / F.eigvals k := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [div_eq_mul_inv, mul_comm, sq, Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              ring

theorem bergCoopQX_shift_invariant {L M : ℕ} (F : CoalescentSpectralCov M) (β pbar : Fin L → ℝ)
    (p : Fin L → Fin M → ℝ) (a : Fin L → ℝ) :
    bergCoopQX F β pbar (fun ℓ m => p ℓ m + a ℓ) = bergCoopQX F β pbar p := by
  unfold bergCoopQX
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have hscore : polygenicScore β (fun ℓ m => p ℓ m + a ℓ) =
      fun m => polygenicScore β p m + ∑ ℓ : Fin L, β ℓ * a ℓ := by
    ext m
    unfold polygenicScore
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib]
  rw [hscore, F.proj_add_const]

theorem bergCoopQX_scale_invariant {L M : ℕ} (F : CoalescentSpectralCov M) (β pbar : Fin L → ℝ)
    (p : Fin L → Fin M → ℝ) {c : ℝ} (hc : c ≠ 0) :
    bergCoopQX F (fun ℓ => c * β ℓ) pbar p = bergCoopQX F β pbar p := by
  unfold bergCoopQX
  rw [geneticVariance_scale]
  have hscore : polygenicScore (fun ℓ => c * β ℓ) p = fun m => c * polygenicScore β p m := by
    ext m
    unfold polygenicScore
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    ring
  have hsum :
      ∑ k : Fin (M - 1),
          (F.proj k (polygenicScore (fun ℓ => c * β ℓ) p)) ^ 2 / F.eigvals k =
        c ^ 2 * ∑ k : Fin (M - 1), (F.proj k (polygenicScore β p)) ^ 2 / F.eigvals k := by
    rw [hscore, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [F.proj_smul]
    ring
  rw [hsum]
  by_cases hV : geneticVariance β pbar = 0
  · simp [hV]
  · field_simp [hc, hV]

structure NeutralDriftSecondMoments {L M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (F : CoalescentSpectralCov M) (pbar : Fin L → ℝ)
    (P : Fin L → Fin M → Ω → ℝ) : Prop where
  integrable_proj : ∀ ℓ k, Integrable (fun ω => F.proj k (fun m => P ℓ m ω)) μ
  zero_mean : ∀ ℓ k, ∫ ω, F.proj k (fun m => P ℓ m ω) ∂μ = 0
  integrable_prod : ∀ ℓ₁ ℓ₂ k,
    Integrable (fun ω => F.proj k (fun m => P ℓ₁ m ω) * F.proj k (fun m => P ℓ₂ m ω)) μ
  cov_eq : ∀ ℓ₁ ℓ₂ k,
    ∫ ω, F.proj k (fun m => P ℓ₁ m ω) * F.proj k (fun m => P ℓ₂ m ω) ∂μ =
      if ℓ₁ = ℓ₂ then pbar ℓ₁ * (1 - pbar ℓ₁) * F.eigvals k else 0

private lemma proj_polygenicScore_eq {L M : ℕ} (F : CoalescentSpectralCov M)
    (β : Fin L → ℝ) (p : Fin L → Fin M → ℝ) (k : Fin (M - 1)) :
    F.proj k (polygenicScore β p) = ∑ ℓ : Fin L, β ℓ * F.proj k (p ℓ) := by
  have h1 : polygenicScore β p = fun m => ∑ ℓ : Fin L, β ℓ * p ℓ m := rfl
  rw [h1, F.proj_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  exact F.proj_smul k (β ℓ) (p ℓ)

private lemma neutral_proj_score_integrable {L M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {F : CoalescentSpectralCov M} {pbar : Fin L → ℝ}
    {P : Fin L → Fin M → Ω → ℝ} (hN : NeutralDriftSecondMoments μ F pbar P)
    (β : Fin L → ℝ) (k : Fin (M - 1)) :
    Integrable (fun ω => F.proj k (polygenicScore β (fun ℓ m => P ℓ m ω))) μ := by
  have hfn : (fun ω => F.proj k (polygenicScore β (fun ℓ m => P ℓ m ω))) =
      (fun ω => ∑ ℓ : Fin L, β ℓ * F.proj k (fun m => P ℓ m ω)) := by
    ext ω
    exact proj_polygenicScore_eq F β (fun ℓ m => P ℓ m ω) k
  rw [hfn]
  exact integrable_finsetSum Finset.univ fun ℓ _ => (hN.integrable_proj ℓ k).const_mul (β ℓ)

private lemma neutral_proj_score_integral_zero {L M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {F : CoalescentSpectralCov M} {pbar : Fin L → ℝ}
    {P : Fin L → Fin M → Ω → ℝ} (hN : NeutralDriftSecondMoments μ F pbar P)
    (β : Fin L → ℝ) (k : Fin (M - 1)) :
    ∫ ω, F.proj k (polygenicScore β (fun ℓ m => P ℓ m ω)) ∂μ = 0 := by
  have hfn : (fun ω => F.proj k (polygenicScore β (fun ℓ m => P ℓ m ω))) =
      (fun ω => ∑ ℓ : Fin L, β ℓ * F.proj k (fun m => P ℓ m ω)) := by
    ext ω
    exact proj_polygenicScore_eq F β (fun ℓ m => P ℓ m ω) k
  rw [hfn, integral_finsetSum Finset.univ
    (fun ℓ _ => (hN.integrable_proj ℓ k).const_mul (β ℓ))]
  refine Finset.sum_eq_zero fun ℓ _ => ?_
  rw [integral_const_mul, hN.zero_mean ℓ k, mul_zero]

private lemma neutral_proj_score_sq_integrable {L M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {F : CoalescentSpectralCov M} {pbar : Fin L → ℝ}
    {P : Fin L → Fin M → Ω → ℝ} (hN : NeutralDriftSecondMoments μ F pbar P)
    (β : Fin L → ℝ) (k : Fin (M - 1)) :
    Integrable (fun ω => (F.proj k (polygenicScore β (fun ℓ m => P ℓ m ω))) ^ 2) μ := by
  have hfn : (fun ω => (F.proj k (polygenicScore β (fun ℓ m => P ℓ m ω))) ^ 2) =
      (fun ω => ∑ ℓ₁ : Fin L, ∑ ℓ₂ : Fin L,
        (β ℓ₁ * β ℓ₂) *
          (F.proj k (fun m => P ℓ₁ m ω) * F.proj k (fun m => P ℓ₂ m ω))) := by
    ext ω
    rw [proj_polygenicScore_eq, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ℓ₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ₂ _ => ?_
    ring
  rw [hfn]
  refine integrable_finsetSum Finset.univ fun ℓ₁ _ => ?_
  refine integrable_finsetSum Finset.univ fun ℓ₂ _ => ?_
  exact (hN.integrable_prod ℓ₁ ℓ₂ k).const_mul (β ℓ₁ * β ℓ₂)

private lemma neutral_proj_score_sq_integral {L M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {F : CoalescentSpectralCov M} {pbar : Fin L → ℝ}
    {P : Fin L → Fin M → Ω → ℝ} (hN : NeutralDriftSecondMoments μ F pbar P)
    (β : Fin L → ℝ) (k : Fin (M - 1)) :
    ∫ ω, (F.proj k (polygenicScore β (fun ℓ m => P ℓ m ω))) ^ 2 ∂μ =
      (geneticVariance β pbar / 2) * F.eigvals k := by
  have hfn : (fun ω => (F.proj k (polygenicScore β (fun ℓ m => P ℓ m ω))) ^ 2) =
      (fun ω => ∑ ℓ₁ : Fin L, ∑ ℓ₂ : Fin L,
        (β ℓ₁ * β ℓ₂) *
          (F.proj k (fun m => P ℓ₁ m ω) * F.proj k (fun m => P ℓ₂ m ω))) := by
    ext ω
    rw [proj_polygenicScore_eq, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ℓ₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ₂ _ => ?_
    ring
  rw [hfn, integral_finsetSum Finset.univ]
  · have hinner : ∀ ℓ₁ : Fin L,
        ∫ ω, (∑ ℓ₂ : Fin L, (β ℓ₁ * β ℓ₂) *
          (F.proj k (fun m => P ℓ₁ m ω) * F.proj k (fun m => P ℓ₂ m ω))) ∂μ =
          (β ℓ₁) ^ 2 * pbar ℓ₁ * (1 - pbar ℓ₁) * F.eigvals k := by
      intro ℓ₁
      rw [integral_finsetSum Finset.univ]
      · simp_rw [integral_const_mul, hN.cov_eq]
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        ring
      · intro ℓ₂ _
        exact (hN.integrable_prod ℓ₁ ℓ₂ k).const_mul (β ℓ₁ * β ℓ₂)
    simp_rw [hinner]
    unfold geneticVariance
    rw [← Finset.sum_mul]
    ring
  · intro ℓ₁ _
    refine integrable_finsetSum Finset.univ fun ℓ₂ _ => ?_
    exact (hN.integrable_prod ℓ₁ ℓ₂ k).const_mul (β ℓ₁ * β ℓ₂)

theorem bergCoopQX_neutral_expectation_eq {L M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (F : CoalescentSpectralCov M) (β pbar : Fin L → ℝ)
    (P : Fin L → Fin M → Ω → ℝ) (hN : NeutralDriftSecondMoments μ F pbar P)
    (hV : 0 < geneticVariance β pbar) :
    ∫ ω, bergCoopQX F β pbar (fun ℓ m => P ℓ m ω) ∂μ = ((M - 1 : ℕ) : ℝ) := by
  unfold bergCoopQX
  rw [integral_const_mul, integral_finsetSum Finset.univ]
  · have hterm : ∀ k : Fin (M - 1),
        ∫ ω, (F.proj k (polygenicScore β (fun ℓ m => P ℓ m ω))) ^ 2 / F.eigvals k ∂μ =
          geneticVariance β pbar / 2 := by
      intro k
      rw [integral_div, neutral_proj_score_sq_integral hN β k]
      have hpos : F.eigvals k ≠ 0 := (F.eigvals_pos k).ne'
      field_simp [hpos]
    simp_rw [hterm]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hVne : geneticVariance β pbar ≠ 0 := hV.ne'
    field_simp [hVne]
  · intro k _
    exact (neutral_proj_score_sq_integrable hN β k).div_const (F.eigvals k)

noncomputable def directionalSelectionExcess {L M : ℕ} (F : CoalescentSpectralCov M)
    (β δ pbar : Fin L → ℝ) (u : Fin M → ℝ) : ℝ :=
  (2 * (∑ ℓ : Fin L, β ℓ * δ ℓ) ^ 2 / geneticVariance β pbar) *
    ∑ k : Fin (M - 1), (F.proj k u) ^ 2 / F.eigvals k

theorem directionalSelectionExcess_pos {L M : ℕ} (F : CoalescentSpectralCov M)
    (β δ pbar : Fin L → ℝ) (u : Fin M → ℝ) (hV : 0 < geneticVariance β pbar)
    (hβδ : ∑ ℓ : Fin L, β ℓ * δ ℓ ≠ 0) (hu : ∃ k : Fin (M - 1), F.proj k u ≠ 0) :
    0 < directionalSelectionExcess F β δ pbar u := by
  unfold directionalSelectionExcess
  refine mul_pos (div_pos (mul_pos (by positivity) (sq_pos_of_ne_zero hβδ)) hV) ?_
  rcases hu with ⟨k0, hk0⟩
  refine Finset.sum_pos' (fun k _ => div_nonneg (sq_nonneg _) (le_of_lt (F.eigvals_pos k)))
    ⟨k0, Finset.mem_univ k0, div_pos (sq_pos_of_ne_zero hk0) (F.eigvals_pos k0)⟩

theorem bergCoopQX_directional_selection_eq {L M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (F : CoalescentSpectralCov M)
    (β δ pbar : Fin L → ℝ) (u : Fin M → ℝ) (E : Fin L → Fin M → Ω → ℝ)
    (hN : NeutralDriftSecondMoments μ F pbar E) (hV : 0 < geneticVariance β pbar) :
    ∫ ω, bergCoopQX F β pbar (fun ℓ m => δ ℓ * u m + E ℓ m ω) ∂μ =
      ((M - 1 : ℕ) : ℝ) + directionalSelectionExcess F β δ pbar u := by
  set s : ℝ := ∑ ℓ : Fin L, β ℓ * δ ℓ
  have hproj_eq : ∀ (k : Fin (M - 1)) (ω : Ω),
      F.proj k (polygenicScore β (fun ℓ m => δ ℓ * u m + E ℓ m ω)) =
        s * F.proj k u + F.proj k (polygenicScore β (fun ℓ m => E ℓ m ω)) := by
    intro k ω
    have hscore : polygenicScore β (fun ℓ m => δ ℓ * u m + E ℓ m ω) =
        fun m => s * u m + polygenicScore β (fun ℓ m => E ℓ m ω) m := by
      ext m
      unfold polygenicScore
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      ring
    rw [hscore, F.proj_add, F.proj_smul]
  have hsq_eq : ∀ (k : Fin (M - 1)) (ω : Ω),
      (F.proj k (polygenicScore β (fun ℓ m => δ ℓ * u m + E ℓ m ω))) ^ 2 =
        (s * F.proj k u) ^ 2 +
          2 * (s * F.proj k u) * F.proj k (polygenicScore β (fun ℓ m => E ℓ m ω)) +
          (F.proj k (polygenicScore β (fun ℓ m => E ℓ m ω))) ^ 2 := by
    intro k ω
    rw [hproj_eq k ω]
    ring
  have hint_sq : ∀ k : Fin (M - 1),
      Integrable (fun ω =>
        (F.proj k (polygenicScore β (fun ℓ m => δ ℓ * u m + E ℓ m ω))) ^ 2) μ := by
    intro k
    have hfn : (fun ω =>
        (F.proj k (polygenicScore β (fun ℓ m => δ ℓ * u m + E ℓ m ω))) ^ 2) =
        (fun ω => (s * F.proj k u) ^ 2 +
          2 * (s * F.proj k u) * F.proj k (polygenicScore β (fun ℓ m => E ℓ m ω)) +
          (F.proj k (polygenicScore β (fun ℓ m => E ℓ m ω))) ^ 2) := by
      ext ω
      exact hsq_eq k ω
    rw [hfn]
    exact ((integrable_const ((s * F.proj k u) ^ 2)).add
      ((neutral_proj_score_integrable hN β k).const_mul (2 * (s * F.proj k u)))).add
      (neutral_proj_score_sq_integrable hN β k)
  unfold bergCoopQX
  rw [integral_const_mul, integral_finsetSum Finset.univ]
  · have hterm : ∀ k : Fin (M - 1),
        ∫ ω, (F.proj k (polygenicScore β (fun ℓ m => δ ℓ * u m + E ℓ m ω))) ^ 2 / F.eigvals k ∂μ =
          geneticVariance β pbar / 2 + s ^ 2 * ((F.proj k u) ^ 2 / F.eigvals k) := by
      intro k
      rw [integral_div]
      have hfn : (fun ω =>
          (F.proj k (polygenicScore β (fun ℓ m => δ ℓ * u m + E ℓ m ω))) ^ 2) =
          (fun ω => (s * F.proj k u) ^ 2 +
            2 * (s * F.proj k u) * F.proj k (polygenicScore β (fun ℓ m => E ℓ m ω)) +
            (F.proj k (polygenicScore β (fun ℓ m => E ℓ m ω))) ^ 2) := by
        ext ω
        exact hsq_eq k ω
      rw [hfn]
      have h1 : Integrable (fun _ : Ω => (s * F.proj k u) ^ 2) μ := integrable_const _
      have h2 : Integrable
          (fun ω => 2 * (s * F.proj k u) * F.proj k (polygenicScore β (fun ℓ m => E ℓ m ω))) μ :=
        (neutral_proj_score_integrable hN β k).const_mul _
      have h12 : Integrable
          (fun ω => (s * F.proj k u) ^ 2 +
            2 * (s * F.proj k u) * F.proj k (polygenicScore β (fun ℓ m => E ℓ m ω))) μ :=
        h1.add h2
      have h3 : Integrable
          (fun ω => (F.proj k (polygenicScore β (fun ℓ m => E ℓ m ω))) ^ 2) μ :=
        neutral_proj_score_sq_integrable hN β k
      rw [integral_add h12 h3, integral_add h1 h2]
      rw [integral_const, probReal_univ, one_smul]
      rw [integral_const_mul, neutral_proj_score_integral_zero hN β k, mul_zero, add_zero]
      rw [neutral_proj_score_sq_integral hN β k]
      have hpos : F.eigvals k ≠ 0 := (F.eigvals_pos k).ne'
      field_simp [hpos]
      ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold directionalSelectionExcess
    have hVne : geneticVariance β pbar ≠ 0 := hV.ne'
    field_simp [hVne]
    ring
  · intro k _
    exact (hint_sq k).div_const (F.eigvals k)

theorem bergCoopQX_directional_selection_gt_neutral {L M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (F : CoalescentSpectralCov M)
    (β δ pbar : Fin L → ℝ) (u : Fin M → ℝ) (E : Fin L → Fin M → Ω → ℝ)
    (hN : NeutralDriftSecondMoments μ F pbar E) (hV : 0 < geneticVariance β pbar)
    (hβδ : ∑ ℓ : Fin L, β ℓ * δ ℓ ≠ 0) (hu : ∃ k : Fin (M - 1), F.proj k u ≠ 0) :
    ((M - 1 : ℕ) : ℝ) <
      ∫ ω, bergCoopQX F β pbar (fun ℓ m => δ ℓ * u m + E ℓ m ω) ∂μ := by
  rw [bergCoopQX_directional_selection_eq F β δ pbar u E hN hV]
  exact lt_add_of_pos_right _ (directionalSelectionExcess_pos F β δ pbar u hV hβδ hu)

end BergCoopQX

section StratificationCollapse

noncomputable def stratifiedQX {L M : ℕ} (F : CoalescentSpectralCov M) (β pbar : Fin L → ℝ)
    (γ : ℝ) (c : Fin L → ℝ) (p : Fin L → Fin M → ℝ) : ℝ :=
  (2 / geneticVariance β pbar) *
    ∑ k : Fin (M - 1),
      (F.proj k (polygenicScore (fun ℓ => β ℓ + γ * c ℓ) p)) ^ 2 / F.eigvals k

theorem stratifiedQX_zero {L M : ℕ} (F : CoalescentSpectralCov M) (β pbar : Fin L → ℝ)
    (c : Fin L → ℝ) (p : Fin L → Fin M → ℝ) :
    stratifiedQX F β pbar 0 c p = bergCoopQX F β pbar p := by
  simp [stratifiedQX, bergCoopQX]

structure StratifiedGwasMoments {L M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (F : CoalescentSpectralCov M) (pbar : Fin L → ℝ)
    (P : Fin L → Fin M → Ω → ℝ) (C : Fin L → Ω → ℝ) (k0 : Fin (M - 1)) (ρ : ℝ)
    (varW : Fin L → Fin (M - 1) → ℝ) : Prop where
  neutral : NeutralDriftSecondMoments μ F pbar P
  integrable_cross : ∀ ℓ₁ ℓ₂ k,
    Integrable
      (fun ω => F.proj k (fun m => P ℓ₁ m ω) * (C ℓ₂ ω * F.proj k (fun m => P ℓ₂ m ω))) μ
  integrable_strat_prod : ∀ ℓ₁ ℓ₂ k,
    Integrable
      (fun ω => (C ℓ₁ ω * F.proj k (fun m => P ℓ₁ m ω)) *
        (C ℓ₂ ω * F.proj k (fun m => P ℓ₂ m ω))) μ
  zero_cross : ∀ ℓ₁ ℓ₂ k,
    ∫ ω, F.proj k (fun m => P ℓ₁ m ω) * (C ℓ₂ ω * F.proj k (fun m => P ℓ₂ m ω)) ∂μ = 0
  varW_nonneg : ∀ ℓ k, 0 ≤ varW ℓ k
  strat_second_moment : ∀ ℓ₁ ℓ₂ k,
    ∫ ω, (C ℓ₁ ω * F.proj k (fun m => P ℓ₁ m ω)) *
        (C ℓ₂ ω * F.proj k (fun m => P ℓ₂ m ω)) ∂μ =
      (if ℓ₁ = ℓ₂ then varW ℓ₁ k else 0) +
        (if k = k0 then
          (ρ * pbar ℓ₁ * (1 - pbar ℓ₁) * F.eigvals k0) *
            (ρ * pbar ℓ₂ * (1 - pbar ℓ₂) * F.eigvals k0)
        else 0)

noncomputable def stratificationInflationCoeff {L M : ℕ} (F : CoalescentSpectralCov M)
    (β pbar : Fin L → ℝ) (k0 : Fin (M - 1)) (ρ : ℝ) (varW : Fin L → Fin (M - 1) → ℝ) : ℝ :=
  (2 / geneticVariance β pbar) *
    ((∑ k : Fin (M - 1), (∑ ℓ : Fin L, varW ℓ k) / F.eigvals k) +
      ρ ^ 2 * F.eigvals k0 * (∑ ℓ : Fin L, pbar ℓ * (1 - pbar ℓ)) ^ 2)

theorem stratificationInflationCoeff_pos {L M : ℕ} (F : CoalescentSpectralCov M)
    (β pbar : Fin L → ℝ) (k0 : Fin (M - 1)) (ρ : ℝ) (varW : Fin L → Fin (M - 1) → ℝ)
    (hL : 0 < L) (hρ : ρ ≠ 0) (hp : ∀ ℓ, 0 < pbar ℓ ∧ pbar ℓ < 1)
    (hvarW : ∀ ℓ k, 0 ≤ varW ℓ k) (hV : 0 < geneticVariance β pbar) :
    0 < stratificationInflationCoeff F β pbar k0 ρ varW := by
  unfold stratificationInflationCoeff
  refine mul_pos (div_pos (by positivity) hV) ?_
  have h1 : 0 ≤ ∑ k : Fin (M - 1), (∑ ℓ : Fin L, varW ℓ k) / F.eigvals k :=
    Finset.sum_nonneg fun k _ =>
      div_nonneg (Finset.sum_nonneg fun ℓ _ => hvarW ℓ k) (le_of_lt (F.eigvals_pos k))
  have hsum_pos : 0 < ∑ ℓ : Fin L, pbar ℓ * (1 - pbar ℓ) := by
    refine Finset.sum_pos (fun ℓ _ => mul_pos (hp ℓ).1 (sub_pos.mpr (hp ℓ).2)) ?_
    exact ⟨⟨0, hL⟩, Finset.mem_univ _⟩
  have h2 : 0 < ρ ^ 2 * F.eigvals k0 * (∑ ℓ : Fin L, pbar ℓ * (1 - pbar ℓ)) ^ 2 :=
    mul_pos (mul_pos (sq_pos_of_ne_zero hρ) (F.eigvals_pos k0)) (sq_pos_of_pos hsum_pos)
  linarith

private lemma stratified_unnormalized_expectation {L M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (F : CoalescentSpectralCov M) (β pbar : Fin L → ℝ) (γ : ℝ)
    (P : Fin L → Fin M → Ω → ℝ) (C : Fin L → Ω → ℝ) (k0 : Fin (M - 1)) (ρ : ℝ)
    (varW : Fin L → Fin (M - 1) → ℝ) (hS : StratifiedGwasMoments μ F pbar P C k0 ρ varW) :
    ∫ ω, ∑ k : Fin (M - 1),
        (F.proj k (polygenicScore (fun ℓ => β ℓ + γ * C ℓ ω) (fun ℓ m => P ℓ m ω))) ^ 2 /
          F.eigvals k ∂μ =
      ((M - 1 : ℕ) : ℝ) * (geneticVariance β pbar / 2) +
        γ ^ 2 * ((∑ k : Fin (M - 1), (∑ ℓ : Fin L, varW ℓ k) / F.eigvals k) +
          ρ ^ 2 * F.eigvals k0 * (∑ ℓ : Fin L, pbar ℓ * (1 - pbar ℓ)) ^ 2) := by
  let A : Fin (M - 1) → Ω → ℝ := fun k ω =>
    F.proj k (polygenicScore β (fun ℓ m => P ℓ m ω))
  let B : Fin (M - 1) → Ω → ℝ := fun k ω =>
    ∑ ℓ : Fin L, C ℓ ω * F.proj k (fun m => P ℓ m ω)
  have hdecomp : ∀ (k : Fin (M - 1)) (ω : Ω),
      F.proj k (polygenicScore (fun ℓ => β ℓ + γ * C ℓ ω) (fun ℓ m => P ℓ m ω)) =
        A k ω + γ * B k ω := by
    intro k ω
    rw [proj_polygenicScore_eq]
    have hA : A k ω = ∑ ℓ : Fin L, β ℓ * F.proj k (fun m => P ℓ m ω) :=
      proj_polygenicScore_eq F β (fun ℓ m => P ℓ m ω) k
    rw [hA, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    ring
  have hAB_eq : ∀ (k : Fin (M - 1)) (ω : Ω),
      A k ω * B k ω = ∑ ℓ₁ : Fin L, ∑ ℓ₂ : Fin L,
        β ℓ₁ * (F.proj k (fun m => P ℓ₁ m ω) * (C ℓ₂ ω * F.proj k (fun m => P ℓ₂ m ω))) := by
    intro k ω
    have hA : A k ω = ∑ ℓ : Fin L, β ℓ * F.proj k (fun m => P ℓ m ω) :=
      proj_polygenicScore_eq F β (fun ℓ m => P ℓ m ω) k
    rw [hA, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ℓ₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ₂ _ => ?_
    ring
  have hB2_eq : ∀ (k : Fin (M - 1)) (ω : Ω),
      (B k ω) ^ 2 = ∑ ℓ₁ : Fin L, ∑ ℓ₂ : Fin L,
        (C ℓ₁ ω * F.proj k (fun m => P ℓ₁ m ω)) * (C ℓ₂ ω * F.proj k (fun m => P ℓ₂ m ω)) := by
    intro k ω
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ℓ₁ _ => ?_
    rw [Finset.mul_sum]
  have hint_A2 : ∀ k : Fin (M - 1), Integrable (fun ω => (A k ω) ^ 2) μ := fun k =>
    neutral_proj_score_sq_integrable hS.neutral β k
  have hint_AB : ∀ k : Fin (M - 1), Integrable (fun ω => A k ω * B k ω) μ := by
    intro k
    have hfn : (fun ω => A k ω * B k ω) = (fun ω => ∑ ℓ₁ : Fin L, ∑ ℓ₂ : Fin L,
        β ℓ₁ * (F.proj k (fun m => P ℓ₁ m ω) * (C ℓ₂ ω * F.proj k (fun m => P ℓ₂ m ω)))) := by
      ext ω
      exact hAB_eq k ω
    rw [hfn]
    refine integrable_finsetSum Finset.univ fun ℓ₁ _ => ?_
    refine integrable_finsetSum Finset.univ fun ℓ₂ _ => ?_
    exact (hS.integrable_cross ℓ₁ ℓ₂ k).const_mul (β ℓ₁)
  have hint_B2 : ∀ k : Fin (M - 1), Integrable (fun ω => (B k ω) ^ 2) μ := by
    intro k
    have hfn : (fun ω => (B k ω) ^ 2) = (fun ω => ∑ ℓ₁ : Fin L, ∑ ℓ₂ : Fin L,
        (C ℓ₁ ω * F.proj k (fun m => P ℓ₁ m ω)) * (C ℓ₂ ω * F.proj k (fun m => P ℓ₂ m ω))) := by
      ext ω
      exact hB2_eq k ω
    rw [hfn]
    refine integrable_finsetSum Finset.univ fun ℓ₁ _ => ?_
    refine integrable_finsetSum Finset.univ fun ℓ₂ _ => ?_
    exact hS.integrable_strat_prod ℓ₁ ℓ₂ k
  have hzero_AB : ∀ k : Fin (M - 1), ∫ ω, A k ω * B k ω ∂μ = 0 := by
    intro k
    have hfn : (fun ω => A k ω * B k ω) = (fun ω => ∑ ℓ₁ : Fin L, ∑ ℓ₂ : Fin L,
        β ℓ₁ * (F.proj k (fun m => P ℓ₁ m ω) * (C ℓ₂ ω * F.proj k (fun m => P ℓ₂ m ω)))) := by
      ext ω
      exact hAB_eq k ω
    rw [hfn, integral_finsetSum Finset.univ]
    · refine Finset.sum_eq_zero fun ℓ₁ _ => ?_
      rw [integral_finsetSum Finset.univ]
      · refine Finset.sum_eq_zero fun ℓ₂ _ => ?_
        rw [integral_const_mul, hS.zero_cross ℓ₁ ℓ₂ k, mul_zero]
      · intro ℓ₂ _
        exact (hS.integrable_cross ℓ₁ ℓ₂ k).const_mul (β ℓ₁)
    · intro ℓ₁ _
      refine integrable_finsetSum Finset.univ fun ℓ₂ _ => ?_
      exact (hS.integrable_cross ℓ₁ ℓ₂ k).const_mul (β ℓ₁)
  have hint_B2_val : ∀ k : Fin (M - 1),
      ∫ ω, (B k ω) ^ 2 ∂μ =
        (∑ ℓ : Fin L, varW ℓ k) +
          if k = k0 then
            (ρ * F.eigvals k0 * ∑ ℓ : Fin L, pbar ℓ * (1 - pbar ℓ)) ^ 2
          else 0 := by
    intro k
    have hfn : (fun ω => (B k ω) ^ 2) = (fun ω => ∑ ℓ₁ : Fin L, ∑ ℓ₂ : Fin L,
        (C ℓ₁ ω * F.proj k (fun m => P ℓ₁ m ω)) * (C ℓ₂ ω * F.proj k (fun m => P ℓ₂ m ω))) := by
      ext ω
      exact hB2_eq k ω
    rw [hfn, integral_finsetSum Finset.univ]
    · have hinner : ∀ ℓ₁ : Fin L,
          ∫ ω, (∑ ℓ₂ : Fin L,
            (C ℓ₁ ω * F.proj k (fun m => P ℓ₁ m ω)) *
              (C ℓ₂ ω * F.proj k (fun m => P ℓ₂ m ω))) ∂μ =
            varW ℓ₁ k +
              if k = k0 then
                (ρ * pbar ℓ₁ * (1 - pbar ℓ₁) * F.eigvals k0) *
                  ∑ ℓ₂ : Fin L, ρ * pbar ℓ₂ * (1 - pbar ℓ₂) * F.eigvals k0
              else 0 := by
        intro ℓ₁
        rw [integral_finsetSum Finset.univ (fun ℓ₂ _ => hS.integrable_strat_prod ℓ₁ ℓ₂ k)]
        simp_rw [hS.strat_second_moment]
        rw [Finset.sum_add_distrib]
        congr 1
        · simp
        · by_cases hk : k = k0
          · simp [hk, Finset.mul_sum]
          · simp [hk]
      simp_rw [hinner]
      rw [Finset.sum_add_distrib]
      congr 1
      by_cases hk : k = k0
      · simp only [hk, ↓reduceIte]
        rw [← Finset.sum_mul]
        have hfac : ∑ ℓ : Fin L, ρ * pbar ℓ * (1 - pbar ℓ) * F.eigvals k0 =
            ρ * F.eigvals k0 * ∑ ℓ : Fin L, pbar ℓ * (1 - pbar ℓ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ℓ _ => ?_
          ring
        rw [hfac, sq]
      · simp [hk]
    · intro ℓ₁ _
      exact integrable_finsetSum Finset.univ fun ℓ₂ _ => hS.integrable_strat_prod ℓ₁ ℓ₂ k
  have hsq_decomp : ∀ (k : Fin (M - 1)) (ω : Ω),
      (F.proj k (polygenicScore (fun ℓ => β ℓ + γ * C ℓ ω) (fun ℓ m => P ℓ m ω))) ^ 2 =
        (A k ω) ^ 2 + 2 * γ * (A k ω * B k ω) + γ ^ 2 * (B k ω) ^ 2 := by
    intro k ω
    rw [hdecomp k ω]
    ring
  have hint_k : ∀ k : Fin (M - 1),
      Integrable (fun ω =>
        (F.proj k (polygenicScore (fun ℓ => β ℓ + γ * C ℓ ω) (fun ℓ m => P ℓ m ω))) ^ 2 /
          F.eigvals k) μ := by
    intro k
    have hfn : (fun ω =>
        (F.proj k (polygenicScore (fun ℓ => β ℓ + γ * C ℓ ω) (fun ℓ m => P ℓ m ω))) ^ 2) =
        (fun ω => (A k ω) ^ 2 + 2 * γ * (A k ω * B k ω) + γ ^ 2 * (B k ω) ^ 2) := by
      ext ω
      exact hsq_decomp k ω
    have hsq : Integrable
        (fun ω =>
          (F.proj k (polygenicScore (fun ℓ => β ℓ + γ * C ℓ ω) (fun ℓ m => P ℓ m ω))) ^ 2) μ := by
      rw [hfn]
      exact ((hint_A2 k).add ((hint_AB k).const_mul (2 * γ))).add ((hint_B2 k).const_mul (γ ^ 2))
    exact hsq.div_const (F.eigvals k)
  rw [integral_finsetSum Finset.univ (fun k _ => hint_k k)]
  have hterm : ∀ k : Fin (M - 1),
      ∫ ω, (F.proj k (polygenicScore (fun ℓ => β ℓ + γ * C ℓ ω) (fun ℓ m => P ℓ m ω))) ^ 2 /
          F.eigvals k ∂μ =
        geneticVariance β pbar / 2 +
          γ ^ 2 * ((∑ ℓ : Fin L, varW ℓ k) / F.eigvals k +
            if k = k0 then
              ρ ^ 2 * F.eigvals k0 * (∑ ℓ : Fin L, pbar ℓ * (1 - pbar ℓ)) ^ 2
            else 0) := by
    intro k
    rw [integral_div]
    have hfn : (fun ω =>
        (F.proj k (polygenicScore (fun ℓ => β ℓ + γ * C ℓ ω) (fun ℓ m => P ℓ m ω))) ^ 2) =
        (fun ω => (A k ω) ^ 2 + 2 * γ * (A k ω * B k ω) + γ ^ 2 * (B k ω) ^ 2) := by
      ext ω
      exact hsq_decomp k ω
    rw [hfn]
    have h1 : Integrable (fun ω => (A k ω) ^ 2) μ := hint_A2 k
    have h2 : Integrable (fun ω => 2 * γ * (A k ω * B k ω)) μ := (hint_AB k).const_mul (2 * γ)
    have h12 : Integrable (fun ω => (A k ω) ^ 2 + 2 * γ * (A k ω * B k ω)) μ := h1.add h2
    have h3 : Integrable (fun ω => γ ^ 2 * (B k ω) ^ 2) μ := (hint_B2 k).const_mul (γ ^ 2)
    rw [integral_add h12 h3, integral_add h1 h2]
    rw [integral_const_mul, hzero_AB k, mul_zero, add_zero]
    rw [integral_const_mul, neutral_proj_score_sq_integral hS.neutral β k, hint_B2_val k]
    have hpos : F.eigvals k ≠ 0 := (F.eigvals_pos k).ne'
    by_cases hk : k = k0
    · subst hk
      simp only [↓reduceIte]
      field_simp [hpos]
    · simp only [hk, ↓reduceIte, add_zero]
      field_simp [hpos]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

theorem bergCoopQX_stratification_inflation_eq {L M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (F : CoalescentSpectralCov M) (β pbar : Fin L → ℝ) (γ : ℝ)
    (P : Fin L → Fin M → Ω → ℝ) (C : Fin L → Ω → ℝ) (k0 : Fin (M - 1)) (ρ : ℝ)
    (varW : Fin L → Fin (M - 1) → ℝ) (hS : StratifiedGwasMoments μ F pbar P C k0 ρ varW)
    (hV : 0 < geneticVariance β pbar) :
    ∫ ω, stratifiedQX F β pbar γ (fun ℓ => C ℓ ω) (fun ℓ m => P ℓ m ω) ∂μ =
      ((M - 1 : ℕ) : ℝ) + γ ^ 2 * stratificationInflationCoeff F β pbar k0 ρ varW := by
  unfold stratifiedQX
  rw [integral_const_mul, stratified_unnormalized_expectation F β pbar γ P C k0 ρ varW hS]
  unfold stratificationInflationCoeff
  have hVne : geneticVariance β pbar ≠ 0 := hV.ne'
  field_simp [hVne]

theorem bergCoopQX_stratification_linear_in_L {L M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (F : CoalescentSpectralCov M) (β pbar : Fin L → ℝ) (γ : ℝ)
    (P : Fin L → Fin M → Ω → ℝ) (C : Fin L → Ω → ℝ) (k0 : Fin (M - 1)) (ρ : ℝ)
    (varW : Fin L → Fin (M - 1) → ℝ) (hS : StratifiedGwasMoments μ F pbar P C k0 ρ varW)
    (p0 b : ℝ) (hpbar : ∀ ℓ, pbar ℓ = p0) (hβ : ∀ ℓ, (β ℓ) ^ 2 = b ^ 2)
    (hb : b ≠ 0) (hp0 : 0 < p0) (hp1 : p0 < 1) (hL : 0 < L) :
    ((2 / geneticVariance β pbar) *
        (γ ^ 2 * ρ ^ 2 * F.eigvals k0 * (∑ ℓ : Fin L, pbar ℓ * (1 - pbar ℓ)) ^ 2) =
      (L : ℝ) * (γ ^ 2 * ρ ^ 2 * p0 * (1 - p0) * F.eigvals k0 / b ^ 2)) ∧
      ((M - 1 : ℕ) : ℝ) +
        (L : ℝ) * (γ ^ 2 * ρ ^ 2 * p0 * (1 - p0) * F.eigvals k0 / b ^ 2) ≤
        ∫ ω, stratifiedQX F β pbar γ (fun ℓ => C ℓ ω) (fun ℓ m => P ℓ m ω) ∂μ := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hLne : (L : ℝ) ≠ 0 := hLpos.ne'
  have hp0ne : p0 ≠ 0 := hp0.ne'
  have h1p0 : 0 < 1 - p0 := sub_pos.mpr hp1
  have h1p0ne : 1 - p0 ≠ 0 := h1p0.ne'
  have hV_eq : geneticVariance β pbar = 2 * (L : ℝ) * b ^ 2 * p0 * (1 - p0) := by
    unfold geneticVariance
    simp_rw [hβ, hpbar]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hV_pos : 0 < geneticVariance β pbar := by
    rw [hV_eq]
    have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb
    positivity
  have hsum_p : ∑ ℓ : Fin L, pbar ℓ * (1 - pbar ℓ) = (L : ℝ) * (p0 * (1 - p0)) := by
    simp_rw [hpbar]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hlin : (2 / geneticVariance β pbar) *
      (γ ^ 2 * ρ ^ 2 * F.eigvals k0 * (∑ ℓ : Fin L, pbar ℓ * (1 - pbar ℓ)) ^ 2) =
      (L : ℝ) * (γ ^ 2 * ρ ^ 2 * p0 * (1 - p0) * F.eigvals k0 / b ^ 2) := by
    rw [hV_eq, hsum_p]
    field_simp [hLne, hb, hp0ne, h1p0ne]
  refine ⟨hlin, ?_⟩
  rw [bergCoopQX_stratification_inflation_eq F β pbar γ P C k0 ρ varW hS hV_pos]
  unfold stratificationInflationCoeff
  have hnonneg :
      0 ≤ γ ^ 2 * ((2 / geneticVariance β pbar) *
        ∑ k : Fin (M - 1), (∑ ℓ : Fin L, varW ℓ k) / F.eigvals k) :=
    mul_nonneg (sq_nonneg γ) (mul_nonneg (div_nonneg (by positivity) (le_of_lt hV_pos))
      (Finset.sum_nonneg fun k _ =>
        div_nonneg (Finset.sum_nonneg fun ℓ _ => hS.varW_nonneg ℓ k) (le_of_lt (F.eigvals_pos k))))
  have hsplit :
      γ ^ 2 * ((2 / geneticVariance β pbar) *
        ((∑ k : Fin (M - 1), (∑ ℓ : Fin L, varW ℓ k) / F.eigvals k) +
          ρ ^ 2 * F.eigvals k0 * (∑ ℓ : Fin L, pbar ℓ * (1 - pbar ℓ)) ^ 2)) =
        γ ^ 2 * ((2 / geneticVariance β pbar) *
          ∑ k : Fin (M - 1), (∑ ℓ : Fin L, varW ℓ k) / F.eigvals k) +
          (2 / geneticVariance β pbar) *
            (γ ^ 2 * ρ ^ 2 * F.eigvals k0 * (∑ ℓ : Fin L, pbar ℓ * (1 - pbar ℓ)) ^ 2) := by
    ring
  rw [hsplit, hlin]
  linarith

theorem bergCoopQX_stratification_strict_inflation {L M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (F : CoalescentSpectralCov M) (β pbar : Fin L → ℝ) (γ : ℝ)
    (P : Fin L → Fin M → Ω → ℝ) (C : Fin L → Ω → ℝ) (k0 : Fin (M - 1)) (ρ : ℝ)
    (varW : Fin L → Fin (M - 1) → ℝ) (hS : StratifiedGwasMoments μ F pbar P C k0 ρ varW)
    (hγ : γ ≠ 0) (hρ : ρ ≠ 0) (hL : 0 < L) (hp : ∀ ℓ, 0 < pbar ℓ ∧ pbar ℓ < 1)
    (hV : 0 < geneticVariance β pbar) :
    ((M - 1 : ℕ) : ℝ) <
      ∫ ω, stratifiedQX F β pbar γ (fun ℓ => C ℓ ω) (fun ℓ m => P ℓ m ω) ∂μ := by
  rw [bergCoopQX_stratification_inflation_eq F β pbar γ P C k0 ρ varW hS hV]
  have hcoeff := stratificationInflationCoeff_pos F β pbar k0 ρ varW hL hρ hp hS.varW_nonneg hV
  exact lt_add_of_pos_right _ (mul_pos (sq_pos_of_ne_zero hγ) hcoeff)

noncomputable def gwasExpectedVariance {L : ℕ} (β pbar : Fin L → ℝ) (γ σc : ℝ) : ℝ :=
  2 * ∑ ℓ : Fin L, ((β ℓ) ^ 2 + γ ^ 2 * σc ^ 2) * pbar ℓ * (1 - pbar ℓ)

noncomputable def stratifiedQX_gwasNorm {L M : ℕ} (F : CoalescentSpectralCov M)
    (β pbar : Fin L → ℝ) (γ σc : ℝ) (c : Fin L → ℝ) (p : Fin L → Fin M → ℝ) : ℝ :=
  (2 / gwasExpectedVariance β pbar γ σc) *
    ∑ k : Fin (M - 1),
      (F.proj k (polygenicScore (fun ℓ => β ℓ + γ * c ℓ) p)) ^ 2 / F.eigvals k

theorem bergCoopQX_gwasNorm_stratification_inflation_eq {L M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (F : CoalescentSpectralCov M) (β pbar : Fin L → ℝ) (γ σc : ℝ)
    (P : Fin L → Fin M → Ω → ℝ) (C : Fin L → Ω → ℝ) (k0 : Fin (M - 1)) (ρ : ℝ)
    (varW κ : Fin L → Fin (M - 1) → ℝ) (hS : StratifiedGwasMoments μ F pbar P C k0 ρ varW)
    (hvarW : ∀ ℓ k, varW ℓ k = σc ^ 2 * pbar ℓ * (1 - pbar ℓ) * F.eigvals k + κ ℓ k)
    (hVg : 0 < gwasExpectedVariance β pbar γ σc) :
    ∫ ω, stratifiedQX_gwasNorm F β pbar γ σc (fun ℓ => C ℓ ω) (fun ℓ m => P ℓ m ω) ∂μ =
      ((M - 1 : ℕ) : ℝ) +
        (2 * γ ^ 2 / gwasExpectedVariance β pbar γ σc) *
          ((∑ k : Fin (M - 1), (∑ ℓ : Fin L, κ ℓ k) / F.eigvals k) +
            ρ ^ 2 * F.eigvals k0 * (∑ ℓ : Fin L, pbar ℓ * (1 - pbar ℓ)) ^ 2) := by
  unfold stratifiedQX_gwasNorm
  rw [integral_const_mul, stratified_unnormalized_expectation F β pbar γ P C k0 ρ varW hS]
  have hsum_varW :
      ∑ k : Fin (M - 1), (∑ ℓ : Fin L, varW ℓ k) / F.eigvals k =
        ((M - 1 : ℕ) : ℝ) * (∑ ℓ : Fin L, σc ^ 2 * pbar ℓ * (1 - pbar ℓ)) +
          ∑ k : Fin (M - 1), (∑ ℓ : Fin L, κ ℓ k) / F.eigvals k := by
    have hterm : ∀ k : Fin (M - 1),
        (∑ ℓ : Fin L, varW ℓ k) / F.eigvals k =
          (∑ ℓ : Fin L, σc ^ 2 * pbar ℓ * (1 - pbar ℓ)) +
            (∑ ℓ : Fin L, κ ℓ k) / F.eigvals k := by
      intro k
      simp_rw [hvarW]
      rw [Finset.sum_add_distrib, add_div, ← Finset.sum_mul]
      have hpos : F.eigvals k ≠ 0 := (F.eigvals_pos k).ne'
      rw [mul_div_cancel_right₀ _ hpos]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hVg_eq : gwasExpectedVariance β pbar γ σc =
      geneticVariance β pbar + 2 * γ ^ 2 * ∑ ℓ : Fin L, σc ^ 2 * pbar ℓ * (1 - pbar ℓ) := by
    unfold gwasExpectedVariance geneticVariance
    have hadd :
        ∑ ℓ : Fin L, ((β ℓ) ^ 2 + γ ^ 2 * σc ^ 2) * pbar ℓ * (1 - pbar ℓ) =
          (∑ ℓ : Fin L, (β ℓ) ^ 2 * pbar ℓ * (1 - pbar ℓ)) +
            γ ^ 2 * ∑ ℓ : Fin L, σc ^ 2 * pbar ℓ * (1 - pbar ℓ) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      ring
    rw [hadd]
    ring
  rw [hsum_varW]
  have hVgne : gwasExpectedVariance β pbar γ σc ≠ 0 := hVg.ne'
  have hcomb :
      ((M - 1 : ℕ) : ℝ) * (geneticVariance β pbar / 2) +
        γ ^ 2 * ((((M - 1 : ℕ) : ℝ) * (∑ ℓ : Fin L, σc ^ 2 * pbar ℓ * (1 - pbar ℓ)) +
          ∑ k : Fin (M - 1), (∑ ℓ : Fin L, κ ℓ k) / F.eigvals k) +
          ρ ^ 2 * F.eigvals k0 * (∑ ℓ : Fin L, pbar ℓ * (1 - pbar ℓ)) ^ 2) =
        ((M - 1 : ℕ) : ℝ) * (gwasExpectedVariance β pbar γ σc / 2) +
          γ ^ 2 * ((∑ k : Fin (M - 1), (∑ ℓ : Fin L, κ ℓ k) / F.eigvals k) +
            ρ ^ 2 * F.eigvals k0 * (∑ ℓ : Fin L, pbar ℓ * (1 - pbar ℓ)) ^ 2) := by
    rw [hVg_eq]
    ring
  rw [hcomb]
  field_simp [hVgne]

theorem qx_stratification_nonidentifiable {L M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (F : CoalescentSpectralCov M) (β pbar : Fin L → ℝ)
    (P : Fin L → Fin M → Ω → ℝ) (C : Fin L → Ω → ℝ) (k0 : Fin (M - 1)) (ρ : ℝ)
    (varW : Fin L → Fin (M - 1) → ℝ) (hS : StratifiedGwasMoments μ F pbar P C k0 ρ varW)
    (hL : 0 < L) (hρ : ρ ≠ 0) (hp : ∀ ℓ, 0 < pbar ℓ ∧ pbar ℓ < 1)
    (hV : 0 < geneticVariance β pbar) (Δ_sel : ℝ) (hΔ : 0 < Δ_sel) :
    ∃ γ : ℝ, 0 < γ ∧
      ∫ ω, stratifiedQX F β pbar γ (fun ℓ => C ℓ ω) (fun ℓ m => P ℓ m ω) ∂μ =
        ((M - 1 : ℕ) : ℝ) + Δ_sel := by
  set c := stratificationInflationCoeff F β pbar k0 ρ varW
  have hc : 0 < c := stratificationInflationCoeff_pos F β pbar k0 ρ varW hL hρ hp hS.varW_nonneg hV
  refine ⟨Real.sqrt (Δ_sel / c), Real.sqrt_pos.mpr (div_pos hΔ hc), ?_⟩
  rw [bergCoopQX_stratification_inflation_eq F β pbar (Real.sqrt (Δ_sel / c)) P C k0 ρ varW hS hV]
  rw [Real.sq_sqrt (le_of_lt (div_pos hΔ hc)), div_mul_cancel₀ _ hc.ne']

theorem qx_directional_selection_matched_by_stratification {L M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (F : CoalescentSpectralCov M)
    (β δ pbar : Fin L → ℝ) (u : Fin M → ℝ) (P : Fin L → Fin M → Ω → ℝ) (C : Fin L → Ω → ℝ)
    (k0 : Fin (M - 1)) (ρ : ℝ) (varW : Fin L → Fin (M - 1) → ℝ)
    (hS : StratifiedGwasMoments μ F pbar P C k0 ρ varW)
    (hL : 0 < L) (hρ : ρ ≠ 0) (hp : ∀ ℓ, 0 < pbar ℓ ∧ pbar ℓ < 1)
    (hV : 0 < geneticVariance β pbar) (hβδ : ∑ ℓ : Fin L, β ℓ * δ ℓ ≠ 0)
    (hu : ∃ k : Fin (M - 1), F.proj k u ≠ 0) :
    ∃ γ : ℝ, 0 < γ ∧
      ∫ ω, stratifiedQX F β pbar γ (fun ℓ => C ℓ ω) (fun ℓ m => P ℓ m ω) ∂μ =
        ∫ ω, bergCoopQX F β pbar (fun ℓ m => δ ℓ * u m + P ℓ m ω) ∂μ := by
  have hΔ : 0 < directionalSelectionExcess F β δ pbar u :=
    directionalSelectionExcess_pos F β δ pbar u hV hβδ hu
  rcases qx_stratification_nonidentifiable F β pbar P C k0 ρ varW hS hL hρ hp hV
      (directionalSelectionExcess F β δ pbar u) hΔ with ⟨γ, hγ, heq⟩
  refine ⟨γ, hγ, ?_⟩
  rw [heq, bergCoopQX_directional_selection_eq F β δ pbar u P hS.neutral hV]

end StratificationCollapse

open Rhone.Statistics.ObservationChannel
open Rhone.Statistics.DependenceBudget
open Rhone.Statistics.DependentPairedTest
open Rhone.Statistics.EValues
open Rhone.Statistics.ARG.SelectionLocalization

section WithinSiblingAndOrthogonalCancellation

noncomputable def sibOlsBeta {N : ℕ} (dG yA yB : Fin N → ℝ) : ℝ :=
  (∑ i : Fin N, dG i * (yA i - yB i)) / (∑ i : Fin N, (dG i) ^ 2)

theorem sibOlsBeta_cancels_stratification {N : ℕ} (dG yA yB E : Fin N → ℝ) (γ : ℝ) :
    sibOlsBeta dG (fun i => yA i + γ * E i) (fun i => yB i + γ * E i) =
      sibOlsBeta dG yA yB := by
  unfold sibOlsBeta
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

noncomputable def sibGenealogyContrast {L N : ℕ} (dG yA yB : Fin L → Fin N → ℝ)
    (T : Fin L → ℝ) : ℝ :=
  ∑ ℓ : Fin L, sibOlsBeta (dG ℓ) (yA ℓ) (yB ℓ) * T ℓ

theorem sibGenealogyContrast_stratification_invariant {L N : ℕ}
    (dG yA yB E : Fin L → Fin N → ℝ) (T : Fin L → ℝ) (γ : ℝ) :
    sibGenealogyContrast dG (fun ℓ i => yA ℓ i + γ * E ℓ i) (fun ℓ i => yB ℓ i + γ * E ℓ i) T =
      sibGenealogyContrast dG yA yB T := by
  unfold sibGenealogyContrast
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [sibOlsBeta_cancels_stratification]

theorem sibGenealogyContrast_cancels_stratification {L N : ℕ}
    (dG yA yB E : Fin L → Fin N → ℝ) (T : Fin L → ℝ) (γ : ℝ) :
    sibGenealogyContrast dG (fun ℓ i => yA ℓ i + γ * E ℓ i) (fun ℓ i => yB ℓ i + γ * E ℓ i) T -
      sibGenealogyContrast dG yA yB T = 0 := by
  rw [sibGenealogyContrast_stratification_invariant, sub_self]

noncomputable def orthProjPerp {L : ℕ} (c β : Fin L → ℝ) (ℓ : Fin L) : ℝ :=
  β ℓ - ((∑ j : Fin L, β j * c j) / (∑ j : Fin L, (c j) ^ 2)) * c ℓ

theorem orthProjPerp_inner_eq_zero {L : ℕ} {c : Fin L → ℝ}
    (hc : ∑ j : Fin L, (c j) ^ 2 ≠ 0) (β : Fin L → ℝ) :
    ∑ ℓ : Fin L, orthProjPerp c β ℓ * c ℓ = 0 := by
  unfold orthProjPerp
  have hrew : ∀ ℓ : Fin L,
      (β ℓ - ((∑ j : Fin L, β j * c j) / (∑ j : Fin L, (c j) ^ 2)) * c ℓ) * c ℓ =
        β ℓ * c ℓ -
          ((∑ j : Fin L, β j * c j) / (∑ j : Fin L, (c j) ^ 2)) * (c ℓ) ^ 2 := by
    intro ℓ
    ring
  simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [div_mul_cancel₀ _ hc, sub_self]

theorem orthProjPerp_cancels_stratification {L : ℕ} {c : Fin L → ℝ}
    (hc : ∑ j : Fin L, (c j) ^ 2 ≠ 0) (β : Fin L → ℝ) (γ : ℝ) :
    orthProjPerp c (fun ℓ => β ℓ + γ * c ℓ) = orthProjPerp c β := by
  funext ℓ
  unfold orthProjPerp
  have hsum : ∑ j : Fin L, (β j + γ * c j) * c j =
      (∑ j : Fin L, β j * c j) + γ * ∑ j : Fin L, (c j) ^ 2 := by
    have hpt : ∀ j : Fin L, (β j + γ * c j) * c j = β j * c j + γ * (c j) ^ 2 := by
      intro j
      ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsum, add_div, mul_div_cancel_right₀ γ hc]
  ring

noncomputable def orthGenealogyContrast {L : ℕ} (c β T : Fin L → ℝ) : ℝ :=
  ∑ ℓ : Fin L, orthProjPerp c β ℓ * T ℓ

theorem orthGenealogyContrast_cancels_stratification {L : ℕ} {c : Fin L → ℝ}
    (hc : ∑ j : Fin L, (c j) ^ 2 ≠ 0) (β T : Fin L → ℝ) (γ : ℝ) :
    orthGenealogyContrast c (fun ℓ => β ℓ + γ * c ℓ) T -
      orthGenealogyContrast c β T = 0 := by
  unfold orthGenealogyContrast
  rw [orthProjPerp_cancels_stratification hc, sub_self]

theorem sibGenealogyContrast_neutral_expectation_zero {L N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (dG yA yB E : Fin L → Fin N → ℝ) (T : Fin L → Ω → ℝ) (γ : ℝ)
    (hint : ∀ ℓ, Integrable (T ℓ) μ) (hzero : ∀ ℓ, ∫ ω, T ℓ ω ∂μ = 0) :
    ∫ ω, sibGenealogyContrast dG (fun ℓ i => yA ℓ i + γ * E ℓ i)
      (fun ℓ i => yB ℓ i + γ * E ℓ i) (fun ℓ => T ℓ ω) ∂μ = 0 := by
  simp_rw [sibGenealogyContrast_stratification_invariant]
  unfold sibGenealogyContrast
  rw [MeasureTheory.integral_finsetSum _ (fun ℓ _ => (hint ℓ).const_mul _)]
  refine Finset.sum_eq_zero fun ℓ _ => ?_
  rw [MeasureTheory.integral_const_mul, hzero ℓ, mul_zero]

end WithinSiblingAndOrthogonalCancellation

section PolygenicGenealogyBettingEProcess

noncomputable def polygenicGenealogyLaw (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : Law Bool where
  mass b := if b then p else 1 - p
  nonneg b := by
    cases b <;> dsimp <;> linarith
  total := by
    simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
    ring

def polygenicGenealogyScore (p0 : ℝ) (b : Bool) : ℝ :=
  (if b then 1 else 0) - p0

theorem abs_polygenicGenealogyScore_le_one {p0 : ℝ} (hp0 : 0 ≤ p0) (hp1 : p0 ≤ 1) (b : Bool) :
    |polygenicGenealogyScore p0 b| ≤ 1 := by
  cases b <;>
    simp only [polygenicGenealogyScore, ite_true, Bool.false_eq_true, ite_false] <;>
    rw [abs_le] <;> constructor <;> linarith

theorem rejection_polygenicGenealogyScore (Q : Law Bool) (p0 : ℝ) :
    rejection Q (polygenicGenealogyScore p0) = Q.mass true - p0 := by
  unfold rejection polygenicGenealogyScore
  have htot : Q.mass true + Q.mass false = 1 := by
    simpa [Fintype.sum_bool] using Q.total
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
  calc
    Q.mass true * (1 - p0) + Q.mass false * (0 - p0)
      = Q.mass true - (Q.mass true + Q.mass false) * p0 := by ring
    _ = Q.mass true - p0 := by rw [htot, one_mul]

theorem polygenicGenealogyLaw_mass_true {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (polygenicGenealogyLaw p hp0 hp1).mass true = p := rfl

noncomputable def polygenicGenealogyBettingProcess (p0 lam : ℝ) : ℕ → (ℕ → Bool) → ℝ :=
  bettingProcess (polygenicGenealogyScore p0) lam

noncomputable def polygenicGenealogyBettingTestSupermartingale (Q : Law Bool) {p0 lam : ℝ}
    (hp0 : 0 ≤ p0) (hp1 : p0 ≤ 1) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hnull : Q.mass true ≤ p0) :
    TestSupermartingale (coordFiltration Bool) (iidStreamMeasure Q) :=
  bettingProcess_testSupermartingale Q (polygenicGenealogyScore p0) lam
    (fun b => one_add_mul_nonneg_of_abs_le_one (abs_le.mpr ⟨by linarith, hlam1⟩)
      (abs_polygenicGenealogyScore_le_one hp0 hp1 b))
    (by
      rw [rejection_polygenicGenealogyScore]
      exact mul_nonpos_of_nonneg_of_nonpos hlam0 (by linarith))

noncomputable def polygenicGenealogyBettingFiniteEValue (Q : Law Bool) {p0 lam : ℝ}
    (hp0 : 0 ≤ p0) (hp1 : p0 ≤ 1) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hnull : Q.mass true ≤ p0) (L : ℕ) :
    FiniteEValue (iid Q L) :=
  bettingProcess_finiteEValue Q (polygenicGenealogyScore p0) lam L
    (fun b => one_add_mul_nonneg_of_abs_le_one (abs_le.mpr ⟨by linarith, hlam1⟩)
      (abs_polygenicGenealogyScore_le_one hp0 hp1 b))
    (by
      rw [rejection_polygenicGenealogyScore]
      exact mul_nonpos_of_nonneg_of_nonpos hlam0 (by linarith))

theorem polygenicGenealogyBetting_composite_null_valid (Q : Law Bool) {p0 lam : ℝ}
    (hp0 : 0 ≤ p0) (hp1 : p0 ≤ 1) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hnull : Q.mass true ≤ p0) :
    (∀ {α : ℝ}, 0 < α →
      (iidStreamMeasure Q).real
        {ω | ∃ t : ℕ, 1 / α ≤ polygenicGenealogyBettingProcess p0 lam t ω} ≤ α) ∧
    (∀ (τ : (ℕ → Bool) → ℕ) {α : ℝ}, 0 < α →
      (iidStreamMeasure Q).real
        {ω | 1 / α ≤ polygenicGenealogyBettingProcess p0 lam (τ ω) ω} ≤ α) ∧
    (∀ L : ℕ,
      rejection (iid Q L) (bettingFiniteVal (polygenicGenealogyScore p0) lam L) ≤ 1) := by
  let M := polygenicGenealogyBettingTestSupermartingale Q hp0 hp1 hlam0 hlam1 hnull
  refine ⟨fun {_α} hα => supermartingale_anytime_ville M hα,
    fun τ {_α} hα => supermartingale_anytime_ville_stopped M τ hα, fun L => ?_⟩
  exact (polygenicGenealogyBettingFiniteEValue Q hp0 hp1 hlam0 hlam1 hnull L).expect_le_one

theorem polygenicGenealogyBetting_neutral_genealogy_valid {kD kA : ℕ}
    (hkD : 2 ≤ kD) (hkA : 2 ≤ kA) {x0 lam : ℝ} (hx0 : 0 < x0) (hx1 : x0 < 1)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) {η : ℝ → ℝ} (hη_cont : Continuous η)
    (hη_pos : ∀ t, 0 ≤ t → 0 < η t)
    (hη_div : Tendsto (fun t => ∫ u in (0 : ℝ)..t, η u) atTop atTop) :
    let p0 := neutralDerivedFirstProb kD kA x0
    let pη := derivedFirstProb kD kA x0 0 η
    have hIoo := neutralDerivedFirstProb_mem_Ioo hkD hkA hx0 hx1
    have heq := clade_comp_prob_demography_free hkD hkA hx0 hx1 hη_cont hη_pos hη_div
    let Q := polygenicGenealogyLaw pη
      (le_trans hIoo.1.le (le_of_eq heq.symm)) (le_trans (le_of_eq heq) hIoo.2.le)
    (∀ {α : ℝ}, 0 < α →
      (iidStreamMeasure Q).real
        {ω | ∃ t : ℕ, 1 / α ≤ polygenicGenealogyBettingProcess p0 lam t ω} ≤ α) ∧
    (∀ (τ : (ℕ → Bool) → ℕ) {α : ℝ}, 0 < α →
      (iidStreamMeasure Q).real
        {ω | 1 / α ≤ polygenicGenealogyBettingProcess p0 lam (τ ω) ω} ≤ α) ∧
    (∀ L : ℕ,
      rejection (iid Q L) (bettingFiniteVal (polygenicGenealogyScore p0) lam L) ≤ 1) := by
  intro p0 pη hIoo heq Q
  exact polygenicGenealogyBetting_composite_null_valid Q hIoo.1.le hIoo.2.le hlam0 hlam1
    (le_of_eq heq)

theorem polygenicGenealogyBetting_pos_log_growth (Q : Law Bool) {p0 : ℝ}
    (hp0 : 0 ≤ p0) (hp1 : p0 ≤ 1) (halt : p0 < Q.mass true) :
    let μ := rejection Q (polygenicGenealogyScore p0)
    let lam := μ / 2
    0 < μ ∧ 0 < lam ∧ lam ≤ 1 ∧
    (∀ b, 0 < 1 + lam * polygenicGenealogyScore p0 b) ∧
    0 < μ ^ 2 / 4 ∧
    μ ^ 2 / 4 ≤ rejection Q (fun b => Real.log (1 + lam * polygenicGenealogyScore p0 b)) ∧
    ∀ L : ℕ, (L : ℝ) * (μ ^ 2 / 4) ≤
      rejection (iid Q L)
        (fun ω => Real.log (bettingFiniteVal (polygenicGenealogyScore p0) lam L ω)) := by
  intro μ lam
  have hμ_pos : 0 < μ := by
    dsimp only [μ]
    rw [rejection_polygenicGenealogyScore]
    linarith
  have hZ : ∀ b, |polygenicGenealogyScore p0 b| ≤ 1 :=
    abs_polygenicGenealogyScore_le_one hp0 hp1
  have hkelly := bettingProcess_kelly_log_growth Q hZ hμ_pos.ne'
  have hμ_le : μ ≤ 1 := (abs_le.mp (abs_rejection_le_one Q hZ)).2
  have hlam_pos : 0 < lam := by dsimp only [lam]; linarith
  have hlam_le : lam ≤ 1 := by dsimp only [lam]; linarith
  exact ⟨hμ_pos, hlam_pos, hlam_le, fun b => (hkelly.1 b).2,
    hkelly.2.1, hkelly.2.2.1, hkelly.2.2.2⟩

theorem polygenicGenealogyBetting_pos_log_growth_arg_selection {kD kA : ℕ}
    (hkD : 2 ≤ kD) (hkA : 2 ≤ kA) {x0 s ηmin : ℝ} (hx0 : 0 < x0) (hx1 : x0 < 1)
    (hs : 0 < s) {η : ℝ → ℝ} (hη_cont : Continuous η) (hηmin : 0 < ηmin)
    (hη_ge : ∀ t, 0 ≤ t → ηmin ≤ η t) :
    let p0 := neutralDerivedFirstProb kD kA x0
    let pSel := derivedFirstProb kD kA x0 s η
    have hIoo := neutralDerivedFirstProb_mem_Ioo hkD hkA hx0 hx1
    have hsel := selected_clade_comp_prob_gt_neutral hkD hkA hx0 hx1 hs hη_cont hηmin hη_ge
    let Q := polygenicGenealogyLaw pSel (lt_trans hIoo.1 hsel.1).le hsel.2
    let μ := rejection Q (polygenicGenealogyScore p0)
    let lam := μ / 2
    0 < μ ∧ 0 < lam ∧ lam ≤ 1 ∧
    (∀ b, 0 < 1 + lam * polygenicGenealogyScore p0 b) ∧
    0 < μ ^ 2 / 4 ∧
    μ ^ 2 / 4 ≤ rejection Q (fun b => Real.log (1 + lam * polygenicGenealogyScore p0 b)) ∧
    ∀ L : ℕ, (L : ℝ) * (μ ^ 2 / 4) ≤
      rejection (iid Q L)
        (fun ω => Real.log (bettingFiniteVal (polygenicGenealogyScore p0) lam L ω)) := by
  intro p0 pSel hIoo hsel Q
  exact polygenicGenealogyBetting_pos_log_growth Q hIoo.1.le hIoo.2.le
    (by rw [polygenicGenealogyLaw_mass_true]; exact hsel.1)

end PolygenicGenealogyBettingEProcess

section PolygenicBallConfidenceSetAndWitness

def polygenicGenealogyScoreRat (p0 : ℚ) (b : Bool) : ℚ :=
  (if b then 1 else 0) - p0

def evalPolygenicGenealogyBettingRat (p0 lam : ℚ) (obs : List Bool) : RatInterval :=
  evalBettingWealthRat
    (obs.map fun b => (lam, RatInterval.point (polygenicGenealogyScoreRat p0 b)))

theorem polygenicGenealogyScoreRat_cast (p0 : ℚ) (b : Bool) :
    (polygenicGenealogyScoreRat p0 b : ℝ) = polygenicGenealogyScore (p0 : ℝ) b := by
  cases b <;> simp [polygenicGenealogyScoreRat, polygenicGenealogyScore]

theorem evalPolygenicGenealogyBettingRat_ofFn_mem {L : ℕ} (p0 lam : ℚ) (obs : Fin L → Bool) :
    (evalPolygenicGenealogyBettingRat p0 lam (List.ofFn obs)).containsReal
      (bettingFiniteVal (polygenicGenealogyScore (p0 : ℝ)) (lam : ℝ) L obs) := by
  unfold evalPolygenicGenealogyBettingRat bettingFiniteVal
  rw [List.map_ofFn]
  simpa [Function.comp_def, polygenicGenealogyScoreRat_cast] using
    evalBettingWealthRat_ofFn_mem
      (fun t => (lam, RatInterval.point (polygenicGenealogyScoreRat p0 (obs t))))
      (fun t => (polygenicGenealogyScoreRat p0 (obs t) : ℝ))
      (fun t => RatInterval.point_mem (polygenicGenealogyScoreRat p0 (obs t)))

theorem polygenicGenealogyBetting_computable_ball_confidence_set_sound {L : ℕ}
    (P : Law (Fin L → Bool)) (Q : Law Bool)
    {p0 lam α δ : ℚ} (hp0 : 0 ≤ p0) (hp1 : p0 ≤ 1)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hα : 0 ≤ α)
    (hnull : Q.mass true ≤ (p0 : ℝ))
    (hTV : totalVariation P (iid Q L) ≤ (δ : ℝ)) :
    1 - (α : ℝ) ≤ probability P (fun obs =>
      decideConfidenceSetMembershipRat α δ
        (evalPolygenicGenealogyBettingRat p0 lam (List.ofFn obs)) = true) ∧
    probability P (fun obs =>
      decideConfidenceSetRejectionRat α δ
        (evalPolygenicGenealogyBettingRat p0 lam (List.ofFn obs)) = true) ≤
      (α : ℝ) := by
  let E : Unit → (Fin L → Bool) → ℝ :=
    fun _ => bettingFiniteVal (polygenicGenealogyScore (p0 : ℝ)) (lam : ℝ) L
  let B : Unit → (Fin L → Bool) → RatInterval :=
    fun _ obs => evalPolygenicGenealogyBettingRat p0 lam (List.ofFn obs)
  let hev := polygenicGenealogyBettingFiniteEValue Q
    (Rat.cast_nonneg.mpr hp0) (by exact_mod_cast hp1)
    (Rat.cast_nonneg.mpr hlam0) (by exact_mod_cast hlam1) hnull L
  exact computable_ball_confidence_set_sound E B P (iid Q L) (θ := ())
    (fun obs => evalPolygenicGenealogyBettingRat_ofFn_mem p0 lam obs)
    hev.nonneg hev.expect_le_one hα hTV

theorem witness_polygenic_genealogy_rejects_neutral :
    decideConfidenceSetRejectionRat (1 / 20) (1 / 100)
      (evalPolygenicGenealogyBettingRat (1 / 2) (3 / 4)
        [true, true, true, true, false, true, true, true, true, true, false, true, true, true,
          true, true]) = true := by
  decide +kernel

end PolygenicBallConfidenceSetAndWitness

end Rhone.Statistics.QuantitativeGenetics.PolygenicSelection
