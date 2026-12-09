/-
Provenance:
  source: https://github.com/SauersML/Descent
  commit: 28bbf4915b40b80e84ec9354e0bf450b0e4c7120
  path: Descent/Coalescent/MohleLemma.lean
  license: Apache-2.0
  authors: Sauers
  bib: sauers2026_descent
  declarations: Rhone.Coalescent.averaging_core_bound <- Descent.Coalescent.mohle_limit,
    Rhone.Coalescent.mohle_projection_limit_general <- Descent.Coalescent.mohle_limit
  changes: Statement generalized to a scale c N, a varying B N, a limit E of the powers of A,
    and an exponent n N; the one-step recursion Y (n+1) - Y n * D of the source proof is reused
    with E in place of A, and the block reduction replaced by a direct bound on E * P ^ n * (1 - E)
    and (1 - E) * P ^ n; proof rewritten.
-/
/-
Released under Apache 2.0 license as described in the file LICENSE.
Source: sauers2026_descent, LICENSE.
-/
module

public import Rhone.Coalescent.MohleSagitov.ProjectionPerturbation
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Tactic

/-! # Averaging lemma for perturbed operator powers -/

@[expose] public section

namespace Rhone

namespace Coalescent

open NormedSpace Filter Topology

set_option linter.unusedSectionVars false

variable {𝔸 : Type*} [NormedRing 𝔸] [NormOneClass 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

theorem norm_pow_le_one_of_norm_le_one {A : 𝔸} (hA : ‖A‖ ≤ 1) (m : ℕ) : ‖A ^ m‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos m with h | h
  · simp [h]
  · exact le_trans (norm_pow_le' A h) (pow_le_one₀ (norm_nonneg _) hA)

theorem pow_limit_mul_left {A E : 𝔸} (h : Tendsto (fun m : ℕ ↦ A ^ m) atTop (𝓝 E)) :
    A * E = E := by
  have h1 : Tendsto (fun m : ℕ ↦ A * A ^ m) atTop (𝓝 (A * E)) := tendsto_const_nhds.mul h
  have h2 : Tendsto (fun m : ℕ ↦ A * A ^ m) atTop (𝓝 E) := by
    have := h.comp (tendsto_add_atTop_nat 1)
    refine this.congr fun m ↦ ?_
    simp [pow_succ']
  exact tendsto_nhds_unique h1 h2

theorem pow_limit_mul_right {A E : 𝔸} (h : Tendsto (fun m : ℕ ↦ A ^ m) atTop (𝓝 E)) :
    E * A = E := by
  have h1 : Tendsto (fun m : ℕ ↦ A ^ m * A) atTop (𝓝 (E * A)) := h.mul tendsto_const_nhds
  have h2 : Tendsto (fun m : ℕ ↦ A ^ m * A) atTop (𝓝 E) := by
    have := h.comp (tendsto_add_atTop_nat 1)
    refine this.congr fun m ↦ ?_
    simp [pow_succ]
  exact tendsto_nhds_unique h1 h2

theorem pow_limit_idem {A E : 𝔸} (h : Tendsto (fun m : ℕ ↦ A ^ m) atTop (𝓝 E)) :
    E * E = E := by
  have hpow : ∀ m : ℕ, E * A ^ m = E := by
    intro m
    induction m with
    | zero => simp
    | succ p ih => rw [pow_succ, ← mul_assoc, ih, pow_limit_mul_right h]
  have h1 : Tendsto (fun m : ℕ ↦ E * A ^ m) atTop (𝓝 (E * E)) := tendsto_const_nhds.mul h
  have h2 : Tendsto (fun m : ℕ ↦ E * A ^ m) atTop (𝓝 E) := by
    simpa only [hpow] using (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ E) atTop (𝓝 E))
  exact tendsto_nhds_unique h1 h2

theorem pow_limit_norm_le {A E : 𝔸} (hA : ‖A‖ ≤ 1)
    (h : Tendsto (fun m : ℕ ↦ A ^ m) atTop (𝓝 E)) : ‖E‖ ≤ 1 :=
  le_of_tendsto h.norm (Eventually.of_forall (norm_pow_le_one_of_norm_le_one hA))

theorem idem_mul_pow_eq {A E : 𝔸} (hEA : E * A = E) (m : ℕ) : E * A ^ m = E := by
  induction m with
  | zero => simp
  | succ p ih => rw [pow_succ, ← mul_assoc, ih, hEA]

theorem pow_mul_idem_eq {A E : 𝔸} (hAE : A * E = E) (m : ℕ) : A ^ m * E = E := by
  induction m with
  | zero => simp
  | succ p ih => rw [pow_succ', mul_assoc, ih, hAE]

theorem norm_proj_pow_mul_one_sub_le {A P E : 𝔸} {δ : ℝ} (hE : E * E = E) (hAE : A * E = E)
    (hEA : E * A = E) (hEn : ‖E‖ ≤ 1) (hP : ‖P‖ ≤ 1) (hδ : ‖P - A‖ ≤ δ) (n : ℕ) :
    ‖E * P ^ n * (1 - E)‖ ≤ δ * ∑ k ∈ Finset.range n, ‖A ^ k - E‖ := by
  have hsum := sub_mul_pow_eq_sum (fun j : ℕ ↦ P ^ j) A (1 : 𝔸) (by simp) n
  have hkey : E * P ^ n * (1 - E)
      = ∑ j ∈ Finset.range n, E * P ^ j * (P - A) * (A ^ (n - 1 - j) - E) := by
    have e1 : E * P ^ n * (1 - E) = E * (P ^ n - 1 * A ^ n) * (1 - E) := by
      have : E * (P ^ n - 1 * A ^ n) * (1 - E)
          = E * P ^ n * (1 - E) - (E * A ^ n) * (1 - E) := by noncomm_ring
      rw [this, idem_mul_pow_eq hEA n]
      have : E * (1 - E) = 0 := by rw [mul_sub, mul_one, hE, sub_self]
      rw [this, sub_zero]
    rw [e1, hsum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hA1 : A ^ (n - 1 - j) * (1 - E) = A ^ (n - 1 - j) - E := by
      rw [mul_sub, mul_one, pow_mul_idem_eq hAE]
    rw [← hA1]
    rw [pow_succ]
    noncomm_ring
  rw [hkey]
  refine le_trans (norm_sum_le _ _) ?_
  have hterm : ∀ j ∈ Finset.range n,
      ‖E * P ^ j * (P - A) * (A ^ (n - 1 - j) - E)‖ ≤ δ * ‖A ^ (n - 1 - j) - E‖ := by
    intro j _
    have h1 : ‖E * P ^ j‖ ≤ 1 :=
      le_trans (projection_norm_mul_le hEn (norm_pow_le_one_of_norm_le_one hP j)) (by norm_num)
    have h2 : ‖E * P ^ j * (P - A)‖ ≤ 1 * δ := projection_norm_mul_le h1 hδ
    rw [one_mul] at h2
    exact le_trans (norm_mul_le _ _) (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
  refine le_trans (Finset.sum_le_sum hterm) ?_
  rw [← Finset.mul_sum, Finset.sum_range_reflect (fun k ↦ ‖A ^ k - E‖) n]

theorem norm_one_sub_proj_mul_pow_le {A P E : 𝔸} {δ : ℝ}
    (hEA : E * A = E) (hP : ‖P‖ ≤ 1) (hδ : ‖P - A‖ ≤ δ) (n : ℕ) :
    ‖(1 - E) * P ^ n‖ ≤ ‖A ^ n - E‖ + δ * ∑ k ∈ Finset.range n, ‖A ^ k - E‖ := by
  have hsum := sub_mul_pow_eq_sum (fun j : ℕ ↦ A ^ j) P (1 : 𝔸) (by simp) n
  have hA1 : ∀ j : ℕ, (1 - E) * A ^ j = A ^ j - E := by
    intro j
    rw [sub_mul, one_mul, idem_mul_pow_eq hEA j]
  have hkey : (1 - E) * P ^ n
      = (A ^ n - E) + ∑ j ∈ Finset.range n, (A ^ j - E) * (P - A) * P ^ (n - 1 - j) := by
    have e1 : (1 - E) * P ^ n = (1 - E) * A ^ n - (1 - E) * (A ^ n - 1 * P ^ n) := by
      noncomm_ring
    rw [e1, hsum, Finset.mul_sum, hA1 n, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_assoc, ← hA1 j, pow_succ]
    noncomm_ring
  rw [hkey]
  refine le_trans (norm_add_le _ _) ?_
  refine add_le_add le_rfl (le_trans (norm_sum_le _ _) ?_)
  have hterm : ∀ j ∈ Finset.range n,
      ‖(A ^ j - E) * (P - A) * P ^ (n - 1 - j)‖ ≤ ‖A ^ j - E‖ * δ := by
    intro j _
    have h1 : ‖(A ^ j - E) * (P - A)‖ ≤ ‖A ^ j - E‖ * δ :=
      le_trans (norm_mul_le _ _) (mul_le_mul_of_nonneg_left hδ (norm_nonneg _))
    have h2 := norm_mul_le ((A ^ j - E) * (P - A)) (P ^ (n - 1 - j))
    have h3 := norm_pow_le_one_of_norm_le_one hP (n - 1 - j)
    have h4 : 0 ≤ ‖(A ^ j - E) * (P - A)‖ := norm_nonneg _
    nlinarith
  refine le_trans (Finset.sum_le_sum hterm) ?_
  rw [← Finset.sum_mul, mul_comm]

theorem norm_pow_sub_sandwich_proj_le {A P E : 𝔸} {δ : ℝ} (hE : E * E = E) (hAE : A * E = E)
    (hEA : E * A = E) (hEn : ‖E‖ ≤ 1) (hP : ‖P‖ ≤ 1) (hδ : ‖P - A‖ ≤ δ) (n : ℕ) :
    ‖P ^ n - E * P ^ n * E‖ ≤ ‖A ^ n - E‖ + 2 * (δ * ∑ k ∈ Finset.range n, ‖A ^ k - E‖) := by
  have h1 := norm_one_sub_proj_mul_pow_le hEA hP hδ n
  have h2 := norm_proj_pow_mul_one_sub_le hE hAE hEA hEn hP hδ n
  have hsplit : P ^ n - E * P ^ n * E = (1 - E) * P ^ n + E * P ^ n * (1 - E) := by
    noncomm_ring
  rw [hsplit]
  refine le_trans (norm_add_le _ _) ?_
  linarith

theorem proj_step_identity {A P E K R X : 𝔸} (hE : E * E = E) (hAE : A * E = E)
    (hP : P = A + K + R) (Q : 𝔸) :
    E * (Q * P) * E - (E * Q * E) * (E * X)
      = (E * Q * (1 - E)) * K * E + E * Q * R * E - (E * Q * E) * (X - 1 - E * K * E) := by
  subst hP
  have h1 : E * (Q * (A + K + R)) * E = E * Q * E + E * Q * K * E + E * Q * R * E := by
    have : E * (Q * (A + K + R)) * E = E * Q * (A * E) + E * Q * K * E + E * Q * R * E := by
      noncomm_ring
    rw [this, hAE]
  have h2 : E * Q * K * E = (E * Q * (1 - E)) * K * E + (E * Q * E) * (E * K * E) := by
    have : (E * Q * (1 - E)) * K * E + (E * Q * E) * (E * K * E)
        = E * Q * K * E - E * Q * E * K * E + E * Q * (E * E) * K * E := by noncomm_ring
    rw [this, hE]
    abel
  have h3 : (E * Q * E) * (E * X) = (E * Q * E) * X := by
    have : (E * Q * E) * (E * X) = E * Q * (E * E) * X := by noncomm_ring
    rw [this, hE]
  rw [h1, h3]
  nth_rewrite 1 [h2]
  noncomm_ring

set_option maxHeartbeats 800000 in
/--Source: sauers2026_descent.
-/
theorem averaging_core_bound {A B E G P : 𝔸} {c ρ δ τ : ℝ} (hAn : ‖A‖ ≤ 1)
    (hconv : Tendsto (fun m : ℕ ↦ A ^ m) atTop (𝓝 E)) (hP : ‖P‖ ≤ 1) (hc : 0 ≤ c)
    (hδ0 : 0 ≤ δ) (hδ : ‖P - A‖ ≤ δ) (hρ : ‖P - (A + c • B)‖ ≤ ρ)
    (hGB : E * B * E = G) (hG : c * ‖G‖ ≤ 1) {n : ℕ} (hn : (n : ℝ) * c ≤ τ) :
    ‖P ^ n - E * exp (((n : ℝ) * c) • G)‖
      ≤ ‖A ^ n - E‖ + 2 * (δ * ∑ k ∈ Finset.range n, ‖A ^ k - E‖)
        + n * ((c * ‖G‖) ^ 2 + c * ‖B‖ * (δ * ∑ k ∈ Finset.range n, ‖A ^ k - E‖) + ρ)
          * Real.exp (τ * ‖G‖) := by
  have hE : E * E = E := pow_limit_idem hconv
  have hAE : A * E = E := pow_limit_mul_left hconv
  have hEA : E * A = E := pow_limit_mul_right hconv
  have hEn : ‖E‖ ≤ 1 := pow_limit_norm_le hAn hconv
  set s : ℝ := ∑ k ∈ Finset.range n, ‖A ^ k - E‖ with hs
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hEG : E * G = G := by
    rw [← hGB, ← mul_assoc, ← mul_assoc, hE]
  have hGE : G * E = G := by
    rw [← hGB, mul_assoc, hE]
  have hG0 : 0 ≤ ‖G‖ := norm_nonneg _
  have hτ0 : 0 ≤ τ := le_trans (by positivity) hn
  have hcG : ‖c • G‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg hc]; exact hG
  have hcGn : ‖c • G‖ = c * ‖G‖ := by rw [norm_smul, Real.norm_of_nonneg hc]
  set D : 𝔸 := E * exp (c • G) with hD
  set Y : ℕ → 𝔸 := fun j ↦ E * P ^ j * E with hY
  have hY0 : Y 0 = E := by simp [hY, hE]
  have hpowP : ∀ i : ℕ, ‖P ^ i‖ ≤ 1 := norm_pow_le_one_of_norm_le_one hP
  have hYn : ∀ j : ℕ, ‖Y j‖ ≤ 1 := by
    intro j
    simp only [hY]
    have h1 : ‖E * P ^ j‖ ≤ 1 :=
      le_trans (projection_norm_mul_le hEn (hpowP j)) (by norm_num)
    exact le_trans (projection_norm_mul_le h1 hEn) (by norm_num)
  have hDpow : ∀ i : ℕ, i ≤ n → ‖D ^ i‖ ≤ Real.exp (τ * ‖G‖) := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h
      simp only [pow_zero, norm_one]
      exact Real.one_le_exp (by positivity)
    · obtain ⟨q, rfl⟩ : ∃ q, i = q + 1 := ⟨i - 1, by omega⟩
      rw [hD, idem_mul_exp_pow hE hEG hGE c q]
      refine le_trans (projection_norm_mul_le hEn (norm_exp_le_exp_norm _)) ?_
      rw [one_mul]
      refine Real.exp_le_exp.mpr ?_
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have hq : ((q + 1 : ℕ) : ℝ) * c ≤ τ :=
        le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hc) hn
      exact mul_le_mul_of_nonneg_right hq hG0
  set eps : ℝ := (c * ‖G‖) ^ 2 + c * ‖B‖ * (δ * s) + ρ with heps
  have hρ0 : 0 ≤ ρ := le_trans (norm_nonneg _) hρ
  have heps0 : 0 ≤ eps := by rw [heps]; positivity
  have hrec : ∀ k : ℕ, k < n → ‖Y (k + 1) - Y k * D‖ ≤ eps := by
    intro k hk
    set R : 𝔸 := P - (A + c • B) with hR
    have hPR : P = A + c • B + R := by rw [hR]; abel
    have hid := proj_step_identity (X := exp (c • G)) hE hAE hPR (P ^ k)
    have hEKE : E * (c • B) * E = c • G := by
      rw [← hGB, mul_smul_comm, smul_mul_assoc]
    rw [hEKE] at hid
    have hY1 : Y (k + 1) = E * (P ^ k * P) * E := by simp only [hY]; rw [pow_succ]
    have hYD : Y k * D = (E * P ^ k * E) * (E * exp (c • G)) := rfl
    rw [hY1, hYD, hid]
    have hZ : ‖E * P ^ k * (1 - E)‖ ≤ δ * s := by
      refine le_trans (norm_proj_pow_mul_one_sub_le hE hAE hEA hEn hP hδ k) ?_
      refine mul_le_mul_of_nonneg_left ?_ hδ0
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk.le)
        fun _ _ _ ↦ norm_nonneg _
    have b1 : ‖(E * P ^ k * (1 - E)) * (c • B) * E‖ ≤ c * ‖B‖ * (δ * s) := by
      have h1 : ‖(E * P ^ k * (1 - E)) * (c • B)‖ ≤ (δ * s) * (c * ‖B‖) := by
        refine le_trans (norm_mul_le _ _) (mul_le_mul hZ ?_ (norm_nonneg _) (by positivity))
        rw [norm_smul, Real.norm_of_nonneg hc]
      have h2 := projection_norm_mul_le h1 hEn
      rw [mul_one] at h2
      linarith
    have b2 : ‖E * P ^ k * R * E‖ ≤ ρ := by
      have h1 : ‖E * P ^ k‖ ≤ 1 :=
        le_trans (projection_norm_mul_le hEn (hpowP k)) (by norm_num)
      have h2 : ‖E * P ^ k * R‖ ≤ 1 * ρ := projection_norm_mul_le h1 hρ
      have h3 := projection_norm_mul_le h2 hEn
      linarith
    have b3 : ‖(E * P ^ k * E) * (exp (c • G) - 1 - c • G)‖ ≤ (c * ‖G‖) ^ 2 := by
      have h1 := norm_exp_sub_one_sub_self_le_sq hcG
      rw [hcGn] at h1
      have h2 := projection_norm_mul_le (hYn k) h1
      linarith
    have htri := norm_sub_le ((E * P ^ k * (1 - E)) * (c • B) * E + E * P ^ k * R * E)
      ((E * P ^ k * E) * (exp (c • G) - 1 - c • G))
    have htri2 := norm_add_le ((E * P ^ k * (1 - E)) * (c • B) * E) (E * P ^ k * R * E)
    rw [heps]
    linarith
  have hmain := norm_sub_mul_pow_le (Y := Y) (D := D) (A := E) (M := Real.exp (τ * ‖G‖))
    (eps := eps) hY0 n hDpow hrec heps0
  have hED : E * D ^ n = E * exp (((n : ℝ) * c) • G) := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      simp
    · obtain ⟨q, rfl⟩ : ∃ q, n = q + 1 := ⟨n - 1, by omega⟩
      rw [hD, idem_mul_exp_pow hE hEG hGE c q, ← mul_assoc, hE]
  rw [hED] at hmain
  have hsand := norm_pow_sub_sandwich_proj_le hE hAE hEA hEn hP hδ n
  have htri : ‖P ^ n - E * exp (((n : ℝ) * c) • G)‖
      ≤ ‖P ^ n - E * P ^ n * E‖ + ‖Y n - E * exp (((n : ℝ) * c) • G)‖ := by
    have h := norm_add_le (P ^ n - E * P ^ n * E) (Y n - E * exp (((n : ℝ) * c) • G))
    have e : P ^ n - E * P ^ n * E + (Y n - E * exp (((n : ℝ) * c) • G))
        = P ^ n - E * exp (((n : ℝ) * c) • G) := by simp only [hY]; abel
    rwa [e] at h
  linarith

theorem pow_succ_of_idem {A : 𝔸} (hA : A * A = A) (p : ℕ) : A ^ (p + 1) = A := by
  induction p with
  | zero => simp
  | succ q ih => rw [pow_succ, ih, hA]

theorem tendsto_pow_of_idem {A : 𝔸} (hA : A * A = A) :
    Tendsto (fun m : ℕ ↦ A ^ m) atTop (𝓝 A) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by omega⟩
  exact (pow_succ_of_idem hA p).symm

set_option maxHeartbeats 800000 in
/--Source: sauers2026_descent. -/
theorem mohle_projection_limit_general (A G : 𝔸) (hA : A * A = A) (hAn : ‖A‖ ≤ 1)
    (c : ℕ → ℝ) (hc0 : ∀ᶠ N in atTop, 0 < c N) (hc : Tendsto c atTop (𝓝 0))
    (B : ℕ → 𝔸) (β : ℝ) (hB : ∀ N, ‖B N‖ ≤ β) (hG : ∀ N, A * B N * A = G)
    (P : ℕ → 𝔸) (hP : ∀ N, ‖P N‖ ≤ 1)
    (r : ℕ → ℝ) (hr : ∀ᶠ N in atTop, ‖P N - (A + c N • B N)‖ ≤ r N)
    (hrc : Tendsto (fun N ↦ r N / c N) atTop (𝓝 0))
    (n : ℕ → ℕ) (hn1 : ∀ᶠ N in atTop, 1 ≤ n N) (t : ℝ)
    (hn : Tendsto (fun N ↦ (n N : ℝ) * c N) atTop (𝓝 t)) :
    Tendsto (fun N ↦ P N ^ n N) atTop (𝓝 (A * exp (t • G))) := by
  have hβ : 0 ≤ β := le_trans (norm_nonneg _) (hB 0)
  have hG0 : 0 ≤ ‖G‖ := norm_nonneg _
  have hr0 : ∀ᶠ N in atTop, 0 ≤ r N := by
    filter_upwards [hr] with N h using le_trans (norm_nonneg _) h
  have hrt : Tendsto r atTop (𝓝 0) := by
    have h := hrc.mul hc
    simp only [zero_mul] at h
    refine h.congr' ?_
    filter_upwards [hc0] with N hN
    field_simp
  set δ : ℕ → ℝ := fun N ↦ β * c N + r N with hδdef
  have hδt : Tendsto δ atTop (𝓝 0) := by
    have h := (hc.const_mul β).add hrt
    simpa using h
  set u : ℕ → ℝ := fun N ↦ (n N : ℝ) * c N *
      (c N * ‖G‖ ^ 2 + 2 * β * δ N + r N / c N) with hu
  have hut : Tendsto u atTop (𝓝 0) := by
    have h1 : Tendsto (fun N ↦ c N * ‖G‖ ^ 2 + 2 * β * δ N + r N / c N) atTop (𝓝 0) := by
      have := ((hc.mul_const (‖G‖ ^ 2)).add (hδt.const_mul (2 * β))).add hrc
      simpa using this
    have := hn.mul h1
    simpa using this
  have hτ : ∀ᶠ N in atTop, (n N : ℝ) * c N ≤ t + 1 :=
    hn.eventually (eventually_le_nhds (by linarith))
  have hcG : ∀ᶠ N in atTop, c N * ‖G‖ ≤ 1 := by
    have h := hc.mul_const ‖G‖
    simp only [zero_mul] at h
    exact h.eventually (eventually_le_nhds (by norm_num))
  have hbound : ∀ᶠ N in atTop, ‖P N ^ n N - A * exp (((n N : ℝ) * c N) • G)‖
      ≤ 4 * δ N + u N * Real.exp ((t + 1) * ‖G‖) := by
    filter_upwards [hr, hr0, hc0, hn1, hτ, hcG] with N hrN hr0N hc0N hn1N hτN hcGN
    have hδ : ‖P N - A‖ ≤ δ N := by
      have hsplit : P N - A = (P N - (A + c N • B N)) + c N • B N := by abel
      rw [hsplit]
      refine le_trans (norm_add_le _ _) ?_
      have h2 : ‖c N • B N‖ ≤ c N * β := by
        rw [norm_smul, Real.norm_of_nonneg hc0N.le]
        exact mul_le_mul_of_nonneg_left (hB N) hc0N.le
      simp only [hδdef]
      linarith
    have hδ0 : 0 ≤ δ N := by simp only [hδdef]; positivity
    have hcore := averaging_core_bound (A := A) (B := B N) (E := A) (G := G) (P := P N)
      (c := c N) (ρ := r N) (δ := δ N) (τ := t + 1) hAn (tendsto_pow_of_idem hA) (hP N)
      hc0N.le hδ0 hδ hrN (hG N) hcGN hτN
    have hs : ∑ k ∈ Finset.range (n N), ‖A ^ k - A‖ ≤ 2 := by
      obtain ⟨m, hm⟩ : ∃ m, n N = m + 1 := ⟨n N - 1, by omega⟩
      rw [hm, Finset.sum_range_succ']
      have : ∑ k ∈ Finset.range m, ‖A ^ (k + 1) - A‖ = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by rw [pow_succ_of_idem hA k, sub_self, norm_zero]
      rw [this, zero_add, pow_zero]
      calc ‖(1 : 𝔸) - A‖ ≤ ‖(1 : 𝔸)‖ + ‖A‖ := norm_sub_le _ _
        _ ≤ 2 := by rw [norm_one]; linarith
    have hAn0 : ‖A ^ n N - A‖ = 0 := by
      obtain ⟨m, hm⟩ : ∃ m, n N = m + 1 := ⟨n N - 1, by omega⟩
      rw [hm, pow_succ_of_idem hA m, sub_self, norm_zero]
    have hexpo : 0 ≤ Real.exp ((t + 1) * ‖G‖) := (Real.exp_pos _).le
    have hnn : (0 : ℝ) ≤ n N := Nat.cast_nonneg _
    have hB0 : 0 ≤ ‖B N‖ := norm_nonneg _
    have hstep1 : δ N * ∑ k ∈ Finset.range (n N), ‖A ^ k - A‖ ≤ δ N * 2 :=
      mul_le_mul_of_nonneg_left hs hδ0
    have hstep2 : (c N * ‖G‖) ^ 2 + c N * ‖B N‖ * (δ N * ∑ k ∈ Finset.range (n N), ‖A ^ k - A‖)
        + r N ≤ c N * c N * ‖G‖ ^ 2 + 2 * β * δ N * c N + r N := by
      have h1 : c N * ‖B N‖ * (δ N * ∑ k ∈ Finset.range (n N), ‖A ^ k - A‖)
          ≤ c N * β * (δ N * 2) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left (hB N) hc0N.le) hstep1
          (mul_nonneg hδ0 (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) (by positivity)
      nlinarith
    have hfin : (n N : ℝ) * ((c N * ‖G‖) ^ 2 + c N * ‖B N‖ *
        (δ N * ∑ k ∈ Finset.range (n N), ‖A ^ k - A‖) + r N) * Real.exp ((t + 1) * ‖G‖)
        ≤ u N * Real.exp ((t + 1) * ‖G‖) := by
      refine mul_le_mul_of_nonneg_right ?_ hexpo
      have h1 := mul_le_mul_of_nonneg_left hstep2 hnn
      refine le_trans h1 (le_of_eq ?_)
      simp only [hu]
      field_simp
    have hs2 : 2 * (δ N * ∑ k ∈ Finset.range (n N), ‖A ^ k - A‖) ≤ 4 * δ N := by
      linarith
    linarith
  have hlim : Tendsto (fun N ↦ A * exp (((n N : ℝ) * c N) • G)) atTop
      (𝓝 (A * exp (t • G))) := by
    have h1 : Tendsto (fun N ↦ ((n N : ℝ) * c N) • G) atTop (𝓝 (t • G)) :=
      hn.smul_const G
    let : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
    have h2 := (exp_continuous.tendsto (t • G)).comp h1
    exact tendsto_const_nhds.mul h2
  rw [tendsto_iff_norm_sub_tendsto_zero] at hlim ⊢
  have hzero : Tendsto (fun N ↦ 4 * δ N + u N * Real.exp ((t + 1) * ‖G‖)) atTop (𝓝 0) := by
    have := (hδt.const_mul 4).add (hut.mul_const (Real.exp ((t + 1) * ‖G‖)))
    simpa using this
  have hsq : Tendsto (fun N ↦ ‖P N ^ n N - A * exp (((n N : ℝ) * c N) • G)‖) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun N ↦ norm_nonneg _) hbound hzero
  have hsum := hsq.add hlim
  simp only [add_zero] at hsum
  refine squeeze_zero (fun N ↦ norm_nonneg _) (fun N ↦ ?_) hsum
  have := norm_add_le (P N ^ n N - A * exp (((n N : ℝ) * c N) • G))
    (A * exp (((n N : ℝ) * c N) • G) - A * exp (t • G))
  simpa using this

theorem sum_le_two_mul_min_add {e : ℕ → ℝ} {ε' : ℝ} {k0 : ℕ}
    (he2 : ∀ k, e k ≤ 2) (hk : ∀ k, k0 ≤ k → e k ≤ ε') (hε : 0 ≤ ε') (n : ℕ) :
    ∑ k ∈ Finset.range n, e k ≤ 2 * (min n k0 : ℕ) + n * ε' := by
  induction n with
  | zero => simp
  | succ p ih =>
    rw [Finset.sum_range_succ]
    by_cases h : p < k0
    · have h1 : min (p + 1) k0 = p + 1 := by omega
      have h2 : min p k0 = p := by omega
      rw [h2] at ih
      rw [h1]
      push_cast at ih ⊢
      linarith [he2 p]
    · have h1 : min (p + 1) k0 = k0 := by omega
      have h2 : min p k0 = k0 := by omega
      rw [h2] at ih
      rw [h1]
      push_cast at ih ⊢
      linarith [hk p (by omega)]

theorem eventually_sum_le_mul {e : ℕ → ℝ} (he2 : ∀ k, e k ≤ 2)
    (he : Tendsto e atTop (𝓝 0)) {ε T : ℝ} (hε : 0 < ε) (hT : 0 ≤ T) :
    ∀ᶠ N : ℕ in atTop, ∀ n : ℕ, (n : ℝ) ≤ T * N → ∑ k ∈ Finset.range n, e k ≤ ε * N := by
  set ε' : ℝ := ε / (2 * (T + 1)) with hε'
  have hε'0 : 0 < ε' := by positivity
  obtain ⟨k0, hk0⟩ := (eventually_atTop.mp (he.eventually (gt_mem_nhds hε'0)))
  have hk : ∀ k, k0 ≤ k → e k ≤ ε' := fun k hk ↦ (hk0 k hk).le
  filter_upwards [eventually_ge_atTop (⌈4 * k0 / ε⌉₊)] with N hN n hn
  have hNR : 4 * (k0 : ℝ) / ε ≤ N := le_trans (Nat.le_ceil _) (by exact_mod_cast hN)
  have h4 : 4 * (k0 : ℝ) ≤ ε * N := by
    rw [div_le_iff₀ hε] at hNR; linarith
  have hmin : ((min n k0 : ℕ) : ℝ) ≤ k0 := by exact_mod_cast Nat.min_le_right n k0
  have hs := sum_le_two_mul_min_add he2 hk hε'0.le n
  have hTε : T * ε' ≤ ε / 2 := by
    rw [hε', ← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  have hnε : (n : ℝ) * ε' ≤ ε / 2 * N := by
    calc (n : ℝ) * ε' ≤ T * N * ε' := mul_le_mul_of_nonneg_right hn hε'0.le
      _ = (T * ε') * N := by ring
      _ ≤ ε / 2 * N := mul_le_mul_of_nonneg_right hTε (Nat.cast_nonneg _)
  linarith

theorem nonneg_of_eventually_norm_le {x : ℕ → 𝔸} {C : ℝ}
    (h : ∀ᶠ N in atTop, ‖x N‖ ≤ C / (N : ℝ) ^ 2) : 0 ≤ C := by
  obtain ⟨N, hN, hN1⟩ := (h.and (eventually_ge_atTop 1)).exists
  have h0 : 0 ≤ C / (N : ℝ) ^ 2 := le_trans (norm_nonneg _) hN
  have hpos : (0 : ℝ) < (N : ℝ) ^ 2 := by
    have : (0 : ℝ) < N := by exact_mod_cast hN1
    positivity
  by_contra hneg
  linarith [div_neg_of_neg_of_pos (lt_of_not_ge hneg) hpos]

set_option maxHeartbeats 800000 in
theorem averaging_limit_uniformOn (A B E : 𝔸) (hAn : ‖A‖ ≤ 1)
    (hconv : Tendsto (fun m : ℕ ↦ A ^ m) atTop (𝓝 E)) (C : ℝ)
    (P : ℕ → 𝔸) (hP : ∀ N, ‖P N‖ ≤ 1)
    (hexp : ∀ᶠ N in atTop, ‖P N - (A + (1 / (N : ℝ)) • B)‖ ≤ C / (N : ℝ) ^ 2)
    {a T : ℝ} (ha : 0 < a) :
    TendstoUniformlyOn (fun (N : ℕ) (t : ℝ) ↦ P N ^ ⌊(N : ℝ) * t⌋₊)
      (fun t : ℝ ↦ E * exp (t • (E * B * E))) atTop (Set.Icc a T) := by
  have hC : 0 ≤ C := nonneg_of_eventually_norm_le hexp
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hEn : ‖E‖ ≤ 1 := pow_limit_norm_le hAn hconv
  set G : 𝔸 := E * B * E with hGdef
  set β : ℝ := ‖B‖ + C with hβ
  set τ : ℝ := max T 0 with hτ
  have hτ0 : 0 ≤ τ := le_max_right _ _
  have hβ0 : 0 ≤ β := by positivity
  have hG0 : 0 ≤ ‖G‖ := norm_nonneg _
  set K1 : ℝ := Real.exp (τ * ‖G‖) with hK1
  have hK1pos : 0 < K1 := Real.exp_pos _
  set e : ℕ → ℝ := fun k ↦ ‖A ^ k - E‖ with he
  have he2 : ∀ k, e k ≤ 2 := by
    intro k
    refine le_trans (norm_sub_le _ _) ?_
    have := norm_pow_le_one_of_norm_le_one hAn k
    linarith
  have het : Tendsto e atTop (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.mp hconv
  set D0 : ℝ := 1 + β + τ * ‖B‖ * β * K1 with hD0
  have hD0pos : 0 < D0 := by rw [hD0]; positivity
  set ε₂ : ℝ := ε / (12 * D0) with hε₂
  have hε₂pos : 0 < ε₂ := by positivity
  have hε₂1 : 2 * β * ε₂ ≤ ε / 6 := by
    rw [hε₂, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : β ≤ D0 := by
      rw [hD0]
      nlinarith [mul_nonneg (mul_nonneg hτ0 (norm_nonneg B)) (mul_nonneg hβ0 hK1pos.le)]
    nlinarith [hε]
  have hε₂2 : τ * ‖B‖ * β * K1 * ε₂ ≤ ε / 12 := by
    rw [hε₂, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : τ * ‖B‖ * β * K1 ≤ D0 := by rw [hD0]; nlinarith [hβ0]
    nlinarith [hε]
  have hfc : Continuous (fun s : ℝ ↦ E * exp (s • G)) := by
    let : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
    exact continuous_const.mul (exp_continuous.comp (continuous_id.smul continuous_const))
  obtain ⟨δ0, hδ0, hδ0u⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Set.Icc (0 : ℝ) τ)
      hfc.continuousOn) (ε / 6) (by positivity)
  obtain ⟨k0, hk0⟩ := eventually_atTop.mp (het.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 6 by
    positivity)))
  set M0 : ℝ := τ * (‖G‖ ^ 2 + C) * K1 with hM0
  have hM00 : 0 ≤ M0 := by positivity
  filter_upwards [hexp, eventually_sum_le_mul he2 het hε₂pos hτ0,
    eventually_ge_atTop (⌈((k0 : ℝ) + 1) / a⌉₊), eventually_ge_atTop (⌈2 / δ0⌉₊),
    eventually_ge_atTop (⌈12 * M0 / ε⌉₊), eventually_ge_atTop (⌈‖G‖⌉₊),
    eventually_ge_atTop 1] with N hexpN hsumN hN1 hN2 hN3 hN4 hN5
  intro t ht
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN5
  have hN1R : (1 : ℝ) ≤ N := by exact_mod_cast hN5
  have hta : a ≤ t := ht.1
  have htT : t ≤ τ := le_trans ht.2 (le_max_left _ _)
  have ht0 : 0 < t := lt_of_lt_of_le ha hta
  set n : ℕ := ⌊(N : ℝ) * t⌋₊ with hn
  have hnle : (n : ℝ) ≤ N * t := Nat.floor_le (by positivity)
  have hnlt : (N : ℝ) * t < n + 1 := Nat.lt_floor_add_one _
  have hnτ : (n : ℝ) ≤ τ * N := by
    calc (n : ℝ) ≤ N * t := hnle
      _ ≤ N * τ := mul_le_mul_of_nonneg_left htT hNpos.le
      _ = τ * N := by ring
  have hnc : (n : ℝ) * (1 / (N : ℝ)) ≤ τ := by
    rw [mul_one_div, div_le_iff₀ hNpos]; exact hnτ
  have hc0 : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
  have hcG : 1 / (N : ℝ) * ‖G‖ ≤ 1 := by
    rw [one_div_mul_eq_div, div_le_one hNpos]
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast hN4)
  have hδ : ‖P N - A‖ ≤ β / N := by
    have hsplit : P N - A = (P N - (A + (1 / (N : ℝ)) • B)) + (1 / (N : ℝ)) • B := by abel
    rw [hsplit]
    refine le_trans (norm_add_le _ _) ?_
    have h2 : ‖(1 / (N : ℝ)) • B‖ = ‖B‖ / N := by
      rw [norm_smul, Real.norm_of_nonneg hc0, one_div, inv_mul_eq_div]
    have h3 : C / (N : ℝ) ^ 2 ≤ C / N := by
      rw [div_le_div_iff₀ (by positivity) hNpos]
      nlinarith [mul_nonneg hC hNpos.le]
    rw [h2, hβ, add_div]
    linarith
  have hδ0' : 0 ≤ β / N := by positivity
  have hcore := averaging_core_bound (A := A) (B := B) (E := E) (G := G) (P := P N)
    (c := 1 / (N : ℝ)) (ρ := C / (N : ℝ) ^ 2) (δ := β / N) (τ := τ) hAn hconv (hP N) hc0
    hδ0' hδ hexpN hGdef.symm hcG hnc
  set s : ℝ := ∑ k ∈ Finset.range n, ‖A ^ k - E‖ with hs
  have hsN : s ≤ ε₂ * N := hsumN n hnτ
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hk0n : k0 ≤ n := by
    have h1 : ((k0 : ℝ) + 1) / a ≤ N := le_trans (Nat.le_ceil _) (by exact_mod_cast hN1)
    rw [div_le_iff₀ ha] at h1
    have h2 : (k0 : ℝ) + 1 ≤ N * t := by nlinarith
    have h3 : (k0 : ℝ) < n := by linarith
    exact_mod_cast h3.le
  have t1 : ‖A ^ n - E‖ < ε / 6 := hk0 n hk0n
  have hδs : β / N * s ≤ β * ε₂ := by
    calc β / N * s ≤ β / N * (ε₂ * N) := mul_le_mul_of_nonneg_left hsN hδ0'
      _ = β * ε₂ := by field_simp
  have t2 : 2 * (β / N * s) ≤ ε / 6 := by linarith
  have hX : (1 / (N : ℝ) * ‖G‖) ^ 2 + 1 / (N : ℝ) * ‖B‖ * (β / N * s) + C / (N : ℝ) ^ 2
      ≤ (‖G‖ ^ 2 + C) / N ^ 2 + ‖B‖ * β * ε₂ / N := by
    have h1 : 1 / (N : ℝ) * ‖B‖ * (β / N * s) ≤ 1 / (N : ℝ) * ‖B‖ * (β * ε₂) :=
      mul_le_mul_of_nonneg_left hδs (by positivity)
    have h2 : (1 / (N : ℝ) * ‖G‖) ^ 2 = ‖G‖ ^ 2 / N ^ 2 := by field_simp
    have h3 : 1 / (N : ℝ) * ‖B‖ * (β * ε₂) = ‖B‖ * β * ε₂ / N := by field_simp
    rw [h2, add_div (‖G‖ ^ 2) C]
    linarith
  have hnX : (n : ℝ) * ((1 / (N : ℝ) * ‖G‖) ^ 2 + 1 / (N : ℝ) * ‖B‖ * (β / N * s)
      + C / (N : ℝ) ^ 2) ≤ τ * (‖G‖ ^ 2 + C) / N + τ * ‖B‖ * β * ε₂ := by
    have h1 := mul_le_mul hnτ hX (by positivity) (by positivity)
    refine le_trans h1 (le_of_eq ?_)
    field_simp
  have hM0N : M0 / N ≤ ε / 12 := by
    rw [div_le_iff₀ hNpos]
    have h1 : 12 * M0 / ε ≤ N := le_trans (Nat.le_ceil _) (by exact_mod_cast hN3)
    rw [div_le_iff₀ hε] at h1
    linarith
  have t3 : (n : ℝ) * ((1 / (N : ℝ) * ‖G‖) ^ 2 + 1 / (N : ℝ) * ‖B‖ * (β / N * s)
      + C / (N : ℝ) ^ 2) * K1 ≤ ε / 6 := by
    have h1 := mul_le_mul_of_nonneg_right hnX hK1pos.le
    have h2 : (τ * (‖G‖ ^ 2 + C) / N + τ * ‖B‖ * β * ε₂) * K1
        = M0 / N + τ * ‖B‖ * β * K1 * ε₂ := by
      rw [hM0]; field_simp
    linarith
  have hdist : dist (n * (1 / (N : ℝ))) t < δ0 := by
    rw [Real.dist_eq]
    have h1 : t - n * (1 / (N : ℝ)) < 1 / N := by
      rw [mul_one_div, sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hNpos]
      nlinarith
    have h2 : 0 ≤ t - n * (1 / (N : ℝ)) := by
      rw [mul_one_div, sub_nonneg, div_le_iff₀ hNpos]; linarith
    have h3 : (1 : ℝ) / N ≤ δ0 / 2 := by
      have : 2 / δ0 ≤ N := le_trans (Nat.le_ceil _) (by exact_mod_cast hN2)
      rw [div_le_iff₀ hδ0] at this
      rw [div_le_div_iff₀ hNpos (by norm_num)]
      linarith
    rw [abs_of_nonpos (by linarith)]
    linarith
  have hmem1 : (n : ℝ) * (1 / (N : ℝ)) ∈ Set.Icc (0 : ℝ) τ := ⟨by positivity, hnc⟩
  have hmem2 : t ∈ Set.Icc (0 : ℝ) τ := ⟨ht0.le, htT⟩
  have t4 := hδ0u _ hmem1 _ hmem2 hdist
  rw [dist_eq_norm] at t4
  rw [dist_eq_norm, norm_sub_rev]
  have htri := norm_add_le (P N ^ n - E * exp (((n : ℝ) * (1 / (N : ℝ))) • G))
    (E * exp (((n : ℝ) * (1 / (N : ℝ))) • G) - E * exp (t • G))
  have hrew : P N ^ n - E * exp (t • G)
      = (P N ^ n - E * exp (((n : ℝ) * (1 / (N : ℝ))) • G))
        + (E * exp (((n : ℝ) * (1 / (N : ℝ))) • G) - E * exp (t • G)) := by abel
  rw [hrew]
  have hcore' := hcore
  rw [hK1] at t3
  linarith

theorem averaging_limit (A B E : 𝔸) (hAn : ‖A‖ ≤ 1)
    (hconv : Tendsto (fun m : ℕ ↦ A ^ m) atTop (𝓝 E)) (C : ℝ)
    (P : ℕ → 𝔸) (hP : ∀ N, ‖P N‖ ≤ 1)
    (hexp : ∀ᶠ N in atTop, ‖P N - (A + (1 / (N : ℝ)) • B)‖ ≤ C / (N : ℝ) ^ 2)
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun N : ℕ ↦ P N ^ ⌊(N : ℝ) * t⌋₊) atTop (𝓝 (E * exp (t • (E * B * E)))) := by
  have h := averaging_limit_uniformOn A B E hAn hconv C P hP hexp (a := t) (T := t) ht
  exact h.tendsto_at (Set.mem_Icc.mpr ⟨le_rfl, le_rfl⟩)

theorem averaging_limit_of_geometric (A B E : 𝔸) (hAn : ‖A‖ ≤ 1) (C q : ℝ) (hq0 : 0 ≤ q)
    (hq1 : q < 1) (hgeo : ∀ m : ℕ, ‖A ^ m - E‖ ≤ C * q ^ m) (C' : ℝ)
    (P : ℕ → 𝔸) (hP : ∀ N, ‖P N‖ ≤ 1)
    (hexp : ∀ᶠ N in atTop, ‖P N - (A + (1 / (N : ℝ)) • B)‖ ≤ C' / (N : ℝ) ^ 2)
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun N : ℕ ↦ P N ^ ⌊(N : ℝ) * t⌋₊) atTop (𝓝 (E * exp (t • (E * B * E)))) := by
  refine averaging_limit A B E hAn ?_ C' P hP hexp ht
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun m ↦ norm_nonneg _) hgeo ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul C

theorem mohle_averaging_limit (A B E : 𝔸) (hApow : ∀ k : ℕ, ‖A ^ k‖ ≤ 1) (C q : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hE : ∀ m : ℕ, ‖A ^ m - E‖ ≤ C * q ^ m) (P : ℕ → 𝔸)
    (hPpow : ∀ N k : ℕ, ‖P N ^ k‖ ≤ 1) (C' : ℝ)
    (hexp : ∀ᶠ N in atTop, ‖P N - (A + (1 / (N : ℝ)) • B)‖ ≤ C' / (N : ℝ) ^ 2)
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun N : ℕ ↦ P N ^ ⌊(N : ℝ) * t⌋₊) atTop (𝓝 (E * exp (t • (E * B * E)))) :=
  averaging_limit_of_geometric A B E (by simpa using hApow 1) C q hq0 hq1 hE C' P
    (fun N ↦ by simpa using hPpow N 1) hexp ht

theorem mohle_projection_limit_of_general (A B : 𝔸) (hA : A * A = A) (hAn : ‖A‖ ≤ 1)
    (C : ℝ) (_hC : 0 ≤ C) (P : ℕ → 𝔸) (hP : ∀ N, ‖P N‖ ≤ 1)
    (hexp : ∀ᶠ N in atTop, ‖P N - (A + (1 / (N : ℝ)) • B)‖ ≤ C / (N : ℝ) ^ 2) :
    Tendsto (fun N : ℕ ↦ P N ^ N) atTop (𝓝 (A * exp (A * B * A))) := by
  have hc : Tendsto (fun N : ℕ ↦ 1 / (N : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have h := mohle_projection_limit_general A (A * B * A) hA hAn (fun N : ℕ ↦ 1 / (N : ℝ))
    (by filter_upwards [eventually_ge_atTop 1] with N hN
        have : (0 : ℝ) < N := by exact_mod_cast hN
        positivity) hc (fun _ ↦ B) ‖B‖ (fun _ ↦ le_rfl) (fun _ ↦ rfl) P hP
    (fun N : ℕ ↦ C / (N : ℝ) ^ 2) hexp
    (by
      have h1 : Tendsto (fun N : ℕ ↦ C * (1 / (N : ℝ))) atTop (𝓝 0) := by
        simpa using hc.const_mul C
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have : (N : ℝ) ≠ 0 := by positivity
      field_simp)
    (fun N ↦ N) (by filter_upwards [eventually_ge_atTop 1] with N hN using hN) 1
    (by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have : (N : ℝ) ≠ 0 := by positivity
      field_simp)
  simpa using h

section Example

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

noncomputable def averagingExampleA : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, 1, 0; 1 / 4, 1 / 4, 1 / 2]

noncomputable def averagingExampleB : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-1, 1, 0; 0, 0, 0; 0, 0, 0]

noncomputable def averagingExampleE : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, 1, 0; 1 / 2, 1 / 2, 0]

noncomputable def averagingExampleF : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, 0; 0, 0, 0; -1 / 2, -1 / 2, 1]

theorem norm_le_one_of_rowSum_le {M : Matrix (Fin 3) (Fin 3) ℝ}
    (h : ∀ i, ∑ j, |M i j| ≤ 1) : ‖M‖ ≤ 1 := by
  rw [Matrix.linfty_opNorm_def]
  have : (Finset.univ.sup fun i => ∑ j, ‖M i j‖₊) ≤ 1 := Finset.sup_le fun i _ ↦ by
    have := h i
    rw [← NNReal.coe_le_coe]
    push_cast
    simpa [Real.norm_eq_abs] using this
  exact_mod_cast this

theorem averagingExampleA_pow (m : ℕ) :
    averagingExampleA ^ m = averagingExampleE + ((1 / 2 : ℝ) ^ m) • averagingExampleF := by
  induction m with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [averagingExampleE, averagingExampleF] <;> norm_num
  | succ p ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [averagingExampleA, averagingExampleE, averagingExampleF, Matrix.mul_apply,
        Fin.sum_univ_three, pow_succ] <;> ring

set_option linter.flexible false in
theorem averagingExample_limit {t : ℝ} (ht : 0 < t) :
    Tendsto (fun N : ℕ ↦ (averagingExampleA + (1 / (N : ℝ)) • averagingExampleB) ^
      ⌊(N : ℝ) * t⌋₊) atTop (𝓝 (averagingExampleE * exp (t • (averagingExampleE *
        averagingExampleB * averagingExampleE)))) := by
  have hA : ‖averagingExampleA‖ ≤ 1 := by
    refine norm_le_one_of_rowSum_le fun i ↦ ?_
    fin_cases i <;> simp [averagingExampleA, Fin.sum_univ_three]
    norm_num
  have hconv : Tendsto (fun m : ℕ ↦ averagingExampleA ^ m) atTop (𝓝 averagingExampleE) := by
    have h : Tendsto (fun m : ℕ ↦ averagingExampleE + ((1 / 2 : ℝ) ^ m) • averagingExampleF)
        atTop (𝓝 (averagingExampleE + (0 : ℝ) • averagingExampleF)) :=
      tendsto_const_nhds.add
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).smul_const _)
    simpa [averagingExampleA_pow] using h
  have hP : ∀ N : ℕ, ‖averagingExampleA + (1 / (N : ℝ)) • averagingExampleB‖ ≤ 1 := by
    intro N
    have hc0 : (0 : ℝ) ≤ (N : ℝ)⁻¹ := by positivity
    have hc1 : (N : ℝ)⁻¹ ≤ 1 := Nat.cast_inv_le_one N
    refine norm_le_one_of_rowSum_le fun i ↦ ?_
    fin_cases i <;> simp [averagingExampleA, averagingExampleB, Fin.sum_univ_three]
    · rw [abs_of_nonneg (by linarith)]
      linarith
    · norm_num
  exact averaging_limit averagingExampleA averagingExampleB averagingExampleE hA hconv 0
    (fun N ↦ averagingExampleA + (1 / (N : ℝ)) • averagingExampleB) hP
    (Eventually.of_forall fun N ↦ by simp) ht

theorem averagingExample_nondegenerate :
    averagingExampleE ≠ 0 ∧ averagingExampleE ≠ 1 ∧
      averagingExampleB * averagingExampleE ≠ averagingExampleE * averagingExampleB := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have := congrFun (congrFun h 0) 0
    simp [averagingExampleE] at this
  · have := congrFun (congrFun h 2) 0
    simp [averagingExampleE] at this
  · have := congrFun (congrFun h 2) 0
    simp [averagingExampleB, averagingExampleE, Matrix.mul_apply, Fin.sum_univ_three] at this

end Example

end Coalescent

end Rhone
