/-
Provenance:
  source: https://github.com/SauersML/Descent
  commit: 28bbf4915b40b80e84ec9354e0bf450b0e4c7120
  path: Descent/Coalescent/MohleLemma.lean
  license: Apache-2.0
  authors: Sauers
  bib: sauers2026_descent
  declarations: Rhone.Coalescent.commute_idem_smul <- Descent.Coalescent.commute_idem_smul,
    Rhone.Coalescent.idem_mul_exp_pow <- Descent.Coalescent.idem_mul_exp_pow,
    Rhone.Coalescent.idem_mul_exp_pow_self <- Descent.Coalescent.idem_mul_exp_pow_self,
    Rhone.Coalescent.sub_mul_pow_eq_sum <- Descent.Coalescent.sub_mul_pow_eq_sum,
    Rhone.Coalescent.norm_sub_mul_pow_le <- Descent.Coalescent.norm_sub_mul_pow_le,
    Rhone.Coalescent.norm_one_sub_mul_le <- Descent.Coalescent.norm_one_sub_mul_le,
    Rhone.Coalescent.norm_mul_one_sub_le <- Descent.Coalescent.norm_mul_one_sub_le,
    Rhone.Coalescent.norm_pow_sub_sandwich_le <- Descent.Coalescent.norm_pow_sub_sandwich_le,
    Rhone.Coalescent.projection_norm_mul_le <- Descent.Coalescent.norm_mul_le',
    Rhone.Coalescent.norm_idem_mul_pow_mul_one_sub_le <-
    Descent.Coalescent.norm_idem_mul_pow_mul_one_sub_le, Rhone.Coalescent.mohle_projection_limit <-
    Descent.Coalescent.mohle_limit
  changes: Ported from Lean v4.24.0 to v4.35.0-rc3; renamed namespace, projection limit and private
    helper; exposed helper; updated exponential API; citing docstrings;
    heartbeat budget capped at 800000; retained source hypotheses.
-/
/-
Released under Apache 2.0 license as described in the file LICENSE.
Source: sauers2026_descent, LICENSE.
-/
module

public import Rhone.Analysis.ExponentialRemainder
public import Mathlib.Tactic

/-! # Möhle projection perturbation limit -/

@[expose] public section

namespace Rhone

namespace Coalescent

open NormedSpace Filter Topology

set_option linter.unusedSectionVars false

variable {𝔸 : Type*} [NormedRing 𝔸] [NormOneClass 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

/-- Source: sauers2026_descent, “Descent.Coalescent.commute_idem_smul”. -/
theorem commute_idem_smul {A G : 𝔸} (hAG : A * G = G) (hGA : G * A = G) (s : ℝ) :
    Commute A (s • G) := by
  unfold Commute SemiconjBy
  rw [mul_smul_comm, smul_mul_assoc, hAG, hGA]

/-- Source: sauers2026_descent, “Descent.Coalescent.idem_mul_exp_pow”. -/
theorem idem_mul_exp_pow {A G : 𝔸} (hA : A * A = A) (hAG : A * G = G) (hGA : G * A = G)
    (s : ℝ) (m : ℕ) :
    (A * exp (s • G)) ^ (m + 1) = A * exp (((m + 1 : ℕ) * s) • G) := by
  let : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  induction m with
  | zero => simp
  | succ p ih =>
    rw [pow_succ, ih]
    have hcommAll : ∀ r : ℝ, Commute A (exp (r • G)) := fun r ↦
      (commute_idem_smul hAG hGA r).exp_right
    have hstep : A * exp (((p + 1 : ℕ) * s) • G) * (A * exp (s • G))
        = A * A * (exp (((p + 1 : ℕ) * s) • G) * exp (s • G)) := by
      rw [mul_assoc, ← mul_assoc (exp (((p + 1 : ℕ) * s) • G)) A,
        ← (hcommAll ((p + 1 : ℕ) * s)).eq, mul_assoc, ← mul_assoc]
    rw [hstep, hA]
    congr 1
    rw [← exp_add_of_commute]
    · congr 1
      rw [← add_smul]
      congr 1
      push_cast
      ring
    · exact (Commute.refl G).smul_left _ |>.smul_right _

/-- Source: sauers2026_descent, “Descent.Coalescent.idem_mul_exp_pow_self”. -/
theorem idem_mul_exp_pow_self {A G : 𝔸} (hA : A * A = A) (hAG : A * G = G) (hGA : G * A = G)
    {N : ℕ} (hN : 1 ≤ N) : (A * exp ((1 / (N : ℝ)) • G)) ^ N = A * exp G := by
  obtain ⟨q, rfl⟩ : ∃ q, N = q + 1 := ⟨N - 1, by omega⟩
  rw [idem_mul_exp_pow hA hAG hGA (1 / ((q + 1 : ℕ) : ℝ)) q]
  have hne : ((q + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul : ((q + 1 : ℕ) : ℝ) * (1 / ((q + 1 : ℕ) : ℝ)) = 1 := by field_simp
  rw [hmul, one_smul]

/-- Source: sauers2026_descent, “Descent.Coalescent.sub_mul_pow_eq_sum”. -/
theorem sub_mul_pow_eq_sum (Y : ℕ → 𝔸) (D A : 𝔸) (hY0 : Y 0 = A) (m : ℕ) :
    Y m - A * D ^ m = ∑ j ∈ Finset.range m, (Y (j + 1) - Y j * D) * D ^ (m - 1 - j) := by
  induction m with
  | zero => simp [hY0]
  | succ p ih =>
    have hsplit : Y (p + 1) - A * D ^ (p + 1)
        = (Y (p + 1) - Y p * D) + (Y p - A * D ^ p) * D := by
      rw [sub_mul, pow_succ, ← mul_assoc]
      abel
    rw [hsplit, ih, Finset.sum_mul, Finset.sum_range_succ]
    have hlast : p + 1 - 1 - p = 0 := by omega
    rw [hlast, pow_zero, mul_one, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjp : j < p := Finset.mem_range.mp hj
    rw [mul_assoc, ← pow_succ]
    congr 2
    omega

/-- Source: sauers2026_descent, “Descent.Coalescent.norm_sub_mul_pow_le”. -/
theorem norm_sub_mul_pow_le {Y : ℕ → 𝔸} {D A : 𝔸} {M eps : ℝ} (hY0 : Y 0 = A) (m : ℕ)
    (hD : ∀ i, i ≤ m → ‖D ^ i‖ ≤ M) (hrec : ∀ n, n < m → ‖Y (n + 1) - Y n * D‖ ≤ eps)
    (heps : 0 ≤ eps) : ‖Y m - A * D ^ m‖ ≤ m * eps * M := by
  have hM : 0 ≤ M := le_trans (norm_nonneg _) (hD 0 (Nat.zero_le m))
  rw [sub_mul_pow_eq_sum Y D A hY0 m]
  refine le_trans (norm_sum_le _ _) ?_
  have hterm : ∀ j ∈ Finset.range m,
      ‖(Y (j + 1) - Y j * D) * D ^ (m - 1 - j)‖ ≤ eps * M := by
    intro j hj
    have hjm : j < m := Finset.mem_range.mp hj
    exact le_trans (norm_mul_le _ _)
      (mul_le_mul (hrec j hjm) (hD _ (by omega)) (norm_nonneg _) heps)
  refine le_trans (Finset.sum_le_sum hterm) ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [mul_assoc]

/-- Source: sauers2026_descent, “Descent.Coalescent.norm_one_sub_mul_le”. -/
theorem norm_one_sub_mul_le {A P : 𝔸} (hA : A * A = A) (_hAn : ‖A‖ ≤ 1) :
    ‖(1 - A) * P‖ ≤ (1 + ‖A‖) * ‖P - A‖ := by
  have hrw : (1 - A) * P = (1 - A) * (P - A) := by
    have hexp : (1 - A) * (P - A) = (1 - A) * P - (A - A * A) := by noncomm_ring
    rw [hexp, hA]
    simp
  rw [hrw]
  refine le_trans (norm_mul_le _ _) ?_
  gcongr
  exact le_trans (norm_sub_le _ _) (by simp)

/-- Source: sauers2026_descent, “Descent.Coalescent.norm_mul_one_sub_le”. -/
theorem norm_mul_one_sub_le {A P : 𝔸} (hA : A * A = A) :
    ‖P * (1 - A)‖ ≤ (1 + ‖A‖) * ‖P - A‖ := by
  have hrw : P * (1 - A) = (P - A) * (1 - A) := by
    have hexp : (P - A) * (1 - A) = P * (1 - A) - (A - A * A) := by noncomm_ring
    rw [hexp, hA]
    simp
  rw [hrw]
  refine le_trans (norm_mul_le _ _) ?_
  rw [mul_comm]
  gcongr
  exact le_trans (norm_sub_le _ _) (by simp)

/-- Source: sauers2026_descent, “Descent.Coalescent.norm_pow_sub_sandwich_le”. -/
theorem norm_pow_sub_sandwich_le {A P : 𝔸} (hA : A * A = A) (hAn : ‖A‖ ≤ 1)
    (hP : ‖P‖ ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    ‖P ^ n - A * P ^ n * A‖ ≤ 4 * ‖P - A‖ := by
  have hpow : ∀ i : ℕ, ‖P ^ i‖ ≤ 1 := by
    intro i
    rcases Nat.eq_zero_or_pos i with h | h
    · simp [h]
    · exact le_trans (norm_pow_le' P h) (pow_le_one₀ (norm_nonneg P) hP)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hsplit : P ^ (m + 1) - A * P ^ (m + 1) * A
      = (1 - A) * P ^ (m + 1) + A * P ^ (m + 1) * (1 - A) := by
    rw [sub_mul, one_mul, mul_sub, mul_one]
    abel
  rw [hsplit]
  refine le_trans (norm_add_le _ _) ?_
  have h1 : ‖(1 - A) * P ^ (m + 1)‖ ≤ 2 * ‖P - A‖ := by
    rw [pow_succ', ← mul_assoc]
    refine le_trans (norm_mul_le _ _) ?_
    have := norm_one_sub_mul_le (A := A) (P := P) hA hAn
    have h2 : (1 + ‖A‖) * ‖P - A‖ ≤ 2 * ‖P - A‖ := by
      gcongr
      linarith
    nlinarith [norm_nonneg ((1 - A) * P), hpow m, norm_nonneg (P ^ m)]
  have h2 : ‖A * P ^ (m + 1) * (1 - A)‖ ≤ 2 * ‖P - A‖ := by
    rw [pow_succ, mul_assoc, mul_assoc]
    refine le_trans (norm_mul_le _ _) ?_
    have hin : ‖P ^ m * (P * (1 - A))‖ ≤ 2 * ‖P - A‖ := by
      refine le_trans (norm_mul_le _ _) ?_
      have := norm_mul_one_sub_le (A := A) (P := P) hA
      have hA2 : (1 + ‖A‖) * ‖P - A‖ ≤ 2 * ‖P - A‖ := by
        gcongr
        linarith
      nlinarith [hpow m, norm_nonneg (P * (1 - A)), norm_nonneg (P ^ m)]
    nlinarith [norm_nonneg (P ^ m * (P * (1 - A))), norm_nonneg (P - A)]
  linarith

/-- Source: sauers2026_descent, “Descent.Coalescent.norm_mul_le'”. -/
theorem projection_norm_mul_le {x y : 𝔸} {a b : ℝ} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) :
    ‖x * y‖ ≤ a * b :=
  le_trans (norm_mul_le _ _)
    (mul_le_mul hx hy (norm_nonneg _) (le_trans (norm_nonneg _) hx))

/-- Source: sauers2026_descent, “Descent.Coalescent.norm_idem_mul_pow_mul_one_sub_le”. -/
theorem norm_idem_mul_pow_mul_one_sub_le {A P : 𝔸} (hA : A * A = A) (hAn : ‖A‖ ≤ 1)
    (hP : ‖P‖ ≤ 1) (n : ℕ) : ‖A * P ^ n * (1 - A)‖ ≤ 2 * ‖P - A‖ := by
  have hpow : ∀ i : ℕ, ‖P ^ i‖ ≤ 1 := by
    intro i
    rcases Nat.eq_zero_or_pos i with h | h
    · simp [h]
    · exact le_trans (norm_pow_le' P h) (pow_le_one₀ (norm_nonneg P) hP)
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    have hz : A * P ^ 0 * (1 - A) = A - A * A := by simp [mul_sub]
    rw [hz, hA, sub_self, norm_zero]
    positivity
  · obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by omega⟩
    have hrw : A * P ^ (p + 1) * (1 - A) = A * P ^ p * (P * (1 - A)) := by
      rw [pow_succ, mul_assoc, mul_assoc, mul_assoc]
    rw [hrw]
    have h1 : ‖P * (1 - A)‖ ≤ 2 * ‖P - A‖ := by
      refine le_trans (norm_mul_one_sub_le hA) ?_
      gcongr
      linarith
    have h2 : ‖A * P ^ p‖ ≤ 1 := le_trans (projection_norm_mul_le hAn (hpow p)) (by norm_num)
    exact le_trans (projection_norm_mul_le h2 h1) (by rw [one_mul])

set_option maxHeartbeats 800000 in
/-- Source: sauers2026_descent, “Descent.Coalescent.mohle_limit”. -/
theorem mohle_projection_limit (A B : 𝔸) (hA : A * A = A) (hAn : ‖A‖ ≤ 1) (C : ℝ) (hC : 0 ≤ C)
    (P : ℕ → 𝔸) (hP : ∀ N, ‖P N‖ ≤ 1)
    (hexp : ∀ᶠ N in atTop, ‖P N - (A + (1 / (N : ℝ)) • B)‖ ≤ C / (N : ℝ) ^ 2) :
    Tendsto (fun N : ℕ ↦ P N ^ N) atTop (nhds (A * exp (A * B * A))) := by
  set G : 𝔸 := A * B * A with hGdef
  have hAG : A * G = G := by
    simp only [hGdef]
    have h : A * (A * B * A) = A * A * B * A := by noncomm_ring
    rw [h, hA]
  have hGA : G * A = G := by
    simp only [hGdef]
    have h : A * B * A * A = A * B * (A * A) := by noncomm_ring
    rw [h, hA]
  have hB0 : (0 : ℝ) ≤ ‖B‖ := norm_nonneg B
  have hG0 : (0 : ℝ) ≤ ‖G‖ := norm_nonneg G
  have hexpG : (0 : ℝ) < Real.exp ‖G‖ := Real.exp_pos _
  set K : ℝ := 4 * (‖B‖ + C) + (2 * (‖B‖ + C) * ‖B‖ + C + ‖G‖ ^ 2) * Real.exp ‖G‖ with hK
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbound : ∀ᶠ N : ℕ in atTop, ‖P N ^ N - A * exp G‖ ≤ K / (N : ℝ) := by
    filter_upwards [hexp, eventually_ge_atTop (max 1 ⌈‖G‖⌉₊)] with N hcl hN
    have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
    have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have hNR1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    have hs0 : (0 : ℝ) < 1 / (N : ℝ) := by positivity
    have hs1 : (1 : ℝ) / (N : ℝ) ≤ 1 := by rw [div_le_one hNR]; exact hNR1
    have hCs : C / (N : ℝ) ^ 2 = C * (1 / (N : ℝ)) ^ 2 := by field_simp
    have hE : ‖P N - A‖ ≤ (‖B‖ + C) * (1 / (N : ℝ)) := by
      have hsplit : P N - A = (P N - (A + (1 / (N : ℝ)) • B)) + (1 / (N : ℝ)) • B := by abel
      rw [hsplit]
      refine le_trans (norm_add_le _ _) ?_
      have h2 : ‖(1 / (N : ℝ)) • B‖ = (1 / (N : ℝ)) * ‖B‖ := by
        rw [norm_smul, Real.norm_of_nonneg hs0.le]
      have h3 : C / (N : ℝ) ^ 2 ≤ C * (1 / (N : ℝ)) := by
        rw [hCs, sq]
        nlinarith [mul_le_mul_of_nonneg_left hs1 (mul_nonneg hC hs0.le)]
      have hring : (‖B‖ + C) * (1 / (N : ℝ)) = C * (1 / (N : ℝ)) + 1 / (N : ℝ) * ‖B‖ := by
        ring
      rw [h2, hring]
      linarith [hcl, h3]
    set D : 𝔸 := A * exp ((1 / (N : ℝ)) • G) with hD
    have hsG : ‖(1 / (N : ℝ)) • G‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg hs0.le, div_mul_eq_mul_div, one_mul, div_le_one hNR]
      have hceil : ⌈‖G‖⌉₊ ≤ N := le_trans (le_max_right _ _) hN
      exact le_trans (Nat.le_ceil ‖G‖) (by exact_mod_cast hceil)
    have hDpow : ∀ i : ℕ, i ≤ N → ‖D ^ i‖ ≤ Real.exp ‖G‖ := by
      intro i hi
      rcases Nat.eq_zero_or_pos i with h | h
      · subst h
        simp only [pow_zero, norm_one]; exact Real.one_le_exp hG0
      · obtain ⟨q, rfl⟩ : ∃ q, i = q + 1 := ⟨i - 1, by omega⟩
        rw [hD, idem_mul_exp_pow hA hAG hGA (1 / (N : ℝ)) q]
        refine le_trans (projection_norm_mul_le hAn (norm_exp_le_exp_norm _)) ?_
        rw [one_mul]
        refine Real.exp_le_exp.mpr ?_
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        have hq : ((q + 1 : ℕ) : ℝ) * (1 / (N : ℝ)) ≤ 1 := by
          rw [mul_one_div, div_le_one hNR]
          exact_mod_cast hi
        nlinarith
    set Y : ℕ → 𝔸 := fun n ↦ A * P N ^ n * A with hY
    have hY0 : Y 0 = A := by simp [hY, hA]
    have hpowP : ∀ i : ℕ, ‖P N ^ i‖ ≤ 1 := by
      intro i
      rcases Nat.eq_zero_or_pos i with h | h
      · simp [h]
      · exact le_trans (norm_pow_le' (P N) h) (pow_le_one₀ (norm_nonneg _) (hP N))
    have hAPn : ∀ n : ℕ, ‖A * P N ^ n‖ ≤ 1 := fun n ↦
      le_trans (projection_norm_mul_le hAn (hpowP n)) (by norm_num)
    have hYn1 : ∀ n : ℕ, ‖Y n‖ ≤ 1 := by
      intro n
      simp only [hY]
      exact le_trans (projection_norm_mul_le (hAPn n) hAn) (by norm_num)
    have hrho : ‖D - (A + (1 / (N : ℝ)) • G)‖ ≤ ‖G‖ ^ 2 * (1 / (N : ℝ)) ^ 2 := by
      have hrw : D - (A + (1 / (N : ℝ)) • G)
          = A * (exp ((1 / (N : ℝ)) • G) - 1 - (1 / (N : ℝ)) • G) := by
        rw [hD, mul_sub, mul_sub, mul_one, mul_smul_comm, hAG]
        abel
      rw [hrw]
      have hbnd := norm_exp_sub_one_sub_self_le_sq (x := (1 / (N : ℝ)) • G) hsG
      have hns : ‖(1 / (N : ℝ)) • G‖ ^ 2 = (1 / (N : ℝ)) ^ 2 * ‖G‖ ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg hs0.le, mul_pow]
      rw [hns] at hbnd
      refine le_trans (projection_norm_mul_le hAn hbnd) ?_
      rw [one_mul]
      ring_nf
      exact le_refl _
    set eps : ℝ := (2 * (‖B‖ + C) * ‖B‖ + C + ‖G‖ ^ 2) * (1 / (N : ℝ)) ^ 2 with heps
    have heps0 : 0 ≤ eps := by rw [heps]; positivity
    have hrec : ∀ n : ℕ, n < N → ‖Y (n + 1) - Y n * D‖ ≤ eps := by
      intro n _
      have hAAA : A * P N ^ n * A * A = A * P N ^ n * A := by
        rw [mul_assoc (A * P N ^ n) A A, hA]
      have e1 : Y (n + 1) = Y n + A * P N ^ n * (P N - A) * A := by
        simp only [hY]
        rw [pow_succ]
        have h : A * (P N ^ n * P N) * A
            = A * P N ^ n * A * A + A * P N ^ n * (P N - A) * A := by noncomm_ring
        rw [h, hAAA]
      have hYnA : Y n * A = Y n := by simp only [hY]; exact hAAA
      have hYnG : Y n * G = A * P N ^ n * A * B * A := by
        simp only [hY, hGdef]
        have h : A * P N ^ n * A * (A * B * A) = A * P N ^ n * (A * A) * B * A := by
          noncomm_ring
        rw [h, hA]
      have e2 : Y n * (A + (1 / (N : ℝ)) • G)
          = Y n + (1 / (N : ℝ)) • (A * P N ^ n * A * B * A) := by
        rw [mul_add, hYnA, mul_smul_comm, hYnG]
      have e3 : A * P N ^ n * (P N - A) * A
          = (1 / (N : ℝ)) • (A * P N ^ n * B * A)
            + A * P N ^ n * (P N - (A + (1 / (N : ℝ)) • B)) * A := by
        have hd : P N - A = (1 / (N : ℝ)) • B + (P N - (A + (1 / (N : ℝ)) • B)) := by abel
        rw [hd, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
      have e4 : A * P N ^ n * (1 - A) * B * A
          = A * P N ^ n * B * A - A * P N ^ n * A * B * A := by noncomm_ring
      have hkey : Y (n + 1) - Y n * D
          = (1 / (N : ℝ)) • (A * P N ^ n * (1 - A) * B * A)
            + A * P N ^ n * (P N - (A + (1 / (N : ℝ)) • B)) * A
            - Y n * (D - (A + (1 / (N : ℝ)) • G)) := by
        have hDsplit : Y n * (D - (A + (1 / (N : ℝ)) • G))
            = Y n * D - Y n * (A + (1 / (N : ℝ)) • G) := by rw [mul_sub]
        rw [hDsplit, e1, e2, e3, e4, smul_sub]
        abel
      rw [hkey]
      have b1 : ‖(1 / (N : ℝ)) • (A * P N ^ n * (1 - A) * B * A)‖
          ≤ (1 / (N : ℝ)) * (2 * ((‖B‖ + C) * (1 / (N : ℝ))) * ‖B‖) := by
        rw [norm_smul, Real.norm_of_nonneg hs0.le]
        refine mul_le_mul_of_nonneg_left ?_ hs0.le
        have hin : ‖A * P N ^ n * (1 - A)‖ ≤ 2 * ((‖B‖ + C) * (1 / (N : ℝ))) :=
          le_trans (norm_idem_mul_pow_mul_one_sub_le hA hAn (hP N) n) (by linarith)
        have h1 : ‖A * P N ^ n * (1 - A) * B‖ ≤ 2 * ((‖B‖ + C) * (1 / (N : ℝ))) * ‖B‖ :=
          projection_norm_mul_le hin (le_refl _)
        refine le_trans (projection_norm_mul_le h1 hAn) ?_
        nlinarith [hs0.le, norm_nonneg (A * P N ^ n * (1 - A))]
      have b2 : ‖A * P N ^ n * (P N - (A + (1 / (N : ℝ)) • B)) * A‖
          ≤ C * (1 / (N : ℝ)) ^ 2 := by
        have hmid : ‖A * P N ^ n * (P N - (A + (1 / (N : ℝ)) • B))‖ ≤ 1 * (C * (1 / (N:ℝ)) ^ 2) :=
          projection_norm_mul_le (hAPn n) (by rw [← hCs]; exact hcl)
        refine le_trans (projection_norm_mul_le hmid hAn) ?_
        nlinarith [hs0.le, sq_nonneg (1 / (N : ℝ))]
      have b3 : ‖Y n * (D - (A + (1 / (N : ℝ)) • G))‖ ≤ ‖G‖ ^ 2 * (1 / (N : ℝ)) ^ 2 := by
        refine le_trans (projection_norm_mul_le (hYn1 n) hrho) ?_
        rw [one_mul]
      have htri := norm_sub_le
        ((1 / (N : ℝ)) • (A * P N ^ n * (1 - A) * B * A)
          + A * P N ^ n * (P N - (A + (1 / (N : ℝ)) • B)) * A)
        (Y n * (D - (A + (1 / (N : ℝ)) • G)))
      have htri2 := norm_add_le ((1 / (N : ℝ)) • (A * P N ^ n * (1 - A) * B * A))
        (A * P N ^ n * (P N - (A + (1 / (N : ℝ)) • B)) * A)
      rw [heps]
      nlinarith [hs0.le]
    have hmain := norm_sub_mul_pow_le (Y := Y) (D := D) (A := A) (M := Real.exp ‖G‖)
      (eps := eps) hY0 N hDpow hrec heps0
    have hDN : A * D ^ N = A * exp G := by
      rw [hD, idem_mul_exp_pow_self hA hAG hGA hN1, ← mul_assoc, hA]
    rw [hDN] at hmain
    have hsand : ‖P N ^ N - Y N‖ ≤ 4 * ‖P N - A‖ := by
      simp only [hY]
      exact norm_pow_sub_sandwich_le hA hAn (hP N) hN1
    have htri : ‖P N ^ N - A * exp G‖ ≤ ‖P N ^ N - Y N‖ + ‖Y N - A * exp G‖ := by
      have h := norm_add_le (P N ^ N - Y N) (Y N - A * exp G)
      simpa using h
    have hNeps : (N : ℝ) * eps * Real.exp ‖G‖
        = ((2 * (‖B‖ + C) * ‖B‖ + C + ‖G‖ ^ 2) * Real.exp ‖G‖) / (N : ℝ) := by
      rw [heps]
      field_simp
    rw [hNeps] at hmain
    have hEN : 4 * ‖P N - A‖ ≤ (4 * (‖B‖ + C)) / (N : ℝ) := by
      rw [le_div_iff₀ hNR]
      have hmul := mul_le_mul_of_nonneg_right hE hNR.le
      have hclear : (‖B‖ + C) * (1 / (N : ℝ)) * (N : ℝ) = ‖B‖ + C := by field_simp
      rw [hclear] at hmul
      nlinarith [hmul]
    rw [hK, add_div]
    linarith
  refine squeeze_zero' (g := fun N : ℕ ↦ K / (N : ℝ)) ?_ hbound ?_
  · filter_upwards with N
    exact norm_nonneg _
  · have h := tendsto_one_div_atTop_nhds_zero_nat.const_mul K
    simpa only [div_eq_mul_inv, one_mul, mul_zero] using h

end Coalescent

end Rhone
