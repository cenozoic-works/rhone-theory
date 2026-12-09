/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.TajimaD.KingmanTajimaMeanSign
public import Rhone.Statistics.SiteFrequencySpectrum.KingmanSiteSectorCoefficients
public import Rhone.Statistics.TajimaD.KingmanTajimaSectorMean
public import Rhone.Statistics.TajimaD.FourSectorBracket
public import Rhone.Statistics.TajimaD.StructuredTajimaExpectation

/-!
# Complete random-denominator expectation theory for constant-size Kingman Tajima's `D`

The expectation of Tajima's `D` under the marked Kingman law `markedKingmanLaw n θ`
(`D = 0` on `S = 0`, retaining the random
denominator `√(e₁ S + e₂ S(S - 1))` on `S > 0`):

1. **Exact random-denominator series and computable error bound** for every `n ≥ 4`, `θ ≥ 0`
   (from `Rhone.Statistics.SiteFrequencySpectrum.KingmanSiteSectorCoefficients`).
2. **Exact strict negativity** `E[D] < 0` for every `n ≥ 4`, `θ > 0` despite exact zero numerator
   mean `E[π - S / a_n] = 0` (from `Rhone.Statistics.TajimaD.KingmanTajimaMeanSign` and `TajimaDNumerator`).
3. **Quantitative small-mutation approximate-zero theorem**: for every `n ≥ 4` and `θ ≥ 0`,
   `|E[D]| ≤ kingmanTajimaTailConstant n * tajimaA1 n * θ`, whence `E[D] → 0` as `θ → 0⁺`,
   together with a `θ`-uniform global bound `|E[D]| ≤ C_n * U_n` valid for all `θ ≥ 0`.
4. **Certified rational interval** at `n = 4`, `θ = 1`
   (from `Rhone.Statistics.TajimaD.FourSectorBracket`).

Source: tajima1989, pp. 585–590, eqs. (28)–(38) and Table 1; watterson1975, p. 258,
eqs. (1.4a)–(1.5a); durrett2008, sec. 2.4.1, eq. (2.30), pp. 65–67.
-/

@[expose] public section

namespace Rhone.Statistics.KingmanTajimaExpectation

open MeasureTheory Finset Filter Topology Coalescent
open Rhone.Statistics
open scoped NNReal

private theorem kingmanBranchPairWeight_le_max {n : ℕ} (hn : 2 ≤ n) (B : Finset (Fin n)) :
    kingmanBranchPairWeight n B ≤ (n : ℝ) / (2 * (n - 1)) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (0 : ℝ) < n := by linarith
  have h2 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  unfold kingmanBranchPairWeight
  apply (div_le_div_iff₀ (mul_pos h1 h2) (mul_pos (by norm_num) h2)).2
  have h : 2 * (B.card : ℝ) * (n - B.card) * 2 ≤ (n : ℝ) * n := by
    nlinarith [sq_nonneg (2 * (B.card : ℝ) - n)]
  calc
    _ = (2 * (B.card : ℝ) * (n - B.card) * 2) * (n - 1) := by ring
    _ ≤ ((n : ℝ) * n) * (n - 1) := mul_le_mul_of_nonneg_right h h2.le
    _ = _ := by ring

private theorem norm_numerator_le_const_mul_seg {n : ℕ} (hn : 2 ≤ n)
    (x : KingmanMutationHistory n × (KingmanMutationBranch n → ℕ)) :
    ‖markedKingmanTajimaNumerator n x‖ ≤
      max ((n : ℝ) / (2 * (n - 1))) (tajimaA1 n : ℝ)⁻¹ * markedKingmanSegregating n x := by
  have hs : 0 ≤ markedKingmanSegregating n x := by
    unfold markedKingmanSegregating
    exact Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hpi_le : markedKingmanPi n x ≤
      ((n : ℝ) / (2 * (n - 1))) * markedKingmanSegregating n x := by
    unfold markedKingmanPi markedKingmanSegregating
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_right (kingmanBranchPairWeight_le_max hn b.2) (Nat.cast_nonneg _)
  rw [Real.norm_eq_abs, abs_le]
  unfold markedKingmanTajimaNumerator
  constructor
  · have h1 := markedKingmanPi_nonneg hn x
    have hw : markedKingmanWatterson n x =
        (tajimaA1 n : ℝ)⁻¹ * markedKingmanSegregating n x := by
      rw [markedKingmanWatterson, div_eq_mul_inv, mul_comm]
    have h2 := mul_le_mul_of_nonneg_right
      (le_max_right ((n : ℝ) / (2 * (n - 1))) (tajimaA1 n : ℝ)⁻¹) hs
    linarith
  · have hw_nonneg : 0 ≤ markedKingmanWatterson n x :=
      div_nonneg hs (tajimaA1_real_pos hn).le
    have h2 := mul_le_mul_of_nonneg_right
      (le_max_left ((n : ℝ) / (2 * (n - 1))) (tajimaA1 n : ℝ)⁻¹) hs
    linarith

/-- Explicit linear-in-`θ` quantitative bound on the mean of standardized Tajima's `D` under the
actual marked Kingman law: `|E[D]| ≤ kingmanTajimaTailConstant n * tajimaA1 n * θ`. -/
theorem markedKingman_tajimaD_abs_mean_le_linear {n : ℕ} (hn : 4 ≤ n) (θ : ℝ≥0) :
    |∫ x, markedKingmanTajimaD n x ∂markedKingmanLaw n θ| ≤
      kingmanTajimaTailConstant n * (tajimaA1 n : ℝ) * (θ : ℝ) := by
  have hn₂ : 2 ≤ n := by omega
  have h1 : |∫ x, markedKingmanTajimaD n x ∂markedKingmanLaw n θ| ≤
      ∫ x, ‖markedKingmanTajimaD n x‖ ∂markedKingmanLaw n θ := by
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_integral_norm _
  have h2 : (∫ x, ‖markedKingmanTajimaD n x‖ ∂markedKingmanLaw n θ) ≤
      ∫ x, kingmanTajimaTailConstant n * markedKingmanSegregating n x ∂markedKingmanLaw n θ :=
    integral_mono (integrable_markedKingmanTajimaD hn θ).norm
      ((integrable_markedKingmanSegregating n θ).const_mul _) (norm_markedKingmanTajimaD_le hn)
  rw [integral_const_mul, markedKingmanSegregating_mean hn₂ θ] at h2
  calc
    |∫ x, markedKingmanTajimaD n x ∂markedKingmanLaw n θ| ≤
        kingmanTajimaTailConstant n * ((θ : ℝ) * (tajimaA1 n : ℝ)) := h1.trans h2
    _ = kingmanTajimaTailConstant n * (tajimaA1 n : ℝ) * (θ : ℝ) := by ring

/-- Quantitative small-mutation limit: for every sample size `n ≥ 4`, the exact random-denominator
mean of Tajima's `D` converges to `0` as `θ → 0⁺`, rigorously substantiating Tajima's (1989)
approximate-zero observation in the weak-mutation regime. -/
theorem markedKingman_tajimaD_tendsto_zero_at_zero {n : ℕ} (hn : 4 ≤ n) :
    Tendsto (fun θ : ℝ≥0 => ∫ x, markedKingmanTajimaD n x ∂markedKingmanLaw n θ)
      (𝓝 (0 : ℝ≥0)) (𝓝 0) := by
  let K : ℝ := kingmanTajimaTailConstant n * (tajimaA1 n : ℝ)
  have hbound : Tendsto (fun θ : ℝ≥0 => K * (θ : ℝ)) (𝓝 (0 : ℝ≥0)) (𝓝 0) := by
    have hcoe : Tendsto (fun θ : ℝ≥0 => (θ : ℝ)) (𝓝 (0 : ℝ≥0)) (𝓝 0) :=
      NNReal.continuous_coe.tendsto 0
    simpa [mul_zero] using hcoe.const_mul K
  refine squeeze_zero_norm (a := fun θ : ℝ≥0 => K * (θ : ℝ)) (fun θ => ?_) hbound
  rw [Real.norm_eq_abs]
  exact markedKingman_tajimaD_abs_mean_le_linear hn θ

/-- Explicit `θ`-uniform global constant bounding `|markedKingmanTajimaD n x|` pointwise and
`|E[D]|` uniformly for all `θ ≥ 0`. -/
noncomputable def kingmanTajimaUniformBound (n : ℕ) : ℝ :=
  max ((n : ℝ) / (2 * (n - 1))) (tajimaA1 n : ℝ)⁻¹ *
    (Real.sqrt (min (tajimaE1 n : ℝ) ((tajimaE2 n : ℝ) / 2)))⁻¹

theorem norm_markedKingmanTajimaD_le_uniform {n : ℕ} (hn : 4 ≤ n)
    (x : KingmanMutationHistory n × (KingmanMutationBranch n → ℕ)) :
    ‖markedKingmanTajimaD n x‖ ≤ kingmanTajimaUniformBound n := by
  have hn₂ : 2 ≤ n := by omega
  let s : ℕ := ∑ b, x.2 b
  have hs : (s : ℝ) = markedKingmanSegregating n x := by
    simp only [s, markedKingmanSegregating, Nat.cast_sum]
  have hD : markedKingmanTajimaD n x =
      markedKingmanTajimaNumerator n x * inverseDenominator n s := by
    rw [markedKingmanTajimaD_eq, markedKingmanTajimaVarianceEstimate_eq, ← hs,
      inverseDenominator, div_eq_mul_inv]
  have hC : 0 ≤ max ((n : ℝ) / (2 * (n - 1))) (tajimaA1 n : ℝ)⁻¹ :=
    le_max_of_le_right (inv_nonneg.mpr (tajimaA1_real_pos hn₂).le)
  rw [hD, norm_mul]
  calc
    ‖markedKingmanTajimaNumerator n x‖ * ‖inverseDenominator n s‖ ≤
        (max ((n : ℝ) / (2 * (n - 1))) (tajimaA1 n : ℝ)⁻¹ * (s : ℝ)) *
          ‖inverseDenominator n s‖ := by
      rw [hs]
      exact mul_le_mul_of_nonneg_right (norm_numerator_le_const_mul_seg hn₂ x) (norm_nonneg _)
    _ = max ((n : ℝ) / (2 * (n - 1))) (tajimaA1 n : ℝ)⁻¹ *
          ((s : ℝ) * ‖inverseDenominator n s‖) := by ring
    _ ≤ kingmanTajimaUniformBound n :=
      mul_le_mul_of_nonneg_left
        (StructuredTajimaExpectation.inverseDenominator_scaled_bound hn s) hC

/-- Uniform-in-`θ` bound on the random-denominator mean of Tajima's `D`. -/
theorem markedKingman_tajimaD_abs_mean_le_uniform {n : ℕ} (hn : 4 ≤ n) (θ : ℝ≥0) :
    |∫ x, markedKingmanTajimaD n x ∂markedKingmanLaw n θ| ≤ kingmanTajimaUniformBound n := by
  rw [← Real.norm_eq_abs]
  have h1 := norm_integral_le_integral_norm (f := markedKingmanTajimaD n)
    (μ := markedKingmanLaw n θ)
  have h2 : (∫ x, ‖markedKingmanTajimaD n x‖ ∂markedKingmanLaw n θ) ≤
      ∫ _x, kingmanTajimaUniformBound n ∂markedKingmanLaw n θ :=
    integral_mono (integrable_markedKingmanTajimaD hn θ).norm (integrable_const _)
      (norm_markedKingmanTajimaD_le_uniform hn)
  simp only [integral_const, probReal_univ, one_smul] at h2
  exact h1.trans h2

/-- **Main theorem (expectation of Tajima's `D` under the Kingman coalescent)**:
Complete characterization of the expectation of Tajima's `D` under the constant-size marked
Kingman coalescent with infinite-sites mutation, retaining the random denominator:
1. Degeneracy `D = 0` for `n ∈ {2, 3}` and `S = 0`;
2. Exact zero numerator mean `E[π - S / a_n] = 0` and exact variance-estimate mean
   `c₁ θ + c₂ θ²` for every `n ≥ 2`, `θ ≥ 0`;
3. Exact computable site-sector series `HasSum` and explicit finite-truncation error bound for
   every `n ≥ 4`, `θ ≥ 0`, `M : ℕ`;
4. Exact strict negativity `E[D] < 0` for every `n ≥ 4`, `θ > 0` (refuting literal `E[D] = 0`);
5. Quantitative small-mutation bound `|E[D]| ≤ kingmanTajimaTailConstant n * tajimaA1 n * θ`
   with `E[D] → 0` as `θ → 0⁺`, plus a `θ`-uniform global bound;
6. Certified rational interval for `n = 4`, `θ = 1`. -/
theorem markedKingman_tajimaD_complete_characterization :
    (∀ π S, tajimaD 2 π S = 0 ∧ tajimaD 3 π S = 0) ∧
    (∀ n : ℕ, ∀ π, tajimaD n π 0 = 0) ∧
    (∀ {n : ℕ}, 2 ≤ n → ∀ θ : ℝ≥0,
      (∫ x, markedKingmanTajimaNumerator n x ∂markedKingmanLaw n θ) = 0 ∧
      (∫ x, markedKingmanTajimaVarianceEstimate n x ∂markedKingmanLaw n θ) =
        (tajimaC1 n : ℝ) * θ + (tajimaC2 n : ℝ) * (θ : ℝ) ^ 2) ∧
    (∀ {n : ℕ}, 4 ≤ n → ∀ θ : ℝ≥0,
      HasSum (fun s => kingmanTajimaCenteredCoeff n θ s / Real.sqrt (tajimaVarianceEstimate n s))
        (∫ x, markedKingmanTajimaD n x ∂markedKingmanLaw n θ) ∧
      (∀ M : ℕ,
        ‖(∫ x, markedKingmanTajimaD n x ∂markedKingmanLaw n θ) -
          ∑ s ∈ range (M + 1), kingmanTajimaCenteredCoeff n θ s /
            Real.sqrt (tajimaVarianceEstimate n s)‖ ≤
          kingmanTajimaTailConstant n * ((θ : ℝ) * (tajimaA1 n : ℝ) -
            ∑ s ∈ range (M + 1), (s : ℝ) * kingmanSegregatingCoeff θ (n - 1) s)) ∧
      |∫ x, markedKingmanTajimaD n x ∂markedKingmanLaw n θ| ≤
        kingmanTajimaTailConstant n * (tajimaA1 n : ℝ) * (θ : ℝ) ∧
      |∫ x, markedKingmanTajimaD n x ∂markedKingmanLaw n θ| ≤
        kingmanTajimaUniformBound n) ∧
    (∀ {n : ℕ}, 4 ≤ n → ∀ θ : ℝ≥0, 0 < θ →
      (∫ x, markedKingmanTajimaD n x ∂markedKingmanLaw n θ) < 0) ∧
    (∀ {n : ℕ}, 4 ≤ n →
      Tendsto (fun θ : ℝ≥0 => ∫ x, markedKingmanTajimaD n x ∂markedKingmanLaw n θ)
        (𝓝 (0 : ℝ≥0)) (𝓝 0)) ∧
    (∫ x, markedKingmanTajimaD 4 x ∂markedKingmanLaw 4 1) ∈
      Set.Icc (-(1109367172437024595680499546947 : ℝ) / 10 ^ 32)
        (-(1109367172437024595680499546713 : ℝ) / 10 ^ 32) := by
  refine ⟨fun π S => ⟨tajimaD_two π S, tajimaD_three π S⟩,
    fun n π => tajimaD_zero_segregating n π,
    fun hn θ => ⟨markedKingmanTajimaNumerator_mean hn θ,
      markedKingmanTajimaVarianceEstimate_mean hn θ⟩,
    fun hn θ => ⟨markedKingman_tajimaD_exact_coefficient_series hn θ,
      fun M => markedKingman_tajimaD_exact_coefficient_error hn θ M,
      markedKingman_tajimaD_abs_mean_le_linear hn θ,
      markedKingman_tajimaD_abs_mean_le_uniform hn θ⟩,
    fun hn θ hθ => markedKingman_tajimaD_integral_neg hn θ hθ,
    fun hn => markedKingman_tajimaD_tendsto_zero_at_zero hn,
    markedKingman_four_unit_tajimaD_mean_bracket⟩

end Rhone.Statistics.KingmanTajimaExpectation
