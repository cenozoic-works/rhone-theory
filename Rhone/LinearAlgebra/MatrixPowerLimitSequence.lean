/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.LinearAlgebra.MatrixPowerLimit

/-! # Powers of matrices close to the identity along a sequence of exponents -/

@[expose] public section

open Filter Topology Asymptotics NormedSpace

section NormedAlgebra

variable {𝔸 : Type*} [NormedRing 𝔸] [NormOneClass 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

theorem Rhone.LinearAlgebra.tendsto_pow_exp_of_mul_tendsto {A : ℕ → 𝔸} {c : ℕ → ℝ} {Q : 𝔸}
    {n : ℕ → ℕ} (hc : ∀ᶠ m in atTop, 0 < c m) (hc0 : Tendsto c atTop (𝓝 0))
    (hA : (fun m => A m - 1 - c m • Q) =o[atTop] c) {t : ℝ}
    (hn : Tendsto (fun m => (n m : ℝ) * c m) atTop (𝓝 t)) :
    Tendsto (fun m => A m ^ n m) atTop (𝓝 (exp (t • Q))) := by
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  have hB : (fun m => exp (c m • Q) - 1 - c m • Q) =o[atTop] c := by
    have hd := (hasDerivAt_exp_smul_const (𝕂 := ℝ) Q (0 : ℝ)).isLittleO.comp_tendsto hc0
    simpa [Function.comp_def] using hd
  have hAB : (fun m => A m - exp (c m • Q)) =o[atTop] c :=
    (hA.sub hB).congr_left fun m => by abel
  have hnorm : ∀ {F : ℕ → 𝔸}, (fun m => F m - 1 - c m • Q) =o[atTop] c →
      ∀ᶠ m in atTop, ‖F m‖ ≤ 1 + c m * (‖Q‖ + 1) := by
    intro F hF
    filter_upwards [hF.bound zero_lt_one, hc] with m hm hcm
    have e : F m = (F m - 1 - c m • Q) + 1 + c m • Q := by abel
    have h1 : ‖F m‖ ≤ ‖F m - 1 - c m • Q‖ + ‖(1 : 𝔸)‖ + ‖c m • Q‖ := by
      conv_lhs => rw [e]
      exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    rw [norm_one, norm_smul, Real.norm_of_nonneg hcm.le] at h1
    rw [Real.norm_of_nonneg hcm.le, one_mul] at hm
    linarith
  have hbdd : ∀ᶠ m in atTop, (n m : ℝ) * c m ≤ |t| + 1 := by
    have h1 : t < |t| + 1 := lt_of_le_of_lt (le_abs_self t) (lt_add_one _)
    filter_upwards [hn.eventually (Iio_mem_nhds h1)] with m hm
    exact le_of_lt (Set.mem_Iio.1 hm)
  have hdiff : Tendsto (fun m => A m ^ n m - exp (c m • Q) ^ n m) atTop (𝓝 0) := by
    have hlim : Tendsto (fun m => (|t| + 1) * Real.exp ((|t| + 1) * (‖Q‖ + 1)) *
        (‖A m - exp (c m • Q)‖ / c m)) atTop (𝓝 0) := by
      have := (hAB.norm_left.tendsto_div_nhds_zero).const_mul
        ((|t| + 1) * Real.exp ((|t| + 1) * (‖Q‖ + 1)))
      simpa using this
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [hnorm hA, hnorm hB, hc, hbdd] with m hAm hBm hcm hb
    have hQ : 0 ≤ ‖Q‖ + 1 := by positivity
    have hR1 : 1 ≤ 1 + c m * (‖Q‖ + 1) := le_add_of_nonneg_right (mul_nonneg hcm.le hQ)
    have hRk : (1 + c m * (‖Q‖ + 1)) ^ n m ≤ Real.exp ((|t| + 1) * (‖Q‖ + 1)) := by
      have h1 : 1 + c m * (‖Q‖ + 1) ≤ Real.exp (c m * (‖Q‖ + 1)) := by
        linarith [Real.add_one_le_exp (c m * (‖Q‖ + 1))]
      calc (1 + c m * (‖Q‖ + 1)) ^ n m
          ≤ Real.exp (c m * (‖Q‖ + 1)) ^ n m :=
            pow_le_pow_left₀ (zero_le_one.trans hR1) h1 _
        _ = Real.exp ((n m : ℝ) * (c m * (‖Q‖ + 1))) := (Real.exp_nat_mul _ _).symm
        _ ≤ Real.exp ((|t| + 1) * (‖Q‖ + 1)) := by
            refine Real.exp_le_exp.2 ?_
            nlinarith
    have hx : 0 ≤ ‖A m - exp (c m • Q)‖ := norm_nonneg _
    have hnc : (n m : ℝ) ≤ (|t| + 1) / c m := (le_div_iff₀ hcm).2 (by linarith)
    calc ‖A m ^ n m - exp (c m • Q) ^ n m‖
        ≤ n m * (1 + c m * (‖Q‖ + 1)) ^ n m * ‖A m - exp (c m • Q)‖ :=
          Rhone.LinearAlgebra.norm_pow_sub_pow_le hR1 hAm hBm _
      _ ≤ (|t| + 1) / c m * Real.exp ((|t| + 1) * (‖Q‖ + 1)) * ‖A m - exp (c m • Q)‖ := by
          gcongr
      _ = (|t| + 1) * Real.exp ((|t| + 1) * (‖Q‖ + 1)) * (‖A m - exp (c m • Q)‖ / c m) := by
          field_simp
  have hBlim : Tendsto (fun m => exp (c m • Q) ^ n m) atTop (𝓝 (exp (t • Q))) := by
    have hcont : Continuous fun u : ℝ => exp (u • Q) :=
      (exp_continuous (𝔸 := 𝔸)).comp (continuous_id.smul continuous_const)
    have h := (hcont.tendsto t).comp hn
    refine h.congr fun m => ?_
    simp only [Function.comp_def]
    rw [← exp_nsmul, mul_smul, Nat.cast_smul_eq_nsmul]
  have h := hdiff.add hBlim
  simpa using h

end NormedAlgebra

theorem Rhone.LinearAlgebra.tendsto_pow_exp_of_mul_tendsto_matrix_apply {S : Type*}
    [Fintype S] [DecidableEq S] {A : ℕ → Matrix S S ℝ} {c : ℕ → ℝ} {Q : Matrix S S ℝ} {n : ℕ → ℕ}
    (hc : ∀ᶠ m in atTop, 0 < c m) (hc0 : Tendsto c atTop (𝓝 0))
    (hA : ∀ x y, (fun m => A m x y - (1 : Matrix S S ℝ) x y - c m * Q x y) =o[atTop] c)
    {t : ℝ} (hn : Tendsto (fun m => (n m : ℝ) * c m) atTop (𝓝 t)) (x y : S) :
    Tendsto (fun m => (A m ^ n m) x y) atTop (𝓝 (exp (t • Q) x y)) := by
  open scoped Matrix.Norms.Operator in
  have : Nonempty S := ⟨x⟩
  have hA' : (fun m => A m - 1 - c m • Q) =o[atTop] c := by
    have hsum : ∀ m, A m - 1 - c m • Q =
        ∑ i, ∑ j, (A m i j - (1 : Matrix S S ℝ) i j - c m * Q i j) •
          Matrix.single i j (1 : ℝ) := by
      intro m
      rw [Matrix.matrix_eq_sum_single (A m - 1 - c m • Q)]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
      simp [Matrix.sub_apply, Matrix.smul_apply]
    simp only [hsum]
    refine IsLittleO.fun_sum fun i _ => IsLittleO.fun_sum fun j _ => ?_
    refine IsLittleO.of_norm_left ?_
    simp only [norm_smul]
    exact ((hA i j).norm_left.const_mul_left ‖Matrix.single i j (1 : ℝ)‖).congr_left
      fun m => mul_comm _ _
  have h := Rhone.LinearAlgebra.tendsto_pow_exp_of_mul_tendsto hc hc0 hA' hn
  exact ((LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ x y)).continuous.tendsto
    _).comp h
