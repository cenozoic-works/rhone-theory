/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.LambdaPartitionChain
public import Rhone.Coalescent.VariableSizeClock
public import Rhone.MarkovChain.FiniteDimLaw
public import Rhone.MarkovChain.PathConvergence.HalfLineJ1BorelEquality
public import Rhone.MarkovChain.PathConvergence.HalfLineJ1JumpSupport
public import Rhone.MarkovChain.PathConvergence.HalfLineJ1ModulusTightness
public import Rhone.MarkovChain.PathConvergence.HalfLineJ1WeakCompactness
public import Rhone.MarkovChain.PathConvergence.IntegerGridSeparatedMesh
public import Rhone.MarkovChain.Semigroup
public import Rhone.MarkovChain.PathConvergence.SkorokhodModulusCompactness
public import Rhone.MarkovChain.PathConvergence.SkorokhodTightFDD
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-!
# Inhomogeneous coarsening chains and Skorokhod J1 convergence to time-changed coalescents

Source: freund2020, sec. 2, pp. 3–7; ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/

@[expose] public section

namespace Rhone.Coalescent

open Finset Filter Topology MeasureTheory ProbabilityTheory NormedSpace Rhone.MarkovChain
open External.RandomTrees.Skorokhod
open scoped ENNReal NNReal

section MonoidProducts

/-- Left-to-right inhomogeneous product `P a * P (a + 1) * ... * P (a + m - 1)`. -/
def matProd {𝔸 : Type*} [Monoid 𝔸] (P : ℕ → 𝔸) (a : ℕ) : ℕ → 𝔸
  | 0 => 1
  | m + 1 => matProd P a m * P (a + m)

theorem matProd_zero {𝔸 : Type*} [Monoid 𝔸] (P : ℕ → 𝔸) (a : ℕ) : matProd P a 0 = 1 := rfl

theorem matProd_succ {𝔸 : Type*} [Monoid 𝔸] (P : ℕ → 𝔸) (a m : ℕ) :
    matProd P a (m + 1) = matProd P a m * P (a + m) := rfl

theorem matProd_add {𝔸 : Type*} [Monoid 𝔸] (P : ℕ → 𝔸) (a m k : ℕ) :
    matProd P a (m + k) = matProd P a m * matProd P (a + m) k := by
  induction k with
  | zero => simp [matProd]
  | succ k ih =>
    rw [← Nat.add_assoc, matProd_succ, matProd_succ, ih, mul_assoc, Nat.add_assoc]

end MonoidProducts

section MatrixProducts

variable {𝔸 : Type*} [NormedRing 𝔸] [NormOneClass 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

omit [NormOneClass 𝔸] in
theorem matProd_exp_smul (h : ℕ → ℝ) (Q : 𝔸) (a m : ℕ) :
    matProd (fun k => exp (h k • Q)) a m = exp ((∑ k ∈ Ico a (a + m), h k) • Q) := by
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  induction m with
  | zero => simp [matProd]
  | succ m ih =>
    rw [matProd_succ, ih, show a + (m + 1) = (a + m) + 1 by omega,
      Finset.sum_Ico_succ_top (by omega), add_smul,
      exp_add_of_commute (((Commute.refl Q).smul_left _).smul_right _)]

omit [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] in
theorem norm_matProd_le {P : ℕ → 𝔸} {γ : ℕ → ℝ} {a m : ℕ}
    (hγ : ∀ k ∈ Ico a (a + m), ‖P k‖ ≤ γ k) :
    ‖matProd P a m‖ ≤ ∏ k ∈ Ico a (a + m), γ k := by
  induction m with
  | zero => simp [matProd]
  | succ m ih =>
    have hprev : ∀ k ∈ Ico a (a + m), ‖P k‖ ≤ γ k := fun k hk =>
      hγ k (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hk).1, by
        have := (Finset.mem_Ico.mp hk).2; omega⟩)
    have hlast : ‖P (a + m)‖ ≤ γ (a + m) :=
      hγ (a + m) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    have hnn : 0 ≤ ∏ k ∈ Ico a (a + m), γ k :=
      Finset.prod_nonneg fun k hk => (norm_nonneg _).trans (hprev k hk)
    rw [matProd_succ, show a + (m + 1) = (a + m) + 1 by omega,
      Finset.prod_Ico_succ_top (by omega)]
    exact (norm_mul_le _ _).trans (mul_le_mul (ih hprev) hlast (norm_nonneg _) hnn)

omit [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] in
theorem norm_matProd_sub_le {A B : ℕ → 𝔸} {γ : ℕ → ℝ} {a m : ℕ}
    (hA : ∀ k ∈ Ico a (a + m), ‖A k‖ ≤ γ k)
    (hB : ∀ k ∈ Ico a (a + m), ‖B k‖ ≤ γ k)
    (h1 : ∀ k ∈ Ico a (a + m), 1 ≤ γ k) :
    ‖matProd A a m - matProd B a m‖ ≤
      (∏ k ∈ Ico a (a + m), γ k) * ∑ k ∈ Ico a (a + m), ‖A k - B k‖ := by
  induction m with
  | zero => simp [matProd]
  | succ m ih =>
    have hsub : Ico a (a + m) ⊆ Ico a (a + (m + 1)) := fun k hk =>
      Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hk).1, by
        have := (Finset.mem_Ico.mp hk).2; omega⟩
    have hmem : a + m ∈ Ico a (a + (m + 1)) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hA' := fun k hk => hA k (hsub hk)
    have hB' := fun k hk => hB k (hsub hk)
    have h1' := fun k hk => h1 k (hsub hk)
    have hprod_nn : 0 ≤ ∏ k ∈ Ico a (a + m), γ k :=
      Finset.prod_nonneg fun k hk => zero_le_one.trans (h1' k hk)
    have hlast1 : 1 ≤ γ (a + m) := h1 (a + m) hmem
    have hlastA : ‖A (a + m)‖ ≤ γ (a + m) := hA (a + m) hmem
    have hdecomp : matProd A a (m + 1) - matProd B a (m + 1) =
        (matProd A a m - matProd B a m) * A (a + m) +
          matProd B a m * (A (a + m) - B (a + m)) := by
      rw [matProd_succ, matProd_succ]
      noncomm_ring
    have h1term : ‖(matProd A a m - matProd B a m) * A (a + m)‖ ≤
        (∏ k ∈ Ico a (a + m), γ k) * γ (a + m) * ∑ k ∈ Ico a (a + m), ‖A k - B k‖ := by
      calc ‖(matProd A a m - matProd B a m) * A (a + m)‖
          ≤ ‖matProd A a m - matProd B a m‖ * ‖A (a + m)‖ := norm_mul_le _ _
        _ ≤ ((∏ k ∈ Ico a (a + m), γ k) * ∑ k ∈ Ico a (a + m), ‖A k - B k‖) * γ (a + m) :=
            mul_le_mul (ih hA' hB' h1') hlastA (norm_nonneg _)
              (mul_nonneg hprod_nn (Finset.sum_nonneg fun _ _ => norm_nonneg _))
        _ = (∏ k ∈ Ico a (a + m), γ k) * γ (a + m) * ∑ k ∈ Ico a (a + m), ‖A k - B k‖ := by ring
    have h2term : ‖matProd B a m * (A (a + m) - B (a + m))‖ ≤
        (∏ k ∈ Ico a (a + m), γ k) * γ (a + m) * ‖A (a + m) - B (a + m)‖ := by
      calc ‖matProd B a m * (A (a + m) - B (a + m))‖
          ≤ ‖matProd B a m‖ * ‖A (a + m) - B (a + m)‖ := norm_mul_le _ _
        _ ≤ (∏ k ∈ Ico a (a + m), γ k) * ‖A (a + m) - B (a + m)‖ :=
            mul_le_mul_of_nonneg_right (norm_matProd_le hB') (norm_nonneg _)
        _ ≤ ((∏ k ∈ Ico a (a + m), γ k) * γ (a + m)) * ‖A (a + m) - B (a + m)‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            exact le_mul_of_one_le_right hprod_nn hlast1
    rw [hdecomp, show a + (m + 1) = (a + m) + 1 by omega,
      Finset.prod_Ico_succ_top (by omega), Finset.sum_Ico_succ_top (by omega), mul_add]
    exact (norm_add_le _ _).trans (add_le_add h1term h2term)

private theorem hasSum_real_exp_series (x : ℝ) :
    HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) * x ^ n) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  simpa only [smul_eq_mul] using exp_series_hasSum_exp' (𝕂 := ℝ) x

omit [NormOneClass 𝔸] in
theorem norm_exp_sub_one_sub_le (X : 𝔸) :
    ‖exp X - 1 - X‖ ≤ ‖X‖ ^ 2 * Real.exp ‖X‖ := by
  have hsum : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • X ^ n) (exp X) :=
    exp_series_hasSum_exp' (𝕂 := ℝ) X
  have hshift : HasSum (fun k : ℕ => (((k + 2).factorial : ℝ)⁻¹) • X ^ (k + 2))
      (exp X - ∑ i ∈ range 2, ((i.factorial : ℝ)⁻¹) • X ^ i) :=
    (hasSum_nat_add_iff' 2).2 hsum
  have hinit : ∑ i ∈ range 2, ((i.factorial : ℝ)⁻¹) • X ^ i = 1 + X := by
    simp [Finset.sum_range_succ]
  rw [hinit, ← sub_sub] at hshift
  have hdom : HasSum (fun k : ℕ => ‖X‖ ^ 2 * (((k.factorial : ℝ)⁻¹) * ‖X‖ ^ k))
      (‖X‖ ^ 2 * Real.exp ‖X‖) :=
    (hasSum_real_exp_series ‖X‖).mul_left (‖X‖ ^ 2)
  refine le_of_tendsto_of_tendsto' hshift.tendsto_sum_nat.norm hdom.tendsto_sum_nat fun N => ?_
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have hpow : ‖X ^ (k + 2)‖ ≤ ‖X‖ ^ 2 * ‖X‖ ^ k := by
    calc ‖X ^ (k + 2)‖ ≤ ‖X‖ ^ (k + 2) := norm_pow_le' X (by omega)
      _ = ‖X‖ ^ 2 * ‖X‖ ^ k := by ring
  have hfac : (((k + 2).factorial : ℝ)⁻¹) ≤ ((k.factorial : ℝ)⁻¹) :=
    inv_anti₀ (by positivity) (by exact_mod_cast Nat.factorial_le (by omega))
  calc ((k + 2).factorial : ℝ)⁻¹ * ‖X ^ (k + 2)‖
      ≤ (k.factorial : ℝ)⁻¹ * (‖X‖ ^ 2 * ‖X‖ ^ k) :=
        mul_le_mul hfac hpow (norm_nonneg _) (by positivity)
    _ = ‖X‖ ^ 2 * (((k.factorial : ℝ)⁻¹) * ‖X‖ ^ k) := by ring

theorem norm_exp_le_real_exp (X : 𝔸) : ‖exp X‖ ≤ Real.exp ‖X‖ := by
  have hsum : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • X ^ n) (exp X) :=
    exp_series_hasSum_exp' (𝕂 := ℝ) X
  have hdom : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) * ‖X‖ ^ n) (Real.exp ‖X‖) :=
    hasSum_real_exp_series ‖X‖
  refine le_of_tendsto_of_tendsto' hsum.tendsto_sum_nat.norm hdom.tendsto_sum_nat fun N => ?_
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (norm_pow_le X n) (by positivity)

/-- Inhomogeneous matrix-product convergence to the matrix exponential. -/
theorem tendsto_matProd_exp {P : ℕ → ℕ → 𝔸} {h : ℕ → ℕ → ℝ} {Q : 𝔸} {a b : ℕ → ℕ}
    (hab : ∀ m, a m ≤ b m) (hh : ∀ m k, 0 ≤ h m k) {τ : ℝ}
    (hsum : Tendsto (fun m => ∑ k ∈ Ico (a m) (b m), h m k) atTop (𝓝 τ))
    {η : ℕ → ℝ} (hη0 : Tendsto η atTop (𝓝 0))
    (hmax : ∀ᶠ m in atTop, ∀ k ∈ Ico (a m) (b m), h m k ≤ η m)
    (herr : Tendsto (fun m => ∑ k ∈ Ico (a m) (b m), ‖P m k - 1 - h m k • Q‖) atTop (𝓝 0)) :
    Tendsto (fun m => matProd (P m) (a m) (b m - a m)) atTop (𝓝 (exp (τ • Q))) := by
  let B (m k : ℕ) : 𝔸 := exp (h m k • Q)
  have hBlim : Tendsto (fun m => matProd (B m) (a m) (b m - a m)) atTop (𝓝 (exp (τ • Q))) := by
    have hcont : Continuous fun u : ℝ => exp (u • Q) :=
      continuous_iff_continuousAt.mpr fun u => (hasDerivAt_exp_smul_const (𝕂 := ℝ) Q u).continuousAt
    refine ((hcont.tendsto τ).comp hsum).congr fun m => ?_
    simp only [Function.comp_def, B]
    rw [matProd_exp_smul, Nat.add_sub_of_le (hab m)]
  have hdiff : Tendsto (fun m => matProd (P m) (a m) (b m - a m) -
      matProd (B m) (a m) (b m - a m)) atTop (𝓝 0) := by
    let C : ℝ := Real.exp (‖Q‖ * (|τ| + 1) + 1)
    let Mq : ℝ := ‖Q‖ ^ 2 * Real.exp (‖Q‖)
    have hlim : Tendsto (fun m => C *
        ((∑ k ∈ Ico (a m) (b m), ‖P m k - 1 - h m k • Q‖) +
          η m * Mq * (∑ k ∈ Ico (a m) (b m), h m k))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m => η m * Mq * (∑ k ∈ Ico (a m) (b m), h m k)) atTop (𝓝 0) := by
        simpa using (hη0.mul_const Mq).mul hsum
      simpa using (herr.add h1).const_mul C
    refine squeeze_zero_norm' ?_ hlim
    have hsum_bdd : ∀ᶠ m in atTop, ∑ k ∈ Ico (a m) (b m), h m k ≤ |τ| + 1 :=
      (hsum.eventually (Iio_mem_nhds (lt_of_le_of_lt (le_abs_self τ) (lt_add_one _)))).mono
        fun _ h => le_of_lt h
    have herr_bdd : ∀ᶠ m in atTop, ∑ k ∈ Ico (a m) (b m), ‖P m k - 1 - h m k • Q‖ ≤ 1 :=
      (herr.eventually (Iio_mem_nhds zero_lt_one)).mono fun _ h => le_of_lt h
    have hη_bdd : ∀ᶠ m in atTop, η m ≤ 1 :=
      (hη0.eventually (Iio_mem_nhds zero_lt_one)).mono fun _ h => le_of_lt h
    filter_upwards [hmax, hsum_bdd, herr_bdd, hη_bdd] with m hmaxm hsumb herrb hηb
    let γ (k : ℕ) : ℝ := Real.exp (h m k * ‖Q‖ + ‖P m k - 1 - h m k • Q‖)
    have hA : ∀ k ∈ Ico (a m) (a m + (b m - a m)), ‖P m k‖ ≤ γ k := by
      intro k _
      have heq : P m k = (P m k - 1 - h m k • Q) + (1 + h m k • Q) := by abel
      have hnorm1 : ‖P m k‖ ≤ ‖P m k - 1 - h m k • Q‖ + ‖1 + h m k • Q‖ :=
        (congrArg norm heq).le.trans (norm_add_le _ _)
      have hnorm2 : ‖1 + h m k • Q‖ ≤ 1 + ‖h m k • Q‖ :=
        (norm_add_le (1 : 𝔸) (h m k • Q)).trans (by rw [norm_one])
      have hnorm3 : ‖h m k • Q‖ = h m k * ‖Q‖ := by
        rw [norm_smul, Real.norm_of_nonneg (hh m k)]
      have hexp1 : 1 + (h m k * ‖Q‖ + ‖P m k - 1 - h m k • Q‖) ≤ γ k := by
        linarith [Real.add_one_le_exp (h m k * ‖Q‖ + ‖P m k - 1 - h m k • Q‖)]
      linarith
    have hB : ∀ k ∈ Ico (a m) (a m + (b m - a m)), ‖B m k‖ ≤ γ k := by
      intro k _
      calc ‖B m k‖ ≤ Real.exp ‖h m k • Q‖ := norm_exp_le_real_exp _
        _ = Real.exp (h m k * ‖Q‖) := by rw [norm_smul, Real.norm_of_nonneg (hh m k)]
        _ ≤ γ k := Real.exp_le_exp.mpr (le_add_of_nonneg_right (norm_nonneg _))
    have h1 : ∀ k ∈ Ico (a m) (a m + (b m - a m)), 1 ≤ γ k := fun k _ =>
      Real.one_le_exp (add_nonneg (mul_nonneg (hh m k) (norm_nonneg _)) (norm_nonneg _))
    have hmain := norm_matProd_sub_le hA hB h1
    rw [Nat.add_sub_of_le (hab m)] at hmain
    have hprod : ∏ k ∈ Ico (a m) (b m), γ k ≤ C := by
      rw [← Real.exp_sum, Finset.sum_add_distrib, ← Finset.sum_mul]
      refine Real.exp_le_exp.mpr ?_
      have : (∑ k ∈ Ico (a m) (b m), h m k) * ‖Q‖ ≤ ‖Q‖ * (|τ| + 1) := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left hsumb (norm_nonneg _)
      linarith
    have hsum_step : ∑ k ∈ Ico (a m) (b m), ‖P m k - B m k‖ ≤
        (∑ k ∈ Ico (a m) (b m), ‖P m k - 1 - h m k • Q‖) +
          η m * Mq * ∑ k ∈ Ico (a m) (b m), h m k := by
      have hterm : ∀ k ∈ Ico (a m) (b m), ‖P m k - B m k‖ ≤
          ‖P m k - 1 - h m k • Q‖ + η m * Mq * h m k := by
        intro k hk
        have hkeq : P m k - B m k = (P m k - 1 - h m k • Q) - (B m k - 1 - h m k • Q) := by abel
        have hhk : h m k ≤ η m := hmaxm k hk
        have hhk1 : h m k ≤ 1 := hhk.trans hηb
        have hexp_err : ‖B m k - 1 - h m k • Q‖ ≤ η m * Mq * h m k := by
          have h1' := norm_exp_sub_one_sub_le (h m k • Q)
          rw [norm_smul, Real.norm_of_nonneg (hh m k)] at h1'
          have h2' : Real.exp (h m k * ‖Q‖) ≤ Real.exp ‖Q‖ :=
            Real.exp_le_exp.mpr (by nlinarith [norm_nonneg Q])
          have h3' : (h m k * ‖Q‖) ^ 2 ≤ η m * ‖Q‖ ^ 2 * h m k := by
            have : h m k * h m k ≤ η m * h m k := mul_le_mul_of_nonneg_right hhk (hh m k)
            nlinarith [sq_nonneg ‖Q‖]
          calc ‖B m k - 1 - h m k • Q‖
              ≤ (h m k * ‖Q‖) ^ 2 * Real.exp (h m k * ‖Q‖) := h1'
            _ ≤ (η m * ‖Q‖ ^ 2 * h m k) * Real.exp ‖Q‖ :=
                mul_le_mul h3' h2' (Real.exp_pos _).le
                  (mul_nonneg (mul_nonneg ((hh m k).trans hhk) (sq_nonneg _)) (hh m k))
            _ = η m * Mq * h m k := by dsimp [Mq]; ring
        have hsub_le : ‖P m k - B m k‖ ≤ ‖P m k - 1 - h m k • Q‖ + ‖B m k - 1 - h m k • Q‖ :=
          (congrArg norm hkeq).le.trans (norm_sub_le _ _)
        linarith
      calc ∑ k ∈ Ico (a m) (b m), ‖P m k - B m k‖
          ≤ ∑ k ∈ Ico (a m) (b m), (‖P m k - 1 - h m k • Q‖ + η m * Mq * h m k) :=
            Finset.sum_le_sum hterm
        _ = (∑ k ∈ Ico (a m) (b m), ‖P m k - 1 - h m k • Q‖) +
              η m * Mq * ∑ k ∈ Ico (a m) (b m), h m k := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    exact hmain.trans (mul_le_mul hprod hsum_step (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (by dsimp [C]; positivity))
  simpa using hdiff.add hBlim

end MatrixProducts

section MatrixProductEntrywise

variable {S : Type*} [Fintype S] [DecidableEq S]

theorem tendsto_matProd_exp_matrix_apply {P : ℕ → ℕ → Matrix S S ℝ} {h : ℕ → ℕ → ℝ}
    {Q : Matrix S S ℝ} {a b : ℕ → ℕ} (hab : ∀ m, a m ≤ b m) (hh : ∀ m k, 0 ≤ h m k)
    {τ : ℝ} (hsum : Tendsto (fun m => ∑ k ∈ Ico (a m) (b m), h m k) atTop (𝓝 τ))
    {η : ℕ → ℝ} (hη0 : Tendsto η atTop (𝓝 0))
    (hmax : ∀ᶠ m in atTop, ∀ k ∈ Ico (a m) (b m), h m k ≤ η m)
    (herr : ∀ i j : S, Tendsto
      (fun m => ∑ k ∈ Ico (a m) (b m), |P m k i j - (1 : Matrix S S ℝ) i j - h m k * Q i j|)
      atTop (𝓝 0))
    (x y : S) :
    Tendsto (fun m => matProd (P m) (a m) (b m - a m) x y) atTop (𝓝 (exp (τ • Q) x y)) := by
  open scoped Matrix.Norms.Operator in
  have : Nonempty S := ⟨x⟩
  have herr_op : Tendsto (fun m => ∑ k ∈ Ico (a m) (b m), ‖P m k - 1 - h m k • Q‖)
      atTop (𝓝 0) := by
    have hlim : Tendsto (fun m => ∑ i : S, ∑ j : S, ‖Matrix.single i j (1 : ℝ)‖ *
        ∑ k ∈ Ico (a m) (b m), |P m k i j - (1 : Matrix S S ℝ) i j - h m k * Q i j|)
        atTop (𝓝 0) := by
      have h0 : ∑ _i : S, ∑ _j : S, (0 : ℝ) = 0 := by simp
      rw [← h0]
      exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => by
        simpa using (herr i j).const_mul ‖Matrix.single i j (1 : ℝ)‖
    refine squeeze_zero (fun m => Finset.sum_nonneg fun _ _ => norm_nonneg _) (fun m => ?_) hlim
    have hterm : ∀ k ∈ Ico (a m) (b m), ‖P m k - 1 - h m k • Q‖ ≤
        ∑ i : S, ∑ j : S, ‖Matrix.single i j (1 : ℝ)‖ *
          |P m k i j - (1 : Matrix S S ℝ) i j - h m k * Q i j| := by
      intro k _
      have heq : P m k - 1 - h m k • Q =
          ∑ i : S, ∑ j : S, (P m k i j - (1 : Matrix S S ℝ) i j - h m k * Q i j) •
            Matrix.single i j (1 : ℝ) := by
        rw [Matrix.matrix_eq_sum_single (P m k - 1 - h m k • Q)]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.smul_single, smul_eq_mul, mul_one]
        simp [Matrix.sub_apply, Matrix.smul_apply]
      rw [heq]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_smul, Real.norm_eq_abs, mul_comm]
    calc ∑ k ∈ Ico (a m) (b m), ‖P m k - 1 - h m k • Q‖
        ≤ ∑ k ∈ Ico (a m) (b m), ∑ i : S, ∑ j : S, ‖Matrix.single i j (1 : ℝ)‖ *
            |P m k i j - (1 : Matrix S S ℝ) i j - h m k * Q i j| := Finset.sum_le_sum hterm
      _ = ∑ i : S, ∑ j : S, ‖Matrix.single i j (1 : ℝ)‖ *
            ∑ k ∈ Ico (a m) (b m), |P m k i j - (1 : Matrix S S ℝ) i j - h m k * Q i j| := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
  have hmat := tendsto_matProd_exp hab hh hsum hη0 hmax herr_op
  exact ((LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ x y)).continuous.tendsto
    _).comp hmat

end MatrixProductEntrywise

section InhomFinChain

variable {S : Type*} [Fintype S] [MeasurableSpace S] [DiscreteMeasurableSpace S]

/-- Step-`m` Markov kernel for an inhomogeneous finite chain `C : ℕ → FinChain S`. -/
noncomputable def inhomStepSeq (C : ℕ → FinChain S) (m : ℕ) :
    Kernel ((_ : Iic m) → S) S :=
  (C m).kernel.comap (fun x => x ⟨m, mem_Iic.2 le_rfl⟩) (measurable_pi_apply _)

theorem isMarkovKernel_inhomStepSeq (C : ℕ → FinChain S) (m : ℕ) :
    IsMarkovKernel (inhomStepSeq C m) := by
  unfold inhomStepSeq
  infer_instance

/-- Trajectory kernel of a time-inhomogeneous finite chain starting at step `0`. -/
noncomputable def inhomTraj (C : ℕ → FinChain S) : Kernel S (ℕ → S) :=
  letI : ∀ m, IsMarkovKernel (inhomStepSeq C m) := isMarkovKernel_inhomStepSeq C
  (Kernel.traj (X := fun _ => S) (inhomStepSeq C) 0).comap (fun x _ => x)
    (measurable_pi_iff.2 fun _ => measurable_id)

/-- Path law on `ℕ → S` of a time-inhomogeneous finite chain starting from `x`. -/
noncomputable def inhomPathLaw (C : ℕ → FinChain S) (x : S) : Measure (ℕ → S) :=
  inhomTraj C x

theorem isProbabilityMeasure_inhomPathLaw (C : ℕ → FinChain S) (x : S) :
    IsProbabilityMeasure (inhomPathLaw C x) := by
  have : ∀ m, IsMarkovKernel (inhomStepSeq C m) := isMarkovKernel_inhomStepSeq C
  unfold inhomPathLaw inhomTraj
  infer_instance

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
theorem matProd_finChain_nonneg [DecidableEq S] (C : ℕ → FinChain S) (a m : ℕ) (x y : S) :
    0 ≤ matProd (fun k => (C k).P) a m x y := by
  induction m generalizing y with
  | zero =>
    rw [matProd_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ m ih =>
    rw [matProd_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun z _ => mul_nonneg (ih z) ((C (a + m)).nonneg z y)

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
theorem matProd_finChain_row_sum [DecidableEq S] (C : ℕ → FinChain S) (a m : ℕ) (x : S) :
    ∑ y : S, matProd (fun k => (C k).P) a m x y = 1 := by
  induction m with
  | zero =>
    simp [matProd, Matrix.one_apply]
  | succ m ih =>
    simp_rw [matProd_succ, Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, (C (a + m)).row_sum, mul_one]
    exact ih

private theorem inhomPathLaw_map_eval_zero (C : ℕ → FinChain S) (x : S) :
    (inhomPathLaw C x).map (fun ω => ω 0) = Measure.dirac x := by
  have : ∀ m, IsMarkovKernel (inhomStepSeq C m) := isMarkovKernel_inhomStepSeq C
  have h1 : (inhomPathLaw C x).map (fun ω => ω 0) =
      ((inhomPathLaw C x).map (Preorder.frestrictLe (π := fun _ : ℕ => S) 0)).map
        (fun y => y ⟨0, mem_Iic.2 le_rfl⟩) :=
    (Measure.map_map (measurable_pi_apply (⟨0, mem_Iic.2 le_rfl⟩ : Iic 0))
      (Preorder.measurable_frestrictLe (X := fun _ : ℕ => S) 0)).symm
  rw [h1]
  change ((Kernel.traj (X := fun _ => S) (inhomStepSeq C) 0 (fun _ => x)).map
    (Preorder.frestrictLe (π := fun _ : ℕ => S) 0)).map (fun y => y ⟨0, mem_Iic.2 le_rfl⟩) = _
  rw [Kernel.traj_map_frestrictLe_apply, Kernel.partialTraj_self, Kernel.id_apply]
  exact Measure.map_dirac' (measurable_pi_apply _) _

private theorem inhomPathLaw_setIntegral_eval_succ (C : ℕ → FinChain S) (x : S) (n : ℕ)
    (g : S → ℝ) {B : Set (ℕ → S)}
    (hB : MeasurableSet[Filtration.piLE (X := fun _ : ℕ => S) n] B) :
    ∫ ω in B, g (ω (n + 1)) ∂inhomPathLaw C x =
      ∫ ω in B, (C n).expect g (ω n) ∂inhomPathLaw C x := by
  have : ∀ m, IsMarkovKernel (inhomStepSeq C m) := isMarkovKernel_inhomStepSeq C
  have : IsProbabilityMeasure (inhomPathLaw C x) := isProbabilityMeasure_inhomPathLaw C x
  have hint : Integrable (fun ω : ℕ → S => g (ω (n + 1))) (inhomPathLaw C x) :=
    Integrable.of_bound
      ((Measurable.of_discrete (f := g)).comp (measurable_pi_apply (n + 1))).aestronglyMeasurable
      (∑ z, |g z|)
      (Eventually.of_forall fun ω => (Real.norm_eq_abs _).le.trans
        (Finset.single_le_sum (f := fun z => |g z|) (fun _ _ => abs_nonneg _)
          (mem_univ (ω (n + 1)))))
  have hcond : (inhomPathLaw C x)[fun ω => g (ω (n + 1)) | Filtration.piLE n] =ᵐ[inhomPathLaw C x]
      fun ω => (C n).expect g (ω n) := by
    have h := Kernel.condExp_traj (X := fun _ : ℕ => S) (κ := inhomStepSeq C) (Nat.zero_le n)
      (x₀ := fun _ => x) hint
    refine h.trans (Eventually.of_forall fun ω => ?_)
    have hmap := Kernel.map_traj_succ_self (X := fun _ : ℕ => S) (κ := inhomStepSeq C) (a := n)
    have h2 : (Kernel.traj (X := fun _ : ℕ => S) (inhomStepSeq C) n
        (Preorder.frestrictLe (π := fun _ : ℕ => S) n ω)).map (fun y => y (n + 1)) =
        (C n).kernel (ω n) := by
      rw [← Kernel.map_apply _ (measurable_pi_apply _), hmap, inhomStepSeq, Kernel.comap_apply]
      rfl
    calc ∫ y : ℕ → S, g (y (n + 1)) ∂Kernel.traj (X := fun _ : ℕ => S) (inhomStepSeq C) n
            (Preorder.frestrictLe (π := fun _ : ℕ => S) n ω)
        = ∫ y : S, g y ∂((Kernel.traj (X := fun _ : ℕ => S) (inhomStepSeq C) n
            (Preorder.frestrictLe (π := fun _ : ℕ => S) n ω)).map (fun y => y (n + 1))) :=
          (integral_map (measurable_pi_apply _).aemeasurable
            (Measurable.of_discrete (f := g)).aestronglyMeasurable).symm
      _ = ∫ y : S, g y ∂(C n).kernel (ω n) := by rw [h2]
      _ = (C n).expect g (ω n) := (C n).integral_kernel g (ω n)
  rw [← setIntegral_condExp (Filtration.piLE.le n) hint hB]
  exact setIntegral_congr_ae ((Filtration.piLE.le n) B hB) (hcond.mono fun _ h _ => h)

theorem inhomPathLaw_real_cylinder [DecidableEq S] (C : ℕ → FinChain S) (x : S) (z : ℕ → S)
    (n : ℕ) :
    (inhomPathLaw C x).real {ω | ∀ i ≤ n, ω i = z i} =
      (if x = z 0 then 1 else 0) * ∏ i ∈ range n, (C i).P (z i) (z (i + 1)) := by
  have : IsProbabilityMeasure (inhomPathLaw C x) := isProbabilityMeasure_inhomPathLaw C x
  have hmeas_cyl : ∀ m, MeasurableSet[Filtration.piLE (X := fun _ : ℕ => S) m]
      {ω | ∀ i ≤ m, ω i = z i} := by
    intro m
    induction m with
    | zero =>
      have h : {ω : ℕ → S | ∀ i ≤ 0, ω i = z i} = (fun ω => ω 0) ⁻¹' {z 0} := by
        ext ω; simp
      rw [h]
      exact DiscreteProcess.measurable_eval_piLE (S := S) 0 (measurableSet_singleton _)
    | succ k ihk =>
      have h : {ω : ℕ → S | ∀ i ≤ k + 1, ω i = z i} =
          {ω | ∀ i ≤ k, ω i = z i} ∩ {ω | ω (k + 1) = z (k + 1)} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
        constructor
        · exact fun h => ⟨fun i hi => h i (Nat.le_succ_of_le hi), h (k + 1) le_rfl⟩
        · rintro ⟨h1, h2⟩ i hi
          rcases Nat.le_or_eq_of_le_succ hi with h' | rfl
          · exact h1 i h'
          · exact h2
      rw [h]
      exact MeasurableSet.inter
        ((Filtration.piLE (X := fun _ : ℕ => S)).mono (Nat.le_succ k) _ ihk)
        (DiscreteProcess.measurable_eval_piLE (S := S) (k + 1) (measurableSet_singleton _))
  induction n with
  | zero =>
    have hset : {ω : ℕ → S | ∀ i ≤ 0, ω i = z i} = (fun ω : ℕ → S => ω 0) ⁻¹' {z 0} := by
      ext ω; simp
    rw [hset, measureReal_def, ← Measure.map_apply (measurable_pi_apply 0)
      (measurableSet_singleton _), inhomPathLaw_map_eval_zero,
      Measure.dirac_apply' _ (measurableSet_singleton _)]
    simp only [Finset.range_zero, Finset.prod_empty, mul_one, Set.indicator_apply,
      Set.mem_singleton_iff, Pi.one_apply]
    by_cases hx : x = z 0 <;> simp [hx]
  | succ n ih =>
    set B : Set (ℕ → S) := {ω | ∀ i ≤ n, ω i = z i}
    have hBn : MeasurableSet[Filtration.piLE (X := fun _ : ℕ => S) n] B := hmeas_cyl n
    have hBm : MeasurableSet B := (Filtration.piLE.le n) B hBn
    have hsplit : {ω : ℕ → S | ∀ i ≤ n + 1, ω i = z i} =
        B ∩ {ω | ω (n + 1) = z (n + 1)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, B]
      constructor
      · exact fun h => ⟨fun i hi => h i (Nat.le_succ_of_le hi), h (n + 1) le_rfl⟩
      · rintro ⟨h1, h2⟩ i hi
        rcases Nat.le_or_eq_of_le_succ hi with h' | rfl
        · exact h1 i h'
        · exact h2
    let g : S → ℝ := fun s => if s = z (n + 1) then 1 else 0
    have hE : MeasurableSet {ω : ℕ → S | ω (n + 1) = z (n + 1)} :=
      measurable_pi_apply (n + 1) (measurableSet_singleton _)
    have h1 : (inhomPathLaw C x).real (B ∩ {ω | ω (n + 1) = z (n + 1)}) =
        ∫ ω in B, g (ω (n + 1)) ∂inhomPathLaw C x := by
      have hind : (fun ω : ℕ → S => g (ω (n + 1))) =
          Set.indicator {ω : ℕ → S | ω (n + 1) = z (n + 1)} fun _ => (1 : ℝ) := by
        funext ω; simp [g, Set.indicator]
      rw [hind, setIntegral_indicator hE, setIntegral_const, smul_eq_mul, mul_one]
    have h2 : ∀ ω ∈ B, (C n).expect g (ω n) = (C n).P (z n) (z (n + 1)) := by
      intro ω hω
      have h3 : (C n).expect g (ω n) = (C n).P (ω n) (z (n + 1)) := by
        simp [FinChain.expect_apply, g]
      rw [h3, hω n le_rfl]
    rw [hsplit, h1, inhomPathLaw_setIntegral_eval_succ C x n g hBn,
      setIntegral_congr_fun hBm h2, setIntegral_const, smul_eq_mul, ih, Finset.prod_range_succ]
    ring

theorem inhomPathLaw_real_finite_event [DecidableEq S] (C : ℕ → FinChain S) (x : S) (m : ℕ)
    (A : Finset (Fin (m + 1) → S)) :
    (inhomPathLaw C x).real {ω | (fun j : Fin (m + 1) => ω j.1) ∈ A} =
      ∑ v : Fin (m + 1) → S, if v ∈ A then
        (if x = v 0 then 1 else 0) *
          ∏ i : Fin m, (C i.1).P (v i.castSucc) (v i.succ) else 0 := by
  have : IsProbabilityMeasure (inhomPathLaw C x) := isProbabilityMeasure_inhomPathLaw C x
  let extV (v : Fin (m + 1) → S) (i : ℕ) : S := if h : i ≤ m then v ⟨i, by omega⟩ else x
  have hset : {ω : ℕ → S | (fun j : Fin (m + 1) => ω j.1) ∈ A} =
      ⋃ v ∈ A, {ω : ℕ → S | ∀ i ≤ m, ω i = extV v i} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro h
      refine ⟨fun j => ω j.1, h, fun i hi => by simp [extV, hi]⟩
    · rintro ⟨v, hvA, hω⟩
      have heq : (fun j : Fin (m + 1) => ω j.1) = v := by
        funext j
        have := hω j.1 (Nat.le_of_lt_succ j.2)
        simpa [extV, Nat.le_of_lt_succ j.2] using this
      rwa [heq]
  have hdisj : Set.PairwiseDisjoint (↑A : Set (Fin (m + 1) → S))
      (fun v => {ω : ℕ → S | ∀ i ≤ m, ω i = extV v i}) := by
    intro u _ v _ huv
    refine Set.disjoint_left.mpr fun ω hu hv => huv ?_
    funext j
    have h1 := hu j.1 (Nat.le_of_lt_succ j.2)
    have h2 := hv j.1 (Nat.le_of_lt_succ j.2)
    simp only [extV, Nat.le_of_lt_succ j.2, ↓reduceDIte] at h1 h2
    exact h1.symm.trans h2
  have hmeas : ∀ v ∈ A, MeasurableSet {ω : ℕ → S | ∀ i ≤ m, ω i = extV v i} := fun v _ => by
    have : {ω : ℕ → S | ∀ i ≤ m, ω i = extV v i} =
        ⋂ i, ⋂ (_ : i ≤ m), (fun ω : ℕ → S => ω i) ⁻¹' {extV v i} := by
      ext ω; simp
    rw [this]
    exact .iInter fun i => .iInter fun _ => measurable_pi_apply i (measurableSet_singleton _)
  rw [hset, measureReal_biUnion_finset hdisj hmeas (fun _ _ => measure_ne_top _ _)]
  conv_rhs => rw [← Finset.sum_filter, show univ.filter (fun v : Fin (m + 1) → S => v ∈ A) = A by
    ext v; simp]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [inhomPathLaw_real_cylinder]
  refine congrArg₂ (· * ·) (by simp [extV]) ?_
  rw [← Fin.prod_univ_eq_prod_range (fun i => (C i).P (extV v i) (extV v (i + 1))) m]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hi : i.1 < m := i.isLt
  simp only [extV, show i.1 ≤ m by omega, show i.1 + 1 ≤ m by omega, ↓reduceDIte]
  rfl

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
private theorem sum_path_weights_between [DecidableEq S] (C : ℕ → FinChain S) {a b : ℕ}
    (hab : a ≤ b) (u w : S) :
    (∑ v : Fin (b - a + 1) → S,
      if v 0 = u ∧ v ⟨b - a, Nat.lt_succ_self _⟩ = w then
        ∏ i : Fin (b - a), (C (a + i.1)).P (v i.castSucc) (v i.succ) else 0) =
      matProd (fun k => (C k).P) a (b - a) u w := by
  classical
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, (Nat.add_sub_of_le hab).symm⟩
  rw [Nat.add_sub_cancel_left]
  induction d generalizing w with
  | zero =>
    rw [matProd_zero, Matrix.one_apply]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, Fin.mk_zero]
    rw [Finset.sum_eq_single (fun _ : Fin 1 => u)]
    · by_cases huw : u = w <;> simp [huw]
    · intro v _ hne
      have : v 0 ≠ u := fun h => hne (by funext i; rw [Fin.fin_one_eq_zero i, h])
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  | succ d ih =>
    rw [matProd_succ, Matrix.mul_apply]
    let e : (Fin (d + 2) → S) ≃ (Fin (d + 1) → S) × S :=
      { toFun := fun v => (fun i => v i.castSucc, v (Fin.last (d + 1)))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun v => by
          funext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp
          · simp
        right_inv := fun ⟨v, z⟩ => by
          ext i
          · simp
          · simp }
    rw [Fintype.sum_equiv e _ (fun p =>
      if p.1 0 = u ∧ p.2 = w then
        (∏ i : Fin d, (C (a + i.1)).P (p.1 i.castSucc) (p.1 i.succ)) *
          (C (a + d)).P (p.1 (Fin.last d)) p.2 else 0) (fun v => by
      simp only [e, Equiv.coe_fn_mk, Fin.castSucc_zero, Fin.last]
      by_cases h : v 0 = u ∧ v ⟨d + 1, Nat.lt_succ_self (d + 1)⟩ = w
      · simp only [h, and_self, ite_true]
        rw [Fin.prod_univ_castSucc]
        refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ => ?_) ?_
        · congr 1
        · exact congrArg ((C (a + d)).P (v (⟨d, Nat.lt_succ_self d⟩ : Fin (d + 1)).castSucc)) h.2
      · simp [h])]
    rw [Fintype.sum_prod_type]
    have hsplit : ∑ v : Fin (d + 1) → S, ∑ z : S,
        (if v 0 = u ∧ z = w then
          (∏ i : Fin d, (C (a + i.1)).P (v i.castSucc) (v i.succ)) *
            (C (a + d)).P (v (Fin.last d)) z else 0) =
        ∑ y : S, (∑ v : Fin (d + 1) → S,
          if v 0 = u ∧ v ⟨d, Nat.lt_succ_self d⟩ = y then
            ∏ i : Fin d, (C (a + i.1)).P (v i.castSucc) (v i.succ) else 0) *
          (C (a + d)).P y w := by
      simp_rw [Finset.sum_mul]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_eq_single w, Finset.sum_eq_single (v ⟨d, Nat.lt_succ_self d⟩)]
      · simp [Fin.last]
      · intro y _ hy; simp [Ne.symm hy]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro z _ hz; simp [hz]
      · intro h; exact absurd (Finset.mem_univ w) h
    rw [hsplit]
    exact Finset.sum_congr rfl fun y _ => by rw [ih y (Nat.le_add_right a d)]

/-- Exact finite-dimensional distribution of a time-inhomogeneous finite Markov chain. -/
theorem inhomPathLaw_real_fdd [DecidableEq S] (C : ℕ → FinChain S) {k : ℕ} (r : Fin k → ℕ)
    (hr : Monotone r) (x : S) (y : Fin k → S) :
    (inhomPathLaw C x).real {ω | ∀ i, ω (r i) = y i} =
      chainProd (fun i =>
        matProd (fun j => (C j).P)
          ((Fin.cons 0 r : Fin (k + 1) → ℕ) i.castSucc)
          (r i - (Fin.cons 0 r : Fin (k + 1) → ℕ) i.castSucc)) x y := by
  have : IsProbabilityMeasure (inhomPathLaw C x) := isProbabilityMeasure_inhomPathLaw C x
  induction k with
  | zero =>
    simp [chainProd]
  | succ k ih =>
    let lastIdx : Fin (k + 1) := Fin.last k
    let m : ℕ := r lastIdx
    let prev : ℕ := (Fin.cons 0 r : Fin (k + 2) → ℕ) lastIdx.castSucc
    have hprev_le : prev ≤ m := by
      cases k with
      | zero => exact Nat.zero_le _
      | succ k' =>
        change r (Fin.last k').castSucc ≤ r (Fin.last (k' + 1))
        exact hr (Fin.le_last _)
    have hri_le : ∀ i : Fin (k + 1), r i ≤ m := fun i => hr (Fin.le_last i)
    have hri_prev : ∀ i : Fin k, r i.castSucc ≤ prev := by
      intro i
      cases k with
      | zero => exact i.elim0
      | succ k' =>
        change r i.castSucc ≤ r (Fin.last k').castSucc
        exact hr (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i))
    have hrhs : chainProd (fun i =>
        matProd (fun j => (C j).P)
          ((Fin.cons 0 r : Fin (k + 2) → ℕ) i.castSucc)
          (r i - (Fin.cons 0 r : Fin (k + 2) → ℕ) i.castSucc)) x y =
        chainProd (fun i : Fin k =>
          matProd (fun j => (C j).P)
            ((Fin.cons 0 (fun j : Fin k => r j.castSucc) : Fin (k + 1) → ℕ) i.castSucc)
            (r i.castSucc - (Fin.cons 0 (fun j : Fin k => r j.castSucc) : Fin (k + 1) → ℕ)
              i.castSucc)) x (fun j => y j.castSucc) *
          matProd (fun j => (C j).P) prev (m - prev)
            ((Fin.cons x y : Fin (k + 2) → S) lastIdx.castSucc) (y lastIdx) := by
      unfold chainProd
      rw [Fin.prod_univ_castSucc]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      dsimp only
      have h1 : (Fin.cons 0 r : Fin (k + 2) → ℕ) i.castSucc.castSucc =
          (Fin.cons 0 (fun j : Fin k => r j.castSucc) : Fin (k + 1) → ℕ) i.castSucc := by
        cases k with
        | zero => exact i.elim0
        | succ k' => refine Fin.cases ?_ (fun j => ?_) i <;> simp
      have h2 : (Fin.cons x y : Fin (k + 2) → S) i.castSucc.castSucc =
          (Fin.cons x (fun j : Fin k => y j.castSucc) : Fin (k + 1) → S) i.castSucc := by
        cases k with
        | zero => exact i.elim0
        | succ k' => refine Fin.cases ?_ (fun j => ?_) i <;> simp
      rw [h1, h2]
    rw [hrhs]
    let A : Finset (Fin (m + 1) → S) :=
      univ.filter fun v => ∀ i : Fin (k + 1), v ⟨r i, Nat.lt_succ_of_le (hri_le i)⟩ = y i
    have hset : {ω : ℕ → S | ∀ i, ω (r i) = y i} =
        {ω : ℕ → S | (fun j : Fin (m + 1) => ω j.1) ∈ A} := by
      ext ω; simp [A]
    rw [hset, inhomPathLaw_real_finite_event C x m A]
    let glue (v1 : Fin (prev + 1) → S) (v2 : Fin (m - prev + 1) → S) (j : Fin (m + 1)) : S :=
      if h : j.1 ≤ prev then v1 ⟨j.1, Nat.lt_succ_of_le h⟩
      else v2 ⟨j.1 - prev, by have := j.isLt; omega⟩
    let split1 (v : Fin (m + 1) → S) (j : Fin (prev + 1)) : S :=
      v ⟨j.1, by have := j.isLt; omega⟩
    let split2 (v : Fin (m + 1) → S) (j : Fin (m - prev + 1)) : S :=
      v ⟨prev + j.1, by have := j.isLt; omega⟩
    have hsum_split :
        (∑ v : Fin (m + 1) → S, if v ∈ A then
          (if x = v 0 then 1 else 0) *
            ∏ i : Fin m, (C i.1).P (v i.castSucc) (v i.succ) else 0) =
        ∑ v1 : Fin (prev + 1) → S, ∑ v2 : Fin (m - prev + 1) → S,
          if v2 0 = v1 ⟨prev, Nat.lt_succ_self _⟩ ∧ glue v1 v2 ∈ A then
            ((if x = v1 0 then 1 else 0) *
              ∏ i : Fin prev, (C i.1).P (v1 i.castSucc) (v1 i.succ)) *
            (∏ i : Fin (m - prev),
              (C (prev + i.1)).P (v2 i.castSucc) (v2 i.succ)) else 0 := by
      let S1 := univ.filter fun p : (Fin (prev + 1) → S) × (Fin (m - prev + 1) → S) =>
        p.2 0 = p.1 ⟨prev, Nat.lt_succ_self _⟩
      have hbi : ∑ p ∈ S1,
          (if glue p.1 p.2 ∈ A then
            ((if x = p.1 0 then 1 else 0) *
              ∏ i : Fin prev, (C i.1).P (p.1 i.castSucc) (p.1 i.succ)) *
            (∏ i : Fin (m - prev),
              (C (prev + i.1)).P (p.2 i.castSucc) (p.2 i.succ)) else 0) =
          ∑ v : Fin (m + 1) → S, if v ∈ A then
            (if x = v 0 then 1 else 0) *
              ∏ i : Fin m, (C i.1).P (v i.castSucc) (v i.succ) else 0 := by
        refine Finset.sum_nbij (fun p => glue p.1 p.2) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro p1 hp1 p2 hp2 heq
          have h1 := (Finset.mem_filter.mp hp1).2
          have h2 := (Finset.mem_filter.mp hp2).2
          apply Prod.ext
          · funext j
            have hj := congrFun heq ⟨j.1, by have := j.isLt; omega⟩
            simpa [glue, Nat.le_of_lt_succ j.2] using hj
          · funext j
            by_cases hj0 : j.1 = 0
            · have hje : j = 0 := Fin.ext hj0
              subst hje
              have hprev := congrFun heq ⟨prev, by omega⟩
              have hprev' : p1.1 ⟨prev, Nat.lt_succ_self _⟩ =
                  p2.1 ⟨prev, Nat.lt_succ_self _⟩ := by
                simpa [glue] using hprev
              exact h1.trans (hprev'.trans h2.symm)
            · have hj := congrFun heq ⟨prev + j.1, by have := j.isLt; omega⟩
              have hnot : ¬ (prev + j.1 ≤ prev) := by omega
              simpa [glue, hnot, Nat.add_sub_cancel_left] using hj
        · intro v _
          refine ⟨(split1 v, split2 v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simp [split1, split2]⟩, ?_⟩
          funext j
          dsimp [glue, split1, split2]
          split_ifs with h
          · rfl
          · congr 1; apply Fin.ext; dsimp; omega
        · intro p hp
          have hp0 : p.2 0 = p.1 ⟨prev, Nat.lt_succ_self _⟩ := (Finset.mem_filter.mp hp).2
          by_cases hA : glue p.1 p.2 ∈ A
          · simp only [hA, ite_true]
            have h0 : glue p.1 p.2 0 = p.1 0 := by simp [glue]
            rw [h0, mul_assoc]
            congr 1
            have hprod_eq : ∀ d (f : Fin d → ℝ), ∏ i : Fin d, f i =
                ∏ i ∈ range d, if hi : i < d then f ⟨i, hi⟩ else 1 := fun d f => by
              rw [← Fin.prod_univ_eq_prod_range]
              exact Finset.prod_congr rfl fun i _ => by simp [i.isLt]
            rw [hprod_eq m, hprod_eq prev, hprod_eq (m - prev)]
            change
              (∏ i ∈ range prev, if hi : i < prev then
                (C i).P (p.1 ⟨i, Nat.lt_succ_of_lt hi⟩)
                  (p.1 ⟨i + 1, Nat.succ_lt_succ hi⟩) else 1) *
              (∏ i ∈ range (m - prev), if hi : i < m - prev then
                (C (prev + i)).P (p.2 ⟨i, Nat.lt_succ_of_lt hi⟩)
                  (p.2 ⟨i + 1, Nat.succ_lt_succ hi⟩) else 1) =
              ∏ i ∈ range m, if hi : i < m then
                (C i).P (glue p.1 p.2 ⟨i, Nat.lt_succ_of_lt hi⟩)
                  (glue p.1 p.2 ⟨i + 1, Nat.succ_lt_succ hi⟩) else 1
            have hsplit_prod :
                (∏ i ∈ range m, if hi : i < m then
                    (C i).P (glue p.1 p.2 ⟨i, Nat.lt_succ_of_lt hi⟩)
                      (glue p.1 p.2 ⟨i + 1, Nat.succ_lt_succ hi⟩) else 1) =
                (∏ i ∈ range prev, if hi : i < m then
                    (C i).P (glue p.1 p.2 ⟨i, Nat.lt_succ_of_lt hi⟩)
                      (glue p.1 p.2 ⟨i + 1, Nat.succ_lt_succ hi⟩) else 1) *
                (∏ i ∈ range (m - prev), if hi : prev + i < m then
                    (C (prev + i)).P (glue p.1 p.2 ⟨prev + i, Nat.lt_succ_of_lt hi⟩)
                      (glue p.1 p.2 ⟨prev + i + 1, Nat.succ_lt_succ hi⟩) else 1) := by
              rw [← Finset.prod_range_add, Nat.add_sub_of_le hprev_le]
            rw [hsplit_prod]
            refine congrArg₂ (· * ·) ?_ ?_
            · refine Finset.prod_congr rfl fun i hi => ?_
              have him : i < prev := Finset.mem_range.mp hi
              have him' : i < m := him.trans_le hprev_le
              simp [glue, him, him', show i ≤ prev by omega, show i + 1 ≤ prev by omega]
            · refine Finset.prod_congr rfl fun i hi => ?_
              have hi_lt : i < m - prev := Finset.mem_range.mp hi
              have hi_m : prev + i < m := by omega
              simp only [hi_lt, hi_m, ↓reduceDIte]
              have hi0 : glue p.1 p.2 ⟨prev + i, by omega⟩ = p.2 ⟨i, by omega⟩ := by
                by_cases hiz : i = 0
                · subst hiz; simpa [glue] using hp0.symm
                · have hnot : ¬ (prev + i ≤ prev) := by omega
                  simp [glue, hnot]
              have hi1 : glue p.1 p.2 ⟨prev + i + 1, by omega⟩ = p.2 ⟨i + 1, by omega⟩ := by
                have hnot : ¬ (prev + i + 1 ≤ prev) := by omega
                have hsub : prev + i + 1 - prev = i + 1 := by omega
                simp [glue, hnot, hsub]
              exact congrArg₂ (C (prev + i)).P hi0.symm hi1.symm
          · simp [hA]
      rw [← hbi, Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun v1 _ => Finset.sum_congr rfl fun v2 _ => ?_
      by_cases h1 : v2 0 = v1 ⟨prev, Nat.lt_succ_self _⟩ <;> by_cases h2 : glue v1 v2 ∈ A <;>
        simp [h1, h2]
    rw [hsum_split]
    let A1 : Finset (Fin (prev + 1) → S) :=
      univ.filter fun v1 => ∀ i : Fin k, v1 ⟨r i.castSucc, Nat.lt_succ_of_le (hri_prev i)⟩ =
        y i.castSucc
    have hAiff : ∀ v1 v2, v2 0 = v1 ⟨prev, Nat.lt_succ_self _⟩ →
        (glue v1 v2 ∈ A ↔ v1 ∈ A1 ∧ v2 ⟨m - prev, Nat.lt_succ_self _⟩ = y lastIdx) := by
      intro v1 v2 hv20
      simp only [A, A1, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hA
        refine ⟨fun i => ?_, ?_⟩
        · have := hA i.castSucc
          simpa [glue, hri_prev i] using this
        · have hlast : glue v1 v2 ⟨m, Nat.lt_succ_self _⟩ = y lastIdx := hA lastIdx
          by_cases hpm : m ≤ prev
          · have hmeq : m = prev := le_antisymm hpm hprev_le
            have h0 : (⟨m - prev, Nat.lt_succ_self _⟩ : Fin (m - prev + 1)) = 0 :=
              Fin.ext (by dsimp; omega)
            rw [h0, hv20]
            have hgl : glue v1 v2 ⟨m, Nat.lt_succ_self _⟩ = v1 ⟨prev, Nat.lt_succ_self _⟩ := by
              simp [glue, hmeq]
            exact hgl.symm.trans hlast
          · have hgl : glue v1 v2 ⟨m, Nat.lt_succ_self _⟩ = v2 ⟨m - prev, Nat.lt_succ_self _⟩ := by
              simp [glue, hpm]
            exact hgl.symm.trans hlast
      · rintro ⟨h1, h2⟩ i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · change glue v1 v2 ⟨m, Nat.lt_succ_self _⟩ = y lastIdx
          by_cases hpm : m ≤ prev
          · have hmeq : m = prev := le_antisymm hpm hprev_le
            have h0 : (⟨m - prev, Nat.lt_succ_self _⟩ : Fin (m - prev + 1)) = 0 :=
              Fin.ext (by dsimp; omega)
            rw [h0, hv20] at h2
            have hgl : glue v1 v2 ⟨m, Nat.lt_succ_self _⟩ = v1 ⟨prev, Nat.lt_succ_self _⟩ := by
              simp [glue, hmeq]
            exact hgl.trans h2
          · have hgl : glue v1 v2 ⟨m, Nat.lt_succ_self _⟩ = v2 ⟨m - prev, Nat.lt_succ_self _⟩ := by
              simp [glue, hpm]
            exact hgl.trans h2
        · simpa [glue, hri_prev j] using h1 j
    have hinner : ∀ v1 : Fin (prev + 1) → S,
        (∑ v2 : Fin (m - prev + 1) → S,
          if v2 0 = v1 ⟨prev, Nat.lt_succ_self _⟩ ∧ glue v1 v2 ∈ A then
            ((if x = v1 0 then 1 else 0) *
              ∏ i : Fin prev, (C i.1).P (v1 i.castSucc) (v1 i.succ)) *
            (∏ i : Fin (m - prev),
              (C (prev + i.1)).P (v2 i.castSucc) (v2 i.succ)) else 0) =
        (if v1 ∈ A1 then
          (if x = v1 0 then 1 else 0) *
            ∏ i : Fin prev, (C i.1).P (v1 i.castSucc) (v1 i.succ) else 0) *
        matProd (fun j => (C j).P) prev (m - prev) (v1 ⟨prev, Nat.lt_succ_self _⟩) (y lastIdx) := by
      intro v1
      rw [← sum_path_weights_between C hprev_le (v1 ⟨prev, Nat.lt_succ_self _⟩) (y lastIdx),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun v2 _ => ?_
      by_cases hv20 : v2 0 = v1 ⟨prev, Nat.lt_succ_self _⟩
      · simp only [hv20, true_and, hAiff v1 v2 hv20]
        by_cases hv1 : v1 ∈ A1 <;>
          by_cases hv2m : v2 ⟨m - prev, Nat.lt_succ_self _⟩ = y lastIdx <;>
          simp [hv1, hv2m]
      · simp [hv20]
    simp_rw [hinner]
    have hprev_val : ∀ v1 : Fin (prev + 1) → S, v1 ∈ A1 → x = v1 0 →
        v1 ⟨prev, Nat.lt_succ_self _⟩ = (Fin.cons x y : Fin (k + 2) → S) lastIdx.castSucc := by
      intro v1 hv1 hx
      have hv1' := (Finset.mem_filter.mp hv1).2
      cases k with
      | zero =>
        change v1 ⟨0, _⟩ = x
        exact hx.symm
      | succ k' =>
        have hlast := hv1' (Fin.last k')
        have heq_y : y (Fin.last k').castSucc =
            (Fin.cons x y : Fin (k' + 3) → S) (Fin.last (k' + 1)).castSucc := by
          rw [show (Fin.last (k' + 1) : Fin (k' + 2)).castSucc = (Fin.last k').castSucc.succ by
            apply Fin.ext; simp]
          rw [Fin.cons_succ]
        exact hlast.trans heq_y
    have hpull : ∀ v1 : Fin (prev + 1) → S,
        (if v1 ∈ A1 then
          (if x = v1 0 then 1 else 0) *
            ∏ i : Fin prev, (C i.1).P (v1 i.castSucc) (v1 i.succ) else 0) *
          matProd (fun j => (C j).P) prev (m - prev) (v1 ⟨prev, Nat.lt_succ_self _⟩) (y lastIdx) =
        (if v1 ∈ A1 then
          (if x = v1 0 then 1 else 0) *
            ∏ i : Fin prev, (C i.1).P (v1 i.castSucc) (v1 i.succ) else 0) *
          matProd (fun j => (C j).P) prev (m - prev)
            ((Fin.cons x y : Fin (k + 2) → S) lastIdx.castSucc) (y lastIdx) := by
      intro v1
      by_cases hv1 : v1 ∈ A1
      · by_cases hx : x = v1 0
        · rw [hprev_val v1 hv1 hx]
        · simp [hv1, hx]
      · simp [hv1]
    simp_rw [hpull]
    rw [← Finset.sum_mul]
    congr 1
    rw [← inhomPathLaw_real_finite_event C x prev A1]
    have hset1 : {ω : ℕ → S | (fun j : Fin (prev + 1) => ω j.1) ∈ A1} =
        {ω : ℕ → S | ∀ i : Fin k, ω (r i.castSucc) = y i.castSucc} := by
      ext ω; simp [A1]
    rw [hset1]
    exact ih (fun i => r i.castSucc) (fun i j hij => hr (Fin.castSucc_le_castSucc_iff.mpr hij))
      (fun i => y i.castSucc)

theorem inhomPathLaw_real_step_ne (C : ℕ → FinChain S) (x : S) (i : ℕ) {B : ℝ}
    (hB : ∀ a : S, 1 - (C i).P a a ≤ B) :
    (inhomPathLaw C x).real {ω | ω i ≠ ω (i + 1)} ≤ B := by
  classical
  have : IsProbabilityMeasure (inhomPathLaw C x) := isProbabilityMeasure_inhomPathLaw C x
  let r : Fin 2 → ℕ := ![i, i + 1]
  have hr : Monotone r := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [r] at hab ⊢
  let E := univ.filter fun p : S × S => p.1 ≠ p.2
  have hset : {ω : ℕ → S | ω i ≠ ω (i + 1)} =
      ⋃ p ∈ E, {ω : ℕ → S | ∀ j : Fin 2, ω (r j) = ![p.1, p.2] j} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, E]
    constructor
    · intro h
      refine ⟨(ω i, ω (i + 1)), h, fun j => by fin_cases j <;> rfl⟩
    · rintro ⟨⟨a, b⟩, hab, h⟩
      have h0 := h 0; have h1 := h 1
      simp only [r, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      rwa [h0, h1]
  have hdisj : Set.PairwiseDisjoint (↑E)
      (fun p : S × S => {ω : ℕ → S | ∀ j : Fin 2, ω (r j) = ![p.1, p.2] j}) := by
    intro p1 _ p2 _ hne
    refine Set.disjoint_left.mpr fun ω h1 h2 => hne ?_
    ext
    · exact (h1 0).symm.trans (h2 0)
    · exact (h1 1).symm.trans (h2 1)
  have hmeas : ∀ p ∈ E, MeasurableSet {ω : ℕ → S | ∀ j : Fin 2, ω (r j) = ![p.1, p.2] j} := by
    intro p _
    have : {ω : ℕ → S | ∀ j : Fin 2, ω (r j) = ![p.1, p.2] j} =
        ⋂ j : Fin 2, (fun ω : ℕ → S => ω (r j)) ⁻¹' {![p.1, p.2] j} := by ext ω; simp
    rw [this]
    exact .iInter fun j => measurable_pi_apply (r j) (measurableSet_singleton _)
  rw [hset, measureReal_biUnion_finset hdisj hmeas (fun _ _ => measure_ne_top _ _)]
  have hterm : ∀ p : S × S,
      (inhomPathLaw C x).real {ω | ∀ j : Fin 2, ω (r j) = ![p.1, p.2] j} =
        matProd (fun j => (C j).P) 0 i x p.1 * (C i).P p.1 p.2 := by
    intro p
    rw [inhomPathLaw_real_fdd C r hr x ![p.1, p.2]]
    simp [chainProd, Fin.prod_univ_two, r, matProd]
  simp_rw [hterm, E, Finset.sum_filter, Fintype.sum_prod_type]
  calc ∑ a : S, ∑ b : S, (if a ≠ b then matProd (fun j => (C j).P) 0 i x a * (C i).P a b else 0)
      = ∑ a : S, matProd (fun j => (C j).P) 0 i x a * (1 - (C i).P a a) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        have hrow := (C i).row_sum a
        have hsub : (∑ b : S, if a ≠ b then (C i).P a b else 0) = 1 - (C i).P a a := by
          have hdiag : (C i).P a a = ∑ b : S, if a = b then (C i).P a b else 0 := by simp
          have : (∑ b : S, if a ≠ b then (C i).P a b else 0) + (C i).P a a = 1 := by
            rw [← hrow, hdiag, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun b _ => ?_
            by_cases h : a = b <;> simp [h]
          linarith
        rw [← hsub, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
    _ ≤ ∑ a : S, matProd (fun j => (C j).P) 0 i x a * B :=
        Finset.sum_le_sum fun a _ =>
          mul_le_mul_of_nonneg_left (hB a) (matProd_finChain_nonneg C 0 i x a)
    _ = B := by rw [← Finset.sum_mul, matProd_finChain_row_sum, one_mul]

theorem inhomPathLaw_real_two_steps_ne (C : ℕ → FinChain S) (x : S) {i j : ℕ} (hij : i < j)
    {B₁ B₂ : ℝ} (hB₁ : ∀ a : S, 1 - (C i).P a a ≤ B₁)
    (hB₂ : ∀ a : S, 1 - (C j).P a a ≤ B₂) (hB₂_nn : 0 ≤ B₂) :
    (inhomPathLaw C x).real {ω | ω i ≠ ω (i + 1) ∧ ω j ≠ ω (j + 1)} ≤ B₁ * B₂ := by
  classical
  have : IsProbabilityMeasure (inhomPathLaw C x) := isProbabilityMeasure_inhomPathLaw C x
  let r : Fin 4 → ℕ := ![i, i + 1, j, j + 1]
  have hr : Monotone r := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [r] at hab ⊢ <;> omega
  let E := univ.filter fun p : (S × S) × (S × S) => p.1.1 ≠ p.1.2 ∧ p.2.1 ≠ p.2.2
  have hset : {ω : ℕ → S | ω i ≠ ω (i + 1) ∧ ω j ≠ ω (j + 1)} =
      ⋃ p ∈ E, {ω : ℕ → S | ∀ l : Fin 4, ω (r l) = ![p.1.1, p.1.2, p.2.1, p.2.2] l} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, E]
    constructor
    · intro h
      refine ⟨((ω i, ω (i + 1)), (ω j, ω (j + 1))), h, fun l => by fin_cases l <;> rfl⟩
    · rintro ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, ⟨hab, hcd⟩, h⟩
      have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
      simp only [r, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
      rw [h0, h1, h2, h3]
      exact ⟨hab, hcd⟩
  have hdisj : Set.PairwiseDisjoint (↑E)
      (fun p : (S × S) × (S × S) =>
        {ω : ℕ → S | ∀ l : Fin 4, ω (r l) = ![p.1.1, p.1.2, p.2.1, p.2.2] l}) := by
    intro p1 _ p2 _ hne
    refine Set.disjoint_left.mpr fun ω h1 h2 => hne ?_
    ext
    · exact (h1 0).symm.trans (h2 0)
    · exact (h1 1).symm.trans (h2 1)
    · exact (h1 2).symm.trans (h2 2)
    · exact (h1 3).symm.trans (h2 3)
  have hmeas : ∀ p ∈ E, MeasurableSet
      {ω : ℕ → S | ∀ l : Fin 4, ω (r l) = ![p.1.1, p.1.2, p.2.1, p.2.2] l} := by
    intro p _
    have : {ω : ℕ → S | ∀ l : Fin 4, ω (r l) = ![p.1.1, p.1.2, p.2.1, p.2.2] l} =
        ⋂ l : Fin 4, (fun ω : ℕ → S => ω (r l)) ⁻¹' {![p.1.1, p.1.2, p.2.1, p.2.2] l} := by
      ext ω; simp
    rw [this]
    exact .iInter fun l => measurable_pi_apply (r l) (measurableSet_singleton _)
  rw [hset, measureReal_biUnion_finset hdisj hmeas (fun _ _ => measure_ne_top _ _)]
  have hterm : ∀ p : (S × S) × (S × S),
      (inhomPathLaw C x).real {ω | ∀ l : Fin 4, ω (r l) = ![p.1.1, p.1.2, p.2.1, p.2.2] l} =
        matProd (fun l => (C l).P) 0 i x p.1.1 * (C i).P p.1.1 p.1.2 *
          matProd (fun l => (C l).P) (i + 1) (j - (i + 1)) p.1.2 p.2.1 *
          (C j).P p.2.1 p.2.2 := by
    intro p
    rw [inhomPathLaw_real_fdd C r hr x ![p.1.1, p.1.2, p.2.1, p.2.2]]
    simp [chainProd, Fin.prod_univ_four, r, matProd, mul_assoc]
  simp_rw [hterm, E, Finset.sum_filter, Fintype.sum_prod_type]
  have hrow_ne : ∀ (k : ℕ) (a : S),
      (∑ b : S, if a ≠ b then (C k).P a b else 0) = 1 - (C k).P a a := by
    intro k a
    have hrow := (C k).row_sum a
    have hdiag : (C k).P a a = ∑ b : S, if a = b then (C k).P a b else 0 := by simp
    have : (∑ b : S, if a ≠ b then (C k).P a b else 0) + (C k).P a a = 1 := by
      rw [← hrow, hdiag, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases h : a = b <;> simp [h]
    linarith
  calc ∑ a : S, ∑ b : S, ∑ c : S, ∑ d : S,
        (if a ≠ b ∧ c ≠ d then
          matProd (fun l => (C l).P) 0 i x a * (C i).P a b *
            matProd (fun l => (C l).P) (i + 1) (j - (i + 1)) b c * (C j).P c d else 0)
      = ∑ a : S, matProd (fun l => (C l).P) 0 i x a *
          ∑ b : S, (if a ≠ b then (C i).P a b else 0) *
            ∑ c : S, matProd (fun l => (C l).P) (i + 1) (j - (i + 1)) b c *
              (1 - (C j).P c c) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [← hrow_ne j c, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        by_cases hab : a ≠ b <;> by_cases hcd : c ≠ d <;> simp [hab, hcd, mul_assoc]
    _ ≤ ∑ a : S, matProd (fun l => (C l).P) 0 i x a *
          ∑ b : S, (if a ≠ b then (C i).P a b else 0) * B₂ := by
        refine Finset.sum_le_sum fun a _ =>
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ =>
            mul_le_mul_of_nonneg_left ?_ (by split_ifs <;> [exact (C i).nonneg a b; exact le_rfl]))
            (matProd_finChain_nonneg C 0 i x a)
        calc ∑ c : S, matProd (fun l => (C l).P) (i + 1) (j - (i + 1)) b c * (1 - (C j).P c c)
            ≤ ∑ c : S, matProd (fun l => (C l).P) (i + 1) (j - (i + 1)) b c * B₂ :=
              Finset.sum_le_sum fun c _ =>
                mul_le_mul_of_nonneg_left (hB₂ c) (matProd_finChain_nonneg C _ _ b c)
          _ = B₂ := by rw [← Finset.sum_mul, matProd_finChain_row_sum, one_mul]
    _ ≤ ∑ a : S, matProd (fun l => (C l).P) 0 i x a * (B₁ * B₂) := by
        refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_
          (matProd_finChain_nonneg C 0 i x a)
        rw [← Finset.sum_mul, hrow_ne i a]
        exact mul_le_mul_of_nonneg_right (hB₁ a) hB₂_nn
    _ = B₁ * B₂ := by rw [← Finset.sum_mul, matProd_finChain_row_sum, one_mul]

theorem ae_monotone_inhomPathLaw [PartialOrder S] (C : ℕ → FinChain S) (x : S)
    (hmono : ∀ k a b, (C k).P a b ≠ 0 → a ≤ b) :
    ∀ᵐ ω ∂inhomPathLaw C x, Monotone ω := by
  classical
  have : IsProbabilityMeasure (inhomPathLaw C x) := isProbabilityMeasure_inhomPathLaw C x
  have hstep : ∀ k : ℕ, ∀ᵐ ω ∂inhomPathLaw C x, ω k ≤ ω (k + 1) := by
    intro k
    rw [ae_iff]
    have hsub : {ω : ℕ → S | ¬ ω k ≤ ω (k + 1)} =
        ⋃ p ∈ univ.filter (fun p : S × S => ¬ p.1 ≤ p.2),
          {ω : ℕ → S | ∀ l : Fin 2, ω (![k, k + 1] l) = ![p.1, p.2] l} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h; exact ⟨(ω k, ω (k + 1)), h, fun l => by fin_cases l <;> rfl⟩
      · rintro ⟨⟨a, b⟩, hab, h⟩
        have h0 := h 0; have h1 := h 1
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
        rwa [h0, h1]
    rw [hsub]
    refine (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun p hp => ?_
    have hnot : ¬ p.1 ≤ p.2 := (Finset.mem_filter.mp hp).2
    have hP0 : (C k).P p.1 p.2 = 0 := by
      by_contra hne
      exact hnot (hmono k p.1 p.2 hne)
    have hr : Monotone (![k, k + 1] : Fin 2 → ℕ) := by
      intro a b hab; fin_cases a <;> fin_cases b <;> simp at hab ⊢
    have hreal := inhomPathLaw_real_fdd C ![k, k + 1] hr x ![p.1, p.2]
    have hreal0 :
        (inhomPathLaw C x).real {ω | ∀ l : Fin 2, ω (![k, k + 1] l) = ![p.1, p.2] l} = 0 := by
      rw [hreal]
      simp [chainProd, Fin.prod_univ_two, matProd, hP0]
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hreal0
  filter_upwards [ae_all_iff.mpr hstep] with ω hω
  exact monotone_nat_of_le_succ hω

end InhomFinChain

section DiscreteFiniteMesh

private theorem exists_discrete_dist_lower (S : Type*) [Finite S] [MetricSpace S] :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x y : S, x ≠ y → ε < dist x y := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  let D := (univ ×ˢ univ : Finset (S × S)).filter fun p => p.1 ≠ p.2
  let f : S × S → ℝ := fun p => dist p.1 p.2
  by_cases hD : D.Nonempty
  · let M := (D.image f).min' (hD.image f)
    have hMpos : 0 < M := by
      obtain ⟨p, hp, hpeq⟩ := Finset.mem_image.mp (Finset.min'_mem (D.image f) (hD.image f))
      change 0 < (D.image f).min' (hD.image f)
      rw [← hpeq]
      exact dist_pos.mpr (Finset.mem_filter.mp hp).2
    refine ⟨M / 2, by positivity, fun x y hxy => ?_⟩
    have hmem : dist x y ∈ D.image f :=
      Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hxy⟩, rfl⟩
    have hle : M ≤ dist x y := Finset.min'_le _ _ hmem
    linarith
  · refine ⟨1, zero_lt_one, fun x y hxy => ?_⟩
    exfalso
    exact hD ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hxy⟩⟩

variable {S : Type*} [Finite S] [MetricSpace S]

/-- Every càdlàg path `f : D T S` into a finite metric space has finitely many jumps and
    therefore belongs to `finiteMeshPaths T S`. -/
theorem mem_finiteMeshPaths_of_finite {T : ℝ} (hT : 0 < T) (f : D T S) :
    f ∈ finiteMeshPaths T S := by
  classical
  obtain ⟨ε₀, hε₀, hdist₀⟩ := exists_discrete_dist_lower S
  have heq_of_dist : ∀ x y : S, dist x y < ε₀ → x = y := fun x y h => by
    by_contra hne
    exact (not_lt_of_ge (hdist₀ x y hne).le) h
  let J : Set (Set.Icc (0 : ℝ) T) := {t | 0 < (t : ℝ) ∧ (t : ℝ) < T ∧ ¬ ContinuousAt ⇑f t}
  have hJfin : J.Finite := by
    have hloc : ∀ t : Set.Icc (0 : ℝ) T, ∃ U ∈ 𝓝 t, (U ∩ J).Finite := by
      intro t
      obtain ⟨ε₁, hε₁, hR⟩ := Metric.tendsto_nhdsWithin_nhds.mp
        ((isCadlag f).isRightContinuous t) ε₀ hε₀
      obtain ⟨y, hy⟩ := (isCadlag f).tendsto_nhdsLT t
      obtain ⟨ε₂, hε₂, hL⟩ := Metric.tendsto_nhdsWithin_nhds.mp hy ε₀ hε₀
      let δ := min ε₁ ε₂
      have hδ : 0 < δ := lt_min hε₁ hε₂
      refine ⟨Metric.ball t δ, Metric.ball_mem_nhds t hδ, (Set.finite_singleton t).subset ?_⟩
      rintro u ⟨hu, huJ⟩
      by_contra hut
      apply huJ.2.2
      have hnear : ∀ᶠ v in 𝓝 u, f v = f u := by
        rcases lt_or_gt_of_ne hut with hlt | hgt
        · have hopen : IsOpen (Metric.ball t δ ∩ Set.Iio t) := Metric.isOpen_ball.inter isOpen_Iio
          have hmem : Metric.ball t δ ∩ Set.Iio t ∈ 𝓝 u := hopen.mem_nhds ⟨hu, hlt⟩
          refine Filter.mem_of_superset hmem fun v ⟨hv1, hv2⟩ => ?_
          have hvL : f v = y := heq_of_dist _ _ (hL hv2 (lt_of_lt_of_le hv1 (min_le_right _ _)))
          have huL : f u = y := heq_of_dist _ _ (hL hlt (lt_of_lt_of_le hu (min_le_right _ _)))
          exact hvL.trans huL.symm
        · have hopen : IsOpen (Metric.ball t δ ∩ Set.Ioi t) := Metric.isOpen_ball.inter isOpen_Ioi
          have hmem : Metric.ball t δ ∩ Set.Ioi t ∈ 𝓝 u := hopen.mem_nhds ⟨hu, hgt⟩
          refine Filter.mem_of_superset hmem fun v ⟨hv1, hv2⟩ => ?_
          have hvR : f v = f t := heq_of_dist _ _ (hR hv2 (lt_of_lt_of_le hv1 (min_le_left _ _)))
          have huR : f u = f t := heq_of_dist _ _ (hR hgt (lt_of_lt_of_le hu (min_le_left _ _)))
          exact hvR.trans huR.symm
      exact continuousAt_const.congr (hnear.mono fun _ hv => hv.symm)
    choose U hU hUfin using hloc
    have hcomp : IsCompact (Set.univ : Set (Set.Icc (0 : ℝ) T)) := isCompact_univ
    obtain ⟨F, _, hF⟩ := hcomp.elim_nhds_subcover U (fun t _ => hU t)
    have hsub : J ⊆ ⋃ t ∈ F, U t ∩ J := fun u hu => by
      obtain ⟨t, htF, hut⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ u))
      exact Set.mem_iUnion₂.mpr ⟨t, htF, hut, hu⟩
    exact (F.finite_toSet.biUnion fun t _ => hUfin t).subset hsub
  let Jfin : Finset (Set.Icc (0 : ℝ) T) := hJfin.toFinset
  let m := Jfin.card
  let e : Fin m ↪o Set.Icc (0 : ℝ) T := Jfin.orderEmbOfFin rfl
  let s (i : Fin m) : ℝ := (e i : ℝ)
  have hs_mono : StrictMono s := fun i j hij => e.strictMono hij
  have hs_mem (i : Fin m) : e i ∈ J := hJfin.mem_toFinset.mp (Jfin.orderEmbOfFin_mem rfl i)
  let a : StrictTimeMesh m T := arrivalTimeMesh s hT hs_mono fun i => ⟨(hs_mem i).1, (hs_mem i).2.1⟩
  let z : Fin (m + 2) → S := fun i => f (a.val i)
  refine Set.mem_iUnion.mpr ⟨m, ⟨a, z⟩, ?_⟩
  apply External.RandomTrees.Skorokhod.ext
  intro t
  change timeMeshStep a.val a.property.2.1 z t = f t
  let A := univ.filter fun i : Fin (m + 2) => a.val i ≤ t
  have hA : A.Nonempty := ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, a.property.2.1.le.trans t.property.1⟩⟩
  let r := A.max' hA
  have hr_le : a.val r ≤ t := (Finset.mem_filter.mp (Finset.max'_mem A hA)).2
  have hr_gt : ∀ i, r < i → t < a.val i := by
    intro i hi
    by_contra! hle
    exact hi.not_ge (Finset.le_max' A i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩))
  rw [timeMeshStep_eq_of_rank _ _ _ _ _ hr_le hr_gt]
  dsimp [z]
  have hcont : ContinuousOn ⇑f (Set.Icc (a.val r) t) := by
    intro u hu
    rcases hu.1.eq_or_lt with hru | hgt
    · subst hru
      obtain ⟨ε₁, hε₁, hR⟩ := Metric.tendsto_nhdsWithin_nhds.mp
        ((isCadlag f).isRightContinuous (a.val r)) ε₀ hε₀
      have hnear : ∀ᶠ v in 𝓝[Set.Icc (a.val r) t] (a.val r), f v = f (a.val r) := by
        rw [eventually_nhdsWithin_iff]
        refine Filter.mem_of_superset (Metric.ball_mem_nhds (a.val r) hε₁) fun v hv hvIcc => ?_
        rcases hvIcc.1.eq_or_lt with rfl | hlt
        · rfl
        · exact heq_of_dist _ _ (hR hlt hv)
      exact continuousWithinAt_const.congr_of_eventuallyEq hnear rfl
    · have hu_pos : 0 < (u : ℝ) := (a.val r).property.1.trans_lt hgt
      rcases hu.2.eq_or_lt with hut | hlt
      · subst hut
        have ht_lt : (u : ℝ) < T := by
          rcases lt_or_eq_of_le u.property.2 with hltT | htT
          · exact hltT
          · exfalso
            have hrmax : r = Fin.last (m + 1) := by
              apply le_antisymm (Fin.le_last r)
              refine Finset.le_max' A (Fin.last (m + 1))
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
              change (a.val (Fin.last (m + 1)) : ℝ) ≤ (u : ℝ)
              rw [a.property.2.2, htT]
            have hteq : a.val r = u := Subtype.ext (by rw [hrmax, a.property.2.2, htT])
            exact hgt.ne hteq
        have hnotJ : u ∉ J := by
          intro htJ
          have htJfin : u ∈ Jfin := hJfin.mem_toFinset.mpr htJ
          obtain ⟨j, hj⟩ : ∃ j : Fin m, e j = u := by
            change u ∈ Set.range e; rw [Finset.range_orderEmbOfFin]; exact htJfin
          have haj : a.val j.castSucc.succ = u := Subtype.ext (by
            simpa [a, arrivalTimeMesh, horizonTimes, s] using congrArg Subtype.val hj)
          have hrge : j.castSucc.succ ≤ r :=
            Finset.le_max' A j.castSucc.succ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, haj.le⟩)
          have hle : u ≤ a.val r := haj ▸ a.property.1.monotone hrge
          exact (not_lt_of_ge hle) hgt
        have hcu : ContinuousAt ⇑f u := by
          by_contra hnc; exact hnotJ ⟨hu_pos, ht_lt, hnc⟩
        exact hcu.continuousWithinAt
      · have hu_lt : (u : ℝ) < T := (show (u : ℝ) < (t : ℝ) from hlt).trans_le t.property.2
        have hnotJ : u ∉ J := by
          intro huJ
          have huJfin : u ∈ Jfin := hJfin.mem_toFinset.mpr huJ
          obtain ⟨j, hj⟩ : ∃ j : Fin m, e j = u := by
            change u ∈ Set.range e; rw [Finset.range_orderEmbOfFin]; exact huJfin
          have haj : a.val j.castSucc.succ = u := Subtype.ext (by
            simpa [a, arrivalTimeMesh, horizonTimes, s] using congrArg Subtype.val hj)
          have hle_t : a.val j.castSucc.succ ≤ t := haj ▸ hu.2
          have hrge : j.castSucc.succ ≤ r :=
            Finset.le_max' A j.castSucc.succ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle_t⟩)
          have hle : u ≤ a.val r := haj ▸ a.property.1.monotone hrge
          exact (not_lt_of_ge hle) hgt
        have hcu : ContinuousAt ⇑f u := by
          by_contra hnc; exact hnotJ ⟨hu_pos, hu_lt, hnc⟩
        exact hcu.continuousWithinAt
  have hpreconn : IsPreconnected (Set.Icc (a.val r) t) := by
    have h1 : IsPreconnected (Set.Icc (a.val r : ℝ) (t : ℝ)) := isPreconnected_Icc
    have himg : Subtype.val '' Set.Icc (a.val r) t = Set.Icc (a.val r : ℝ) (t : ℝ) := by
      ext x
      constructor
      · rintro ⟨u, ⟨h1', h2'⟩, rfl⟩; exact ⟨h1', h2'⟩
      · rintro ⟨h1', h2'⟩
        exact ⟨⟨x, (a.val r).property.1.trans h1', h2'.trans t.property.2⟩, ⟨h1', h2'⟩, rfl⟩
    have hind : Topology.IsInducing (Subtype.val : Set.Icc (0 : ℝ) T → ℝ) :=
      Topology.IsInducing.subtypeVal
    exact (hind.isPreconnected_image).mp (himg.symm ▸ h1)
  have hconst := (hpreconn.image ⇑f hcont).subsingleton (x := f (a.val r))
    ⟨a.val r, Set.left_mem_Icc.mpr hr_le, rfl⟩ (y := f t) ⟨t, Set.right_mem_Icc.mpr hr_le, rfl⟩
  exact hconst

theorem measurable_halfLine_restrict_borel [MeasurableSpace S] [BorelSpace S]
    {T : ℝ} (hT : 0 < T) [MeasurableSpace (D T S)] [BorelSpace (D T S)] :
    @Measurable _ _ (@borel _ (averagedHalfLineTopology S)) _
      (fun p : HalfLineCadlag S => p.restrict T) := by
  let : MeasurableSpace (HalfLineCadlag S) := @borel _ (averagedHalfLineTopology S)
  intro b hb
  obtain ⟨a, ha, hback⟩ := exists_skorokhodEval_measurableSet (S := S) hT.le hb
  have hpre : (fun p : HalfLineCadlag S => p.restrict T) ⁻¹' b =
      (fun (p : HalfLineCadlag S) (i : SkorokhodEvalIndex T) =>
        p.eval ⟨(skorokhodEvalTime hT.le i : ℝ),
          (skorokhodEvalTime hT.le i).property.1⟩) ⁻¹' a := by
    ext p
    exact (hback (p.restrict T) (mem_finiteMeshPaths_of_finite hT (p.restrict T))).symm
  rw [hpre]
  have hE : Measurable (fun (p : HalfLineCadlag S) (i : SkorokhodEvalIndex T) =>
      p.eval ⟨(skorokhodEvalTime hT.le i : ℝ), (skorokhodEvalTime hT.le i).property.1⟩) :=
    Measurable.of_eval fun i => measurable_eval_from_averagedHalfLineBorel _
  exact hE ha

end DiscreteFiniteMesh

section TimeChangePath

variable {S : Type*} [MetricSpace S]

/-- Time change of a half-line càdlàg path by a continuous strictly monotone clock `G`. -/
noncomputable def timeChangeHalfLine (G : ℝ≥0 → ℝ≥0) (hGc : Continuous G) (hGs : StrictMono G)
    (p : HalfLineCadlag S) : HalfLineCadlag S :=
  ⟨fun t => p.val (G t), by
    constructor
    · intro t
      have hmap : Tendsto G (𝓝[>] t) (𝓝[>] G t) :=
        tendsto_nhdsWithin_iff.mpr ⟨hGc.continuousWithinAt,
          (show ∀ᶠ s in 𝓝[>] t, t < s from self_mem_nhdsWithin).mono fun _ hs => hGs hs⟩
      exact Tendsto.comp (p.property.isRightContinuous (G t)) hmap
    · intro t
      have hmap : Tendsto G (𝓝[<] t) (𝓝[<] G t) :=
        tendsto_nhdsWithin_iff.mpr ⟨hGc.continuousWithinAt,
          (show ∀ᶠ s in 𝓝[<] t, s < t from self_mem_nhdsWithin).mono fun _ hs => hGs hs⟩
      obtain ⟨y, hy⟩ := p.property.tendsto_nhdsLT (G t)
      exact ⟨y, hy.comp hmap⟩⟩

@[simp] theorem timeChangeHalfLine_eval (G : ℝ≥0 → ℝ≥0) (hGc : Continuous G) (hGs : StrictMono G)
    (p : HalfLineCadlag S) (t : ℝ≥0) :
    (timeChangeHalfLine G hGc hGs p).eval t = p.eval (G t) := rfl

theorem measurable_timeChangeHalfLine_borel [MeasurableSpace S] [BorelSpace S]
    [SecondCountableTopology S]
    (G : ℝ≥0 → ℝ≥0) (hGc : Continuous G) (hGs : StrictMono G) :
    @Measurable _ _ (@borel _ (averagedHalfLineTopology S))
      (@borel _ (averagedHalfLineTopology S)) (timeChangeHalfLine (S := S) G hGc hGs) := by
  let : MeasurableSpace (HalfLineCadlag S) := @borel _ (averagedHalfLineTopology S)
  exact measurable_into_averagedHalfLineBorel_iff_eval.mpr fun t =>
    measurable_eval_from_averagedHalfLineBorel (G t)

end TimeChangePath

section TimeChangedCoalescent

variable {S : Type*} [Fintype S] [DecidableEq S] [MetricSpace S]
  [MeasurableSpace S] [DiscreteMeasurableSpace S] [BorelSpace S]

/-- Time-changed law of any finite continuous-time `RateChain S` on `HalfLineCadlag S`. -/
noncomputable def timeChangedHalfLineBorelLaw (R : RateChain S) (G : ℝ≥0 → ℝ≥0)
    (hGc : Continuous G) (hGs : StrictMono G) (x : S) :
    @Measure (HalfLineCadlag S) (@borel _ (averagedHalfLineTopology S)) :=
  @Measure.map _ _ (@borel _ (averagedHalfLineTopology S))
    (@borel _ (averagedHalfLineTopology S))
    (timeChangeHalfLine G hGc hGs) (R.halfLinePathBorelLaw x)

theorem isProbabilityMeasure_timeChangedHalfLineBorelLaw (R : RateChain S) (G : ℝ≥0 → ℝ≥0)
    (hGc : Continuous G) (hGs : StrictMono G) (x : S) :
    @IsProbabilityMeasure (HalfLineCadlag S) (@borel _ (averagedHalfLineTopology S))
      (timeChangedHalfLineBorelLaw R G hGc hGs x) := by
  let : MeasurableSpace (HalfLineCadlag S) := @borel _ (averagedHalfLineTopology S)
  have : IsProbabilityMeasure (R.halfLinePathBorelLaw x) :=
    R.isProbabilityMeasure_halfLinePathBorelLaw x
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_timeChangeHalfLine_borel G hGc hGs).aemeasurable).2 inferInstance

theorem timeChangedHalfLineBorelLaw_eval_fdd (R : RateChain S) (G : ℝ≥0 → ℝ≥0)
    (hGc : Continuous G) (hGs : StrictMono G) (x : S) {k : ℕ}
    (t : Fin k → ℝ≥0) (ht : Monotone t) :
    @Measure.map _ _ (@borel _ (averagedHalfLineTopology S)) _
      (fun p i => p.eval (t i)) (timeChangedHalfLineBorelLaw R G hGc hGs x) =
      R.fdd x (fun i => (G (t i) : ℝ)) := by
  let : MeasurableSpace (HalfLineCadlag S) := @borel _ (averagedHalfLineTopology S)
  have hE : Measurable (fun (p : HalfLineCadlag S) (i : Fin k) => p.eval (t i)) :=
    Measurable.of_eval fun i => measurable_eval_from_averagedHalfLineBorel (t i)
  rw [timeChangedHalfLineBorelLaw,
    Measure.map_map hE (measurable_timeChangeHalfLine_borel G hGc hGs)]
  exact R.halfLinePathBorelLaw_eval_fdd x (G ∘ t) (hGs.monotone.comp ht)

/-- Time-changed `RateChain` on `D T S` obtained by restricting the half-line law. -/
noncomputable def timeChangedCompactLaw (R : RateChain S) (G : ℝ≥0 → ℝ≥0)
    (hGc : Continuous G) (hGs : StrictMono G) (x : S) {T : ℝ}
    [MeasurableSpace (D T S)] : Measure (D T S) :=
  @Measure.map _ _ (@borel _ (averagedHalfLineTopology S)) _
    (fun p : HalfLineCadlag S => p.restrict T)
    (timeChangedHalfLineBorelLaw R G hGc hGs x)

theorem isProbabilityMeasure_timeChangedCompactLaw (R : RateChain S) (G : ℝ≥0 → ℝ≥0)
    (hGc : Continuous G) (hGs : StrictMono G) (x : S) {T : ℝ} (hT : 0 < T)
    [MeasurableSpace (D T S)] [BorelSpace (D T S)] :
    IsProbabilityMeasure (timeChangedCompactLaw R G hGc hGs x (T := T)) := by
  let : MeasurableSpace (HalfLineCadlag S) := @borel _ (averagedHalfLineTopology S)
  have : IsProbabilityMeasure (timeChangedHalfLineBorelLaw R G hGc hGs x) :=
    isProbabilityMeasure_timeChangedHalfLineBorelLaw R G hGc hGs x
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_halfLine_restrict_borel hT).aemeasurable).2 inferInstance

/-- Time-changed `RateChain` compact-horizon probability measure on `D T S`. -/
noncomputable def timeChangedCompactProbLaw (R : RateChain S) (G : ℝ≥0 → ℝ≥0)
    (hGc : Continuous G) (hGs : StrictMono G) (x : S) {T : ℝ} (hT : 0 < T)
    [MeasurableSpace (D T S)] [BorelSpace (D T S)] : ProbabilityMeasure (D T S) :=
  ⟨timeChangedCompactLaw R G hGc hGs x (T := T),
    isProbabilityMeasure_timeChangedCompactLaw R G hGc hGs x hT⟩

/-- Time-changed `RateChain` half-line probability measure on `HalfLineCadlag S`. -/
noncomputable def timeChangedHalfLineProbLaw (R : RateChain S) (G : ℝ≥0 → ℝ≥0)
    (hGc : Continuous G) (hGs : StrictMono G) (x : S) :
    @ProbabilityMeasure (HalfLineCadlag S) (@borel _ (averagedHalfLineTopology S)) :=
  ⟨timeChangedHalfLineBorelLaw R G hGc hGs x,
    isProbabilityMeasure_timeChangedHalfLineBorelLaw R G hGc hGs x⟩

end TimeChangedCoalescent

section HalfLineSkorokhodConvergence

variable {S : Type*} [Fintype S] [PartialOrder S] [MetricSpace S]
  [MeasurableSpace S] [DiscreteMeasurableSpace S] [BorelSpace S]

/-- Half-line Borel law of an inhomogeneous discrete chain embedded on a step-`c` grid. -/
noncomputable def inhomHalfLineGridBorelLaw (C : ℕ → FinChain S) {c : ℝ} (hc : 0 < c) (x : S) :
    @Measure (HalfLineCadlag S) (@borel _ (averagedHalfLineTopology S)) :=
  @Measure.map _ _ _ (@borel _ (averagedHalfLineTopology S))
    (HalfLineCadlag.grid hc) (inhomPathLaw C x)

omit [PartialOrder S] in
theorem isProbabilityMeasure_inhomHalfLineGridBorelLaw (C : ℕ → FinChain S) {c : ℝ}
    (hc : 0 < c) (x : S) :
    @IsProbabilityMeasure (HalfLineCadlag S) (@borel _ (averagedHalfLineTopology S))
      (inhomHalfLineGridBorelLaw C hc x) := by
  let : MeasurableSpace (HalfLineCadlag S) := @borel _ (averagedHalfLineTopology S)
  have : IsProbabilityMeasure (inhomPathLaw C x) := isProbabilityMeasure_inhomPathLaw C x
  exact (Measure.isProbabilityMeasure_map_iff
    (HalfLineCadlag.measurable_grid_borel hc).aemeasurable).2 inferInstance

/-- Half-line grid probability measure on `HalfLineCadlag S`. -/
noncomputable def inhomHalfLineGridProbLaw (C : ℕ → FinChain S) {c : ℝ} (hc : 0 < c) (x : S) :
    @ProbabilityMeasure (HalfLineCadlag S) (@borel _ (averagedHalfLineTopology S)) :=
  ⟨inhomHalfLineGridBorelLaw C hc x, isProbabilityMeasure_inhomHalfLineGridBorelLaw C hc x⟩

/-- Compact-horizon law on `D T S` of an inhomogeneous discrete chain on a step-`c` grid. -/
noncomputable def inhomCompactGridLaw (C : ℕ → FinChain S) {c T : ℝ} (hT : 0 < T) (x : S)
    [MeasurableSpace (D T S)] : Measure (D T S) :=
  (inhomPathLaw C x).map (integerGridPath c hT)

omit [PartialOrder S] in
theorem isProbabilityMeasure_inhomCompactGridLaw (C : ℕ → FinChain S) {c T : ℝ} (hT : 0 < T)
    (x : S) [MeasurableSpace (D T S)] [BorelSpace (D T S)] :
    IsProbabilityMeasure (inhomCompactGridLaw C (c := c) hT x) := by
  have : IsProbabilityMeasure (inhomPathLaw C x) := isProbabilityMeasure_inhomPathLaw C x
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_integerGridPath c hT).aemeasurable).2 inferInstance

/-- Compact-horizon grid probability measure on `D T S`. -/
noncomputable def inhomCompactGridProbLaw (C : ℕ → FinChain S) {c T : ℝ} (hT : 0 < T) (x : S)
    [MeasurableSpace (D T S)] [BorelSpace (D T S)] : ProbabilityMeasure (D T S) :=
  ⟨inhomCompactGridLaw C (c := c) hT x, isProbabilityMeasure_inhomCompactGridLaw C hT x⟩

omit [PartialOrder S] [MetricSpace S] [BorelSpace S] in
private theorem measure_real_step_jump_union_le (C : ℕ → FinChain S) (x : S)
    {a b : ℕ} {B : ℝ}
    (hstep : ∀ k, a ≤ k → k < b → ∀ s : S, 1 - (C k).P s s ≤ B) :
    (inhomPathLaw C x).real {ω | ∃ k ∈ Ico a b, ω k ≠ ω (k + 1)} ≤
      ((b - a : ℕ) : ℝ) * B := by
  have : IsProbabilityMeasure (inhomPathLaw C x) := isProbabilityMeasure_inhomPathLaw C x
  have hset : {ω : ℕ → S | ∃ k ∈ Ico a b, ω k ≠ ω (k + 1)} =
      ⋃ k ∈ Ico a b, {ω : ℕ → S | ω k ≠ ω (k + 1)} := by
    ext ω; simp
  rw [hset]
  calc (inhomPathLaw C x).real (⋃ k ∈ Ico a b, {ω : ℕ → S | ω k ≠ ω (k + 1)})
      ≤ ∑ k ∈ Ico a b, (inhomPathLaw C x).real {ω : ℕ → S | ω k ≠ ω (k + 1)} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _k ∈ Ico a b, B :=
        Finset.sum_le_sum fun k hk =>
          inhomPathLaw_real_step_ne C x k (hstep k (Finset.mem_Ico.mp hk).1
            (Finset.mem_Ico.mp hk).2)
    _ = ((b - a : ℕ) : ℝ) * B := by simp [Nat.card_Ico]

omit [PartialOrder S] [MetricSpace S] [BorelSpace S] in
private theorem measure_real_close_jump_pair_le (C : ℕ → FinChain S) (x : S)
    (K W : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hstep : ∀ k < K, ∀ s : S, 1 - (C k).P s s ≤ B) :
    (inhomPathLaw C x).real
      {ω | ∃ i < K, ∃ j < K, i < j ∧ j ≤ i + W ∧ ω i ≠ ω (i + 1) ∧ ω j ≠ ω (j + 1)} ≤
      (K : ℝ) * (W : ℝ) * B ^ 2 := by
  classical
  have : IsProbabilityMeasure (inhomPathLaw C x) := isProbabilityMeasure_inhomPathLaw C x
  let P := (range K ×ˢ range K).filter fun p => p.1 < p.2 ∧ p.2 ≤ p.1 + W
  have hset : {ω : ℕ → S | ∃ i < K, ∃ j < K, i < j ∧ j ≤ i + W ∧
        ω i ≠ ω (i + 1) ∧ ω j ≠ ω (j + 1)} =
      ⋃ p ∈ P, {ω : ℕ → S | ω p.1 ≠ ω (p.1 + 1) ∧ ω p.2 ≠ ω (p.2 + 1)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range, P]
    constructor
    · rintro ⟨i, hi, j, hj, hij, hW, h1, h2⟩
      exact ⟨(i, j), ⟨⟨hi, hj⟩, hij, hW⟩, h1, h2⟩
    · rintro ⟨⟨i, j⟩, ⟨⟨hi, hj⟩, hij, hW⟩, h1, h2⟩
      exact ⟨i, hi, j, hj, hij, hW, h1, h2⟩
  have hcard : P.card ≤ K * W := by
    calc P.card
        ≤ (Finset.biUnion (range K) fun i => (Ioc i (i + W)).image fun j => (i, j)).card := by
          refine Finset.card_le_card fun p hp => ?_
          obtain ⟨hprod, hij, hW⟩ := Finset.mem_filter.mp hp
          have hi := (Finset.mem_product.mp hprod).1
          exact Finset.mem_biUnion.mpr ⟨p.1, hi, Finset.mem_image.mpr
            ⟨p.2, Finset.mem_Ioc.mpr ⟨hij, hW⟩, rfl⟩⟩
      _ ≤ ∑ i ∈ range K, ((Ioc i (i + W)).image fun j => (i, j)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ range K, W := Finset.sum_le_sum fun i _ =>
          Finset.card_image_le.trans (by simp [Nat.card_Ioc])
      _ = K * W := by simp
  rw [hset]
  calc (inhomPathLaw C x).real
        (⋃ p ∈ P, {ω : ℕ → S | ω p.1 ≠ ω (p.1 + 1) ∧ ω p.2 ≠ ω (p.2 + 1)})
      ≤ ∑ p ∈ P, (inhomPathLaw C x).real {ω | ω p.1 ≠ ω (p.1 + 1) ∧ ω p.2 ≠ ω (p.2 + 1)} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _p ∈ P, B * B := Finset.sum_le_sum fun p hp => by
        obtain ⟨hprod, hij, _⟩ := Finset.mem_filter.mp hp
        obtain ⟨hi, hj⟩ := Finset.mem_product.mp hprod
        exact inhomPathLaw_real_two_steps_ne C x hij
          (hstep p.1 (Finset.mem_range.mp hi)) (hstep p.2 (Finset.mem_range.mp hj)) hB
    _ = (P.card : ℝ) * B ^ 2 := by simp [sq]
    _ ≤ (K : ℝ) * (W : ℝ) * B ^ 2 := by
        have hcardR : (P.card : ℝ) ≤ (K : ℝ) * (W : ℝ) := by exact_mod_cast hcard
        exact mul_le_mul_of_nonneg_right hcardR (sq_nonneg B)

/-- Compactness bound for separated-mesh paths of an inhomogeneous coarsening chain on `[0, T]`. -/
theorem inhomCompactGrid_separatedMesh_compl_le
    (C : ℕ → FinChain S) (hmono : ∀ k a b, (C k).P a b ≠ 0 → a ≤ b)
    {c T δ B : ℝ} (hc : 0 < c) (hT : 0 < T) (hδ : 0 < δ) (hδT : δ ≤ T) (hB : 0 ≤ B)
    (hstep : ∀ k < ⌊T / c⌋₊, ∀ s : S, 1 - (C k).P s s ≤ B * c) (x : S)
    [MeasurableSpace (D T S)] [BorelSpace (D T S)] :
    let K_set := {f : D T S | ∃ n ≤ Fintype.card S, ∃ a : StrictTimeMesh n T,
      ∃ z : Fin (n + 2) → S,
        (∀ i j, i < j → (a.val i : ℝ) + δ ≤ (a.val j : ℝ)) ∧ f = timeMeshPath a z}
    (inhomCompactGridLaw C (c := c) hT x).real K_setᶜ ≤
      (2 * B * (δ + 2 * c)) + (B ^ 2 * T * (δ + c)) := by
  classical
  intro K_set
  have : IsProbabilityMeasure (inhomPathLaw C x) := isProbabilityMeasure_inhomPathLaw C x
  have hKcomp : IsCompact K_set := isCompact_separated_timeMeshPaths hδ (Fintype.card S)
  have hKmeas : MeasurableSet K_setᶜ := hKcomp.isClosed.measurableSet.compl
  rw [inhomCompactGridLaw, measureReal_def,
    Measure.map_apply (measurable_integerGridPath c hT) hKmeas, ← measureReal_def]
  let K := ⌊T / c⌋₊
  let W := ⌊δ / c⌋₊ + 1
  let A_left := {ω : ℕ → S | ∃ i ∈ Ico 0 (min K (⌊δ / c⌋₊ + 1)), ω i ≠ ω (i + 1)}
  let A_right := {ω : ℕ → S | ∃ i ∈ Ico (K - (⌊δ / c⌋₊ + 2)) K, ω i ≠ ω (i + 1)}
  let A_pair := {ω : ℕ → S | ∃ i < K, ∃ j < K, i < j ∧ j ≤ i + W ∧
    ω i ≠ ω (i + 1) ∧ ω j ≠ ω (j + 1)}
  have hsub : integerGridPath c hT ⁻¹' K_setᶜ ∩ {ω | Monotone ω} ⊆
      A_left ∪ (A_right ∪ A_pair) := by
    intro ω ⟨hnotK, hωm⟩
    by_contra hnone
    simp only [Set.mem_union, not_or] at hnone
    obtain ⟨hL, hR, hP⟩ := hnone
    apply hnotK
    refine integerGridPath_has_separated_timeMesh hc hT hδ hδT ω (Fintype.card S)
      (gridChangeIndices_card_le_of_monotone hωm K) ?_ ?_
    · intro i hi
      obtain ⟨hiK, hine⟩ := mem_gridChangeIndices.mp hi
      constructor
      · by_contra hlt
        push Not at hlt
        have hi1 : i < ⌊δ / c⌋₊ + 1 := by
          have : ((i + 1 : ℕ) : ℝ) < δ / c := (lt_div_iff₀ hc).mpr hlt
          have hfl : i + 1 ≤ ⌊δ / c⌋₊ := Nat.le_floor this.le
          omega
        exact hL ⟨i, Finset.mem_Ico.mpr ⟨Nat.zero_le _, lt_min hiK hi1⟩, hine⟩
      · by_contra hlt
        push Not at hlt
        have hflT1 : (K : ℝ) * c ≤ T :=
          (mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg hT.le hc.le)) hc.le).trans_eq
            (div_mul_cancel₀ T hc.ne')
        have hflδ : δ < ((⌊δ / c⌋₊ + 1 : ℕ) : ℝ) * c := by
          have := Nat.lt_floor_add_one (δ / c)
          have h1 := (div_lt_iff₀ hc).mp this
          simpa [Nat.cast_add, Nat.cast_one] using h1
        have hbig : K - (⌊δ / c⌋₊ + 2) ≤ i := by
          have h1 : (K : ℝ) * c <
              ((i + 1 : ℕ) : ℝ) * c + ((⌊δ / c⌋₊ + 1 : ℕ) : ℝ) * c := by
            linarith
          have h2 : (K : ℝ) < ((i + 1 + (⌊δ / c⌋₊ + 1) : ℕ) : ℝ) := by
            push_cast at h1 ⊢; nlinarith
          have h3 : K < i + 1 + (⌊δ / c⌋₊ + 1) := by exact_mod_cast h2
          omega
        exact hR ⟨i, Finset.mem_Ico.mpr ⟨hbig, hiK⟩, hine⟩
    · intro i hi j hj hij
      obtain ⟨hiK, hine⟩ := mem_gridChangeIndices.mp hi
      obtain ⟨hjK, hjne⟩ := mem_gridChangeIndices.mp hj
      by_contra hlt
      push Not at hlt
      have hdiff : ((j - i : ℕ) : ℝ) * c < δ := by
        rw [Nat.cast_sub hij.le]
        push_cast at hlt
        linarith
      have hle : j - i ≤ ⌊δ / c⌋₊ := Nat.le_floor ((lt_div_iff₀ hc).mpr hdiff).le
      exact hP ⟨i, hiK, j, hjK, hij, by dsimp [W]; omega, hine, hjne⟩
  have hae : ∀ᵐ ω ∂inhomPathLaw C x, ω ∈ {ω | Monotone ω} := ae_monotone_inhomPathLaw C x hmono
  have hpre_eq : (inhomPathLaw C x).real (integerGridPath c hT ⁻¹' K_setᶜ) =
      (inhomPathLaw C x).real (integerGridPath c hT ⁻¹' K_setᶜ ∩ {ω | Monotone ω}) := by
    refine measureReal_congr ?_
    filter_upwards [hae] with ω hω
    exact propext ⟨fun h => ⟨h, hω⟩, fun h => h.1⟩
  rw [hpre_eq]
  have h1 := measureReal_mono hsub (measure_ne_top (inhomPathLaw C x) _)
  have h2 : (inhomPathLaw C x).real (A_left ∪ (A_right ∪ A_pair)) ≤
      (inhomPathLaw C x).real A_left + (inhomPathLaw C x).real A_right +
        (inhomPathLaw C x).real A_pair := by
    linarith [measureReal_union_le (μ := inhomPathLaw C x) A_left (A_right ∪ A_pair),
      measureReal_union_le (μ := inhomPathLaw C x) A_right A_pair]
  have hL_bd : (inhomPathLaw C x).real A_left ≤ (⌊δ / c⌋₊ + 1 : ℝ) * (B * c) := by
    have h := measure_real_step_jump_union_le C x (a := 0) (b := min K (⌊δ / c⌋₊ + 1))
      (fun k _ hk => hstep k (lt_of_lt_of_le hk (min_le_left _ _)))
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg hB hc.le))
    have : min K (⌊δ / c⌋₊ + 1) - 0 ≤ ⌊δ / c⌋₊ + 1 := (Nat.sub_zero _).le.trans (min_le_right _ _)
    exact_mod_cast this
  have hR_bd : (inhomPathLaw C x).real A_right ≤ (⌊δ / c⌋₊ + 2 : ℝ) * (B * c) := by
    have h := measure_real_step_jump_union_le C x (a := K - (⌊δ / c⌋₊ + 2)) (b := K)
      (fun k _ hk => hstep k hk)
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg hB hc.le))
    have : K - (K - (⌊δ / c⌋₊ + 2)) ≤ ⌊δ / c⌋₊ + 2 := by omega
    exact_mod_cast this
  have hP_bd : (inhomPathLaw C x).real A_pair ≤ (K : ℝ) * (W : ℝ) * (B * c) ^ 2 :=
    measure_real_close_jump_pair_le C x K W (mul_nonneg hB hc.le) hstep
  have hflδ : (⌊δ / c⌋₊ : ℝ) * c ≤ δ :=
    (mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg hδ.le hc.le)) hc.le).trans_eq
      (div_mul_cancel₀ δ hc.ne')
  have hflT : (K : ℝ) * c ≤ T :=
    (mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg hT.le hc.le)) hc.le).trans_eq
      (div_mul_cancel₀ T hc.ne')
  have hsumLR : (⌊δ / c⌋₊ + 1 : ℝ) * (B * c) + (⌊δ / c⌋₊ + 2 : ℝ) * (B * c) ≤
      2 * B * (δ + 2 * c) := by
    have h1' : (⌊δ / c⌋₊ + 1 : ℝ) * (B * c) = B * ((⌊δ / c⌋₊ : ℝ) * c + c) := by ring
    have h2' : (⌊δ / c⌋₊ + 2 : ℝ) * (B * c) = B * ((⌊δ / c⌋₊ : ℝ) * c + 2 * c) := by ring
    nlinarith
  have hprodP : (K : ℝ) * (W : ℝ) * (B * c) ^ 2 ≤ B ^ 2 * T * (δ + c) := by
    have hW : (W : ℝ) * c ≤ δ + c := by
      dsimp [W]; push_cast; linarith
    have heq : (K : ℝ) * (W : ℝ) * (B * c) ^ 2 = B ^ 2 * ((K : ℝ) * c) * ((W : ℝ) * c) := by ring
    rw [heq]
    have hWc_nn : 0 ≤ (W : ℝ) * c := by positivity
    nlinarith [sq_nonneg B, mul_le_mul hflT hW hWc_nn hT.le]
  linarith [h1.trans h2]

omit [PartialOrder S] in
/-- Window oscillation bound for an inhomogeneous discrete grid chain. -/
theorem inhomCompactGrid_window_osc_le (C : ℕ → FinChain S) {c T l u B : ℝ}
    (hc : 0 < c) (hT : 0 < T) (hl : 0 ≤ l) (hlu : l < u) (hu : u ≤ T) (hB : 0 ≤ B)
    (hstep : ∀ k < ⌊T / c⌋₊, ∀ s : S, 1 - (C k).P s s ≤ B * c) (x : S)
    [MeasurableSpace (D T S)] [BorelSpace (D T S)] :
    (inhomCompactGridLaw C (c := c) hT x).real (pathOscillatesOn l u) ≤
      B * (u - l + c) := by
  have : IsProbabilityMeasure (inhomPathLaw C x) := isProbabilityMeasure_inhomPathLaw C x
  rw [inhomCompactGridLaw, measureReal_def,
    Measure.map_apply (measurable_integerGridPath c hT)
      (isOpen_pathOscillatesOn l u).measurableSet, ← measureReal_def]
  let a := ⌊l / c⌋₊
  let b := ⌊u / c⌋₊
  have hbT : b ≤ ⌊T / c⌋₊ := Nat.floor_mono (div_le_div_of_nonneg_right hu hc.le)
  have hsub : integerGridPath c hT ⁻¹' pathOscillatesOn l u ⊆
      {ω : ℕ → S | ∃ k ∈ Ico a b, ω k ≠ ω (k + 1)} := by
    intro ω ⟨t, s, htl, htu, hsl, hsu, hne⟩
    rw [integerGridPath_apply hc hT, integerGridPath_apply hc hT] at hne
    by_contra hno
    have hno' : ∀ k ∈ Ico a b, ω k = ω (k + 1) := fun k hk =>
      not_ne_iff.mp fun h => hno ⟨k, hk, h⟩
    have hconst : ∀ r : ℕ, a ≤ r → r ≤ b → ω a = ω r := by
      intro r har
      induction r, har using Nat.le_induction with
      | base => intro _; rfl
      | succ r har ih =>
        intro hrb
        exact (ih (Nat.le_of_succ_le hrb)).trans
          (hno' r (Finset.mem_Ico.mpr ⟨har, Nat.lt_of_succ_le hrb⟩))
    have ht1 : a ≤ ⌊(t : ℝ) / c⌋₊ := Nat.floor_mono (div_le_div_of_nonneg_right htl.le hc.le)
    have ht2 : ⌊(t : ℝ) / c⌋₊ ≤ b := Nat.floor_mono (div_le_div_of_nonneg_right htu.le hc.le)
    have hs1 : a ≤ ⌊(s : ℝ) / c⌋₊ := Nat.floor_mono (div_le_div_of_nonneg_right hsl.le hc.le)
    have hs2 : ⌊(s : ℝ) / c⌋₊ ≤ b := Nat.floor_mono (div_le_div_of_nonneg_right hsu.le hc.le)
    exact hne ((hconst _ ht1 ht2).symm.trans (hconst _ hs1 hs2))
  have h1 := (measureReal_mono hsub (measure_ne_top (inhomPathLaw C x) _)).trans
    (measure_real_step_jump_union_le C x (a := a) (b := b)
      (fun k _ hk => hstep k (lt_of_lt_of_le hk hbT)))
  have hab : a ≤ b := Nat.floor_mono (div_le_div_of_nonneg_right hlu.le hc.le)
  have hba : ((b - a : ℕ) : ℝ) * c ≤ u - l + c := by
    rw [Nat.cast_sub hab]
    have hb_le : (b : ℝ) * c ≤ u :=
      (mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg (hl.trans hlu.le) hc.le))
        hc.le).trans_eq (div_mul_cancel₀ u hc.ne')
    have ha_gt : l - c < (a : ℝ) * c := by
      have := Nat.lt_floor_add_one (l / c)
      have h1' := (div_lt_iff₀ hc).mp this
      linarith
    linarith
  have heq : ((b - a : ℕ) : ℝ) * (B * c) = B * (((b - a : ℕ) : ℝ) * c) := by ring
  rw [heq] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left hba hB)

omit [PartialOrder S] in
/-- Monotone FDD convergence from inhomogeneous transition-matrix convergence. -/
theorem tendsto_inhomHalfLineGrid_fdd_singleton [DecidableEq S]
    (C : ℕ → ℕ → FinChain S) (c : ℕ → ℝ) (hc : ∀ m, 0 < c m)
    (R : RateChain S) (G : ℝ≥0 → ℝ≥0) (hGc : Continuous G) (hGs : StrictMono G) (hG0 : G 0 = 0)
    (x : S)
    (hmat : ∀ (s t : ℝ≥0), s ≤ t → ∀ a b : S,
      Tendsto (fun m => matProd (fun k => (C m k).P) ⌊(s : ℝ) / c m⌋₊
        (⌊(t : ℝ) / c m⌋₊ - ⌊(s : ℝ) / c m⌋₊) a b)
        atTop (𝓝 (R.semigroup ((G t : ℝ) - (G s : ℝ)) a b)))
    {k : ℕ} (t : Fin k → ℝ≥0) (ht : Monotone t) (y : Fin k → S) :
    Tendsto
      (fun m => (@Measure.real _ (@borel _ (averagedHalfLineTopology S))
        (inhomHalfLineGridBorelLaw (C m) (hc m) x) {p | ∀ i, p.eval (t i) = y i}))
      atTop
      (𝓝 (@Measure.real _ (@borel _ (averagedHalfLineTopology S))
        (timeChangedHalfLineBorelLaw R G hGc hGs x) {p | ∀ i, p.eval (t i) = y i})) := by
  let : MeasurableSpace (HalfLineCadlag S) := @borel _ (averagedHalfLineTopology S)
  let E (p : HalfLineCadlag S) (i : Fin k) : S := p.eval (t i)
  have hE : Measurable E := Measurable.of_eval fun i =>
    measurable_eval_from_averagedHalfLineBorel (t i)
  have hset : {p : HalfLineCadlag S | ∀ i, p.eval (t i) = y i} = E ⁻¹' {y} := by
    ext p; simp [E, funext_iff]
  have htarget : (timeChangedHalfLineBorelLaw R G hGc hGs x).real
      {p | ∀ i, p.eval (t i) = y i} = R.fddMass x (fun i => (G (t i) : ℝ)) y := by
    rw [measureReal_def, hset, ← Measure.map_apply hE (measurableSet_singleton y),
      timeChangedHalfLineBorelLaw_eval_fdd R G hGc hGs x t ht, R.fdd_apply_singleton,
      ENNReal.toReal_ofReal (R.fddMass_nonneg x (fun i j hij => NNReal.coe_le_coe.mpr
        (hGs.monotone (ht hij))) (fun i => NNReal.coe_nonneg _) y)]
  rw [htarget]
  have hfin (m : ℕ) : (inhomHalfLineGridBorelLaw (C m) (hc m) x).real
      {p | ∀ i, p.eval (t i) = y i} =
      chainProd (fun i =>
        matProd (fun j => (C m j).P)
          ((Fin.cons 0 (fun l => ⌊(t l : ℝ) / c m⌋₊) : Fin (k + 1) → ℕ) i.castSucc)
          (⌊(t i : ℝ) / c m⌋₊ -
            (Fin.cons 0 (fun l => ⌊(t l : ℝ) / c m⌋₊) : Fin (k + 1) → ℕ) i.castSucc)) x y := by
    rw [inhomHalfLineGridBorelLaw, measureReal_def,
      Measure.map_apply (HalfLineCadlag.measurable_grid_borel (hc m))
        (hset ▸ hE (measurableSet_singleton y)), ← measureReal_def]
    have hpre : HalfLineCadlag.grid (hc m) ⁻¹' {p : HalfLineCadlag S | ∀ i, p.eval (t i) = y i} =
        {ω : ℕ → S | ∀ i, ω ⌊(t i : ℝ) / c m⌋₊ = y i} := by
      ext ω; simp [HalfLineCadlag.eval_grid]
    rw [hpre]
    exact inhomPathLaw_real_fdd (C m) (fun l => ⌊(t l : ℝ) / c m⌋₊)
      (fun a b hab => Nat.floor_mono (div_le_div_of_nonneg_right (NNReal.coe_le_coe.mpr (ht hab))
        (hc m).le)) x y
  simp_rw [hfin]
  rw [R.fddMass_eq_chainProd]
  unfold chainProd
  refine tendsto_finsetProd _ fun i _ => ?_
  cases k with
  | zero => exact i.elim0
  | succ k' =>
    refine Fin.cases ?_ (fun j => ?_) i
    · have h1 (m : ℕ) : (Fin.cons 0 (fun l => ⌊(t l : ℝ) / c m⌋₊) : Fin (k' + 2) → ℕ)
          (0 : Fin (k' + 1)).castSucc = ⌊((0 : ℝ≥0) : ℝ) / c m⌋₊ := by
        simp [Fin.castSucc_zero]
      have h2 : (Fin.cons 0 (fun l => (G (t l) : ℝ)) : Fin (k' + 2) → ℝ)
          (0 : Fin (k' + 1)).castSucc = (G 0 : ℝ) := by
        simp [Fin.castSucc_zero, hG0]
      simp_rw [h1]
      rw [h2]
      exact hmat 0 (t 0) zero_le _ _
    · have h1 (m : ℕ) : (Fin.cons 0 (fun l => ⌊(t l : ℝ) / c m⌋₊) : Fin (k' + 2) → ℕ)
          j.succ.castSucc = ⌊(t j.castSucc : ℝ) / c m⌋₊ := by
        rw [← Fin.succ_castSucc, Fin.cons_succ]
      have h2 : (Fin.cons 0 (fun l => (G (t l) : ℝ)) : Fin (k' + 2) → ℝ)
          j.succ.castSucc = (G (t j.castSucc) : ℝ) := by
        rw [← Fin.succ_castSucc, Fin.cons_succ]
      simp_rw [h1]
      rw [h2]
      exact hmat (t j.castSucc) (t j.succ) (ht Fin.castSucc_lt_succ.le) _ _

/-- Compact-horizon Skorokhod `J₁` convergence on `D T S` for inhomogeneous coarsening chains.
    Source: freund2020, sec. 2, pp. 3–7; ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem tendsto_inhomCompactGrid_skorokhod [DecidableEq S]
    (C : ℕ → ℕ → FinChain S) (hmono : ∀ m k a b, (C m k).P a b ≠ 0 → a ≤ b)
    (c : ℕ → ℝ) (hc : ∀ m, 0 < c m) (hc0 : Tendsto c atTop (𝓝 0))
    (R : RateChain S) (G : ℝ≥0 → ℝ≥0) (hGc : Continuous G) (hGs : StrictMono G) (hG0 : G 0 = 0)
    (x : S) {T : ℝ} (hT : 0 < T)
    (hjump : ∃ B : ℝ, 0 ≤ B ∧
      ∀ᶠ m in atTop, ∀ k < ⌊T / c m⌋₊, ∀ s : S, 1 - (C m k).P s s ≤ B * c m)
    (hmat : ∀ (s t : ℝ≥0), s ≤ t → ∀ a b : S,
      Tendsto (fun m => matProd (fun k => (C m k).P) ⌊(s : ℝ) / c m⌋₊
        (⌊(t : ℝ) / c m⌋₊ - ⌊(s : ℝ) / c m⌋₊) a b)
        atTop (𝓝 (R.semigroup ((G t : ℝ) - (G s : ℝ)) a b)))
    [MeasurableSpace (D T S)] [BorelSpace (D T S)] :
    Tendsto
      (fun m => inhomCompactGridProbLaw (C m) (c := c m) hT x)
      atTop
      (𝓝 (timeChangedCompactProbLaw R G hGc hGs x hT)) := by
  let : MeasurableSpace (HalfLineCadlag S) := @borel _ (averagedHalfLineTopology S)
  let μ (m : ℕ) : ProbabilityMeasure (D T S) := inhomCompactGridProbLaw (C m) (c := c m) hT x
  let ν : ProbabilityMeasure (D T S) := timeChangedCompactProbLaw R G hGc hGs x hT
  obtain ⟨B, hB, hstep⟩ := hjump
  have hmesh : ∀ ζ : ℝ≥0∞, 0 < ζ → ∃ K : Set (D T S),
      IsCompact K ∧ K ⊆ finiteMeshPaths T S ∧ ∀ᶠ m in atTop, (μ m : Measure (D T S)) Kᶜ ≤ ζ := by
    intro ζ hζ
    have hζ_pos : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r ≤ ζ := by
      rcases eq_or_ne ζ ⊤ with rfl | htop
      · exact ⟨1, zero_lt_one, le_top⟩
      · exact ⟨ζ.toReal, ENNReal.toReal_pos hζ.ne' htop, by rw [ENNReal.ofReal_toReal htop]⟩
    obtain ⟨r, hr, hrζ⟩ := hζ_pos
    let δ := min T (r / (4 * B + 2 * B ^ 2 * T + 1))
    have hδ : 0 < δ := lt_min hT (by positivity)
    have hδT : δ ≤ T := min_le_left _ _
    let K_set : Set (D T S) :=
      {f : D T S | ∃ n ≤ Fintype.card S, ∃ a : StrictTimeMesh n T, ∃ z : Fin (n + 2) → S,
        (∀ i l, i < l → (a.val i : ℝ) + δ ≤ (a.val l : ℝ)) ∧ f = timeMeshPath a z}
    refine ⟨K_set, isCompact_separated_timeMeshPaths hδ (Fintype.card S), ?_, ?_⟩
    · rintro f ⟨n, _, a, z, _, rfl⟩
      exact Set.mem_iUnion.mpr ⟨n, ⟨a, z⟩, rfl⟩
    · have hlim : Tendsto (fun m => (2 * B * (δ + 2 * c m)) + (B ^ 2 * T * (δ + c m)))
          atTop (𝓝 (2 * B * δ + B ^ 2 * T * δ)) := by
        have h1 : Tendsto (fun m => 2 * B * (δ + 2 * c m)) atTop (𝓝 (2 * B * δ)) := by
          simpa using ((hc0.const_mul 2).const_add δ).const_mul (2 * B)
        have h2 : Tendsto (fun m => B ^ 2 * T * (δ + c m)) atTop (𝓝 (B ^ 2 * T * δ)) := by
          simpa using (hc0.const_add δ).const_mul (B ^ 2 * T)
        exact h1.add h2
      have hlt : 2 * B * δ + B ^ 2 * T * δ < r := by
        have hδle : δ ≤ r / (4 * B + 2 * B ^ 2 * T + 1) := min_le_right _ _
        have hden : 0 < 4 * B + 2 * B ^ 2 * T + 1 := by positivity
        have hmul : (4 * B + 2 * B ^ 2 * T + 1) * δ ≤ r := (le_div_iff₀' hden).mp hδle
        nlinarith [sq_nonneg B]
      filter_upwards [hstep, hlim.eventually (Iio_mem_nhds hlt)] with m hsm hlm
      have hbd := inhomCompactGrid_separatedMesh_compl_le (C m) (hmono m) (hc m) hT hδ hδT hB
        hsm x
      have hreal : (μ m : Measure (D T S)).real K_setᶜ ≤ r := hbd.trans hlm.le
      rw [← ENNReal.ofReal_toReal (measure_ne_top (μ m : Measure (D T S)) K_setᶜ)]
      exact (ENNReal.ofReal_le_ofReal hreal).trans hrζ
  have htight : IsTightMeasureSet (Set.range fun m => (μ m : Measure (D T S))) := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro η hη
    obtain ⟨K_tail, hK_tail, _, htail⟩ := hmesh η hη
    obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp htail
    let K_init : Set (D T S) :=
      ⋃ m : Fin M₀, Set.range (integerGridPath (S := S) (c m.1) hT)
    have hK_init : IsCompact K_init :=
      isCompact_iUnion fun m => (finite_integerGridPath_range hT (c m.1)).isCompact
    refine ⟨K_init ∪ K_tail, hK_init.union hK_tail, ?_⟩
    rintro _ ⟨m, rfl⟩
    by_cases hm : m < M₀
    · have hsub : Set.range (integerGridPath (S := S) (c m) hT) ⊆ K_init ∪ K_tail :=
        (Set.subset_iUnion (fun i : Fin M₀ => Set.range (integerGridPath (S := S) (c i.1) hT))
          ⟨m, hm⟩).trans Set.subset_union_left
      have hzero : (μ m : Measure (D T S)) (K_init ∪ K_tail)ᶜ = 0 := by
        change (inhomPathLaw (C m) x).map (integerGridPath (c m) hT) (K_init ∪ K_tail)ᶜ = 0
        rw [Measure.map_apply (measurable_integerGridPath (c m) hT)
          (hK_init.union hK_tail).isClosed.measurableSet.compl]
        have hemp : integerGridPath (c m) hT ⁻¹' (K_init ∪ K_tail)ᶜ = ∅ := by
          ext ω; simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false,
            iff_false, not_not]
          exact hsub ⟨ω, rfl⟩
        rw [hemp, measure_empty]
      rw [hzero]; exact bot_le
    · exact (measure_mono (Set.compl_subset_compl.mpr Set.subset_union_right)).trans
        (hM₀ m (not_lt.mp hm))
  have hν : ∀ᵐ f ∂(ν : Measure (D T S)), f ∈ finiteMeshPaths T S :=
    Eventually.of_forall fun f => mem_finiteMeshPaths_of_finite hT f
  have hwindow : ∀ t : ℝ, 0 < t → t < T → ∀ ζ : ℝ≥0∞, 0 < ζ →
      ∃ δ : ℝ, 0 < δ ∧
        ∀ᶠ m in atTop, (μ m : Measure (D T S)) (pathOscillatesOn (t - δ) (t + δ)) ≤ ζ := by
    intro t ht0 htT ζ hζ
    have hζ_pos : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r ≤ ζ := by
      rcases eq_or_ne ζ ⊤ with rfl | htop
      · exact ⟨1, zero_lt_one, le_top⟩
      · exact ⟨ζ.toReal, ENNReal.toReal_pos hζ.ne' htop, by rw [ENNReal.ofReal_toReal htop]⟩
    obtain ⟨r, hr, hrζ⟩ := hζ_pos
    let δ := min (min t (T - t)) (r / (4 * B + 1))
    have hδ : 0 < δ := lt_min (lt_min ht0 (sub_pos.mpr htT)) (by positivity)
    refine ⟨δ, hδ, ?_⟩
    have hδ1 : δ ≤ t := le_trans (min_le_left _ _) (min_le_left t (T - t))
    have hδ2 : δ ≤ T - t := le_trans (min_le_left _ _) (min_le_right t (T - t))
    have hl0 : 0 ≤ t - δ := by linarith
    have huT : t + δ ≤ T := by linarith
    have hlim : Tendsto (fun m => B * ((t + δ) - (t - δ) + c m)) atTop (𝓝 (2 * B * δ)) := by
      have h1 : Tendsto (fun m => B * (2 * δ + c m)) atTop (𝓝 (B * (2 * δ + 0))) :=
        (hc0.const_add (2 * δ)).const_mul B
      simpa [add_zero, show B * (2 * δ) = 2 * B * δ by ring] using
        h1.congr' (Eventually.of_forall fun m => by ring)
    have hlt : 2 * B * δ < r := by
      have hδle : δ ≤ r / (4 * B + 1) := min_le_right _ _
      have hmul : (4 * B + 1) * δ ≤ r := (le_div_iff₀' (by positivity)).mp hδle
      nlinarith
    filter_upwards [hstep, hlim.eventually (Iio_mem_nhds hlt)] with m hsm hlm
    have hbd := inhomCompactGrid_window_osc_le (C m) (hc m) hT hl0 (by linarith) huT hB hsm x
    have hreal : (μ m : Measure (D T S)).real (pathOscillatesOn (t - δ) (t + δ)) ≤ r :=
      hbd.trans hlm.le
    rw [← ENNReal.ofReal_toReal (measure_ne_top (μ m : Measure (D T S)) _)]
    exact (ENNReal.ofReal_le_ofReal hreal).trans hrζ
  have hFDD : ∀ (I : Finset (SkorokhodEvalIndex T)) (z : I → S), Tendsto
      (fun m => (μ m : Measure (D T S)).real
        {f | ∀ i : I, f (skorokhodEvalTime hT.le i.val) = z i}) atTop
      (𝓝 ((ν : Measure (D T S)).real
        {f | ∀ i : I, f (skorokhodEvalTime hT.le i.val) = z i})) := by
    intro I z
    refine tendsto_skorokhodEvalMarginals_of_monotoneFDD hT.le
      (fun m => (μ m : Measure (D T S))) (ν : Measure (D T S)) ?_ I z
    intro k t ht y
    let tNN (i : Fin k) : ℝ≥0 := ⟨(t i : ℝ), (t i).property.1⟩
    have htNN : Monotone tNN := fun a b hab => ht hab
    have hLim := tendsto_inhomHalfLineGrid_fdd_singleton C c hc R G hGc hGs hG0 x hmat tNN htNN y
    have hL (m : ℕ) : (μ m : Measure (D T S)).real {f | ∀ j, f (t j) = y j} =
        (inhomHalfLineGridBorelLaw (C m) (hc m) x).real {p | ∀ j, p.eval (tNN j) = y j} := by
      have hmeasD : MeasurableSet {f : D T S | ∀ j, f (t j) = y j} := by
        have : {f : D T S | ∀ j, f (t j) = y j} =
            ⋂ j, (fun f : D T S => f (t j)) ⁻¹' {y j} := by ext f; simp
        rw [this]
        exact .iInter fun j => measurable_skorokhod_eval_finite (t j) (measurableSet_singleton _)
      have hmeasH : MeasurableSet {p : HalfLineCadlag S | ∀ j, p.eval (tNN j) = y j} := by
        have : {p : HalfLineCadlag S | ∀ j, p.eval (tNN j) = y j} =
            ⋂ j, (fun p : HalfLineCadlag S => p.eval (tNN j)) ⁻¹' {y j} := by ext p; simp
        rw [this]
        exact .iInter fun j => measurable_eval_from_averagedHalfLineBorel (tNN j)
          (measurableSet_singleton _)
      change (inhomCompactGridLaw (C m) (c := c m) hT x).real _ = _
      rw [inhomCompactGridLaw, inhomHalfLineGridBorelLaw, measureReal_def, measureReal_def,
        Measure.map_apply (measurable_integerGridPath (c m) hT) hmeasD,
        Measure.map_apply (HalfLineCadlag.measurable_grid_borel (hc m)) hmeasH]
      refine congrArg ENNReal.toReal (congrArg (inhomPathLaw (C m) x) ?_)
      ext ω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, integerGridPath_apply (hc m) hT]
      refine forall_congr' fun j => ?_
      rw [HalfLineCadlag.eval_grid (hc m) ω (tNN j)]
      rfl
    have hR : (ν : Measure (D T S)).real {f | ∀ j, f (t j) = y j} =
        (timeChangedHalfLineBorelLaw R G hGc hGs x).real {p | ∀ j, p.eval (tNN j) = y j} := by
      have hmeasD : MeasurableSet {f : D T S | ∀ j, f (t j) = y j} := by
        have : {f : D T S | ∀ j, f (t j) = y j} =
            ⋂ j, (fun f : D T S => f (t j)) ⁻¹' {y j} := by ext f; simp
        rw [this]
        exact .iInter fun j => measurable_skorokhod_eval_finite (t j) (measurableSet_singleton _)
      change (timeChangedCompactLaw R G hGc hGs x (T := T)).real _ = _
      rw [timeChangedCompactLaw, measureReal_def, measureReal_def,
        Measure.map_apply (measurable_halfLine_restrict_borel hT) hmeasD]
      refine congrArg ENNReal.toReal
        (congrArg (timeChangedHalfLineBorelLaw R G hGc hGs x) ?_)
      ext p
      simp [HalfLineCadlag.restrict_apply, HalfLineCadlag.eval, tNN]
    simpa only [hL, hR] using hLim
  exact tendsto_skorokhod_probabilityMeasure_of_tight_fdd hT.le μ ν htight hmesh hν hwindow hFDD

omit [Fintype S] [PartialOrder S] in
/-- Half-line probability measures on `HalfLineCadlag S` with equal monotone FDDs are equal. -/
theorem eq_of_monotone_fdd_halfLine [Finite S]
    (μ ν : @Measure (HalfLineCadlag S) (@borel _ (averagedHalfLineTopology S)))
    [hμ : @IsProbabilityMeasure _ (@borel _ (averagedHalfLineTopology S)) μ]
    [hν : @IsProbabilityMeasure _ (@borel _ (averagedHalfLineTopology S)) ν]
    (hFDD : ∀ (k : ℕ) (t : Fin k → ℝ≥0), Monotone t →
      @Measure.map _ _ (@borel _ (averagedHalfLineTopology S)) _
        (fun p i => p.eval (t i)) μ =
      @Measure.map _ _ (@borel _ (averagedHalfLineTopology S)) _
        (fun p i => p.eval (t i)) ν) :
    μ = ν := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  let : MeasurableSpace (HalfLineCadlag S) := @borel _ (averagedHalfLineTopology S)
  have : IsProbabilityMeasure μ := hμ
  have : IsProbabilityMeasure ν := hν
  let C : Set (Set (HalfLineCadlag S)) :=
    {A | ∃ (I : Finset ℚ) (B : Set (I → S)),
      A = (fun (p : HalfLineCadlag S) (q : I) => p.eval (HalfLineCadlag.rationalTime q.1)) ⁻¹' B}
  have hpi : IsPiSystem C := by
    rintro A₁ ⟨I₁, B₁, rfl⟩ A₂ ⟨I₂, B₂, rfl⟩ _
    let I := I₁ ∪ I₂
    let f₁ (v : I → S) (q : I₁) : S := v ⟨q.1, Finset.mem_union_left I₂ q.2⟩
    let f₂ (v : I → S) (q : I₂) : S := v ⟨q.1, Finset.mem_union_right I₁ q.2⟩
    refine ⟨I, f₁ ⁻¹' B₁ ∩ f₂ ⁻¹' B₂, ?_⟩
    ext p
    simp [f₁, f₂]
  have hgen : (inferInstance : MeasurableSpace (HalfLineCadlag S)) =
      MeasurableSpace.generateFrom C := by
    have hrat : (inferInstance : MeasurableSpace (HalfLineCadlag S)) =
        ⨆ q : ℚ, (inferInstance : MeasurableSpace S).comap
          (HalfLineCadlag.eval (E := S) (HalfLineCadlag.rationalTime q)) :=
      averagedHalfLineBorel_eq_rational
    apply le_antisymm
    · rw [hrat]
      refine iSup_le fun q => ?_
      rintro _ ⟨B, _, rfl⟩
      refine MeasurableSpace.measurableSet_generateFrom ?_
      refine ⟨{q}, {v : ({q} : Finset ℚ) → S | v ⟨q, Finset.mem_singleton_self q⟩ ∈ B}, ?_⟩
      ext p; simp
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨I, B, rfl⟩
      have hE : Measurable (fun (p : HalfLineCadlag S) (q : I) =>
          p.eval (HalfLineCadlag.rationalTime q.1)) :=
        Measurable.of_eval fun q =>
          measurable_eval_from_averagedHalfLineBorel (HalfLineCadlag.rationalTime q.1)
      exact hE MeasurableSet.of_discrete
  have hC : ∀ A ∈ C, μ A = ν A := by
    rintro _ ⟨I, B, rfl⟩
    let e := (Fintype.equivFin I).symm
    let raw (j : Fin (Fintype.card I)) : ℝ≥0 := HalfLineCadlag.rationalTime (e j).1
    let p := (Tuple.sort raw).trans e
    have hmono : Monotone (fun j => HalfLineCadlag.rationalTime (p j).1) := Tuple.monotone_sort raw
    let E (w : HalfLineCadlag S) (j : Fin (Fintype.card I)) : S :=
      w.eval (HalfLineCadlag.rationalTime (p j).1)
    let reidx (v : Fin (Fintype.card I) → S) (q : I) : S := v (p.symm q)
    have hcomp : (fun (w : HalfLineCadlag S) (q : I) => w.eval (HalfLineCadlag.rationalTime q.1)) =
        reidx ∘ E := by
      funext w q
      simp [reidx, E]
    have hE : Measurable E := Measurable.of_eval fun j =>
      measurable_eval_from_averagedHalfLineBorel _
    rw [hcomp, Set.preimage_comp, ← Measure.map_apply hE MeasurableSet.of_discrete,
      ← Measure.map_apply hE MeasurableSet.of_discrete,
      hFDD (Fintype.card I) (fun j => HalfLineCadlag.rationalTime (p j).1) hmono]
  exact MeasureTheory.ext_of_generate_finite C hgen hpi hC (by simp)

/-- Full half-line Skorokhod `J₁` convergence of inhomogeneous coarsening chains to a
    time-changed finite `RateChain` on `HalfLineCadlag S`.
    Source: freund2020, sec. 2, pp. 3–7; ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem tendsto_inhomHalfLineGrid_skorokhod [DecidableEq S]
    (C : ℕ → ℕ → FinChain S) (hmono : ∀ m k a b, (C m k).P a b ≠ 0 → a ≤ b)
    (c : ℕ → ℝ) (hc : ∀ m, 0 < c m) (hc0 : Tendsto c atTop (𝓝 0))
    (R : RateChain S) (G : ℝ≥0 → ℝ≥0) (hGc : Continuous G) (hGs : StrictMono G) (hG0 : G 0 = 0)
    (x : S)
    (hjump : ∀ T : ℝ, 0 < T → ∃ B : ℝ, 0 ≤ B ∧
      ∀ᶠ m in atTop, ∀ k < ⌊T / c m⌋₊, ∀ s : S, 1 - (C m k).P s s ≤ B * c m)
    (hmat : ∀ (s t : ℝ≥0), s ≤ t → ∀ a b : S,
      Tendsto (fun m => matProd (fun k => (C m k).P) ⌊(s : ℝ) / c m⌋₊
        (⌊(t : ℝ) / c m⌋₊ - ⌊(s : ℝ) / c m⌋₊) a b)
        atTop (𝓝 (R.semigroup ((G t : ℝ) - (G s : ℝ)) a b))) :
    letI : MetricSpace (HalfLineCadlag S) := averagedLogHalfLineMetric S
    letI : UniformSpace (HalfLineCadlag S) :=
      (averagedLogHalfLineMetric S).toPseudoMetricSpace.toUniformSpace
    letI : TopologicalSpace (HalfLineCadlag S) :=
      (averagedLogHalfLineUniformity S).toTopologicalSpace
    letI : MeasurableSpace (HalfLineCadlag S) := @borel _ (averagedHalfLineTopology S)
    letI : BorelSpace (HalfLineCadlag S) :=
      ⟨by change @borel _ (averagedHalfLineTopology S) =
            @borel _ (averagedLogHalfLineUniformity S).toTopologicalSpace
          rw [averagedLogHalfLineUniformity_topology]⟩
    Tendsto
      (fun m => inhomHalfLineGridProbLaw (C m) (hc m) x)
      atTop
      (𝓝 (timeChangedHalfLineProbLaw R G hGc hGs x)) := by
  let : MetricSpace (HalfLineCadlag S) := averagedLogHalfLineMetric S
  let : UniformSpace (HalfLineCadlag S) :=
    (averagedLogHalfLineMetric S).toPseudoMetricSpace.toUniformSpace
  let : TopologicalSpace (HalfLineCadlag S) :=
    (averagedLogHalfLineUniformity S).toTopologicalSpace
  let : MeasurableSpace (HalfLineCadlag S) := @borel _ (averagedHalfLineTopology S)
  have : BorelSpace (HalfLineCadlag S) := by
    constructor
    change @borel _ (averagedHalfLineTopology S) =
      @borel _ (averagedLogHalfLineUniformity S).toTopologicalSpace
    rw [averagedLogHalfLineUniformity_topology]
  have : CompleteSpace (HalfLineCadlag S) := completeSpace_averagedLogHalfLineMetric
  have : TopologicalSpace.SeparableSpace (HalfLineCadlag S) := by
    change @TopologicalSpace.SeparableSpace (HalfLineCadlag S)
      (averagedLogHalfLineUniformity S).toTopologicalSpace
    rw [averagedLogHalfLineUniformity_topology]
    exact separableSpace_averagedHalfLineTopology S
  let μ (m : ℕ) : ProbabilityMeasure (HalfLineCadlag S) :=
    inhomHalfLineGridProbLaw (C m) (hc m) x
  let ν : ProbabilityMeasure (HalfLineCadlag S) :=
    timeChangedHalfLineProbLaw R G hGc hGs x
  -- Step 1: Half-line tightness from compact-window restriction bounds
  have htight : IsTightMeasureSet (Set.range fun m => (μ m : Measure (HalfLineCadlag S))) := by
    change @IsTightMeasureSet _ _ (averagedLogHalfLineUniformity S).toTopologicalSpace _
    rw [averagedLogHalfLineUniformity_topology]
    refine isTight_averagedHalfLine_of_compact_restriction_bounds _ fun j η hη => ?_
    let T := windowEnd j
    have hT : 0 < T := windowEnd_pos j
    let : MeasurableSpace (D T S) := borel (D T S)
    have : BorelSpace (D T S) := ⟨rfl⟩
    obtain ⟨B, hB, hstep⟩ := hjump T hT
    have hη_pos : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r ≤ η := by
      rcases eq_or_ne η ⊤ with rfl | htop
      · exact ⟨1, zero_lt_one, le_top⟩
      · exact ⟨η.toReal, ENNReal.toReal_pos hη.ne' htop, by rw [ENNReal.ofReal_toReal htop]⟩
    obtain ⟨r, hr, hrη⟩ := hη_pos
    let δ := min T (r / (4 * B + 2 * B ^ 2 * T + 1))
    have hδ : 0 < δ := lt_min hT (by positivity)
    have hδT : δ ≤ T := min_le_left _ _
    have hsmall : ∀ᶠ m in atTop,
        (2 * B * (δ + 2 * c m)) + (B ^ 2 * T * (δ + c m)) ≤ r := by
      have hlim : Tendsto (fun m => (2 * B * (δ + 2 * c m)) + (B ^ 2 * T * (δ + c m)))
          atTop (𝓝 (2 * B * δ + B ^ 2 * T * δ)) := by
        have h1 : Tendsto (fun m => 2 * B * (δ + 2 * c m)) atTop (𝓝 (2 * B * δ)) := by
          simpa using ((hc0.const_mul 2).const_add δ).const_mul (2 * B)
        have h2 : Tendsto (fun m => B ^ 2 * T * (δ + c m)) atTop (𝓝 (B ^ 2 * T * δ)) := by
          simpa using (hc0.const_add δ).const_mul (B ^ 2 * T)
        exact h1.add h2
      have hlt : 2 * B * δ + B ^ 2 * T * δ < r := by
        have hδle : δ ≤ r / (4 * B + 2 * B ^ 2 * T + 1) := min_le_right _ _
        have hden : 0 < 4 * B + 2 * B ^ 2 * T + 1 := by positivity
        have hmul : (4 * B + 2 * B ^ 2 * T + 1) * δ ≤ r := (le_div_iff₀' hden).mp hδle
        nlinarith [sq_nonneg B]
      exact (hlim.eventually (Iio_mem_nhds hlt)).mono fun _ h => le_of_lt h
    obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (hstep.and hsmall)
    let K_tail : Set (D T S) :=
      {f : D T S | ∃ n ≤ Fintype.card S, ∃ a : StrictTimeMesh n T, ∃ z : Fin (n + 2) → S,
        (∀ i l, i < l → (a.val i : ℝ) + δ ≤ (a.val l : ℝ)) ∧ f = timeMeshPath a z}
    let K_init : Set (D T S) :=
      ⋃ m : Fin M₀, Set.range (integerGridPath (S := S) (c m.1) hT)
    have hK_init : IsCompact K_init :=
      isCompact_iUnion fun m => (finite_integerGridPath_range hT (c m.1)).isCompact
    have hK_tail : IsCompact K_tail := isCompact_separated_timeMeshPaths hδ (Fintype.card S)
    refine ⟨K_init ∪ K_tail, hK_init.union hK_tail, ?_⟩
    rintro _ ⟨m, rfl⟩
    let K_all := K_init ∪ K_tail
    have hK_all_meas : MeasurableSet K_allᶜ := (hK_init.union hK_tail).isClosed.measurableSet.compl
    have hpre_meas : MeasurableSet {p : HalfLineCadlag S | p.restrict T ∈ K_all}ᶜ :=
      measurable_halfLine_restrict_borel hT hK_all_meas
    change (inhomHalfLineGridBorelLaw (C m) (hc m) x)
      {p : HalfLineCadlag S | p.restrict T ∈ K_all}ᶜ ≤ η
    rw [inhomHalfLineGridBorelLaw,
      Measure.map_apply (HalfLineCadlag.measurable_grid_borel (hc m)) hpre_meas]
    have hpre : (HalfLineCadlag.grid (hc m)) ⁻¹'
        {p : HalfLineCadlag S | p.restrict T ∈ K_all}ᶜ =
        integerGridPath (c m) hT ⁻¹' K_allᶜ := by
      ext w
      simp [HalfLineCadlag.restrict_grid (hc m) hT]
    rw [hpre, ← Measure.map_apply (measurable_integerGridPath (c m) hT) hK_all_meas]
    change inhomCompactGridLaw (C m) (c := c m) hT x K_allᶜ ≤ η
    by_cases hm : m < M₀
    · have hsub : Set.range (integerGridPath (S := S) (c m) hT) ⊆ K_all :=
        (Set.subset_iUnion (fun i : Fin M₀ => Set.range (integerGridPath (S := S) (c i.1) hT))
          ⟨m, hm⟩).trans Set.subset_union_left
      rw [inhomCompactGridLaw, Measure.map_apply (measurable_integerGridPath (c m) hT) hK_all_meas]
      have hemp : integerGridPath (c m) hT ⁻¹' K_allᶜ = ∅ := by
        ext ω; simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false,
          iff_false, not_not]
        exact hsub ⟨ω, rfl⟩
      rw [hemp, measure_empty]; exact bot_le
    · obtain ⟨hsm, hrm⟩ := hM₀ m (not_lt.mp hm)
      have hbd := inhomCompactGrid_separatedMesh_compl_le (C m) (hmono m) (hc m) hT hδ hδT hB
        hsm x
      have hreal : (inhomCompactGridLaw (C m) (c := c m) hT x).real K_tailᶜ ≤ r := hbd.trans hrm
      have hle1 : inhomCompactGridLaw (C m) (c := c m) hT x K_allᶜ ≤
          inhomCompactGridLaw (C m) (c := c m) hT x K_tailᶜ :=
        measure_mono (Set.compl_subset_compl.mpr Set.subset_union_right)
      have : IsProbabilityMeasure (inhomCompactGridLaw (C m) (c := c m) hT x) :=
        isProbabilityMeasure_inhomCompactGridLaw (C m) hT x
      refine hle1.trans ?_
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ K_tailᶜ)]
      exact (ENNReal.ofReal_le_ofReal hreal).trans hrη
  -- Step 2: Unique subsequential limit via continuity of evaluations and rational FDD uniqueness
  refine halfLineJ1_tendsto_of_tight_of_unique_subseq μ ν htight fun k hk w hw => ?_
  apply Subtype.ext
  change (w : Measure (HalfLineCadlag S)) = (ν : Measure (HalfLineCadlag S))
  obtain ⟨ε, hε, hdist⟩ := exists_discrete_dist_lower S
  have hae_eval_cont : ∀ t : ℝ≥0, ∀ᵐ p ∂(w : Measure (HalfLineCadlag S)),
      ContinuousAt (HalfLineCadlag.eval (E := S) t) p := by
    intro t
    by_cases ht0 : t = 0
    · subst ht0
      refine Eventually.of_forall fun p => ?_
      have hc0' : Continuous (HalfLineCadlag.eval (E := S) 0) := by
        change @Continuous _ _ (averagedLogHalfLineUniformity S).toTopologicalSpace _ _
        rw [averagedLogHalfLineUniformity_topology]
        exact continuous_averagedHalfLine_eval_zero
      exact hc0'.continuousAt
    · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.property (Ne.symm (by
        intro h; exact ht0 (Subtype.ext h)))
      let T : ℝ := (t : ℝ) + 1
      have hT : 0 < T := by linarith
      obtain ⟨B, hB, hstep⟩ := hjump T hT
      have hnull : (w : Measure (HalfLineCadlag S)) {p | ¬ ContinuousAt p.val t} = 0 := by
        apply le_antisymm _ bot_le
        by_contra! hpos
        obtain ⟨ζ, hζ, hζlt⟩ := exists_between hpos
        have hζ_real : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r ≤ ζ := by
          rcases eq_or_ne ζ ⊤ with rfl | htop
          · exact ⟨1, zero_lt_one, le_top⟩
          · exact ⟨ζ.toReal, ENNReal.toReal_pos hζ.ne' htop, by rw [ENNReal.ofReal_toReal htop]⟩
        obtain ⟨r, hr, hrζ⟩ := hζ_real
        let δ := min (min (t : ℝ) (1 : ℝ)) (r / (4 * B + 1))
        have hδ : 0 < δ := lt_min (lt_min htpos zero_lt_one) (by positivity)
        have hδ1 : δ ≤ (t : ℝ) := le_trans (min_le_left _ _) (min_le_left (t : ℝ) (1 : ℝ))
        have hδ2 : δ ≤ (1 : ℝ) := le_trans (min_le_left _ _) (min_le_right (t : ℝ) (1 : ℝ))
        have hl0 : 0 ≤ (t : ℝ) - δ := by linarith
        have huT : (t : ℝ) + δ ≤ T := by linarith
        let U : Set (HalfLineCadlag S) := halfLinePathHasJumpAbove ((t : ℝ) - δ) ((t : ℝ) + δ) ε
        have hUopen : IsOpen U := by
          change @IsOpen _ (averagedLogHalfLineUniformity S).toTopologicalSpace U
          rw [averagedLogHalfLineUniformity_topology]
          exact isOpen_halfLinePathHasJumpAbove _ _ _ hl0
        have hsub : {p : HalfLineCadlag S | ¬ ContinuousAt p.val t} ⊆ U := by
          intro p hp
          obtain ⟨y, hy⟩ := p.property.tendsto_nhdsLT t
          have hne : p.val t ≠ y := by
            intro heq
            apply hp
            refine continuousAt_iff_continuous_left'_right'.mpr ⟨?_, p.property.isRightContinuous t⟩
            change Tendsto p.val (𝓝[<] t) (𝓝 (p.val t))
            rwa [heq]
          exact ⟨t, by linarith, by linarith, y, hy, hdist _ _ hne⟩
        have hlim : Tendsto (fun m => B * (((t : ℝ) + δ) - ((t : ℝ) - δ) + c m))
            atTop (𝓝 (2 * B * δ)) := by
          have h1 : Tendsto (fun m => B * (2 * δ + c m)) atTop (𝓝 (B * (2 * δ + 0))) :=
            (hc0.const_add (2 * δ)).const_mul B
          simpa [add_zero, show B * (2 * δ) = 2 * B * δ by ring] using
            h1.congr' (Eventually.of_forall fun m => by ring)
        have hlt : 2 * B * δ < r := by
          have hδle : δ ≤ r / (4 * B + 1) := min_le_right _ _
          have hmul : (4 * B + 1) * δ ≤ r := (le_div_iff₀' (by positivity)).mp hδle
          nlinarith
        have hUbound : ∀ᶠ m in atTop, (μ m : Measure (HalfLineCadlag S)) U ≤ ζ := by
          let : MeasurableSpace (D T S) := borel (D T S)
          have : BorelSpace (D T S) := ⟨rfl⟩
          filter_upwards [hstep, hlim.eventually (Iio_mem_nhds hlt)] with m hsm hlm
          have hosc_sub : U ⊆ (fun p : HalfLineCadlag S => p.restrict T) ⁻¹'
              pathOscillatesOn ((t : ℝ) - δ) ((t : ℝ) + δ) := by
            intro p ⟨s, hsl, hsu, y, hy, hdy⟩
            have hsT : (s : ℝ) ≤ T := hsu.le.trans huT
            have hy_ne : p.val s ≠ y := fun h => by rw [h, dist_self] at hdy; linarith
            obtain ⟨δ_L, hδ_L, hL⟩ := Metric.tendsto_nhdsWithin_nhds.mp hy ε hε
            have hlt_s : ∀ᶠ v : ℝ≥0 in 𝓝[<] s, (t : ℝ) - δ < (v : ℝ) :=
              nhdsWithin_le_nhds
                (NNReal.continuous_coe.continuousAt.tendsto (isOpen_Ioi.mem_nhds hsl))
            have hball_s : ∀ᶠ v : ℝ≥0 in 𝓝[<] s, dist v s < δ_L :=
              nhdsWithin_le_nhds (Metric.ball_mem_nhds s hδ_L)
            have hnb : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hl0.trans_lt hsl⟩
            obtain ⟨v, hv1, hv2, hv3⟩ := (hball_s.and (hlt_s.and
              (self_mem_nhdsWithin : Set.Iio s ∈ 𝓝[<] s))).exists
            have hv_eq : p.val v = y := by
              by_contra hne'
              exact (not_lt_of_ge (hdist _ _ hne').le) (hL hv3 hv1)
            have hvT : (v : ℝ) ≤ T := (show (v : ℝ) < s from hv3).le.trans hsT
            refine ⟨⟨s, s.property, hsT⟩, ⟨v, v.property, hvT⟩, hsl, hsu, hv2,
              (show (v : ℝ) < s from hv3).trans hsu, ?_⟩
            change p.val s ≠ p.val v
            rwa [hv_eq]
          have hle1 : (μ m : Measure (HalfLineCadlag S)) U ≤
              inhomCompactGridLaw (C m) (c := c m) hT x
                (pathOscillatesOn ((t : ℝ) - δ) ((t : ℝ) + δ)) := by
            refine (measure_mono hosc_sub).trans ?_
            change (inhomHalfLineGridBorelLaw (C m) (hc m) x) _ ≤ _
            rw [inhomHalfLineGridBorelLaw, inhomCompactGridLaw,
              Measure.map_apply (HalfLineCadlag.measurable_grid_borel (hc m))
                (measurable_halfLine_restrict_borel hT (isOpen_pathOscillatesOn _ _).measurableSet),
              Measure.map_apply (measurable_integerGridPath (c m) hT)
                (isOpen_pathOscillatesOn _ _).measurableSet]
            refine le_of_eq (congrArg (inhomPathLaw (C m) x) ?_)
            ext ω
            simp [HalfLineCadlag.restrict_grid (hc m) hT]
          have hbd := inhomCompactGrid_window_osc_le (C m) (hc m) hT hl0 (by linarith) huT hB hsm x
          have : IsProbabilityMeasure (inhomCompactGridLaw (C m) (c := c m) hT x) :=
            isProbabilityMeasure_inhomCompactGridLaw (C m) hT x
          refine hle1.trans ?_
          rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
          exact (ENNReal.ofReal_le_ofReal (hbd.trans hlm.le)).trans hrζ
        have hwU : (w : Measure (HalfLineCadlag S)) U ≤ ζ := by
          apply (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hw hUopen).trans
          exact liminf_le_of_le ⟨⊥, Eventually.of_forall fun _ => bot_le⟩ fun _ ha =>
            let ⟨_, h1, h2⟩ := (ha.and (hk.eventually hUbound)).exists
            h1.trans h2
        exact (not_le_of_gt hζlt) ((measure_mono hsub).trans hwU)
      have hae_val : ∀ᵐ p ∂(w : Measure (HalfLineCadlag S)), ContinuousAt p.val t := by
        rw [ae_iff]; simpa only [not_not] using hnull
      filter_upwards [hae_val] with p hp
      change @ContinuousAt _ _ (averagedLogHalfLineUniformity S).toTopologicalSpace _ _ p
      rw [averagedLogHalfLineUniformity_topology]
      exact continuousAt_averagedHalfLine_eval htpos hp
  -- Now compare all monotone FDDs of `w` and `ν`
  refine eq_of_monotone_fdd_halfLine (w : Measure (HalfLineCadlag S))
    (ν : Measure (HalfLineCadlag S)) fun m t ht => ?_
  let E (p : HalfLineCadlag S) (i : Fin m) : S := p.eval (t i)
  have hE : Measurable E := Measurable.of_eval fun i =>
    measurable_eval_from_averagedHalfLineBorel (t i)
  have hEcont : ∀ᵐ p ∂(w : Measure (HalfLineCadlag S)), ContinuousAt E p := by
    filter_upwards [ae_all_iff.mpr fun i => hae_eval_cont (t i)] with p hp
    exact continuousAt_pi.mpr hp
  have hwE : Tendsto (fun n => (μ (k n)).map E) atTop (𝓝 (w.map E)) :=
    tendsto_probabilityMeasure_map_of_ae_continuousAt hw hE hEcont
  apply Measure.ext_of_singleton
  intro y
  have hsing_open : IsOpen ({y} : Set (Fin m → S)) := isOpen_discrete _
  have hsing_closed : IsClosed ({y} : Set (Fin m → S)) := isClosed_discrete _
  have hfrontier : (w.map E : Measure (Fin m → S)) (frontier {y}) = 0 := by
    rw [frontier_eq_closure_inter_closure, hsing_closed.closure_eq,
      (isClosed_compl_iff.mpr hsing_open).closure_eq, Set.inter_compl_self, measure_empty]
  have hlim_w := (ENNReal.tendsto_toReal (measure_ne_top (w.map E : Measure (Fin m → S)) {y})).comp
    (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hwE hfrontier)
  have hlim_ν := (tendsto_inhomHalfLineGrid_fdd_singleton C c hc R G hGc hGs hG0 x hmat t ht
    y).comp hk
  have heq_set : {p : HalfLineCadlag S | ∀ i, p.eval (t i) = y i} = E ⁻¹' {y} := by
    ext p; simp [E, funext_iff]
  have hmatch_μ (n : ℕ) :
      ((μ (k n)).map E : Measure (Fin m → S)).real {y} =
        (μ (k n) : Measure (HalfLineCadlag S)).real {p | ∀ i, p.eval (t i) = y i} := by
    rw [measureReal_def, measureReal_def, ProbabilityMeasure.toMeasure_map,
      Measure.map_apply hE (measurableSet_singleton y), heq_set]
  have hmatch_w : (w.map E : Measure (Fin m → S)).real {y} =
      ((w : Measure (HalfLineCadlag S)).map E).real {y} := by
    rw [ProbabilityMeasure.toMeasure_map]
  have hmatch_ν : (ν : Measure (HalfLineCadlag S)).real {p | ∀ i, p.eval (t i) = y i} =
      ((ν : Measure (HalfLineCadlag S)).map E).real {y} := by
    rw [measureReal_def, measureReal_def, Measure.map_apply hE (measurableSet_singleton y), heq_set]
  change Tendsto (fun n => ((μ (k n)).map E : Measure (Fin m → S)).real {y}) atTop
    (𝓝 ((w.map E : Measure (Fin m → S)).real {y})) at hlim_w
  change Tendsto (fun n => (μ (k n) : Measure (HalfLineCadlag S)).real
    {p | ∀ i, p.eval (t i) = y i}) atTop
    (𝓝 ((ν : Measure (HalfLineCadlag S)).real {p | ∀ i, p.eval (t i) = y i})) at hlim_ν
  simp_rw [hmatch_μ] at hlim_w
  rw [hmatch_w] at hlim_w
  rw [hmatch_ν] at hlim_ν
  have hreal_eq := tendsto_nhds_unique hlim_w hlim_ν
  rw [← ENNReal.ofReal_toReal (measure_ne_top ((w : Measure (HalfLineCadlag S)).map E) {y}),
    ← ENNReal.ofReal_toReal (measure_ne_top ((ν : Measure (HalfLineCadlag S)).map E) {y})]
  exact congrArg ENNReal.ofReal hreal_eq

end HalfLineSkorokhodConvergence

section RiemannSum

/-- Uniformly continuous Riemann sum convergence on `[⌊s/c⌋, ⌊t/c⌋)` for a continuous function
    on `[0, ∞)`. -/
theorem tendsto_riemannSum_Ico_of_continuousOn {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0))
    {c : ℕ → ℝ} (hc : ∀ m, 0 < c m) (hc0 : Tendsto c atTop (𝓝 0))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    Tendsto (fun m => ∑ k ∈ Ico ⌊s / c m⌋₊ ⌊t / c m⌋₊, c m * f ((k : ℝ) * c m))
      atTop (𝓝 (∫ u in s..t, f u)) := by
  have ht0 : 0 ≤ t := hs.trans hst
  have hcomp : IsCompact (Set.Icc 0 (t + 1)) := isCompact_Icc
  have hfc : ContinuousOn f (Set.Icc 0 (t + 1)) := hf.mono (fun u hu => hu.1)
  have huc : UniformContinuousOn f (Set.Icc 0 (t + 1)) :=
    hcomp.uniformContinuousOn_of_continuous hfc
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ Set.Icc 0 (t + 1), |f u| ≤ M := by
    obtain ⟨x, _, hx⟩ := hcomp.exists_isMaxOn (Set.nonempty_Icc.mpr (by linarith)) hfc.norm
    refine ⟨max 0 ‖f x‖, le_max_left _ _, fun u hu => ?_⟩
    calc |f u| = ‖f u‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖f x‖ := hx hu
      _ ≤ max 0 ‖f x‖ := le_max_right _ _
  rw [Metric.tendsto_atTop]
  intro ε hε
  let η : ℝ := ε / (2 * (t - s + 1))
  have hη : 0 < η := div_pos hε (by linarith)
  obtain ⟨δ, hδ, hδuc⟩ := Metric.uniformContinuousOn_iff.mp huc η hη
  have hsmall : ∀ᶠ m in atTop,
      c m < min (min δ 1) (ε / (4 * (M + 1) + 2 * (η + 1))) :=
    hc0.eventually (Iio_mem_nhds (lt_min (lt_min hδ zero_lt_one) (by positivity)))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hsmall
  refine ⟨N₀, fun m hm => ?_⟩
  have hcm0 : 0 < c m := hc m
  have hcm := hN₀ m hm
  have hcδ : c m < δ := lt_of_lt_of_le hcm ((min_le_left _ _).trans (min_le_left _ _))
  have hc1 : c m < 1 := lt_of_lt_of_le hcm ((min_le_left _ _).trans (min_le_right _ _))
  have hcε : c m < ε / (4 * (M + 1) + 2 * (η + 1)) := lt_of_lt_of_le hcm (min_le_right _ _)
  let a := ⌊s / c m⌋₊
  let b := ⌊t / c m⌋₊
  have hab : a ≤ b := Nat.floor_mono (div_le_div_of_nonneg_right hst hcm0.le)
  have ha_le : (a : ℝ) * c m ≤ s :=
    (mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg hs hcm0.le)) hcm0.le).trans_eq
      (div_mul_cancel₀ s hcm0.ne')
  have ha_gt : s - c m < (a : ℝ) * c m := by
    have := Nat.lt_floor_add_one (s / c m)
    have h1 := (div_lt_iff₀ hcm0).mp this
    linarith
  have hb_le : (b : ℝ) * c m ≤ t :=
    (mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg ht0 hcm0.le)) hcm0.le).trans_eq
      (div_mul_cancel₀ t hcm0.ne')
  have hb_gt : t - c m < (b : ℝ) * c m := by
    have := Nat.lt_floor_add_one (t / c m)
    have h1 := (div_lt_iff₀ hcm0).mp this
    linarith
  have hint_sub : ∀ u v : ℝ, u ∈ Set.Icc 0 (t + 1) → v ∈ Set.Icc 0 (t + 1) →
      IntervalIntegrable f volume u v := fun u v hu hv =>
    (hfc.mono (Set.uIcc_subset_Icc hu hv)).intervalIntegrable
  have hsum_int : ∑ k ∈ Ico a b, ∫ u in ((k : ℝ) * c m)..(((k + 1 : ℕ) : ℝ) * c m), f u =
      ∫ u in ((a : ℝ) * c m)..((b : ℝ) * c m), f u := by
    refine intervalIntegral.sum_integral_adjacent_intervals_Ico
      (a := fun k : ℕ => (k : ℝ) * c m) hab fun k hk => ?_
    have hkb : k + 1 ≤ b := hk.2
    have hk0 : 0 ≤ (k : ℝ) * c m := by positivity
    have hk1 : ((k + 1 : ℕ) : ℝ) * c m ≤ t + 1 := by
      have : ((k + 1 : ℕ) : ℝ) * c m ≤ (b : ℝ) * c m :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hkb) hcm0.le
      linarith
    have hkle : (k : ℝ) * c m ≤ ((k + 1 : ℕ) : ℝ) * c m := by push_cast; linarith
    exact hint_sub _ _ ⟨hk0, by linarith⟩ ⟨by positivity, hk1⟩
  have hsplit : ∫ u in ((a : ℝ) * c m)..((b : ℝ) * c m), f u =
      (∫ u in ((a : ℝ) * c m)..s, f u) + (∫ u in s..t, f u) -
        (∫ u in ((b : ℝ) * c m)..t, f u) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hint_sub ((a : ℝ) * c m) s ⟨by positivity, by linarith⟩ ⟨hs, by linarith⟩)
      (hint_sub s t ⟨hs, by linarith⟩ ⟨ht0, by linarith⟩)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hint_sub ((a : ℝ) * c m) ((b : ℝ) * c m) ⟨by positivity, by linarith⟩
        ⟨by positivity, by linarith⟩)
      (hint_sub ((b : ℝ) * c m) t ⟨by positivity, by linarith⟩ ⟨ht0, by linarith⟩)
    linarith
  have hbound_a : |∫ u in ((a : ℝ) * c m)..s, f u| ≤ M * c m := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (a : ℝ) * c m) (b := s)
      (f := f) (C := M) (fun u hu => by
        rw [Set.uIoc_of_le ha_le] at hu
        exact Real.norm_eq_abs _ ▸ hM u ⟨(by positivity : (0 : ℝ) ≤ (a : ℝ) * c m).trans hu.1.le,
          hu.2.trans (by linarith)⟩)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ha_le)] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith) hM0)
  have hbound_b : |∫ u in ((b : ℝ) * c m)..t, f u| ≤ M * c m := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (b : ℝ) * c m) (b := t)
      (f := f) (C := M) (fun u hu => by
        rw [Set.uIoc_of_le hb_le] at hu
        exact Real.norm_eq_abs _ ▸ hM u ⟨(by positivity : (0 : ℝ) ≤ (b : ℝ) * c m).trans hu.1.le,
          hu.2.trans (by linarith)⟩)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hb_le)] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith) hM0)
  have hbound_sum : |∑ k ∈ Ico a b, c m * f ((k : ℝ) * c m) -
      ∫ u in ((a : ℝ) * c m)..((b : ℝ) * c m), f u| ≤ η * ((b - a : ℕ) : ℝ) * c m := by
    rw [← hsum_int, ← Finset.sum_sub_distrib]
    calc |∑ k ∈ Ico a b, (c m * f ((k : ℝ) * c m) -
            ∫ u in ((k : ℝ) * c m)..(((k + 1 : ℕ) : ℝ) * c m), f u)|
        ≤ ∑ k ∈ Ico a b, |c m * f ((k : ℝ) * c m) -
            ∫ u in ((k : ℝ) * c m)..(((k + 1 : ℕ) : ℝ) * c m), f u| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Ico a b, η * c m := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hkb : k + 1 ≤ b := (Finset.mem_Ico.mp hk).2
          have hlen : (((k + 1 : ℕ) : ℝ) * c m) - (k : ℝ) * c m = c m := by push_cast; ring
          have hle_end : (k : ℝ) * c m ≤ ((k + 1 : ℕ) : ℝ) * c m := by push_cast; linarith
          have hconst : c m * f ((k : ℝ) * c m) =
              ∫ _u in ((k : ℝ) * c m)..(((k + 1 : ℕ) : ℝ) * c m), f ((k : ℝ) * c m) := by
            rw [intervalIntegral.integral_const, smul_eq_mul, hlen]
          have hk1_le : ((k + 1 : ℕ) : ℝ) * c m ≤ t + 1 := by
            have : ((k + 1 : ℕ) : ℝ) * c m ≤ (b : ℝ) * c m :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hkb) hcm0.le
            linarith
          rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const
            (hint_sub _ _ ⟨by positivity, by linarith⟩ ⟨by positivity, hk1_le⟩)]
          have hstep := intervalIntegral.norm_integral_le_of_norm_le_const
            (a := (k : ℝ) * c m) (b := ((k + 1 : ℕ) : ℝ) * c m) (C := η) fun u hu => by
            rw [Set.uIoc_of_le hle_end] at hu
            have hd : dist ((k : ℝ) * c m) u < δ := by
              rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hu.1.le)]
              linarith [hu.2]
            have huc' := hδuc ((k : ℝ) * c m) ⟨by positivity, by linarith⟩ u
              ⟨(by positivity : (0 : ℝ) ≤ (k : ℝ) * c m).trans hu.1.le, hu.2.trans hk1_le⟩ hd
            rw [Real.dist_eq] at huc'
            exact (Real.norm_eq_abs _).le.trans huc'.le
          rw [Real.norm_eq_abs, hlen, abs_of_pos hcm0] at hstep
          exact hstep
      _ = η * ((b - a : ℕ) : ℝ) * c m := by simp [Nat.card_Ico]; ring
  have hba_len : ((b - a : ℕ) : ℝ) * c m ≤ t - s + c m := by
    rw [Nat.cast_sub hab]; linarith
  have hdist_final : dist (∑ k ∈ Ico a b, c m * f ((k : ℝ) * c m)) (∫ u in s..t, f u) < ε := by
    rw [Real.dist_eq]
    have htri : |∑ k ∈ Ico a b, c m * f ((k : ℝ) * c m) - ∫ u in s..t, f u| ≤
        |∑ k ∈ Ico a b, c m * f ((k : ℝ) * c m) - ∫ u in ((a : ℝ) * c m)..((b : ℝ) * c m), f u| +
          |∫ u in ((a : ℝ) * c m)..s, f u| + |∫ u in ((b : ℝ) * c m)..t, f u| := by
      set S₁ := (∑ k ∈ Ico a b, c m * f ((k : ℝ) * c m)) -
        ∫ u in ((a : ℝ) * c m)..((b : ℝ) * c m), f u
      set S₂ := ∫ u in ((a : ℝ) * c m)..s, f u
      set S₃ := ∫ u in ((b : ℝ) * c m)..t, f u
      have heq : (∑ k ∈ Ico a b, c m * f ((k : ℝ) * c m)) - ∫ u in s..t, f u =
          S₁ + S₂ - S₃ := by
        dsimp [S₁, S₂, S₃]; linarith [hsplit]
      rw [heq]
      linarith [abs_sub (S₁ + S₂) S₃, abs_add_le S₁ S₂]
    have hη_term : η * ((b - a : ℕ) : ℝ) * c m ≤ ε / 2 := by
      have h1 : η * (((b - a : ℕ) : ℝ) * c m) ≤ η * (t - s + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hη.le
      have hts1 : t - s + 1 ≠ 0 := by linarith
      have h2 : η * (t - s + 1) = ε / 2 := by
        dsimp [η]; field_simp
      linarith
    have hc_term : 2 * M * c m < ε / 2 := by
      have hden : 0 < 4 * (M + 1) + 2 * (η + 1) := by positivity
      have hmul : (4 * (M + 1) + 2 * (η + 1)) * c m < ε := (lt_div_iff₀' hden).mp hcε
      nlinarith
    linarith
  exact hdist_final

end RiemannSum

end Rhone.Coalescent
