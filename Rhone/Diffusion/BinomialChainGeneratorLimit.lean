/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.Selection.MutationChain
public import Rhone.Diffusion.WrightFisher.Selection.Mutation
public import Rhone.Diffusion.BinomialGeneratorLimit
public import Rhone.Diffusion.GeneratorLimit

/-!
# Polynomial generator limits for binomial chains -/

@[expose] public section

namespace Rhone.Diffusion

open Finset Filter Topology MarkovChain

theorem binomialChain_drift_generatorLimit_polynomial
    (C : ∀ N : ℕ, FinChain (Fin (N + 1))) (q : ℕ → ℝ → ℝ)
    (hq : ∀ N : ℕ, ∀ x ∈ Set.Icc (0 : ℝ) 1, q N x ∈ Set.Icc (0 : ℝ) 1)
    (hC : ∀ (N : ℕ) (i j : Fin (N + 1)),
      (C N).P i j = binomRow N (q N (((i : ℕ) : ℝ) / N)) (j : ℕ))
    (B : ℝ) (hB : 0 ≤ B)
    (hshift : ∀ᶠ N : ℕ in atTop, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |q N x - x| ≤ B / N)
    (b : ℝ → ℝ) (ε : ℕ → ℝ)
    (hε : Tendsto ε atTop (𝓝 0))
    (hdrift : ∀ᶠ N : ℕ in atTop, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |(N : ℝ) * (q N x - x) - b x| ≤ ε N) :
    GeneratorLimit C (fun N => (N : ℝ)) (fun N i => ((i : ℕ) : ℝ) / N)
      (wfDriftGenerator b) polynomialFunctions := by
  refine GeneratorLimit.of_bound fun f hf => ?_
  rcases hf with ⟨p, rfl⟩
  obtain ⟨M1, hM1⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (p.derivative.continuousOn (s := Set.Icc (0 : ℝ) 1))
  obtain ⟨M2, hM2⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (p.derivative.derivative.continuousOn (s := Set.Icc (0 : ℝ) 1))
  obtain ⟨M3, hM3⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (p.derivative.derivative.derivative.continuousOn (s := Set.Icc (0 : ℝ) 1))
  let M := |M1| + |M2| + |M3| + 1
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have h1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, |p.derivative.eval x| ≤ M := by
    intro x hx
    have hh : |p.derivative.eval x| ≤ M1 := by
      simpa [Real.norm_eq_abs] using hM1 x hx
    exact hh.trans (by dsimp [M]; linarith [le_abs_self M1, abs_nonneg M2, abs_nonneg M3])
  have h2 : ∀ x ∈ Set.Icc (0 : ℝ) 1, |p.derivative.derivative.eval x| ≤ M := by
    intro x hx
    have hh : |p.derivative.derivative.eval x| ≤ M2 := by
      simpa [Real.norm_eq_abs] using hM2 x hx
    exact hh.trans (by dsimp [M]; linarith [le_abs_self M2, abs_nonneg M1, abs_nonneg M3])
  have h3 : ∀ x ∈ Set.Icc (0 : ℝ) 1, |p.derivative.derivative.derivative.eval x| ≤ M := by
    intro x hx
    have hh : |p.derivative.derivative.derivative.eval x| ≤ M3 := by
      simpa [Real.norm_eq_abs] using hM3 x hx
    exact hh.trans (by dsimp [M]; linarith [le_abs_self M3, abs_nonneg M1, abs_nonneg M2])
  have hLip : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |p.derivative.derivative.eval x - p.derivative.derivative.eval y| ≤ M * |x - y| := by
    intro x hx y hy
    have hh := Convex.norm_image_sub_le_of_norm_deriv_le
      (f := fun z => p.derivative.derivative.eval z) (C := M) (s := Set.Icc (0 : ℝ) 1)
      (fun z _ => (p.derivative.derivative.hasDerivAt z).differentiableAt)
      (fun z hz => by simpa [Polynomial.deriv, Real.norm_eq_abs] using h3 z hz)
      (convex_Icc 0 1) hy hx
    simpa [Real.norm_eq_abs] using hh
  have hsqrt : Tendsto (fun N : ℕ => Real.sqrt (N : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨fun N =>
    7 * M / (192 * Real.sqrt (N : ℝ)) + (M * B ^ 2 / N + M * ε N) + M * B / N, ?_, ?_⟩
  · have hfirst : Tendsto (fun N : ℕ => 7 * M / (192 * Real.sqrt (N : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (hsqrt.const_mul_atTop (by norm_num : (0 : ℝ) < 192))
    have hsecond := tendsto_const_div_atTop_nhds_zero_nat (M * B ^ 2)
    have hthird := tendsto_const_div_atTop_nhds_zero_nat (M * B)
    simpa only [mul_zero, add_zero] using (hfirst.add (hsecond.add (hε.const_mul M))).add hthird
  filter_upwards [hshift, hdrift, eventually_ge_atTop 1]
    with N hS hD hN i
  let x : ℝ := ((i : ℕ) : ℝ) / N
  let u := q N x
  let drift := b x
  have hx : x ∈ Set.Icc (0 : ℝ) 1 := freq_mem_Icc hN i
  have hu : u ∈ Set.Icc (0 : ℝ) 1 := hq N x hx
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  have hN0 : (N : ℝ) ≠ 0 := hNp.ne'
  have hdB : |u - x| ≤ B / N := hS x hx
  have hd1 : |u - x| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hu.1, hu.2, hx.1, hx.2]
  have hd3 : |u - x| ^ 3 ≤ (u - x) ^ 2 := by
    calc |u - x| ^ 3 = |u - x| ^ 2 * |u - x| := by ring
         _ ≤ |u - x| ^ 2 * 1 := mul_le_mul_of_nonneg_left hd1 (sq_nonneg _)
         _ = (u - x) ^ 2 := by rw [mul_one, sq_abs]
  have hNd2 : (N : ℝ) * (u - x) ^ 2 ≤ B ^ 2 / N := by
    have hh : (u - x) ^ 2 ≤ (B / N) ^ 2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (u - x)) (div_nonneg hB hNp.le)).2 hdB
    calc (N : ℝ) * (u - x) ^ 2 ≤ N * (B / N) ^ 2 :=
          mul_le_mul_of_nonneg_left hh hNp.le
         _ = B ^ 2 / N := by field_simp
  have hT := Analysis.abs_taylor_two_remainder_le
    (fun z _ => (p.hasDerivAt z).hasDerivWithinAt)
    (fun z _ => (p.derivative.hasDerivAt z).hasDerivWithinAt) hLip hx hu
  have hTaylor : |p.eval u - p.eval x - p.derivative.eval x * (u - x)| ≤
      M * (u - x) ^ 2 := by
    have heT : p.eval u - p.eval x - p.derivative.eval x * (u - x) =
        (p.eval u - p.eval x - p.derivative.eval x * (u - x) -
          p.derivative.derivative.eval x / 2 * (u - x) ^ 2) +
          p.derivative.derivative.eval x / 2 * (u - x) ^ 2 := by ring
    rw [heT]
    calc _ ≤ |p.eval u - p.eval x - p.derivative.eval x * (u - x) -
          p.derivative.derivative.eval x / 2 * (u - x) ^ 2| +
          |p.derivative.derivative.eval x / 2 * (u - x) ^ 2| := abs_add_le _ _
         _ ≤ M / 6 * |u - x| ^ 3 + M / 2 * (u - x) ^ 2 := by
           refine add_le_add hT ?_
           rw [abs_mul, abs_div, abs_of_nonneg (sq_nonneg (u - x))]
           norm_num
           exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (h2 x hx) (by norm_num))
             (sq_nonneg _)
         _ ≤ M / 6 * (u - x) ^ 2 + M / 2 * (u - x) ^ 2 := by gcongr
         _ ≤ M * (u - x) ^ 2 := by nlinarith [mul_nonneg hM (sq_nonneg (u - x))]
  have hSmall : |(N : ℝ) *
      (p.eval u - p.eval x - p.derivative.eval x * (u - x))| ≤ M * B ^ 2 / N := by
    rw [abs_mul, abs_of_pos hNp]
    calc _ ≤ N * (M * (u - x) ^ 2) := mul_le_mul_of_nonneg_left hTaylor hNp.le
         _ = M * (N * (u - x) ^ 2) := by ring
         _ ≤ M * (B ^ 2 / N) := mul_le_mul_of_nonneg_left hNd2 hM
         _ = M * B ^ 2 / N := by ring
  have hDrift : |p.derivative.eval x * ((N : ℝ) * (u - x) - drift)| ≤ M * ε N := by
    rw [abs_mul]
    exact mul_le_mul (h1 x hx) (hD x hx) (abs_nonneg _) hM
  have hFirst : |(N : ℝ) * (p.eval u - p.eval x) - drift * p.derivative.eval x| ≤
      M * B ^ 2 / N + M * ε N := by
    have heF : (N : ℝ) * (p.eval u - p.eval x) - drift * p.derivative.eval x =
        N * (p.eval u - p.eval x - p.derivative.eval x * (u - x)) +
          p.derivative.eval x * (N * (u - x) - drift) := by ring
    rw [heF]
    exact (abs_add_le _ _).trans (add_le_add hSmall hDrift)
  have hVar0 : 0 ≤ u * (1 - u) := mul_nonneg hu.1 (sub_nonneg.mpr hu.2)
  have hVar1 : |u * (1 - u)| ≤ 1 := by rw [abs_of_nonneg hVar0]; nlinarith [sq_nonneg (u - 1 / 2)]
  have hVarDiff : |u * (1 - u) - x * (1 - x)| ≤ |u - x| := by
    have hh : |1 - u - x| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hu.1, hu.2]
    have heV : u * (1 - u) - x * (1 - x) = (u - x) * (1 - u - x) := by ring
    rw [heV, abs_mul]
    exact (mul_le_mul_of_nonneg_left hh (abs_nonneg _)).trans_eq (mul_one _)
  have hCoeff : |u * (1 - u) / 2 * p.derivative.derivative.eval u -
      x * (1 - x) / 2 * p.derivative.derivative.eval x| ≤ M * B / N := by
    have heC : u * (1 - u) / 2 * p.derivative.derivative.eval u -
        x * (1 - x) / 2 * p.derivative.derivative.eval x =
        (u * (1 - u) * (p.derivative.derivative.eval u - p.derivative.derivative.eval x) +
          (u * (1 - u) - x * (1 - x)) * p.derivative.derivative.eval x) / 2 := by ring
    rw [heC, abs_div]
    norm_num
    have ha := abs_add_le
      (u * (1 - u) * (p.derivative.derivative.eval u - p.derivative.derivative.eval x))
      ((u * (1 - u) - x * (1 - x)) * p.derivative.derivative.eval x)
    have hterm1 :
        |u * (1 - u) * (p.derivative.derivative.eval u - p.derivative.derivative.eval x)| ≤
        M * |u - x| := by
      rw [abs_mul]
      exact (mul_le_mul hVar1 (hLip u hu x hx) (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
    have hterm2 : |(u * (1 - u) - x * (1 - x)) * p.derivative.derivative.eval x| ≤
        |u - x| * M := by
      rw [abs_mul]
      exact mul_le_mul hVarDiff (h2 x hx) (abs_nonneg _) (abs_nonneg _)
    have hab : |u * (1 - u) * (p.derivative.derivative.eval u - p.derivative.derivative.eval x) +
        (u * (1 - u) - x * (1 - x)) * p.derivative.derivative.eval x| / 2 ≤ M * |u - x| := by
      nlinarith
    exact hab.trans ((mul_le_mul_of_nonneg_left hdB hM).trans_eq (by ring))
  have hBin := binomial_generator_error_le
    (fun z _ => (p.hasDerivAt z).hasDerivWithinAt)
    (fun z _ => (p.derivative.hasDerivAt z).hasDerivWithinAt) hLip hN hu
  have hExpect : (C N).expect (fun j => p.eval (((j : ℕ) : ℝ) / N)) i =
      ∑ j ∈ range (N + 1), binomRow N u j * p.eval ((j : ℝ) / N) := by
    unfold FinChain.expect
    simp only [Matrix.mulVec, dotProduct, hC]
    rw [Fin.sum_univ_eq_sum_range (fun j => binomRow N u j * p.eval ((j : ℝ) / N))]
  change |(N : ℝ) * ((C N).expect
      (fun j => p.eval (((j : ℕ) : ℝ) / N)) i - p.eval x) -
      wfDriftGenerator b (fun z => p.eval z) x| ≤ _
  rw [hExpect, wfDriftGenerator, wfGenerator_eval, Polynomial.deriv]
  change |(N : ℝ) * ((∑ j ∈ range (N + 1), binomRow N u j * p.eval ((j : ℝ) / N)) - p.eval x) -
      (x * (1 - x) / 2 * p.derivative.derivative.eval x + drift * p.derivative.eval x)| ≤ _
  have hSplit : (N : ℝ) *
      ((∑ j ∈ range (N + 1), binomRow N u j * p.eval ((j : ℝ) / N)) - p.eval x) -
      (x * (1 - x) / 2 * p.derivative.derivative.eval x + drift * p.derivative.eval x) =
      ((N : ℝ) * ((∑ j ∈ range (N + 1), binomRow N u j * p.eval ((j : ℝ) / N)) - p.eval u) -
        u * (1 - u) / 2 * p.derivative.derivative.eval u) +
      ((N : ℝ) * (p.eval u - p.eval x) - drift * p.derivative.eval x) +
      (u * (1 - u) / 2 * p.derivative.derivative.eval u -
        x * (1 - x) / 2 * p.derivative.derivative.eval x) := by ring
  rw [hSplit]
  exact (abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add hBin hFirst)) hCoeff)

theorem binomialChain_generatorLimit_polynomial
    (C : ∀ N : ℕ, FinChain (Fin (N + 1))) (q : ℕ → ℝ → ℝ)
    (hq : ∀ N : ℕ, ∀ x ∈ Set.Icc (0 : ℝ) 1, q N x ∈ Set.Icc (0 : ℝ) 1)
    (hC : ∀ (N : ℕ) (i j : Fin (N + 1)),
      (C N).P i j = binomRow N (q N (((i : ℕ) : ℝ) / N)) (j : ℕ))
    (B : ℝ) (hB : 0 ≤ B)
    (hshift : ∀ᶠ N : ℕ in atTop, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |q N x - x| ≤ B / N)
    (s theta1 theta2 : ℝ) (ε : ℕ → ℝ)
    (hε : Tendsto ε atTop (𝓝 0))
    (hdrift : ∀ᶠ N : ℕ in atTop, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |(N : ℝ) * (q N x - x) - wfSMDrift s theta1 theta2 x| ≤ ε N) :
    GeneratorLimit C (fun N => (N : ℝ)) (fun N i => ((i : ℕ) : ℝ) / N)
      (wfSelectionMutationGenerator s theta1 theta2) polynomialFunctions :=
  binomialChain_drift_generatorLimit_polynomial C q hq hC B hB hshift
    (wfSMDrift s theta1 theta2) ε hε hdrift

end Rhone.Diffusion
