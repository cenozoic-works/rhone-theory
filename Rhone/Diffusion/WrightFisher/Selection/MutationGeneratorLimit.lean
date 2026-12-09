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
# Polynomial generator convergence with selection and mutation

Source: durrett2008, sec. 7.2, eq. (7.3), p. 254. -/

@[expose] public section

namespace Rhone.Diffusion

open Finset Filter Topology MarkovChain

theorem wfSM_generatorLimit_polynomial (s : ℝ) {theta1 theta2 : ℝ}
    (htheta1 : 0 ≤ theta1) (htheta2 : 0 ≤ theta2) :
    GeneratorLimit (Sₙ := fun N => Fin (N + 1))
      (fun N => wfSMChain s theta1 theta2 N) (fun N => (N : ℝ))
      (fun N i => ((i : ℕ) : ℝ) / N)
      (wfSelectionMutationGenerator s theta1 theta2) polynomialFunctions := by
  refine GeneratorLimit.of_bound fun f hf => ?_
  rcases hf with ⟨p, rfl⟩
  obtain ⟨M2, hM2⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (p.derivative.derivative.continuousOn (s := Set.Icc (0 : ℝ) 1))
  obtain ⟨M3, hM3⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (p.derivative.derivative.derivative.continuousOn (s := Set.Icc (0 : ℝ) 1))
  let M := |M2| + |M3| + 1
  let B := wfSMBound s theta1 theta2
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hB : 0 ≤ B := wfSMBound_nonneg s theta1 theta2
  have h2 : ∀ x ∈ Set.Icc (0 : ℝ) 1, |p.derivative.derivative.eval x| ≤ M := by
    intro x hx
    have hh : |p.derivative.derivative.eval x| ≤ M2 := by
      simpa [Real.norm_eq_abs] using hM2 x hx
    exact hh.trans (by dsimp [M]; linarith [le_abs_self M2, abs_nonneg M3])
  have h3 : ∀ x ∈ Set.Icc (0 : ℝ) 1, |p.derivative.derivative.derivative.eval x| ≤ M := by
    intro x hx
    have hh : |p.derivative.derivative.derivative.eval x| ≤ M3 := by
      simpa [Real.norm_eq_abs] using hM3 x hx
    exact hh.trans (by dsimp [M]; linarith [le_abs_self M3, abs_nonneg M2])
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
  refine ⟨fun N => 7 * M / (192 * Real.sqrt (N : ℝ)) + M * B ^ 2 / N + M * B / N, ?_, ?_⟩
  · have hfirst : Tendsto (fun N : ℕ => 7 * M / (192 * Real.sqrt (N : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (hsqrt.const_mul_atTop (by norm_num : (0 : ℝ) < 192))
    have hsecond := tendsto_const_div_atTop_nhds_zero_nat (M * B ^ 2)
    have hthird := tendsto_const_div_atTop_nhds_zero_nat (M * B)
    simpa only [add_zero] using (hfirst.add hsecond).add hthird
  filter_upwards [wfSMProb_eventually_eq s htheta1 htheta2, eventually_ge_atTop 1]
    with N he hN i
  let x : ℝ := ((i : ℕ) : ℝ) / N
  let q := wfSMProb s theta1 theta2 N x
  let b := wfSMDrift s theta1 theta2 x
  have hx : x ∈ Set.Icc (0 : ℝ) 1 := freq_mem_Icc hN i
  have hq : q ∈ Set.Icc (0 : ℝ) 1 := wfSMProb_mem_Icc s theta1 theta2 N hx
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  have hN0 : (N : ℝ) ≠ 0 := hNp.ne'
  have hb : |b| ≤ B := abs_wfSMDrift_le s theta1 theta2 hx
  have heq : q - x = b / N := by dsimp [q, b]; rw [he]; ring
  have hNdelta : (N : ℝ) * (q - x) = b := by rw [heq]; field_simp
  have hdB : |q - x| ≤ B / N := by
    rw [heq, abs_div, abs_of_pos hNp]
    exact div_le_div_of_nonneg_right hb hNp.le
  have hd1 : |q - x| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hq.1, hq.2, hx.1, hx.2]
  have hd3 : |q - x| ^ 3 ≤ (q - x) ^ 2 := by
    calc |q - x| ^ 3 = |q - x| ^ 2 * |q - x| := by ring
         _ ≤ |q - x| ^ 2 * 1 := mul_le_mul_of_nonneg_left hd1 (sq_nonneg _)
         _ = (q - x) ^ 2 := by rw [mul_one, sq_abs]
  have hNd2 : (N : ℝ) * (q - x) ^ 2 ≤ B ^ 2 / N := by
    have hh : (q - x) ^ 2 ≤ (B / N) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (q - x)) hdB 2
    calc (N : ℝ) * (q - x) ^ 2 ≤ N * (B / N) ^ 2 :=
          mul_le_mul_of_nonneg_left hh hNp.le
         _ = B ^ 2 / N := by field_simp
  have hT := Analysis.abs_taylor_two_remainder_le
    (fun z _ => (p.hasDerivAt z).hasDerivWithinAt)
    (fun z _ => (p.derivative.hasDerivAt z).hasDerivWithinAt) hLip hx hq
  have hTaylor : |p.eval q - p.eval x - p.derivative.eval x * (q - x)| ≤
      M * (q - x) ^ 2 := by
    have heT : p.eval q - p.eval x - p.derivative.eval x * (q - x) =
        (p.eval q - p.eval x - p.derivative.eval x * (q - x) -
          p.derivative.derivative.eval x / 2 * (q - x) ^ 2) +
          p.derivative.derivative.eval x / 2 * (q - x) ^ 2 := by ring
    rw [heT]
    calc _ ≤ |p.eval q - p.eval x - p.derivative.eval x * (q - x) -
          p.derivative.derivative.eval x / 2 * (q - x) ^ 2| +
          |p.derivative.derivative.eval x / 2 * (q - x) ^ 2| := abs_add_le _ _
         _ ≤ M / 6 * |q - x| ^ 3 + M / 2 * (q - x) ^ 2 := by
           refine add_le_add hT ?_
           rw [abs_mul, abs_div, abs_of_nonneg (sq_nonneg (q - x))]
           norm_num
           exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (h2 x hx) (by norm_num))
             (sq_nonneg _)
         _ ≤ M / 6 * (q - x) ^ 2 + M / 2 * (q - x) ^ 2 := by gcongr
         _ ≤ M * (q - x) ^ 2 := by nlinarith [mul_nonneg hM (sq_nonneg (q - x))]
  have hFirst : |(N : ℝ) * (p.eval q - p.eval x) - b * p.derivative.eval x| ≤
      M * B ^ 2 / N := by
    have heF : (N : ℝ) * (p.eval q - p.eval x) - b * p.derivative.eval x =
        N * (p.eval q - p.eval x - p.derivative.eval x * (q - x)) := by rw [← hNdelta]; ring
    rw [heF, abs_mul, abs_of_pos hNp]
    calc _ ≤ N * (M * (q - x) ^ 2) := mul_le_mul_of_nonneg_left hTaylor hNp.le
         _ = M * (N * (q - x) ^ 2) := by ring
         _ ≤ M * (B ^ 2 / N) := mul_le_mul_of_nonneg_left hNd2 hM
         _ = M * B ^ 2 / N := by ring
  have hVar0 : 0 ≤ q * (1 - q) := mul_nonneg hq.1 (sub_nonneg.mpr hq.2)
  have hVar1 : |q * (1 - q)| ≤ 1 := by rw [abs_of_nonneg hVar0]; nlinarith [sq_nonneg (q - 1 / 2)]
  have hVarDiff : |q * (1 - q) - x * (1 - x)| ≤ |q - x| := by
    have hh : |1 - q - x| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hq.1, hq.2]
    have heV : q * (1 - q) - x * (1 - x) = (q - x) * (1 - q - x) := by ring
    rw [heV, abs_mul]
    exact (mul_le_mul_of_nonneg_left hh (abs_nonneg _)).trans_eq (mul_one _)
  have hCoeff : |q * (1 - q) / 2 * p.derivative.derivative.eval q -
      x * (1 - x) / 2 * p.derivative.derivative.eval x| ≤ M * B / N := by
    have heC : q * (1 - q) / 2 * p.derivative.derivative.eval q -
        x * (1 - x) / 2 * p.derivative.derivative.eval x =
        (q * (1 - q) * (p.derivative.derivative.eval q - p.derivative.derivative.eval x) +
          (q * (1 - q) - x * (1 - x)) * p.derivative.derivative.eval x) / 2 := by ring
    rw [heC, abs_div]
    norm_num
    have ha := abs_add_le
      (q * (1 - q) * (p.derivative.derivative.eval q - p.derivative.derivative.eval x))
      ((q * (1 - q) - x * (1 - x)) * p.derivative.derivative.eval x)
    have hterm1 :
        |q * (1 - q) * (p.derivative.derivative.eval q - p.derivative.derivative.eval x)| ≤
        M * |q - x| := by
      rw [abs_mul]
      exact (mul_le_mul hVar1 (hLip q hq x hx) (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
    have hterm2 : |(q * (1 - q) - x * (1 - x)) * p.derivative.derivative.eval x| ≤
        |q - x| * M := by
      rw [abs_mul]
      exact mul_le_mul hVarDiff (h2 x hx) (abs_nonneg _) (abs_nonneg _)
    have hab : |q * (1 - q) * (p.derivative.derivative.eval q - p.derivative.derivative.eval x) +
        (q * (1 - q) - x * (1 - x)) * p.derivative.derivative.eval x| / 2 ≤ M * |q - x| := by
      nlinarith
    exact hab.trans ((mul_le_mul_of_nonneg_left hdB hM).trans_eq (by ring))
  have hBin := binomial_generator_error_le
    (fun z _ => (p.hasDerivAt z).hasDerivWithinAt)
    (fun z _ => (p.derivative.hasDerivAt z).hasDerivWithinAt) hLip hN hq
  have hExpect : (wfSMChain s theta1 theta2 N).expect (fun j => p.eval (((j : ℕ) : ℝ) / N)) i =
      ∑ j ∈ range (N + 1), binomRow N q j * p.eval ((j : ℝ) / N) := by
    change (wfSMKernel s theta1 theta2 N).expect _ i = _
    unfold CountKernel.expect wfSMKernel
    simp only []
    rw [Fin.sum_univ_eq_sum_range (fun j => binomRow N q j * p.eval ((j : ℝ) / N))]
  change |(N : ℝ) * ((wfSMChain s theta1 theta2 N).expect
      (fun j => p.eval (((j : ℕ) : ℝ) / N)) i - p.eval x) -
      wfSelectionMutationGenerator s theta1 theta2 (fun z => p.eval z) x| ≤ _
  rw [hExpect, wfSelectionMutationGenerator, wfGenerator_eval, Polynomial.deriv]
  change |(N : ℝ) * ((∑ j ∈ range (N + 1), binomRow N q j * p.eval ((j : ℝ) / N)) - p.eval x) -
      (x * (1 - x) / 2 * p.derivative.derivative.eval x + b * p.derivative.eval x)| ≤ _
  have hSplit : (N : ℝ) *
      ((∑ j ∈ range (N + 1), binomRow N q j * p.eval ((j : ℝ) / N)) - p.eval x) -
      (x * (1 - x) / 2 * p.derivative.derivative.eval x + b * p.derivative.eval x) =
      ((N : ℝ) * ((∑ j ∈ range (N + 1), binomRow N q j * p.eval ((j : ℝ) / N)) - p.eval q) -
        q * (1 - q) / 2 * p.derivative.derivative.eval q) +
      ((N : ℝ) * (p.eval q - p.eval x) - b * p.derivative.eval x) +
      (q * (1 - q) / 2 * p.derivative.derivative.eval q -
        x * (1 - x) / 2 * p.derivative.derivative.eval x) := by ring
  rw [hSplit]
  exact (abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add hBin hFirst)) hCoeff)

end Rhone.Diffusion
