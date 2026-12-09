/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.Identifiability.GenicSfs.SfsSeparator
public import Rhone.Statistics.SelectionInference.HypergeometricComposition

/-! # Hypergeometric projection of the genic expected unfolded spectrum -/

@[expose] public section

namespace Rhone.Statistics.Identifiability

open Coalescent Finset MeasureTheory Rhone.MarkovChain WrightFisherSampleInformation
open scoped Interval

noncomputable def downsampleSpectrum {n m : ℕ} (hm : m ≤ n) (p : ℕ → ℝ)
    (i : Fin (m + 1)) : ℝ :=
  ∑ j : Fin (n + 1), p j * (hypergeometricObservation n m hm j).mass i

theorem downsampleSpectrum_congr_internal {n m : ℕ} (hm : m ≤ n) {i : Fin (m + 1)}
    (hi : 0 < i.val) (him : i.val < m) {p q : ℕ → ℝ}
    (h : ∀ j, 0 < j → j < n → p j = q j) :
    downsampleSpectrum hm p i = downsampleSpectrum hm q i := by
  unfold downsampleSpectrum
  apply sum_congr rfl
  intro j _
  by_cases hj : 0 < j.val ∧ j.val < n
  · rw [h j hj.1 hj.2]
  · simp only [hypergeometricObservation_mass_zero_of_endpoint n m hm i hi him j hj,
      mul_zero]

private noncomputable def prfWeight (a x : ℝ) : ℝ :=
  if a = 0 then 1 - x else (1 - Real.exp (-a * (1 - x))) / (1 - Real.exp (-a))

private noncomputable def prfIntegrand (a : ℝ) (n j : ℕ) (x : ℝ) : ℝ :=
  (n.choose j : ℝ) * x ^ (j - 1) * (1 - x) ^ (n - j - 1) * prfWeight a x

private theorem continuous_prfIntegrand (a : ℝ) (n j : ℕ) : Continuous (prfIntegrand a n j) := by
  unfold prfIntegrand prfWeight
  split_ifs <;> fun_prop

private theorem genicPrfBin_eq_integral (a : ℝ) (n j : ℕ) :
    genicPrfBin a n j = ∫ x in (0 : ℝ)..1, prfIntegrand a n j x := by
  unfold genicPrfBin prfIntegrand prfWeight
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  ring

private theorem prfIntegrand_mul_binomial (a : ℝ) (n : ℕ) (j : Fin (n + 1))
    (hj : 0 < j.val) (hjn : j.val < n) (x : ℝ) :
    x * (1 - x) * prfIntegrand a n j x = binomRow n x j * prfWeight a x := by
  have hj' : (j.val - 1) + 1 = j.val := by omega
  have hn' : (n - j.val - 1) + 1 = n - j.val := by omega
  unfold prfIntegrand binomRow
  calc
    _ = (n.choose j.val : ℝ) * (x ^ (j.val - 1) * x) *
        ((1 - x) ^ (n - j.val - 1) * (1 - x)) * prfWeight a x := by ring
    _ = _ := by rw [← pow_succ, ← pow_succ, hj', hn']

/-- Source: sawyer_hartl1992, eq. (11)–(12). -/
theorem downsampleSpectrum_genicPrfBin (a : ℝ) {n m : ℕ} (hm : m ≤ n)
    {i : Fin (m + 1)} (hi : 0 < i.val) (him : i.val < m) :
    downsampleSpectrum hm (genicPrfBin a n) i = genicPrfBin a m i := by
  unfold downsampleSpectrum
  simp_rw [genicPrfBin_eq_integral, ← intervalIntegral.integral_mul_const]
  rw [← intervalIntegral.integral_finsetSum (s := univ)
    (fun (j : Fin (n + 1)) _ => ((continuous_prfIntegrand a n j).intervalIntegrable 0 1).mul_const
      ((hypergeometricObservation n m hm j).mass i))]
  simp only [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num),
    integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  apply (mul_left_cancel₀ (mul_pos hx.1 (sub_pos.mpr hx.2)).ne')
  rw [mul_sum, prfIntegrand_mul_binomial a m i hi him]
  have hterm (j : Fin (n + 1)) :
      x * (1 - x) * (prfIntegrand a n j x * (hypergeometricObservation n m hm j).mass i) =
      (binomRow n x j * (hypergeometricObservation n m hm j).mass i) * prfWeight a x := by
    by_cases hj : 0 < j.val ∧ j.val < n
    · rw [← mul_assoc, prfIntegrand_mul_binomial a n j hj.1 hj.2]
      ring
    · simp only [hypergeometricObservation_mass_zero_of_endpoint n m hm i hi him j hj,
        mul_zero, zero_mul]
  simp_rw [hterm]
  rw [← sum_mul, hypergeometric_binomial_comp n m hm x i]

theorem downsampleSpectrum_delete_one {n : ℕ} (p : ℕ → ℝ) (i : Fin (n + 1))
    (hi : i.val < n) :
    ((n + 1 : ℕ) : ℝ) * downsampleSpectrum (Nat.le_succ n) p i =
      ((n + 1 - i.val : ℕ) : ℝ) * p i.val + ((i.val + 1 : ℕ) : ℝ) * p (i.val + 1) := by
  let j₀ : Fin (n + 2) := ⟨i.val, by omega⟩
  let j₁ : Fin (n + 2) := ⟨i.val + 1, by omega⟩
  have hneq : j₀ ≠ j₁ := by intro h; have := congrArg Fin.val h; dsimp [j₀, j₁] at this; omega
  let f (j : Fin (n + 2)) :=
    ((n + 1 : ℕ) : ℝ) * (p j.val * (hypergeometricObservation (n + 1) n (Nat.le_succ n) j).mass i)
  have hzero (j : Fin (n + 2)) (hj : j ∉ ({j₀, j₁} : Finset (Fin (n + 2)))) : f j = 0 := by
    have h₀ : j.val ≠ i.val := by
      intro he
      have he' : j = j₀ := Fin.ext he
      exact hj (he'.symm ▸ mem_insert_self _ _)
    have h₁ : j.val ≠ i.val + 1 := by
      intro he
      have he' : j = j₁ := Fin.ext he
      exact hj (he'.symm ▸ mem_insert_of_mem (mem_singleton_self _))
    by_cases hlt : j.val < i.val
    · simp [f, hypergeometricObservation, Nat.choose_eq_zero_of_lt hlt]
    · have hz : n + 1 - j.val < n - i.val := by have := j.is_le; omega
      simp [f, hypergeometricObservation, Nat.choose_eq_zero_of_lt hz]
  have hsum : ∑ j, f j = f j₀ + f j₁ := by
    rw [← sum_subset (subset_univ ({j₀, j₁} : Finset (Fin (n + 2))))
      (fun j _ hj => hzero j hj)]
    rw [sum_insert (notMem_singleton.mpr hneq), sum_singleton]
  have hp : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hf₀ : f j₀ = ((n + 1 - i.val : ℕ) : ℝ) * p i.val := by
    have ha : (n + 1 - i.val).choose (n - i.val) = n + 1 - i.val := by
      convert Nat.choose_succ_self_right (n - i.val) using 2 <;> omega
    simp only [f, hypergeometricObservation, j₀, Nat.choose_self, Nat.cast_one, one_mul,
      Nat.choose_succ_self_right, ha]
    field_simp
  have hf₁ : f j₁ = ((i.val + 1 : ℕ) : ℝ) * p (i.val + 1) := by
    simp only [f, hypergeometricObservation, j₁, Nat.choose_succ_self_right,
      show n + 1 - (i.val + 1) = n - i.val by omega, Nat.choose_self, Nat.cast_one, mul_one]
    field_simp
  rw [downsampleSpectrum, mul_sum]
  change ∑ j, f j = _
  rw [hsum, hf₀, hf₁]

end Rhone.Statistics.Identifiability
