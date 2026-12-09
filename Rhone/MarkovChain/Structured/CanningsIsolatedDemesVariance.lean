/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.CanningsCountChain
public import Rhone.MarkovChain.CanningsVarianceEffective

/-! # Variance effective size for two isolated Cannings demes -/

@[expose] public section

namespace Rhone.MarkovChain.IsolatedDemes

open Finset

noncomputable def canningsPairRate {N' : ℕ} {Ω' : Type*} [Fintype Ω'] (M : CanningsModel N' Ω')
    (k : Fin N') : ℝ :=
  M.offspringVariance k / ((N' : ℝ) - 1)

theorem canningsRow_sum {N' : ℕ} {Ω' : Type*} [Fintype Ω'] (M : CanningsModel N' Ω')
    (i : Fin (N' + 1)) : ∑ j, M.countKernel i j = 1 :=
  M.countKernel_isStochastic.2 i

theorem canningsRow_mean {N' : ℕ} {Ω' : Type*} [Fintype Ω'] (M : CanningsModel N' Ω')
    (i : Fin (N' + 1)) : ∑ j, M.countKernel i j * ((j : ℕ) : ℝ) = ((i : ℕ) : ℝ) :=
  M.countChain_expect_count i

theorem canningsRow_var {N' : ℕ} {Ω' : Type*} [Fintype Ω'] (M : CanningsModel N' Ω')
    (k : Fin N') (i : Fin (N' + 1)) :
    ∑ j, M.countKernel i j * (((j : ℕ) : ℝ) - ((i : ℕ) : ℝ)) ^ 2 =
      (N' : ℝ) ^ 2 * (canningsPairRate M k * (((i : ℕ) : ℝ) / N') * (1 - ((i : ℕ) : ℝ) / N')) := by
  have hN : (N' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos k).ne'
  have h := M.countChain_frequency_variance k i
  have h2 : ∑ j, M.countKernel i j * (((j : ℕ) : ℝ) / N' - ((i : ℕ) : ℝ) / N') ^ 2 =
      M.offspringVariance k / ((N' : ℝ) - 1) * (((i : ℕ) : ℝ) / N') * (1 - ((i : ℕ) : ℝ) / N') := h
  have h3 : ∀ j : Fin (N' + 1), M.countKernel i j * (((j : ℕ) : ℝ) - ((i : ℕ) : ℝ)) ^ 2 =
      (N' : ℝ) ^ 2 * (M.countKernel i j * (((j : ℕ) : ℝ) / N' - ((i : ℕ) : ℝ) / N') ^ 2) := by
    intro j; field_simp
  rw [Finset.sum_congr rfl fun j _ => h3 j, ← Finset.mul_sum, h2]
  unfold canningsPairRate
  ring

theorem two_deme_sum {A B : ℕ} (r1 : Fin (A + 1) → ℝ) (r2 : Fin (B + 1) → ℝ)
    (h1 : ∑ j, r1 j = 1) (h2 : ∑ j, r2 j = 1) (m1 m2 : ℝ)
    (hm1 : ∑ j, r1 j * ((j : ℕ) : ℝ) = m1) (hm2 : ∑ j, r2 j * ((j : ℕ) : ℝ) = m2) (T : ℝ) :
    ∑ j1, ∑ j2, r1 j1 * r2 j2 * (((((j1 : ℕ) : ℝ) + ((j2 : ℕ) : ℝ)) - (m1 + m2)) / T) ^ 2 =
      ((∑ j, r1 j * (((j : ℕ) : ℝ) - m1) ^ 2) + ∑ j, r2 j * (((j : ℕ) : ℝ) - m2) ^ 2) / T ^ 2 := by
  have a1 : ∑ j, r1 j * (((j : ℕ) : ℝ) - m1) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, hm1, ← Finset.sum_mul, h1]; ring
  have a2 : ∑ j, r2 j * (((j : ℕ) : ℝ) - m2) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, hm2, ← Finset.sum_mul, h2]; ring
  have e : ∀ j1 : Fin (A + 1), ∀ j2 : Fin (B + 1),
      r1 j1 * r2 j2 * (((((j1 : ℕ) : ℝ) + ((j2 : ℕ) : ℝ)) - (m1 + m2)) / T) ^ 2 =
      (1 / T ^ 2) * ((r1 j1 * (((j1 : ℕ) : ℝ) - m1) ^ 2) * r2 j2 +
        r1 j1 * (r2 j2 * (((j2 : ℕ) : ℝ) - m2) ^ 2) +
        2 * ((r1 j1 * (((j1 : ℕ) : ℝ) - m1)) * (r2 j2 * (((j2 : ℕ) : ℝ) - m2)))) := by
    intro j1 j2; rw [div_pow]; ring
  simp only [e, ← Finset.mul_sum, Finset.sum_add_distrib]
  simp only [← Finset.sum_mul, h1, h2, a1, a2]
  ring

noncomputable def isolatedCanningsGlobalVar {N1 N2 : ℕ} {Ω1 Ω2 : Type*} [Fintype Ω1] [Fintype Ω2]
    (M1 : CanningsModel N1 Ω1) (M2 : CanningsModel N2 Ω2) (i1 : Fin (N1 + 1))
    (i2 : Fin (N2 + 1)) : ℝ :=
  ∑ j1 : Fin (N1 + 1), ∑ j2 : Fin (N2 + 1), M1.countKernel i1 j1 * M2.countKernel i2 j2 *
    ((((j1 : ℕ) : ℝ) + ((j2 : ℕ) : ℝ)) / ((N1 : ℝ) + N2) -
      (((i1 : ℕ) : ℝ) + ((i2 : ℕ) : ℝ)) / ((N1 : ℝ) + N2)) ^ 2

noncomputable def isolatedCanningsGlobalMean {N1 N2 : ℕ} {Ω1 Ω2 : Type*} [Fintype Ω1]
    [Fintype Ω2] (M1 : CanningsModel N1 Ω1) (M2 : CanningsModel N2 Ω2) (i1 : Fin (N1 + 1))
    (i2 : Fin (N2 + 1)) : ℝ :=
  ∑ j1 : Fin (N1 + 1), ∑ j2 : Fin (N2 + 1), M1.countKernel i1 j1 * M2.countKernel i2 j2 *
    ((((j1 : ℕ) : ℝ) + ((j2 : ℕ) : ℝ)) / ((N1 : ℝ) + N2))

noncomputable def isolatedCanningsTrueVar {N1 N2 : ℕ} {Ω1 Ω2 : Type*} [Fintype Ω1]
    [Fintype Ω2] (M1 : CanningsModel N1 Ω1) (M2 : CanningsModel N2 Ω2) (i1 : Fin (N1 + 1))
    (i2 : Fin (N2 + 1)) : ℝ :=
  ∑ j1 : Fin (N1 + 1), ∑ j2 : Fin (N2 + 1), M1.countKernel i1 j1 * M2.countKernel i2 j2 *
    ((((j1 : ℕ) : ℝ) + ((j2 : ℕ) : ℝ)) / ((N1 : ℝ) + N2) -
      isolatedCanningsGlobalMean M1 M2 i1 i2) ^ 2

/-- Source: cannings1974, sec. 3, p. 266; ewens2004, sec. 3.3. -/
theorem isolatedCanningsGlobalMean_eq {N1 N2 : ℕ} {Ω1 Ω2 : Type*} [Fintype Ω1] [Fintype Ω2]
    (M1 : CanningsModel N1 Ω1) (M2 : CanningsModel N2 Ω2) (i1 : Fin (N1 + 1))
    (i2 : Fin (N2 + 1)) :
    isolatedCanningsGlobalMean M1 M2 i1 i2 =
      (((i1 : ℕ) : ℝ) + ((i2 : ℕ) : ℝ)) / ((N1 : ℝ) + N2) := by
  unfold isolatedCanningsGlobalMean
  have e : ∀ j1 : Fin (N1 + 1), ∀ j2 : Fin (N2 + 1),
      M1.countKernel i1 j1 * M2.countKernel i2 j2 *
        ((((j1 : ℕ) : ℝ) + ((j2 : ℕ) : ℝ)) / ((N1 : ℝ) + N2)) =
      (1 / ((N1 : ℝ) + N2)) * ((M1.countKernel i1 j1 * ((j1 : ℕ) : ℝ)) * M2.countKernel i2 j2 +
        M1.countKernel i1 j1 * (M2.countKernel i2 j2 * ((j2 : ℕ) : ℝ))) := by
    intro j1 j2; ring
  simp only [e, ← Finset.mul_sum, Finset.sum_add_distrib]
  simp only [← Finset.sum_mul, canningsRow_sum, canningsRow_mean]
  ring

/-- Source: cannings1974, sec. 3, p. 266; ewens2004, sec. 3.3. -/
theorem isolatedCanningsTrueVar_eq_globalVar {N1 N2 : ℕ} {Ω1 Ω2 : Type*} [Fintype Ω1]
    [Fintype Ω2] (M1 : CanningsModel N1 Ω1) (M2 : CanningsModel N2 Ω2) (i1 : Fin (N1 + 1))
    (i2 : Fin (N2 + 1)) :
    isolatedCanningsTrueVar M1 M2 i1 i2 = isolatedCanningsGlobalVar M1 M2 i1 i2 := by
  unfold isolatedCanningsTrueVar isolatedCanningsGlobalVar
  simp only [isolatedCanningsGlobalMean_eq]

/-- Source: cannings1974, sec. 3, p. 266; ewens2004, sec. 3.3. -/
theorem isolatedCanningsGlobalVar_eq {N1 N2 : ℕ} {Ω1 Ω2 : Type*} [Fintype Ω1] [Fintype Ω2]
    (M1 : CanningsModel N1 Ω1) (M2 : CanningsModel N2 Ω2) (k1 : Fin N1) (k2 : Fin N2)
    (i1 : Fin (N1 + 1)) (i2 : Fin (N2 + 1)) :
    isolatedCanningsGlobalVar M1 M2 i1 i2 =
      ((N1 : ℝ) ^ 2 * (canningsPairRate M1 k1 * (((i1 : ℕ) : ℝ) / N1) *
          (1 - ((i1 : ℕ) : ℝ) / N1)) +
        (N2 : ℝ) ^ 2 * (canningsPairRate M2 k2 * (((i2 : ℕ) : ℝ) / N2) *
          (1 - ((i2 : ℕ) : ℝ) / N2))) / ((N1 : ℝ) + N2) ^ 2 := by
  unfold isolatedCanningsGlobalVar
  have h := two_deme_sum (M1.countKernel i1) (M2.countKernel i2) (canningsRow_sum M1 i1)
    (canningsRow_sum M2 i2) _ _ (canningsRow_mean M1 i1) (canningsRow_mean M2 i2)
    ((N1 : ℝ) + N2)
  rw [canningsRow_var M1 k1 i1, canningsRow_var M2 k2 i2] at h
  rw [← h]
  refine Finset.sum_congr rfl fun j1 _ => Finset.sum_congr rfl fun j2 _ => ?_
  rw [← sub_div]

theorem isolatedCanningsGlobalVar_split {h : ℕ} (hh : 0 < h) {Ω1 Ω2 : Type*} [Fintype Ω1]
    [Fintype Ω2] (M1 : CanningsModel (2 * h) Ω1) (M2 : CanningsModel (2 * h) Ω2)
    (hv1 : 0 < M1.offspringVariance ⟨0, by omega⟩)
    (hv2 : 0 < M2.offspringVariance ⟨0, by omega⟩) :
    isolatedCanningsGlobalVar M1 M2 0 ⟨2 * h, by omega⟩ = 0 ∧
      0 < isolatedCanningsGlobalVar M1 M2 ⟨h, by omega⟩ ⟨h, by omega⟩ := by
  have hN : (2 : ℝ) ≤ ((2 * h : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ h := by exact_mod_cast hh
    push_cast; linarith
  have hN0 : ((2 * h : ℕ) : ℝ) ≠ 0 := by linarith
  have hN1 : 0 < ((2 * h : ℕ) : ℝ) - 1 := by linarith
  have hp : (((h : ℕ) : ℝ) / ((2 * h : ℕ) : ℝ)) = 1 / 2 := by
    push_cast; have : (h : ℝ) ≠ 0 := by positivity
    field_simp
  constructor
  · rw [isolatedCanningsGlobalVar_eq M1 M2 ⟨0, by omega⟩ ⟨0, by omega⟩]
    have h1 : ((2 * h : ℕ) : ℝ) / ((2 * h : ℕ) : ℝ) = 1 := div_self hN0
    simp only [Fin.val_zero, h1, Nat.cast_zero, zero_div, sub_zero, sub_self, mul_zero,
      zero_mul, add_zero]
  · rw [isolatedCanningsGlobalVar_eq M1 M2 ⟨0, by omega⟩ ⟨0, by omega⟩]
    simp only [hp]
    unfold canningsPairRate
    have c1 : 0 < M1.offspringVariance ⟨0, by omega⟩ / (((2 * h : ℕ) : ℝ) - 1) :=
      div_pos hv1 hN1
    have c2 : 0 < M2.offspringVariance ⟨0, by omega⟩ / (((2 * h : ℕ) : ℝ) - 1) :=
      div_pos hv2 hN1
    have hpos : 0 < ((2 * h : ℕ) : ℝ) := by linarith
    positivity

/-- Source: durrett2008, sec. 4.4, pp. 143–144; durrett2008, sec. 4.6, p. 150. -/
theorem variance_effective_not_scalar_isolated_cannings {h : ℕ} (hh : 0 < h) {Ω1 Ω2 : Type*}
    [Fintype Ω1] [Fintype Ω2] (M1 : CanningsModel (2 * h) Ω1) (M2 : CanningsModel (2 * h) Ω2)
    (hv1 : 0 < M1.offspringVariance ⟨0, by omega⟩)
    (hv2 : 0 < M2.offspringVariance ⟨0, by omega⟩) :
    ¬ ∃ Ne : ℝ, 0 < Ne ∧ ∀ i1 i2 : Fin (2 * h + 1), i1.val + i2.val = 2 * h →
      isolatedCanningsTrueVar M1 M2 i1 i2 = (1 / 2) * (1 - 1 / 2) / (2 * Ne) := by
  rintro ⟨Ne, hNe, hall⟩
  have h02 := hall ⟨0, by omega⟩ ⟨2 * h, by omega⟩ (by simp)
  rw [isolatedCanningsTrueVar_eq_globalVar] at h02
  have h0 := (isolatedCanningsGlobalVar_split hh M1 M2 hv1 hv2).1
  have hhh := hall ⟨h, by omega⟩ ⟨h, by omega⟩ (by simp; omega)
  rw [isolatedCanningsTrueVar_eq_globalVar] at hhh
  have h1 := (isolatedCanningsGlobalVar_split hh M1 M2 hv1 hv2).2
  have : 0 < (1 / 2 : ℝ) * (1 - 1 / 2) / (2 * Ne) := by positivity
  have h0' : isolatedCanningsGlobalVar M1 M2 ⟨0, by omega⟩ ⟨2 * h, by omega⟩ = 0 := h0
  linarith

theorem isolatedCanningsGlobalVar_wfModel_two :
    isolatedCanningsGlobalVar (wfModel 2) (wfModel 2) 0 2 = 0 ∧
      isolatedCanningsGlobalVar (wfModel 2) (wfModel 2) 1 1 = 1 / 16 := by
  have k : Fin 2 := 0
  constructor
  · rw [isolatedCanningsGlobalVar_eq (wfModel 2) (wfModel 2) 0 0]
    simp
  · rw [isolatedCanningsGlobalVar_eq (wfModel 2) (wfModel 2) 0 0]
    simp only [canningsPairRate, wfModel_offspringVariance]
    norm_num

end Rhone.MarkovChain.IsolatedDemes
