/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.TwoLocus.MoranSharedTrace

/-! # Shared update randomness for neutral Moran mutation and recombination -/

@[expose] public section

namespace Rhone.Diffusion

open MvPolynomial Finset MarkovChain

variable {N KA KB : ℕ}

abbrev MoranRecombiningLabel (N KA KB : ℕ) :=
  MoranUpdateLabel N KA KB ⊕ (Fin N × Fin N × Fin N)

def moranRecombiningUpdate (ω : MoranPopulation N KA KB) :
    MoranRecombiningLabel N KA KB → MoranPopulation N KA KB
  | .inl (k, l, m) => moranSharedUpdate ω k l m
  | .inr (k, l, r) => Function.update ω k ((ω l).1, (ω r).2)

noncomputable def moranRecombiningWeight (N : ℕ) (θA θB ρ : ℝ)
    (πA : Fin KA → ℝ) (πB : Fin KB → ℝ) : MoranRecombiningLabel N KA KB → ℝ
  | .inl (_, _, m) => (N : ℝ)⁻¹ * (N : ℝ)⁻¹ *
      (moranMutationWeight N θA θB πA πB m - (if m = none then ρ / N else 0))
  | .inr _ => (N : ℝ)⁻¹ * (N : ℝ)⁻¹ * (N : ℝ)⁻¹ * (ρ / N)

theorem moranRecombiningWeight_nonneg (hN : 0 < N)
    {θA θB ρ : ℝ} (hθA : 0 ≤ θA) (hθB : 0 ≤ θB) (hρ : 0 ≤ ρ)
    (hNθ : θA + θB + ρ ≤ N) {πA : Fin KA → ℝ} {πB : Fin KB → ℝ}
    (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (e : MoranRecombiningLabel N KA KB) : 0 ≤ moranRecombiningWeight N θA θB ρ πA πB e := by
  have hNr : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  rcases e with ⟨k, l, _ | m⟩ | ⟨k, l, r⟩
  · simp only [moranRecombiningWeight, moranMutationWeight, ↓reduceIte]
    apply mul_nonneg (by positivity)
    rw [sub_sub, sub_sub, ← add_div, ← add_div, sub_nonneg, div_le_iff₀ hNr]
    simpa only [← add_assoc, one_mul] using hNθ
  · have hn := moranMutationWeight_nonneg hN hθA hθB
      ((le_add_of_nonneg_right hρ).trans hNθ) hπA0 hπB0 (some m)
    simp only [moranRecombiningWeight, Option.some_ne_none, ↓reduceIte, sub_zero]
    positivity
  · simp only [moranRecombiningWeight]
    positivity

def moranRecombiningProjectA : MoranRecombiningLabel N KA KB → MoranUpdateLabel N KA KB
  | .inl e => e
  | .inr (k, l, _) => (k, l, none)

def moranRecombiningProjectB : MoranRecombiningLabel N KA KB → MoranUpdateLabel N KA KB
  | .inl e => e
  | .inr (k, _, r) => (k, r, none)

private theorem sum_isUniform (hN : 0 < N) (x : ℝ) :
    (∑ _ : Fin N, (N : ℝ)⁻¹ * x) = x := by
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp [nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hn]

private theorem sum_moranRecombining_parentA (hN : 0 < N)
    (ρ : ℝ) (F : MoranUpdateLabel N KA KB → ℝ) :
    (∑ k : Fin N, ∑ l : Fin N, ∑ _r : Fin N,
      (N : ℝ)⁻¹ * (N : ℝ)⁻¹ * (N : ℝ)⁻¹ * (ρ / N) * F (k, l, none)) =
      ∑ k : Fin N, ∑ l : Fin N, (N : ℝ)⁻¹ * (N : ℝ)⁻¹ * (ρ / N) * F (k, l, none) := by
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro l _
  rw [show (N : ℝ)⁻¹ * (N : ℝ)⁻¹ * (N : ℝ)⁻¹ * (ρ / N) * F (k, l, none) =
      (N : ℝ)⁻¹ * ((N : ℝ)⁻¹ * (N : ℝ)⁻¹ * (ρ / N) * F (k, l, none)) by ring,
    sum_isUniform hN]

private theorem sum_moranRecombining_parentB (hN : 0 < N)
    (ρ : ℝ) (F : MoranUpdateLabel N KA KB → ℝ) :
    (∑ k : Fin N, ∑ _l : Fin N, ∑ r : Fin N,
      (N : ℝ)⁻¹ * (N : ℝ)⁻¹ * (N : ℝ)⁻¹ * (ρ / N) * F (k, r, none)) =
      ∑ k : Fin N, ∑ r : Fin N, (N : ℝ)⁻¹ * (N : ℝ)⁻¹ * (ρ / N) * F (k, r, none) := by
  calc
    _ = ∑ k : Fin N, ∑ r : Fin N, ∑ _l : Fin N,
        (N : ℝ)⁻¹ * (N : ℝ)⁻¹ * (N : ℝ)⁻¹ * (ρ / N) * F (k, r, none) :=
      sum_congr rfl fun _ _ => sum_comm
    _ = _ := sum_moranRecombining_parentA hN ρ F

private theorem sum_moranRecombining_single_parent_deficit
    (θA θB ρ : ℝ) (πA : Fin KA → ℝ) (πB : Fin KB → ℝ)
    (F : MoranUpdateLabel N KA KB → ℝ) :
    (∑ e : MoranUpdateLabel N KA KB, moranRecombiningWeight N θA θB ρ πA πB (.inl e) * F e) =
      (∑ e, moranUpdateLabelWeight N θA θB πA πB e * F e) -
      ∑ k : Fin N, ∑ l : Fin N, (N : ℝ)⁻¹ * (N : ℝ)⁻¹ * (ρ / N) * F (k, l, none) := by
  simp only [Fintype.sum_prod_type, moranRecombiningWeight, moranUpdateLabelWeight,
    mul_sub, sub_mul, sum_sub_distrib, Fintype.sum_option, ↓reduceIte,
    Option.some_ne_none, mul_zero, zero_mul, sum_const_zero, add_zero]

theorem sum_moranRecombiningWeight_projectA (hN : 0 < N)
    (θA θB ρ : ℝ) (πA : Fin KA → ℝ) (πB : Fin KB → ℝ)
    (F : MoranUpdateLabel N KA KB → ℝ) :
    (∑ e, moranRecombiningWeight N θA θB ρ πA πB e * F (moranRecombiningProjectA e)) =
      ∑ e, moranUpdateLabelWeight N θA θB πA πB e * F e := by
  simp only [Fintype.sum_sum_type, moranRecombiningProjectA]
  rw [sum_moranRecombining_single_parent_deficit]
  simp only [Fintype.sum_prod_type, moranRecombiningWeight]
  rw [sum_moranRecombining_parentA hN]
  ring

theorem sum_moranRecombiningWeight_projectB (hN : 0 < N)
    (θA θB ρ : ℝ) (πA : Fin KA → ℝ) (πB : Fin KB → ℝ)
    (F : MoranUpdateLabel N KA KB → ℝ) :
    (∑ e, moranRecombiningWeight N θA θB ρ πA πB e * F (moranRecombiningProjectB e)) =
      ∑ e, moranUpdateLabelWeight N θA θB πA πB e * F e := by
  simp only [Fintype.sum_sum_type, moranRecombiningProjectB]
  rw [sum_moranRecombining_single_parent_deficit]
  simp only [Fintype.sum_prod_type, moranRecombiningWeight]
  rw [sum_moranRecombining_parentB hN]
  ring

theorem sum_moranRecombiningWeight (hN : 0 < N)
    (θA θB ρ : ℝ) {πA : Fin KA → ℝ} {πB : Fin KB → ℝ}
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1) :
    ∑ e, moranRecombiningWeight N θA θB ρ πA πB e = 1 := by
  have h := sum_moranRecombiningWeight_projectA hN θA θB ρ πA πB (fun _ => 1)
  simp only [mul_one] at h
  exact h.trans (sum_moranUpdateLabelWeight hN θA θB hπA hπB)

private theorem sum_marginal_product_empirical (ω : MoranPopulation N KA KB)
    (F : Fin KA × Fin KB → ℝ) :
    (∑ i : Fin KA, ∑ j : Fin KB, (∑ k, moranFreq N ω (i, k)) *
      (∑ l, moranFreq N ω (l, j)) * F (i, j)) =
    ∑ a : Fin N, (N : ℝ)⁻¹ * ∑ b : Fin N, (N : ℝ)⁻¹ * F ((ω a).1, (ω b).2) := by
  let G (g : Fin KA × Fin KB) := ∑ d, moranFreq N ω d * F (g.1, d.2)
  have hInner (a : Fin N) : (∑ b : Fin N, (N : ℝ)⁻¹ * F ((ω a).1, (ω b).2)) =
      G (ω a) := sum_inv_mul_comp_eq_sum_moranFreq ω (fun d => F ((ω a).1, d.2))
  simp_rw [hInner]
  rw [sum_inv_mul_comp_eq_sum_moranFreq ω G]
  dsimp only [G]
  simp only [Fintype.sum_prod_type, mul_sum, sum_mul]
  apply sum_congr rfl
  intro i _
  let L (j : Fin KB) (l : Fin KA) (k : Fin KB) :=
    moranFreq N ω (i, k) * moranFreq N ω (l, j) * F (i, j)
  change (∑ j, ∑ l, ∑ k, L j l k) = _
  calc
    _ = ∑ j, ∑ k, ∑ l, L j l k := sum_congr rfl fun _ _ => sum_comm
    _ = ∑ k, ∑ j, ∑ l, L j l k := sum_comm
    _ = ∑ k, ∑ l, ∑ j, L j l k := sum_congr rfl fun _ _ => sum_comm
    _ = _ := by simp only [L, mul_assoc]

theorem sum_moranRate_recombining_neutral (θA θB ρ : ℝ)
    (πA : Fin KA → ℝ) (πB : Fin KB → ℝ) (i₀ : Fin KA)
    (ω : MoranPopulation N KA KB) (F : Fin KA × Fin KB → ℝ) :
    (∑ g, moranRate θA θB ρ πA πB i₀ 0 N (moranFreq N ω) g * F g) =
      (∑ l : Fin N, ∑ m, (N : ℝ)⁻¹ *
        (moranMutationWeight N θA θB πA πB m - (if m = none then ρ / N else 0)) *
          F (moranMutate (ω l) m)) +
      ∑ l : Fin N, ∑ r : Fin N, (N : ℝ)⁻¹ * (N : ℝ)⁻¹ * (ρ / N) * F ((ω l).1, (ω r).2) := by
  let x := moranFreq N ω
  let a := θA / (N : ℝ)
  let b := θB / (N : ℝ)
  let c := ρ / (N : ℝ)
  let q := 1 - a - b - c
  have hRate (i : Fin KA) (j : Fin KB) : moranRate θA θB ρ πA πB i₀ 0 N x (i, j) =
      q * x (i, j) + a * (πA i * ∑ k, x (k, j)) + b * (πB j * ∑ l, x (i, l)) +
        c * ((∑ l, x (i, l)) * ∑ k, x (k, j)) := by
    simp only [moranRate, twoLocusDrift, map_add, map_mul, eval_C, zero_mul, add_zero,
      eval_neutralDrift, margA, margB, map_sum, eval_X]
    dsimp only [q, a, b, c]
    ring
  let W (m : MoranMutation KA KB) :=
    moranMutationWeight N θA θB πA πB m - (if m = none then ρ / N else 0)
  have hMut (g : Fin KA × Fin KB) :
      (∑ m, W m * F (moranMutate g m)) =
        q * F g + a * (∑ i, πA i * F (i, g.2)) + b * (∑ j, πB j * F (g.1, j)) := by
    simp only [Fintype.sum_option, Fintype.sum_sum_type, W, moranMutationWeight, moranMutate,
      Option.some_ne_none, ↓reduceIte, sub_zero, mul_assoc, ← Finset.mul_sum, q, a, b, c]
    ring
  change _ = (∑ l : Fin N, ∑ m, (N : ℝ)⁻¹ * W m * F (moranMutate (ω l) m)) + _
  have hleft :
      (∑ l : Fin N, ∑ m, (N : ℝ)⁻¹ * W m * F (moranMutate (ω l) m)) =
        ∑ g, x g * ∑ m, W m * F (moranMutate g m) := by
    calc
      _ = ∑ l : Fin N, (N : ℝ)⁻¹ * ∑ m, W m * F (moranMutate (ω l) m) := by
        simp only [Finset.mul_sum, mul_assoc]
      _ = _ := sum_inv_mul_comp_eq_sum_moranFreq ω (fun g => ∑ m, W m * F (moranMutate g m))
  have hright :
      (∑ l : Fin N, ∑ r : Fin N, (N : ℝ)⁻¹ * (N : ℝ)⁻¹ * c * F ((ω l).1, (ω r).2)) =
        ∑ i : Fin KA, ∑ j : Fin KB, c * ((∑ l, x (i, l)) * ∑ k, x (k, j)) * F (i, j) := by
    calc
      _ = c * ∑ l : Fin N, (N : ℝ)⁻¹ * ∑ r : Fin N, (N : ℝ)⁻¹ * F ((ω l).1, (ω r).2) := by
        simp only [Finset.mul_sum]
        apply sum_congr rfl
        intro l _
        apply sum_congr rfl
        intro r _
        ring
      _ = _ := by
        rw [← sum_marginal_product_empirical]
        simp only [x, Finset.mul_sum, ← mul_assoc]
  rw [hleft, hright]
  simp only [hMut, Fintype.sum_prod_type, hRate, x]
  simp only [mul_add, add_mul, sum_add_distrib]
  congr 1
  congr 1
  · congr 1
    · apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      ring
    · rw [sum_comm]
      conv_rhs => rw [sum_comm]
      apply sum_congr rfl
      intro j _
      simp only [mul_sum, sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro k _
      ring
  · apply sum_congr rfl
    intro i _
    simp only [mul_sum, sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro l _
    ring

theorem moranChain_expect_recombiningUpdate {θA θB ρ : ℝ}
    (hθA : 0 ≤ θA) (hθB : 0 ≤ θB) (hρ : 0 ≤ ρ)
    {πA : Fin KA → ℝ} {πB : Fin KB → ℝ} (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1) (i₀ : Fin KA) (n : ℕ)
    (F : MoranPopulation (n + moranOffset θA θB ρ 0) KA KB → ℝ)
    (ω : MoranPopulation (n + moranOffset θA θB ρ 0) KA KB) :
    let N := n + moranOffset θA θB ρ 0
    (moranChain hθA hθB hρ hπA0 hπB0 hπA hπB i₀ 0 n).expect F ω =
      ∑ e, moranRecombiningWeight N θA θB ρ πA πB e * F (moranRecombiningUpdate ω e) := by
  intro N
  rw [moranChain_expect]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, moranRecombiningWeight,
    moranRecombiningUpdate, ← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  let T (g : Fin KA × Fin KB) : ℝ := F (Function.update ω k g)
  calc
    _ = ((N : ℝ)⁻¹) * ∑ g, moranRate θA θB ρ πA πB i₀ 0 N (moranFreq N ω) g * T g := by
      simp only [Finset.mul_sum, ← mul_assoc, N, T, Fintype.sum_prod_type]
    _ = _ := by
      rw [sum_moranRate_recombining_neutral]
      simp only [mul_add, Finset.mul_sum, ← mul_assoc, T, moranSharedUpdate, sum_add_distrib]

end Rhone.Diffusion
