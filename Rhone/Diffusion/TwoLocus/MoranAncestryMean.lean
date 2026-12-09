/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.TwoLocus.MoranSelectedAncestry
public import Rhone.MarkovChain.QuadraticDriftMean

/-! # Uniform positive-time expected ancestry size for selected Moran mutation -/

@[expose] public section

namespace Rhone.Diffusion

open Finset MarkovChain

variable {N KA KB : ℕ} {θA θB ρ : ℝ} (σ : ℝ)
variable (hN : 0 < N) (hA : 0 ≤ θA) (hB : 0 ≤ θB) (hρ : 0 ≤ ρ)
variable (hNθ : θA + θB + ρ + |σ| ≤ (N : ℝ))
variable {πA : Fin KA → ℝ} {πB : Fin KB → ℝ}
variable (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
variable (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1) (i₀ : Fin KA)

theorem moranSelectedTraceChain_ancestry_mean_le
    (hNlarge : 2 * (θA + θB + ρ + |σ|) ≤ (N : ℝ)) {m : ℕ} (hm : 0 < m)
    (a : MoranAncestryTrace N KA KB) :
    (moranSelectedTraceChain hN σ hA hB hρ hNθ hπA0 hπB0 hπA hπB i₀).expectN m
      (fun b => (moranAncestrySize b : ℝ)) a ≤
        24 * |σ| + 2 + 8 * (N : ℝ)^2 / (m : ℝ) := by
  classical
  let T := moranSelectedTraceChain hN σ hA hB hρ hNθ hπA0 hπB0 hπA hπB i₀
  let f (b : MoranAncestryTrace N KA KB) : ℝ := moranAncestrySize b
  let B : ℝ := 1 / (8 * (N : ℝ)^2)
  let M : ℝ := 24 * |σ| + 2
  let L : ℝ := 2 * N
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hb : 0 < B := by unfold B; positivity
  have hM : 0 ≤ M := by unfold M; positivity
  have hL : B * L ≤ 1 := by
    dsimp only [B, L]
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity), one_mul]
    nlinarith [mul_nonneg hN0.le (sub_nonneg.mpr hN1)]
  have hf (b : MoranAncestryTrace N KA KB) : f b ∈ Set.Icc 0 L := by
    have hcard (s : Finset (Fin N)) : s.card ≤ N := by
      simpa only [Fintype.card_fin] using s.card_le_univ
    refine ⟨Nat.cast_nonneg _, ?_⟩
    have hh : moranAncestrySize b ≤ 2 * N := by
      unfold moranAncestrySize
      have h₁ := hcard b.activeA
      have h₂ := hcard b.activeB
      omega
    change (moranAncestrySize b : ℝ) ≤ 2 * (N : ℝ)
    exact_mod_cast hh
  have hmass (b : MoranAncestryTrace N KA KB) :
      T.expect f b - f b ≤ 3 * T.expect (fun c => if moranAncestrySize b < moranAncestrySize c
        then 1 else 0) b - T.expect (fun c => if moranAncestrySize c < moranAncestrySize b
        then 1 else 0) b := by
    let w := moranSelectedLabelWeight N θA θB ρ σ πA πB
    have hnorm : ∑ e, w e = 1 := sum_moranSelectedLabelWeight hN θA θB ρ σ hπA hπB
    have hs (G : MoranAncestryTrace N KA KB → ℝ) :
        T.expect G b = ∑ e, w e * G (moranSelectedLabelTrace i₀ σ b e) :=
      FinChain.expect_ofWeightedUpdate _ _ _ _ _ _
    simp only [hs, mul_sum]
    nth_rw 1 [← one_mul (f b), ← hnorm, sum_mul]
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    apply sum_le_sum
    intro e _
    rw [← mul_left_comm (w e) 3, ← mul_sub, ← mul_sub]
    apply mul_le_mul_of_nonneg_left _ (moranSelectedLabelWeight_nonneg hN hA hB hρ hNθ hπA0 hπB0 e)
    let c := moranSelectedLabelTrace i₀ σ b e
    change f c - f b ≤
      3 * (if moranAncestrySize b < moranAncestrySize c then 1 else 0) -
        (if moranAncestrySize c < moranAncestrySize b then 1 else 0)
    rcases lt_trichotomy (moranAncestrySize c) (moranAncestrySize b) with ht | ht | ht
    · have hu : f c + 1 ≤ f b := by
        change ((moranAncestrySize c : ℕ) : ℝ) + 1 ≤ (moranAncestrySize b : ℝ)
        exact_mod_cast Nat.succ_le_iff.mpr ht
      simp only [ite_eq_right (not_lt_of_ge ht.le), ite_eq_left ht, mul_zero]
      linarith
    · simp [f, ht]
    · have hu : f c ≤ f b + 3 := by
        change (moranAncestrySize c : ℝ) ≤ (moranAncestrySize b : ℝ) + 3
        exact_mod_cast moranAncestrySize_selectedLabelTrace_le i₀ σ b e
      simp only [ite_eq_left ht, ite_eq_right (not_lt_of_ge ht.le), mul_one, sub_zero]
      linarith
  have hstep (b : MoranAncestryTrace N KA KB) :
      T.expect f b ≤ f b + (B * M) * f b - B * (f b)^2 := by
    have hup := moranSelectedTraceChain_birth_probability_le hN σ hA hB hρ hNθ
      hπA0 hπB0 hπA hπB i₀ b
    have hdown := moranSelectedTraceChain_death_probability_ge hN σ hA hB hρ hNθ
      hπA0 hπB0 hπA hπB i₀ hNlarge b
    have hD : (f b)^2 / 8 - f b / 4 ≤ ancestryDeathBound (min θA θB) (moranAncestrySize b) := by
      unfold ancestryDeathBound
      have hf0 : 0 ≤ f b := (hf b).1
      change _ ≤ min θA θB * f b + max 0 ((f b)^2 / 2 - f b) / 4
      linarith [le_max_right 0 ((f b)^2 / 2 - f b),
        mul_nonneg (le_min hA hB) hf0]
    have hdown' := (mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ ((N : ℝ)^2)⁻¹)).trans hdown
    change T.expect (fun c => if moranAncestrySize b < moranAncestrySize c then 1 else 0) b ≤
      ((N : ℝ)^2)⁻¹ * (|σ| * f b) at hup
    have hbound := hmass b
    change _ ≤ T.expect
      (fun c => if moranAncestrySize c < moranAncestrySize b then 1 else 0) b at hdown'
    have hEq : (B * M) * f b - B * (f b)^2 =
        3 * (((N : ℝ)^2)⁻¹ * (|σ| * f b)) -
          ((N : ℝ)^2)⁻¹ * ((f b)^2 / 8 - f b / 4) := by
      dsimp only [B, M]
      field_simp
      ring
    rw [add_sub_assoc, hEq]
    linarith only [hbound, hup, hdown']
  have h := T.expectN_le_of_quadratic_drift f hb hM hL hf hstep hm a
  change T.expectN m f a ≤ _
  refine h.trans_eq ?_
  dsimp only [M, B]
  field_simp

theorem moranSelectedTraceChain_ancestry_mean_at_time_le
    (hNlarge : 2 * (θA + θB + ρ + |σ|) ≤ (N : ℝ)) {t : ℝ} (ht : 0 < t)
    (a : MoranAncestryTrace N KA KB) :
    (moranSelectedTraceChain hN σ hA hB hρ hNθ hπA0 hπB0 hπA hπB i₀).expectN
      ⌈(N : ℝ)^2 * t⌉₊ (fun b => (moranAncestrySize b : ℝ)) a ≤ 24 * |σ| + 2 + 8 / t := by
  let m := ⌈(N : ℝ)^2 * t⌉₊
  have hm : (N : ℝ)^2 * t ≤ m := Nat.le_ceil _
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hm0 : (0 : ℝ) < m := (by positivity : 0 < (N : ℝ)^2 * t).trans_le hm
  have h := moranSelectedTraceChain_ancestry_mean_le σ hN hA hB hρ hNθ
    hπA0 hπB0 hπA hπB i₀ hNlarge (Nat.cast_pos.mp hm0) a
  apply h.trans
  apply add_le_add_right
  apply (div_le_div_iff₀ hm0 ht).2
  nlinarith only [hm]

end Rhone.Diffusion
