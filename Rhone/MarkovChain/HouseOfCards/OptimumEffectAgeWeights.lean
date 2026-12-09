/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Older injected cohorts dominate below the optimum threshold -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain

open Finset

def optimumEffectAgeWeight (c r : ℝ) (t k : ℕ) : ℝ := c ^ (t-1-k) * r ^ k

theorem optimumEffectAgeWeight_nonneg {c r : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r) (t k : ℕ) :
    0 ≤ optimumEffectAgeWeight c r t k := mul_nonneg (pow_nonneg hc _) (pow_nonneg hr _)

theorem optimumEffectAgeWeight_mono {c r : ℝ} (hc : 0 ≤ c) (hcr : c ≤ r) (t : ℕ) :
    MonotoneOn (optimumEffectAgeWeight c r t) (range t : Set ℕ) := by
  intro i hi j hj hij
  have hjt := mem_range.mp hj
  have hec : t-1-i = (t-1-j)+(j-i) := by omega
  have her : j = i+(j-i) := by omega
  have hr := hc.trans hcr
  unfold optimumEffectAgeWeight
  conv_lhs => rw [hec, pow_add]
  conv_rhs => rw [her, pow_add]
  rw [← her]
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc hcr (j-i))
    (mul_nonneg (pow_nonneg hc (t-1-j)) (pow_nonneg hr i))
  convert h using 1 <;> ring

theorem optimumEffect_optimum_mass_le {c r : ℝ} (hc : 0 ≤ c) (hcr : c ≤ r)
    (t : ℕ) (ht : 0 < t) :
    c ^ t ≤ (c / (t : ℝ)) * ∑ k ∈ range t, optimumEffectAgeWeight c r t k := by
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  have hsum : (t : ℝ) * c ^ (t-1) ≤ ∑ k ∈ range t, optimumEffectAgeWeight c r t k := by
    calc
      _ = ∑ _k ∈ range t, c ^ (t-1) := by simp [nsmul_eq_mul]
      _ ≤ _ := by
        apply sum_le_sum
        intro k hk
        have hh := mem_range.mp hk
        rw [show t-1 = (t-1-k)+k by omega, pow_add]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc hcr k) (pow_nonneg hc _)
  calc
    _ = c * c ^ (t-1) := by rw [← pow_succ', show t-1+1 = t by omega]
    _ = (c / (t : ℝ)) * ((t : ℝ) * c ^ (t-1)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (div_nonneg hc ht'.le)

theorem optimumEffect_weighted_decay_le {c r γ : ℝ} (hc : 0 ≤ c) (hcr : c ≤ r)
    (hγ : 0 ≤ γ) (hγ₁ : γ < 1) (t : ℕ) (ht : 0 < t) :
    (∑ k ∈ range t, optimumEffectAgeWeight c r t k * γ ^ k) ≤
      (∑ k ∈ range t, optimumEffectAgeWeight c r t k) / ((t : ℝ) * (1 - γ)) := by
  let f := optimumEffectAgeWeight c r t
  have hg : AntitoneOn (fun k : ℕ => γ ^ k) (range t : Set ℕ) := by
    intro i _ j _ hij
    exact pow_le_pow_of_le_one hγ hγ₁.le hij
  have hh := ((optimumEffectAgeWeight_mono hc hcr t).antivaryOn hg).card_mul_sum_le_sum_mul_sum
  rw [card_range] at hh
  change (t : ℝ) * (∑ k ∈ range t, f k * γ ^ k) ≤
    (∑ k ∈ range t, f k) * ∑ k ∈ range t, γ ^ k at hh
  have hgeom : (∑ k ∈ range t, γ ^ k) * (1 - γ) ≤ 1 := by
    have h := geom_sum_mul_neg γ t
    linarith [pow_nonneg hγ t]
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  apply (le_div_iff₀ (mul_pos ht' (sub_pos.mpr hγ₁))).2
  calc
    _ = ((t : ℝ) * (∑ k ∈ range t, f k * γ ^ k)) * (1-γ) := by ring
    _ ≤ ((∑ k ∈ range t, f k) * ∑ k ∈ range t, γ ^ k) * (1-γ) :=
      mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hγ₁.le)
    _ = (∑ k ∈ range t, f k) * ((∑ k ∈ range t, γ ^ k) * (1-γ)) := by ring
    _ ≤ _ := mul_le_of_le_one_right
      (sum_nonneg fun k _ => optimumEffectAgeWeight_nonneg hc (hc.trans hcr) _ k) hgeom

end Rhone.MarkovChain
