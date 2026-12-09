/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.HouseOfCards.OptimumTail

/-! # Geometric near-optimal tails and stationary atom scales -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain.HouseOfCards

open Finset Filter
open scoped Topology

def geometricEffectNormalizer (θ : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ range (n + 1), θ ^ j

def geometricRedraw (θ : ℝ) (n : ℕ) (j : Fin (n + 1)) : ℝ :=
  θ ^ j.val / geometricEffectNormalizer θ n

def geometricEffect (b : ℝ) (n : ℕ) (j : Fin (n + 1)) : ℝ :=
  b ^ j.val

theorem geometricEffectNormalizer_pos (θ : ℝ) (hθ : 0 ≤ θ) (n : ℕ) :
    0 < geometricEffectNormalizer θ n := by
  unfold geometricEffectNormalizer
  apply sum_pos' (fun j _ => pow_nonneg hθ j)
  exact ⟨0, mem_range.mpr (Nat.succ_pos n), by simp⟩

theorem geometricRedraw_nonneg (θ : ℝ) (hθ : 0 ≤ θ) (n : ℕ) (j : Fin (n + 1)) :
    0 ≤ geometricRedraw θ n j :=
  div_nonneg (pow_nonneg hθ _) (geometricEffectNormalizer_pos θ hθ n).le

theorem geometricRedraw_sum (θ : ℝ) (hθ : 0 ≤ θ) (n : ℕ) :
    ∑ j, geometricRedraw θ n j = 1 := by
  unfold geometricRedraw
  rw [← sum_div, Fin.sum_univ_eq_sum_range]
  exact div_self (geometricEffectNormalizer_pos θ hθ n).ne'

theorem geometricEffect_ne_zero (b : ℝ) (hb : b ≠ 0) (n : ℕ) (j : Fin (n + 1)) :
    geometricEffect b n j ≠ 0 :=
  pow_ne_zero _ hb

theorem inverseEffectSecondMoment_geometric (θ b : ℝ) (n : ℕ) :
    inverseEffectSecondMoment (geometricRedraw θ n) (geometricEffect b n) =
      geometricEffectNormalizer (θ / b ^ 2) n / geometricEffectNormalizer θ n := by
  unfold inverseEffectSecondMoment geometricRedraw geometricEffect
  calc
    _ = ∑ j : Fin (n + 1), (θ / b ^ 2) ^ j.val / geometricEffectNormalizer θ n := by
      apply sum_congr rfl
      intro j _
      rw [div_pow, ← pow_mul, ← pow_mul, Nat.mul_comm (j : ℕ) 2, div_right_comm]
    _ = _ := by rw [← sum_div, Fin.sum_univ_eq_sum_range]; rfl

private theorem tendsto_geometricEffectNormalizer (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    Tendsto (geometricEffectNormalizer r) atTop (𝓝 ((1 - r)⁻¹)) :=
  (hasSum_geometric_of_lt_one hr₀ hr₁).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

private theorem geometricEffectNormalizer_one (n : ℕ) :
    geometricEffectNormalizer 1 n = (n + 1 : ℝ) := by
  simp [geometricEffectNormalizer]

private theorem tendsto_geometricEffectNormalizer_div_pow {q : ℝ} (hq : 1 < q) :
    Tendsto (fun n => geometricEffectNormalizer q n / q ^ (n + 1)) atTop
      (𝓝 ((q - 1)⁻¹)) := by
  have hq₀ : 0 < q := lt_trans zero_lt_one hq
  have hq₁ : q ≠ 1 := ne_of_gt hq
  have hqin := tendsto_pow_atTop_nhds_zero_of_lt_one
    (inv_nonneg.mpr hq₀.le) ((inv_lt_one₀ hq₀).mpr hq)
  have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub
    (hqin.comp (tendsto_add_atTop_nat 1))).div_const (q - 1)
  simp only [sub_zero, one_div] at h
  apply h.congr
  intro n
  change (1 - q⁻¹ ^ (n + 1)) / (q - 1) = _
  rw [geometricEffectNormalizer, geom_sum_eq hq₁, inv_pow]
  field_simp [hq₀.ne', sub_ne_zero.mpr hq₁]

theorem tendsto_inverseEffectSecondMoment_geometric_subcritical
    (θ b : ℝ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1) (hb : 0 < b) (h : θ < b ^ 2) :
    Tendsto (fun n => inverseEffectSecondMoment (geometricRedraw θ n) (geometricEffect b n))
      atTop (𝓝 ((1 - θ) / (1 - θ / b ^ 2))) := by
  have hq : θ / b ^ 2 < 1 := (div_lt_one (sq_pos_of_pos hb)).mpr h
  have ht := (tendsto_geometricEffectNormalizer (θ / b ^ 2)
    (div_nonneg hθ₀ (sq_nonneg b)) hq).div
    (tendsto_geometricEffectNormalizer θ hθ₀ hθ₁)
    (inv_ne_zero (ne_of_gt (sub_pos.mpr hθ₁)))
  simp only [div_inv_eq_mul, inv_mul_eq_div] at ht
  apply ht.congr
  intro n
  rw [inverseEffectSecondMoment_geometric]
  rfl

theorem tendsto_inverseEffectSecondMoment_geometric_critical
    (b : ℝ) (hb₀ : 0 < b) (hb₁ : b < 1) :
    Tendsto (fun n => inverseEffectSecondMoment (geometricRedraw (b ^ 2) n) (geometricEffect b n) /
      (n + 1 : ℝ)) atTop (𝓝 (1 - b ^ 2)) := by
  have hb : b ^ 2 < 1 := by nlinarith
  have ht := (tendsto_geometricEffectNormalizer (b ^ 2) (sq_nonneg b) hb).inv₀
    (inv_ne_zero (ne_of_gt (sub_pos.mpr hb)))
  rw [inv_inv] at ht
  apply ht.congr
  intro n
  rw [inverseEffectSecondMoment_geometric, div_self (sq_pos_of_pos hb₀).ne',
    geometricEffectNormalizer_one]
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  field_simp [hn, (geometricEffectNormalizer_pos (b ^ 2) (sq_nonneg b) n).ne']

theorem tendsto_inverseEffectSecondMoment_geometric_supercritical
    (θ b : ℝ) (hθ₁ : θ < 1) (hb : 0 < b) (h : b ^ 2 < θ) :
    Tendsto (fun n => inverseEffectSecondMoment (geometricRedraw θ n) (geometricEffect b n) /
      (θ / b ^ 2) ^ (n + 1)) atTop (𝓝 ((1 - θ) / (θ / b ^ 2 - 1))) := by
  have hθ₀ : 0 ≤ θ := (sq_nonneg b).trans h.le
  have hq : 1 < θ / b ^ 2 := (one_lt_div (sq_pos_of_pos hb)).mpr h
  have ht := (tendsto_geometricEffectNormalizer_div_pow hq).div
    (tendsto_geometricEffectNormalizer θ hθ₀ hθ₁)
    (inv_ne_zero (ne_of_gt (sub_pos.mpr hθ₁)))
  simp only [div_inv_eq_mul, inv_mul_eq_div] at ht
  apply ht.congr
  intro n
  rw [inverseEffectSecondMoment_geometric, div_right_comm]
  rfl

theorem tendsto_optimumMass_geometric_subcritical (θ b S : ℝ)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1) (hb : 0 < b) (h : θ < b ^ 2) (hS : 0 < S)
    (u : ℕ → ℝ) (hu : ∀ n, 0 ≤ u n) (hulim : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun n => optimumMass (geometricRedraw θ n) (geometricEffect b n) S (u n))
      atTop (𝓝 1) := by
  have hscaled := hulim.mul
    (tendsto_inverseEffectSecondMoment_geometric_subcritical θ b hθ₀ hθ₁ hb h)
  simp only [zero_mul] at hscaled
  have ht := tendsto_optimumMass_of_scaled_inverseEffectSecondMoment
    (geometricRedraw θ) (geometricEffect b) S hS u (geometricRedraw_nonneg θ hθ₀)
    (geometricRedraw_sum θ hθ₀) (geometricEffect_ne_zero b hb.ne') hu hulim hscaled
  simpa only [mul_zero, sub_zero] using ht

theorem tendsto_optimumMass_geometric_critical (b S : ℝ)
    (hb₀ : 0 < b) (hb₁ : b < 1) (hS : 0 < S)
    (u : ℕ → ℝ) (hu : ∀ n, 0 ≤ u n) (hulim : Tendsto u atTop (𝓝 0))
    {ℓ : ℝ} (hℓ : Tendsto (fun n => u n * (n + 1 : ℝ)) atTop (𝓝 ℓ)) :
    Tendsto (fun n => optimumMass (geometricRedraw (b ^ 2) n) (geometricEffect b n) S (u n))
      atTop (𝓝 (1 - 2 * S * (ℓ * (1 - b ^ 2)))) := by
  have haux := hℓ.mul (tendsto_inverseEffectSecondMoment_geometric_critical b hb₀ hb₁)
  have hscaled : Tendsto (fun n => u n *
      inverseEffectSecondMoment (geometricRedraw (b ^ 2) n) (geometricEffect b n))
      atTop (𝓝 (ℓ * (1 - b ^ 2))) := haux.congr fun n => by
    field_simp
  exact tendsto_optimumMass_of_scaled_inverseEffectSecondMoment
    (geometricRedraw (b ^ 2)) (geometricEffect b) S hS u
    (geometricRedraw_nonneg (b ^ 2) (sq_nonneg b)) (geometricRedraw_sum (b ^ 2) (sq_nonneg b))
    (geometricEffect_ne_zero b hb₀.ne') hu hulim hscaled

theorem tendsto_optimumMass_geometric_supercritical (θ b S : ℝ)
    (hθ₁ : θ < 1) (hb : 0 < b) (h : b ^ 2 < θ) (hS : 0 < S)
    (u : ℕ → ℝ) (hu : ∀ n, 0 ≤ u n) (hulim : Tendsto u atTop (𝓝 0))
    {ℓ : ℝ} (hℓ : Tendsto (fun n => u n * (θ / b ^ 2) ^ (n + 1)) atTop (𝓝 ℓ)) :
    Tendsto (fun n => optimumMass (geometricRedraw θ n) (geometricEffect b n) S (u n))
      atTop (𝓝 (1 - 2 * S * (ℓ * ((1 - θ) / (θ / b ^ 2 - 1))))) := by
  have hθ₀ : 0 ≤ θ := (sq_nonneg b).trans h.le
  have hq : 0 < θ / b ^ 2 := div_pos ((sq_nonneg b).trans_lt h) (sq_pos_of_pos hb)
  have haux := hℓ.mul (tendsto_inverseEffectSecondMoment_geometric_supercritical θ b hθ₁ hb h)
  have hscaled : Tendsto (fun n => u n *
      inverseEffectSecondMoment (geometricRedraw θ n) (geometricEffect b n))
      atTop (𝓝 (ℓ * ((1 - θ) / (θ / b ^ 2 - 1)))) := haux.congr fun n => by
    field_simp [hq.ne']
  exact tendsto_optimumMass_of_scaled_inverseEffectSecondMoment
    (geometricRedraw θ) (geometricEffect b) S hS u (geometricRedraw_nonneg θ hθ₀)
    (geometricRedraw_sum θ hθ₀) (geometricEffect_ne_zero b hb.ne') hu hulim hscaled

end Rhone.MarkovChain.HouseOfCards
