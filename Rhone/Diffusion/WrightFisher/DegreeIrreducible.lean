/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.DegreeInvariant
public import Rhone.Diffusion.WrightFisher.Duality.UnboundedDualGenerator

/-! # Positivity and irreducibility on positive degree states -/

@[expose] public section

namespace Rhone.Diffusion

open Set Filter Topology

variable (b : ℝ) (hb : 0 < b)

local notation "P" => wfUnboundedTransition b 0 hb.le le_rfl

theorem wfUnboundedTransition_mul_le (x y z : ℕ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    P s x y * P t y z ≤ P (s + t) x z := by
  rw [wfUnboundedTransition_add b 0 hb.le le_rfl x z hs ht]
  let v (i : ℕ) := if i = z then (1 : ℝ) else 0
  have hv (i : ℕ) : |v i| ≤ 1 := by unfold v; split <;> norm_num
  have hSum := hasSum_wfUnboundedTransition_mul b 0 hb.le le_rfl
    (fun i => P t i z) zero_le_one
    (fun i => abs_wfUnboundedExpectation_le b 0 hb.le le_rfl v zero_le_one hv i ht) x hs
  exact hSum.summable.le_tsum y fun i _ => mul_nonneg
    (wfUnboundedTransition_nonneg b 0 hb.le le_rfl hs x i)
    (wfUnboundedTransition_nonneg b 0 hb.le le_rfl ht i z)

private theorem wfUnboundedTransition_right_deriv (x y : ℕ) :
    HasDerivWithinAt (fun t => P t x y)
      (wfMomentRate x * ((if x - 1 = y then 1 else 0) - (if x = y then 1 else 0)) +
        b * (x : ℝ) * ((if x + 1 = y then 1 else 0) - (if x = y then 1 else 0)))
      (Ici 0) 0 := by
  simpa only [wfUnboundedTransition, Nat.cast_zero, mul_zero, zero_div, add_zero] using
    hasDerivWithinAt_wfUnboundedExpectation_zero b 0 hb.le le_rfl
      (fun i => if i = y then 1 else 0) zero_le_one (fun i => by split <;> norm_num) x

theorem wfUnboundedTransition_diagonal_pos (x : ℕ) {t : ℝ} (ht : 0 < t) :
    0 < P t x x := by
  have hC := (wfUnboundedTransition_right_deriv b hb x x).continuousWithinAt
  have h0 : P 0 x x = 1 := by rw [wfUnboundedTransition_zero]; simp
  have hNear : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < P s x x := by
    have hLe : 𝓝[>] (0 : ℝ) ≤ 𝓝[Ici 0] (0 : ℝ) := nhdsWithin_mono _ Ioi_subset_Ici_self
    exact (hC.tendsto.mono_left hLe).eventually (Ioi_mem_nhds (by rw [h0]; norm_num))
  obtain ⟨δ, hδ, hSmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hNear
  obtain ⟨k, hk⟩ := exists_nat_gt (t / δ)
  have hk' : 0 < (k : ℝ) := (div_pos ht hδ).trans hk
  let s : ℝ := t / k
  have hs : 0 < s := div_pos ht hk'
  have hsδ : s < δ := by
    apply (div_lt_iff₀ hk').mpr
    have hh := (div_lt_iff₀ hδ).mp hk
    simpa only [mul_comm (k : ℝ) δ] using hh
  have hP : 0 < P s x x := hSmall ⟨hs, hsδ⟩
  have hPow : ∀ m : ℕ, 0 < P ((m : ℝ) * s) x x := by
    intro m
    induction m with
    | zero => simp [h0]
    | succ m ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      exact (mul_pos ih hP).trans_le
        (wfUnboundedTransition_mul_le b hb x x x (by positivity) hs.le)
  have hks : (k : ℝ) * s = t := by dsimp only [s]; field_simp
  rw [← hks]
  exact hPow k

theorem wfUnboundedTransition_birth_pos (x : ℕ) (hx : 0 < x) {t : ℝ} (ht : 0 < t) :
    0 < P t x (x + 1) := by
  have hEq : x ≠ x + 1 := by omega
  have hEq' : x - 1 ≠ x + 1 := by omega
  have hD := wfUnboundedTransition_right_deriv b hb x (x + 1)
  simp only [hEq, hEq', ite_false, ite_true, sub_self, mul_zero, zero_add, sub_zero,
    mul_one] at hD
  have hSlope := hasDerivWithinAt_iff_tendsto_slope.mp hD
  rw [Ici_sdiff_left] at hSlope
  have h0 : P 0 x (x + 1) = 0 := by rw [wfUnboundedTransition_zero, ite_eq_right hEq]
  have hNear : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < P s x (x + 1) := by
    filter_upwards [self_mem_nhdsWithin,
      hSlope.eventually (Ioi_mem_nhds (mul_pos hb (Nat.cast_pos.mpr hx)))] with s hs h
    have hs' : 0 < s := hs
    change 0 < slope (fun t => P t x (x + 1)) 0 s at h
    rw [slope_def_field, sub_zero, h0, sub_zero] at h
    exact ((div_pos_iff.mp h).resolve_right (fun h => not_lt_of_ge hs'.le h.2)).1
  obtain ⟨δ, hδ, hSmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hNear
  let s := min (t / 2) (δ / 2)
  have hs : 0 < s := lt_min (half_pos ht) (half_pos hδ)
  have hsδ : s < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
  have hst : s < t := (min_le_left _ _).trans_lt (half_lt_self ht)
  have hP : 0 < P s x (x + 1) := hSmall ⟨hs, hsδ⟩
  have hR := wfUnboundedTransition_diagonal_pos b hb (x + 1) (sub_pos.mpr hst)
  have h := wfUnboundedTransition_mul_le b hb x (x + 1) (x + 1) hs.le
    (sub_nonneg.mpr hst.le)
  rw [add_sub_cancel] at h
  exact (mul_pos hP hR).trans_le h

theorem wfUnboundedTransition_noMutation_pos (x y : ℕ) (hx : 0 < x) (hy : 0 < y)
    {t : ℝ} (ht : 0 < t) : 0 < P t x y := by
  have hUp (k : ℕ) (z : ℕ) (hz : 0 < z) (t : ℝ) (ht : 0 < t) :
      0 < P t z (z + k) := by
    induction k generalizing t with
    | zero => simpa only [Nat.add_zero] using wfUnboundedTransition_diagonal_pos b hb z ht
    | succ k ih =>
      have hL := ih (t / 2) (half_pos ht)
      have hR := wfUnboundedTransition_birth_pos b hb (z + k) (by omega) (half_pos ht)
      have h := wfUnboundedTransition_mul_le b hb z (z + k) (z + (k + 1))
        (half_pos ht).le (half_pos ht).le
      rw [add_halves] at h
      exact (mul_pos hL hR).trans_le h
  by_cases h : x ≤ y
  · have h' := hUp (y - x) x hx t ht
    rwa [Nat.add_sub_of_le h] at h'
  · have h' := hUp (x - y) y hy t ht
    rw [Nat.add_sub_of_le (le_of_not_ge h)] at h'
    have hB := wfUnboundedTransition_noMutation_detailedBalance b hb x y ht.le
    have hP : 0 < wfDegreeInvariantMass b x * P t x y :=
      hB.symm ▸ mul_pos (wfDegreeInvariantMass_pos b hb hy) h'
    exact pos_of_mul_pos_right hP (wfDegreeInvariantMass_pos b hb hx).le

end Rhone.Diffusion
