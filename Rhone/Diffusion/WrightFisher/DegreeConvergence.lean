/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.DegreeEnergy

/-! # Convergence to the positive degree equilibrium -/

@[expose] public section

namespace Rhone.Diffusion

open Filter Topology
open scoped NNReal

variable (b : ℝ) (hb : 0 < b)

local notation "p" => wfDegreeInvariantMass b
local notation "P" => wfUnboundedTransition b 0 hb.le le_rfl

theorem tendsto_wfUnboundedTransition_noMutation (y x : ℕ) (hy : 0 < y) :
    Tendsto (fun t : ℝ≥0 => P t y x) atTop (𝓝 (p x)) := by
  let E (t : ℝ≥0) := ∑' k, p k * (P t k x)^2
  have hD (t s : ℝ≥0) (i j : ℕ) :
      p i * P s i j * (P t j x - P (t + s : ℝ≥0) i x)^2 ≤ E t - E (t + s) := by
    have h := wfDegree_square_dissipation b hb (fun k => P t k x)
      (fun k => wfUnboundedTransition_nonneg b 0 hb.le le_rfl t.property k x)
      (fun k => wfUnboundedTransition_le_one b hb k x t.property) s.property i j
    have hCK (k : ℕ) : (∑' l, P s k l * P t l x) = P (t + s : ℝ≥0) k x := by
      calc
        _ = P ((s : ℝ) + t) k x :=
          (wfUnboundedTransition_add b 0 hb.le le_rfl k x s.property t.property).symm
        _ = _ := by rw [NNReal.coe_add, add_comm (s : ℝ) t]
    change p i * P s i j * (P t j x - (∑' l, P s i l * P t l x))^2 ≤
      E t - ∑' k, p k * (∑' l, P s k l * P t l x)^2 at h
    simpa only [hCK] using h
  have hE₀ (t : ℝ≥0) : 0 ≤ E t :=
    tsum_nonneg fun k => mul_nonneg (wfDegreeInvariantMass_nonneg b hb k) (sq_nonneg _)
  have hAnti : Antitone E := by
    intro t u htu
    have hS := hD t (u - t) 1 1
    rw [add_tsub_cancel_of_le htu] at hS
    exact sub_nonneg.mp ((mul_nonneg
      (mul_nonneg (wfDegreeInvariantMass_nonneg b hb 1)
        (wfUnboundedTransition_nonneg b 0 hb.le le_rfl (u - t).property 1 1))
      (sq_nonneg _)).trans hS)
  have hE := tendsto_atTop_ciInf hAnti ⟨0, by rintro _ ⟨t, rfl⟩; exact hE₀ t⟩
  have hShift : Tendsto (fun t : ℝ≥0 => t + 1) atTop atTop :=
    tendsto_atTop_mono (fun t => le_self_add) tendsto_id
  have hΔ : Tendsto (fun t : ℝ≥0 => E t - E (t + 1)) atTop (𝓝 0) := by
    simpa only [sub_self, Function.comp_def] using hE.sub (hE.comp hShift)
  let G (t : ℝ≥0) := P (t + 1 : ℝ≥0) 1 x
  have hDiff (j : ℕ) (hj : 0 < j) :
      Tendsto (fun t : ℝ≥0 => P t j x - G t) atTop (𝓝 0) := by
    let c := p 1 * P 1 1 j
    have hc : 0 < c := mul_pos (wfDegreeInvariantMass_pos b hb Nat.one_pos)
      (wfUnboundedTransition_noMutation_pos b hb 1 j Nat.one_pos hj zero_lt_one)
    have hSq : Tendsto (fun t : ℝ≥0 => (P t j x - G t)^2) atTop (𝓝 0) := by
      refine squeeze_zero (g := fun t => (E t - E (t + 1)) / c)
        (fun _ => sq_nonneg _) (fun t => ?_) ?_
      · apply (le_div_iff₀ hc).mpr
        rw [mul_comm]
        simpa only [NNReal.coe_one] using hD t 1 1 j
      · simpa only [zero_div] using hΔ.div_const c
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have h : Tendsto (fun t : ℝ≥0 => Real.sqrt ((P t j x - G t)^2)) atTop
        (𝓝 (Real.sqrt 0)) := (Real.continuous_sqrt.tendsto 0).comp hSq
    simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_zero, Real.norm_eq_abs] using h
  have hSum : Tendsto (fun t : ℝ≥0 => ∑' j, p j * (P t j x - G t)) atTop (𝓝 0) := by
    have h := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
      (f := fun (t : ℝ≥0) j => p j * (P t j x - G t))
      (g := fun _ => 0) (hasSum_wfDegreeInvariantMass b hb).summable (fun j => ?_) ?_
    · simpa only [tsum_zero] using h
    · by_cases hj : j = 0
      · subst j
        simp only [wfDegreeInvariantMass_zero, zero_mul]
        exact tendsto_const_nhds
      · simpa only [mul_zero] using (hDiff j (Nat.pos_of_ne_zero hj)).const_mul (p j)
    · apply Eventually.of_forall
      intro t j
      have ha : 0 ≤ P t j x := wfUnboundedTransition_nonneg b 0 hb.le le_rfl t.property j x
      have hb' : P t j x ≤ 1 := wfUnboundedTransition_le_one b hb j x t.property
      have hG₀ : 0 ≤ G t := wfUnboundedTransition_nonneg b 0 hb.le le_rfl
        (t + 1).property 1 x
      have hG₁ : G t ≤ 1 := wfUnboundedTransition_le_one b hb 1 x (t + 1).property
      have hj : |P t j x - G t| ≤ 1 := abs_le.mpr ⟨
        by simpa only [zero_sub] using sub_le_sub ha hG₁,
        by simpa only [sub_zero] using sub_le_sub hb' hG₀⟩
      have hp := wfDegreeInvariantMass_nonneg b hb j
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hj hp
  have hEq (t : ℝ≥0) : (∑' j, p j * (P t j x - G t)) = p x - G t := by
    have h := (hasSum_wfDegreeInvariantMass_transition b hb x t.property).sub
      ((hasSum_wfDegreeInvariantMass b hb).mul_right (G t))
    rw [one_mul] at h
    exact (h.congr_fun fun j => mul_sub (p j) (P t j x) (G t)).tsum_eq
  simp_rw [hEq] at hSum
  have hG : Tendsto G atTop (𝓝 (p x)) := by
    have h := hSum.const_sub (p x)
    rw [sub_zero] at h
    exact h.congr fun _ => by ring
  have h := (hDiff y hy).add hG
  rw [zero_add] at h
  exact h.congr fun _ => by ring

theorem tendsto_wfUnboundedTransition_noMutation_l1 (y : ℕ) (hy : 0 < y) :
    Tendsto (fun t : ℝ≥0 => ∑' x, |P t y x - p x|) atTop (𝓝 0) := by
  have hp := wfDegreeInvariantMass_pos b hb hy
  let c := 1 / p y + 1
  have hB (t : ℝ≥0) (x : ℕ) : |P t y x - p x| ≤ c * p x := by
    have hP₀ : 0 ≤ P t y x := wfUnboundedTransition_nonneg b 0 hb.le le_rfl t.property y x
    have hPx : P t x y ≤ 1 := wfUnboundedTransition_le_one b hb x y t.property
    have hEq := wfUnboundedTransition_noMutation_detailedBalance b hb y x t.property
    have hpx := wfDegreeInvariantMass_nonneg b hb x
    have hLe : P t y x ≤ p x / p y := by
      apply (le_div_iff₀ hp).mpr
      calc
        _ = p y * P t y x := mul_comm _ _
        _ = p x * P t x y := hEq
        _ ≤ _ := (mul_le_mul_of_nonneg_left hPx hpx).trans_eq (mul_one _)
    calc
      _ ≤ P t y x + p x := by
        simpa only [abs_of_nonneg hP₀, abs_of_nonneg hpx] using abs_sub (P t y x) (p x)
      _ ≤ p x / p y + p x := add_le_add_left hLe _
      _ = _ := by unfold c; ring
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
      (f := fun (t : ℝ≥0) x => |P t y x - p x|)
    (g := fun _ => 0) ((hasSum_wfDegreeInvariantMass b hb).summable.mul_left c)
    (fun x => by
      simpa only [sub_self, abs_zero] using
        ((tendsto_wfUnboundedTransition_noMutation b hb y x hy).sub_const (p x)).abs)
    (Eventually.of_forall fun t x => by
      rw [Real.norm_eq_abs, abs_abs]
      exact hB t x)
  simpa only [tsum_zero] using h

theorem wfDegreeInvariantMass_unique (ρ : ℕ → ℝ)
    (hρ : HasSum ρ 1) (h0 : ∀ j, 0 ≤ ρ j) (hZero : ρ 0 = 0)
    (hInv : ∀ (t : ℝ≥0) x, HasSum (fun j => ρ j * P t j x) (ρ x)) :
    ρ = p := by
  funext x
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
      (f := fun (t : ℝ≥0) j => ρ j * P t j x)
    (g := fun j => ρ j * p x) hρ.summable (fun j => ?_) ?_
  · rw [tsum_mul_right, hρ.tsum_eq, one_mul] at h
    exact tendsto_nhds_unique
      (tendsto_const_nhds.congr (fun t : ℝ≥0 => (hInv t x).tsum_eq.symm)) h
  · by_cases hj : j = 0
    · subst j
      simp only [hZero, zero_mul]
      exact tendsto_const_nhds
    · exact (tendsto_wfUnboundedTransition_noMutation b hb j x (Nat.pos_of_ne_zero hj)).const_mul _
  · apply Eventually.of_forall
    intro t j
    have hP₀ : 0 ≤ P t j x := wfUnboundedTransition_nonneg b 0 hb.le le_rfl t.property j x
    calc
      _ = ρ j * P t j x := Real.norm_of_nonneg (mul_nonneg (h0 j) hP₀)
      _ ≤ ρ j := (mul_le_mul_of_nonneg_left
        (wfUnboundedTransition_le_one b hb j x t.property) (h0 j)).trans_eq (mul_one _)

end Rhone.Diffusion
