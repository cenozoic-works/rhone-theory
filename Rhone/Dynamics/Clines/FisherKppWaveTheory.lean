/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.Basic.Complex.Basic
public import Rhone.Dynamics.Clines.FisherKPPWave

/-!
# Fisher–KPP traveling waves

Source: fisher1937_wave, pp. 355–369; ablowitz_zeppetella1979, pp. 835–840; etheridge2011, Ch. 6.
-/

@[expose] public section
noncomputable section

namespace Rhone.Dynamics.FisherKppWaveTheory

open Filter Set
open scoped Topology

def IsFisherKppPdeSol (D r : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t,
    DifferentiableAt ℝ (fun s ↦ u x s) t ∧
    DifferentiableAt ℝ (fun y ↦ u y t) x ∧
    DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ u z t) y) x ∧
    deriv (fun s ↦ u x s) t =
      D * deriv (fun y ↦ deriv (fun z ↦ u z t) y) x + r * u x t * (1 - u x t)

def IsFisherKppWaveOde (D r c : ℝ) (U : ℝ → ℝ) : Prop :=
  ∀ ξ,
    DifferentiableAt ℝ U ξ ∧
    DifferentiableAt ℝ (deriv U) ξ ∧
    D * deriv (deriv U) ξ + c * deriv U ξ + r * U ξ * (1 - U ξ) = 0

def criticalSpeed (D r : ℝ) : ℝ :=
  2 * Real.sqrt (r * D)

def linearCharPoly (D r c : ℝ) (lam : ℂ) : ℂ :=
  (D : ℂ) * lam ^ 2 + (c : ℂ) * lam + (r : ℂ)

def InTrappingTriangle (D c : ℝ) (u v : ℝ) : Prop :=
  0 < u ∧ u < 1 ∧ -(c / (2 * D)) * u ≤ v ∧ v < 0

def ablowitzZeppetellaProfile (ξ : ℝ) : ℝ :=
  (1 + Real.exp (ξ / Real.sqrt 6))⁻¹ ^ 2

def ablowitzZeppetellaWave (x t : ℝ) : ℝ :=
  ablowitzZeppetellaProfile (x - (5 / Real.sqrt 6) * t)

private lemma hasDerivAt_shift_time {U : ℝ → ℝ} {c x t : ℝ}
    (hU : DifferentiableAt ℝ U (x - c * t)) :
    HasDerivAt (fun s ↦ U (x - c * s)) (-c * deriv U (x - c * t)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ x - c * s) (-c) t := by
    have h1 := ((hasDerivAt_id t).const_mul c).const_sub x
    simpa only [id_eq, mul_one] using h1
  have hcomp := hU.hasDerivAt.comp t hlin
  simpa only [Function.comp_def, mul_comm] using hcomp

private lemma hasDerivAt_shift_space {U : ℝ → ℝ} {c x t : ℝ}
    (hU : DifferentiableAt ℝ U (x - c * t)) :
    HasDerivAt (fun y ↦ U (y - c * t)) (deriv U (x - c * t)) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ y - c * t) 1 x := (hasDerivAt_id x).sub_const (c * t)
  have hcomp := hU.hasDerivAt.comp x hlin
  simpa only [Function.comp_def, mul_one] using hcomp

theorem traveling_wave_pde_iff_ode (D r c : ℝ) (U : ℝ → ℝ) :
    IsFisherKppPdeSol D r (fun x t ↦ U (x - c * t)) ↔ IsFisherKppWaveOde D r c U := by
  constructor
  · intro hpde ξ
    have h0 := hpde ξ 0
    have hEq : (fun y : ℝ ↦ U (y - c * 0)) = U := by
      ext y
      simp only [mul_zero, sub_zero]
    have hU : DifferentiableAt ℝ U ξ := by
      simpa only [hEq] using h0.2.1
    have hU' : DifferentiableAt ℝ (deriv U) ξ := by
      simpa only [hEq] using h0.2.2.1
    refine ⟨hU, hU', ?_⟩
    have hdt : deriv (fun s ↦ U (ξ - c * s)) 0 = -c * deriv U ξ := by
      have h := (hasDerivAt_shift_time (c := c) (x := ξ) (t := 0)
        (by simpa only [mul_zero, sub_zero] using hU)).deriv
      simpa only [mul_zero, sub_zero] using h
    have hEqPde := h0.2.2.2
    rw [hdt] at hEqPde
    simp only [mul_zero, sub_zero] at hEqPde
    linarith
  · intro hode x t
    set ξ := x - c * t
    have hU : DifferentiableAt ℝ U ξ := (hode ξ).1
    have hdt := hasDerivAt_shift_time (c := c) (x := x) (t := t) hU
    have hdx_all : ∀ y, HasDerivAt (fun z ↦ U (z - c * t)) (deriv U (y - c * t)) y :=
      fun y ↦ hasDerivAt_shift_space (c := c) (x := y) (t := t) (hode (y - c * t)).1
    have hderiv_eq : deriv (fun z ↦ U (z - c * t)) = fun y ↦ deriv U (y - c * t) :=
      funext fun y ↦ (hdx_all y).deriv
    have hdxx : HasDerivAt (fun y ↦ deriv (fun z ↦ U (z - c * t)) y)
        (deriv (deriv U) ξ) x := by
      rw [hderiv_eq]
      exact hasDerivAt_shift_space (c := c) (x := x) (t := t) (hode ξ).2.1
    refine ⟨hdt.differentiableAt, (hdx_all x).differentiableAt, hdxx.differentiableAt, ?_⟩
    rw [hdt.deriv, hdxx.deriv]
    linarith [(hode ξ).2.2]

theorem subcritical_eigenvalues_strictly_complex {D r c : ℝ}
    (hD : 0 < D) (hr : 0 < r) (hc0 : 0 < c) (hc : c < criticalSpeed D r)
    {lam : ℂ} (hroot : linearCharPoly D r c lam = 0) :
    lam.im ≠ 0 ∧ lam.re = -c / (2 * D) := by
  have hre : D * (lam.re ^ 2 - lam.im ^ 2) + c * lam.re + r = 0 := by
    have h := congrArg Complex.re hroot
    simp only [linearCharPoly, sq, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.zero_re] at h
    linarith
  have him : lam.im * (2 * D * lam.re + c) = 0 := by
    have h := congrArg Complex.im hroot
    simp only [linearCharPoly, sq, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.zero_im] at h
    linarith
  have hdisc : c ^ 2 < 4 * r * D := by
    have hsq : (2 * Real.sqrt (r * D)) ^ 2 = 4 * r * D := by
      calc
        (2 * Real.sqrt (r * D)) ^ 2 = 4 * (Real.sqrt (r * D)) ^ 2 := by ring
        _ = 4 * (r * D) := by rw [Real.sq_sqrt (mul_nonneg hr.le hD.le)]
        _ = 4 * r * D := by ring
    unfold criticalSpeed at hc
    nlinarith [Real.sqrt_nonneg (r * D)]
  have him_ne : lam.im ≠ 0 := by
    intro him0
    rw [him0] at hre
    have hcomp : (2 * D * lam.re + c) ^ 2 + (4 * r * D - c ^ 2) = 0 := by
      nlinarith
    nlinarith [sq_nonneg (2 * D * lam.re + c)]
  have hlin : 2 * D * lam.re + c = 0 := (mul_eq_zero.mp him).resolve_left him_ne
  refine ⟨him_ne, ?_⟩
  have h2D : 2 * D ≠ 0 := by positivity
  field_simp [h2D]
  linarith

theorem no_positive_tail_below_critical_speed {D r c : ℝ}
    (hD : 0 < D) (hr : 0 < r) (hc0 : 0 ≤ c) (hc : c < criticalSpeed D r)
    {U : ℝ → ℝ} (hode : IsFisherKppWaveOde D r c U)
    (htail : ∀ᶠ ξ in atTop, 0 < U ξ) (hlim : Tendsto U atTop (𝓝 0)) :
    False := by
  have hsq : 4 * D * r ≤ c ^ 2 :=
    Rhone.Dynamics.FisherKPPWave.squared_speed_bound D r c hD hr U (deriv U) (deriv (deriv U))
      (fun ξ ↦ (hode ξ).1.hasDerivAt)
      (fun ξ ↦ (hode ξ).2.1.hasDerivAt)
      (fun ξ ↦ (hode ξ).2.2)
      htail hlim
  have hroot : (2 * Real.sqrt (r * D)) ^ 2 = 4 * D * r := by
    calc
      (2 * Real.sqrt (r * D)) ^ 2 = 4 * (Real.sqrt (r * D)) ^ 2 := by ring
      _ = 4 * (r * D) := by rw [Real.sq_sqrt (mul_nonneg hr.le hD.le)]
      _ = 4 * D * r := by ring
  unfold criticalSpeed at hc
  nlinarith [Real.sqrt_nonneg (r * D)]

theorem supercritical_eigenvalues_real_negative {D r c : ℝ}
    (hD : 0 < D) (hr : 0 < r) (hc : criticalSpeed D r ≤ c) :
    let lamPlus : ℝ := (-c + Real.sqrt (c ^ 2 - 4 * r * D)) / (2 * D)
    let lamMinus : ℝ := (-c - Real.sqrt (c ^ 2 - 4 * r * D)) / (2 * D)
    linearCharPoly D r c (lamPlus : ℂ) = 0 ∧
    linearCharPoly D r c (lamMinus : ℂ) = 0 ∧
    lamPlus < 0 ∧ lamMinus < 0 ∧
    ∀ lam : ℂ, linearCharPoly D r c lam = 0 →
      lam.im = 0 ∧ (lam.re = lamPlus ∨ lam.re = lamMinus) := by
  intro lamPlus lamMinus
  have hcpos : 0 < c := by
    have hsqrt : 0 < Real.sqrt (r * D) := Real.sqrt_pos.mpr (mul_pos hr hD)
    unfold criticalSpeed at hc
    linarith
  have hdisc : 0 ≤ c ^ 2 - 4 * r * D := by
    have hsq : (2 * Real.sqrt (r * D)) ^ 2 = 4 * r * D := by
      calc
        (2 * Real.sqrt (r * D)) ^ 2 = 4 * (Real.sqrt (r * D)) ^ 2 := by ring
        _ = 4 * (r * D) := by rw [Real.sq_sqrt (mul_nonneg hr.le hD.le)]
        _ = 4 * r * D := by ring
    unfold criticalSpeed at hc
    nlinarith [Real.sqrt_nonneg (r * D)]
  set s := Real.sqrt (c ^ 2 - 4 * r * D)
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = c ^ 2 - 4 * r * D := Real.sq_sqrt hdisc
  have hs_lt_c : s < c := by
    have hlt : s ^ 2 < c ^ 2 := by nlinarith [mul_pos hr hD]
    nlinarith
  have hD_ne : D ≠ 0 := hD.ne'
  have hPlus_real : D * lamPlus ^ 2 + c * lamPlus + r = 0 := by
    change D * ((-c + s) / (2 * D)) ^ 2 + c * ((-c + s) / (2 * D)) + r = 0
    field_simp [hD_ne]
    linear_combination hs_sq
  have hMinus_real : D * lamMinus ^ 2 + c * lamMinus + r = 0 := by
    change D * ((-c - s) / (2 * D)) ^ 2 + c * ((-c - s) / (2 * D)) + r = 0
    field_simp [hD_ne]
    linear_combination hs_sq
  have hPlus_root : linearCharPoly D r c (lamPlus : ℂ) = 0 := by
    unfold linearCharPoly
    exact_mod_cast hPlus_real
  have hMinus_root : linearCharPoly D r c (lamMinus : ℂ) = 0 := by
    unfold linearCharPoly
    exact_mod_cast hMinus_real
  have hPlus_neg : lamPlus < 0 := by
    dsimp only [lamPlus]
    exact div_neg_of_neg_of_pos (by linarith) (by positivity)
  have hMinus_neg : lamMinus < 0 := by
    dsimp only [lamMinus]
    exact div_neg_of_neg_of_pos (by linarith) (by positivity)
  refine ⟨hPlus_root, hMinus_root, hPlus_neg, hMinus_neg, ?_⟩
  intro lam hroot
  have hsum : lamPlus + lamMinus = -c / D := by
    change (-c + s) / (2 * D) + (-c - s) / (2 * D) = -c / D
    field_simp [hD_ne]
    ring
  have hprod : lamPlus * lamMinus = r / D := by
    change (-c + s) / (2 * D) * ((-c - s) / (2 * D)) = r / D
    field_simp [hD_ne]
    linear_combination -hs_sq
  have hfac : linearCharPoly D r c lam =
      (D : ℂ) * (lam - (lamPlus : ℂ)) * (lam - (lamMinus : ℂ)) := by
    have hsumC : (lamPlus : ℂ) + (lamMinus : ℂ) = -(c : ℂ) / (D : ℂ) := by
      exact_mod_cast hsum
    have hprodC : (lamPlus : ℂ) * (lamMinus : ℂ) = (r : ℂ) / (D : ℂ) := by
      exact_mod_cast hprod
    have hDC : (D : ℂ) ≠ 0 := by exact_mod_cast hD_ne
    unfold linearCharPoly
    calc
      (D : ℂ) * lam ^ 2 + (c : ℂ) * lam + (r : ℂ)
          = (D : ℂ) * lam ^ 2 - (D : ℂ) * (-(c : ℂ) / (D : ℂ)) * lam +
              (D : ℂ) * ((r : ℂ) / (D : ℂ)) := by
            field_simp [hDC]
            ring
      _ = (D : ℂ) * lam ^ 2 - (D : ℂ) * ((lamPlus : ℂ) + (lamMinus : ℂ)) * lam +
            (D : ℂ) * ((lamPlus : ℂ) * (lamMinus : ℂ)) := by
            rw [hsumC, hprodC]
      _ = (D : ℂ) * (lam - (lamPlus : ℂ)) * (lam - (lamMinus : ℂ)) := by ring
  rw [hfac] at hroot
  have hDC : (D : ℂ) ≠ 0 := by exact_mod_cast hD_ne
  rcases mul_eq_zero.mp hroot with h1 | h2
  · have hEq : lam = (lamPlus : ℂ) := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hDC)
    rw [hEq]
    exact ⟨Complex.ofReal_im lamPlus, Or.inl (Complex.ofReal_re lamPlus)⟩
  · have hEq : lam = (lamMinus : ℂ) := sub_eq_zero.mp h2
    rw [hEq]
    exact ⟨Complex.ofReal_im lamMinus, Or.inr (Complex.ofReal_re lamMinus)⟩

theorem trapping_triangle_positively_invariant {D r c ξ₀ : ℝ}
    (hD : 0 < D) (hr : 0 < r) (hc : criticalSpeed D r ≤ c)
    {U : ℝ → ℝ} (hode : IsFisherKppWaveOde D r c U)
    (h0 : InTrappingTriangle D c (U ξ₀) (deriv U ξ₀)) :
    ∀ ξ ≥ ξ₀, InTrappingTriangle D c (U ξ) (deriv U ξ) := by
  have hcpos : 0 < c := by
    have hsqrt : 0 < Real.sqrt (r * D) := Real.sqrt_pos.mpr (mul_pos hr hD)
    unfold criticalSpeed at hc
    linarith
  have hdisc : 0 ≤ c ^ 2 - 4 * r * D := by
    have hsq : (2 * Real.sqrt (r * D)) ^ 2 = 4 * r * D := by
      calc
        (2 * Real.sqrt (r * D)) ^ 2 = 4 * (Real.sqrt (r * D)) ^ 2 := by ring
        _ = 4 * (r * D) := by rw [Real.sq_sqrt (mul_nonneg hr.le hD.le)]
        _ = 4 * r * D := by ring
    unfold criticalSpeed at hc
    nlinarith [Real.sqrt_nonneg (r * D)]
  set μ := c / (2 * D)
  have hU_diff : Differentiable ℝ U := fun x ↦ (hode x).1
  have hU'_diff : Differentiable ℝ (deriv U) := fun x ↦ (hode x).2.1
  let e1 : ℝ → ℝ := fun x ↦ Real.exp (μ * x)
  let e2 : ℝ → ℝ := fun x ↦ Real.exp ((c / D) * x)
  let g1 : ℝ → ℝ := fun x ↦ e1 x * (deriv U x + μ * U x)
  let g2 : ℝ → ℝ := fun x ↦ e1 x * U x
  let g3 : ℝ → ℝ := fun x ↦ e2 x * deriv U x
  have he1 (x : ℝ) : HasDerivAt e1 (μ * e1 x) x := by
    have h := ((hasDerivAt_id x).const_mul μ).exp
    simp only [id_eq, mul_one] at h
    simpa only [e1, mul_comm] using h
  have he2 (x : ℝ) : HasDerivAt e2 ((c / D) * e2 x) x := by
    have h := ((hasDerivAt_id x).const_mul (c / D)).exp
    simp only [id_eq, mul_one] at h
    simpa only [e2, mul_comm] using h
  have hg1 (x : ℝ) : HasDerivAt g1
      (e1 x * ((c ^ 2 - 4 * r * D) / (4 * D ^ 2) * U x + (r / D) * (U x) ^ 2)) x := by
    have hmul := (he1 x).mul ((hode x).2.1.hasDerivAt.add ((hode x).1.hasDerivAt.const_mul μ))
    convert hmul using 1
    have hode_x := (hode x).2.2
    have hD_ne : D ≠ 0 := hD.ne'
    dsimp only [Pi.add_apply, μ]
    field_simp [hD_ne]
    linear_combination -16 * D * e1 x * hode_x
  have hg2 (x : ℝ) : HasDerivAt g2 (e1 x * (deriv U x + μ * U x)) x := by
    convert (he1 x).mul (hode x).1.hasDerivAt using 1
    ring
  have hg3 (x : ℝ) : HasDerivAt g3 (-e2 x * (r / D) * U x * (1 - U x)) x := by
    have hmul := (he2 x).mul (hode x).2.1.hasDerivAt
    convert hmul using 1
    have hode_x := (hode x).2.2
    have hD_ne : D ≠ 0 := hD.ne'
    field_simp [hD_ne]
    linear_combination -e2 x * hode_x
  have hg1_diff : Differentiable ℝ g1 := fun x ↦ (hg1 x).differentiableAt
  have hg2_diff : Differentiable ℝ g2 := fun x ↦ (hg2 x).differentiableAt
  have hg3_diff : Differentiable ℝ g3 := fun x ↦ (hg3 x).differentiableAt
  by_contra hnot
  push Not at hnot
  let S : Set ℝ := {x | ξ₀ ≤ x ∧ ¬InTrappingTriangle D c (U x) (deriv U x)}
  have hSne : S.Nonempty := by
    rcases hnot with ⟨ξ, hξ, hfail⟩
    exact ⟨ξ, hξ, hfail⟩
  have hSbdd : BddBelow S := ⟨ξ₀, fun x hx ↦ hx.1⟩
  set ξs := sInf S
  have hξ₀_le : ξ₀ ≤ ξs := le_csInf hSne (fun x hx ↦ hx.1)
  have hIco : ∀ x ∈ Ico ξ₀ ξs, InTrappingTriangle D c (U x) (deriv U x) := by
    intro x hx
    by_contra hfail
    have hxS : x ∈ S := ⟨hx.1, hfail⟩
    exact (not_le_of_gt hx.2) (csInf_le hSbdd hxS)
  have hg1_mono : MonotoneOn g1 (Icc ξ₀ ξs) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ξ₀ ξs)
      hg1_diff.continuous.continuousOn hg1_diff.differentiableOn
    intro x hx
    rw [interior_Icc] at hx
    have htri := hIco x ⟨hx.1.le, hx.2⟩
    rw [(hg1 x).deriv]
    have hterm1 : 0 ≤ (c ^ 2 - 4 * r * D) / (4 * D ^ 2) * U x :=
      mul_nonneg (div_nonneg hdisc (by positivity)) htri.1.le
    have hterm2 : 0 ≤ (r / D) * (U x) ^ 2 := by positivity
    exact mul_nonneg (Real.exp_pos _).le (add_nonneg hterm1 hterm2)
  have hg2_mono : MonotoneOn g2 (Icc ξ₀ ξs) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ξ₀ ξs)
      hg2_diff.continuous.continuousOn hg2_diff.differentiableOn
    intro x hx
    rw [interior_Icc] at hx
    have htri := hIco x ⟨hx.1.le, hx.2⟩
    rw [(hg2 x).deriv]
    have hw : 0 ≤ deriv U x + μ * U x := by linarith [htri.2.2.1]
    exact mul_nonneg (Real.exp_pos _).le hw
  have hU_anti : AntitoneOn U (Icc ξ₀ ξs) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc ξ₀ ξs)
      hU_diff.continuous.continuousOn hU_diff.differentiableOn
    intro x hx
    rw [interior_Icc] at hx
    exact (hIco x ⟨hx.1.le, hx.2⟩).2.2.2.le
  have hg3_anti : AntitoneOn g3 (Icc ξ₀ ξs) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc ξ₀ ξs)
      hg3_diff.continuous.continuousOn hg3_diff.differentiableOn
    intro x hx
    rw [interior_Icc] at hx
    have htri := hIco x ⟨hx.1.le, hx.2⟩
    rw [(hg3 x).deriv]
    have hpos : 0 < e2 x * (r / D) * U x * (1 - U x) :=
      mul_pos (mul_pos (mul_pos (Real.exp_pos _) (div_pos hr hD)) htri.1) (sub_pos.mpr htri.2.1)
    linarith
  have hmem0 : ξ₀ ∈ Icc ξ₀ ξs := ⟨le_rfl, hξ₀_le⟩
  have hmems : ξs ∈ Icc ξ₀ ξs := ⟨hξ₀_le, le_rfl⟩
  have hg1s : 0 ≤ g1 ξs := by
    have hg10 : 0 ≤ g1 ξ₀ :=
      mul_nonneg (Real.exp_pos _).le (by linarith [h0.2.2.1])
    exact hg10.trans (hg1_mono hmem0 hmems hξ₀_le)
  have hUs_pos : 0 < U ξs := by
    have hg20 : 0 < g2 ξ₀ := mul_pos (Real.exp_pos _) h0.1
    have hg2s : 0 < g2 ξs := hg20.trans_le (hg2_mono hmem0 hmems hξ₀_le)
    exact pos_of_mul_pos_right hg2s (Real.exp_pos _).le
  have hUs_lt1 : U ξs < 1 := (hU_anti hmem0 hmems hξ₀_le).trans_lt h0.2.1
  have hU's_neg : deriv U ξs < 0 := by
    have hg30 : g3 ξ₀ < 0 := mul_neg_of_pos_of_neg (Real.exp_pos _) h0.2.2.2
    have hg3s : g3 ξs < 0 := (hg3_anti hmem0 hmems hξ₀_le).trans_lt hg30
    by_contra hge
    push Not at hge
    linarith [mul_nonneg (Real.exp_pos ((c / D) * ξs)).le hge]
  have hopen : ∀ᶠ x in 𝓝 ξs, 0 < U x ∧ U x < 1 ∧ deriv U x < 0 := by
    have h1 : ∀ᶠ x in 𝓝 ξs, 0 < U x :=
      (hU_diff.continuous.tendsto ξs).eventually (Ioi_mem_nhds hUs_pos)
    have h2 : ∀ᶠ x in 𝓝 ξs, U x < 1 :=
      (hU_diff.continuous.tendsto ξs).eventually (Iio_mem_nhds hUs_lt1)
    have h3 : ∀ᶠ x in 𝓝 ξs, deriv U x < 0 :=
      (hU'_diff.continuous.tendsto ξs).eventually (Iio_mem_nhds hU's_neg)
    exact h1.and (h2.and h3)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hopen
  have hIco_right : ∀ x ∈ Ico ξs (ξs + δ), InTrappingTriangle D c (U x) (deriv U x) := by
    intro x hx
    have hdist : dist x ξs < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
      linarith [hx.2]
    have hbx := hball hdist
    have hg1_mono_r : MonotoneOn g1 (Icc ξs x) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc ξs x)
        hg1_diff.continuous.continuousOn hg1_diff.differentiableOn
      intro y hy
      rw [interior_Icc] at hy
      have hdy : dist y ξs < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy.1.le)]
        linarith [hy.2, hx.2]
      have hUy : 0 < U y := (hball hdy).1
      rw [(hg1 y).deriv]
      have hterm1 : 0 ≤ (c ^ 2 - 4 * r * D) / (4 * D ^ 2) * U y :=
        mul_nonneg (div_nonneg hdisc (by positivity)) hUy.le
      have hterm2 : 0 ≤ (r / D) * (U y) ^ 2 := by positivity
      exact mul_nonneg (Real.exp_pos _).le (add_nonneg hterm1 hterm2)
    have hg1x : 0 ≤ g1 x :=
      hg1s.trans (hg1_mono_r ⟨le_rfl, hx.1⟩ ⟨hx.1, le_rfl⟩ hx.1)
    have hwx : 0 ≤ deriv U x + μ * U x := by
      by_contra hneg
      push Not at hneg
      linarith [mul_neg_of_pos_of_neg (Real.exp_pos (μ * x)) hneg]
    exact ⟨hbx.1, hbx.2.1, by linarith, hbx.2.2⟩
  have hlb : ξs + δ ≤ ξs := by
    apply le_csInf hSne
    intro x hxS
    by_contra hlt
    push Not at hlt
    rcases lt_or_ge x ξs with hleft | hright
    · exact hxS.2 (hIco x ⟨hxS.1, hleft⟩)
    · exact hxS.2 (hIco_right x ⟨hright, hlt⟩)
  linarith

theorem trapping_triangle_tendsto_zero {D r c ξ₀ : ℝ}
    (hD : 0 < D) (hr : 0 < r) (hc : criticalSpeed D r ≤ c)
    {U : ℝ → ℝ} (hode : IsFisherKppWaveOde D r c U)
    (h0 : InTrappingTriangle D c (U ξ₀) (deriv U ξ₀)) :
    Tendsto U atTop (𝓝 0) := by
  have hinv := trapping_triangle_positively_invariant hD hr hc hode h0
  have hcpos : 0 < c := by
    have hsqrt : 0 < Real.sqrt (r * D) := Real.sqrt_pos.mpr (mul_pos hr hD)
    unfold criticalSpeed at hc
    linarith
  have hU_diff : Differentiable ℝ U := fun x ↦ (hode x).1
  have hU_anti : AntitoneOn U (Ici ξ₀) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici ξ₀)
      hU_diff.continuous.continuousOn hU_diff.differentiableOn
    intro x hx
    rw [interior_Ici] at hx
    exact (hinv x hx.le).2.2.2.le
  let T : Set ℝ := U '' Ici ξ₀
  have hTne : T.Nonempty := ⟨U ξ₀, ξ₀, le_rfl, rfl⟩
  have hTbdd : BddBelow T := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (hinv x hx).1.le
  set L := sInf T
  have hL_nonneg : 0 ≤ L := le_csInf hTne (by rintro _ ⟨x, hx, rfl⟩; exact (hinv x hx).1.le)
  have hL_le : ∀ x ≥ ξ₀, L ≤ U x := fun x hx ↦ csInf_le hTbdd ⟨x, hx, rfl⟩
  have hL_zero : L = 0 := by
    by_contra hne
    have hL_pos : 0 < L := lt_of_le_of_ne hL_nonneg (Ne.symm hne)
    set m := r * L * (1 - U ξ₀)
    have hm_pos : 0 < m := mul_pos (mul_pos hr hL_pos) (sub_pos.mpr h0.2.1)
    let h : ℝ → ℝ := fun x ↦ D * deriv U x + c * U x
    have hh (x : ℝ) : HasDerivAt h (-r * U x * (1 - U x)) x := by
      have hd := ((hode x).2.1.hasDerivAt.const_mul D).add ((hode x).1.hasDerivAt.const_mul c)
      convert hd using 1
      linarith [(hode x).2.2]
    have hh_diff : Differentiable ℝ h := fun x ↦ (hh x).differentiableAt
    have hderiv_le : ∀ x ≥ ξ₀, deriv h x ≤ -m := by
      intro x hx
      rw [(hh x).deriv]
      have hUx_ge : L ≤ U x := hL_le x hx
      have hUx_le : U x ≤ U ξ₀ := hU_anti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
      have hprod : L * (1 - U ξ₀) ≤ U x * (1 - U x) := by
        nlinarith [h0.2.1]
      dsimp only [m]
      nlinarith
    let ξ₁ := ξ₀ + (|h ξ₀| + 1) / m
    have hξ₁ : ξ₀ ≤ ξ₁ := le_add_of_nonneg_right (div_nonneg (by positivity) hm_pos.le)
    have hmvt : h ξ₁ - h ξ₀ ≤ (-m) * (ξ₁ - ξ₀) := by
      apply (convex_Ici ξ₀).image_sub_le_mul_sub_of_deriv_le
        hh_diff.continuous.continuousOn hh_diff.differentiableOn _ ξ₀ (mem_Ici.mpr le_rfl)
        ξ₁ (mem_Ici.mpr hξ₁) hξ₁
      intro x hx
      exact hderiv_le x (interior_subset hx)
    have hstep : (-m) * (ξ₁ - ξ₀) = -(|h ξ₀| + 1) := by
      dsimp only [ξ₁]
      field_simp [hm_pos.ne']
      ring
    have hh_neg : h ξ₁ < 0 := by
      rw [hstep] at hmvt
      have habs : h ξ₀ ≤ |h ξ₀| := le_abs_self (h ξ₀)
      linarith
    have htri1 := hinv ξ₁ hξ₁
    have hh_pos : 0 < h ξ₁ := by
      have hDmul : D * (-(c / (2 * D)) * U ξ₁) = -(c / 2) * U ξ₁ := by
        field_simp [hD.ne']
      have hlow : -(c / 2) * U ξ₁ ≤ D * deriv U ξ₁ := by
        rw [← hDmul]
        exact mul_le_mul_of_nonneg_left htri1.2.2.1 hD.le
      have hhalf : 0 < (c / 2) * U ξ₁ := mul_pos (half_pos hcpos) htri1.1
      dsimp only [h]
      linarith
    linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlt : L < L + ε := lt_add_of_pos_right L hε
  obtain ⟨_, ⟨ξ₁, hξ₁, rfl⟩, hUξ₁⟩ := exists_lt_of_csInf_lt hTne hlt
  refine ⟨ξ₁, fun ξ hξ ↦ ?_⟩
  have hξ_ge : ξ₀ ≤ ξ := hξ₁.trans hξ
  have h1 : 0 ≤ U ξ := (hinv ξ hξ_ge).1.le
  have h2 : U ξ ≤ U ξ₁ := hU_anti (mem_Ici.mpr hξ₁) (mem_Ici.mpr hξ_ge) hξ
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h1]
  linarith [hL_zero]

theorem ablowitzZeppetellaProfile_eq_specialProfile (ξ : ℝ) :
    ablowitzZeppetellaProfile ξ =
      Rhone.Dynamics.FisherKPPWave.specialProfile (1 / Real.sqrt 6) ξ := by
  unfold ablowitzZeppetellaProfile Rhone.Dynamics.FisherKPPWave.specialProfile
    Rhone.Dynamics.underdominanceCline
  have harg : ξ / Real.sqrt 6 = -(1 / Real.sqrt 6) * (-ξ - 0) := by ring
  rw [harg]

theorem ablowitzZeppetellaWave_pde_solution :
    IsFisherKppPdeSol 1 1 ablowitzZeppetellaWave ∧
    (∀ x t, ablowitzZeppetellaWave x t ∈ Ioo 0 1) ∧
    (∀ t, Tendsto (fun x ↦ ablowitzZeppetellaWave x t) atBot (𝓝 1)) ∧
    (∀ t, Tendsto (fun x ↦ ablowitzZeppetellaWave x t) atTop (𝓝 0)) := by
  set k : ℝ := 1 / Real.sqrt 6
  have hk : 0 < k := by positivity
  obtain ⟨dp, ddp, hdp, hddp, hode_sp, hmem_sp, hbot_sp, htop_sp⟩ :=
    Rhone.Dynamics.FisherKPPWave.special_profile_wave 1 k hk
  have hprof_eq : ablowitzZeppetellaProfile =
      Rhone.Dynamics.FisherKPPWave.specialProfile k :=
    funext ablowitzZeppetellaProfile_eq_specialProfile
  have hode : IsFisherKppWaveOde 1 1 (5 / Real.sqrt 6) ablowitzZeppetellaProfile := by
    intro ξ
    have hU : HasDerivAt ablowitzZeppetellaProfile (dp ξ) ξ := by
      simpa only [hprof_eq] using hdp ξ
    have hderiv_eq : deriv ablowitzZeppetellaProfile = dp :=
      funext fun y ↦ (by simpa only [hprof_eq] using hdp y :
        HasDerivAt ablowitzZeppetellaProfile (dp y) y).deriv
    have hU' : HasDerivAt (deriv ablowitzZeppetellaProfile) (ddp ξ) ξ := by
      rw [hderiv_eq]
      exact hddp ξ
    refine ⟨hU.differentiableAt, hU'.differentiableAt, ?_⟩
    rw [hU.deriv, hU'.deriv]
    have h5 : 5 * (1 : ℝ) * k = 5 / Real.sqrt 6 := by
      dsimp only [k]
      ring
    have h6 : 6 * (1 : ℝ) * k ^ 2 = 1 := by
      dsimp only [k]
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
      norm_num
    have hsp := hode_sp ξ
    rw [h5, h6, ← hprof_eq] at hsp
    exact hsp
  have hpde : IsFisherKppPdeSol 1 1 ablowitzZeppetellaWave :=
    (traveling_wave_pde_iff_ode 1 1 (5 / Real.sqrt 6) ablowitzZeppetellaProfile).mpr hode
  refine ⟨hpde, ?_, ?_, ?_⟩
  · intro x t
    unfold ablowitzZeppetellaWave
    rw [hprof_eq]
    exact hmem_sp _
  · intro t
    have hshift : Tendsto (fun x : ℝ ↦ x - (5 / Real.sqrt 6) * t) atBot atBot := by
      simpa only [sub_eq_add_neg, id_eq] using
        tendsto_id.atBot_add (tendsto_const_nhds (x := -((5 / Real.sqrt 6) * t)))
    have hcomp := hbot_sp.comp hshift
    simpa only [Function.comp_def, ablowitzZeppetellaWave, hprof_eq] using hcomp
  · intro t
    have hshift : Tendsto (fun x : ℝ ↦ x - (5 / Real.sqrt 6) * t) atTop atTop := by
      simpa only [sub_eq_add_neg, id_eq] using
        tendsto_id.atTop_add (tendsto_const_nhds (x := -((5 / Real.sqrt 6) * t)))
    have hcomp := htop_sp.comp hshift
    simpa only [Function.comp_def, ablowitzZeppetellaWave, hprof_eq] using hcomp

end Rhone.Dynamics.FisherKppWaveTheory
