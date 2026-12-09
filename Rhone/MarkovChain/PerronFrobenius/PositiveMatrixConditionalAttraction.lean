/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.PerronFrobenius.PositiveMatrixEigenlaw
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Conditional attraction for a finite positive live matrix -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain

open Finset Matrix Filter
open scoped Topology

variable {X : Type*} [Fintype X]

def positiveMatrixDensityReverse (K : Matrix X X ℝ) {r : ℝ} {p : X → ℝ}
    (hp : IsPositiveMatrixEigenlaw K r p) (hK : ∀ i j, 0 ≤ K i j) : FinChain X where
  P y x := p x * K x y / (r * p y)
  nonneg y x := div_nonneg (mul_nonneg (hp.2.1 x).le (hK x y))
    (mul_nonneg hp.1.le (hp.2.1 y).le)
  row_sum y := by
    rw [← sum_div, hp.2.2.2 y, div_self (mul_pos hp.1 (hp.2.1 y)).ne']

theorem positiveMatrixDensityReverse_minorizes
    (K : Matrix X X ℝ) {r d : ℝ} {p : X → ℝ} (hp : IsPositiveMatrixEigenlaw K r p)
    (hr : r ≤ 1) (hd : 0 ≤ d) (hK : ∀ i j, d ≤ K i j) (x y : X) :
    d * p x ≤ (positiveMatrixDensityReverse K hp (fun i j => hd.trans (hK i j))).P y x := by
  have hp1 : p y ≤ 1 :=
    (single_le_sum (fun i _ => (hp.2.1 i).le) (mem_univ y)).trans_eq hp.2.2.1
  have hden : r * p y ≤ 1 := (mul_le_of_le_one_right hp.1.le hp1).trans hr
  change d * p x ≤ p x * K x y / (r * p y)
  apply (le_div_iff₀ (mul_pos hp.1 (hp.2.1 y))).2
  calc
    _ ≤ d * p x := mul_le_of_le_one_right (mul_nonneg hd (hp.2.1 x).le) hden
    _ ≤ _ := by rw [mul_comm d]; exact mul_le_mul_of_nonneg_left (hK x y) (hp.2.1 x).le

private theorem expectation_shared_bounds
    (R : FinChain X) (p : X → ℝ) (hp : ∑ i, p i = 1)
    (d : ℝ) (hminor : ∀ y x, d * p x ≤ R.P y x)
    (f : X → ℝ) {l u : ℝ} (hf : ∀ x, l ≤ f x ∧ f x ≤ u) (y : X) :
    d * (∑ x, p x * f x) + (1 - d) * l ≤ R.expect f y ∧
      R.expect f y ≤ d * (∑ x, p x * f x) + (1 - d) * u := by
  let a (x : X) := R.P y x - d * p x
  have ha (x : X) : 0 ≤ a x := sub_nonneg.mpr (hminor y x)
  have hasum : ∑ x, a x = 1 - d := by
    simp only [a, sum_sub_distrib, ← mul_sum, R.row_sum, hp, mul_one]
  have he : R.expect f y = d * (∑ x, p x * f x) + ∑ x, a x * f x := by
    rw [FinChain.expect_apply, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    dsimp [a]
    ring
  rw [he, ← hasum, sum_mul, sum_mul]
  exact ⟨add_le_add le_rfl (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hf x).1 (ha x)),
    add_le_add le_rfl (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hf x).2 (ha x))⟩

private theorem exists_iterated_expectation_bounds [DecidableEq X]
    (R : FinChain X) (p : X → ℝ) (hp : ∑ i, p i = 1)
    (d : ℝ) (hminor : ∀ y x, d * p x ≤ R.P y x)
    (f : X → ℝ) {l u : ℝ} (hf : ∀ x, l ≤ f x ∧ f x ≤ u) (t : ℕ) :
    ∃ a b, b - a = (1 - d) ^ t * (u - l) ∧
      ∀ x, a ≤ R.expectN t f x ∧ R.expectN t f x ≤ b := by
  induction t with
  | zero =>
    exact ⟨l, u, by simp, by simpa using hf⟩
  | succ t ih =>
    obtain ⟨a, b, hab, ht⟩ := ih
    let m := d * ∑ x, p x * R.expectN t f x
    refine ⟨m + (1 - d) * a, m + (1 - d) * b, ?_, ?_⟩
    · calc
        _ = (1 - d) * (b - a) := by ring
        _ = _ := by rw [hab, pow_succ']; ring
    · intro x
      rw [FinChain.expectN_succ]
      exact expectation_shared_bounds R p hp d hminor (R.expectN t f) ht x

theorem positiveMatrix_power_density [DecidableEq X]
    (K : Matrix X X ℝ) {r : ℝ} {p : X → ℝ} (hp : IsPositiveMatrixEigenlaw K r p)
    (hK : ∀ i j, 0 ≤ K i j) (μ : X → ℝ) (t : ℕ) (y : X) :
    (μ ᵥ* K ^ t) y = r ^ t * p y *
      (positiveMatrixDensityReverse K hp hK).expectN t (fun x => μ x / p x) y := by
  let R := positiveMatrixDensityReverse K hp hK
  let f (x : X) := μ x / p x
  induction t generalizing y with
  | zero =>
    simp only [pow_zero, vecMul_one, one_mul, FinChain.expectN_zero]
    exact (mul_div_cancel₀ (μ y) (hp.2.1 y).ne').symm
  | succ t ih =>
    rw [pow_succ K, ← Matrix.vecMul_vecMul, Matrix.vecMul, dotProduct]
    simp_rw [ih]
    rw [FinChain.expectN_succ, FinChain.expect_apply, mul_sum]
    apply sum_congr rfl
    intro x _
    change (r ^ t * p x * R.expectN t f x) * K x y =
      r ^ (t + 1) * p y * ((p x * K x y / (r * p y)) * R.expectN t f x)
    rw [pow_succ r]
    field_simp [hp.1.ne', (hp.2.1 y).ne']

variable [DecidableEq X]

theorem normalizedPositiveMatrixPower_abs_sub_le
    (K : Matrix X X ℝ) {r d : ℝ} {p : X → ℝ} (hp : IsPositiveMatrixEigenlaw K r p)
    (hr : r ≤ 1) (hd : 0 < d) (hK : ∀ i j, d ≤ K i j)
    (μ : X → ℝ) (hμ₀ : ∀ x, 0 ≤ μ x) (hμ : ∑ x, μ x = 1)
    (t : ℕ) (ht : 0 < t) (y : X) :
    |normalizedPositiveMatrixStep (K ^ t) μ y - p y| ≤ p y * ((1 - d) ^ t / d ^ 2) := by
  let R := positiveMatrixDensityReverse K hp (fun i j => hd.le.trans (hK i j))
  let f (x : X) := μ x / p x
  have hminor (y x : X) : d * p x ≤ R.P y x :=
    positiveMatrixDensityReverse_minorizes K hp hr hd.le hK x y
  have hpfloor (x : X) : d ≤ p x := by
    calc
      d = ∑ y, p y * d := by rw [← sum_mul, hp.2.2.1, one_mul]
      _ ≤ ∑ y, p y * K y x := sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
        (hK y x) (hp.2.1 y).le
      _ = r * p x := hp.2.2.2 x
      _ ≤ _ := mul_le_of_le_one_left (hp.2.1 x).le hr
  have hf (x : X) : 0 ≤ f x ∧ f x ≤ 1 / d := by
    have hμ1 : μ x ≤ 1 :=
      (single_le_sum (fun j _ => hμ₀ j) (mem_univ x)).trans_eq hμ
    refine ⟨div_nonneg (hμ₀ x) (hp.2.1 x).le, ?_⟩
    calc
      _ ≤ 1 / p x := div_le_div_of_nonneg_right hμ1 (hp.2.1 x).le
      _ ≤ _ := one_div_le_one_div_of_le hd (hpfloor x)
  have hfmean : ∑ x, p x * f x = 1 := by
    calc
      _ = ∑ x, μ x := sum_congr rfl fun x _ => mul_div_cancel₀ _ (hp.2.1 x).ne'
      _ = 1 := hμ
  have hlower1 (x : X) : d ≤ R.expect f x := by
    have h := (expectation_shared_bounds R p hp.2.2.1 d hminor f hf x).1
    simpa only [hfmean, mul_one, mul_zero, add_zero] using h
  have hlower (x : X) : d ≤ R.expectN t f x := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
    rw [FinChain.expectN_succ']
    have h := R.expectN_mono n hlower1 x
    rw [R.expectN_const] at h
    exact h
  let g := R.expectN t f
  let m := ∑ x, p x * g x
  have hm : d ≤ m := by
    have h := sum_le_sum (fun x (_ : x ∈ univ) =>
      mul_le_mul_of_nonneg_left (hlower x) (hp.2.1 x).le)
    rwa [← sum_mul, hp.2.2.1, one_mul] at h
  have hmpos := hd.trans_le hm
  obtain ⟨a, b, hab, hbounds⟩ :=
    exists_iterated_expectation_bounds R p hp.2.2.1 d hminor f hf t
  have hma : a ≤ m := by
    have h := sum_le_sum (fun x (_ : x ∈ univ) =>
      mul_le_mul_of_nonneg_left (hbounds x).1 (hp.2.1 x).le)
    rwa [← sum_mul, hp.2.2.1, one_mul] at h
  have hmb : m ≤ b := by
    have h := sum_le_sum (fun x (_ : x ∈ univ) =>
      mul_le_mul_of_nonneg_left (hbounds x).2 (hp.2.1 x).le)
    rwa [← sum_mul, hp.2.2.1, one_mul] at h
  have hb₀ : 0 ≤ b - a := sub_nonneg.mpr (hma.trans hmb)
  have habs : |g y - m| ≤ b - a := abs_le.2
    ⟨by linarith [(hbounds y).1], by linarith [(hbounds y).2]⟩
  have he : normalizedPositiveMatrixStep (K ^ t) μ y = p y * (g y / m) := by
    unfold normalizedPositiveMatrixStep
    have hiden (x : X) : (∑ j, μ j * (K ^ t) j x) = r ^ t * p x * g x :=
      positiveMatrix_power_density K hp _ μ t x
    simp_rw [hiden, mul_assoc, ← mul_sum]
    change (r ^ t * (p y * g y)) / (r ^ t * m) = _
    field_simp [pow_ne_zero t hp.1.ne', hmpos.ne']
  rw [he]
  have heq : p y * (g y / m) - p y = p y * ((g y - m) / m) := by
    field_simp [hmpos.ne']
  rw [heq, abs_mul, abs_of_pos (hp.2.1 y), abs_div, abs_of_pos hmpos]
  apply mul_le_mul_of_nonneg_left _ (hp.2.1 y).le
  calc
    _ ≤ (b - a) / m := div_le_div_of_nonneg_right habs hmpos.le
    _ ≤ (b - a) / d := div_le_div_of_nonneg_left hb₀ hd hm
    _ = _ := by rw [hab]; ring

theorem normalizedPositiveMatrixPower_sum_abs_sub_le
    (K : Matrix X X ℝ) {r d : ℝ} {p : X → ℝ} (hp : IsPositiveMatrixEigenlaw K r p)
    (hr : r ≤ 1) (hd : 0 < d) (hK : ∀ i j, d ≤ K i j)
    (μ : X → ℝ) (hμ₀ : ∀ x, 0 ≤ μ x) (hμ : ∑ x, μ x = 1)
    (t : ℕ) (ht : 0 < t) :
    ∑ y, |normalizedPositiveMatrixStep (K ^ t) μ y - p y| ≤ (1 - d) ^ t / d ^ 2 := by
  calc
    _ ≤ ∑ y, p y * ((1 - d) ^ t / d ^ 2) := sum_le_sum fun y _ =>
      normalizedPositiveMatrixPower_abs_sub_le K hp hr hd hK μ hμ₀ hμ t ht y
    _ = _ := by rw [← sum_mul, hp.2.2.1, one_mul]

theorem tendsto_normalizedPositiveMatrixPower
    (K : Matrix X X ℝ) {r d : ℝ} {p : X → ℝ} (hp : IsPositiveMatrixEigenlaw K r p)
    (hr : r ≤ 1) (hd : 0 < d) (hd₁ : d < 1) (hK : ∀ i j, d ≤ K i j)
    (μ : X → ℝ) (hμ₀ : ∀ x, 0 ≤ μ x) (hμ : ∑ x, μ x = 1) :
    Tendsto (fun t : ℕ => normalizedPositiveMatrixStep (K ^ t) μ) atTop (𝓝 p) := by
  apply tendsto_pi_nhds.2
  intro y
  apply tendsto_iff_dist_tendsto_zero.2
  have hlim := ((tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hd₁.le)
    (by linarith : 1 - d < 1)).div_const (d ^ 2)).const_mul (p y)
  simp only [zero_div, mul_zero] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · exact Eventually.of_forall fun t => dist_nonneg
  · filter_upwards [eventually_ge_atTop 1] with t ht
    rw [Real.dist_eq]
    exact normalizedPositiveMatrixPower_abs_sub_le K hp hr hd hK μ hμ₀ hμ t
      (Nat.succ_le_iff.1 ht) y

end Rhone.MarkovChain
