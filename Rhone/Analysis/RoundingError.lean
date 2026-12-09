/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-! # Deterministic rounding-error accumulation, with an explicit absolute underflow allowance -/

@[expose] public section
noncomputable section
namespace Rhone.Analysis.RoundingError
open Finset

def gamma (n : Nat) (u : Real) : Real := (n : Real) * u / (1 - (n : Real) * u)

def budget (n : Nat) (u scale eta : Real) : Real :=
  (n : Real) * (u * scale + eta) / (1 - (n : Real) * u)

theorem budget_eq (n : Nat) (u scale eta : Real) :
    budget n u scale eta = gamma n u * scale + (n : Real) * eta / (1 - (n : Real) * u) := by
  simp only [budget, gamma, div_eq_mul_inv]
  ring

theorem budget_step (n : Nat) {u scale eta : Real} (hu : 0 ≤ u)
    (hs : 0 ≤ scale) (heta : 0 ≤ eta) (hn : ((n + 1 : Nat) : Real) * u < 1) :
    (1 + u) * budget n u scale eta + u * scale + eta ≤ budget (n + 1) u scale eta := by
  have hold : 0 < 1 - (n : Real) * u := by
    push_cast at hn
    nlinarith
  have hnew : 0 < 1 - ((n + 1 : Nat) : Real) * u := by linarith
  have heq : (1 + u) * budget n u scale eta + u * scale + eta =
      ((n + 1 : Nat) : Real) * (u * scale + eta) / (1 - (n : Real) * u) := by
    unfold budget
    push_cast
    field_simp [show 1 - u * (n : Real) ≠ 0 by nlinarith, ne_of_gt hold]
    ring
  rw [heq]
  unfold budget
  apply (div_le_div_iff₀ hold hnew).mpr
  have hnonneg : 0 ≤ ((n + 1 : Nat) : Real) * (u * scale + eta) := by positivity
  have hp := mul_nonneg hnonneg hu
  push_cast at hp ⊢
  nlinarith

theorem recurrence_bound (n : Nat) (error : Nat → Real) {u scale eta : Real}
    (hu : 0 ≤ u) (hs : 0 ≤ scale) (heta : 0 ≤ eta) (hn : (n : Real) * u < 1)
    (hzero : error 0 ≤ 0)
    (hstep : ∀ k, k < n → error (k + 1) ≤ (1 + u) * error k + u * scale + eta) :
    error n ≤ budget n u scale eta := by
  have hall : ∀ k, k ≤ n → error k ≤ budget k u scale eta := by
    intro k
    induction k with
    | zero =>
      intro _
      simpa [budget] using hzero
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hlocal := hstep k (by omega)
      have hku : ((k + 1 : Nat) : Real) * u < 1 := by
        apply lt_of_le_of_lt _ hn
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hu
      exact (hlocal.trans (by nlinarith)).trans (budget_step k hu hs heta hku)
  exact hall n le_rfl

theorem partial_sum_abs_le (f : Nat → Real) {k n : Nat} (hk : k ≤ n) :
    |∑ i ∈ range k, f i| ≤ ∑ i ∈ range n, |f i| := by
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum_of_subset_of_nonneg (range_mono hk) (fun i _ _ => abs_nonneg (f i))

theorem rounded_sum_bound (n : Nat) (f rounded : Nat → Real) {u eta : Real}
    (hu : 0 ≤ u) (heta : 0 ≤ eta) (hn : (n : Real) * u < 1) (hz : rounded 0 = 0)
    (hround : ∀ k, k < n →
      |rounded (k + 1) - (rounded k + f k)| ≤ u * |rounded k + f k| + eta) :
    |rounded n - ∑ i ∈ range n, f i| ≤ budget n u (∑ i ∈ range n, |f i|) eta := by
  let exactSum := fun k => ∑ i ∈ range k, f i
  let error := fun k => |rounded k - exactSum k|
  apply recurrence_bound n error hu (sum_nonneg (fun i _ => abs_nonneg (f i))) heta hn
  · simp [error, exactSum, hz]
  · intro k hk
    have hinput : |rounded k + f k| ≤ error k + ∑ i ∈ range n, |f i| := by
      have heq : rounded k + f k = (rounded k - exactSum k) + exactSum (k + 1) := by
        simp only [exactSum, sum_range_succ]
        ring
      rw [heq]
      exact (abs_add_le _ _).trans (add_le_add (le_refl _)
        (partial_sum_abs_le f (k := k + 1) (n := n) (by omega)))
    have htriangle := abs_sub_le (rounded (k + 1)) (rounded k + f k) (exactSum (k + 1))
    have hprevious : |rounded k + f k - exactSum (k + 1)| = error k := by
      congr 1
      simp only [exactSum, sum_range_succ]
      ring
    rw [hprevious] at htriangle
    have hlocal := hround k hk
    have hmul := mul_le_mul_of_nonneg_left hinput hu
    change |rounded (k + 1) - exactSum (k + 1)| ≤ _
    nlinarith

theorem positive_sum_relative (n : Nat) (f rounded : Nat → Real) {u : Real}
    (hu : 0 ≤ u) (hn : (n : Real) * u < 1) (hz : rounded 0 = 0)
    (hf : ∀ i, i < n → 0 ≤ f i)
    (hround : ∀ k, k < n →
      |rounded (k + 1) - (rounded k + f k)| ≤ u * |rounded k + f k|) :
    |rounded n - ∑ i ∈ range n, f i| ≤ gamma n u * ∑ i ∈ range n, f i := by
  have habs : (∑ i ∈ range n, |f i|) = ∑ i ∈ range n, f i := by
    apply sum_congr rfl
    intro i hi
    exact abs_of_nonneg (hf i (mem_range.mp hi))
  have h := rounded_sum_bound n f rounded hu (le_refl 0) hn hz
    (fun k hk => by simpa using hround k hk)
  simpa [habs, budget_eq] using h

theorem perturbation_product_bound (n : Nat) (delta : Nat → Real) {u : Real}
    (hu : 0 ≤ u) (hn : (n : Real) * u < 1)
    (hd : ∀ i, i < n → |delta i| ≤ u) :
    |(∏ i ∈ range n, (1 + delta i)) - 1| ≤ gamma n u := by
  let product := fun k => ∏ i ∈ range k, (1 + delta i)
  let error := fun k => |product k - 1|
  have h := recurrence_bound n error hu (by norm_num : (0 : Real) ≤ 1)
    (le_refl 0) hn (by simp [error, product]) (by
      intro k hk
      have hp : |product k| ≤ error k + 1 := by
        simpa [error] using abs_sub_le (product k) 1 0
      have he : 0 ≤ error k := abs_nonneg _
      have hm : |product k| * |delta k| ≤ (error k + 1) * u :=
        mul_le_mul hp (hd k hk) (abs_nonneg _) (by linarith)
      have heq : product (k + 1) - 1 = (product k - 1) + product k * delta k := by
        simp only [product, prod_range_succ]
        ring
      have ht := abs_add_le (product k - 1) (product k * delta k)
      rw [abs_mul] at ht
      change |product (k + 1) - 1| ≤ _
      rw [heq]
      dsimp only [error] at hm ⊢
      nlinarith)
  simpa [budget, gamma, error, product] using h

theorem product_narrowing_bound {a b narrowedA narrowedB u eta : Real}
    (hu : 0 ≤ u) (heta : 0 ≤ eta)
    (ha : |narrowedA - a| ≤ u * |a| + eta) (hb : |narrowedB - b| ≤ u * |b| + eta) :
    |narrowedA * narrowedB - a * b| ≤
      (2 * u + u ^ 2) * |a| * |b| + (1 + u) * eta * (|a| + |b|) + eta ^ 2 := by
  have heq : narrowedA * narrowedB - a * b =
      a * (narrowedB - b) + b * (narrowedA - a) + (narrowedA - a) * (narrowedB - b) := by ring
  rw [heq]
  calc
    |a * (narrowedB - b) + b * (narrowedA - a) + (narrowedA - a) * (narrowedB - b)| ≤
        |a| * |narrowedB - b| + |b| * |narrowedA - a| + |narrowedA - a| * |narrowedB - b| := by
      exact (abs_add_le _ _).trans (add_le_add
        (by simpa only [abs_mul] using abs_add_le (a * (narrowedB - b)) (b * (narrowedA - a)))
        (by rw [abs_mul]))
    _ ≤ |a| * (u * |b| + eta) + |b| * (u * |a| + eta) + (u * |a| + eta) * (u * |b| + eta) := by
      apply add_le_add
      · exact add_le_add (mul_le_mul_of_nonneg_left hb (abs_nonneg _))
          (mul_le_mul_of_nonneg_left ha (abs_nonneg _))
      · exact mul_le_mul ha hb (abs_nonneg _) (by positivity)
    _ = (2 * u + u ^ 2) * |a| * |b| + (1 + u) * eta * (|a| + |b|) + eta ^ 2 := by ring

theorem double_step_bound (n : Nat) (error : Nat → Real) {u scale eta : Real}
    (hu : 0 ≤ u) (hs : 0 ≤ scale) (heta : 0 ≤ eta) (hn : ((2 * n : Nat) : Real) * u < 1)
    (hz : error 0 ≤ 0)
    (hstep : ∀ k, k < n → error (k + 1) ≤
      (1 + u) * ((1 + u) * error k + u * scale + eta) + u * scale + eta) :
    error n ≤ budget (2 * n) u scale eta := by
  have hall : ∀ k, k ≤ n → error k ≤ budget (2 * k) u scale eta := by
    intro k
    induction k with
    | zero => exact fun _ => by simpa [budget] using hz
    | succ k ih =>
      intro hk
      have hp := ih (by omega)
      have h1 : ((2 * k + 1 : Nat) : Real) * u < 1 := by
        apply lt_of_le_of_lt _ hn
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show 2 * k + 1 ≤ 2 * n by omega)) hu
      have h2 : ((2 * k + 1 + 1 : Nat) : Real) * u < 1 := by
        apply lt_of_le_of_lt _ hn
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast (show 2 * k + 1 + 1 ≤ 2 * n by omega)) hu
      have hb1 := budget_step (2 * k) hu hs heta h1
      have hb2 := budget_step (2 * k + 1) hu hs heta h2
      have hm1 := mul_le_mul_of_nonneg_left hp (by linarith : 0 ≤ 1 + u)
      have hm2 := mul_le_mul_of_nonneg_left (show
          (1 + u) * error k + u * scale + eta ≤ budget (2 * k + 1) u scale eta by linarith)
        (by linarith : 0 ≤ 1 + u)
      have hlocal := hstep k (by omega)
      have hfinal : error (k + 1) ≤ budget (2 * k + 1 + 1) u scale eta := by linarith
      simpa only [Nat.mul_succ, Nat.add_assoc] using hfinal
  exact hall n le_rfl

theorem rounded_dot_bound (n : Nat) (a b product rounded : Nat → Real) {u eta : Real}
    (hu : 0 ≤ u) (heta : 0 ≤ eta) (hn : ((2 * n : Nat) : Real) * u < 1)
    (hz : rounded 0 = 0)
    (hmul : ∀ k, k < n → |product k - a k * b k| ≤ u * |a k * b k| + eta)
    (hadd : ∀ k, k < n → |rounded (k + 1) - (rounded k + product k)| ≤
      u * |rounded k + product k| + eta) :
    |rounded n - ∑ i ∈ range n, a i * b i| ≤
      budget (2 * n) u (∑ i ∈ range n, |a i * b i|) eta := by
  let scale := ∑ i ∈ range n, |a i * b i|
  let exactSum := fun k => ∑ i ∈ range k, a i * b i
  let error := fun k => |rounded k - exactSum k|
  apply double_step_bound n error hu (sum_nonneg (fun i _ => abs_nonneg _)) heta hn
    (by simp [error, exactSum, hz])
  intro k hk
  let pe := |product k - a k * b k|
  have he : 0 ≤ error k := abs_nonneg _
  have hab : |a k * b k| ≤ scale := by
    dsimp only [scale]
    exact single_le_sum (fun i _ => abs_nonneg (a i * b i)) (mem_range.mpr hk)
  have hp : pe ≤ u * scale + eta :=
    (hmul k hk).trans (add_le_add (mul_le_mul_of_nonneg_left hab hu) (le_refl eta))
  have hpair : |rounded k + product k - exactSum (k + 1)| ≤ error k + pe := by
    have heq : rounded k + product k - exactSum (k + 1) =
        (rounded k - exactSum k) + (product k - a k * b k) := by
      simp only [exactSum, sum_range_succ]
      ring
    rw [heq]
    exact abs_add_le _ _
  have hinput : |rounded k + product k| ≤ error k + pe + scale := by
    have htriangle := abs_sub_le (rounded k + product k) (exactSum (k + 1)) 0
    have hprefix := partial_sum_abs_le (fun i => a i * b i) (k := k + 1) (n := n) (by omega)
    simp only [sub_zero] at htriangle
    dsimp only [exactSum] at hpair
    dsimp only [exactSum] at htriangle
    linarith
  have htriangle := abs_sub_le (rounded (k + 1)) (rounded k + product k) (exactSum (k + 1))
  have hlocal := hadd k hk
  have hinputMul := mul_le_mul_of_nonneg_left hinput hu
  have hmid : error k + pe ≤ (1 + u) * error k + u * scale + eta := by
    nlinarith [mul_nonneg hu he]
  have hmidMul := mul_le_mul_of_nonneg_left hmid (by linarith : 0 ≤ 1 + u)
  change |rounded (k + 1) - exactSum (k + 1)| ≤ _
  nlinarith

theorem budget_mono_scale (n : Nat) {u eta lower upper : Real}
    (hu : 0 ≤ u) (hn : (n : Real) * u < 1) (hs : lower ≤ upper) :
    budget n u lower eta ≤ budget n u upper eta := by
  unfold budget
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hs hu) (le_refl eta)) (Nat.cast_nonneg n))
    (by linarith)

theorem rounded_dot_max_bound (n : Nat) (a b product rounded : Nat → Real)
    {u eta rowMax colMax : Real} (hu : 0 ≤ u) (heta : 0 ≤ eta)
    (hR : 0 ≤ rowMax) (_hC : 0 ≤ colMax) (hn : ((2 * n : Nat) : Real) * u < 1)
    (hz : rounded 0 = 0)
    (hA : ∀ k, k < n → |a k| ≤ rowMax) (hB : ∀ k, k < n → |b k| ≤ colMax)
    (hmul : ∀ k, k < n → |product k - a k * b k| ≤ u * |a k * b k| + eta)
    (hadd : ∀ k, k < n → |rounded (k + 1) - (rounded k + product k)| ≤
      u * |rounded k + product k| + eta) :
    |rounded n - ∑ i ∈ range n, a i * b i| ≤
      gamma (2 * n) u * ((n : Real) * rowMax * colMax) +
        ((2 * n : Nat) : Real) * eta / (1 - ((2 * n : Nat) : Real) * u) := by
  have hscale : (∑ i ∈ range n, |a i * b i|) ≤ (n : Real) * rowMax * colMax := by
    calc
      _ ≤ ∑ _ ∈ range n, rowMax * colMax := by
        apply sum_le_sum
        intro i hi
        rw [abs_mul]
        exact mul_le_mul (hA i (mem_range.mp hi)) (hB i (mem_range.mp hi)) (abs_nonneg _) hR
      _ = _ := by simp [mul_assoc]
  have h := (rounded_dot_bound n a b product rounded hu heta hn hz hmul hadd).trans
    (budget_mono_scale (2 * n) hu hn hscale)
  simpa only [budget_eq] using h

theorem narrowed_dot_input_bound (n : Nat) (a b narrowedA narrowedB : Nat → Real)
    {u eta rowMax colMax : Real} (hu : 0 ≤ u) (heta : 0 ≤ eta)
    (hR : 0 ≤ rowMax) (_hC : 0 ≤ colMax)
    (hA : ∀ k, k < n → |a k| ≤ rowMax) (hB : ∀ k, k < n → |b k| ≤ colMax)
    (ha : ∀ k, k < n → |narrowedA k - a k| ≤ u * |a k| + eta)
    (hb : ∀ k, k < n → |narrowedB k - b k| ≤ u * |b k| + eta) :
    |(∑ i ∈ range n, narrowedA i * narrowedB i) - (∑ i ∈ range n, a i * b i)| ≤
      (n : Real) * ((2 * u + u ^ 2) * rowMax * colMax +
        (1 + u) * eta * (rowMax + colMax) + eta ^ 2) := by
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ ∈ range n,
        ((2 * u + u ^ 2) * rowMax * colMax + (1 + u) * eta * (rowMax + colMax) + eta ^ 2) := by
      apply sum_le_sum
      intro i hi
      have hi' := mem_range.mp hi
      have hlocal := product_narrowing_bound hu heta (ha i hi') (hb i hi')
      have hprod := mul_le_mul (hA i hi') (hB i hi') (abs_nonneg _) hR
      have hprod' := mul_le_mul_of_nonneg_left hprod
        (by positivity : 0 ≤ 2 * u + u ^ 2)
      have hlinear := mul_le_mul_of_nonneg_left (add_le_add (hA i hi') (hB i hi'))
        (by positivity : 0 ≤ (1 + u) * eta)
      nlinarith
    _ = _ := by simp

theorem partial_product_abs_le (n : Nat) (a : Nat → Real) {bound : Real}
    (ha : ∀ i, i < n → |a i| ≤ bound) {k : Nat} (hk : k ≤ n) :
    |∏ i ∈ range k, a i| ≤ bound ^ k := by
  rw [abs_prod]
  calc
    _ ≤ ∏ _ ∈ range k, bound := prod_le_prod₀ (fun i _ => abs_nonneg _)
      (fun i hi => ha i (lt_of_lt_of_le (mem_range.mp hi) hk))
    _ = _ := by simp

theorem rounded_product_absolute_bound (n : Nat) (a rounded : Nat → Real)
    {u eta bound : Real} (hu : 0 ≤ u) (heta : 0 ≤ eta) (hB : 1 ≤ bound)
    (hn : (n : Real) * u < 1) (hz : rounded 0 = 1)
    (ha : ∀ i, i < n → |a i| ≤ bound)
    (hround : ∀ k, k < n → |rounded (k + 1) - rounded k * a k| ≤ u * |rounded k * a k| + eta) :
    |rounded n - ∏ i ∈ range n, a i| ≤ bound ^ n * budget n u 1 eta := by
  let exactProduct := fun k => ∏ i ∈ range k, a i
  let error := fun k => |rounded k - exactProduct k|
  have hB0 : 0 ≤ bound := by linarith
  have hall : ∀ k, k ≤ n → error k ≤ bound ^ k * budget k u 1 eta := by
    intro k
    induction k with
    | zero => exact fun _ => by simp [error, exactProduct, hz, budget]
    | succ k ih =>
      intro hk
      have hk' : k < n := by omega
      have hp := ih (by omega)
      have hexact := partial_product_abs_le n a ha (k := k) (by omega)
      have hcomputed : |rounded k| ≤ error k + bound ^ k := by
        have ht := abs_sub_le (rounded k) (exactProduct k) 0
        simp only [sub_zero] at ht
        exact ht.trans (add_le_add (le_refl _) hexact)
      have hproductError : |rounded k * a k - exactProduct (k + 1)| ≤ bound * error k := by
        have heq : rounded k * a k - exactProduct (k + 1) = (rounded k - exactProduct k) * a k := by
          simp only [exactProduct, prod_range_succ]
          ring
        rw [heq, abs_mul]
        simpa only [mul_comm, error] using mul_le_mul_of_nonneg_left (ha k hk')
          (abs_nonneg (rounded k - exactProduct k))
      have hinput : |rounded k * a k| ≤ bound * (error k + bound ^ k) := by
        rw [abs_mul]
        simpa only [mul_comm] using mul_le_mul hcomputed (ha k hk') (abs_nonneg _) (by positivity)
      have htriangle := abs_sub_le (rounded (k + 1)) (rounded k * a k) (exactProduct (k + 1))
      have hlocal := hround k hk'
      have hinputMul := mul_le_mul_of_nonneg_left hinput hu
      have herror : error (k + 1) ≤ (1 + u) * bound * error k + u * bound ^ (k + 1) + eta := by
        rw [pow_succ]
        dsimp only [error] at htriangle ⊢
        nlinarith
      have hku : ((k + 1 : Nat) : Real) * u < 1 := by
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hu) hn
      have hbudget := budget_step k hu (by norm_num : (0 : Real) ≤ 1) heta hku
      have hscaled := mul_le_mul_of_nonneg_left hbudget (pow_nonneg hB0 (k + 1))
      have hpScaled := mul_le_mul_of_nonneg_left hp (show 0 ≤ (1 + u) * bound by positivity)
      have hetaScaled : eta ≤ bound ^ (k + 1) * eta := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (one_le_pow₀ hB) heta
      rw [pow_succ] at hscaled hetaScaled
      change error (k + 1) ≤ _
      rw [pow_succ] at herror ⊢
      nlinarith
  exact hall n le_rfl

end Rhone.Analysis.RoundingError
