/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Statistics.EValues.PossibilitySandwich
public import Rhone.Statistics.Identifiability.GenicSfs.SfsSeparator
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Tactic

/-! # Unconditional DFE resolution floor from the genic PRF SFS and independent Poisson counts -/

@[expose] public section

open scoped BigOperators
open MeasureTheory
open Rhone.Statistics.DependenceBudget
open Rhone.Statistics.Identifiability

namespace Rhone.Statistics.EValues

section GenicKernelAnalytic

noncomputable def genicKernel (a x : ℝ) : ℝ :=
  if a = 0 then 1 - x else (1 - Real.exp (-a * (1 - x))) / (1 - Real.exp (-a))

theorem genicPrfBin_eq_integral_genicKernel (a : ℝ) (n i : ℕ) :
    genicPrfBin a n i =
      (n.choose i : ℝ) *
        ∫ x in (0 : ℝ)..1, x ^ (i - 1) * (1 - x) ^ (n - i - 1) * genicKernel a x := rfl

noncomputable def expRem (N : ℕ) (z : ℝ) : ℝ :=
  Real.exp z - ∑ j ∈ Finset.range N, z ^ j / (j.factorial : ℝ)

noncomputable def dfeTau (m : ℕ) (a : ℝ) : ℝ :=
  if a = 0 then 0 else a ^ m / ((m.factorial : ℝ) * (Real.exp a - 1))

noncomputable def genicKernelRem (k : ℕ) (a x : ℝ) : ℝ :=
  if a = 0 then 0 else (expRem (k + 2) (a * x) - x * expRem (k + 2) a) / (Real.exp a - 1)

private theorem exp_sub_one_ne_zero {a : ℝ} (ha : a ≠ 0) : Real.exp a - 1 ≠ 0 := by
  intro h
  have h1 : Real.exp a = 1 := sub_eq_zero.mp h
  exact ha (Real.exp_injective (h1.trans Real.exp_zero.symm))

private theorem one_sub_exp_neg_ne_zero {a : ℝ} (ha : a ≠ 0) : 1 - Real.exp (-a) ≠ 0 := by
  intro h
  have h1 : Real.exp (-a) = 1 := (sub_eq_zero.mp h).symm
  have h2 : -a = 0 := Real.exp_injective (h1.trans Real.exp_zero.symm)
  exact ha (neg_eq_zero.mp h2)

theorem genicKernel_eq_div_exp_sub_one {a : ℝ} (ha : a ≠ 0) (x : ℝ) :
    genicKernel a x = (Real.exp a - Real.exp (a * x)) / (Real.exp a - 1) := by
  unfold genicKernel
  simp only [ha, ↓reduceIte]
  have hd1 : 1 - Real.exp (-a) ≠ 0 := one_sub_exp_neg_ne_zero ha
  have hd2 : Real.exp a - 1 ≠ 0 := exp_sub_one_ne_zero ha
  rw [div_eq_div_iff hd1 hd2]
  have h1 : Real.exp (-a * (1 - x)) * Real.exp a = Real.exp (a * x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h2 : Real.exp (-a) * Real.exp a = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h3 : Real.exp (a * x) * Real.exp (-a) = Real.exp (-a * (1 - x)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    (1 - Real.exp (-a * (1 - x))) * (Real.exp a - 1)
        = Real.exp a - 1 - Real.exp (-a * (1 - x)) * Real.exp a + Real.exp (-a * (1 - x)) := by
          ring
    _ = Real.exp a - 1 - Real.exp (a * x) + Real.exp (a * x) * Real.exp (-a) := by
          rw [h1, h3]
    _ = Real.exp a - Real.exp (a * x) - (Real.exp a - Real.exp (a * x)) * Real.exp (-a) := by
          have h4 : Real.exp a * Real.exp (-a) = 1 := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          linarith
    _ = (Real.exp a - Real.exp (a * x)) * (1 - Real.exp (-a)) := by ring

private theorem sum_range_add_two (k : ℕ) (z : ℝ) :
    ∑ j ∈ Finset.range (k + 2), z ^ j / (j.factorial : ℝ) =
      1 + z + ∑ m ∈ Finset.Icc 2 (k + 1), z ^ m / (m.factorial : ℝ) := by
  have hsplit : Finset.range (k + 2) = {0, 1} ∪ Finset.Icc 2 (k + 1) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_Icc]
    omega
  have hdisj : Disjoint ({0, 1} : Finset ℕ) (Finset.Icc 2 (k + 1)) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj1
    simp only [Finset.mem_Icc] at hj2
    omega
  rw [hsplit, Finset.sum_union hdisj, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
  simp

theorem genicKernel_taylor_decomp (k : ℕ) (a x : ℝ) :
    genicKernel a x =
      (1 - x) - ∑ m ∈ Finset.Icc 2 (k + 1), dfeTau m a * (x ^ m - x) -
        genicKernelRem k a x := by
  by_cases ha : a = 0
  · subst ha
    simp [genicKernel, dfeTau, genicKernelRem]
  · rw [genicKernel_eq_div_exp_sub_one ha x]
    have hd : Real.exp a - 1 ≠ 0 := exp_sub_one_ne_zero ha
    have hsum_tau :
        ∑ m ∈ Finset.Icc 2 (k + 1), dfeTau m a * (x ^ m - x) =
          (∑ m ∈ Finset.Icc 2 (k + 1), (a ^ m / (m.factorial : ℝ)) * (x ^ m - x)) /
            (Real.exp a - 1) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro m _
      simp only [dfeTau, ha, ↓reduceIte]
      have hfm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      field_simp [hd, hfm]
    have hax :
        Real.exp (a * x) =
          1 + a * x + (∑ m ∈ Finset.Icc 2 (k + 1), (a * x) ^ m / (m.factorial : ℝ)) +
            expRem (k + 2) (a * x) := by
      unfold expRem
      rw [sum_range_add_two]
      ring
    have ha_exp :
        Real.exp a =
          1 + a + (∑ m ∈ Finset.Icc 2 (k + 1), a ^ m / (m.factorial : ℝ)) +
            expRem (k + 2) a := by
      unfold expRem
      rw [sum_range_add_two]
      ring
    have hdiff_sum :
        (∑ m ∈ Finset.Icc 2 (k + 1), (a * x) ^ m / (m.factorial : ℝ)) -
          x * (∑ m ∈ Finset.Icc 2 (k + 1), a ^ m / (m.factorial : ℝ)) =
          ∑ m ∈ Finset.Icc 2 (k + 1), (a ^ m / (m.factorial : ℝ)) * (x ^ m - x) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro m _
      rw [mul_pow]
      ring
    rw [hsum_tau]
    simp only [genicKernelRem, ha, ↓reduceIte]
    have hnum :
        Real.exp a - Real.exp (a * x) =
          (1 - x) * (Real.exp a - 1) -
            (∑ m ∈ Finset.Icc 2 (k + 1), (a ^ m / (m.factorial : ℝ)) * (x ^ m - x)) -
            (expRem (k + 2) (a * x) - x * expRem (k + 2) a) := by
      rw [← hdiff_sum, hax, ha_exp]
      ring
    rw [hnum]
    field_simp [hd]

theorem abs_div_exp_sub_one_le {A a : ℝ} (hA : 0 ≤ A) (ha : |a| ≤ A) (ha0 : a ≠ 0) :
    |a| / |Real.exp a - 1| ≤ 1 + A := by
  rcases lt_or_gt_of_ne ha0 with hneg | hpos
  · let y : ℝ := -a
    have hy : 0 < y := neg_pos.mpr hneg
    have hya : y ≤ A := by
      have : |a| = y := abs_of_neg hneg
      linarith
    have hexp_lt : Real.exp a < 1 := Real.exp_lt_one_iff.mpr hneg
    have hden_pos : 0 < 1 - Real.exp (-y) := by
      have : -y = a := neg_neg a
      rw [this]
      linarith
    have h1y : 1 + y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
    have hmul : (1 + y) * Real.exp (-y) ≤ 1 := by
      have h := mul_le_mul_of_nonneg_right h1y (Real.exp_pos (-y)).le
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
    have hkey : y ≤ (1 + y) * (1 - Real.exp (-y)) := by linarith
    have habs_a : |a| = y := abs_of_neg hneg
    have habs_den : |Real.exp a - 1| = 1 - Real.exp (-y) := by
      rw [abs_of_neg (sub_neg.mpr hexp_lt)]
      have : -y = a := neg_neg a
      rw [this]
      ring
    rw [habs_a, habs_den]
    exact ((div_le_iff₀ hden_pos).mpr hkey).trans (by linarith)
  · have hexp_ge : 1 + a ≤ Real.exp a := by linarith [Real.add_one_le_exp a]
    have hden_pos : 0 < Real.exp a - 1 := by linarith
    rw [abs_of_pos hpos, abs_of_pos hden_pos]
    have hle1 : a / (Real.exp a - 1) ≤ 1 := (div_le_one hden_pos).mpr (by linarith)
    linarith

private theorem hasSum_real_exp (z : ℝ) :
    HasSum (fun n : ℕ => z ^ n / (n.factorial : ℝ)) (Real.exp z) := by
  have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) z
  rwa [← Real.exp_eq_exp_ℝ] at h

theorem hasSum_expRem (N : ℕ) (z : ℝ) :
    HasSum (fun m : ℕ => z ^ (m + N) / ((m + N).factorial : ℝ)) (expRem N z) := by
  have h := hasSum_real_exp z
  have heq :
      Real.exp z = expRem N z + ∑ j ∈ Finset.range N, z ^ j / (j.factorial : ℝ) := by
    unfold expRem
    ring
  rw [heq] at h
  exact (hasSum_nat_add_iff N).mpr h

theorem abs_pow_succ_sub_self_le {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (r : ℕ) :
    |x ^ (r + 1) - x| ≤ x * (1 - x) * (r : ℝ) := by
  have hgeom : 1 - x ^ r = (1 - x) * ∑ j ∈ Finset.range r, x ^ j := by
    induction r with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ← ih, pow_succ]
      ring
  have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.range r, x ^ j :=
    Finset.sum_nonneg fun j _ => pow_nonneg hx.1 j
  have hsum_le : ∑ j ∈ Finset.range r, x ^ j ≤ (r : ℝ) := by
    calc
      ∑ j ∈ Finset.range r, x ^ j ≤ ∑ _j ∈ Finset.range r, (1 : ℝ) :=
        Finset.sum_le_sum fun j _ => pow_le_one₀ hx.1 hx.2
      _ = (r : ℝ) := by simp
  have hdiff : x - x ^ (r + 1) = x * (1 - x) * ∑ j ∈ Finset.range r, x ^ j := by
    rw [pow_succ']
    calc
      x - x * x ^ r = x * (1 - x ^ r) := by ring
      _ = x * ((1 - x) * ∑ j ∈ Finset.range r, x ^ j) := by rw [hgeom]
      _ = x * (1 - x) * ∑ j ∈ Finset.range r, x ^ j := by ring
  have hnonneg : 0 ≤ x - x ^ (r + 1) := by
    rw [hdiff]
    exact mul_nonneg (mul_nonneg hx.1 (sub_nonneg.mpr hx.2)) hsum_nonneg
  have habs : |x ^ (r + 1) - x| = x - x ^ (r + 1) := by
    rw [abs_sub_comm, abs_of_nonneg hnonneg]
  rw [habs, hdiff]
  exact mul_le_mul_of_nonneg_left hsum_le (mul_nonneg hx.1 (sub_nonneg.mpr hx.2))

theorem abs_genicKernelRem_le {A a x : ℝ} (hA : 0 < A) (ha : |a| ≤ A)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    |genicKernelRem k a x| ≤
      x * (1 - x) * ((1 + A) * A ^ (k + 1) * Real.exp A / ((k + 1).factorial : ℝ)) := by
  by_cases ha0 : a = 0
  · subst ha0
    simp only [genicKernelRem, ↓reduceIte, abs_zero]
    have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
    have hxx : 0 ≤ x * (1 - x) := mul_nonneg hx.1 h1x
    positivity
  · have hsum_ax := hasSum_expRem (k + 2) (a * x)
    have hsum_a := (hasSum_expRem (k + 2) a).mul_left x
    have hsum_num :
        HasSum
          (fun m : ℕ =>
            (a ^ (m + (k + 2)) / ((m + (k + 2)).factorial : ℝ)) * (x ^ (m + (k + 2)) - x))
          (expRem (k + 2) (a * x) - x * expRem (k + 2) a) := by
      convert hsum_ax.sub hsum_a using 1
      ext m
      rw [mul_pow]
      ring
    have hsum_dom :
        HasSum
          (fun m : ℕ =>
            |a| * (x * (1 - x)) * (A ^ (m + (k + 1)) / ((m + (k + 1)).factorial : ℝ)))
          (|a| * (x * (1 - x)) * expRem (k + 1) A) :=
      (hasSum_expRem (k + 1) A).mul_left (|a| * (x * (1 - x)))
    have hterm_le :
        ∀ m : ℕ,
          |(a ^ (m + (k + 2)) / ((m + (k + 2)).factorial : ℝ)) * (x ^ (m + (k + 2)) - x)| ≤
            |a| * (x * (1 - x)) * (A ^ (m + (k + 1)) / ((m + (k + 1)).factorial : ℝ)) := by
      intro m
      have hfac_pos : (0 : ℝ) < ((m + (k + 2)).factorial : ℝ) :=
        Nat.cast_pos.mpr (Nat.factorial_pos (m + (k + 2)))
      rw [abs_mul, abs_div, abs_pow, abs_of_pos hfac_pos]
      have hpow_split : |a| ^ (m + (k + 2)) = |a| * |a| ^ (m + (k + 1)) := by
        have heq : m + (k + 2) = (m + (k + 1)) + 1 := by omega
        rw [heq, pow_succ']
      have hpow_le : |a| ^ (m + (k + 1)) ≤ A ^ (m + (k + 1)) :=
        pow_le_pow_left₀ (abs_nonneg a) ha (m + (k + 1))
      have hx_le : |x ^ (m + (k + 2)) - x| ≤ x * (1 - x) * ((m + (k + 1) : ℕ) : ℝ) := by
        have hmk : m + (k + 2) = m + (k + 1) + 1 := by omega
        rw [hmk]
        exact abs_pow_succ_sub_self_le hx (m + (k + 1))
      have hfac_eq :
          ((m + (k + 2)).factorial : ℝ) =
            ((m + (k + 2) : ℕ) : ℝ) * ((m + (k + 1)).factorial : ℝ) := by
        have heq : m + (k + 2) = (m + (k + 1)) + 1 := by omega
        rw [heq, Nat.factorial_succ]
        push_cast
        ring
      have hratio : ((m + (k + 1) : ℕ) : ℝ) / ((m + (k + 2) : ℕ) : ℝ) ≤ 1 := by
        have hpos : (0 : ℝ) < ((m + (k + 2) : ℕ) : ℝ) := by positivity
        rw [div_le_one hpos]
        exact_mod_cast (by omega : m + (k + 1) ≤ m + (k + 2))
      have hxx : 0 ≤ x * (1 - x) := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
      have hstep1 :
          (|a| ^ (m + (k + 2)) / ((m + (k + 2)).factorial : ℝ)) * |x ^ (m + (k + 2)) - x| ≤
            (|a| * A ^ (m + (k + 1)) / ((m + (k + 2)).factorial : ℝ)) *
              (x * (1 - x) * ((m + (k + 1) : ℕ) : ℝ)) := by
        rw [hpow_split]
        gcongr
      have hstep2 :
          (|a| * A ^ (m + (k + 1)) / ((m + (k + 2)).factorial : ℝ)) *
              (x * (1 - x) * ((m + (k + 1) : ℕ) : ℝ)) =
            |a| * (x * (1 - x)) * (A ^ (m + (k + 1)) / ((m + (k + 1)).factorial : ℝ)) *
              (((m + (k + 1) : ℕ) : ℝ) / ((m + (k + 2) : ℕ) : ℝ)) := by
        rw [hfac_eq]
        have hne1 : ((m + (k + 2) : ℕ) : ℝ) ≠ 0 := by positivity
        have hne2 : ((m + (k + 1)).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        field_simp [hne1, hne2]
      rw [hstep2] at hstep1
      have hnonneg :
          0 ≤ |a| * (x * (1 - x)) * (A ^ (m + (k + 1)) / ((m + (k + 1)).factorial : ℝ)) := by
        positivity
      calc
        (|a| ^ (m + (k + 2)) / ((m + (k + 2)).factorial : ℝ)) * |x ^ (m + (k + 2)) - x|
            ≤ |a| * (x * (1 - x)) * (A ^ (m + (k + 1)) / ((m + (k + 1)).factorial : ℝ)) *
                (((m + (k + 1) : ℕ) : ℝ) / ((m + (k + 2) : ℕ) : ℝ)) := hstep1
        _ ≤ |a| * (x * (1 - x)) * (A ^ (m + (k + 1)) / ((m + (k + 1)).factorial : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left hratio hnonneg
        _ = |a| * (x * (1 - x)) * (A ^ (m + (k + 1)) / ((m + (k + 1)).factorial : ℝ)) :=
          mul_one _
    have hnorm_sum :
        Summable (fun m : ℕ =>
          |(a ^ (m + (k + 2)) / ((m + (k + 2)).factorial : ℝ)) * (x ^ (m + (k + 2)) - x)|) :=
      Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hterm_le hsum_dom.summable
    have hnum_bound :
        |expRem (k + 2) (a * x) - x * expRem (k + 2) a| ≤
          |a| * (x * (1 - x)) * expRem (k + 1) A := by
      have hnorm_sum' :
          Summable (fun m : ℕ =>
            ‖(a ^ (m + (k + 2)) / ((m + (k + 2)).factorial : ℝ)) * (x ^ (m + (k + 2)) - x)‖) := by
        simpa only [Real.norm_eq_abs] using hnorm_sum
      have h1 :
          |expRem (k + 2) (a * x) - x * expRem (k + 2) a| ≤
            ∑' m : ℕ,
              |(a ^ (m + (k + 2)) / ((m + (k + 2)).factorial : ℝ)) *
                (x ^ (m + (k + 2)) - x)| := by
        have h := norm_tsum_le_tsum_norm hnorm_sum'
        rw [hsum_num.tsum_eq] at h
        simpa only [Real.norm_eq_abs] using h
      have h2 :
          (∑' m : ℕ,
              |(a ^ (m + (k + 2)) / ((m + (k + 2)).factorial : ℝ)) *
                (x ^ (m + (k + 2)) - x)|) ≤
            |a| * (x * (1 - x)) * expRem (k + 1) A := by
        rw [← hsum_dom.tsum_eq]
        exact hnorm_sum.tsum_le_tsum hterm_le hsum_dom.summable
      exact h1.trans h2
    have hexpA :
        expRem (k + 1) A ≤ (A ^ (k + 1) / ((k + 1).factorial : ℝ)) * Real.exp A := by
      have h := exp_sub_taylor_abs_le hA.le (by rw [abs_of_pos hA]) k
      rw [abs_of_pos hA] at h
      exact (le_abs_self (expRem (k + 1) A)).trans h
    have hden_pos : 0 < |Real.exp a - 1| := abs_pos.mpr (exp_sub_one_ne_zero ha0)
    have hratio_a := abs_div_exp_sub_one_le hA.le ha ha0
    have hxx : 0 ≤ x * (1 - x) := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
    have hCnonneg : 0 ≤ (A ^ (k + 1) / ((k + 1).factorial : ℝ)) * Real.exp A := by positivity
    simp only [genicKernelRem, ha0, ↓reduceIte, abs_div]
    calc
      |expRem (k + 2) (a * x) - x * expRem (k + 2) a| / |Real.exp a - 1|
          ≤ (|a| * (x * (1 - x)) * expRem (k + 1) A) / |Real.exp a - 1| :=
            div_le_div_of_nonneg_right hnum_bound hden_pos.le
      _ ≤ (|a| * (x * (1 - x)) * ((A ^ (k + 1) / ((k + 1).factorial : ℝ)) * Real.exp A)) /
            |Real.exp a - 1| :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hexpA (mul_nonneg (abs_nonneg a) hxx)) hden_pos.le
      _ = (|a| / |Real.exp a - 1|) *
            (x * (1 - x) * ((A ^ (k + 1) / ((k + 1).factorial : ℝ)) * Real.exp A)) := by ring
      _ ≤ (1 + A) *
            (x * (1 - x) * ((A ^ (k + 1) / ((k + 1).factorial : ℝ)) * Real.exp A)) :=
            mul_le_mul_of_nonneg_right hratio_a (mul_nonneg hxx hCnonneg)
      _ = x * (1 - x) * ((1 + A) * A ^ (k + 1) * Real.exp A / ((k + 1).factorial : ℝ)) := by
            ring

private theorem integral_exp_mul (a u v : ℝ) (ha : a ≠ 0) :
    (∫ y in u..v, Real.exp (a * y)) = (Real.exp (a * v) - Real.exp (a * u)) / a := by
  have h : (fun y : ℝ => Real.exp (a * y)) = fun y => Real.exp (a * y + 0) := by
    ext y; simp
  rw [h, intervalIntegral.integral_comp_mul_add Real.exp ha, integral_exp]
  simp [div_eq_mul_inv, mul_comm]

theorem genicKernel_eq_integral_ratio (a x : ℝ) :
    genicKernel a x =
      (∫ y in x..1, Real.exp (a * y)) / (∫ y in (0 : ℝ)..1, Real.exp (a * y)) := by
  by_cases ha : a = 0
  · subst ha
    simp [genicKernel]
  · rw [genicKernel_eq_div_exp_sub_one ha x, integral_exp_mul a x 1 ha,
      integral_exp_mul a 0 1 ha]
    simp only [mul_one, mul_zero, Real.exp_zero]
    rw [div_div_div_cancel_right₀ ha]

private theorem integral_exp_mul_pos (a : ℝ) :
    0 < ∫ y in (0 : ℝ)..1, Real.exp (a * y) := by
  have hcont : Continuous (fun y : ℝ => Real.exp (a * y)) := by fun_prop
  have hmin : ∀ y ∈ Set.Icc (0 : ℝ) 1, Real.exp (-|a|) ≤ Real.exp (a * y) := by
    intro y hy
    apply Real.exp_le_exp.mpr
    have h1 : -|a| ≤ a := neg_abs_le a
    have h2 : -|a| ≤ a * y := by
      by_cases ha : 0 ≤ a
      · have : 0 ≤ a * y := mul_nonneg ha hy.1
        linarith [abs_nonneg a]
      · push Not at ha
        have hya : a * 1 ≤ a * y := mul_le_mul_of_nonpos_left hy.2 ha.le
        linarith [abs_of_neg ha]
    exact h2
  have hle :
      (∫ _y in (0 : ℝ)..1, Real.exp (-|a|)) ≤ ∫ y in (0 : ℝ)..1, Real.exp (a * y) :=
    intervalIntegral.integral_mono_on (by norm_num)
      intervalIntegrable_const (hcont.intervalIntegrable 0 1) hmin
  have hconst : (∫ _y in (0 : ℝ)..1, Real.exp (-|a|)) = Real.exp (-|a|) := by simp
  rw [hconst] at hle
  exact (Real.exp_pos (-|a|)).trans_le hle

theorem genicKernel_mono {a b x : ℝ} (hab : a ≤ b) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    genicKernel a x ≤ genicKernel b x := by
  rw [genicKernel_eq_integral_ratio a x, genicKernel_eq_integral_ratio b x]
  have hda : 0 < ∫ y in (0 : ℝ)..1, Real.exp (a * y) := integral_exp_mul_pos a
  have hdb : 0 < ∫ y in (0 : ℝ)..1, Real.exp (b * y) := integral_exp_mul_pos b
  rw [div_le_div_iff₀ hda hdb]
  have hca : Continuous (fun y : ℝ => Real.exp (a * y)) := by fun_prop
  have hcb : Continuous (fun y : ℝ => Real.exp (b * y)) := by fun_prop
  have hsplit_a :
      (∫ y in (0 : ℝ)..1, Real.exp (a * y)) =
        (∫ y in (0 : ℝ)..x, Real.exp (a * y)) + (∫ y in x..1, Real.exp (a * y)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hca.intervalIntegrable 0 x) (hca.intervalIntegrable x 1)).symm
  have hsplit_b :
      (∫ y in (0 : ℝ)..1, Real.exp (b * y)) =
        (∫ y in (0 : ℝ)..x, Real.exp (b * y)) + (∫ y in x..1, Real.exp (b * y)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcb.intervalIntegrable 0 x) (hcb.intervalIntegrable x 1)).symm
  rw [hsplit_a, hsplit_b]
  have hcross :
      (∫ y in (0 : ℝ)..x, Real.exp (b * y)) * (∫ z in x..1, Real.exp (a * z)) ≤
        (∫ y in (0 : ℝ)..x, Real.exp (a * y)) * (∫ z in x..1, Real.exp (b * z)) := by
    have hinner :
        ∀ y ∈ Set.Icc (0 : ℝ) x,
          Real.exp (b * y) * (∫ z in x..1, Real.exp (a * z)) ≤
            Real.exp (a * y) * (∫ z in x..1, Real.exp (b * z)) := by
      intro y hy
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on hx.2
      · exact (continuous_const.mul hca).intervalIntegrable x 1
      · exact (continuous_const.mul hcb).intervalIntegrable x 1
      · intro z hz
        rw [← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hyz : y ≤ z := hy.2.trans hz.1
        nlinarith
    rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_mul_const]
    exact intervalIntegral.integral_mono_on hx.1
      ((hcb.mul continuous_const).intervalIntegrable 0 x)
      ((hca.mul continuous_const).intervalIntegrable 0 x) hinner
  linarith

theorem genicKernel_lower_bound {A a x : ℝ} (hA : 0 < A) (ha : |a| ≤ A)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    A * (1 - x) / (Real.exp A - 1) ≤ genicKernel a x := by
  have hnegA : -A ≤ a := (abs_le.mp ha).1
  have hmono : genicKernel (-A) x ≤ genicKernel a x := genicKernel_mono hnegA hx
  have hne : -A ≠ 0 := neg_ne_zero.mpr hA.ne'
  have hden_pos : 0 < Real.exp A - 1 := by
    have : (1 : ℝ) < Real.exp A := by simpa using Real.exp_lt_exp.mpr hA
    linarith
  have hval : genicKernel (-A) x = (Real.exp (A * (1 - x)) - 1) / (Real.exp A - 1) := by
    unfold genicKernel
    simp only [hne, ↓reduceIte]
    have h1 : -(-A) * (1 - x) = A * (1 - x) := by ring
    have h2 : -(-A) = A := neg_neg A
    rw [h1, h2]
    have hd : Real.exp A - 1 ≠ 0 := hden_pos.ne'
    have hd' : 1 - Real.exp A ≠ 0 := by linarith
    field_simp [hd, hd']
    ring
  have hlin : A * (1 - x) ≤ Real.exp (A * (1 - x)) - 1 := by
    linarith [Real.add_one_le_exp (A * (1 - x))]
  have hlow : A * (1 - x) / (Real.exp A - 1) ≤ genicKernel (-A) x := by
    rw [hval]
    exact div_le_div_of_nonneg_right hlin hden_pos.le
  exact hlow.trans hmono

end GenicKernelAnalytic

section MomentMatchChisq

noncomputable def dfeMeanSfs {S : Type*} [Fintype S] (θ : ℝ) (ρ : Law S) (γ : S → ℝ)
    (n : ℕ) (i : Fin (n - 1)) : ℝ :=
  θ * ∑ s, ρ.mass s * genicPrfBin (γ s) n (i.val + 1)

private theorem continuous_genicKernel (a : ℝ) : Continuous (genicKernel a) := by
  unfold genicKernel
  by_cases ha : a = 0
  · simp only [ha, ↓reduceIte]
    fun_prop
  · simp only [ha, ↓reduceIte]
    fun_prop

private theorem integral_beta_weight_pos {n j : ℕ} (hjn : j ≤ n - 1) :
    0 < (n.choose j : ℝ) *
      ∫ x in (0 : ℝ)..1, x ^ (j - 1) * (1 - x) ^ (n - j) := by
  have hchoose : 0 < (n.choose j : ℝ) := by
    have : j ≤ n := by omega
    exact Nat.cast_pos.mpr (Nat.choose_pos this)
  apply mul_pos hchoose
  let f : ℝ → ℝ := fun x => x ^ (j - 1) * (1 - x) ^ (n - j)
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hnonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x := fun x hx =>
    mul_nonneg (pow_nonneg hx.1 _) (pow_nonneg (sub_nonneg.mpr hx.2) _)
  have hsplit1 :
      (∫ x in (0 : ℝ)..1, f x) =
        (∫ x in (0 : ℝ)..(1 / 4 : ℝ), f x) + (∫ x in (1 / 4 : ℝ)..1, f x) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)).symm
  have hsplit2 :
      (∫ x in (1 / 4 : ℝ)..1, f x) =
        (∫ x in (1 / 4 : ℝ)..(3 / 4 : ℝ), f x) + (∫ x in (3 / 4 : ℝ)..1, f x) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)).symm
  have hI1 : 0 ≤ ∫ x in (0 : ℝ)..(1 / 4 : ℝ), f x :=
    intervalIntegral.integral_nonneg (by norm_num) fun x hx =>
      hnonneg x ⟨hx.1, hx.2.trans (by norm_num)⟩
  have hI3 : 0 ≤ ∫ x in (3 / 4 : ℝ)..1, f x :=
    intervalIntegral.integral_nonneg (by norm_num) fun x hx =>
      hnonneg x ⟨(by norm_num : (0 : ℝ) ≤ 3 / 4).trans hx.1, hx.2⟩
  let c : ℝ := (1 / 4 : ℝ) ^ (j - 1) * (1 / 4 : ℝ) ^ (n - j)
  have hc : 0 < c := by dsimp [c]; positivity
  have hI2 : (1 / 2 : ℝ) * c ≤ ∫ x in (1 / 4 : ℝ)..(3 / 4 : ℝ), f x := by
    have hle :
        (∫ _x in (1 / 4 : ℝ)..(3 / 4 : ℝ), c) ≤ ∫ x in (1 / 4 : ℝ)..(3 / 4 : ℝ), f x := by
      apply intervalIntegral.integral_mono_on (by norm_num)
        intervalIntegrable_const (hf.intervalIntegrable _ _)
      intro x hx
      have hx1 : (1 / 4 : ℝ) ≤ x := hx.1
      have hx2 : (1 / 4 : ℝ) ≤ 1 - x := by linarith [hx.2]
      dsimp [c, f]
      gcongr
    have hconst : (∫ _x in (1 / 4 : ℝ)..(3 / 4 : ℝ), c) = (1 / 2 : ℝ) * c := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    linarith
  linarith [hsplit1, hsplit2]

private theorem dfeMeanSfs_ge_lower_integral {S : Type*} [Fintype S] {θ A : ℝ} {n : ℕ}
    (ρ : Law S) (γ : S → ℝ) (hθ : 0 < θ) (hA : 0 < A) (hγ : ∀ s, |γ s| ≤ A) (hn : 2 ≤ n)
    (i : Fin (n - 1)) :
    θ * (A / (Real.exp A - 1)) *
        ((n.choose (i.val + 1) : ℝ) *
          ∫ x in (0 : ℝ)..1, x ^ i.val * (1 - x) ^ (n - (i.val + 1))) ≤
      dfeMeanSfs θ ρ γ n i := by
  unfold dfeMeanSfs
  have hden : 0 < Real.exp A - 1 := by
    have : (1 : ℝ) < Real.exp A := by simpa using Real.exp_lt_exp.mpr hA
    linarith
  have hbin_ge :
      ∀ s : S,
        (A / (Real.exp A - 1)) *
            ((n.choose (i.val + 1) : ℝ) *
              ∫ x in (0 : ℝ)..1, x ^ i.val * (1 - x) ^ (n - (i.val + 1))) ≤
          genicPrfBin (γ s) n (i.val + 1) := by
    intro s
    rw [genicPrfBin_eq_integral_genicKernel]
    have hchoose : 0 ≤ (n.choose (i.val + 1) : ℝ) := Nat.cast_nonneg _
    have hsub : (i.val + 1) - 1 = i.val := Nat.add_sub_cancel i.val 1
    have hsub2 : n - (i.val + 1) = (n - (i.val + 1) - 1) + 1 := by omega
    have hlhs :
        (A / (Real.exp A - 1)) *
            ((n.choose (i.val + 1) : ℝ) *
              ∫ x in (0 : ℝ)..1, x ^ i.val * (1 - x) ^ (n - (i.val + 1))) =
          (n.choose (i.val + 1) : ℝ) *
            ∫ x in (0 : ℝ)..1,
              x ^ i.val * (1 - x) ^ (n - (i.val + 1) - 1) * (A * (1 - x) / (Real.exp A - 1)) := by
      rw [← mul_assoc, mul_comm (A / (Real.exp A - 1)) _, mul_assoc,
        ← intervalIntegral.integral_const_mul]
      congr 1
      apply intervalIntegral.integral_congr
      intro x _
      dsimp only
      conv_lhs => rw [hsub2, pow_succ]
      ring
    rw [hlhs, hsub]
    apply mul_le_mul_of_nonneg_left _ hchoose
    apply intervalIntegral.integral_mono_on (by norm_num)
    · apply Continuous.intervalIntegrable
      fun_prop
    · exact ((continuous_pow _ |>.mul (continuous_const.sub continuous_id |>.pow _)).mul
        (continuous_genicKernel (γ s))).intervalIntegrable 0 1
    · intro x hx
      have hfac : 0 ≤ x ^ i.val * (1 - x) ^ (n - (i.val + 1) - 1) :=
        mul_nonneg (pow_nonneg hx.1 _) (pow_nonneg (sub_nonneg.mpr hx.2) _)
      exact mul_le_mul_of_nonneg_left (genicKernel_lower_bound hA (hγ s) hx) hfac
  have hsum_ge :
      (A / (Real.exp A - 1)) *
          ((n.choose (i.val + 1) : ℝ) *
            ∫ x in (0 : ℝ)..1, x ^ i.val * (1 - x) ^ (n - (i.val + 1))) ≤
        ∑ s, ρ.mass s * genicPrfBin (γ s) n (i.val + 1) := by
    calc
      (A / (Real.exp A - 1)) *
          ((n.choose (i.val + 1) : ℝ) *
            ∫ x in (0 : ℝ)..1, x ^ i.val * (1 - x) ^ (n - (i.val + 1)))
          = ∑ s, ρ.mass s *
              ((A / (Real.exp A - 1)) *
                ((n.choose (i.val + 1) : ℝ) *
                  ∫ x in (0 : ℝ)..1, x ^ i.val * (1 - x) ^ (n - (i.val + 1)))) := by
            rw [← Finset.sum_mul, ρ.total, one_mul]
      _ ≤ ∑ s, ρ.mass s * genicPrfBin (γ s) n (i.val + 1) :=
        Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hbin_ge s) (ρ.nonneg s)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hsum_ge hθ.le

theorem dfeMeanSfs_pos {S : Type*} [Fintype S] {θ A : ℝ} {n : ℕ}
    (ρ : Law S) (γ : S → ℝ) (hθ : 0 < θ) (hA : 0 < A) (hγ : ∀ s, |γ s| ≤ A) (hn : 2 ≤ n)
    (i : Fin (n - 1)) :
    0 < dfeMeanSfs θ ρ γ n i := by
  have hden : 0 < Real.exp A - 1 := by
    have : (1 : ℝ) < Real.exp A := by simpa using Real.exp_lt_exp.mpr hA
    linarith
  have hlow := dfeMeanSfs_ge_lower_integral ρ γ hθ hA hγ hn i
  have hjn : i.val + 1 ≤ n - 1 := by omega
  have hint := integral_beta_weight_pos hjn
  have hsub : (i.val + 1) - 1 = i.val := Nat.add_sub_cancel i.val 1
  rw [hsub] at hint
  have hpos :
      0 < θ * (A / (Real.exp A - 1)) *
        ((n.choose (i.val + 1) : ℝ) *
          ∫ x in (0 : ℝ)..1, x ^ i.val * (1 - x) ^ (n - (i.val + 1))) :=
    mul_pos (mul_pos hθ (div_pos hA hden)) hint
  exact hpos.trans_le hlow

theorem bernstein_interior_sum_le_one {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∑ i : Fin (n - 1),
        (n.choose (i.val + 1) : ℝ) * x ^ (i.val + 1) * (1 - x) ^ (n - (i.val + 1)) ≤ 1 := by
  let f : ℕ → ℝ := fun j => (n.choose j : ℝ) * x ^ j * (1 - x) ^ (n - j)
  have hbinom : ∑ j ∈ Finset.range (n + 1), f j = 1 := by
    have h := add_pow x (1 - x) n
    have hx1 : x + (1 - x) = 1 := by ring
    rw [hx1, one_pow] at h
    rw [h]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [f]
    ring
  have hsub :
      Finset.image (fun i : Fin (n - 1) => i.val + 1) Finset.univ ⊆ Finset.range (n + 1) := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨i, _, rfl⟩
    rw [Finset.mem_range]
    omega
  have hinj :
      ∑ i : Fin (n - 1), f (i.val + 1) =
        ∑ j ∈ Finset.image (fun i : Fin (n - 1) => i.val + 1) Finset.univ, f j := by
    rw [Finset.sum_image]
    intro a _ b _ hab
    dsimp at hab
    ext
    omega
  calc
    ∑ i : Fin (n - 1),
        (n.choose (i.val + 1) : ℝ) * x ^ (i.val + 1) * (1 - x) ^ (n - (i.val + 1))
        = ∑ j ∈ Finset.image (fun i : Fin (n - 1) => i.val + 1) Finset.univ, f j := hinj
    _ ≤ ∑ j ∈ Finset.range (n + 1), f j := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro j _ _
          dsimp [f]
          exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx.1 _))
            (pow_nonneg (sub_nonneg.mpr hx.2) _)
    _ = 1 := hbinom

private theorem integral_cauchy_schwarz_weight {w : ℝ → ℝ} (hwc : Continuous w)
    (hwn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w x) (hpos : 0 < ∫ x in (0 : ℝ)..1, w x) :
    (∫ x in (0 : ℝ)..1, w x * x) ^ 2 / (∫ x in (0 : ℝ)..1, w x) ≤
      ∫ x in (0 : ℝ)..1, w x * x ^ 2 := by
  let I0 : ℝ := ∫ x in (0 : ℝ)..1, w x
  let I1 : ℝ := ∫ x in (0 : ℝ)..1, w x * x
  let I2 : ℝ := ∫ x in (0 : ℝ)..1, w x * x ^ 2
  let t : ℝ := I1 / I0
  have hquad : 0 ≤ ∫ x in (0 : ℝ)..1, w x * (x - t) ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun x hx =>
      mul_nonneg (hwn x hx) (sq_nonneg _)
  have hexpand :
      (fun x : ℝ => w x * (x - t) ^ 2) =
        fun x => (w x * x ^ 2 - (2 * t) * (w x * x)) + t ^ 2 * w x := by
    ext x
    ring
  have hi0 : IntervalIntegrable w volume 0 1 := hwc.intervalIntegrable 0 1
  have hi1 : IntervalIntegrable (fun x : ℝ => w x * x) volume 0 1 :=
    (hwc.mul continuous_id).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun x : ℝ => w x * x ^ 2) volume 0 1 :=
    (hwc.mul (continuous_pow 2)).intervalIntegrable 0 1
  rw [hexpand, intervalIntegral.integral_add (hi2.sub (hi1.const_mul (2 * t)))
      (hi0.const_mul (t ^ 2)),
    intervalIntegral.integral_sub hi2 (hi1.const_mul (2 * t)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hquad
  have hI0ne : I0 ≠ 0 := hpos.ne'
  have hval : I2 - 2 * t * I1 + t ^ 2 * I0 = I2 - I1 ^ 2 / I0 := by
    dsimp [t]
    field_simp [hI0ne]
    ring
  change 0 ≤ I2 - 2 * t * I1 + t ^ 2 * I0 at hquad
  rw [hval] at hquad
  linarith

theorem dfe_moment_match_chisq_le {S : Type*} [Fintype S]
    (ρ₁ ρ₂ : Law S) (γ : S → ℝ) {A θ : ℝ} {n k : ℕ}
    (hA : 0 < A) (hθ : 0 < θ) (hn : 2 ≤ n) (hγ : ∀ s, |γ s| ≤ A)
    (hmom : ∀ m ∈ Finset.Icc 2 (k + 1),
      ∑ s, ρ₁.mass s * dfeTau m (γ s) = ∑ s, ρ₂.mass s * dfeTau m (γ s)) :
    ∑ i : Fin (n - 1),
        (dfeMeanSfs θ ρ₁ γ n i - dfeMeanSfs θ ρ₂ γ n i) ^ 2 / dfeMeanSfs θ ρ₂ γ n i ≤
      θ / (dfeResolutionConst A * (((k + 1).factorial : ℝ) / A ^ (k + 1)) ^ 2) := by
  let C_rem : ℝ := (1 + A) * A ^ (k + 1) * Real.exp A / ((k + 1).factorial : ℝ)
  let c_low : ℝ := A / (Real.exp A - 1)
  have hdenA : 0 < Real.exp A - 1 := by
    have : (1 : ℝ) < Real.exp A := by simpa using Real.exp_lt_exp.mpr hA
    linarith
  have hC_rem_nonneg : 0 ≤ C_rem := by dsimp [C_rem]; positivity
  have hc_low_pos : 0 < c_low := div_pos hA hdenA
  have hKdiff :
      ∀ x ∈ Set.Icc (0 : ℝ) 1,
        |(∑ s, ρ₁.mass s * genicKernel (γ s) x) -
            (∑ s, ρ₂.mass s * genicKernel (γ s) x)| ≤
          2 * C_rem * (x * (1 - x)) := by
    intro x hx
    have hdecomp : ∀ ρ : Law S,
        ∑ s, ρ.mass s * genicKernel (γ s) x =
          (1 - x) -
            (∑ m ∈ Finset.Icc 2 (k + 1), (∑ s, ρ.mass s * dfeTau m (γ s)) * (x ^ m - x)) -
            ∑ s, ρ.mass s * genicKernelRem k (γ s) x := by
      intro ρ
      have hrew :
          ∑ s, ρ.mass s * genicKernel (γ s) x =
            ∑ s, (ρ.mass s * (1 - x) -
              (∑ m ∈ Finset.Icc 2 (k + 1), ρ.mass s * (dfeTau m (γ s) * (x ^ m - x))) -
              ρ.mass s * genicKernelRem k (γ s) x) := by
        apply Finset.sum_congr rfl
        intro s _
        rw [genicKernel_taylor_decomp k (γ s) x, mul_sub, mul_sub, Finset.mul_sum]
      rw [hrew, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ρ.total,
        one_mul]
      congr 2
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro m _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro s _
      ring
    have htau_eq :
        ∑ m ∈ Finset.Icc 2 (k + 1), (∑ s, ρ₁.mass s * dfeTau m (γ s)) * (x ^ m - x) =
          ∑ m ∈ Finset.Icc 2 (k + 1), (∑ s, ρ₂.mass s * dfeTau m (γ s)) * (x ^ m - x) := by
      apply Finset.sum_congr rfl
      intro m hm
      rw [hmom m hm]
    have hrem_le :
        ∀ ρ : Law S,
          |∑ s, ρ.mass s * genicKernelRem k (γ s) x| ≤ C_rem * (x * (1 - x)) := by
      intro ρ
      calc
        |∑ s, ρ.mass s * genicKernelRem k (γ s) x|
            ≤ ∑ s, |ρ.mass s * genicKernelRem k (γ s) x| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ s, ρ.mass s * (x * (1 - x) * C_rem) := by
          apply Finset.sum_le_sum
          intro s _
          rw [abs_mul, abs_of_nonneg (ρ.nonneg s)]
          exact mul_le_mul_of_nonneg_left (abs_genicKernelRem_le hA (hγ s) hx k) (ρ.nonneg s)
        _ = C_rem * (x * (1 - x)) := by
          rw [← Finset.sum_mul, ρ.total, one_mul, mul_comm]
    rw [hdecomp ρ₁, hdecomp ρ₂, htau_eq]
    have hsub :
        ((1 - x) -
            (∑ m ∈ Finset.Icc 2 (k + 1), (∑ s, ρ₂.mass s * dfeTau m (γ s)) * (x ^ m - x)) -
            ∑ s, ρ₁.mass s * genicKernelRem k (γ s) x) -
          ((1 - x) -
            (∑ m ∈ Finset.Icc 2 (k + 1), (∑ s, ρ₂.mass s * dfeTau m (γ s)) * (x ^ m - x)) -
            ∑ s, ρ₂.mass s * genicKernelRem k (γ s) x) =
          (∑ s, ρ₂.mass s * genicKernelRem k (γ s) x) -
            (∑ s, ρ₁.mass s * genicKernelRem k (γ s) x) := by ring
    rw [hsub]
    have htri := abs_sub
      (∑ s, ρ₂.mass s * genicKernelRem k (γ s) x)
      (∑ s, ρ₁.mass s * genicKernelRem k (γ s) x)
    linarith [hrem_le ρ₁, hrem_le ρ₂]
  have hterm_bin :
      ∀ i : Fin (n - 1),
        (dfeMeanSfs θ ρ₁ γ n i - dfeMeanSfs θ ρ₂ γ n i) ^ 2 / dfeMeanSfs θ ρ₂ γ n i ≤
          (4 * θ * C_rem ^ 2 / c_low) *
            ∫ x in (0 : ℝ)..1,
              x * ((n.choose (i.val + 1) : ℝ) * x ^ (i.val + 1) *
                (1 - x) ^ (n - (i.val + 1))) := by
    intro i
    let j : ℕ := i.val + 1
    let w : ℝ → ℝ := fun x => (n.choose j : ℝ) * x ^ i.val * (1 - x) ^ (n - j)
    have hwc : Continuous w := by dsimp [w]; fun_prop
    have hwn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w x := fun x hx =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx.1 _))
        (pow_nonneg (sub_nonneg.mpr hx.2) _)
    have hjn : j ≤ n - 1 := by omega
    have hw_pos : 0 < ∫ x in (0 : ℝ)..1, w x := by
      have h := integral_beta_weight_pos hjn
      have hsub : j - 1 = i.val := Nat.add_sub_cancel i.val 1
      rw [hsub] at h
      have hrew : (∫ x in (0 : ℝ)..1, w x) =
          (n.choose j : ℝ) * ∫ x in (0 : ℝ)..1, x ^ i.val * (1 - x) ^ (n - j) := by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro x _
        dsimp [w]
        ring
      rwa [hrew]
    have hmean_eq :
        ∀ ρ : Law S,
          dfeMeanSfs θ ρ γ n i =
            θ * (n.choose j : ℝ) *
              ∫ x in (0 : ℝ)..1,
                x ^ i.val * (1 - x) ^ (n - j - 1) *
                  (∑ s, ρ.mass s * genicKernel (γ s) x) := by
      intro ρ
      unfold dfeMeanSfs
      have hsub : j - 1 = i.val := Nat.add_sub_cancel i.val 1
      have hstep :
          ∑ s, ρ.mass s * genicPrfBin (γ s) n j =
            (n.choose j : ℝ) *
              ∑ s, ∫ x in (0 : ℝ)..1,
                ρ.mass s * (x ^ i.val * (1 - x) ^ (n - j - 1) * genicKernel (γ s) x) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro s _
        rw [genicPrfBin_eq_integral_genicKernel, hsub, intervalIntegral.integral_const_mul]
        ring
      rw [hstep, ← intervalIntegral.integral_finsetSum]
      · rw [mul_assoc]
        congr 2
        apply intervalIntegral.integral_congr
        intro x _
        dsimp only
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro s _
        ring
      · intro s _
        exact (continuous_const.mul ((continuous_pow _ |>.mul
          (continuous_const.sub continuous_id |>.pow _)).mul
            (continuous_genicKernel (γ s)))).intervalIntegrable 0 1
    have hdiff_abs :
        |dfeMeanSfs θ ρ₁ γ n i - dfeMeanSfs θ ρ₂ γ n i| ≤
          2 * θ * C_rem * ∫ x in (0 : ℝ)..1, w x * x := by
      rw [hmean_eq ρ₁, hmean_eq ρ₂, ← mul_sub, ← intervalIntegral.integral_sub]
      · rw [abs_mul, abs_of_nonneg (mul_nonneg hθ.le (Nat.cast_nonneg _))]
        have hsub_int :
            |∫ x in (0 : ℝ)..1,
                (x ^ i.val * (1 - x) ^ (n - j - 1) * (∑ s, ρ₁.mass s * genicKernel (γ s) x) -
                 x ^ i.val * (1 - x) ^ (n - j - 1) * (∑ s, ρ₂.mass s * genicKernel (γ s) x))| ≤
              ∫ x in (0 : ℝ)..1,
                x ^ i.val * (1 - x) ^ (n - j - 1) * (2 * C_rem * (x * (1 - x))) := by
          have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
            (a := (0 : ℝ)) (b := 1)
            (f := fun x =>
              x ^ i.val * (1 - x) ^ (n - j - 1) * (∑ s, ρ₁.mass s * genicKernel (γ s) x) -
              x ^ i.val * (1 - x) ^ (n - j - 1) * (∑ s, ρ₂.mass s * genicKernel (γ s) x))
            (by norm_num)
          refine h1.trans (intervalIntegral.integral_mono_on (by norm_num) ?_ ?_ ?_)
          · apply Continuous.intervalIntegrable
            exact Continuous.abs (Continuous.sub
              ((continuous_pow _ |>.mul (continuous_const.sub continuous_id |>.pow _)).mul
                (continuous_finsetSum _ fun s _ =>
                  continuous_const.mul (continuous_genicKernel (γ s))))
              ((continuous_pow _ |>.mul (continuous_const.sub continuous_id |>.pow _)).mul
                (continuous_finsetSum _ fun s _ =>
                  continuous_const.mul (continuous_genicKernel (γ s)))))
          · apply Continuous.intervalIntegrable
            fun_prop
          · intro x hx
            have hfac : 0 ≤ x ^ i.val * (1 - x) ^ (n - j - 1) :=
              mul_nonneg (pow_nonneg hx.1 _) (pow_nonneg (sub_nonneg.mpr hx.2) _)
            rw [← mul_sub, abs_mul, abs_of_nonneg hfac]
            exact mul_le_mul_of_nonneg_left (hKdiff x hx) hfac
        have hrew_rhs :
            θ * (n.choose j : ℝ) *
                (∫ x in (0 : ℝ)..1,
                  x ^ i.val * (1 - x) ^ (n - j - 1) * (2 * C_rem * (x * (1 - x)))) =
              2 * θ * C_rem * ∫ x in (0 : ℝ)..1, w x * x := by
          rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
          apply intervalIntegral.integral_congr
          intro x _
          dsimp [w]
          have hpow1x : (1 - x) ^ (n - j) = (1 - x) ^ (n - j - 1) * (1 - x) := by
            have heq : n - j = (n - j - 1) + 1 := by omega
            conv_lhs => rw [heq, pow_succ]
          rw [hpow1x]
          ring
        rw [← hrew_rhs]
        exact mul_le_mul_of_nonneg_left hsub_int (mul_nonneg hθ.le (Nat.cast_nonneg _))
      · exact ((continuous_pow _ |>.mul (continuous_const.sub continuous_id |>.pow _)).mul
          (continuous_finsetSum _ fun s _ =>
            continuous_const.mul (continuous_genicKernel (γ s)))).intervalIntegrable 0 1
      · exact ((continuous_pow _ |>.mul (continuous_const.sub continuous_id |>.pow _)).mul
          (continuous_finsetSum _ fun s _ =>
            continuous_const.mul (continuous_genicKernel (γ s)))).intervalIntegrable 0 1
    have hlow_bin : θ * c_low * (∫ x in (0 : ℝ)..1, w x) ≤ dfeMeanSfs θ ρ₂ γ n i := by
      have h := dfeMeanSfs_ge_lower_integral ρ₂ γ hθ hA hγ hn i
      have hrew : (∫ x in (0 : ℝ)..1, w x) =
          (n.choose j : ℝ) * ∫ x in (0 : ℝ)..1, x ^ i.val * (1 - x) ^ (n - j) := by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro x _
        dsimp [w]
        ring
      simpa [c_low, j, hrew] using h
    have hlow_pos : 0 < θ * c_low * (∫ x in (0 : ℝ)..1, w x) :=
      mul_pos (mul_pos hθ hc_low_pos) hw_pos
    have hsq_num :
        (dfeMeanSfs θ ρ₁ γ n i - dfeMeanSfs θ ρ₂ γ n i) ^ 2 ≤
          (2 * θ * C_rem * ∫ x in (0 : ℝ)..1, w x * x) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hdiff_abs 2
    have hcs := integral_cauchy_schwarz_weight hwc hwn hw_pos
    have hwxx :
        (∫ x in (0 : ℝ)..1, w x * x ^ 2) =
          ∫ x in (0 : ℝ)..1,
            x * ((n.choose j : ℝ) * x ^ j * (1 - x) ^ (n - j)) := by
      apply intervalIntegral.integral_congr
      intro x _
      dsimp [w, j]
      rw [pow_succ]
      ring
    calc
      (dfeMeanSfs θ ρ₁ γ n i - dfeMeanSfs θ ρ₂ γ n i) ^ 2 / dfeMeanSfs θ ρ₂ γ n i
          ≤ (2 * θ * C_rem * ∫ x in (0 : ℝ)..1, w x * x) ^ 2 /
              (θ * c_low * (∫ x in (0 : ℝ)..1, w x)) := by
            exact div_le_div₀ (sq_nonneg _) hsq_num hlow_pos hlow_bin
      _ = (4 * θ * C_rem ^ 2 / c_low) *
            ((∫ x in (0 : ℝ)..1, w x * x) ^ 2 / (∫ x in (0 : ℝ)..1, w x)) := by
            have hθne : θ ≠ 0 := hθ.ne'
            have hcne : c_low ≠ 0 := hc_low_pos.ne'
            have hwne : (∫ x in (0 : ℝ)..1, w x) ≠ 0 := hw_pos.ne'
            field_simp [hθne, hcne, hwne]
            ring
      _ ≤ (4 * θ * C_rem ^ 2 / c_low) * (∫ x in (0 : ℝ)..1, w x * x ^ 2) := by
            exact mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = (4 * θ * C_rem ^ 2 / c_low) *
            ∫ x in (0 : ℝ)..1,
              x * ((n.choose j : ℝ) * x ^ j * (1 - x) ^ (n - j)) := by
            rw [hwxx]
  have hsum_int :
      ∑ i : Fin (n - 1),
          ∫ x in (0 : ℝ)..1,
            x * ((n.choose (i.val + 1) : ℝ) * x ^ (i.val + 1) *
              (1 - x) ^ (n - (i.val + 1))) ≤ 1 / 2 := by
    rw [← intervalIntegral.integral_finsetSum]
    · have hle :
          (∫ x in (0 : ℝ)..1,
              ∑ i : Fin (n - 1),
                x * ((n.choose (i.val + 1) : ℝ) * x ^ (i.val + 1) *
                  (1 - x) ^ (n - (i.val + 1)))) ≤
            ∫ x in (0 : ℝ)..1, x := by
        apply intervalIntegral.integral_mono_on (by norm_num)
        · apply Continuous.intervalIntegrable
          apply continuous_finsetSum
          intro i _
          fun_prop
        · exact continuous_id.intervalIntegrable 0 1
        · intro x hx
          rw [← Finset.mul_sum]
          simpa using mul_le_mul_of_nonneg_left (bernstein_interior_sum_le_one hn hx) hx.1
      have hx_int : (∫ x in (0 : ℝ)..1, x) = 1 / 2 := by
        rw [integral_id]
        norm_num
      linarith
    · intro i _
      apply Continuous.intervalIntegrable
      fun_prop
  have hconst_eq :
      (4 * θ * C_rem ^ 2 / c_low) * (1 / 2) =
        θ / (dfeResolutionConst A * (((k + 1).factorial : ℝ) / A ^ (k + 1)) ^ 2) := by
    dsimp [C_rem, c_low]
    unfold dfeResolutionConst
    have hexp2 : Real.exp (2 * A) = (Real.exp A) ^ 2 := by
      rw [two_mul, Real.exp_add, sq]
    rw [hexp2]
    have hAne : A ≠ 0 := hA.ne'
    have h1Ane : 1 + A ≠ 0 := by linarith
    have hfacne : ((k + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hexpne : Real.exp A ≠ 0 := (Real.exp_pos A).ne'
    have hdenne : Real.exp A - 1 ≠ 0 := hdenA.ne'
    have hpowne : A ^ (k + 1) ≠ 0 := pow_ne_zero _ hAne
    field_simp [hAne, h1Ane, hfacne, hexpne, hdenne, hpowne]
    ring
  calc
    ∑ i : Fin (n - 1),
        (dfeMeanSfs θ ρ₁ γ n i - dfeMeanSfs θ ρ₂ γ n i) ^ 2 / dfeMeanSfs θ ρ₂ γ n i
        ≤ ∑ i : Fin (n - 1),
            (4 * θ * C_rem ^ 2 / c_low) *
              ∫ x in (0 : ℝ)..1,
                x * ((n.choose (i.val + 1) : ℝ) * x ^ (i.val + 1) *
                  (1 - x) ^ (n - (i.val + 1))) :=
          Finset.sum_le_sum fun i _ => hterm_bin i
    _ = (4 * θ * C_rem ^ 2 / c_low) *
          ∑ i : Fin (n - 1),
            ∫ x in (0 : ℝ)..1,
              x * ((n.choose (i.val + 1) : ℝ) * x ^ (i.val + 1) *
                (1 - x) ^ (n - (i.val + 1))) := by
          rw [← Finset.mul_sum]
    _ ≤ (4 * θ * C_rem ^ 2 / c_low) * (1 / 2) :=
          mul_le_mul_of_nonneg_left hsum_int (by positivity)
    _ = θ / (dfeResolutionConst A * (((k + 1).factorial : ℝ) / A ^ (k + 1)) ^ 2) := hconst_eq

end MomentMatchChisq

section IndepPoissonAndResolutionFloor

noncomputable def poissonPmf (lam : ℝ) (c : ℕ) : ℝ :=
  Real.exp (-lam) * lam ^ c / (c.factorial : ℝ)

noncomputable def indepPoissonPmf {m : ℕ} (μ : Fin m → ℝ) (x : Fin m → ℕ) : ℝ :=
  ∏ i, poissonPmf (μ i) (x i)

theorem poissonPmf_pos {lam : ℝ} (hlam : 0 < lam) (c : ℕ) : 0 < poissonPmf lam c := by
  unfold poissonPmf
  have hfac : 0 < (c.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos c)
  positivity

theorem indepPoissonPmf_pos {m : ℕ} {μ : Fin m → ℝ} (hμ : ∀ i, 0 < μ i) (x : Fin m → ℕ) :
    0 < indepPoissonPmf μ x :=
  Finset.prod_pos fun i _ => poissonPmf_pos (hμ i) (x i)

theorem hasSum_poissonPmf {μ : ℝ} (hμ : 0 < μ) : HasSum (poissonPmf μ) 1 := by
  have _ := hμ
  have h := (hasSum_real_exp μ).mul_left (Real.exp (-μ))
  have h1 : Real.exp (-μ) * Real.exp μ = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [h1] at h
  convert h using 1
  ext c
  unfold poissonPmf
  ring

theorem hasSum_poisson_mean {μ : ℝ} (hμ : 0 < μ) :
    HasSum (fun c : ℕ => (c : ℝ) * poissonPmf μ c) μ := by
  rw [← hasSum_nat_add_iff' 1]
  have hshift :
      (fun c : ℕ => ((c + 1 : ℕ) : ℝ) * poissonPmf μ (c + 1)) =
        fun c : ℕ => μ * poissonPmf μ c := by
    ext c
    unfold poissonPmf
    rw [pow_succ, Nat.factorial_succ]
    push_cast
    have hc1 : ((c : ℝ) + 1) ≠ 0 := by positivity
    have hcf : (c.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero c)
    field_simp [hc1, hcf]
  rw [hshift]
  simpa using (hasSum_poissonPmf hμ).mul_left μ

private theorem poisson_log_ratio {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν) (c : ℕ) :
    Real.log (poissonPmf μ c / poissonPmf ν c) =
      (ν - μ) + (c : ℝ) * Real.log (μ / ν) := by
  unfold poissonPmf
  have hfac : (c.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero c)
  have hdiv :
      (Real.exp (-μ) * μ ^ c / (c.factorial : ℝ)) /
        (Real.exp (-ν) * ν ^ c / (c.factorial : ℝ)) =
        Real.exp (ν - μ) * (μ / ν) ^ c := by
    rw [div_div_div_cancel_right₀ hfac, div_pow]
    have hexp : Real.exp (-μ) / Real.exp (-ν) = Real.exp (ν - μ) := by
      rw [← Real.exp_sub]
      congr 1
      ring
    have hνp : ν ^ c ≠ 0 := pow_ne_zero c hν.ne'
    have hexpν : Real.exp (-ν) ≠ 0 := (Real.exp_pos (-ν)).ne'
    rw [← hexp]
    field_simp [hνp, hexpν]
  rw [hdiv, Real.log_mul (Real.exp_pos _).ne' (pow_pos (div_pos hμ hν) c).ne',
    Real.log_exp, Real.log_pow]

theorem hasSum_poisson_kl_1d {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν) :
    HasSum (fun c : ℕ => poissonPmf μ c * Real.log (poissonPmf μ c / poissonPmf ν c))
      (μ * Real.log (μ / ν) - μ + ν) := by
  have hrew :
      (fun c : ℕ => poissonPmf μ c * Real.log (poissonPmf μ c / poissonPmf ν c)) =
        fun c : ℕ => (ν - μ) * poissonPmf μ c + Real.log (μ / ν) * ((c : ℝ) * poissonPmf μ c) := by
    ext c
    rw [poisson_log_ratio hμ hν c]
    ring
  rw [hrew]
  have h1 := (hasSum_poissonPmf hμ).mul_left (ν - μ)
  have h2 := (hasSum_poisson_mean hμ).mul_left (Real.log (μ / ν))
  convert h1.add h2 using 1
  ring

private theorem hasSum_prod_of_nonneg {α β : Type*} {f : α → ℝ} {g : β → ℝ} {a b : ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ y, 0 ≤ g y) (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (fun p : α × β => f p.1 * g p.2) (a * b) := by
  have hf_norm : Summable (fun x => ‖f x‖) := by
    simpa [Real.norm_of_nonneg (hf0 _)] using hf.summable
  have hg_norm : Summable (fun y => ‖g y‖) := by
    simpa [Real.norm_of_nonneg (hg0 _)] using hg.summable
  have hsum : Summable (fun p : α × β => f p.1 * g p.2) :=
    summable_mul_of_summable_norm hf_norm hg_norm
  have hts : a * b = ∑' p : α × β, f p.1 * g p.2 := by
    rw [← hf.tsum_eq, ← hg.tsum_eq, tsum_mul_tsum_of_summable_norm hf_norm hg_norm]
  exact hts ▸ hsum.hasSum

theorem hasSum_pi_prod_of_nonneg :
    ∀ {m : ℕ} (f : Fin m → ℕ → ℝ) (s : Fin m → ℝ),
      (∀ i c, 0 ≤ f i c) → (∀ i, HasSum (f i) (s i)) →
        HasSum (fun x : Fin m → ℕ => ∏ i, f i (x i)) (∏ i, s i)
  | 0, f, s, _, _ => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    exact hasSum_unique (fun _ : Fin 0 → ℕ => (1 : ℝ))
  | m + 1, f, s, hf0, hfs => by
    have htail := hasSum_pi_prod_of_nonneg (fun j : Fin m => f j.succ) (fun j => s j.succ)
      (fun j c => hf0 j.succ c) (fun j => hfs j.succ)
    have hprod_nonneg : ∀ y : Fin m → ℕ, 0 ≤ ∏ j : Fin m, f j.succ (y j) :=
      fun y => Finset.prod_nonneg fun j _ => hf0 j.succ (y j)
    have hpair := hasSum_prod_of_nonneg (hf0 0) hprod_nonneg (hfs 0) htail
    let e : ℕ × (Fin m → ℕ) ≃ (Fin (m + 1) → ℕ) := Fin.consEquiv (fun _ : Fin (m + 1) => ℕ)
    rw [Fin.prod_univ_succ, ← Equiv.hasSum_iff e]
    convert hpair using 1
    ext ⟨a, y⟩
    simp [e, Fin.prod_univ_succ]

theorem hasSum_indepPoissonPmf {m : ℕ} {μ : Fin m → ℝ} (hμ : ∀ i, 0 < μ i) :
    HasSum (indepPoissonPmf μ) 1 := by
  have h := hasSum_pi_prod_of_nonneg (fun i c => poissonPmf (μ i) c) (fun _ => 1)
    (fun i c => (poissonPmf_pos (hμ i) c).le) (fun i => hasSum_poissonPmf (hμ i))
  rw [Finset.prod_const_one] at h
  exact h

private theorem hasSum_indepPoisson_coord {m : ℕ} {μ : Fin m → ℝ} (hμ : ∀ i, 0 < μ i)
    (i₀ : Fin m) :
    HasSum (fun x : Fin m → ℕ => (x i₀ : ℝ) * indepPoissonPmf μ x) (μ i₀) := by
  classical
  let f : Fin m → ℕ → ℝ := fun i c =>
    if i = i₀ then (c : ℝ) * poissonPmf (μ i) c else poissonPmf (μ i) c
  let s : Fin m → ℝ := fun i => if i = i₀ then μ i else 1
  have hf0 : ∀ i c, 0 ≤ f i c := by
    intro i c
    dsimp [f]
    split_ifs
    · exact mul_nonneg (Nat.cast_nonneg c) (poissonPmf_pos (hμ i) c).le
    · exact (poissonPmf_pos (hμ i) c).le
  have hfs : ∀ i, HasSum (f i) (s i) := by
    intro i
    dsimp [f, s]
    split_ifs
    · exact hasSum_poisson_mean (hμ i)
    · exact hasSum_poissonPmf (hμ i)
  have hpi := hasSum_pi_prod_of_nonneg f s hf0 hfs
  have hs_prod : (∏ i : Fin m, s i) = μ i₀ := by
    simp [s]
  have hf_prod : ∀ x : Fin m → ℕ, (∏ i : Fin m, f i (x i)) = (x i₀ : ℝ) * indepPoissonPmf μ x := by
    intro x
    unfold indepPoissonPmf
    rw [← Finset.mul_prod_erase Finset.univ (fun i => f i (x i)) (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase Finset.univ (fun i => poissonPmf (μ i) (x i)) (Finset.mem_univ i₀)]
    have hrest :
        ∏ i ∈ Finset.univ.erase i₀, f i (x i) =
          ∏ i ∈ Finset.univ.erase i₀, poissonPmf (μ i) (x i) := by
      apply Finset.prod_congr rfl
      intro i hi
      have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
      simp [f, hne]
    rw [hrest]
    simp [f, mul_assoc]
  rw [hs_prod] at hpi
  convert hpi using 1
  ext x
  exact (hf_prod x).symm

theorem indepPoisson_kl_eq_poissonKL {m : ℕ} {μ ν : Fin m → ℝ}
    (hμ : ∀ i, 0 < μ i) (hν : ∀ i, 0 < ν i) :
    HasSum
      (fun x : Fin m → ℕ =>
        indepPoissonPmf μ x * Real.log (indepPoissonPmf μ x / indepPoissonPmf ν x))
      (poissonKL μ ν) := by
  have hcoord :
      ∀ i : Fin m,
        HasSum
          (fun x : Fin m → ℕ =>
            indepPoissonPmf μ x * Real.log (poissonPmf (μ i) (x i) / poissonPmf (ν i) (x i)))
          (μ i * Real.log (μ i / ν i) - μ i + ν i) := by
    intro i
    have hrew :
        (fun x : Fin m → ℕ =>
          indepPoissonPmf μ x * Real.log (poissonPmf (μ i) (x i) / poissonPmf (ν i) (x i))) =
        fun x : Fin m → ℕ =>
          (ν i - μ i) * indepPoissonPmf μ x +
            Real.log (μ i / ν i) * ((x i : ℝ) * indepPoissonPmf μ x) := by
      ext x
      rw [poisson_log_ratio (hμ i) (hν i) (x i)]
      ring
    rw [hrew]
    have h1 := (hasSum_indepPoissonPmf hμ).mul_left (ν i - μ i)
    have h2 := (hasSum_indepPoisson_coord hμ i).mul_left (Real.log (μ i / ν i))
    convert h1.add h2 using 1
    ring
  have hsum := hasSum_sum (s := (Finset.univ : Finset (Fin m))) fun i _ => hcoord i
  unfold poissonKL
  convert hsum using 1
  ext x
  have hratio :
      indepPoissonPmf μ x / indepPoissonPmf ν x =
        ∏ i : Fin m, poissonPmf (μ i) (x i) / poissonPmf (ν i) (x i) := by
    unfold indepPoissonPmf
    rw [Finset.prod_div_distrib]
  rw [hratio, Real.log_prod (fun i _ =>
    (div_pos (poissonPmf_pos (hμ i) (x i)) (poissonPmf_pos (hν i) (x i))).ne'), Finset.mul_sum]

private theorem hasSum_poisson_bhattacharyya_1d {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν) :
    HasSum (fun c : ℕ => Real.sqrt (poissonPmf μ c * poissonPmf ν c))
      (Real.exp (-(1 / 2) * (Real.sqrt μ - Real.sqrt ν) ^ 2)) := by
  have hterm :
      (fun c : ℕ => Real.sqrt (poissonPmf μ c * poissonPmf ν c)) =
        fun c : ℕ =>
          Real.exp (-(μ + ν) / 2) * ((Real.sqrt (μ * ν)) ^ c / (c.factorial : ℝ)) := by
    ext c
    unfold poissonPmf
    have hfac : 0 < (c.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos c)
    have h1 :
        (Real.exp (-μ) * μ ^ c / (c.factorial : ℝ)) *
            (Real.exp (-ν) * ν ^ c / (c.factorial : ℝ)) =
          (Real.exp (-(μ + ν) / 2) * ((Real.sqrt (μ * ν)) ^ c / (c.factorial : ℝ))) ^ 2 := by
      rw [mul_pow, div_pow, ← Real.exp_nat_mul, ← pow_mul, mul_comm c 2, pow_mul,
        Real.sq_sqrt (mul_pos hμ hν).le, mul_pow]
      have hexp : Real.exp (2 * (-(μ + ν) / 2)) = Real.exp (-μ) * Real.exp (-ν) := by
        rw [← Real.exp_add]
        congr 1
        ring
      push_cast
      rw [hexp]
      ring
    rw [h1, Real.sqrt_sq (by positivity)]
  rw [hterm]
  have h := (hasSum_real_exp (Real.sqrt (μ * ν))).mul_left (Real.exp (-(μ + ν) / 2))
  convert h using 1
  rw [← Real.exp_add]
  congr 1
  have hsqμ : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt hμ.le
  have hsqν : Real.sqrt ν ^ 2 = ν := Real.sq_sqrt hν.le
  have hmul : Real.sqrt (μ * ν) = Real.sqrt μ * Real.sqrt ν := Real.sqrt_mul hμ.le ν
  nlinarith

theorem indepPoisson_bhattacharyya_exact {m : ℕ} {μ ν : Fin m → ℝ}
    (hμ : ∀ i, 0 < μ i) (hν : ∀ i, 0 < ν i) :
    HasSum
      (fun x : Fin m → ℕ => Real.sqrt (indepPoissonPmf μ x * indepPoissonPmf ν x))
      (Real.exp (-(1 / 2) * ∑ i, (Real.sqrt (μ i) - Real.sqrt (ν i)) ^ 2)) := by
  have hpi := hasSum_pi_prod_of_nonneg
    (fun i c => Real.sqrt (poissonPmf (μ i) c * poissonPmf (ν i) c))
    (fun i => Real.exp (-(1 / 2) * (Real.sqrt (μ i) - Real.sqrt (ν i)) ^ 2))
    (fun _ _ => Real.sqrt_nonneg _)
    (fun i => hasSum_poisson_bhattacharyya_1d (hμ i) (hν i))
  have hrhs :
      (∏ i : Fin m, Real.exp (-(1 / 2) * (Real.sqrt (μ i) - Real.sqrt (ν i)) ^ 2)) =
        Real.exp (-(1 / 2) * ∑ i, (Real.sqrt (μ i) - Real.sqrt (ν i)) ^ 2) := by
    rw [← Real.exp_sum, Finset.mul_sum]
  rw [hrhs] at hpi
  convert hpi using 1
  ext x
  unfold indepPoissonPmf
  rw [← Finset.prod_mul_distrib]
  have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      0 ≤ poissonPmf (μ i) (x i) * poissonPmf (ν i) (x i) :=
    fun i _ => mul_nonneg (poissonPmf_pos (hμ i) (x i)).le (poissonPmf_pos (hν i) (x i)).le
  have hsq :
      (∏ i : Fin m, Real.sqrt (poissonPmf (μ i) (x i) * poissonPmf (ν i) (x i))) ^ 2 =
        ∏ i : Fin m, (poissonPmf (μ i) (x i) * poissonPmf (ν i) (x i)) := by
    rw [← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro i hi
    exact Real.sq_sqrt (hnonneg i hi)
  rw [← hsq, Real.sqrt_sq (Finset.prod_nonneg fun i _ => Real.sqrt_nonneg _)]

theorem indepPoisson_bretagnolle_huber {m : ℕ} {μ ν : Fin m → ℝ}
    (hμ : ∀ i, 0 < μ i) (hν : ∀ i, 0 < ν i)
    (φ : (Fin m → ℕ) → ℝ) (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) :
    (1 / 2) * Real.exp (-poissonKL μ ν) ≤
      (∑' x, indepPoissonPmf ν x * φ x) + (1 - ∑' x, indepPoissonPmf μ x * φ x) := by
  let p : (Fin m → ℕ) → ℝ := indepPoissonPmf μ
  let q : (Fin m → ℕ) → ℝ := indepPoissonPmf ν
  let BC : ℝ := Real.exp (-(1 / 2) * ∑ i, (Real.sqrt (μ i) - Real.sqrt (ν i)) ^ 2)
  have hp_pos : ∀ x, 0 < p x := indepPoissonPmf_pos hμ
  have hq_pos : ∀ x, 0 < q x := indepPoissonPmf_pos hν
  have hp_sum : HasSum p 1 := hasSum_indepPoissonPmf hμ
  have hq_sum : HasSum q 1 := hasSum_indepPoissonPmf hν
  have hBC_sum : HasSum (fun x => Real.sqrt (p x * q x)) BC :=
    indepPoisson_bhattacharyya_exact hμ hν
  have hpφ : Summable (fun x => p x * φ x) :=
    Summable.of_nonneg_of_le (fun x => mul_nonneg (hp_pos x).le (hφ x).1)
      (fun x => by simpa using mul_le_mul_of_nonneg_left (hφ x).2 (hp_pos x).le)
      hp_sum.summable
  have hqφ : Summable (fun x => q x * φ x) :=
    Summable.of_nonneg_of_le (fun x => mul_nonneg (hq_pos x).le (hφ x).1)
      (fun x => by simpa using mul_le_mul_of_nonneg_left (hφ x).2 (hq_pos x).le)
      hq_sum.summable
  have habs_sum : Summable (fun x => |p x - q x|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
      (fun x => by
        have := abs_sub (p x) (q x)
        rw [abs_of_pos (hp_pos x), abs_of_pos (hq_pos x)] at this
        exact this)
      (hp_sum.summable.add hq_sum.summable)
  have htest_le :
      (∑' x, p x * φ x) - (∑' x, q x * φ x) ≤ (∑' x, |p x - q x|) / 2 := by
    have hpt : ∀ x, p x * φ x - q x * φ x ≤ ((p x - q x) + |p x - q x|) / 2 := by
      intro x
      have hfactor : p x * φ x - q x * φ x = (p x - q x) * φ x := by ring
      rw [hfactor]
      by_cases hge : 0 ≤ p x - q x
      · rw [abs_of_nonneg hge]
        have := mul_le_mul_of_nonneg_left (hφ x).2 hge
        linarith
      · push Not at hge
        rw [abs_of_neg hge]
        have := mul_nonpos_of_nonpos_of_nonneg hge.le (hφ x).1
        linarith
    have hsum_rhs :
        Summable (fun x => ((p x - q x) + |p x - q x|) / 2) :=
      ((hp_sum.summable.sub hq_sum.summable).add habs_sum).div_const 2
    have hts := (hpφ.sub hqφ).tsum_le_tsum hpt hsum_rhs
    rw [hpφ.tsum_sub hqφ, tsum_div_const,
      (hp_sum.summable.sub hq_sum.summable).tsum_add habs_sum,
      hp_sum.summable.tsum_sub hq_sum.summable, hp_sum.tsum_eq, hq_sum.tsum_eq] at hts
    linarith
  have hH_sub :
      HasSum (fun x => (Real.sqrt (p x) - Real.sqrt (q x)) ^ 2) (2 * (1 - BC)) := by
    have hrew :
        (fun x => (Real.sqrt (p x) - Real.sqrt (q x)) ^ 2) =
          fun x => p x + q x - 2 * Real.sqrt (p x * q x) := by
      ext x
      have hp2 : Real.sqrt (p x) ^ 2 = p x := Real.sq_sqrt (hp_pos x).le
      have hq2 : Real.sqrt (q x) ^ 2 = q x := Real.sq_sqrt (hq_pos x).le
      have hmul : Real.sqrt (p x * q x) = Real.sqrt (p x) * Real.sqrt (q x) :=
        Real.sqrt_mul (hp_pos x).le (q x)
      nlinarith
    rw [hrew]
    convert (hp_sum.add hq_sum).sub (hBC_sum.mul_left 2) using 1
    ring
  have hH_add :
      HasSum (fun x => (Real.sqrt (p x) + Real.sqrt (q x)) ^ 2) (2 * (1 + BC)) := by
    have hrew :
        (fun x => (Real.sqrt (p x) + Real.sqrt (q x)) ^ 2) =
          fun x => p x + q x + 2 * Real.sqrt (p x * q x) := by
      ext x
      have hp2 : Real.sqrt (p x) ^ 2 = p x := Real.sq_sqrt (hp_pos x).le
      have hq2 : Real.sqrt (q x) ^ 2 = q x := Real.sq_sqrt (hq_pos x).le
      have hmul : Real.sqrt (p x * q x) = Real.sqrt (p x) * Real.sqrt (q x) :=
        Real.sqrt_mul (hp_pos x).le (q x)
      nlinarith
    rw [hrew]
    convert (hp_sum.add hq_sum).add (hBC_sum.mul_left 2) using 1
    ring
  have hBC_le1 : BC ≤ 1 := by
    dsimp [BC]
    rw [Real.exp_le_one_iff]
    have hsum_nn : 0 ≤ ∑ i : Fin m, (Real.sqrt (μ i) - Real.sqrt (ν i)) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    linarith
  have hBC_pos : 0 < BC := Real.exp_pos _
  have hTV_bound : (∑' x, |p x - q x|) / 2 ≤ Real.sqrt (1 - BC ^ 2) := by
    have hfin : ∀ s : Finset (Fin m → ℕ),
        ∑ x ∈ s, |p x - q x| ≤ 2 * Real.sqrt (1 - BC ^ 2) := by
      intro s
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
        (fun x => |Real.sqrt (p x) - Real.sqrt (q x)|)
        (fun x => Real.sqrt (p x) + Real.sqrt (q x))
      have hlhs :
          ∑ x ∈ s, |p x - q x| =
            ∑ x ∈ s, |Real.sqrt (p x) - Real.sqrt (q x)| *
              (Real.sqrt (p x) + Real.sqrt (q x)) := by
        apply Finset.sum_congr rfl
        intro x _
        have hnn : 0 ≤ Real.sqrt (p x) + Real.sqrt (q x) :=
          add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        have hdiff :
            p x - q x =
              (Real.sqrt (p x) - Real.sqrt (q x)) * (Real.sqrt (p x) + Real.sqrt (q x)) := by
          have hp2 : Real.sqrt (p x) ^ 2 = p x := Real.sq_sqrt (hp_pos x).le
          have hq2 : Real.sqrt (q x) ^ 2 = q x := Real.sq_sqrt (hq_pos x).le
          nlinarith
        rw [hdiff, abs_mul, abs_of_nonneg hnn]
      have h1 :
          ∑ x ∈ s, |Real.sqrt (p x) - Real.sqrt (q x)| ^ 2 ≤ 2 * (1 - BC) := by
        have hsq_eq :
            ∑ x ∈ s, |Real.sqrt (p x) - Real.sqrt (q x)| ^ 2 =
              ∑ x ∈ s, (Real.sqrt (p x) - Real.sqrt (q x)) ^ 2 :=
          Finset.sum_congr rfl fun _ _ => sq_abs _
        rw [hsq_eq, ← hH_sub.tsum_eq]
        exact hH_sub.summable.sum_le_tsum s fun _ _ => sq_nonneg _
      have h2 :
          ∑ x ∈ s, (Real.sqrt (p x) + Real.sqrt (q x)) ^ 2 ≤ 2 * (1 + BC) := by
        rw [← hH_add.tsum_eq]
        exact hH_add.summable.sum_le_tsum s fun _ _ => sq_nonneg _
      rw [← hlhs] at hcs
      have hprod_le :
          (∑ x ∈ s, |p x - q x|) ^ 2 ≤ (2 * Real.sqrt (1 - BC ^ 2)) ^ 2 := by
        have hnn1 : 0 ≤ ∑ x ∈ s, |Real.sqrt (p x) - Real.sqrt (q x)| ^ 2 :=
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hnn2 : 0 ≤ 2 * (1 + BC) := by linarith
        have hmul := mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by linarith)
        have h1bc : 0 ≤ 1 - BC ^ 2 := by nlinarith
        have hsq_rhs : (2 * Real.sqrt (1 - BC ^ 2)) ^ 2 = 2 * (1 - BC) * (2 * (1 + BC)) := by
          rw [mul_pow, Real.sq_sqrt h1bc]
          ring
        linarith
      exact le_of_sq_le_sq hprod_le (by positivity)
    have htsum_le : (∑' x, |p x - q x|) ≤ 2 * Real.sqrt (1 - BC ^ 2) :=
      habs_sum.tsum_le_of_sum_le hfin
    linarith
  have hsqrt_le : Real.sqrt (1 - BC ^ 2) ≤ 1 - (1 / 2) * BC ^ 2 := by
    rw [Real.sqrt_le_iff]
    constructor
    · nlinarith [hBC_pos, hBC_le1]
    · nlinarith [sq_nonneg (BC ^ 2)]
  have hhell_le_kl : ∑ i : Fin m, (Real.sqrt (μ i) - Real.sqrt (ν i)) ^ 2 ≤ poissonKL μ ν := by
    unfold poissonKL
    apply Finset.sum_le_sum
    intro i _
    have ht : 0 < Real.sqrt (ν i / μ i) := Real.sqrt_pos.mpr (div_pos (hν i) (hμ i))
    have hlog := Real.log_le_sub_one_of_pos ht
    rw [Real.log_sqrt (div_pos (hν i) (hμ i)).le, Real.log_div (hν i).ne' (hμ i).ne'] at hlog
    have hlog_sym : Real.log (μ i / ν i) = Real.log (μ i) - Real.log (ν i) :=
      Real.log_div (hμ i).ne' (hν i).ne'
    have hmul := mul_le_mul_of_nonneg_left hlog
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hμ i).le)
    have hsqrt_id : μ i * Real.sqrt (ν i / μ i) = Real.sqrt (μ i * ν i) := by
      calc
        μ i * Real.sqrt (ν i / μ i)
            = Real.sqrt (μ i ^ 2) * Real.sqrt (ν i / μ i) := by rw [Real.sqrt_sq (hμ i).le]
        _ = Real.sqrt (μ i ^ 2 * (ν i / μ i)) :=
          (Real.sqrt_mul (sq_nonneg (μ i)) (ν i / μ i)).symm
        _ = Real.sqrt (μ i * ν i) := by
          congr 1
          field_simp [(hμ i).ne']
    have hsqμ : Real.sqrt (μ i) ^ 2 = μ i := Real.sq_sqrt (hμ i).le
    have hsqν : Real.sqrt (ν i) ^ 2 = ν i := Real.sq_sqrt (hν i).le
    have hmul_sq : Real.sqrt (μ i * ν i) = Real.sqrt (μ i) * Real.sqrt (ν i) :=
      Real.sqrt_mul (hμ i).le (ν i)
    have hterm :
        2 * μ i * (Real.sqrt (ν i / μ i) - 1) = 2 * Real.sqrt (μ i * ν i) - 2 * μ i := by
      calc
        2 * μ i * (Real.sqrt (ν i / μ i) - 1)
            = 2 * (μ i * Real.sqrt (ν i / μ i)) - 2 * μ i := by ring
        _ = 2 * Real.sqrt (μ i * ν i) - 2 * μ i := by rw [hsqrt_id]
    rw [hterm] at hmul
    rw [hlog_sym]
    nlinarith
  have hexp_le : Real.exp (-poissonKL μ ν) ≤ BC ^ 2 := by
    have hBCsq : BC ^ 2 = Real.exp (-∑ i, (Real.sqrt (μ i) - Real.sqrt (ν i)) ^ 2) := by
      dsimp [BC]
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    rw [hBCsq]
    exact Real.exp_le_exp.mpr (neg_le_neg hhell_le_kl)
  linarith

theorem unconditional_dfe_resolution_floor {S : Type*} [Fintype S]
    (ρ₁ ρ₂ : Law S) (γ : S → ℝ) {A θ : ℝ} {n k : ℕ}
    (hA : 0 < A) (hθ : 0 < θ) (hn : 2 ≤ n) (hγ : ∀ s, |γ s| ≤ A)
    (hmom : ∀ m ∈ Finset.Icc 2 (k + 1),
      ∑ s, ρ₁.mass s * dfeTau m (γ s) = ∑ s, ρ₂.mass s * dfeTau m (γ s))
    (hθ_le : θ ≤ dfeResolutionConst A * (((k + 1).factorial : ℝ) / A ^ (k + 1)) ^ 2)
    (φ : (Fin (n - 1) → ℕ) → ℝ) (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) :
    poissonKL (dfeMeanSfs θ ρ₁ γ n) (dfeMeanSfs θ ρ₂ γ n) ≤ 1 ∧
      Real.exp (-1) / 2 ≤
        (∑' x, indepPoissonPmf (dfeMeanSfs θ ρ₂ γ n) x * φ x) +
          (1 - ∑' x, indepPoissonPmf (dfeMeanSfs θ ρ₁ γ n) x * φ x) := by
  let μ₁ := dfeMeanSfs θ ρ₁ γ n
  let μ₂ := dfeMeanSfs θ ρ₂ γ n
  have hμ₁ : ∀ i, 0 < μ₁ i := dfeMeanSfs_pos ρ₁ γ hθ hA hγ hn
  have hμ₂ : ∀ i, 0 < μ₂ i := dfeMeanSfs_pos ρ₂ γ hθ hA hγ hn
  have hcpos : 0 < dfeResolutionConst A := dfeResolutionConst_pos hA
  have hfac : 0 < ((k + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (k + 1))
  have hpow : 0 < A ^ (k + 1) := pow_pos hA (k + 1)
  have hCpos : 0 < dfeResolutionConst A * (((k + 1).factorial : ℝ) / A ^ (k + 1)) ^ 2 := by
    positivity
  have hKL1 : poissonKL μ₁ μ₂ ≤ 1 := by
    calc
      poissonKL μ₁ μ₂ ≤ ∑ i : Fin (n - 1), (μ₁ i - μ₂ i) ^ 2 / μ₂ i :=
        poissonKL_le_chisq μ₁ μ₂ hμ₁ hμ₂
      _ ≤ θ / (dfeResolutionConst A * (((k + 1).factorial : ℝ) / A ^ (k + 1)) ^ 2) :=
        dfe_moment_match_chisq_le ρ₁ ρ₂ γ hA hθ hn hγ hmom
      _ ≤ 1 := (div_le_one hCpos).mpr hθ_le
  refine ⟨hKL1, ?_⟩
  have hbh := indepPoisson_bretagnolle_huber hμ₁ hμ₂ φ hφ
  have hexp : Real.exp (-1) ≤ Real.exp (-poissonKL μ₁ μ₂) :=
    Real.exp_le_exp.mpr (by linarith)
  linarith

end IndepPoissonAndResolutionFloor

end Rhone.Statistics.EValues
