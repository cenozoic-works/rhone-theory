/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.Semigroup
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.Algebra.Order.Floor

/-! # First-jump renewal and finite-jump approximation of finite chain semigroups -/

@[expose] public section

noncomputable section

namespace Rhone.MarkovChain.RateChain

open Finset MeasureTheory Filter Topology
open scoped Matrix

variable {S : Type*} [Fintype S] [DecidableEq S] (R : RateChain S)

theorem generator_eq_rate_mul_jumpChain_sub (x z : S) :
    R.Q x z = R.rate x * R.jumpChain.P x z - if x = z then R.rate x else 0 := by
  by_cases h : R.rate x = 0
  · by_cases he : x = z
    · subst z
      simp [h, show R.Q x x = -R.rate x by simp [rate]]
    · have hle : R.Q x z ≤ R.rate x := by
        rw [R.rate_eq_sum]
        exact single_le_sum (fun y hy => R.off_diag_nonneg x y (ne_of_mem_erase hy).symm)
          (mem_erase.mpr ⟨Ne.symm he, mem_univ _⟩)
      have hz : R.Q x z = 0 := le_antisymm (hle.trans_eq h) (R.off_diag_nonneg x z he)
      simp [h, hz]
  · by_cases he : x = z
    · subst z
      simpa [jumpChain_P, jumpMatrix, h] using (show R.Q x x = -R.rate x by simp [rate])
    · rw [R.jumpChain_P_of_ne h he, ite_eq_right he, sub_zero]
      field_simp

theorem semigroup_eq_firstJump (t : ℝ) (x y : S) :
    R.semigroup t x y =
      Real.exp (-(R.rate x * t)) * (if x = y then 1 else 0) +
        ∫ u in (0 : ℝ)..t, R.rate x * Real.exp (-(R.rate x * (t - u))) *
          ∑ z, R.jumpChain.P x z * R.semigroup u z y := by
  let r := R.rate x
  let J (u : ℝ) := ∑ z, R.jumpChain.P x z * R.semigroup u z y
  have hJ : Continuous J :=
    continuous_finsetSum _ fun z _ =>
      continuous_const.mul (continuous_iff_continuousAt.mpr
        fun u => (R.hasDerivAt_semigroup u z y).continuousAt)
  have hd (u : ℝ) : HasDerivAt (fun v => Real.exp (r * v) * R.semigroup v x y)
      (Real.exp (r * u) * (r * J u)) u := by
    have hexp : HasDerivAt (fun v : ℝ => Real.exp (r * v)) (Real.exp (r * u) * r) u := by
      simpa only [mul_one, id_eq] using ((hasDerivAt_id u).const_mul r).exp
    have hQ : (R.Q * R.semigroup u) x y = r * J u - r * R.semigroup u x y := by
      simp only [Matrix.mul_apply, R.generator_eq_rate_mul_jumpChain_sub, sub_mul,
        sum_sub_distrib, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
      simp only [J, r, mul_sum, mul_assoc]
    convert hexp.mul (R.hasDerivAt_semigroup' u x y) using 1
    rw [hQ]
    ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_const.mul hJ)).intervalIntegrable 0 t)
  have h0 : Real.exp (r * 0) * R.semigroup 0 x y = if x = y then 1 else 0 := by
    simp [R.semigroup_zero, Matrix.one_apply]
  rw [h0] at hFTC
  have hmul : Real.exp (- (r * t)) * Real.exp (r * t) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hformula : R.semigroup t x y = Real.exp (- (r * t)) *
      ((if x = y then 1 else 0) + ∫ u in (0 : ℝ)..t, Real.exp (r * u) * (r * J u)) := by
    rw [hFTC]
    ring_nf
    rw [hmul, one_mul]
  rw [hformula, mul_add, ← intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro u _
  calc
    Real.exp (-(r * t)) * (Real.exp (r * u) * (r * J u)) =
        r * (Real.exp (-(r * t)) * Real.exp (r * u)) * J u := by ring
    _ = r * Real.exp (-(r * (t - u))) * J u := by
      rw [← Real.exp_add, show -(r * t) + r * u = -(r * (t - u)) by ring]

theorem semigroup_eq_firstJump_elapsed (t : ℝ) (x y : S) :
    R.semigroup t x y =
      Real.exp (-(R.rate x * t)) * (if x = y then 1 else 0) +
        ∫ u in (0 : ℝ)..t, R.rate x * Real.exp (-(R.rate x * u)) *
          ∑ z, R.jumpChain.P x z * R.semigroup (t - u) z y := by
  rw [R.semigroup_eq_firstJump t x y]
  have he := intervalIntegral.integral_comp_sub_left
    (fun u => R.rate x * Real.exp (-(R.rate x * u)) *
      ∑ z, R.jumpChain.P x z * R.semigroup (t - u) z y) (a := (0 : ℝ)) (b := t) t
  simpa only [sub_self, sub_zero, sub_sub_cancel] using congrArg
    (fun q => Real.exp (-(R.rate x * t)) * (if x = y then 1 else 0) + q) he

def firstJumpApprox : ℕ → ℝ → S → S → ℝ
  | 0, t, x, y => Real.exp (-(R.rate x * t)) * (if x = y then 1 else 0)
  | k + 1, t, x, y =>
    Real.exp (-(R.rate x * t)) * (if x = y then 1 else 0) +
      ∫ u in (0 : ℝ)..t, R.rate x * Real.exp (-(R.rate x * (t - u))) *
        ∑ z, R.jumpChain.P x z * firstJumpApprox k u z y

theorem firstJumpApprox_succ_eq_elapsed (k : ℕ) (t : ℝ) (x y : S) :
    R.firstJumpApprox (k + 1) t x y = R.firstJumpApprox 0 t x y +
      ∫ u in (0 : ℝ)..t, R.rate x * Real.exp (-(R.rate x * u)) *
        ∑ z, R.jumpChain.P x z * R.firstJumpApprox k (t - u) z y := by
  change R.firstJumpApprox 0 t x y +
    (∫ u in (0 : ℝ)..t, R.rate x * Real.exp (-(R.rate x * (t - u))) *
      ∑ z, R.jumpChain.P x z * R.firstJumpApprox k u z y) = _
  have he := intervalIntegral.integral_comp_sub_left
    (fun u => R.rate x * Real.exp (-(R.rate x * u)) *
      ∑ z, R.jumpChain.P x z * R.firstJumpApprox k (t - u) z y)
    (a := (0 : ℝ)) (b := t) t
  simpa only [sub_self, sub_zero, sub_sub_cancel] using congrArg
    (fun q => R.firstJumpApprox 0 t x y + q) he

theorem continuous_firstJumpApprox (k : ℕ) (x y : S) :
    Continuous (fun t => R.firstJumpApprox k t x y) := by
  induction k generalizing x with
  | zero => unfold firstJumpApprox; fun_prop
  | succ k ih =>
    rw [show (fun t => R.firstJumpApprox (k + 1) t x y) =
      (fun t => R.firstJumpApprox 0 t x y +
        ∫ u in (0 : ℝ)..t, R.rate x * Real.exp (-(R.rate x * (t - u))) *
          ∑ z, R.jumpChain.P x z * R.firstJumpApprox k u z y) from rfl]
    have hbase : Continuous (fun t => R.firstJumpApprox 0 t x y) := by
      unfold firstJumpApprox
      fun_prop
    have hcore : Continuous (fun p : ℝ × ℝ =>
        R.rate x * Real.exp (-(R.rate x * (p.1 - p.2))) *
          ∑ z, R.jumpChain.P x z * R.firstJumpApprox k p.2 z y) := by
      apply Continuous.mul (by fun_prop)
      exact continuous_finsetSum _ (fun z _ => continuous_const.mul ((ih z).comp continuous_snd))
    exact hbase.add (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      hcore continuous_id)

private def firstJumpIntegrand (P : ℝ → S → S → ℝ) (t : ℝ) (x y : S) (u : ℝ) : ℝ :=
  R.rate x * Real.exp (-(R.rate x * (t - u))) * ∑ z, R.jumpChain.P x z * P u z y

private theorem continuous_firstJumpIntegrand {P : ℝ → S → S → ℝ}
    (hP : ∀ x y, Continuous (fun v => P v x y)) (t : ℝ) (x y : S) :
    Continuous (R.firstJumpIntegrand P t x y) := by
  apply Continuous.mul (by fun_prop)
  exact continuous_finsetSum _ (fun z _ => continuous_const.mul (hP z y))

omit [DecidableEq S] in
private theorem firstJumpIntegrand_nonneg_coeff (t u : ℝ) (x : S) :
    0 ≤ R.rate x * Real.exp (-(R.rate x * (t - u))) :=
  mul_nonneg (R.rate_nonneg x) (Real.exp_nonneg _)

private theorem continuous_semigroup_entry (x y : S) :
    Continuous (fun u => R.semigroup u x y) :=
  continuous_iff_continuousAt.mpr fun u => (R.hasDerivAt_semigroup u x y).continuousAt

theorem firstJumpApprox_bounds (k : ℕ) {t : ℝ} (ht : 0 ≤ t) (x y : S) :
    0 ≤ R.firstJumpApprox k t x y ∧ R.firstJumpApprox k t x y ≤ R.semigroup t x y := by
  induction k generalizing t x with
  | zero =>
    constructor
    · unfold firstJumpApprox
      split_ifs <;> positivity
    · rw [R.semigroup_eq_firstJump t x y]
      change R.firstJumpApprox 0 t x y ≤
        R.firstJumpApprox 0 t x y + ∫ u in (0 : ℝ)..t, R.firstJumpIntegrand R.semigroup t x y u
      exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg ht fun u hu =>
        mul_nonneg (R.firstJumpIntegrand_nonneg_coeff t u x)
          (sum_nonneg fun z _ => mul_nonneg (R.jumpChain.nonneg _ _)
            (R.semigroup_nonneg hu.1 _ _)))
  | succ k ih =>
    change 0 ≤ R.firstJumpApprox 0 t x y +
        (∫ u in (0 : ℝ)..t, R.firstJumpIntegrand (R.firstJumpApprox k) t x y u) ∧
      R.firstJumpApprox 0 t x y +
        (∫ u in (0 : ℝ)..t, R.firstJumpIntegrand (R.firstJumpApprox k) t x y u) ≤
          R.semigroup t x y
    have hb : 0 ≤ R.firstJumpApprox 0 t x y := by
      unfold firstJumpApprox
      split_ifs <;> positivity
    constructor
    · exact add_nonneg hb (intervalIntegral.integral_nonneg ht fun u hu =>
        mul_nonneg (R.firstJumpIntegrand_nonneg_coeff t u x)
          (sum_nonneg fun z _ => mul_nonneg (R.jumpChain.nonneg _ _) (ih hu.1 z).1))
    · rw [R.semigroup_eq_firstJump t x y]
      apply add_le_add_right
      have hApprox :=
    R.continuous_firstJumpIntegrand (R.continuous_firstJumpApprox k) t x y
      have hSemi := R.continuous_firstJumpIntegrand R.continuous_semigroup_entry t x y
      refine intervalIntegral.integral_mono_on ht (hApprox.intervalIntegrable 0 t)
        (hSemi.intervalIntegrable 0 t) ?_
      intro u hu
      apply mul_le_mul_of_nonneg_left ?_ (R.firstJumpIntegrand_nonneg_coeff t u x)
      exact sum_le_sum fun z _ =>
        mul_le_mul_of_nonneg_left (ih hu.1 z).2 (R.jumpChain.nonneg _ _)

private theorem semigroup_sub_firstJumpApprox_succ (k : ℕ) (t : ℝ) (x y : S) :
    R.semigroup t x y - R.firstJumpApprox (k + 1) t x y =
      ∫ u in (0 : ℝ)..t, R.firstJumpIntegrand
        (fun v z w => R.semigroup v z w - R.firstJumpApprox k v z w) t x y u := by
  conv_lhs => rw [R.semigroup_eq_firstJump t x y]
  change (R.firstJumpApprox 0 t x y +
      ∫ u in (0 : ℝ)..t, R.firstJumpIntegrand R.semigroup t x y u) -
      (R.firstJumpApprox 0 t x y +
        ∫ u in (0 : ℝ)..t, R.firstJumpIntegrand (R.firstJumpApprox k) t x y u) = _
  have hSemi := R.continuous_firstJumpIntegrand R.continuous_semigroup_entry t x y
  have hApprox := R.continuous_firstJumpIntegrand (R.continuous_firstJumpApprox k) t x y
  rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
    (hSemi.intervalIntegrable 0 t) (hApprox.intervalIntegrable 0 t)]
  apply intervalIntegral.integral_congr
  intro u _
  simp only [firstJumpIntegrand, mul_sub, sum_sub_distrib]

theorem semigroup_sub_firstJumpApprox_le (k : ℕ) {t c : ℝ} (ht : 0 ≤ t) (hc : 0 ≤ c)
    (hR : ∀ z, R.rate z ≤ c) (x y : S) :
    R.semigroup t x y - R.firstJumpApprox k t x y ≤ (c * t) ^ k / k.factorial := by
  induction k generalizing t x with
  | zero =>
    have hle : R.semigroup t x y ≤ 1 := by
      rw [← R.semigroup_row_sum t x]
      exact single_le_sum (fun z _ => R.semigroup_nonneg ht x z) (mem_univ y)
    simpa using (sub_le_self _ (R.firstJumpApprox_bounds 0 ht x y).1).trans hle
  | succ k ih =>
    rw [R.semigroup_sub_firstJumpApprox_succ]
    have hcore (u : ℝ) (hu : u ∈ Set.Icc 0 t) :
        R.firstJumpIntegrand (fun v z w => R.semigroup v z w - R.firstJumpApprox k v z w) t x y u ≤
          c * ((c * u) ^ k / k.factorial) := by
      have hs : (∑ z, R.jumpChain.P x z *
          (R.semigroup u z y - R.firstJumpApprox k u z y)) ≤ (c * u) ^ k / k.factorial := by
        calc
          _ ≤ ∑ z, R.jumpChain.P x z * ((c * u) ^ k / k.factorial) :=
            sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (ih hu.1 z) (R.jumpChain.nonneg _ _)
          _ = _ := by rw [← sum_mul, R.jumpChain.row_sum, one_mul]
      have hpos : 0 ≤ (c * u) ^ k / (k.factorial : ℝ) :=
        div_nonneg (pow_nonneg (mul_nonneg hc hu.1) _) (by positivity)
      have he : Real.exp (-(R.rate x * (t - u))) ≤ 1 :=
        Real.exp_le_one_iff.mpr
          (neg_nonpos.mpr (mul_nonneg (R.rate_nonneg _) (sub_nonneg.mpr hu.2)))
      calc
        _ ≤ (R.rate x * Real.exp (-(R.rate x * (t - u)))) * ((c * u) ^ k / k.factorial) :=
          mul_le_mul_of_nonneg_left hs (R.firstJumpIntegrand_nonneg_coeff t u x)
        _ ≤ _ := mul_le_mul_of_nonneg_right
          ((mul_le_of_le_one_right (R.rate_nonneg _) he).trans (hR x)) hpos
    have hcont : Continuous (fun u : ℝ => c * ((c * u) ^ k / k.factorial)) := by fun_prop
    have hFcont := R.continuous_firstJumpIntegrand (fun z w =>
      (R.continuous_semigroup_entry z w).sub (R.continuous_firstJumpApprox k z w)) t x y
    refine (intervalIntegral.integral_mono_on ht (hFcont.intervalIntegrable 0 t)
      (hcont.intervalIntegrable 0 t) hcore).trans ?_
    apply le_of_eq
    have hpow (u : ℝ) : c * ((c * u) ^ k / k.factorial) =
        (c * c ^ k / k.factorial) * u ^ k := by rw [mul_pow]; ring
    simp_rw [hpow]
    rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (by omega : k + 1 ≠ 0),
      sub_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_pow, pow_succ c]
    have : (k.factorial : ℝ) ≠ 0 := by positivity
    have : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp

theorem tendsto_firstJumpApprox {t : ℝ} (ht : 0 ≤ t) (x y : S) :
    Tendsto (fun k => R.firstJumpApprox k t x y) atTop (𝓝 (R.semigroup t x y)) := by
  let c := ∑ z, R.rate z
  have hc : 0 ≤ c := sum_nonneg fun z _ => R.rate_nonneg z
  have hR (z : S) : R.rate z ≤ c :=
    single_le_sum (fun i _ => R.rate_nonneg i) (mem_univ z)
  have hb := FloorSemiring.tendsto_pow_div_factorial_atTop (c * t)
  have hl : Tendsto (fun k : ℕ => R.semigroup t x y - (c * t) ^ k / k.factorial) atTop
      (𝓝 (R.semigroup t x y)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hb
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
    (fun k => sub_le_comm.mp (R.semigroup_sub_firstJumpApprox_le k ht hc hR x y))
    (fun k => (R.firstJumpApprox_bounds k ht x y).2)

end Rhone.MarkovChain.RateChain
