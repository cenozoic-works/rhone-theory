/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Analysis.PolynomialL2InteriorBound
public import Rhone.Diffusion.WrightFisher.Mutation.Beta
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! # Uniform norm bounds from the neutral stationary squared integral -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Set Polynomial ProbabilityTheory Filter

theorem beta_polynomial_eval_abs_le_of_integral_sq
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ c > 0, ∀ (p : ℝ[X]) (n : ℕ), p.natDegree ≤ n →
      ∀ x ∈ Icc (0 : ℝ) 1,
        |p.eval x| ≤ ((n : ℝ) + 1) * (4 * ((n : ℝ) + 1)) ^ n *
          Real.sqrt (4 * ((n : ℝ) + 1) * (∫ y, p.eval y ^ 2 ∂betaMeasure a b) / c) := by
  let S := Icc (1 / 4 : ℝ) (3 / 4)
  have hSc : IsCompact S := isCompact_Icc
  have hSn : S.Nonempty := nonempty_Icc.mpr (by norm_num)
  have hS0 : ∀ x ∈ S, 0 < x ∧ x < 1 := by
    intro x hx
    change (1 / 4 : ℝ) ≤ x ∧ x ≤ 3 / 4 at hx
    constructor <;> linarith [hx.1, hx.2]
  have hDc : ContinuousOn (wrightDensity a b) S := by
    have hx : ContinuousOn (fun x : ℝ => x ^ (a - 1)) S :=
      continuous_id.continuousOn.rpow_const fun x hx => Or.inl (hS0 x hx).1.ne'
    have hy : ContinuousOn (fun x : ℝ => (1 - x) ^ (b - 1)) S :=
      (continuous_const.sub continuous_id).continuousOn.rpow_const fun x hx =>
        Or.inl (sub_pos.mpr (hS0 x hx).2).ne'
    exact hx.mul hy
  obtain ⟨x₀, hx₀, hmin⟩ := hSc.exists_isMinOn hSn hDc
  let m := wrightDensity a b x₀
  have hm : 0 < m :=
    mul_pos (Real.rpow_pos_of_pos (hS0 _ hx₀).1 _) (Real.rpow_pos_of_pos
      (sub_pos.mpr (hS0 _ hx₀).2) _)
  let c := m / beta a b
  have hbeta : 0 < beta a b := beta_pos ha hb
  have hc : 0 < c := div_pos hm hbeta
  refine ⟨c, hc, ?_⟩
  intro p n hp x hx
  let f (y : ℝ) := p.eval y ^ 2
  have hf : Continuous f := p.continuous.pow 2
  have hi : IntegrableOn f S := hf.continuousOn.integrableOn_compact hSc
  have hpI : IntervalIntegrable (fun y => f y * wrightDensity a b y) volume 0 1 :=
    (intervalIntegrable_wrightDensity ha hb).continuousOn_mul hf.continuousOn
  have hSub : S ⊆ Ioo (0 : ℝ) 1 := hS0
  have hpI' : IntegrableOn (fun y => f y * wrightDensity a b y) (Ioo 0 1) :=
    hpI.1.mono_set Ioo_subset_Ioc_self
  have hloc : m * (∫ y in S, f y) ≤ ∫ y in S, f y * wrightDensity a b y := by
    rw [← integral_const_mul]
    apply setIntegral_mono_on (hi.const_mul _) (hpI'.mono_set hSub) measurableSet_Icc
    intro y hy
    rw [mul_comm m (f y)]
    exact mul_le_mul_of_nonneg_left (hmin hy) (sq_nonneg _)
  have hglob : (∫ y in S, f y * wrightDensity a b y) ≤
      ∫ y in (0 : ℝ)..1, f y * wrightDensity a b y := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    apply setIntegral_mono_set hpI'
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      exact mul_nonneg (sq_nonneg _) (mul_nonneg (Real.rpow_pos_of_pos hy.1 _).le
        (Real.rpow_pos_of_pos (sub_pos.mpr hy.2) _).le)
    · exact Filter.Eventually.of_forall hSub
  have hE : (∫ y in S, f y) ≤ (∫ y, f y ∂betaMeasure a b) / c := by
    rw [integral_betaMeasure_eq_wrightDensity ha hb f hf, le_div_iff₀ hc]
    have h := hloc.trans hglob
    have h' := mul_le_mul_of_nonneg_left h (one_div_pos.mpr hbeta).le
    dsimp only [c]
    convert h' using 1
    ring
  have hI := Rhone.Analysis.polynomial_eval_abs_le_of_interior_L2 p hp
    (a := (1 / 4 : ℝ)) (b := (3 / 4 : ℝ)) (by norm_num) (by norm_num) (by norm_num) hx
  dsimp only at hI
  have hd : (3 / 4 - 1 / 4 : ℝ) / (2 * ((n : ℝ) + 1)) = (4 * ((n : ℝ) + 1))⁻¹ := by
    field_simp
    ring
  rw [hd, inv_inv, div_inv_eq_mul] at hI
  refine hI.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity))
  change (∫ y in S, f y) * (4 * ((n : ℝ) + 1)) ≤
    4 * ((n : ℝ) + 1) * (∫ y, f y ∂betaMeasure a b) / c
  rw [mul_comm (∫ y in S, f y), mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hE (by positivity)

theorem summable_polynomial_basis_quadratic_weight {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℕ =>
      Real.exp (-t * (n : ℝ) ^ 2) * (4 * ((n : ℝ) + 1)) ^ (2 * n + 3)) := by
  let base (n : ℕ) := 4 * ((n : ℝ) + 1)
  have hbase (n : ℕ) : 0 < base n := by unfold base; positivity
  have hlim : Tendsto base atTop atTop := by
    refine tendsto_atTop.mpr fun x => ?_
    filter_upwards [tendsto_atTop.mp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop) x] with n hn
    exact hn.trans (by unfold base; linarith [Nat.cast_nonneg (α := ℝ) n])
  have hLog : ∀ᶠ n in atTop, Real.log (base n) ≤ t / 32 * ((n : ℝ) + 1) := by
    filter_upwards [hlim.eventually (Real.isLittleO_log_id_atTop.def (c := t / 128)
      (by positivity))] with n hn
    have hh : ‖Real.log (base n)‖ ≤ t / 128 * ‖base n‖ := hn
    rw [Real.norm_of_nonneg (hbase n).le] at hh
    have hle := (le_abs_self (Real.log (base n))).trans hh
    dsimp only [base] at hle
    change Real.log (4 * ((n : ℝ) + 1)) ≤ t / 32 * ((n : ℝ) + 1)
    linarith
  have hS : Summable (fun n : ℕ => Real.exp ((n : ℝ) * (-(t / 2)))) :=
    Real.summable_exp_nat_mul_iff.mpr (by linarith)
  apply hS.of_norm_bounded_eventually_nat
  filter_upwards [hLog, eventually_ge_atTop (1 : ℕ)] with n hn hn1
  let m : ℝ := n
  let k : ℕ := 2 * n + 3
  have hm : 1 ≤ m := by
    change 1 ≤ (n : ℝ)
    exact_mod_cast hn1
  have hk : (k : ℝ) ≤ 5 * m := by
    dsimp only [k, m]
    push_cast
    linarith
  have hcoef : (k : ℝ) * Real.log (base n) ≤ t / 2 * m ^ 2 := by
    calc
      _ ≤ (k : ℝ) * (t / 32 * (m + 1)) := mul_le_mul_of_nonneg_left hn (by positivity)
      _ ≤ (5 * m) * (t / 32 * (m + 1)) :=
        mul_le_mul_of_nonneg_right hk (by positivity)
      _ ≤ (5 * m) * (t / 32 * (2 * m)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
          (by positivity)
      _ ≤ _ := by nlinarith [mul_nonneg ht.le (sq_nonneg m)]
  have hSq : m ≤ m ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hm) (show 0 ≤ m by linarith)]
  have hPow : base n ^ k = Real.exp ((k : ℝ) * Real.log (base n)) := by
    rw [Real.exp_nat_mul, Real.exp_log (hbase n)]
  change ‖Real.exp (-t * m ^ 2) * base n ^ k‖ ≤ Real.exp (m * (-(t / 2)))
  rw [hPow, ← Real.exp_add, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
  calc
    _ ≤ -(t / 2) * m ^ 2 := by linarith only [hcoef]
    _ ≤ _ := by rw [mul_comm m]; exact mul_le_mul_of_nonpos_left hSq (by linarith)

theorem neutral_polynomial_spectral_series_tendstoUniformlyOn
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (p : ℕ → ℝ[X]) (hp : ∀ n, (p n).natDegree ≤ n)
    (hnorm : ∀ n, (∫ y, (p n).eval y ^ 2 ∂betaMeasure a b) = 1)
    {t : ℝ} (ht : 0 < t) :
    let term (n : ℕ) (xy : ℝ × ℝ) :=
      Real.exp (-((n : ℝ) * ((n : ℝ) - 1 + a + b) / 2) * t) *
        (p n).eval xy.1 * (p n).eval xy.2
    TendstoUniformlyOn (fun N xy => ∑ n ∈ Finset.range N, term n xy)
      (fun xy => ∑' n, term n xy) atTop (Icc 0 1 ×ˢ Icc 0 1) := by
  intro term
  obtain ⟨c, hc, hBound⟩ := beta_polynomial_eval_abs_le_of_integral_sq ha hb
  let base (n : ℕ) := 4 * ((n : ℝ) + 1)
  let k (n : ℕ) := ((n : ℝ) + 1) * base n ^ n * Real.sqrt (base n / c)
  have hbase (n : ℕ) : 0 < base n := by unfold base; positivity
  have hk (n : ℕ) : 0 ≤ k n := by unfold k; positivity
  have hB (n : ℕ) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : |(p n).eval x| ≤ k n := by
    simpa only [k, base, hnorm n, mul_one] using hBound (p n) n (hp n) x hx
  have hSq (n : ℕ) : k n ^ 2 ≤ base n ^ (2 * n + 3) / c := by
    have hleft : ((n : ℝ) + 1) ≤ base n := by
      unfold base
      linarith [Nat.cast_nonneg n (α := ℝ)]
    have hn0 : 0 ≤ (n : ℝ) + 1 := by positivity
    have hm : ((n : ℝ) + 1) ^ 2 ≤ base n ^ 2 := pow_le_pow_left₀ hn0 hleft _
    unfold k
    rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg (hbase n).le hc.le)]
    calc
      _ ≤ base n ^ 2 * (base n ^ n) ^ 2 * (base n / c) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm (sq_nonneg _)) (by positivity)
      _ = _ := by
        rw [← pow_mul, mul_comm n 2, ← mul_div_assoc, ← pow_add, ← pow_succ]
        congr 2
        omega
  have hS := (summable_polynomial_basis_quadratic_weight (t := t / 4) (by positivity)).div_const c
  refine tendstoUniformlyOn_tsum_nat_eventually hS ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn xy hxy
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hRate : (n : ℝ) ^ 2 / 4 ≤ (n : ℝ) * ((n : ℝ) - 1 + a + b) / 2 := by
    have hh : (n : ℝ) / 2 ≤ (n : ℝ) - 1 + a + b := by linarith
    linarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) n)]
  have hexp : Real.exp (-((n : ℝ) * ((n : ℝ) - 1 + a + b) / 2) * t) ≤
      Real.exp (-(t / 4) * (n : ℝ) ^ 2) := by
    apply Real.exp_le_exp.mpr
    linarith [mul_le_mul_of_nonneg_right hRate ht.le]
  change ‖term n xy‖ ≤
    (Real.exp (-(t / 4) * (n : ℝ) ^ 2) * base n ^ (2 * n + 3)) / c
  simp only [term, Real.norm_eq_abs, abs_mul, Real.abs_exp]
  have hProduct : |(p n).eval xy.1| * |(p n).eval xy.2| ≤ base n ^ (2 * n + 3) / c := by
    calc
      _ ≤ k n * k n :=
        mul_le_mul (hB n xy.1 hxy.1) (hB n xy.2 hxy.2) (abs_nonneg _) (hk n)
      _ = k n ^ 2 := (pow_two _).symm
      _ ≤ _ := hSq n
  calc
    _ ≤ Real.exp (-(t / 4) * (n : ℝ) ^ 2) * (base n ^ (2 * n + 3) / c) := by
      rw [mul_assoc]
      exact mul_le_mul hexp hProduct (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (Real.exp_pos _).le
    _ = _ := (mul_div_assoc ..).symm

end Rhone.Diffusion
