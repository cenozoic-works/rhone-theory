/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.WrightFisher
public import Mathlib.Analysis.SpecialFunctions.Choose
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Poisson approximation along arbitrary increasing census filters -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain

open Finset Filter Asymptotics
open scoped Topology

def poissonCountWeight (μ : ℝ) (j : ℕ) : ℝ :=
  Real.exp (-μ) * μ ^ j / (j.factorial : ℝ)

theorem tendsto_binomRow_of_intensity {ι : Type*} {l : Filter ι}
    (N : ι → ℕ) (q : ι → ℝ) (j : ℕ) {m : ℝ} (hN : Tendsto N l atTop)
    (h : Tendsto (fun x => (N x : ℝ) * q x) l (𝓝 m)) :
    Tendsto (fun x => binomRow (N x) (q x) j) l (𝓝 (poissonCountWeight m j)) := by
  have hn : Tendsto (fun x => (N x : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hN
  have hp : ∀ᶠ x in l, 0 < N x := hN.eventually (eventually_gt_atTop 0)
  have hq : Tendsto q l (𝓝 0) := by
    apply (h.div_atTop hn).congr'
    filter_upwards [hp] with x hx
    exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hx.ne')
  have hAbs : Tendsto (fun x => |q x|) l (𝓝 0) := by simpa using hq.abs
  have hlarge : ∀ᶠ x in l, |q x| < 1 := hAbs.eventually (Iio_mem_nhds zero_lt_one)
  have herr : Tendsto (fun x => |(N x : ℝ) * q x| * |q x| / (1 - |q x|)) l (𝓝 0) := by
    have hh := (h.abs.mul hAbs).div (hAbs.const_sub 1) (by norm_num)
    simpa only [Pi.div_def, mul_zero, sub_zero, zero_div] using hh
  have hlog : Tendsto (fun x => (N x : ℝ) * Real.log (1 - q x)) l (𝓝 (-m)) := by
    apply h.neg.congr_dist
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ herr
    filter_upwards [hlarge] with x hx
    rw [Real.dist_eq, show -((N x : ℝ) * q x) - (N x : ℝ) * Real.log (1 - q x) =
      -((N x : ℝ) * (q x + Real.log (1 - q x))) by ring, abs_neg, abs_mul, abs_mul]
    have hlogerr : |q x + Real.log (1 - q x)| ≤ |q x| ^ 2 / (1 - |q x|) := by
      simpa using Real.abs_log_sub_add_sum_range_le hx 1
    refine (mul_le_mul_of_nonneg_left hlogerr (abs_nonneg _)).trans_eq ?_
    ring
  have hexp : Tendsto (fun x => (1 - q x) ^ (N x)) l (𝓝 (Real.exp (-m))) := by
    apply ((Real.continuous_exp.tendsto _).comp hlog).congr'
    filter_upwards [hlarge] with x hx
    have hx' : 0 < 1 - q x := sub_pos.mpr ((le_abs_self _).trans_lt hx)
    change Real.exp ((N x : ℝ) * Real.log (1 - q x)) = _
    rw [Real.exp_nat_mul, Real.exp_log hx']
  have hc : Tendsto (fun x => (N x).choose j * q x ^ j : ι → ℝ) l
      (𝓝 (m ^ j / (j.factorial : ℝ))) := by
    have he := ((isEquivalent_choose j).comp_tendsto hN).mul
      (IsEquivalent.refl (u := fun x => q x ^ j) (l := l))
    apply he.tendsto_nhds_iff.mpr
    apply ((h.pow j).div_const (j.factorial : ℝ)).congr
    intro x
    simp only [Function.comp_apply, Pi.mul_apply, mul_pow]
    ring
  have hbase : Tendsto (fun x => 1 - q x) l (𝓝 1) := by simpa using hq.const_sub 1
  have hinv : Tendsto (fun x => ((1 - q x) ^ j)⁻¹) l (𝓝 1) := by
    simpa using (hbase.pow j).inv₀ (by simp)
  have htail : Tendsto (fun x => (1 - q x) ^ (N x - j)) l (𝓝 (Real.exp (-m))) := by
    have hh := hexp.mul hinv
    rw [mul_one] at hh
    apply hh.congr'
    filter_upwards [hlarge, hN.eventually (eventually_ge_atTop j)] with x hx hj
    have hx' := (sub_pos.mpr ((le_abs_self (q x)).trans_lt hx)).ne'
    exact (pow_sub₀ _ hx' hj).symm
  unfold poissonCountWeight
  have hOut := hc.mul htail
  rwa [mul_comm (m ^ j / (j.factorial : ℝ)), ← mul_div_assoc] at hOut

theorem eventually_binomRow_close_of_intensity (m : ℝ) (j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ y : ℝ, |y - m| < δ →
      |binomRow (n + 1) (y / ((n + 1 : ℕ) : ℝ)) j - poissonCountWeight m j| ≤ ε := by
  let l := (atTop : Filter ℕ) ×ˢ 𝓝 m
  let N (x : ℕ × ℝ) := x.1 + 1
  let q (x : ℕ × ℝ) := x.2 / (N x : ℝ)
  have hN : Tendsto N l atTop := (tendsto_add_atTop_nat 1).comp tendsto_fst
  have hq : Tendsto (fun x => (N x : ℝ) * q x) l (𝓝 m) := by
    apply tendsto_snd.congr
    intro x
    exact (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero x.1))).symm
  have h := (Metric.tendsto_nhds.mp (tendsto_binomRow_of_intensity N q j hN hq)) ε hε
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.mp h
  obtain ⟨δ, hδ, hclose⟩ := Metric.eventually_nhds_iff.mp hQ
  refine ⟨δ, hδ, hP.mono fun n hn y hy => ?_⟩
  have hh := hPQ hn (hclose (by simpa only [Real.dist_eq] using hy))
  exact le_of_lt (by simpa only [Real.dist_eq] using hh)

end Rhone.MarkovChain
