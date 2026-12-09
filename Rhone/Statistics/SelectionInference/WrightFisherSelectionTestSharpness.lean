/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.SelectionInference.WrightFisherWeakSelectionTesting

/-! # Attainable power-to-size ratios in one-generation weak-selection tests -/

@[expose] public section
namespace Rhone.Statistics

open Rhone.MarkovChain Filter Topology Set

theorem wfWeak_rowLikelihoodRatio_tendsto (σ : ℝ) (i j : ∀ N : ℕ, Fin (N+1)) {x y : ℝ}
    (hx : Tendsto (fun N => wfGridShare (i N)) atTop (𝓝 x))
    (hy : Tendsto (fun N => wfGridShare (j N)) atTop (𝓝 y)) (hx0 : 0<x) (hx1 : x<1) :
    Tendsto (fun N => wfSelectedRow N (σ/N) (i N) (j N) / wf N (i N) (j N)) atTop
      (𝓝 (Real.exp (σ*(y-x)))) := by
  let L (N : ℕ) := wfSelectionLogRatio N (σ/N) (i N) (j N)
  let a (N : ℕ) := wfGridShare (i N)
  let f (N : ℕ) := σ*(wfGridShare (j N)-a N) - σ^2/(2*N)*(a N*(1-a N))
  have hdec : Tendsto (fun N : ℕ => σ^2/(2*N)) atTop (𝓝 0) := by
    exact (tendsto_const_div_atTop_nhds_zero_nat (σ^2/2)).congr (fun n => by ring)
  have hf : Tendsto f atTop (𝓝 (σ*(y-x))) := by
    simpa only [f,a,zero_mul,sub_zero] using
      ((hy.sub hx).const_mul σ).sub (hdec.mul (hx.mul (tendsto_const_nhds.sub hx)))
  have herr : Tendsto (fun N => dist (L N) (f N)) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    · filter_upwards [eventually_ge_atTop 1] with N hN
      simpa only [Real.dist_eq,L,f,a] using wfWeakRow_error hN σ (i N) (j N)
    · exact tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop)
  have hL : Tendsto L atTop (𝓝 (σ*(y-x))) := hf.congr_dist (by simpa only [dist_comm] using herr)
  apply (Real.continuous_exp.continuousAt.tendsto.comp hL).congr'
  filter_upwards [hx.eventually_const_lt hx0,hx.eventually_lt_const hx1] with N h0 h1
  have hmass : 0 < wf N (i N) (j N) := by
    change 0 < ((N.choose (j N):ℕ):ℝ) * (wfGridShare (i N))^(j N:ℕ) *
      (1-wfGridShare (i N))^(N-(j N:ℕ))
    have hc : 0 < N.choose (j N) := Nat.choose_pos (Fin.is_le (j N))
    have hq : 0 < 1-wfGridShare (i N) := sub_pos.mpr h1
    positivity
  rw [wfSelectedRow_tilt,mul_div_cancel_left₀ _ hmass.ne']
  rfl

theorem wfWeak_extreme_test_ratio_tendsto (σ : ℝ) (i : ∀ N : ℕ, Fin (N+1)) {x : ℝ}
    (hx : Tendsto (fun N => wfGridShare (i N)) atTop (𝓝 x)) (h0 : 0<x) (h1 : x<1) :
    let j (N : ℕ) : Fin (N+1) := if 0 ≤ σ then Fin.last N else 0
    Tendsto (fun N => wfSelectedRow N (σ/N) (i N) (j N) / wf N (i N) (j N)) atTop
      (𝓝 (Real.exp (max σ 0-σ*x))) := by
  dsimp only
  by_cases h : 0 ≤ σ
  · simp only [ite_eq_left h,max_eq_left h]
    rw [show σ-σ*x=σ*(1-x) by ring]
    apply wfWeak_rowLikelihoodRatio_tendsto _ _ _ hx _ h0 h1
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 1] with N hN
    simp [wfGridShare,(Nat.cast_pos.mpr hN : 0 < (N:ℝ)).ne']
  · simp only [ite_eq_right h,max_eq_right (le_of_not_ge h)]
    rw [show 0-σ*x=σ*(0-x) by ring]
    apply wfWeak_rowLikelihoodRatio_tendsto _ _ _ hx _ h0 h1
    simp [wfGridShare]

end Rhone.Statistics
