/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Rhone.Diffusion.WrightFisher.StationarySerialMean
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecificLimits.FloorPow

/-! # Almost-sure convergence of the actual stationary serial sample mean. -/

@[expose] public section
namespace Rhone.Diffusion
open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped NNReal ENNReal BoundedContinuousFunction

theorem IsWrightFisherSelectionMutationInitialLaw.mutation_stationary_serial_mean_strong_law
    {theta1 theta2 : ℝ} (h1 : 0 < theta1) (h2 : 0 < theta2)
    {mu0 : Measure ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationInitialLaw 0 theta1 theta2 mu0 P)
    (hstat : ∀ t : ℝ≥0, P.map (fun w => w t) = mu0)
    (delta : ℝ≥0) (hdelta : 0 < delta) :
    ∀ᵐ w ∂P,
      Filter.Tendsto
        (fun n : ℕ => (1 / (n : ℝ)) *
          ∑ j : Fin n, w (((j : ℕ) : ℝ≥0) * delta))
        Filter.atTop (nhds (theta1 / (theta1 + theta2))) := by
  classical
  have : IsProbabilityMeasure P := hP.1
  let theta : ℝ := theta1+theta2
  let m : ℝ := theta1/theta
  let V : ℝ := theta1*theta2/(theta^2*(theta+1))
  let r : ℝ := Real.exp (-theta*(delta : ℝ)/2)
  let K : ℝ := V*(1+r)/(1-r)
  let A : ℕ → C(ℝ≥0,ℝ) → ℝ := fun n w =>
    (1/(n : ℝ))*∑ j : Fin n, w (((j : ℕ) : ℝ≥0)*delta)
  let c : ℕ → ℕ := fun k => (k+1)^2
  have htheta : 0 < theta := add_pos h1 h2
  have hd : 0 < (delta : ℝ) := by exact_mod_cast hdelta
  have hV : 0 < V := div_pos (mul_pos h1 h2)
    (mul_pos (pow_pos htheta 2) (by linarith))
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos htheta) hd)
      (by norm_num))
  have hD : 0 < 1-r := sub_pos.mpr hr1
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hc (k : ℕ) : 1 ≤ c k := by
    dsimp only [c]
    have h : 0 < (k+1)^2 := by positivity
    omega
  have hcR (k : ℕ) : 0 < (c k : ℝ) := by dsimp only [c]; positivity
  have hE (n : ℕ) (hn : 1 ≤ n) :=
    hP.mutation_stationary_serial_mean_error h1 h2 hstat delta hdelta n hn
  have hInt (n : ℕ) (hn : 1 ≤ n) : Integrable (fun w => (A n w-m)^2) P :=
    (hE n hn).2.2.1
  have hBound (n : ℕ) (hn : 1 ≤ n) : (∫ w, (A n w-m)^2 ∂P) ≤ K/(n : ℝ) := by
    have h : (∫ w, (A n w-m)^2 ∂P) ≤ V*(1+r)/((1-r)*(n : ℝ)) :=
      (hE n hn).2.2.2.2
    simpa only [K,div_div] using h
  have hBC (eps : ℝ) (heps : 0 < eps) :
      ∀ᵐ w ∂P, ∀ᶠ k : ℕ in atTop, (A (c k) w-m)^2 < eps := by
    let event : ℕ → Set C(ℝ≥0,ℝ) := fun k => {w | eps ≤ (A (c k) w-m)^2}
    have hProb (k : ℕ) :
        P (event k) ≤ ENNReal.ofReal ((K/eps)*(1/((k : ℝ)+1)^2)) := by
      have hm := mul_meas_ge_le_integral_of_nonneg
        (Eventually.of_forall fun w => sq_nonneg (A (c k) w-m)) (hInt (c k) (hc k)) eps
      change eps*P.real (event k) ≤ ∫ w, (A (c k) w-m)^2 ∂P at hm
      have hb := hBound (c k) (hc k)
      have hReal : P.real (event k) ≤ (K/eps)*(1/((k : ℝ)+1)^2) := by
        calc
          _ ≤ (K/(c k : ℝ))/eps := (le_div_iff₀ heps).mpr (by nlinarith)
          _ = _ := by simp only [c,Nat.cast_pow,Nat.cast_add,Nat.cast_one]; ring_nf
      rw [← ofReal_measureReal (μ := P) (s := event k)]
      exact ENNReal.ofReal_le_ofReal hReal
    have hs0 : Summable (fun k : ℕ => 1/((k : ℝ)+1)^2) := by
      simpa only [Nat.cast_add,Nat.cast_one] using
        (summable_nat_add_iff 1).mpr
          (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2 : ℕ)))
    have hs : Summable (fun k : ℕ => (K/eps)*(1/((k : ℝ)+1)^2)) := hs0.mul_left (K/eps)
    have hsum : (∑' k, P (event k)) ≠ ∞ :=
      ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum hProb)
    have h := ae_eventually_notMem hsum
    filter_upwards [h] with w hw
    exact hw.mono fun k hk => lt_of_not_ge hk
  have hAll : ∀ᵐ w ∂P, ∀ j : ℕ,
      ∀ᶠ k : ℕ in atTop, (A (c k) w-m)^2 < 1/((j : ℝ)+1) :=
    ae_all_iff.mpr (fun j => hBC _ (by positivity))
  have hctop : Tendsto c atTop atTop := by
    simpa only [c,Function.comp_def] using
      (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0) :
        Tendsto (fun k : ℕ => k^2) atTop atTop).comp (tendsto_add_atTop_nat 1)
  have hRatio : Tendsto (fun k : ℕ => (c (k+1) : ℝ)/(c k : ℝ)) atTop (nhds (1 : ℝ)) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1 |>.pow 2
    simp only [add_zero,one_pow] at h
    apply h.congr'
    exact Eventually.of_forall fun k => by
      simp only [c,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
      field_simp [(by positivity : (k : ℝ)+1 ≠ 0)]
  have hGrowth (a : ℝ) (ha : 1 < a) :
      ∀ᶠ k : ℕ in atTop, (c (k+1) : ℝ) ≤ a*(c k : ℝ) := by
    filter_upwards [hRatio.eventually (gt_mem_nhds ha)] with k hk
    exact ((div_lt_iff₀ (hcR k)).mp hk).le
  filter_upwards [hAll,hP.2.2.1] with w hw hmem
  have hSq : Tendsto (fun k : ℕ => (A (c k) w-m)^2) atTop (nhds (0 : ℝ)) := by
    apply Metric.tendsto_nhds.mpr
    intro eps heps
    obtain ⟨j,hj⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (gt_mem_nhds heps)).exists
    filter_upwards [hw j] with k hk
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (sq_nonneg _)]
    exact hk.trans hj
  have hSubseq : Tendsto (fun k : ℕ => A (c k) w) atTop (nhds m) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [Function.comp_def,Real.sqrt_sq_eq_abs,Real.sqrt_zero,Real.norm_eq_abs] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hSq
  let S : ℕ → ℝ := fun n => ∑ j ∈ Finset.range n, w ((j : ℝ≥0)*delta)
  have hAeq (n : ℕ) : A n w = S n/(n : ℝ) := by
    have hsum : (∑ j : Fin n, w (((j : ℕ) : ℝ≥0)*delta)) =
        ∑ j ∈ Finset.range n, w ((j : ℝ≥0)*delta) :=
      (Finset.sum_range (n := n) (fun j : ℕ => w ((j : ℝ≥0)*delta))).symm
    dsimp only [A,S]
    rw [hsum,one_div,div_eq_mul_inv,mul_comm]
  have hMono : Monotone S := by
    intro n k hnk
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hnk)
      (fun j _ _ => (hmem ((j : ℝ≥0)*delta)).1)
  have hFull : Tendsto (fun n : ℕ => S n/(n : ℝ)) atTop (nhds m) := by
    apply tendsto_div_of_monotone_of_exists_subseq_tendsto_div S m hMono
    intro a ha
    refine ⟨c,hGrowth a ha,hctop,?_⟩
    exact hSubseq.congr' (Eventually.of_forall fun k => hAeq (c k))
  exact hFull.congr' (Eventually.of_forall fun n => (hAeq n).symm)

end Rhone.Diffusion
