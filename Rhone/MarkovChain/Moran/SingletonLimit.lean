/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Rhone.MarkovChain.FixationTrajectory
public import Rhone.Probability.PoissonExtinctionRoot

/-! # The actual finite Moran singleton fixation law at fixed relative fitness -/
@[expose] public section

namespace Rhone.MarkovChain

open Filter Topology
open Rhone.Probability.PoissonExtinctionRoot

noncomputable def moranSingletonFixation (N : ℕ) (r : ℝ) (hr : 1 < r) : ℝ :=
  ((moranChain (N+1) r (by linarith)).pathLaw
    (⟨1, by omega⟩ : Fin (N+1+1))).real {w | ∃ n, w n = Fin.last (N+1)}

theorem moranSingletonFixation_eq (N : ℕ) (r : ℝ) (hr : 1 < r) :
    moranSingletonFixation N r hr = (1-r⁻¹)/(1-(r⁻¹)^(N+1)) := by
  rw [moranSingletonFixation, moran_fixation_real_selection (by omega)
    (by linarith : 0 < r) (ne_of_gt hr)]
  change (1-r⁻¹ ^ 1)/(1-(r⁻¹)^(N+1)) = _
  rw [pow_one]

theorem tendsto_moranSingletonFixation (r : ℝ) (hr : 1 < r) :
    Tendsto (fun N => moranSingletonFixation N r hr) atTop (𝓝 (1-r⁻¹)) := by
  have hpow : Tendsto (fun N : ℕ => (r⁻¹)^N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by
      exact inv_lt_one_of_one_lt₀ hr)
  have hshift : Tendsto (fun N : ℕ => (r⁻¹)^(N+1)) atTop (𝓝 0) := by
    simpa only [pow_succ, zero_mul] using hpow.mul_const (r⁻¹)
  have hden : Tendsto (fun N : ℕ => 1-(r⁻¹)^(N+1)) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hshift
  simp_rw [moranSingletonFixation_eq]
  simpa only [Pi.div_def, div_one] using tendsto_const_nhds.div hden one_ne_zero

theorem tendsto_moranSingletonFixation_one_add (s : ℝ) (hs : 0 < s) :
    Tendsto (fun N => moranSingletonFixation N (1+s) (by linarith))
      atTop (𝓝 (s/(1+s))) := by
  convert tendsto_moranSingletonFixation (1+s) (by linarith) using 2
  have hs' : 1+s ≠ 0 := by linarith
  field_simp; ring

theorem moran_limiting_weak_selection_slope :
    Tendsto (fun r : ℝ => (1-r⁻¹)/(r-1)) (𝓝[>] 1) (𝓝 1) := by
  have h : Tendsto (fun r : ℝ => r⁻¹) (𝓝[>] 1) (𝓝 1) := by
    simpa only [inv_one] using
      (continuousAt_inv₀ (by norm_num : (1:ℝ) ≠ 0)).tendsto.mono_left nhdsWithin_le_nhds
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hgt : 1 < r := hr
  have hne : r ≠ 0 := by linarith
  have hsub : r-1 ≠ 0 := by linarith
  field_simp

theorem poisson_root_weak_selection_slope :
    Tendsto (fun r : ℝ => (1-extinctionRoot r)/(r-1)) (𝓝[>] 1) (𝓝 2) := by
  have h := tendsto_const_nhds (x := (2:ℝ)).mul tendsto_one_sub_extinctionRoot_div
  rw [mul_one] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hgt : 1 < r := hr
  have hsub : r-1 ≠ 0 := by linarith
  field_simp

theorem poisson_root_over_moran_limit :
    Tendsto (fun r : ℝ => (1-extinctionRoot r)/(1-r⁻¹)) (𝓝[>] 1) (𝓝 2) := by
  have h := poisson_root_weak_selection_slope.div
    moran_limiting_weak_selection_slope one_ne_zero
  rw [div_one] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hgt : 1 < r := hr
  have hsub : r-1 ≠ 0 := by linarith
  have hpos : 0 < 1-r⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hgt)
  change ((1-extinctionRoot r)/(r-1))/((1-r⁻¹)/(r-1)) =
    (1-extinctionRoot r)/(1-r⁻¹)
  field_simp

theorem moran_limit_ne_poisson_root (r : ℝ) (hr : 1 < r) :
    1 - r⁻¹ ≠ 1 - extinctionRoot r := by
  intro h
  have hrpos : 0 < r := by linarith
  have he : r⁻¹ = extinctionRoot r := by linarith
  have hroot := (isExtinctionRoot_extinctionRoot hr).2.2
  rw [← he] at hroot
  have harg : r * (r⁻¹ - 1) = -(r - 1) := by
    rw [mul_sub, mul_inv_cancel₀ hrpos.ne', mul_one]
    ring
  rw [harg, Real.exp_neg] at hroot
  have hlt : r < Real.exp (r - 1) := by
    linarith [Real.add_one_lt_exp (sub_ne_zero.mpr (ne_of_gt hr))]
  exact (ne_of_gt ((inv_lt_inv₀ (Real.exp_pos _) hrpos).mpr hlt)) hroot

end Rhone.MarkovChain
