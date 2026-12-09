/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.TwoTypeAncestry.ExcursionStart
public import Rhone.MarkovChain.JumpProcesses.FiniteReverseExcursion

/-! # Reversed exits and stationary starts in the two-type count chain -/

@[expose] public section

namespace Rhone.MarkovChain

open Filter Finset Matrix
open scoped Topology

variable (w ρ ε : ℕ → ℝ) (hw : ∀ N, 0 ≤ w N)
  (hρ : ∀ N, ρ N ∈ Set.Icc (0 : ℝ) 1) (hε : ∀ N, ε N ∈ Set.Icc (0 : ℝ) 1)

local notation "C" N => twoTypeCountChain N (w N) (ρ N) (ε N) (hw N) (hρ N) (hε N)

private theorem highChildProb_le_add {N j : ℕ} {u a b : ℝ}
    (hw₀ : 0 ≤ u) (hj : j ≤ N) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    highChildProb N u a b j ≤ a + b := by
  obtain ⟨h₀, h₁⟩ := highParentFraction_mem_Icc hj hw₀
  unfold highChildProb
  refine add_le_add (mul_le_of_le_one_left ha h₁) ?_
  exact mul_le_of_le_one_left hb (sub_le_self 1 h₀)

theorem eventually_twoTypeCountChain_hit_zero {r : ℝ} (hr : 0 ≤ r)
    (hρlim : Tendsto (fun N : ℕ => (N : ℝ) * ρ N) atTop (𝓝 r))
    (hεlim : Tendsto (fun N : ℕ => (N : ℝ) * ε N) atTop (𝓝 0)) :
    ∀ᶠ N in atTop, ∀ j : Fin (N + 1), Real.exp (-(r + 1)) / 2 ≤ (C N).P j 0 := by
  let B := r + 1
  have hB : 0 < B := by dsimp [B]; linarith
  have hlim : Tendsto (fun N : ℕ => (N : ℝ) * (B / N)) atTop (𝓝 B) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN₀ : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    field_simp
  have hdiff : Tendsto (fun N : ℕ => (1 - B / (N : ℝ)) ^ N) atTop (𝓝 (Real.exp (-B))) := by
    simpa using ProbabilityTheory.tendsto_choose_mul_pow_of_tendsto_mul_atTop 0 hlim
  have hsum : Tendsto (fun N : ℕ => (N : ℝ) * (ρ N + ε N)) atTop (𝓝 r) := by
    simpa only [mul_add, add_zero] using hρlim.add hεlim
  have hBlt : r < B := by dsimp [B]; linarith
  have hexp : 0 < Real.exp (-B) := Real.exp_pos _
  filter_upwards [hdiff.eventually (Ioi_mem_nhds (by linarith : Real.exp (-B) / 2 < Real.exp (-B))),
    hsum.eventually (Iio_mem_nhds hBlt), eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop B] with N hdiffN hsumN hN hBN j
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hρN := (hρ N).1
  have hεN := (hε N).1
  have hp : highChildProb N (w N) (ρ N) (ε N) j ≤ B / (N : ℝ) := by
    apply (le_div_iff₀ hNpos).2
    calc
      _ ≤ (ρ N + ε N) * (N : ℝ) :=
        mul_le_mul_of_nonneg_right (highChildProb_le_add (hw N)
          (Nat.lt_succ_iff.mp j.isLt) hρN hεN) hNpos.le
      _ ≤ B := by simpa [mul_comm] using (show (N : ℝ) * (ρ N + ε N) < B from hsumN).le
  calc
    _ ≤ (1 - B / (N : ℝ)) ^ N := (show Real.exp (-B) / 2 < _ from hdiffN).le
    _ ≤ (1 - highChildProb N (w N) (ρ N) (ε N) j) ^ N :=
      pow_le_pow_left₀ (sub_nonneg.2 ((div_le_one hNpos).2 hBN)) (sub_le_sub_left hp 1) _
    _ = (C N).P j 0 := by simp [twoTypeCountChain, binomRow]

variable (π : ∀ N, Fin (N + 1) → ℝ) (hπ₀ : ∀ N x, 0 ≤ π N x)
  (hπ : ∀ N, π N ᵥ* (twoTypeCountChain N (w N) (ρ N) (ε N) (hw N) (hρ N) (hε N)).P = π N)

theorem tendsto_twoTypeCountChain_reverse_exit_div
    (hεpos : ∀ᶠ N in atTop, 0 < ε N)
    (hc : Tendsto (fun N : ℕ => (N : ℝ) * ε N) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => (1 - ((C N).stationaryReverse (π N) (hπ₀ N) (hπ N)).P 0 0) /
      ((N : ℝ) * ε N)) atTop (𝓝 1) := by
  have he : ∀ᶠ N in atTop, ε N ∈ Set.Ioc (0 : ℝ) 1 :=
    hεpos.mono fun N hN => ⟨hN, (hε N).2⟩
  simpa only [FinChain.stationaryReverse_diag, twoTypeCountChain_quiet_entry] using
    tendsto_twoType_exit_div he hc

include hw hρ hε hπ₀ hπ in
theorem tendsto_twoTypeCountChain_stationary_nonquiet {r : ℝ} (hr : 0 ≤ r)
    (hπsum : ∀ N, ∑ x, π N x = 1)
    (hρlim : Tendsto (fun N : ℕ => (N : ℝ) * ρ N) atTop (𝓝 r))
    (hεlim : Tendsto (fun N : ℕ => (N : ℝ) * ε N) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => 1 - π N 0) atTop (𝓝 0) := by
  let q := Real.exp (-(r + 1)) / 2
  have hq : 0 < q := div_pos (Real.exp_pos _) (by norm_num)
  have hhit := eventually_twoTypeCountChain_hit_zero w ρ ε hw hρ hε hr hρlim hεlim
  have hExit : Tendsto (fun N : ℕ => (1 - (1 - ε N) ^ N) / q) atTop (𝓝 0) := by
    have hlim : Tendsto (fun N : ℕ => (1 - ε N) ^ N) atTop (𝓝 1) := by
      simpa using ProbabilityTheory.tendsto_choose_mul_pow_of_tendsto_mul_atTop 0 hεlim
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hlim).div_const q
  refine squeeze_zero' (Filter.Eventually.of_forall fun N => ?_) ?_ hExit
  · have hle : π N 0 ≤ 1 := by
      rw [← hπsum N]
      exact single_le_sum (fun x _ => hπ₀ N x) (mem_univ 0)
    exact sub_nonneg.2 hle
  · filter_upwards [hhit] with N hN
    rw [← twoTypeCountChain_quiet_entry N (w N) (ρ N) (ε N) (hw N) (hρ N) (hε N)]
    exact (C N).stationary_outside_le_exit_div (hπ₀ N) (hπsum N) (hπ N) 0 hq (fun x _ => hN x)

end Rhone.MarkovChain
