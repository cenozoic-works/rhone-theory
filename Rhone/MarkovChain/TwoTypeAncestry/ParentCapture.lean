/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.TwoTypeAncestry.CountPoisson

/-! # Parent-class probabilities along a fixed two-type excursion -/

@[expose] public section

namespace Rhone.MarkovChain

open Filter Finset
open scoped Topology

noncomputable def highParentGivenLow (N : ℕ) (w ρ ε : ℝ) (j : ℕ) : ℝ :=
  let a := highParentFraction N w j
  a * (1 - ρ) / (a * (1 - ρ) + (1 - a) * (1 - ε))

noncomputable def highParentGivenHigh (N : ℕ) (w ρ ε : ℝ) (j : ℕ) : ℝ :=
  highParentFraction N w j * ρ / highChildProb N w ρ ε j

variable {w ρ ε : ℕ → ℝ} {φ r : ℝ}

theorem tendsto_highParentGivenLow (hφ : 0 < φ)
    (hw : Tendsto (fun N : ℕ => w N / N) atTop (𝓝 φ))
    (hρ : Tendsto (fun N : ℕ => (N : ℝ) * ρ N) atTop (𝓝 r))
    (hc : Tendsto (fun N : ℕ => (N : ℝ) * ε N) atTop (𝓝 0)) (j : ℕ) :
    Tendsto (fun N => highParentGivenLow N (w N) (ρ N) (ε N) j) atTop
      (𝓝 (j * φ / (1 + j * φ))) := by
  have hx := tendsto_highParentFraction hφ hw j
  have hρ₀ := ProbabilityTheory.tendsto_zero_of_tendsto_mul_atTop hρ
  have hε₀ := ProbabilityTheory.tendsto_zero_of_tendsto_mul_atTop hc
  have h1 := tendsto_const_nhds (f := (atTop : Filter ℕ)) (x := (1 : ℝ))
  have hnum := hx.mul (h1.sub hρ₀)
  have hden := hnum.add ((h1.sub hx).mul (h1.sub hε₀))
  simp only [sub_zero, mul_one, add_sub_cancel] at hnum hden
  have hd := hnum.div hden one_ne_zero
  rw [div_one] at hd
  exact hd.congr fun _ => rfl

theorem tendsto_highParentGivenHigh (hφ : 0 < φ) (hr : 0 < r)
    (hw : Tendsto (fun N : ℕ => w N / N) atTop (𝓝 φ))
    (hρ : Tendsto (fun N : ℕ => (N : ℝ) * ρ N) atTop (𝓝 r))
    (hc : Tendsto (fun N : ℕ => (N : ℝ) * ε N) atTop (𝓝 0)) {j : ℕ} (hj : 0 < j) :
    Tendsto (fun N => highParentGivenHigh N (w N) (ρ N) (ε N) j) atTop (𝓝 1) := by
  have hx := tendsto_highParentFraction hφ hw j
  have hp : 0 < (j : ℝ) * φ / (1 + j * φ) := by positivity
  have hnum := hx.mul hρ
  have hden := tendsto_mul_highChildProb hφ hw hρ hc j
  rw [mul_comm r] at hden
  have hne := (mul_pos hp hr).ne'
  have ht := hnum.div hden hne
  rw [div_self hne] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN₀ : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  unfold highParentGivenHigh
  change (highParentFraction N (w N) j * ((N : ℝ) * ρ N)) /
    ((N : ℝ) * highChildProb N (w N) (ρ N) (ε N) j) = _
  rw [mul_left_comm, mul_div_mul_left _ _ hN₀]

theorem tendsto_twoType_path_capture_prob (hφ : 0 < φ)
    (hw : Tendsto (fun N : ℕ => w N / N) atTop (𝓝 φ))
    (hρ : Tendsto (fun N : ℕ => (N : ℝ) * ρ N) atTop (𝓝 r))
    (hc : Tendsto (fun N : ℕ => (N : ℝ) * ε N) atTop (𝓝 0))
    {m : ℕ} (path : Fin m → ℕ) :
    Tendsto (fun N => 1 - ∏ i : Fin m, (1 - highParentGivenLow N (w N) (ρ N) (ε N) (path i)))
      atTop (𝓝 (1 - ∏ i : Fin m, (1 + (path i : ℝ) * φ)⁻¹)) := by
  have h1 := tendsto_const_nhds (f := (atTop : Filter ℕ)) (x := (1 : ℝ))
  refine h1.sub (tendsto_finsetProd univ fun i _ => ?_)
  have h := h1.sub (tendsto_highParentGivenLow hφ hw hρ hc (path i))
  have hp : 0 ≤ (path i : ℝ) * φ := by positivity
  have he : 1 - (path i : ℝ) * φ / (1 + (path i : ℝ) * φ) =
      (1 + (path i : ℝ) * φ)⁻¹ := by
    field_simp
    ring
  rwa [he] at h

end Rhone.MarkovChain
