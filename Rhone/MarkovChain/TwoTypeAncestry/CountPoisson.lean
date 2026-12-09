/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.WrightFisher
public import Rhone.MarkovChain.FinChain
public import Mathlib.Probability.Distributions.Poisson.PoissonLimitThm

/-! # Count transitions for a two-type Wright–Fisher population -/

@[expose] public section

namespace Rhone.MarkovChain

open Filter Finset
open scoped Topology

noncomputable def highParentFraction (N : ℕ) (w : ℝ) (j : ℕ) : ℝ :=
  j * w / (j * w + ((N : ℝ) - j))

noncomputable def highChildProb (N : ℕ) (w ρ ε : ℝ) (j : ℕ) : ℝ :=
  highParentFraction N w j * ρ + (1 - highParentFraction N w j) * ε

theorem highParentFraction_mem_Icc {N j : ℕ} {w : ℝ} (hj : j ≤ N) (hw : 0 ≤ w) :
    highParentFraction N w j ∈ Set.Icc (0 : ℝ) 1 := by
  have hjN : (j : ℝ) ≤ N := by exact_mod_cast hj
  have hnum : 0 ≤ (j : ℝ) * w := mul_nonneg (Nat.cast_nonneg _) hw
  have hden : 0 ≤ (j : ℝ) * w + ((N : ℝ) - j) := add_nonneg hnum (sub_nonneg.2 hjN)
  refine ⟨div_nonneg hnum hden, ?_⟩
  rcases hden.eq_or_lt with hden | hden
  · simp [highParentFraction, ← hden]
  · exact (div_le_one hden).2 (le_add_of_nonneg_right (sub_nonneg.2 hjN))

theorem highChildProb_mem_Icc {N j : ℕ} {w ρ ε : ℝ} (hj : j ≤ N) (hw : 0 ≤ w)
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    highChildProb N w ρ ε j ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨h₀, h₁⟩ := highParentFraction_mem_Icc hj hw
  have h' := sub_nonneg.mpr h₁
  refine ⟨add_nonneg (mul_nonneg h₀ hρ.1) (mul_nonneg h' hε.1), ?_⟩
  calc
    _ ≤ highParentFraction N w j * 1 + (1 - highParentFraction N w j) * 1 :=
      add_le_add (mul_le_mul_of_nonneg_left hρ.2 h₀) (mul_le_mul_of_nonneg_left hε.2 h')
    _ = 1 := by ring

theorem highChildProb_zero (N : ℕ) (w ρ ε : ℝ) :
    highChildProb N w ρ ε 0 = ε := by
  simp [highChildProb, highParentFraction]

noncomputable def twoTypeCountChain (N : ℕ) (w ρ ε : ℝ) (hw : 0 ≤ w)
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (hε : ε ∈ Set.Icc (0 : ℝ) 1) : FinChain (Fin (N + 1)) where
  P i j := binomRow N (highChildProb N w ρ ε i) j
  nonneg i j := by
    obtain ⟨hp₀, hp₁⟩ := highChildProb_mem_Icc (Nat.lt_succ_iff.mp i.isLt) hw hρ hε
    exact binomRow_nonneg hp₀ hp₁ j
  row_sum i := by
    rw [Fin.sum_univ_eq_sum_range (fun j => binomRow N (highChildProb N w ρ ε i) j)]
    exact sum_binomRow _ _

theorem twoTypeCountChain_quiet_entry (N : ℕ) (w ρ ε : ℝ) (hw : 0 ≤ w)
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    (twoTypeCountChain N w ρ ε hw hρ hε).P 0 0 = (1 - ε) ^ N := by
  simp [twoTypeCountChain, highChildProb_zero, binomRow]

variable {w ρ ε : ℕ → ℝ} {φ r : ℝ}

theorem tendsto_highParentFraction (hφ : 0 < φ)
    (hw : Tendsto (fun N => w N / N) atTop (𝓝 φ)) (j : ℕ) :
    Tendsto (fun N => highParentFraction N (w N) j) atTop
      (𝓝 (j * φ / (1 + j * φ))) := by
  have hj : 0 ≤ (j : ℝ) * φ := mul_nonneg (Nat.cast_nonneg _) hφ.le
  have hnum : Tendsto (fun N => (j : ℝ) * (w N / N)) atTop (𝓝 ((j : ℝ) * φ)) :=
    hw.const_mul _
  have hjN : Tendsto (fun N : ℕ => (j : ℝ) / N) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, one_div] using tendsto_one_div_atTop_nhds_zero_nat.const_mul (j : ℝ)
  have hden : Tendsto (fun N => (j : ℝ) * (w N / N) + (1 - (j : ℝ) / N))
      atTop (𝓝 (1 + (j : ℝ) * φ)) := by
    simpa [add_comm] using hnum.add ((tendsto_const_nhds (x := (1 : ℝ))).sub hjN)
  refine (hnum.div hden (by linarith)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN₀ : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  unfold highParentFraction
  have hnum' : (j : ℝ) * (w N / N) = ((j : ℝ) * w N) / (N : ℝ) := by ring
  have hden' : (j : ℝ) * (w N / N) + (1 - (j : ℝ) / N) =
      ((j : ℝ) * w N + ((N : ℝ) - j)) / (N : ℝ) := by field_simp
  change ((j : ℝ) * (w N / N)) / ((j : ℝ) * (w N / N) + (1 - (j : ℝ) / N)) = _
  rw [hden', hnum', div_div_div_cancel_right₀ hN₀]

theorem tendsto_mul_highChildProb (hφ : 0 < φ) (hw : Tendsto (fun N => w N / N) atTop (𝓝 φ))
    (hρ : Tendsto (fun N : ℕ => (N : ℝ) * ρ N) atTop (𝓝 r))
    (hε : Tendsto (fun N : ℕ => (N : ℝ) * ε N) atTop (𝓝 0)) (j : ℕ) :
    Tendsto (fun N : ℕ => (N : ℝ) * highChildProb N (w N) (ρ N) (ε N) j)
      atTop (𝓝 (r * (j * φ / (1 + j * φ)))) := by
  have hx := tendsto_highParentFraction hφ hw j
  have hl := (hx.mul hρ).add (((tendsto_const_nhds (x := (1 : ℝ))).sub hx).mul hε)
  simp only [mul_zero, add_zero] at hl
  rw [mul_comm] at hl
  refine hl.congr fun N => ?_
  unfold highChildProb
  ring

theorem tendsto_twoTypeCountRow_poisson (hφ : 0 < φ)
    (hw : Tendsto (fun N => w N / N) atTop (𝓝 φ))
    (hρ : Tendsto (fun N : ℕ => (N : ℝ) * ρ N) atTop (𝓝 r))
    (hε : Tendsto (fun N : ℕ => (N : ℝ) * ε N) atTop (𝓝 0)) (j k : ℕ) :
    Tendsto (fun N => binomRow N (highChildProb N (w N) (ρ N) (ε N) j) k)
      atTop (𝓝 (Real.exp (-(r * (j * φ / (1 + j * φ)))) *
        ((r * (j * φ / (1 + j * φ))) ^ k) / k.factorial)) :=
  ProbabilityTheory.tendsto_choose_mul_pow_of_tendsto_mul_atTop k
    (tendsto_mul_highChildProb hφ hw hρ hε j)

end Rhone.MarkovChain
