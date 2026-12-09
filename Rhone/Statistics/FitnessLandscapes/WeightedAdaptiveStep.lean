/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Topology.Algebra.Group.Basic

/-! # Normalized gain-weighted selection for one adaptive step -/

@[expose] public section
noncomputable section

namespace Rhone.Statistics.AdaptiveStep

open Finset Filter
open scoped Topology

variable {I : Type*} [Fintype I]

def choiceWeight (y : I → ℝ) (i : I) : ℝ :=
  y i / ∑ j, y j

def choiceExpect (y g : I → ℝ) : ℝ :=
  (∑ i, y i * g i) / (∑ i, y i)

theorem choiceWeight_nonneg {y : I → ℝ} (hy : ∀ i, 0 ≤ y i) (i : I) :
    0 ≤ choiceWeight y i :=
  div_nonneg (hy i) (sum_nonneg fun j _ => hy j)

theorem choiceWeight_sum {y : I → ℝ} (hy : 0 < ∑ i, y i) :
    (∑ i, choiceWeight y i) = 1 := by
  unfold choiceWeight
  simp only [div_eq_mul_inv, ← sum_mul, mul_inv_cancel₀ hy.ne']

theorem choiceExpect_eq_sum (y g : I → ℝ) :
    choiceExpect y g = ∑ i, choiceWeight y i * g i := by
  simp only [choiceExpect, choiceWeight, div_eq_mul_inv, ← sum_mul, mul_right_comm (y _)]

theorem choiceExpect_abs_le {y g : I → ℝ} {C : ℝ} (hy : ∀ i, 0 ≤ y i)
    (hs : 0 < ∑ i, y i) (hg : ∀ i, |g i| ≤ C) :
    |choiceExpect y g| ≤ C := by
  rw [choiceExpect_eq_sum]
  calc
    _ ≤ ∑ i, |choiceWeight y i * g i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, choiceWeight y i * C := by
      apply sum_le_sum
      intro i _
      rw [abs_mul, abs_of_nonneg (choiceWeight_nonneg hy i)]
      exact mul_le_mul_of_nonneg_left (hg i) (choiceWeight_nonneg hy i)
    _ = _ := by rw [← sum_mul, choiceWeight_sum hs, one_mul]

theorem choiceWeight_mul_const (a : ℝ) (ha : a ≠ 0) (y : I → ℝ) (i : I) :
    choiceWeight (fun j => a * y j) i = choiceWeight y i := by
  unfold choiceWeight
  rw [← mul_sum, mul_div_mul_left _ _ ha]

theorem choiceExpect_singleton (y g : Fin 1 → ℝ) (hy : y 0 ≠ 0) :
    choiceExpect y g = g 0 := by
  unfold choiceExpect
  simp only [Fin.sum_univ_one]
  rw [mul_comm, mul_div_cancel_right₀ _ hy]

theorem continuousAt_choiceExpect_eval {g : ℝ → ℝ} (hg : Continuous g)
    (y : I → ℝ) (hy : 0 < ∑ i, y i) :
    ContinuousAt (fun a : I → ℝ => choiceExpect a (fun i => g (a i))) y := by
  have hnum : Continuous (fun a : I → ℝ => ∑ i, a i * g (a i)) :=
    continuous_finsetSum univ fun i _ => (continuous_apply i).mul
      (hg.comp (continuous_apply i))
  have hden : Continuous (fun a : I → ℝ => ∑ i, a i) :=
    continuous_finsetSum univ fun i _ => continuous_apply i
  exact hnum.continuousAt.div hden.continuousAt hy.ne'

theorem tendsto_choiceCount_mixture {ι : Type*} {l : Filter ι}
    (w a : ι → ℕ → ℝ) (p b d : ℕ → ℝ) (C : ℝ)
    (hd : Summable d)
    (hw : ∀ n k, 0 ≤ w n k ∧ w n k ≤ d k)
    (ha : ∀ n k, |a n k| ≤ C)
    (hlw : ∀ k, Tendsto (fun n => w n k) l (𝓝 (p k)))
    (hla : ∀ k, Tendsto (fun n => a n k) l (𝓝 (b k))) :
    Tendsto (fun n => ∑' k, w n k * a n k) l (𝓝 (∑' k, p k * b k)) := by
  apply tendsto_tsum_of_dominated_convergence (hd.mul_right C)
    (fun k => (hlw k).mul (hla k))
  exact Eventually.of_forall fun n k => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw n k).1]
    exact mul_le_mul (hw n k).2 (ha n k) (abs_nonneg _) ((hw n k).1.trans (hw n k).2)

end Rhone.Statistics.AdaptiveStep
