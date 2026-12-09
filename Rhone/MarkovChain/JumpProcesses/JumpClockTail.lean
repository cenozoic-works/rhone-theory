/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.JumpProcesses.FiniteJumpPathLimit
public import Rhone.Analysis.ExpLaplace
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.Integration

/-! # Geometric tail bounds and nonexplosion for the common exponential clock -/

@[expose] public section

namespace Rhone.MarkovChain.RateChain

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ENNReal

variable {n : ℕ} (R : RateChain (Fin (n + 1)))

theorem sum_scaledExp_le_clockArrival {c : ℝ}
    (hR : ∀ y, R.rate y ≤ c) (u e : ℕ → ℝ) (he : ∀ j, 0 ≤ e j)
    (x : Fin (n + 1)) (k : ℕ) :
    ((∑ j ∈ range k, e j / c : ℝ) : WithTop ℝ) ≤ clockArrival (R.jumpHold u e x) k := by
  induction k with
  | zero => simp [clockArrival]
  | succ k ih =>
    rw [sum_range_succ, WithTop.coe_add, clockArrival]
    refine add_le_add ih ?_
    let y := R.jumpChain.categoricalPath u x k
    change ((e k / c : ℝ) : WithTop ℝ) ≤ exponentialHold (R.rate y) (e k)
    by_cases hy : R.rate y = 0
    · simp [exponentialHold, hy]
    · rw [exponentialHold, ite_eq_right hy, WithTop.coe_le_coe]
      exact div_le_div_of_nonneg_left (he k)
        (lt_of_le_of_ne (R.rate_nonneg y) (Ne.symm hy)) (hR y)

theorem jumpClockMeasure_clockArrival_le {c : ℝ} (hc : 0 < c)
    (hR : ∀ y, R.rate y ≤ c) (x : Fin (n + 1)) (k : ℕ) (t : ℝ) :
    jumpClockMeasure {w | clockArrival (R.jumpHold w.1 w.2 x) k ≤ (t : WithTop ℝ)} ≤
      ENNReal.ofReal (Real.exp (c * t)) * (ENNReal.ofReal (1 / 2 : ℝ)) ^ k := by
  let A := {w : (ℕ → ℝ) × (ℕ → ℝ) | clockArrival (R.jumpHold w.1 w.2 x) k ≤ (t : WithTop ℝ)}
  have hA : MeasurableSet A := measurableSet_le
    (measurable_clockArrival _ (R.measurable_jumpHold x) k) measurable_const
  let F (e : ℝ) := ENNReal.ofReal (Real.exp (-max 0 e))
  have hFm : Measurable F := by unfold F; fun_prop
  let G (e : ℕ → ℝ) := ∏ j ∈ range k, F (e j)
  have hGm : Measurable G := Finset.measurable_prod _ fun j _ => hFm.comp (measurable_pi_apply j)
  have heval : (∫⁻ w, G w.2 ∂jumpClockMeasure) = (ENNReal.ofReal (1 / 2 : ℝ)) ^ k := by
    have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
    rw [← lintegral_map hGm measurable_snd]
    unfold jumpClockMeasure
    rw [Measure.map_snd_prod, measure_univ, one_smul]
    have hi : iIndepFun (fun j (e : ℕ → ℝ) => F (e j))
        (Measure.infinitePi (fun _ : ℕ => expMeasure 1)) :=
      iIndepFun_infinitePi (P := fun _ : ℕ => expMeasure 1) (fun _ => hFm)
    change (∫⁻ e, ∏ j ∈ range k, F (e j)
      ∂Measure.infinitePi (fun _ : ℕ => expMeasure 1)) = _
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun (range k) _ hi
      (fun j => hFm.comp (measurable_pi_apply j))]
    have hterm (j : ℕ) : ∫⁻ e, F (e j) ∂Measure.infinitePi (fun _ : ℕ => expMeasure 1) =
        ENNReal.ofReal (1 / 2 : ℝ) := by
      rw [← lintegral_map hFm (measurable_pi_apply j), Measure.infinitePi_map_eval]
      have he := Rhone.Analysis.ExpLaplace.lintegral_exp_neg_expMeasure_one (a := 1) zero_le_one
      simpa [F, one_mul, one_add_one_eq_two, one_div] using he
    simp [hterm]
  have hpoint : ∀ᵐ w ∂jumpClockMeasure, A.indicator
      (fun _ => ENNReal.ofReal (Real.exp (-(c * t)))) w ≤ G w.2 := by
    filter_upwards [ae_jumpClockMeasure_inputs (fun y => cumulativeMass (R.jumpChain.P y))]
      with w hw
    by_cases h : w ∈ A
    · rw [Set.indicator_of_mem h]
      have hdom := R.sum_scaledExp_le_clockArrival hR w.1 w.2 (fun j => (hw.2 j).le) x k
      have hs := hdom.trans (show clockArrival (R.jumpHold w.1 w.2 x) k ≤ (t : WithTop ℝ) from h)
      rw [WithTop.coe_le_coe, ← sum_div, div_le_iff₀ hc] at hs
      have hG : G w.2 = ENNReal.ofReal (Real.exp (-∑ j ∈ range k, w.2 j)) := by
        rw [← sum_neg_distrib, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg]
        · apply prod_congr rfl
          intro j _
          simp only [F, max_eq_right (hw.2 j).le]
        · exact fun _ _ => Real.exp_nonneg _
      rw [hG]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))
    · simp [Set.indicator_of_notMem h]
  have hb := lintegral_mono_ae hpoint
  rw [lintegral_indicator_const hA, heval] at hb
  have hmul : ENNReal.ofReal (Real.exp (c * t)) *
      ENNReal.ofReal (Real.exp (-(c * t))) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, ENNReal.ofReal_one]
  calc
    _ = ENNReal.ofReal (Real.exp (c * t)) *
          (ENNReal.ofReal (Real.exp (-(c * t))) * jumpClockMeasure A) := by
      rw [← mul_assoc, hmul, one_mul]
    _ ≤ _ := by gcongr

theorem ae_jumpClockMeasure_tendsto_clockArrival (x : Fin (n + 1)) :
    ∀ᵐ w ∂jumpClockMeasure, Tendsto (clockArrival (R.jumpHold w.1 w.2 x)) atTop (𝓝 ⊤) := by
  let c := 1 + ∑ z, R.rate z
  have hc : 0 < c := by
    dsimp [c]
    exact add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun z _ => R.rate_nonneg z)
  have hR (z : Fin (n + 1)) : R.rate z ≤ c := by
    exact (single_le_sum (fun y _ => R.rate_nonneg y) (mem_univ z)).trans (by dsimp [c]; linarith)
  have hex : ∀ᵐ w ∂jumpClockMeasure, ∀ m : ℕ, ∃ k : ℕ,
      ((m : ℝ) : WithTop ℝ) < clockArrival (R.jumpHold w.1 w.2 x) k := by
    rw [ae_all_iff]
    intro m
    rw [ae_iff]
    simp only [not_exists, not_lt]
    let A := {w : (ℕ → ℝ) × (ℕ → ℝ) | ∀ k : ℕ,
      clockArrival (R.jumpHold w.1 w.2 x) k ≤ ((m : ℝ) : WithTop ℝ)}
    have hb (k : ℕ) : jumpClockMeasure A ≤
        ENNReal.ofReal (Real.exp (c * m)) * (ENNReal.ofReal (1 / 2 : ℝ)) ^ k :=
      (measure_mono (show A ⊆ {w | clockArrival (R.jumpHold w.1 w.2 x) k ≤
        ((m : ℝ) : WithTop ℝ)} from fun _ hw => hw k)).trans
        (R.jumpClockMeasure_clockArrival_le hc hR x k m)
    have hHalf : ENNReal.ofReal (1 / 2 : ℝ) < 1 := by
      rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
      norm_num
    have hlim : Tendsto
        (fun k : ℕ => ENNReal.ofReal (Real.exp (c * m)) * (ENNReal.ofReal (1 / 2 : ℝ)) ^ k)
        atTop (𝓝 0) := by
      simpa only [mul_zero] using
        ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (Real.exp (c * m)))
          (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hHalf) (Or.inr ENNReal.ofReal_ne_top)
    exact nonpos_iff_eq_zero.mp (ge_of_tendsto hlim (Eventually.of_forall hb))
  filter_upwards [hex, ae_jumpClockMeasure_inputs (fun y => cumulativeMass (R.jumpChain.P y))]
    with w hw hinput
  rw [WithTop.tendsto_nhds_top_iff]
  intro t
  obtain ⟨m, hm⟩ := exists_nat_gt t
  obtain ⟨k, hk⟩ := hw m
  filter_upwards [eventually_ge_atTop k] with j hj
  exact (WithTop.coe_lt_coe.mpr hm).trans_le (hk.le.trans
    (clockArrival_mono (fun l => (exponentialHold_pos (R.rate_nonneg _) (hinput.2 l)).le) hj))

end Rhone.MarkovChain.RateChain
