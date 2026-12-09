/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.BirthDeathNonexplosion
public import Rhone.Diffusion.WrightFisher.Duality.KilledDualKernel

/-! # A common-clock bound for first visits to large degrees with killing -/

@[expose] public section

namespace Rhone.MarkovChain

variable {S : Type*} [Fintype S] [DecidableEq S]

noncomputable def RateChain.stopAt (R : RateChain S) (z : S) : RateChain S where
  Q i j := if i = z then 0 else R.Q i j
  off_diag_nonneg i j h := by split <;> [exact le_rfl; exact R.off_diag_nonneg i j h]
  row_sum i := by by_cases h : i = z <;> simp [h, R.row_sum]

theorem RateChain.rate_stopAt (R : RateChain S) (z i : S) :
    (R.stopAt z).rate i = if i = z then 0 else R.rate i := by
  by_cases h : i = z <;> simp [h, RateChain.rate, stopAt]

end Rhone.MarkovChain

namespace Rhone.Diffusion

open MeasureTheory ProbabilityTheory Filter Topology Rhone.MarkovChain
open scoped ENNReal

variable (b a d : ℝ) (hb : 0 ≤ b) (ha : 0 ≤ a) (hd : 0 ≤ d)

noncomputable def wfKilledCapRateChain (K : ℕ) : RateChain (Fin (K + 2)) :=
  (wfTruncatedDualChain b a d hb ha hd K).relabel (wfDualCapEquiv K)

def wfKilledTop (K : ℕ) : Fin (K + 2) := (Fin.last K).castSucc

theorem wfDualCapEquiv_top (K : ℕ) :
    wfDualCapEquiv K (wfKilledTop K) = some (Fin.last K) :=
  wfDualCapEquiv_apply_of_le _ le_rfl

noncomputable def wfKilledStoppedChain (K : ℕ) : RateChain (Fin (K + 2)) :=
  (wfKilledCapRateChain b a d hb ha hd K).stopAt (wfKilledTop K)

theorem wfKilledStoppedChain_top_le (K : ℕ) (n : Fin (K + 2)) (hn : n.val ≤ K)
    {t : ℝ} (ht : 0 ≤ t) :
    (wfKilledStoppedChain b a d hb ha hd K).semigroup t n (wfKilledTop K) ≤
      Real.exp ((b + 1 / 4) ^ 2 * t) * (2 : ℝ) ^ n.val / (2 : ℝ) ^ K := by
  let w (i : Fin (K + 2)) := wfTruncatedDualWeight (wfDualCapEquiv K i)
  let R := wfKilledStoppedChain b a d hb ha hd K
  have hNonneg (i : Fin (K + 2)) : 0 ≤ w i := wfTruncatedDualWeight_nonneg K _
  have hWeight (i : Fin (K + 2)) : (∑ j, R.Q i j * w j) ≤ (b + 1 / 4) ^ 2 * w i := by
    by_cases hi : i = wfKilledTop K
    · simp only [R, wfKilledStoppedChain, RateChain.stopAt, hi, ite_true,
        zero_mul, Finset.sum_const_zero]
      exact mul_nonneg (sq_nonneg _) (hNonneg (wfKilledTop K))
    · simp only [R, wfKilledStoppedChain, RateChain.stopAt, hi, ite_false]
      change (∑ j, wfTruncatedDualMatrix b a d K (wfDualCapEquiv K i) (wfDualCapEquiv K j) *
        wfTruncatedDualWeight (wfDualCapEquiv K j)) ≤ _
      let g (j : wfTruncatedDualState K) :=
        wfTruncatedDualMatrix b a d K (wfDualCapEquiv K i) j * wfTruncatedDualWeight j
      change (∑ j, g (wfDualCapEquiv K j)) ≤ _
      rw [Equiv.sum_comp (wfDualCapEquiv K)]
      exact wfTruncatedDualMatrix_weight_le hb ha hd K _
  have hTop : w (wfKilledTop K) = (2 : ℝ) ^ K := by
    simp [w, wfDualCapEquiv_top, wfTruncatedDualWeight]
  have hStart : w n = (2 : ℝ) ^ n.val := by
    simp [w, wfDualCapEquiv_apply_of_le n hn, wfTruncatedDualWeight]
  simpa only [hTop, hStart] using rateChain_semigroup_entry_le_of_weight
    R w ((b + 1 / 4) ^ 2) hNonneg hWeight ht n (wfKilledTop K)
    (hTop.symm ▸ (by positivity : 0 < (2 : ℝ) ^ K))

noncomputable def wfKilledStoppedInput (K x : ℕ) (w : DualClockStream) :
    (ℕ → Fin (K + 2)) × (ℕ → ℝ) :=
  ((wfKilledStoppedChain b a d hb ha hd K).jumpChain.categoricalPath w.1
    (wfDualCapStart K x), w.2)

def wfKilledTopReached (K x : ℕ) (T : ℝ) : Set DualClockStream :=
  {w | (wfKilledStoppedChain b a d hb ha hd K).holdObservation
    (wfKilledStoppedInput b a d hb ha hd K x w) T (wfKilledTop K)}

theorem wfKilledTopReached_real (K x : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    jumpClockMeasure.real (wfKilledTopReached b a d hb ha hd K x T) =
      (wfKilledStoppedChain b a d hb ha hd K).semigroup T
        (wfDualCapStart K x) (wfKilledTop K) := by
  let R := wfKilledStoppedChain b a d hb ha hd K
  let z := wfKilledTop K
  let E := {w | R.holdObservation (wfKilledStoppedInput b a d hb ha hd K x w) T z}
  have hPoint := R.jumpClockMeasure_real_arrival_cylinder (m := 0)
    (fun _ => T) hT monotone_const (fun _ => z) (wfDualCapStart K x)
  have hEq : {w | ∀ _ : Fin 1,
      R.holdObservation (wfKilledStoppedInput b a d hb ha hd K x w) T z} = E := by
    ext w
    exact ⟨fun h => h 0, fun h _ => h⟩
  change jumpClockMeasure.real {w | ∀ _ : Fin 1,
    R.holdObservation (wfKilledStoppedInput b a d hb ha hd K x w) T z} = _ at hPoint
  rw [hEq] at hPoint
  change jumpClockMeasure.real E = _
  simpa only [E, z, R, Finset.univ_eq_empty, Finset.prod_empty, mul_one] using hPoint

theorem ae_eventually_not_wfKilledTopReached (x : ℕ)
    {T : ℝ} (hT : 0 ≤ T) :
    ∀ᵐ w ∂jumpClockMeasure, ∀ᶠ K : ℕ in atTop, w ∉ wfKilledTopReached b a d hb ha hd K x T := by
  let C : ℝ := Real.exp ((b + 1 / 4) ^ 2 * T) * (2 : ℝ) ^ x
  have hS : Summable (fun K : ℕ => C * (1 / 2 : ℝ) ^ K) :=
    (summable_geometric_of_norm_lt_one (show ‖(1 / 2 : ℝ)‖ < 1 by norm_num)).mul_left C
  apply ae_eventually_notMem
  refine ne_top_of_le_ne_top hS.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum fun K => ?_)
  rw [← ofReal_measureReal (measure_ne_top jumpClockMeasure _),
    wfKilledTopReached_real b a d hb ha hd K x hT]
  apply ENNReal.ofReal_le_ofReal
  refine (wfKilledStoppedChain_top_le b a d hb ha hd K (wfDualCapStart K x)
    (by simp [wfDualCapStart]) hT).trans ?_
  rw [div_eq_mul_inv, ← inv_pow]
  have h : (2 : ℝ)⁻¹ = 1 / 2 := by norm_num
  rw [h]
  have hn : (wfDualCapStart K x).val ≤ x := min_le_left _ _
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hn) (Real.exp_pos _).le)
    (by positivity)

end Rhone.Diffusion
