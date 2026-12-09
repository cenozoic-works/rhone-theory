/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.Duality.KilledDualKernel

/-! # Exact finite-cap potential perturbation by away mutation -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Rhone.MarkovChain

noncomputable def wfDualKillingRate (d : ℝ) : ℕ → ℝ := fun n => (n : ℝ) * d / 2

private noncomputable def capKillingRate (d : ℝ) (K : ℕ) : wfTruncatedDualState K → ℝ
  | none => 0
  | some j => wfDualKillingRate d j.val

variable (b a d : ℝ) (hb : 0 ≤ b) (ha : 0 ≤ a) (hd : 0 ≤ d) (K : ℕ)

local notation "A" => wfTruncatedDualChain b a d hb ha hd K
local notation "C" => wfTruncatedDualChain b a 0 hb ha le_rfl K

theorem wfTruncatedDualChain_semigroup_killing_Duhamel
    (x : wfTruncatedDualState K) (y : Fin (K + 1)) (t : ℝ) :
    (C).semigroup t x (some y) - (A).semigroup t x (some y) =
      ∫ s in 0..t, ∑ j : Fin (K + 1), (A).semigroup s x (some j) *
        wfDualKillingRate d j.val * (C).semigroup (t - s) (some j) (some y) := by
  classical
  let f (s : ℝ) := ((A).semigroup s * (C).semigroup (t - s)) x (some y)
  let g (s : ℝ) := ∑ j : Fin (K + 1), (A).semigroup s x (some j) *
    wfDualKillingRate d j.val * (C).semigroup (t - s) (some j) (some y)
  have hQ (i j : wfTruncatedDualState K) :
      (A).Q i j - (C).Q i j = capKillingRate d K i *
        ((if j = none then 1 else 0) - (if j = i then 1 else 0)) := by
    cases i with
    | none => simp [wfTruncatedDualChain, wfTruncatedDualMatrix, capKillingRate]
    | some i =>
      simp [wfTruncatedDualChain, wfTruncatedDualMatrix, capKillingRate, wfDualKillingRate]
  have hD (s : ℝ) : HasDerivAt f (- g s) s := by
    have hSum := HasDerivAt.fun_sum (u := Finset.univ) fun z _ =>
      ((A).hasDerivAt_semigroup s x z).mul
        (((C).hasDerivAt_semigroup' (t - s) z (some y)).comp s
          ((hasDerivAt_const s t).sub (hasDerivAt_id s)))
    simp only [zero_sub, mul_neg, mul_one, ← sub_eq_add_neg] at hSum
    have hValue : (∑ z, (((A).semigroup s * (A).Q) x z *
        (C).semigroup (t - s) z (some y) - (A).semigroup s x z *
          ((C).Q * (C).semigroup (t - s)) z (some y))) = -g s := by
      rw [Finset.sum_sub_distrib]
      change (((A).semigroup s * (A).Q) * (C).semigroup (t - s)) x (some y) -
        ((A).semigroup s * ((C).Q * (C).semigroup (t - s))) x (some y) = -g s
      rw [Matrix.mul_assoc, ← Matrix.sub_apply, ← Matrix.mul_sub, ← Matrix.sub_mul]
      rw [Matrix.mul_apply, Fintype.sum_option]
      have hNone := wfTruncatedDualChain_semigroup_absorbed b a 0 hb ha le_rfl K (t - s) (some y)
      have hAction (i : wfTruncatedDualState K) :
          (((A).Q - (C).Q) * (C).semigroup (t - s)) i (some y) =
            -(capKillingRate d K i * (C).semigroup (t - s) i (some y)) := by
        rw [Matrix.mul_apply]
        simp only [Matrix.sub_apply, hQ, mul_sub, sub_mul, Finset.sum_sub_distrib]
        simp [hNone]
      simp only [hAction, capKillingRate, zero_mul, neg_zero, mul_zero, zero_add,
        mul_neg, Finset.sum_neg_distrib, g, mul_assoc]
    change HasDerivAt f _ s at hSum
    exact hValue ▸ hSum
  have hCont : Continuous g := by
    unfold g
    exact continuous_finsetSum _ fun _ _ => ((continuous_iff_continuousAt.mpr fun s =>
      ((A).hasDerivAt_semigroup s x _).continuousAt).mul continuous_const).mul
      ((continuous_iff_continuousAt.mpr fun s =>
        ((C).hasDerivAt_semigroup s _ _).continuousAt).comp (continuous_const.sub continuous_id))
  have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hD s) (hCont.neg.intervalIntegrable 0 t)
  simp only [intervalIntegral.integral_neg, f, sub_self, sub_zero, (A).semigroup_zero,
    (C).semigroup_zero, Matrix.mul_one, Matrix.one_mul] at hInt
  linarith

end Rhone.Diffusion
