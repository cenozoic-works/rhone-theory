/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.Semigroup
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Variation of constants for a finite chain generator -/

@[expose] public section

namespace Rhone.Diffusion

open Finset Set

theorem rateChain_variation_of_constants
    {S : Type*} [Fintype S] [DecidableEq S]
    (R : Rhone.MarkovChain.RateChain S)
    (f g : S → ℝ → ℝ)
    (hf : ∀ i, Continuous (f i))
    (hg : ∀ i, Continuous (g i))
    (hderiv : ∀ i u, 0 ≤ u →
      HasDerivWithinAt (f i)
        ((∑ j, R.Q i j * f j u) + g i u) (Set.Ici u) u)
    {t : ℝ} (ht : 0 ≤ t) (i : S) :
    f i t = (∑ j, R.semigroup t i j * f j 0) +
      ∫ u in (0 : ℝ)..t,
        ∑ j, R.semigroup (t - u) i j * g j u := by
  let H : ℝ → ℝ := fun u => ∑ j, R.semigroup (t - u) i j * f j u
  let G : ℝ → ℝ := fun u => ∑ j, R.semigroup (t - u) i j * g j u
  have hPc : ∀ j, Continuous (fun u : ℝ => R.semigroup (t - u) i j) := by
    intro j
    have hh : Continuous (fun v : ℝ => R.semigroup v i j) :=
      continuous_iff_continuousAt.mpr fun v => (R.hasDerivAt_semigroup v i j).continuousAt
    exact hh.comp (continuous_const.sub continuous_id)
  have hHc : Continuous H := continuous_finsetSum _ fun j _ => (hPc j).mul (hf j)
  have hGc : Continuous G := continuous_finsetSum _ fun j _ => (hPc j).mul (hg j)
  have hHd : ∀ u, 0 ≤ u → HasDerivWithinAt H (G u) (Ici u) u := by
    intro u hu
    have hPd : ∀ j, HasDerivAt (fun v : ℝ => R.semigroup (t - v) i j)
        (-(R.semigroup (t - u) * R.Q) i j) u := by
      intro j
      simpa only [Function.comp_def, zero_sub, mul_neg_one] using
        (R.hasDerivAt_semigroup (t - u) i j).comp u
        ((hasDerivAt_const u t).sub (hasDerivAt_id u))
    have hh := HasDerivWithinAt.fun_sum (u := univ) fun j _ =>
      ((hPd j).hasDerivWithinAt (s := Ici u)).mul (hderiv j u hu)
    have hcancel : (∑ j, (-(R.semigroup (t - u) * R.Q) i j * f j u +
          R.semigroup (t - u) i j * ((∑ k, R.Q j k * f k u) + g j u))) = G u := by
      simp only [Matrix.mul_apply, neg_mul, mul_add, sum_add_distrib, sum_neg_distrib,
        Finset.sum_mul, Finset.mul_sum]
      have hswap : (∑ j, ∑ k, R.semigroup (t - u) i k * R.Q k j * f j u) =
          ∑ j, ∑ k, R.semigroup (t - u) i j * (R.Q j k * f k u) := by
        rw [Finset.sum_comm]
        exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
      rw [hswap]
      dsimp [G]
      ring
    simpa only [H, Pi.mul_apply, hcancel] using hh
  have hIntegral : ∫ u in (0 : ℝ)..t, G u = H t - H 0 :=
    intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht hHc.continuousOn
      (fun u hu => (hHd u hu.1.le).mono Ioi_subset_Ici_self) (hGc.intervalIntegrable 0 t)
  have hHt : H t = f i t := by simp [H, R.semigroup_zero, Matrix.one_apply]
  have hH0 : H 0 = ∑ j, R.semigroup t i j * f j 0 := by simp [H]
  rw [hHt, hH0] at hIntegral
  change f i t = (∑ j, R.semigroup t i j * f j 0) + ∫ u in (0 : ℝ)..t, G u
  rw [hIntegral]
  ring

end Rhone.Diffusion
