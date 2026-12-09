/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.Structured.StructuredMoranSkorokhodLimit
public import Rhone.MarkovChain.JumpHold
public import Rhone.MarkovChain.JumpProcesses.PathLawFiniteDim
public import Rhone.MarkovChain.JumpProcesses.JumpClockMarginals
public import Rhone.Probability.Skorokhod.Evaluation
public import Rhone.Probability.Skorokhod.JointEval
public import Rhone.Probability.WeakConvergence.WeakMapAlmostEverywhereContinuous
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Selected structured Moran diffusion scaling limit in Skorokhod J1 -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain.StructuredMoranSelectedSkorokhodLimit

open MeasureTheory ProbabilityTheory Filter Topology Finset Set
open scoped NNReal ENNReal Matrix
open Rhone.MarkovChain
open Rhone.MarkovChain.External.RandomTrees.Skorokhod
open Rhone.Probability.StructuredMoranGrid
  (Grid chain freq stepUp stepDown freq_mem riseRate fallRate rise fall entry
    riseRate_nonneg fallRate_nonneg drift migrationVariance migrationVariance_bound
    twoSiteRates twoSiteRates_nonneg)
open Rhone.Probability.StructuredMoranIncrementBound (expect action rowRate expect_zero
  hasDerivAt_expect)
open Rhone.Probability.StructuredMoranCompactFDD (Cube gridCube)
open Rhone.Probability.StructuredMoranProductProcess (Path)
open Rhone.Probability.StructuredMoranSkorokhodLimit
  (GridSource gridSourceLaw gridTrajectory continuousTrajectory realizes
    measurable_gridTrajectory measurable_continuousTrajectory gridTrajectory_eval
    moran_tendsto_skorokhod exists_moran_skorokhod_limit)

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Source: ewens2004, ch. 4, pp. 136–142. -/
def selRiseRate {N : ℕ} (q : S → S → ℝ) (s : S → ℝ) (k : Grid S N) (i : S) : ℝ :=
  Real.exp (s i / (N : ℝ)) * riseRate q k i

/-- Source: ewens2004, ch. 4, pp. 136–142. -/
def selFallRate {N : ℕ} (q : S → S → ℝ) (s : S → ℝ) (k : Grid S N) (i : S) : ℝ :=
  Real.exp (-s i / (N : ℝ)) * fallRate q k i

/-- Source: ewens2004, ch. 4, pp. 136–142. -/
def selQ {N : ℕ} (q : S → S → ℝ) (s : S → ℝ) : Matrix (Grid S N) (Grid S N) ℝ :=
  fun k z => ∑ i, (entry k (rise k i) z (selRiseRate q s k i) +
    entry k (fall k i) z (selFallRate q s k i))

private theorem entry_sum {E : Type*} [Fintype E] [DecidableEq E] (k l : E) (r : ℝ) :
    ∑ z, entry k l z r = 0 := by
  simp [entry, mul_sub, sum_sub_distrib]

private theorem entry_action {E : Type*} [Fintype E] [DecidableEq E] (k l : E) (r : ℝ)
    (F : E → ℝ) : ∑ z, entry k l z r * F z = r * (F l - F k) := by
  simp [entry, mul_sub, sub_mul, ite_mul, sum_sub_distrib]

omit [DecidableEq S] in
theorem selRiseRate_nonneg {N : ℕ} (hN : 0 < N) (q : S → S → ℝ) (hq : ∀ i j, 0 ≤ q i j)
    (s : S → ℝ) (k : Grid S N) (i : S) : 0 ≤ selRiseRate q s k i :=
  mul_nonneg (Real.exp_pos _).le (riseRate_nonneg hN q hq k i)

omit [DecidableEq S] in
theorem selFallRate_nonneg {N : ℕ} (hN : 0 < N) (q : S → S → ℝ) (hq : ∀ i j, 0 ≤ q i j)
    (s : S → ℝ) (k : Grid S N) (i : S) : 0 ≤ selFallRate q s k i :=
  mul_nonneg (Real.exp_pos _).le (fallRate_nonneg hN q hq k i)

/-- Source: ewens2004, ch. 4, pp. 136–142. -/
def selChain {N : ℕ} (hN : 0 < N) (q : S → S → ℝ) (hq : ∀ i j, 0 ≤ q i j)
    (s : S → ℝ) : RateChain (Grid S N) where
  Q := selQ q s
  off_diag_nonneg k z h := by
    unfold selQ
    have hentry (r : ℝ) (hr : 0 ≤ r) (u : Grid S N) : 0 ≤ entry k u z r := by
      unfold entry
      rw [ite_eq_right (Ne.symm h), sub_zero]
      exact mul_nonneg hr (by split_ifs <;> norm_num)
    exact sum_nonneg fun i _ => add_nonneg
      (hentry _ (selRiseRate_nonneg hN q hq s k i) _)
      (hentry _ (selFallRate_nonneg hN q hq s k i) _)
  row_sum k := by
    unfold selQ
    rw [sum_comm]
    simp only [sum_add_distrib, entry_sum, sum_const_zero, add_zero]

/-- Source: nagylaki1992, ch. 6, pp. 131–146. -/
def selPotential {N : ℕ} (s : S → ℝ) (k : Grid S N) : ℝ :=
  ∑ i, s i * freq (k i)

private theorem freq_stepUp_of_lt {N : ℕ} {k : Fin (N + 1)} (hk : k.val < N) :
    freq (stepUp k) = freq k + 1 / (N : ℝ) := by
  have hl : k.val + 1 ≤ N := hk
  simp [freq, stepUp, min_eq_left hl, Nat.cast_add, add_div]

private theorem freq_stepDown_of_pos {N : ℕ} {k : Fin (N + 1)} (hk : 0 < k.val) :
    freq (stepDown k) = freq k - 1 / (N : ℝ) := by
  have hl : 1 ≤ k.val := hk
  simp [freq, stepDown, Nat.cast_sub hl, sub_div]

omit [Fintype S] in
private theorem rise_eq_self_of_eq {N : ℕ} {k : Grid S N} {i : S} (h : (k i).val = N) :
    rise k i = k := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp only [rise, Function.update_self]
    apply Fin.ext
    simp [stepUp, h]
  · simp [rise, hj]

omit [Fintype S] in
private theorem fall_eq_self_of_eq {N : ℕ} {k : Grid S N} {i : S} (h : (k i).val = 0) :
    fall k i = k := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp only [fall, Function.update_self]
    apply Fin.ext
    simp [stepDown, h]
  · simp [fall, hj]

private theorem selPotential_rise_sub {N : ℕ} (s : S → ℝ) (k : Grid S N) (i : S)
    (hk : (k i).val < N) :
    selPotential s (rise k i) - selPotential s k = s i / (N : ℝ) := by
  unfold selPotential
  rw [← sum_sub_distrib]
  have hterm (j : S) :
      s j * freq (rise k i j) - s j * freq (k j) =
        if j = i then s i / (N : ℝ) else 0 := by
    by_cases hj : j = i
    · subst hj
      simp only [rise, Function.update_self, ite_true, freq_stepUp_of_lt hk]
      ring
    · simp [rise, hj]
  simp [hterm]

private theorem selPotential_fall_sub {N : ℕ} (s : S → ℝ) (k : Grid S N) (i : S)
    (hk : 0 < (k i).val) :
    selPotential s (fall k i) - selPotential s k = -s i / (N : ℝ) := by
  unfold selPotential
  rw [← sum_sub_distrib]
  have hterm (j : S) :
      s j * freq (fall k i j) - s j * freq (k j) =
        if j = i then -s i / (N : ℝ) else 0 := by
    by_cases hj : j = i
    · subst hj
      simp only [fall, Function.update_self, ite_true, freq_stepDown_of_pos hk]
      ring
    · simp [fall, hj]
  simp [hterm]

/-- Source: ethier_kurtz1986, ch. 4, sec. 2, pp. 161–169. -/
theorem selChain_Q_eq_tilt {N : ℕ} (hN : 0 < N) (q : S → S → ℝ) (hq : ∀ i j, 0 ≤ q i j)
    (s : S → ℝ) {k z : Grid S N} (h : k ≠ z) :
    (selChain hN q hq s).Q k z =
      Real.exp (selPotential s z - selPotential s k) * (chain hN q hq).Q k z := by
  change selQ q s k z = Real.exp (selPotential s z - selPotential s k) *
    (∑ i, (entry k (rise k i) z (riseRate q k i) + entry k (fall k i) z (fallRate q k i)))
  unfold selQ
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_add]
  congr 1
  · unfold entry selRiseRate
    rw [ite_eq_right (Ne.symm h), sub_zero]
    by_cases hz : z = rise k i
    · subst hz
      have hk : (k i).val < N := by
        by_contra hge
        have heq : (k i).val = N := by have := (k i).isLt; omega
        exact h (rise_eq_self_of_eq heq).symm
      rw [selPotential_rise_sub s k i hk]
      simp
    · simp [hz]
  · unfold entry selFallRate
    rw [ite_eq_right (Ne.symm h), sub_zero]
    by_cases hz : z = fall k i
    · subst hz
      have hk : 0 < (k i).val := by
        by_contra hle
        have heq : (k i).val = 0 := by omega
        exact h (fall_eq_self_of_eq heq).symm
      rw [selPotential_fall_sub s k i hk]
      simp
    · simp [hz]

theorem selChain_action {N : ℕ} (hN : 0 < N) (q : S → S → ℝ) (hq : ∀ i j, 0 ≤ q i j)
    (s : S → ℝ) (F : Grid S N → ℝ) (k : Grid S N) :
    action (selChain hN q hq s) F k =
      ∑ i, (selRiseRate q s k i * (F (rise k i) - F k) +
        selFallRate q s k i * (F (fall k i) - F k)) := by
  unfold action
  change ∑ z, selQ q s k z * F z = _
  unfold selQ
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp only [add_mul, sum_add_distrib, entry_action]

omit [DecidableEq S] in
private theorem riseRate_eq_zero_of_eq {N : ℕ} (hN : 0 < N) (q : S → S → ℝ) (k : Grid S N)
    (i : S) (h : (k i).val = N) : riseRate q k i = 0 := by
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hf : freq (k i) = 1 := by rw [freq, h, div_self hn]
  simp [riseRate, hf]

omit [DecidableEq S] in
private theorem fallRate_eq_zero_of_eq {N : ℕ} (q : S → S → ℝ) (k : Grid S N)
    (i : S) (h : (k i).val = 0) : fallRate q k i = 0 := by
  have hf : freq (k i) = 0 := by simp [freq, h]
  simp [fallRate, hf]

theorem chain_rate_eq {N : ℕ} (hN : 0 < N) (q : S → S → ℝ) (hq : ∀ i j, 0 ≤ q i j)
    (k : Grid S N) :
    (chain hN q hq).rate k = ∑ i, (riseRate q k i + fallRate q k i) := by
  unfold RateChain.rate
  change -(∑ i, (entry k (rise k i) k (riseRate q k i) +
    entry k (fall k i) k (fallRate q k i))) = _
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  have h1 : entry k (rise k i) k (riseRate q k i) = -riseRate q k i := by
    unfold entry
    by_cases hk : (k i).val = N
    · simp [riseRate_eq_zero_of_eq hN q k i hk]
    · have hne : k ≠ rise k i := by
        intro heq
        have hv : (k i).val = (stepUp (k i)).val := by
          simpa [rise] using congrArg (fun g : Grid S N => (g i).val) heq
        have hlt : (k i).val < N := by have := (k i).isLt; omega
        simp only [stepUp, min_eq_left (Nat.succ_le_of_lt hlt)] at hv
        omega
      simp [hne]
  have h2 : entry k (fall k i) k (fallRate q k i) = -fallRate q k i := by
    unfold entry
    by_cases hk : (k i).val = 0
    · simp [fallRate_eq_zero_of_eq q k i hk]
    · have hne : k ≠ fall k i := by
        intro heq
        have hv : (k i).val = (stepDown (k i)).val := by
          simpa [fall] using congrArg (fun g : Grid S N => (g i).val) heq
        simp only [stepDown] at hv
        omega
      simp [hne]
  rw [h1, h2]
  ring

theorem selChain_rate_eq {N : ℕ} (hN : 0 < N) (q : S → S → ℝ) (hq : ∀ i j, 0 ≤ q i j)
    (s : S → ℝ) (k : Grid S N) :
    (selChain hN q hq s).rate k = ∑ i, (selRiseRate q s k i + selFallRate q s k i) := by
  unfold RateChain.rate
  change -(∑ i, (entry k (rise k i) k (selRiseRate q s k i) +
    entry k (fall k i) k (selFallRate q s k i))) = _
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  have h1 : entry k (rise k i) k (selRiseRate q s k i) = -selRiseRate q s k i := by
    unfold entry
    by_cases hk : (k i).val = N
    · simp [selRiseRate, riseRate_eq_zero_of_eq hN q k i hk]
    · have hne : k ≠ rise k i := by
        intro heq
        have hv : (k i).val = (stepUp (k i)).val := by
          simpa [rise] using congrArg (fun g : Grid S N => (g i).val) heq
        have hlt : (k i).val < N := by have := (k i).isLt; omega
        simp only [stepUp, min_eq_left (Nat.succ_le_of_lt hlt)] at hv
        omega
      simp [hne]
  have h2 : entry k (fall k i) k (selFallRate q s k i) = -selFallRate q s k i := by
    unfold entry
    by_cases hk : (k i).val = 0
    · simp [selFallRate, fallRate_eq_zero_of_eq q k i hk]
    · have hne : k ≠ fall k i := by
        intro heq
        have hv : (k i).val = (stepDown (k i)).val := by
          simpa [fall] using congrArg (fun g : Grid S N => (g i).val) heq
        simp only [stepDown] at hv
        omega
      simp [hne]
  rw [h1, h2]
  ring

private theorem abs_exp_sub_one_le (u : ℝ) :
    |Real.exp u - 1| ≤ Real.exp |u| * |u| := by
  have h := (convex_Icc (-|u|) |u|).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Real.exp) (f' := Real.exp) (C := Real.exp |u|)
    (fun t _ => (Real.hasDerivAt_exp t).hasDerivWithinAt)
    (fun t ht => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr ht.2)
    ⟨neg_nonpos.mpr (abs_nonneg u), abs_nonneg u⟩
    ⟨neg_abs_le u, le_abs_self u⟩
  simpa [Real.norm_eq_abs, Real.exp_zero] using h

private theorem abs_exp_sub_one_sub_le (u : ℝ) :
    |Real.exp u - 1 - u| ≤ Real.exp |u| * |u| ^ 2 := by
  let g : ℝ → ℝ := fun t => Real.exp t - 1 - t
  have h := (convex_Icc (-|u|) |u|).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := g) (f' := fun t => Real.exp t - 1) (C := Real.exp |u| * |u|)
    (fun t _ => (((Real.hasDerivAt_exp t).sub_const 1).sub (hasDerivAt_id t)).hasDerivWithinAt)
    (fun t ht => by
      rw [Real.norm_eq_abs]
      have ht' : |t| ≤ |u| := abs_le.mpr ht
      calc
        |Real.exp t - 1| ≤ Real.exp |t| * |t| := abs_exp_sub_one_le t
        _ ≤ Real.exp |u| * |u| :=
          mul_le_mul (Real.exp_le_exp.mpr ht') ht' (abs_nonneg t) (Real.exp_pos _).le)
    ⟨neg_nonpos.mpr (abs_nonneg u), abs_nonneg u⟩
    ⟨neg_abs_le u, le_abs_self u⟩
  have hg0 : g 0 = 0 := by simp [g]
  simpa [g, hg0, Real.norm_eq_abs, sq, mul_assoc] using h

private theorem abs_exp_sub_quad_le (u : ℝ) :
    |Real.exp u - 1 - u - u ^ 2 / 2| ≤ Real.exp |u| * |u| ^ 3 := by
  let g : ℝ → ℝ := fun t => Real.exp t - 1 - t - t ^ 2 / 2
  have hderiv (t : ℝ) : HasDerivAt g (Real.exp t - 1 - t) t := by
    have hsq : HasDerivAt (fun x : ℝ => x ^ 2 / 2) t t := by
      simpa using ((hasDerivAt_pow 2 t).div_const (2 : ℝ))
    exact (((Real.hasDerivAt_exp t).sub_const 1).sub (hasDerivAt_id t)).sub hsq
  have h := (convex_Icc (-|u|) |u|).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := g) (f' := fun t => Real.exp t - 1 - t) (C := Real.exp |u| * |u| ^ 2)
    (fun t _ => (hderiv t).hasDerivWithinAt)
    (fun t ht => by
      rw [Real.norm_eq_abs]
      have ht' : |t| ≤ |u| := abs_le.mpr ht
      calc
        |Real.exp t - 1 - t| ≤ Real.exp |t| * |t| ^ 2 := abs_exp_sub_one_sub_le t
        _ ≤ Real.exp |u| * |u| ^ 2 :=
          mul_le_mul (Real.exp_le_exp.mpr ht') (pow_le_pow_left₀ (abs_nonneg t) ht' 2)
            (sq_nonneg _) (Real.exp_pos _).le)
    ⟨neg_nonpos.mpr (abs_nonneg u), abs_nonneg u⟩
    ⟨neg_abs_le u, le_abs_self u⟩
  have hg0 : g 0 = 0 := by simp [g]
  have h1 : |Real.exp u - 1 - u - u ^ 2 / 2| ≤ Real.exp |u| * |u| ^ 2 * |u| := by
    simpa [g, hg0, Real.norm_eq_abs] using h
  exact h1.trans_eq (by ring)

private theorem abs_exp_sub_exp_le {M a b : ℝ} (ha : a ≤ M) (hb : b ≤ M) :
    |Real.exp a - Real.exp b| ≤ Real.exp M * |a - b| := by
  have h := (convex_Icc (min a b) (max a b)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Real.exp) (f' := Real.exp) (C := Real.exp M)
    (fun t _ => (Real.hasDerivAt_exp t).hasDerivWithinAt)
    (fun t ht => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (ht.2.trans (max_le ha hb)))
    ⟨min_le_right a b, le_max_right a b⟩
    ⟨min_le_left a b, le_max_left a b⟩
  simpa [Real.norm_eq_abs] using h

omit [Fintype S] [DecidableEq S] in
private theorem mvPoly_bound_on_cube (f : MvPolynomial S ℝ) :
    ∃ B ≥ 0, ∀ x : S → ℝ, (∀ j, x j ∈ Set.Icc (0 : ℝ) 1) →
      |MvPolynomial.eval x f| ≤ B := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    exact ⟨|a|, abs_nonneg a, fun x _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨Bp, hBp, hbp⟩ := hp
    obtain ⟨Bq, hBq, hbq⟩ := hq
    refine ⟨Bp + Bq, add_nonneg hBp hBq, fun x hx => ?_⟩
    rw [map_add]
    exact (abs_add_le _ _).trans (add_le_add (hbp x hx) (hbq x hx))
  | mul_X p j hp =>
    obtain ⟨Bp, hBp, hbp⟩ := hp
    refine ⟨Bp, hBp, fun x hx => ?_⟩
    rw [map_mul, MvPolynomial.eval_X, abs_mul, abs_of_nonneg (hx j).1]
    exact (mul_le_mul_of_nonneg_right (hbp x hx) (hx j).1).trans
      (mul_le_of_le_one_right hBp (hx j).2)

omit [Fintype S] in
private theorem mvPoly_taylor_bound (f : MvPolynomial S ℝ) (i : S) :
    ∃ M ≥ 0, ∀ (x : S → ℝ), (∀ j, x j ∈ Set.Icc (0 : ℝ) 1) → ∀ δ : ℝ, |δ| ≤ 1 →
      |MvPolynomial.eval (Function.update x i (x i + δ)) f -
        MvPolynomial.eval x f -
        δ * MvPolynomial.eval x (MvPolynomial.pderiv i f) -
        (δ ^ 2 / 2) * MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.pderiv i f))| ≤
        M * |δ| ^ 3 := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, le_rfl, fun x _ δ _ => ?_⟩
    simp
  | add p q hp hq =>
    obtain ⟨Mp, hMp, hbp⟩ := hp
    obtain ⟨Mq, hMq, hbq⟩ := hq
    refine ⟨Mp + Mq, add_nonneg hMp hMq, fun x hx δ hδ => ?_⟩
    simp only [map_add]
    have heq :
        (MvPolynomial.eval (Function.update x i (x i + δ)) p +
          MvPolynomial.eval (Function.update x i (x i + δ)) q) -
          (MvPolynomial.eval x p + MvPolynomial.eval x q) -
          δ * (MvPolynomial.eval x (MvPolynomial.pderiv i p) +
            MvPolynomial.eval x (MvPolynomial.pderiv i q)) -
          δ ^ 2 / 2 * (MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.pderiv i p)) +
            MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.pderiv i q))) =
        (MvPolynomial.eval (Function.update x i (x i + δ)) p -
          MvPolynomial.eval x p -
          δ * MvPolynomial.eval x (MvPolynomial.pderiv i p) -
          δ ^ 2 / 2 * MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.pderiv i p))) +
        (MvPolynomial.eval (Function.update x i (x i + δ)) q -
          MvPolynomial.eval x q -
          δ * MvPolynomial.eval x (MvPolynomial.pderiv i q) -
          δ ^ 2 / 2 * MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.pderiv i q))) := by
      ring
    rw [heq]
    calc
      _ ≤ Mp * |δ| ^ 3 + Mq * |δ| ^ 3 := (abs_add_le _ _).trans
          (add_le_add (hbp x hx δ hδ) (hbq x hx δ hδ))
      _ = (Mp + Mq) * |δ| ^ 3 := by ring
  | mul_X p j hp =>
    obtain ⟨Mp, hMp, hbp⟩ := hp
    by_cases hji : j = i
    · subst hji
      obtain ⟨B2, hB2, hb2⟩ :=
        mvPoly_bound_on_cube (MvPolynomial.pderiv j (MvPolynomial.pderiv j p))
      refine ⟨2 * Mp + B2 / 2, by positivity, fun x hx δ hδ => ?_⟩
      have hd1 : MvPolynomial.pderiv j (p * MvPolynomial.X j) =
          MvPolynomial.pderiv j p * MvPolynomial.X j + p := by
        rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self]
        ring
      have hd2 : MvPolynomial.pderiv j (MvPolynomial.pderiv j (p * MvPolynomial.X j)) =
          MvPolynomial.pderiv j (MvPolynomial.pderiv j p) * MvPolynomial.X j +
            2 * MvPolynomial.pderiv j p := by
        rw [hd1, map_add, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self]
        ring
      rw [hd2, hd1]
      simp only [map_add, map_mul, MvPolynomial.eval_X, Function.update_self, map_ofNat]
      set R := MvPolynomial.eval (Function.update x j (x j + δ)) p -
        MvPolynomial.eval x p -
        δ * MvPolynomial.eval x (MvPolynomial.pderiv j p) -
        δ ^ 2 / 2 * MvPolynomial.eval x (MvPolynomial.pderiv j (MvPolynomial.pderiv j p))
      have hId :
          MvPolynomial.eval (Function.update x j (x j + δ)) p * (x j + δ) -
            MvPolynomial.eval x p * x j -
            δ * (MvPolynomial.eval x (MvPolynomial.pderiv j p) * x j + MvPolynomial.eval x p) -
            δ ^ 2 / 2 * (MvPolynomial.eval x (MvPolynomial.pderiv j (MvPolynomial.pderiv j p)) *
              x j + 2 * MvPolynomial.eval x (MvPolynomial.pderiv j p)) =
          R * (x j + δ) + (δ ^ 3 / 2) *
            MvPolynomial.eval x (MvPolynomial.pderiv j (MvPolynomial.pderiv j p)) := by
        dsimp [R]; ring
      rw [hId]
      have hxj : |x j + δ| ≤ 2 := by
        have h1 : |x j| ≤ 1 := abs_le.mpr ⟨by linarith [(hx j).1], (hx j).2⟩
        linarith [abs_add_le (x j) δ]
      have hR : |R| ≤ Mp * |δ| ^ 3 := hbp x hx δ hδ
      have hP2 : |MvPolynomial.eval x (MvPolynomial.pderiv j (MvPolynomial.pderiv j p))| ≤ B2 :=
        hb2 x hx
      calc
        |R * (x j + δ) + δ ^ 3 / 2 *
            MvPolynomial.eval x (MvPolynomial.pderiv j (MvPolynomial.pderiv j p))|
          ≤ |R * (x j + δ)| + |δ ^ 3 / 2 *
              MvPolynomial.eval x (MvPolynomial.pderiv j (MvPolynomial.pderiv j p))| :=
            abs_add_le _ _
        _ = |R| * |x j + δ| + |δ| ^ 3 / 2 *
              |MvPolynomial.eval x (MvPolynomial.pderiv j (MvPolynomial.pderiv j p))| := by
            rw [abs_mul, abs_mul, abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ (Mp * |δ| ^ 3) * 2 + |δ| ^ 3 / 2 * B2 := by
            gcongr
        _ = (2 * Mp + B2 / 2) * |δ| ^ 3 := by ring
    · refine ⟨Mp, hMp, fun x hx δ hδ => ?_⟩
      have hd1 : MvPolynomial.pderiv i (p * MvPolynomial.X j) =
          MvPolynomial.pderiv i p * MvPolynomial.X j := by
        rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne hji]
        ring
      have hd2 : MvPolynomial.pderiv i (MvPolynomial.pderiv i (p * MvPolynomial.X j)) =
          MvPolynomial.pderiv i (MvPolynomial.pderiv i p) * MvPolynomial.X j := by
        rw [hd1, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne hji]
        ring
      rw [hd2, hd1]
      simp only [map_mul, MvPolynomial.eval_X, Function.update_of_ne hji]
      have hId :
          MvPolynomial.eval (Function.update x i (x i + δ)) p * x j -
            MvPolynomial.eval x p * x j -
            δ * (MvPolynomial.eval x (MvPolynomial.pderiv i p) * x j) -
            δ ^ 2 / 2 * (MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.pderiv i p)) *
              x j) =
          (MvPolynomial.eval (Function.update x i (x i + δ)) p -
            MvPolynomial.eval x p -
            δ * MvPolynomial.eval x (MvPolynomial.pderiv i p) -
            δ ^ 2 / 2 * MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.pderiv i p))) *
            x j := by ring
      rw [hId, abs_mul, abs_of_nonneg (hx j).1]
      exact (mul_le_mul_of_nonneg_right (hbp x hx δ hδ) (hx j).1).trans
        (mul_le_of_le_one_right (by positivity) (hx j).2)

/-- Source: ewens2004, ch. 4, pp. 136–142; nagylaki1992, ch. 6, pp. 131–146. -/
def selDiffGen (q : S → S → ℝ) (s : S → ℝ) (f : MvPolynomial S ℝ) (x : S → ℝ) : ℝ :=
  ∑ i, ((∑ j, q i j * (x j - x i)) + s i * x i * (1 - x i)) *
      MvPolynomial.eval x (MvPolynomial.pderiv i f) +
    (1 / 2) * ∑ i, x i * (1 - x i) *
      MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.pderiv i f))

private theorem selRise_weighted_diff {N : ℕ} (hN : 0 < N) (q : S → S → ℝ) (s : S → ℝ)
    (k : Grid S N) (i : S) (F : (S → ℝ) → ℝ) :
    selRiseRate q s k i * (F (fun j => freq (rise k i j)) - F (fun j => freq (k j))) =
      selRiseRate q s k i *
        (F (Function.update (fun j => freq (k j)) i (freq (k i) + 1 / (N : ℝ))) -
          F (fun j => freq (k j))) := by
  by_cases h : (k i).val = N
  · simp [selRiseRate, riseRate_eq_zero_of_eq hN q k i h]
  · have hlt : (k i).val < N := by have := (k i).isLt; omega
    have hfun : (fun j => freq (rise k i j)) =
        Function.update (fun j => freq (k j)) i (freq (k i) + 1 / (N : ℝ)) := by
      funext j
      by_cases hj : j = i
      · subst hj
        simp [rise, freq_stepUp_of_lt hlt]
      · simp [rise, hj]
    rw [hfun]

private theorem selFall_weighted_diff {N : ℕ} (q : S → S → ℝ) (s : S → ℝ)
    (k : Grid S N) (i : S) (F : (S → ℝ) → ℝ) :
    selFallRate q s k i * (F (fun j => freq (fall k i j)) - F (fun j => freq (k j))) =
      selFallRate q s k i *
        (F (Function.update (fun j => freq (k j)) i (freq (k i) - 1 / (N : ℝ))) -
          F (fun j => freq (k j))) := by
  by_cases h : (k i).val = 0
  · simp [selFallRate, fallRate_eq_zero_of_eq q k i h]
  · have hpos : 0 < (k i).val := by omega
    have hfun : (fun j => freq (fall k i j)) =
        Function.update (fun j => freq (k j)) i (freq (k i) - 1 / (N : ℝ)) := by
      funext j
      by_cases hj : j = i
      · subst hj
        simp [fall, freq_stepDown_of_pos hpos]
      · simp [fall, hj]
    rw [hfun]

omit [DecidableEq S] in
private theorem riseMig_bound {N : ℕ} (hN : 0 < N) (q : S → S → ℝ) (hq : ∀ i j, 0 ≤ q i j)
    (k : Grid S N) (i : S) :
    0 ≤ ∑ j, q i j * (1 - freq (k i)) * freq (k j) ∧
      ∑ j, q i j * (1 - freq (k i)) * freq (k j) ≤ rowRate q i := by
  have hf (j : S) := freq_mem hN (k j)
  constructor
  · exact sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hq i j) (sub_nonneg.mpr (hf i).2)) (hf j).1
  · unfold rowRate
    apply sum_le_sum
    intro j _
    have h1 : (1 - freq (k i)) * freq (k j) ≤ 1 := by
      nlinarith [(hf i).1, (hf i).2, (hf j).1, (hf j).2]
    calc
      q i j * (1 - freq (k i)) * freq (k j) = q i j * ((1 - freq (k i)) * freq (k j)) := by ring
      _ ≤ q i j * 1 := mul_le_mul_of_nonneg_left h1 (hq i j)
      _ = q i j := mul_one _

omit [DecidableEq S] in
private theorem fallMig_bound {N : ℕ} (hN : 0 < N) (q : S → S → ℝ) (hq : ∀ i j, 0 ≤ q i j)
    (k : Grid S N) (i : S) :
    0 ≤ ∑ j, q i j * freq (k i) * (1 - freq (k j)) ∧
      ∑ j, q i j * freq (k i) * (1 - freq (k j)) ≤ rowRate q i := by
  have hf (j : S) := freq_mem hN (k j)
  constructor
  · exact sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hq i j) (hf i).1) (sub_nonneg.mpr (hf j).2)
  · unfold rowRate
    apply sum_le_sum
    intro j _
    have h1 : freq (k i) * (1 - freq (k j)) ≤ 1 := by
      nlinarith [(hf i).1, (hf i).2, (hf j).1, (hf j).2]
    calc
      q i j * freq (k i) * (1 - freq (k j)) = q i j * (freq (k i) * (1 - freq (k j))) := by ring
      _ ≤ q i j * 1 := mul_le_mul_of_nonneg_left h1 (hq i j)
      _ = q i j := mul_one _

omit [DecidableEq S] in
private theorem selCoeff_first_error {N : ℕ} (hN : 0 < N) (q : S → S → ℝ)
    (hq : ∀ i j, 0 ≤ q i j) (s : S → ℝ) (k : Grid S N) (i : S) :
    |(1 / (N : ℝ)) * (selRiseRate q s k i - selFallRate q s k i) -
        (drift q k i + s i * freq (k i) * (1 - freq (k i)))| ≤
      Real.exp |s i| * ((s i) ^ 2 + 2 * |s i| * rowRate q i) / (N : ℝ) := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set u := s i / (N : ℝ)
  set v := freq (k i) * (1 - freq (k i))
  set Mp := ∑ j, q i j * (1 - freq (k i)) * freq (k j)
  set Mm := ∑ j, q i j * freq (k i) * (1 - freq (k j))
  have hMdiff : Mp - Mm = drift q k i := by
    unfold drift
    simp only [Mp, Mm, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    ring
  have hId : (1 / (N : ℝ)) * (selRiseRate q s k i - selFallRate q s k i) -
      (drift q k i + s i * freq (k i) * (1 - freq (k i))) =
      ((N : ℝ) / 2) * ((Real.exp u - 1 - u) - (Real.exp (-u) - 1 - (-u))) * v +
        (Real.exp u - 1) * Mp - (Real.exp (-u) - 1) * Mm := by
    rw [← hMdiff]
    unfold selRiseRate selFallRate riseRate fallRate
    have hr1 : ∑ j, (N : ℝ) * q i j * (1 - freq (k i)) * freq (k j) = (N : ℝ) * Mp := by
      simp only [Mp, mul_sum, mul_assoc]
    have hr2 : ∑ j, (N : ℝ) * q i j * freq (k i) * (1 - freq (k j)) = (N : ℝ) * Mm := by
      simp only [Mm, mul_sum, mul_assoc]
    rw [hr1, hr2]
    have hneg : -s i / (N : ℝ) = -u := by simp [u, neg_div]
    rw [hneg]
    dsimp [u, v]
    field_simp [hNp.ne']
    ring
  rw [hId]
  have hu : |u| = |s i| / (N : ℝ) := by rw [abs_div, abs_of_pos hNp]
  have hu_le : |u| ≤ |s i| := by
    rw [hu]
    exact div_le_self (abs_nonneg _) hN1
  have hv_nn : 0 ≤ v := mul_nonneg (freq_mem hN (k i)).1 (sub_nonneg.mpr (freq_mem hN (k i)).2)
  have hv_le : v ≤ 1 := by
    have hf := freq_mem hN (k i)
    nlinarith [hf.1, hf.2]
  have hMp := riseMig_bound hN q hq k i
  have hMm := fallMig_bound hN q hq k i
  have he1 : |Real.exp u - 1 - u| ≤ Real.exp |s i| * (s i) ^ 2 / (N : ℝ) ^ 2 := by
    calc
      |Real.exp u - 1 - u| ≤ Real.exp |u| * |u| ^ 2 := abs_exp_sub_one_sub_le u
      _ ≤ Real.exp |s i| * (|s i| / (N : ℝ)) ^ 2 := by
          rw [← hu]
          exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hu_le) (sq_nonneg _)
      _ = Real.exp |s i| * (s i) ^ 2 / (N : ℝ) ^ 2 := by rw [div_pow, sq_abs]; ring
  have he2 : |Real.exp (-u) - 1 - (-u)| ≤ Real.exp |s i| * (s i) ^ 2 / (N : ℝ) ^ 2 := by
    have h := abs_exp_sub_one_sub_le (-u)
    rw [abs_neg] at h
    calc
      |Real.exp (-u) - 1 - (-u)| ≤ Real.exp |u| * |u| ^ 2 := h
      _ ≤ Real.exp |s i| * (|s i| / (N : ℝ)) ^ 2 := by
          rw [← hu]
          exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hu_le) (sq_nonneg _)
      _ = Real.exp |s i| * (s i) ^ 2 / (N : ℝ) ^ 2 := by rw [div_pow, sq_abs]; ring
  have he3 : |Real.exp u - 1| ≤ Real.exp |s i| * |s i| / (N : ℝ) := by
    calc
      |Real.exp u - 1| ≤ Real.exp |u| * |u| := abs_exp_sub_one_le u
      _ ≤ Real.exp |s i| * (|s i| / (N : ℝ)) := by
          rw [← hu]
          exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hu_le) (abs_nonneg _)
      _ = Real.exp |s i| * |s i| / (N : ℝ) := by ring
  have he4 : |Real.exp (-u) - 1| ≤ Real.exp |s i| * |s i| / (N : ℝ) := by
    have h := abs_exp_sub_one_le (-u)
    rw [abs_neg] at h
    calc
      |Real.exp (-u) - 1| ≤ Real.exp |u| * |u| := h
      _ ≤ Real.exp |s i| * (|s i| / (N : ℝ)) := by
          rw [← hu]
          exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hu_le) (abs_nonneg _)
      _ = Real.exp |s i| * |s i| / (N : ℝ) := by ring
  have ht1 : |((N : ℝ) / 2) * ((Real.exp u - 1 - u) - (Real.exp (-u) - 1 - (-u))) * v| ≤
      Real.exp |s i| * (s i) ^ 2 / (N : ℝ) := by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (N : ℝ) / 2),
      abs_of_nonneg hv_nn]
    calc
      (N : ℝ) / 2 * |(Real.exp u - 1 - u) - (Real.exp (-u) - 1 - (-u))| * v
        ≤ (N : ℝ) / 2 * (|Real.exp u - 1 - u| + |Real.exp (-u) - 1 - (-u)|) * 1 := by
          apply mul_le_mul _ hv_le hv_nn (by positivity)
          exact mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity)
      _ ≤ (N : ℝ) / 2 * (Real.exp |s i| * (s i) ^ 2 / (N : ℝ) ^ 2 +
            Real.exp |s i| * (s i) ^ 2 / (N : ℝ) ^ 2) * 1 := by
          gcongr
      _ = Real.exp |s i| * (s i) ^ 2 / (N : ℝ) := by field_simp [hNp.ne']; ring
  have ht2 : |(Real.exp u - 1) * Mp| ≤ Real.exp |s i| * |s i| * rowRate q i / (N : ℝ) := by
    rw [abs_mul, abs_of_nonneg hMp.1]
    calc
      |Real.exp u - 1| * Mp ≤ (Real.exp |s i| * |s i| / (N : ℝ)) * rowRate q i :=
        mul_le_mul he3 hMp.2 hMp.1 (by positivity)
      _ = Real.exp |s i| * |s i| * rowRate q i / (N : ℝ) := by ring
  have ht3 : |(Real.exp (-u) - 1) * Mm| ≤ Real.exp |s i| * |s i| * rowRate q i / (N : ℝ) := by
    rw [abs_mul, abs_of_nonneg hMm.1]
    calc
      |Real.exp (-u) - 1| * Mm ≤ (Real.exp |s i| * |s i| / (N : ℝ)) * rowRate q i :=
        mul_le_mul he4 hMm.2 hMm.1 (by positivity)
      _ = Real.exp |s i| * |s i| * rowRate q i / (N : ℝ) := by ring
  calc
    |((N : ℝ) / 2) * ((Real.exp u - 1 - u) - (Real.exp (-u) - 1 - (-u))) * v +
        (Real.exp u - 1) * Mp - (Real.exp (-u) - 1) * Mm|
      ≤ |((N : ℝ) / 2) * ((Real.exp u - 1 - u) - (Real.exp (-u) - 1 - (-u))) * v +
          (Real.exp u - 1) * Mp| + |(Real.exp (-u) - 1) * Mm| := abs_sub _ _
    _ ≤ |((N : ℝ) / 2) * ((Real.exp u - 1 - u) - (Real.exp (-u) - 1 - (-u))) * v| +
          |(Real.exp u - 1) * Mp| + |(Real.exp (-u) - 1) * Mm| := by
        linarith [abs_add_le
          (((N : ℝ) / 2) * ((Real.exp u - 1 - u) - (Real.exp (-u) - 1 - (-u))) * v)
          ((Real.exp u - 1) * Mp)]
    _ ≤ Real.exp |s i| * (s i) ^ 2 / (N : ℝ) +
          Real.exp |s i| * |s i| * rowRate q i / (N : ℝ) +
          Real.exp |s i| * |s i| * rowRate q i / (N : ℝ) := by linarith
    _ = Real.exp |s i| * ((s i) ^ 2 + 2 * |s i| * rowRate q i) / (N : ℝ) := by ring

omit [DecidableEq S] in
private theorem selCoeff_second_error {N : ℕ} (hN : 0 < N) (q : S → S → ℝ)
    (hq : ∀ i j, 0 ≤ q i j) (s : S → ℝ) (k : Grid S N) (i : S) :
    |((1 / (N : ℝ)) ^ 2 / 2) * (selRiseRate q s k i + selFallRate q s k i) -
        (1 / 2) * (freq (k i) * (1 - freq (k i)))| ≤
      Real.exp |s i| * (|s i| / 2 + rowRate q i) / (N : ℝ) := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set u := s i / (N : ℝ)
  set v := freq (k i) * (1 - freq (k i))
  set Mp := ∑ j, q i j * (1 - freq (k i)) * freq (k j)
  set Mm := ∑ j, q i j * freq (k i) * (1 - freq (k j))
  have hId : ((1 / (N : ℝ)) ^ 2 / 2) * (selRiseRate q s k i + selFallRate q s k i) -
      (1 / 2) * v =
      (1 / 4) * ((Real.exp u - 1) + (Real.exp (-u) - 1)) * v +
        (1 / (2 * (N : ℝ))) * (Real.exp u * Mp + Real.exp (-u) * Mm) := by
    unfold selRiseRate selFallRate riseRate fallRate
    have hr1 : ∑ j, (N : ℝ) * q i j * (1 - freq (k i)) * freq (k j) = (N : ℝ) * Mp := by
      simp only [Mp, mul_sum, mul_assoc]
    have hr2 : ∑ j, (N : ℝ) * q i j * freq (k i) * (1 - freq (k j)) = (N : ℝ) * Mm := by
      simp only [Mm, mul_sum, mul_assoc]
    rw [hr1, hr2]
    have hneg : -s i / (N : ℝ) = -u := by simp [u, neg_div]
    rw [hneg]
    dsimp [u, v]
    field_simp [hNp.ne']
    ring
  rw [hId]
  have hu : |u| = |s i| / (N : ℝ) := by rw [abs_div, abs_of_pos hNp]
  have hu_le : |u| ≤ |s i| := by
    rw [hu]
    exact div_le_self (abs_nonneg _) hN1
  have hv_nn : 0 ≤ v := mul_nonneg (freq_mem hN (k i)).1 (sub_nonneg.mpr (freq_mem hN (k i)).2)
  have hv_le : v ≤ 1 := by
    have hf := freq_mem hN (k i)
    nlinarith [hf.1, hf.2]
  have hMp := riseMig_bound hN q hq k i
  have hMm := fallMig_bound hN q hq k i
  have he1 : |Real.exp u - 1| ≤ Real.exp |s i| * |s i| / (N : ℝ) := by
    calc
      |Real.exp u - 1| ≤ Real.exp |u| * |u| := abs_exp_sub_one_le u
      _ ≤ Real.exp |s i| * (|s i| / (N : ℝ)) := by
          rw [← hu]
          exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hu_le) (abs_nonneg _)
      _ = Real.exp |s i| * |s i| / (N : ℝ) := by ring
  have he2 : |Real.exp (-u) - 1| ≤ Real.exp |s i| * |s i| / (N : ℝ) := by
    have h := abs_exp_sub_one_le (-u)
    rw [abs_neg] at h
    calc
      |Real.exp (-u) - 1| ≤ Real.exp |u| * |u| := h
      _ ≤ Real.exp |s i| * (|s i| / (N : ℝ)) := by
          rw [← hu]
          exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hu_le) (abs_nonneg _)
      _ = Real.exp |s i| * |s i| / (N : ℝ) := by ring
  have hexp1 : Real.exp u ≤ Real.exp |s i| :=
    Real.exp_le_exp.mpr ((le_abs_self u).trans hu_le)
  have hexp2 : Real.exp (-u) ≤ Real.exp |s i| :=
    Real.exp_le_exp.mpr ((le_abs_self (-u)).trans (by rwa [abs_neg]))
  have ht1 : |(1 / 4 : ℝ) * ((Real.exp u - 1) + (Real.exp (-u) - 1)) * v| ≤
      Real.exp |s i| * (|s i| / 2) / (N : ℝ) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), abs_of_nonneg hv_nn]
    calc
      (1 / 4 : ℝ) * |(Real.exp u - 1) + (Real.exp (-u) - 1)| * v
        ≤ (1 / 4 : ℝ) * (|Real.exp u - 1| + |Real.exp (-u) - 1|) * 1 := by
          apply mul_le_mul _ hv_le hv_nn (by positivity)
          exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)
      _ ≤ (1 / 4 : ℝ) * (Real.exp |s i| * |s i| / (N : ℝ) +
            Real.exp |s i| * |s i| / (N : ℝ)) * 1 := by gcongr
      _ = Real.exp |s i| * (|s i| / 2) / (N : ℝ) := by ring
  have ht2 : |(1 / (2 * (N : ℝ))) * (Real.exp u * Mp + Real.exp (-u) * Mm)| ≤
      Real.exp |s i| * rowRate q i / (N : ℝ) := by
    have hnn : 0 ≤ Real.exp u * Mp + Real.exp (-u) * Mm :=
      add_nonneg (mul_nonneg (Real.exp_pos _).le hMp.1) (mul_nonneg (Real.exp_pos _).le hMm.1)
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * (N : ℝ))), abs_of_nonneg hnn]
    calc
      1 / (2 * (N : ℝ)) * (Real.exp u * Mp + Real.exp (-u) * Mm)
        ≤ 1 / (2 * (N : ℝ)) * (Real.exp |s i| * rowRate q i + Real.exp |s i| * rowRate q i) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul hexp1 hMp.2 hMp.1 (Real.exp_pos _).le)
              (mul_le_mul hexp2 hMm.2 hMm.1 (Real.exp_pos _).le))
            (by positivity)
      _ = Real.exp |s i| * rowRate q i / (N : ℝ) := by field_simp [hNp.ne']; ring
  calc
    |(1 / 4 : ℝ) * ((Real.exp u - 1) + (Real.exp (-u) - 1)) * v +
        (1 / (2 * (N : ℝ))) * (Real.exp u * Mp + Real.exp (-u) * Mm)|
      ≤ |(1 / 4 : ℝ) * ((Real.exp u - 1) + (Real.exp (-u) - 1)) * v| +
          |(1 / (2 * (N : ℝ))) * (Real.exp u * Mp + Real.exp (-u) * Mm)| := abs_add_le _ _
    _ ≤ Real.exp |s i| * (|s i| / 2) / (N : ℝ) + Real.exp |s i| * rowRate q i / (N : ℝ) :=
        add_le_add ht1 ht2
    _ = Real.exp |s i| * (|s i| / 2 + rowRate q i) / (N : ℝ) := by ring

omit [DecidableEq S] in
private theorem selTotalRate_le {N : ℕ} (hN : 0 < N) (q : S → S → ℝ) (hq : ∀ i j, 0 ≤ q i j)
    (s : S → ℝ) (k : Grid S N) (i : S) :
    selRiseRate q s k i + selFallRate q s k i ≤
      Real.exp |s i| * (1 + 2 * rowRate q i) * (N : ℝ) ^ 2 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  have hu_le : |s i / (N : ℝ)| ≤ |s i| := by
    rw [abs_div, abs_of_pos hNp]
    exact div_le_self (abs_nonneg _) hN1
  have hexp1 : Real.exp (s i / (N : ℝ)) ≤ Real.exp |s i| :=
    Real.exp_le_exp.mpr ((le_abs_self _).trans hu_le)
  have hexp2 : Real.exp (-s i / (N : ℝ)) ≤ Real.exp |s i| := by
    rw [neg_div]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (by rwa [abs_neg]))
  have hv_le : freq (k i) * (1 - freq (k i)) ≤ 1 := by
    have hf := freq_mem hN (k i)
    nlinarith [hf.1, hf.2]
  have hMp := riseMig_bound hN q hq k i
  have hMm := fallMig_bound hN q hq k i
  have hrise : riseRate q k i ≤ (1 / 2 + rowRate q i) * (N : ℝ) ^ 2 := by
    unfold riseRate
    have hr1 : ∑ j, (N : ℝ) * q i j * (1 - freq (k i)) * freq (k j) =
        (N : ℝ) * ∑ j, q i j * (1 - freq (k i)) * freq (k j) := by
      simp only [mul_sum, mul_assoc]
    rw [hr1]
    have hN2 : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
    have h1 : (N : ℝ) ^ 2 / 2 * freq (k i) * (1 - freq (k i)) ≤ (N : ℝ) ^ 2 / 2 := by
      have : (N : ℝ) ^ 2 / 2 * (freq (k i) * (1 - freq (k i))) ≤ (N : ℝ) ^ 2 / 2 * 1 :=
        mul_le_mul_of_nonneg_left hv_le (by positivity)
      linarith
    have h2 : (N : ℝ) * ∑ j, q i j * (1 - freq (k i)) * freq (k j) ≤
        (N : ℝ) ^ 2 * rowRate q i :=
      mul_le_mul hN2 hMp.2 hMp.1 (by positivity)
    linarith
  have hfall : fallRate q k i ≤ (1 / 2 + rowRate q i) * (N : ℝ) ^ 2 := by
    unfold fallRate
    have hr2 : ∑ j, (N : ℝ) * q i j * freq (k i) * (1 - freq (k j)) =
        (N : ℝ) * ∑ j, q i j * freq (k i) * (1 - freq (k j)) := by
      simp only [mul_sum, mul_assoc]
    rw [hr2]
    have hN2 : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
    have h1 : (N : ℝ) ^ 2 / 2 * freq (k i) * (1 - freq (k i)) ≤ (N : ℝ) ^ 2 / 2 := by
      have : (N : ℝ) ^ 2 / 2 * (freq (k i) * (1 - freq (k i))) ≤ (N : ℝ) ^ 2 / 2 * 1 :=
        mul_le_mul_of_nonneg_left hv_le (by positivity)
      linarith
    have h2 : (N : ℝ) * ∑ j, q i j * freq (k i) * (1 - freq (k j)) ≤
        (N : ℝ) ^ 2 * rowRate q i :=
      mul_le_mul hN2 hMm.2 hMm.1 (by positivity)
    linarith
  unfold selRiseRate selFallRate
  calc
    Real.exp (s i / (N : ℝ)) * riseRate q k i + Real.exp (-s i / (N : ℝ)) * fallRate q k i
      ≤ Real.exp |s i| * ((1 / 2 + rowRate q i) * (N : ℝ) ^ 2) +
          Real.exp |s i| * ((1 / 2 + rowRate q i) * (N : ℝ) ^ 2) := by
        exact add_le_add
          (mul_le_mul hexp1 hrise (riseRate_nonneg hN q hq k i) (Real.exp_pos _).le)
          (mul_le_mul hexp2 hfall (fallRate_nonneg hN q hq k i) (Real.exp_pos _).le)
    _ = Real.exp |s i| * (1 + 2 * rowRate q i) * (N : ℝ) ^ 2 := by ring

/-- Source: ethier_kurtz1986, ch. 4, sec. 2, pp. 161–169; ewens2004, ch. 4, pp. 136–142. -/
theorem selChain_generatorError_le (q : S → S → ℝ) (hq : ∀ i j, 0 ≤ q i j)
    (s : S → ℝ) (f : MvPolynomial S ℝ) :
    ∃ C ≥ 0, ∀ {N : ℕ} (hN : 0 < N) (k : Grid S N),
      |action (selChain hN q hq s) (fun z => MvPolynomial.eval (fun i => freq (z i)) f) k -
        selDiffGen q s f (fun i => freq (k i))| ≤ C / (N : ℝ) := by
  classical
  have hB1 (i : S) := mvPoly_bound_on_cube (MvPolynomial.pderiv i f)
  have hB2 (i : S) := mvPoly_bound_on_cube (MvPolynomial.pderiv i (MvPolynomial.pderiv i f))
  have hM (i : S) := mvPoly_taylor_bound f i
  choose B1 hB1_nn hB1_le using hB1
  choose B2 hB2_nn hB2_le using hB2
  choose M hM_nn hM_le using hM
  let Ci (i : S) : ℝ :=
    Real.exp |s i| * ((s i) ^ 2 + 2 * |s i| * rowRate q i) * B1 i +
    Real.exp |s i| * (|s i| / 2 + rowRate q i) * B2 i +
    Real.exp |s i| * (1 + 2 * rowRate q i) * M i
  have hCi_nn (i : S) : 0 ≤ Ci i := by
    have hrow : 0 ≤ rowRate q i := sum_nonneg fun j _ => hq i j
    dsimp [Ci]
    have := hB1_nn i
    have := hB2_nn i
    have := hM_nn i
    positivity
  refine ⟨∑ i, Ci i, sum_nonneg fun i _ => hCi_nn i, ?_⟩
  intro N hN k
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set x : S → ℝ := fun j => freq (k j)
  have hx : ∀ j, x j ∈ Set.Icc (0 : ℝ) 1 := fun j => freq_mem hN (k j)
  set h : ℝ := 1 / (N : ℝ)
  have hh_pos : 0 < h := by dsimp [h]; positivity
  have hh_le : |h| ≤ 1 := by
    rw [abs_of_pos hh_pos]
    exact (div_le_one hNp).2 hN1
  have hneg_le : |-h| ≤ 1 := by rwa [abs_neg]
  rw [selChain_action]
  unfold selDiffGen
  rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib, sum_div]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [selRise_weighted_diff hN q s k i (fun y => MvPolynomial.eval y f),
    selFall_weighted_diff q s k i (fun y => MvPolynomial.eval y f)]
  set f1 := MvPolynomial.eval x (MvPolynomial.pderiv i f)
  set f2 := MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.pderiv i f))
  set Rp := MvPolynomial.eval (Function.update x i (x i + h)) f -
    MvPolynomial.eval x f - h * f1 - (h ^ 2 / 2) * f2
  set Rm := MvPolynomial.eval (Function.update x i (x i + (-h))) f -
    MvPolynomial.eval x f - (-h) * f1 - ((-h) ^ 2 / 2) * f2
  have hsub : x i - h = x i + (-h) := by ring
  have hDecomp :
      selRiseRate q s k i * (MvPolynomial.eval (Function.update x i (x i + h)) f -
          MvPolynomial.eval x f) +
        selFallRate q s k i * (MvPolynomial.eval (Function.update x i (x i - h)) f -
          MvPolynomial.eval x f) -
        (((∑ j, q i j * (x j - x i)) + s i * x i * (1 - x i)) * f1 +
          1 / 2 * (x i * (1 - x i) * f2)) =
      (h * (selRiseRate q s k i - selFallRate q s k i) -
          (drift q k i + s i * freq (k i) * (1 - freq (k i)))) * f1 +
      ((h ^ 2 / 2) * (selRiseRate q s k i + selFallRate q s k i) -
          (1 / 2) * (freq (k i) * (1 - freq (k i)))) * f2 +
      (selRiseRate q s k i * Rp + selFallRate q s k i * Rm) := by
    rw [hsub]
    dsimp [Rp, Rm, drift, x]
    ring
  rw [hDecomp]
  have hRp : |Rp| ≤ M i * h ^ 3 := by
    simpa [abs_of_pos hh_pos] using hM_le i x hx h hh_le
  have hRm : |Rm| ≤ M i * h ^ 3 := by
    have h1 := hM_le i x hx (-h) hneg_le
    rw [abs_neg, abs_of_pos hh_pos] at h1
    exact h1
  have hT1 : |(h * (selRiseRate q s k i - selFallRate q s k i) -
      (drift q k i + s i * freq (k i) * (1 - freq (k i)))) * f1| ≤
      Real.exp |s i| * ((s i) ^ 2 + 2 * |s i| * rowRate q i) * B1 i / (N : ℝ) := by
    rw [abs_mul]
    calc
      _ ≤ (Real.exp |s i| * ((s i) ^ 2 + 2 * |s i| * rowRate q i) / (N : ℝ)) * B1 i :=
        mul_le_mul (selCoeff_first_error hN q hq s k i) (hB1_le i x hx)
          (abs_nonneg _) (by
            have hrow : 0 ≤ rowRate q i := sum_nonneg fun j _ => hq i j
            positivity)
      _ = _ := by ring
  have hT2 : |((h ^ 2 / 2) * (selRiseRate q s k i + selFallRate q s k i) -
      (1 / 2) * (freq (k i) * (1 - freq (k i)))) * f2| ≤
      Real.exp |s i| * (|s i| / 2 + rowRate q i) * B2 i / (N : ℝ) := by
    rw [abs_mul]
    calc
      _ ≤ (Real.exp |s i| * (|s i| / 2 + rowRate q i) / (N : ℝ)) * B2 i :=
        mul_le_mul (selCoeff_second_error hN q hq s k i) (hB2_le i x hx)
          (abs_nonneg _) (by
            have hrow : 0 ≤ rowRate q i := sum_nonneg fun j _ => hq i j
            positivity)
      _ = _ := by ring
  have hT3 : |selRiseRate q s k i * Rp + selFallRate q s k i * Rm| ≤
      Real.exp |s i| * (1 + 2 * rowRate q i) * M i / (N : ℝ) := by
    have hsr := selRiseRate_nonneg hN q hq s k i
    have hsf := selFallRate_nonneg hN q hq s k i
    calc
      |selRiseRate q s k i * Rp + selFallRate q s k i * Rm|
        ≤ |selRiseRate q s k i * Rp| + |selFallRate q s k i * Rm| := abs_add_le _ _
      _ = selRiseRate q s k i * |Rp| + selFallRate q s k i * |Rm| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hsr, abs_of_nonneg hsf]
      _ ≤ selRiseRate q s k i * (M i * h ^ 3) + selFallRate q s k i * (M i * h ^ 3) :=
          add_le_add (mul_le_mul_of_nonneg_left hRp hsr) (mul_le_mul_of_nonneg_left hRm hsf)
      _ = (selRiseRate q s k i + selFallRate q s k i) * (M i * h ^ 3) := by ring
      _ ≤ (Real.exp |s i| * (1 + 2 * rowRate q i) * (N : ℝ) ^ 2) * (M i * h ^ 3) :=
          mul_le_mul_of_nonneg_right (selTotalRate_le hN q hq s k i)
            (mul_nonneg (hM_nn i) (by positivity))
      _ = Real.exp |s i| * (1 + 2 * rowRate q i) * M i / (N : ℝ) := by
          dsimp [h]
          field_simp [hNp.ne']
  calc
    _ ≤ |(h * (selRiseRate q s k i - selFallRate q s k i) -
            (drift q k i + s i * freq (k i) * (1 - freq (k i)))) * f1 +
          ((h ^ 2 / 2) * (selRiseRate q s k i + selFallRate q s k i) -
            (1 / 2) * (freq (k i) * (1 - freq (k i)))) * f2| +
        |selRiseRate q s k i * Rp + selFallRate q s k i * Rm| := abs_add_le _ _
    _ ≤ |(h * (selRiseRate q s k i - selFallRate q s k i) -
            (drift q k i + s i * freq (k i) * (1 - freq (k i)))) * f1| +
        |((h ^ 2 / 2) * (selRiseRate q s k i + selFallRate q s k i) -
            (1 / 2) * (freq (k i) * (1 - freq (k i)))) * f2| +
        |selRiseRate q s k i * Rp + selFallRate q s k i * Rm| := by
        linarith [abs_add_le
          ((h * (selRiseRate q s k i - selFallRate q s k i) -
            (drift q k i + s i * freq (k i) * (1 - freq (k i)))) * f1)
          (((h ^ 2 / 2) * (selRiseRate q s k i + selFallRate q s k i) -
            (1 / 2) * (freq (k i) * (1 - freq (k i)))) * f2)]
    _ ≤ _ := by
        dsimp [Ci]
        rw [add_div, add_div]
        linarith

/-- Source: ethier_kurtz1986, ch. 4, sec. 2, pp. 161–169. -/
theorem selChain_generatorLimit (q : S → S → ℝ) (hq : ∀ i j, 0 ≤ q i j)
    (s : S → ℝ) (f : MvPolynomial S ℝ) :
    Tendsto (fun N : ℕ => ⨆ k : Grid S (N + 1),
        |action (selChain (Nat.succ_pos N) q hq s)
            (fun z => MvPolynomial.eval (fun i => freq (z i)) f) k -
          selDiffGen q s f (fun i => freq (k i))|)
      atTop (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ := selChain_generatorError_le q hq s f
  have hlim : Tendsto (fun N : ℕ => C / ((N + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have hnat : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
    exact tendsto_const_nhds.div_atTop hnat
  refine squeeze_zero (fun N => ?_) (fun N => ?_) hlim
  · exact le_ciSup_of_le (Finite.bddAbove_range _) (fun _ => 0) (abs_nonneg _)
  · exact ciSup_le fun k => hbound (Nat.succ_pos N) k

private theorem rateChain_dynkin_formula {A : Type*} [Fintype A] [DecidableEq A]
    (R : RateChain A) (t : ℝ) (k : A) (F : A → ℝ) :
    ∫ u in (0 : ℝ)..t, expect R u k (action R F) = expect R t k F - F k := by
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun r => expect R r k F) (expect R u k (action R F)) u :=
    fun u _ => hasDerivAt_expect R u k F
  have hcont : Continuous (fun u => expect R u k (action R F)) :=
    continuous_finsetSum _ fun y _ =>
      (continuous_iff_continuousAt.mpr fun r =>
        (R.hasDerivAt_semigroup r k y).continuousAt).mul continuous_const
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 t),
    expect_zero]

/-- Source: ethier_kurtz1986, ch. 4, secs. 2–3, pp. 161–179. -/
theorem selChain_martingale_problem_error_le (q : S → S → ℝ) (hq : ∀ i j, 0 ≤ q i j)
    (s : S → ℝ) (f : MvPolynomial S ℝ) :
    ∃ C ≥ 0, ∀ {N : ℕ} (hN : 0 < N) (t : ℝ), 0 ≤ t → ∀ k : Grid S N,
      |expect (selChain hN q hq s) t k (fun z => MvPolynomial.eval (fun i => freq (z i)) f) -
        MvPolynomial.eval (fun i => freq (k i)) f -
        ∫ u in (0 : ℝ)..t, expect (selChain hN q hq s) u k
          (fun z => selDiffGen q s f (fun i => freq (z i)))| ≤ C * t / (N : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := selChain_generatorError_le q hq s f
  refine ⟨C, hC, fun {N} hN t ht k => ?_⟩
  let R := selChain hN q hq s
  let F : Grid S N → ℝ := fun z => MvPolynomial.eval (fun i => freq (z i)) f
  let G : Grid S N → ℝ := fun z => selDiffGen q s f (fun i => freq (z i))
  have hDyn := rateChain_dynkin_formula R t k F
  have hcont (H : Grid S N → ℝ) : Continuous (fun u => expect R u k H) :=
    continuous_finsetSum _ fun y _ =>
      (continuous_iff_continuousAt.mpr fun r =>
        (R.hasDerivAt_semigroup r k y).continuousAt).mul continuous_const
  rw [← hDyn, ← intervalIntegral.integral_sub ((hcont _).intervalIntegrable 0 t)
    ((hcont _).intervalIntegrable 0 t)]
  have hsub (u : ℝ) (hu : u ∈ Set.uIoc (0 : ℝ) t) :
      ‖expect R u k (action R F) - expect R u k G‖ ≤ C / (N : ℝ) := by
    rw [Set.uIoc_of_le ht] at hu
    rw [Real.norm_eq_abs]
    unfold Rhone.Probability.StructuredMoranIncrementBound.expect
    rw [← sum_sub_distrib]
    have hrewrite :
        ∑ y, (R.semigroup u k y * action R F y - R.semigroup u k y * G y) =
          ∑ y, R.semigroup u k y * (action R F y - G y) := by
      apply sum_congr rfl; intro y _; ring
    rw [hrewrite]
    calc
      |∑ y, R.semigroup u k y * (action R F y - G y)|
        ≤ ∑ y, |R.semigroup u k y * (action R F y - G y)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ y, R.semigroup u k y * (C / (N : ℝ)) := by
          apply sum_le_sum; intro y _
          have hnn := R.semigroup_nonneg hu.1.le k y
          rw [abs_mul, abs_of_nonneg hnn]
          exact mul_le_mul_of_nonneg_left (hbound hN y) hnn
      _ = C / (N : ℝ) := by rw [← sum_mul, R.semigroup_row_sum, one_mul]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hsub
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht] at hnorm
  exact hnorm.trans_eq (by ring)

/-- Source: ethier_kurtz1986, ch. 4, secs. 2–3, pp. 161–179. -/
theorem selChain_martingale_problem_tendsto (q : S → S → ℝ) (hq : ∀ i j, 0 ≤ q i j)
    (s : S → ℝ) (f : MvPolynomial S ℝ) (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun N : ℕ => ⨆ k : Grid S (N + 1),
        |expect (selChain (Nat.succ_pos N) q hq s) t k
            (fun z => MvPolynomial.eval (fun i => freq (z i)) f) -
          MvPolynomial.eval (fun i => freq (k i)) f -
          ∫ u in (0 : ℝ)..t, expect (selChain (Nat.succ_pos N) q hq s) u k
            (fun z => selDiffGen q s f (fun i => freq (z i)))|)
      atTop (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ := selChain_martingale_problem_error_le q hq s f
  have hlim : Tendsto (fun N : ℕ => C * t / ((N + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have hnat : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
    exact tendsto_const_nhds.div_atTop hnat
  refine squeeze_zero (fun N => ?_) (fun N => ?_) hlim
  · exact le_ciSup_of_le (Finite.bddAbove_range _) (fun _ => 0) (abs_nonneg _)
  · exact ciSup_le fun k => hbound (Nat.succ_pos N) t ht k

/-- Source: nagylaki1992, ch. 6, pp. 131–146. -/
theorem selDiffGen_nondegenerate :
    let q := twoSiteRates 1 1
    let s : Fin 2 → ℝ := ![1, -1]
    let f : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0
    let x : Fin 2 → ℝ := ![1 / 2, 0]
    (∀ i j, 0 ≤ q i j) ∧ q 0 1 = 1 ∧ q 1 0 = 1 ∧ s 0 = 1 ∧ s 1 = -1 ∧
      selDiffGen q s f x ≠ selDiffGen (fun _ _ => 0) s f x ∧
      selDiffGen q s f x ≠ selDiffGen q (fun _ => 0) f x := by
  refine ⟨twoSiteRates_nonneg zero_le_one zero_le_one, by simp [twoSiteRates],
    by simp [twoSiteRates], by simp, by simp, ?_, ?_⟩
  · have h1 : selDiffGen (twoSiteRates 1 1) ![1, -1] (MvPolynomial.X 0) ![1 / 2, 0] = -1 / 4 := by
      simp [selDiffGen, twoSiteRates, Fin.sum_univ_two]
      norm_num
    have h2 : selDiffGen (fun _ _ => 0) ![1, -1] (MvPolynomial.X 0) ![1 / 2, 0] = 1 / 4 := by
      simp [selDiffGen, Fin.sum_univ_two]
      norm_num
    rw [h1, h2]
    norm_num
  · have h1 : selDiffGen (twoSiteRates 1 1) ![1, -1] (MvPolynomial.X 0) ![1 / 2, 0] = -1 / 4 := by
      simp [selDiffGen, twoSiteRates, Fin.sum_univ_two]
      norm_num
    have h2 : selDiffGen (twoSiteRates 1 1) (fun _ => 0) (MvPolynomial.X 0) ![1 / 2, 0] =
        -1 / 2 := by
      simp [selDiffGen, twoSiteRates, Fin.sum_univ_two]
      norm_num
    rw [h1, h2]
    norm_num

/-- Source: ethier_kurtz1986, ch. 4, sec. 2, pp. 161–169. -/
def selRateDiff {N : ℕ} (hN : 0 < N) (q : S → S → ℝ) (hq : ∀ i j, 0 ≤ q i j)
    (s : S → ℝ) (k : Grid S N) : ℝ :=
  (selChain hN q hq s).rate k - (chain hN q hq).rate k

omit [DecidableEq S] in
/-- Source: ethier_kurtz1986, ch. 4, sec. 2, pp. 161–169; nagylaki1992, ch. 6, pp. 131–146. -/
def girsanovDrift (q : S → S → ℝ) (s : S → ℝ) (x : Cube S) : ℝ :=
  ∑ i, (s i * (∑ j, q i j * ((x j : ℝ) - (x i : ℝ))) +
    (s i) ^ 2 / 2 * (x i : ℝ) * (1 - (x i : ℝ)))

/-- Source: ethier_kurtz1986, ch. 4, sec. 2, pp. 161–169. -/
theorem selRateDiff_error_le (q : S → S → ℝ) (hq : ∀ i j, 0 ≤ q i j) (s : S → ℝ) :
    ∃ C ≥ 0, ∀ {N : ℕ} (hN : 0 < N) (k : Grid S N),
      |selRateDiff hN q hq s k - girsanovDrift q s (gridCube hN k)| ≤ C / (N : ℝ) := by
  let Ci (i : S) : ℝ :=
    Real.exp |s i| * (|s i| ^ 3 + 2 * (s i) ^ 2 * rowRate q i)
  have hCi_nn (i : S) : 0 ≤ Ci i := by
    have hrow : 0 ≤ rowRate q i := sum_nonneg fun j _ => hq i j
    dsimp [Ci]
    positivity
  refine ⟨∑ i, Ci i, sum_nonneg fun i _ => hCi_nn i, fun {N} hN k => ?_⟩
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  unfold selRateDiff girsanovDrift
  rw [selChain_rate_eq hN q hq s k, chain_rate_eq hN q hq k,
    ← sum_sub_distrib, ← sum_sub_distrib, sum_div]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  set u := s i / (N : ℝ)
  set v := freq (k i) * (1 - freq (k i))
  set Mp := ∑ j, q i j * (1 - freq (k i)) * freq (k j)
  set Mm := ∑ j, q i j * freq (k i) * (1 - freq (k j))
  have hMdiff : Mp - Mm = ∑ j, q i j * (freq (k j) - freq (k i)) := by
    simp only [Mp, Mm, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    ring
  have hcube (j : S) : (gridCube hN k j : ℝ) = freq (k j) := rfl
  simp only [hcube]
  have hId :
      (selRiseRate q s k i + selFallRate q s k i - (riseRate q k i + fallRate q k i)) -
        (s i * ∑ j, q i j * (freq (k j) - freq (k i)) +
          s i ^ 2 / 2 * freq (k i) * (1 - freq (k i))) =
      ((N : ℝ) ^ 2 / 2) *
          ((Real.exp u - 1 - u - u ^ 2 / 2) + (Real.exp (-u) - 1 - (-u) - (-u) ^ 2 / 2)) * v +
        (N : ℝ) * (Real.exp u - 1 - u) * Mp + (N : ℝ) * (Real.exp (-u) - 1 - (-u)) * Mm := by
    rw [← hMdiff]
    unfold selRiseRate selFallRate riseRate fallRate
    have hr1 : ∑ j, (N : ℝ) * q i j * (1 - freq (k i)) * freq (k j) = (N : ℝ) * Mp := by
      simp only [Mp, mul_sum, mul_assoc]
    have hr2 : ∑ j, (N : ℝ) * q i j * freq (k i) * (1 - freq (k j)) = (N : ℝ) * Mm := by
      simp only [Mm, mul_sum, mul_assoc]
    rw [hr1, hr2]
    have hneg : -s i / (N : ℝ) = -u := by simp [u, neg_div]
    rw [hneg]
    dsimp [u, v]
    field_simp [hNp.ne']
    ring
  rw [hId]
  have hu : |u| = |s i| / (N : ℝ) := by rw [abs_div, abs_of_pos hNp]
  have hu_le : |u| ≤ |s i| := by
    rw [hu]
    exact div_le_self (abs_nonneg _) hN1
  have hv_nn : 0 ≤ v := mul_nonneg (freq_mem hN (k i)).1 (sub_nonneg.mpr (freq_mem hN (k i)).2)
  have hv_le : v ≤ 1 := by
    have hf := freq_mem hN (k i)
    nlinarith [hf.1, hf.2]
  have hMp := riseMig_bound hN q hq k i
  have hMm := fallMig_bound hN q hq k i
  have heq3p : |Real.exp u - 1 - u - u ^ 2 / 2| ≤ Real.exp |s i| * |s i| ^ 3 / (N : ℝ) ^ 3 := by
    calc
      |Real.exp u - 1 - u - u ^ 2 / 2| ≤ Real.exp |u| * |u| ^ 3 := abs_exp_sub_quad_le u
      _ ≤ Real.exp |s i| * (|s i| / (N : ℝ)) ^ 3 := by
          rw [← hu]
          exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hu_le) (by positivity)
      _ = Real.exp |s i| * |s i| ^ 3 / (N : ℝ) ^ 3 := by rw [div_pow]; ring
  have heq3m : |Real.exp (-u) - 1 - (-u) - (-u) ^ 2 / 2| ≤
      Real.exp |s i| * |s i| ^ 3 / (N : ℝ) ^ 3 := by
    have h := abs_exp_sub_quad_le (-u)
    rw [abs_neg] at h
    calc
      |Real.exp (-u) - 1 - (-u) - (-u) ^ 2 / 2| ≤ Real.exp |u| * |u| ^ 3 := h
      _ ≤ Real.exp |s i| * (|s i| / (N : ℝ)) ^ 3 := by
          rw [← hu]
          exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hu_le) (by positivity)
      _ = Real.exp |s i| * |s i| ^ 3 / (N : ℝ) ^ 3 := by rw [div_pow]; ring
  have heq2p : |Real.exp u - 1 - u| ≤ Real.exp |s i| * (s i) ^ 2 / (N : ℝ) ^ 2 := by
    calc
      |Real.exp u - 1 - u| ≤ Real.exp |u| * |u| ^ 2 := abs_exp_sub_one_sub_le u
      _ ≤ Real.exp |s i| * (|s i| / (N : ℝ)) ^ 2 := by
          rw [← hu]
          exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hu_le) (sq_nonneg _)
      _ = Real.exp |s i| * (s i) ^ 2 / (N : ℝ) ^ 2 := by rw [div_pow, sq_abs]; ring
  have heq2m : |Real.exp (-u) - 1 - (-u)| ≤ Real.exp |s i| * (s i) ^ 2 / (N : ℝ) ^ 2 := by
    have h := abs_exp_sub_one_sub_le (-u)
    rw [abs_neg] at h
    calc
      |Real.exp (-u) - 1 - (-u)| ≤ Real.exp |u| * |u| ^ 2 := h
      _ ≤ Real.exp |s i| * (|s i| / (N : ℝ)) ^ 2 := by
          rw [← hu]
          exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hu_le) (sq_nonneg _)
      _ = Real.exp |s i| * (s i) ^ 2 / (N : ℝ) ^ 2 := by rw [div_pow, sq_abs]; ring
  have ht1 : |((N : ℝ) ^ 2 / 2) * ((Real.exp u - 1 - u - u ^ 2 / 2) +
      (Real.exp (-u) - 1 - (-u) - (-u) ^ 2 / 2)) * v| ≤
      Real.exp |s i| * |s i| ^ 3 / (N : ℝ) := by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (N : ℝ) ^ 2 / 2),
      abs_of_nonneg hv_nn]
    calc
      (N : ℝ) ^ 2 / 2 * |(Real.exp u - 1 - u - u ^ 2 / 2) +
          (Real.exp (-u) - 1 - (-u) - (-u) ^ 2 / 2)| * v
        ≤ (N : ℝ) ^ 2 / 2 * (|Real.exp u - 1 - u - u ^ 2 / 2| +
            |Real.exp (-u) - 1 - (-u) - (-u) ^ 2 / 2|) * 1 := by
          apply mul_le_mul _ hv_le hv_nn (by positivity)
          exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)
      _ ≤ (N : ℝ) ^ 2 / 2 * (Real.exp |s i| * |s i| ^ 3 / (N : ℝ) ^ 3 +
            Real.exp |s i| * |s i| ^ 3 / (N : ℝ) ^ 3) * 1 := by gcongr
      _ = Real.exp |s i| * |s i| ^ 3 / (N : ℝ) := by field_simp [hNp.ne']; ring
  have ht2 : |(N : ℝ) * (Real.exp u - 1 - u) * Mp| ≤
      Real.exp |s i| * (s i) ^ 2 * rowRate q i / (N : ℝ) := by
    rw [abs_mul, abs_mul, abs_of_pos hNp, abs_of_nonneg hMp.1]
    calc
      (N : ℝ) * |Real.exp u - 1 - u| * Mp
        ≤ (N : ℝ) * (Real.exp |s i| * (s i) ^ 2 / (N : ℝ) ^ 2) * rowRate q i := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left heq2p hNp.le) hMp.2 hMp.1 (by positivity)
      _ = Real.exp |s i| * (s i) ^ 2 * rowRate q i / (N : ℝ) := by field_simp [hNp.ne']
  have ht3 : |(N : ℝ) * (Real.exp (-u) - 1 - (-u)) * Mm| ≤
      Real.exp |s i| * (s i) ^ 2 * rowRate q i / (N : ℝ) := by
    rw [abs_mul, abs_mul, abs_of_pos hNp, abs_of_nonneg hMm.1]
    calc
      (N : ℝ) * |Real.exp (-u) - 1 - (-u)| * Mm
        ≤ (N : ℝ) * (Real.exp |s i| * (s i) ^ 2 / (N : ℝ) ^ 2) * rowRate q i := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left heq2m hNp.le) hMm.2 hMm.1 (by positivity)
      _ = Real.exp |s i| * (s i) ^ 2 * rowRate q i / (N : ℝ) := by field_simp [hNp.ne']
  calc
    _ ≤ |((N : ℝ) ^ 2 / 2) * ((Real.exp u - 1 - u - u ^ 2 / 2) +
            (Real.exp (-u) - 1 - (-u) - (-u) ^ 2 / 2)) * v +
          (N : ℝ) * (Real.exp u - 1 - u) * Mp| +
        |(N : ℝ) * (Real.exp (-u) - 1 - (-u)) * Mm| := abs_add_le _ _
    _ ≤ |((N : ℝ) ^ 2 / 2) * ((Real.exp u - 1 - u - u ^ 2 / 2) +
            (Real.exp (-u) - 1 - (-u) - (-u) ^ 2 / 2)) * v| +
        |(N : ℝ) * (Real.exp u - 1 - u) * Mp| +
        |(N : ℝ) * (Real.exp (-u) - 1 - (-u)) * Mm| := by
        linarith [abs_add_le
          (((N : ℝ) ^ 2 / 2) * ((Real.exp u - 1 - u - u ^ 2 / 2) +
            (Real.exp (-u) - 1 - (-u) - (-u) ^ 2 / 2)) * v)
          ((N : ℝ) * (Real.exp u - 1 - u) * Mp)]
    _ ≤ Real.exp |s i| * |s i| ^ 3 / (N : ℝ) +
          Real.exp |s i| * (s i) ^ 2 * rowRate q i / (N : ℝ) +
          Real.exp |s i| * (s i) ^ 2 * rowRate q i / (N : ℝ) := by linarith
    _ = Ci i / (N : ℝ) := by dsimp [Ci]; ring

section Girsanov

variable {A : Type*}

private def jumpCountSet [Fintype A] (R : RateChain A) (T : ℝ) (m : ℕ) :
    Set ((ℕ → A) × (ℕ → ℝ)) :=
  {p | (∀ j, 0 < p.2 j) ∧ R.holdArrival p m ≤ (T : WithTop ℝ) ∧
    (T : WithTop ℝ) < R.holdArrival p (m + 1)}

private def jumpCountFinSet [Fintype A] (R : RateChain A) (T : ℝ) (m : ℕ) :
    Set ((ℕ → A) × (ℕ → ℝ)) :=
  {p | (∀ j : Fin (m + 1), 0 < p.2 j.val) ∧ R.holdArrival p m ≤ (T : WithTop ℝ) ∧
    (T : WithTop ℝ) < R.holdArrival p (m + 1)}

private theorem measurableSet_jumpCountSet [Fintype A] [MeasurableSpace A]
    [DiscreteMeasurableSpace A] (R : RateChain A) (T : ℝ) (m : ℕ) :
    MeasurableSet (jumpCountSet R T m) := by
  have hpos : MeasurableSet {p : (ℕ → A) × (ℕ → ℝ) | ∀ j, 0 < p.2 j} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j =>
      measurableSet_lt measurable_const ((measurable_pi_apply j).comp measurable_snd)
  exact hpos.inter ((measurableSet_le (R.measurable_holdArrival m) measurable_const).inter
    (measurableSet_lt measurable_const (R.measurable_holdArrival (m + 1))))

private theorem pairwiseDisjoint_jumpCountSet [Fintype A] (R : RateChain A) (T : ℝ) :
    Pairwise (Function.onFun Disjoint (jumpCountSet R T)) := by
  intro m₁ m₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro p hp1 hp2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmono := R.monotone_holdArrival p hp1.1 (Nat.succ_le_of_lt hlt)
    exact (not_lt_of_ge (hmono.trans hp2.2.1)) hp1.2.2
  · have hmono := R.monotone_holdArrival p hp2.1 (Nat.succ_le_of_lt hgt)
    exact (not_lt_of_ge (hmono.trans hp1.2.1)) hp2.2.2

private theorem ae_mem_iUnion_jumpCountSet [Fintype A] [DecidableEq A] [MeasurableSpace A]
    [DiscreteMeasurableSpace A] (R : RateChain A) (k : A) {T : ℝ} (hT : 0 < T) :
    ∀ᵐ p ∂R.jumpHoldLaw k, p ∈ ⋃ m : ℕ, jumpCountSet R T m := by
  have hpos : ∀ᵐ p ∂R.jumpHoldLaw k, ∀ j, 0 < p.2 j := by
    unfold RateChain.jumpHoldLaw
    exact Measure.quasiMeasurePreserving_snd.ae ae_clockLaw_pos
  filter_upwards [hpos, R.ae_jumpHoldLaw_exists_past_horizon k T] with p hp hex
  refine Set.mem_iUnion.mpr ⟨R.horizonJumpCap T p, hp, ?_, R.horizonJumpCap_past T p hex⟩
  classical
  cases hm : R.horizonJumpCap T p with
  | zero =>
    change clockArrival _ 0 ≤ (T : WithTop ℝ)
    simpa [clockArrival] using WithTop.coe_le_coe.mpr hT.le
  | succ j =>
    have hmin := Nat.find_min (R.exists_horizonCap_guard T p)
      (show j < R.horizonJumpCap T p by rw [hm]; exact Nat.lt_succ_self j)
    exact le_of_not_gt fun hgt => hmin (Or.inl hgt)

private theorem rate_pos_of_holdArrival_le [Fintype A] {R : RateChain A} {T : ℝ} {m : ℕ}
    {p : (ℕ → A) × (ℕ → ℝ)} (_hpos : ∀ j : Fin (m + 1), 0 < p.2 j.val)
    (hle : R.holdArrival p m ≤ (T : WithTop ℝ)) {j : ℕ} (hj : j < m) :
    0 < R.rate (p.1 j) := by
  have hnn := R.rate_nonneg (p.1 j)
  apply lt_of_le_of_ne hnn
  intro hzero
  have htop1 : R.holdArrival p (j + 1) = ⊤ := by
    simp [RateChain.holdArrival, clockArrival, exponentialHold, hzero.symm]
  have htopm : R.holdArrival p m = ⊤ := by
    have hstep (r : ℕ) (hr : j + 1 ≤ r) : R.holdArrival p r = ⊤ := by
      induction r, hr using Nat.le_induction with
      | base => exact htop1
      | succ r _ ih => rw [RateChain.holdArrival, clockArrival, ← RateChain.holdArrival, ih,
          WithTop.top_add]
    exact hstep m hj
  have : (⊤ : WithTop ℝ) ≤ (T : WithTop ℝ) := htopm ▸ hle
  exact (WithTop.coe_lt_top T).not_ge this

private theorem holdArrival_eq_coe_sum [Fintype A] {R : RateChain A} {m : ℕ}
    {p : (ℕ → A) × (ℕ → ℝ)}
    (hr : ∀ j < m, R.rate (p.1 j) ≠ 0) {k : ℕ} (hk : k ≤ m) :
    R.holdArrival p k = ((∑ i ∈ range k, p.2 i / R.rate (p.1 i) : ℝ) : WithTop ℝ) := by
  induction k with
  | zero => simp [RateChain.holdArrival, clockArrival]
  | succ k ih =>
    have hlt : k < m := hk
    rw [RateChain.holdArrival, clockArrival, ← RateChain.holdArrival, ih (Nat.le_of_lt hlt),
      exponentialHold, ite_eq_right (hr k hlt), ← WithTop.coe_add, Finset.sum_range_succ]

private theorem horizonJumpCap_eq_of_mem [Fintype A] {R : RateChain A} {T : ℝ} {m : ℕ}
    {p : (ℕ → A) × (ℕ → ℝ)} (hp : p ∈ jumpCountSet R T m) :
    R.horizonJumpCap T p = m := by
  classical
  unfold RateChain.horizonJumpCap
  rw [Nat.find_eq_iff]
  refine ⟨Or.inl hp.2.2, fun j hj => ?_⟩
  push Not
  refine ⟨?_, fun _ => ⟨m, hp.2.2⟩⟩
  have hmono := R.monotone_holdArrival p hp.1 (Nat.succ_le_of_lt hj)
  exact hmono.trans hp.2.1

private def stepArrivals {m : ℕ} (h : Fin m → ℝ) : Fin m → WithTop ℝ :=
  fun i => ((∑ j ∈ range (i.val + 1), if hj : j < m then h ⟨j, hj⟩ else 0 : ℝ) : WithTop ℝ)

private def stepPath {m : ℕ} {E : Type*} [TopologicalSpace E] {T : ℝ} (hT : 0 < T)
    (label : A → E) (x : Fin (m + 1) → A) (h : Fin m → ℝ) : D T E :=
  finiteArrivalPath hT (stepArrivals h) (fun i => label (x i))

private def occTime {m : ℕ} (x : Fin (m + 1) → A) (h : Fin m → ℝ) (T : ℝ) (f : A → ℝ) : ℝ :=
  (∑ j : Fin m, f (x j.castSucc) * h j) + f (x (Fin.last m)) * (T - ∑ j : Fin m, h j)

private def Simplex (m : ℕ) (T : ℝ) : Set (Fin m → ℝ) :=
  {h | (∀ j, 0 < h j) ∧ ∑ j, h j ≤ T}

private theorem measurableSet_simplex (m : ℕ) (T : ℝ) : MeasurableSet (Simplex m T) := by
  have h1 : MeasurableSet {h : Fin m → ℝ | ∀ j, 0 < h j} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_lt measurable_const (measurable_pi_apply j)
  have h2 : MeasurableSet {h : Fin m → ℝ | ∑ j, h j ≤ T} :=
    measurableSet_le (Finset.measurable_sum _ fun j _ => measurable_pi_apply j) measurable_const
  exact h1.inter h2

private theorem measurable_stepPath {m : ℕ} {E : Type*} [MetricSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {T : ℝ} [MeasurableSpace (D T E)] [BorelSpace (D T E)] (hT : 0 < T)
    (label : A → E) (x : Fin (m + 1) → A) :
    Measurable (fun h : Fin m → ℝ => stepPath hT label x h) := by
  have hArr : Measurable (stepArrivals (m := m)) := by
    apply Measurable.of_eval
    intro i
    apply WithTop.measurable_coe.comp
    exact Finset.measurable_sum _ fun j _ => by
      by_cases hj : j < m
      · simp only [hj, ↓reduceDIte]
        exact measurable_pi_apply (⟨j, hj⟩ : Fin m)
      · simp only [hj, ↓reduceDIte]
        exact measurable_const
  exact (measurable_finiteArrivalPath hT).comp (hArr.prodMk measurable_const)

private theorem uncappedJumpHoldPath_eq_stepPath [Fintype A] {E : Type*} [TopologicalSpace E]
    {R : RateChain A} {T : ℝ} (hT : 0 < T) (label : A → E) {m : ℕ}
    {p : (ℕ → A) × (ℕ → ℝ)} (hp : p ∈ jumpCountSet R T m) :
    R.uncappedJumpHoldPath hT label p =
      stepPath hT label (fun i : Fin (m + 1) => p.1 i.val)
        (fun j : Fin m => p.2 j.val / R.rate (p.1 j.val)) := by
  have hcap := horizonJumpCap_eq_of_mem hp
  have hr : ∀ j < m, R.rate (p.1 j) ≠ 0 := fun j hj =>
    (rate_pos_of_holdArrival_le (fun i => hp.1 i.val) hp.2.1 hj).ne'
  unfold RateChain.uncappedJumpHoldPath
  rw [hcap]
  unfold RateChain.finiteJumpHoldPath stepPath
  congr 1
  funext i
  change R.holdArrival p (i.val + 1) = _
  rw [holdArrival_eq_coe_sum hr i.isLt]
  unfold stepArrivals
  congr 1
  apply sum_congr rfl
  intro j hj
  have hjm : j < m := lt_of_lt_of_le (Finset.mem_range.mp hj) i.isLt
  simp [hjm]

private theorem intervalIntegral_const_of_eq_Ioo {a b c : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ∀ u ∈ Set.Ioo a b, f u = c) :
    IntervalIntegrable f volume a b ∧ ∫ u in a..b, f u = c * (b - a) := by
  have hae : ∀ᵐ u ∂volume, u ∈ Set.Ioc a b → f u = c := by
    filter_upwards [Measure.ae_ne volume b] with u hub hu
    exact hf u ⟨hu.1, lt_of_le_of_ne hu.2 hub⟩
  have hae_uIoc : f =ᵐ[volume.restrict (Set.uIoc a b)] fun _ => c := by
    rw [Set.uIoc_of_le hab, Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    exact hae
  have hint : IntervalIntegrable f volume a b :=
    (intervalIntegrable_const (c := c) (a := a) (b := b) (μ := volume)).congr_ae hae_uIoc.symm
  refine ⟨hint, ?_⟩
  rw [intervalIntegral.integral_of_le hab, setIntegral_congr_ae measurableSet_Ioc hae,
    setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hab, mul_comm]

private theorem integral_globalPath_eq_occTime [Fintype A] [TopologicalSpace A]
    [DiscreteTopology A] {R : RateChain A} {T : ℝ} (hT : 0 < T)
    {m : ℕ} {p : (ℕ → A) × (ℕ → ℝ)} (hp : p ∈ jumpCountSet R T m)
    (hglob : ∀ (t : ℝ≥0) (ht : (t : ℝ) ≤ T),
      R.globalPath t p = R.uncappedJumpHoldPath hT id p (RateChain.timeIn T t ht))
    (hobs : ∀ t : Set.Icc (0 : ℝ) T, ∃ a : A, R.holdObservation p (t : ℝ) a ∧
      ∀ b : A, R.holdObservation p (t : ℝ) b → R.uncappedJumpHoldPath hT id p t = b)
    (g : A → ℝ) :
    ∫ u in (0 : ℝ)..T, g (R.globalPath u.toNNReal p) =
      occTime (fun i : Fin (m + 1) => p.1 i.val)
        (fun j : Fin m => p.2 j.val / R.rate (p.1 j.val)) T g := by
  have hr : ∀ j < m, R.rate (p.1 j) ≠ 0 := fun j hj =>
    (rate_pos_of_holdArrival_le (fun i => hp.1 i.val) hp.2.1 hj).ne'
  have hrpos : ∀ j < m, 0 < R.rate (p.1 j) := fun j hj =>
    rate_pos_of_holdArrival_le (fun i => hp.1 i.val) hp.2.1 hj
  let h : Fin m → ℝ := fun j => p.2 j.val / R.rate (p.1 j.val)
  have hh_pos (j : Fin m) : 0 < h j := div_pos (hp.1 j.val) (hrpos j.val j.isLt)
  let t : ℕ → ℝ := fun r => ∑ i ∈ range r, p.2 i / R.rate (p.1 i)
  have ht_arr (r : ℕ) (hr' : r ≤ m) : R.holdArrival p r = (t r : WithTop ℝ) :=
    holdArrival_eq_coe_sum hr hr'
  have ht_nonneg (r : ℕ) (hr' : r ≤ m) : 0 ≤ t r :=
    sum_nonneg fun i hi => div_nonneg (hp.1 i).le (R.rate_nonneg _)
  have ht_le_T (r : ℕ) (hr' : r ≤ m) : t r ≤ T := by
    have h1 := R.monotone_holdArrival p hp.1 hr'
    rw [ht_arr r hr'] at h1
    exact WithTop.coe_le_coe.mp (h1.trans hp.2.1)
  have hval (j : ℕ) (hj : j ≤ m) (u : ℝ) (hu0 : 0 ≤ u) (huT : u ≤ T)
      (h1 : R.holdArrival p j ≤ (u : WithTop ℝ))
      (h2 : (u : WithTop ℝ) < R.holdArrival p (j + 1)) :
      R.globalPath u.toNNReal p = p.1 j := by
    have huNN : (u.toNNReal : ℝ) = u := Real.coe_toNNReal u hu0
    have hle : (u.toNNReal : ℝ) ≤ T := huNN.le.trans huT
    rw [hglob u.toNNReal hle]
    let tIcc : Set.Icc (0 : ℝ) T := RateChain.timeIn T u.toNNReal hle
    have htIcc : (tIcc : ℝ) = u := huNN
    obtain ⟨a, _, huniq⟩ := hobs tIcc
    exact huniq (p.1 j) ⟨j, by rwa [htIcc], by rwa [htIcc], rfl⟩
  have hprefix (r : ℕ) (hr' : r ≤ m) :
      IntervalIntegrable (fun u => g (R.globalPath u.toNNReal p)) volume 0 (t r) ∧
        ∫ u in (0 : ℝ)..(t r), g (R.globalPath u.toNNReal p) =
          ∑ i ∈ range r, g (p.1 i) * (p.2 i / R.rate (p.1 i)) := by
    induction r with
    | zero =>
      simp [t]
    | succ r ih =>
      have hrm : r < m := hr'
      obtain ⟨hint_prev, hval_prev⟩ := ih (Nat.le_of_lt hrm)
      have hstep_le : t r ≤ t (r + 1) := by
        dsimp [t]
        rw [Finset.sum_range_succ]
        linarith [div_pos (hp.1 r) (hrpos r hrm)]
      have hpiece := intervalIntegral_const_of_eq_Ioo hstep_le
        (f := fun u => g (R.globalPath u.toNNReal p)) (c := g (p.1 r)) (fun u hu => by
          have hu0 : 0 ≤ u := (ht_nonneg r (Nat.le_of_lt hrm)).trans hu.1.le
          have huT : u ≤ T := hu.2.le.trans (ht_le_T (r + 1) hr')
          have h1 : R.holdArrival p r ≤ (u : WithTop ℝ) := by
            rw [ht_arr r (Nat.le_of_lt hrm)]
            exact WithTop.coe_le_coe.mpr hu.1.le
          have h2 : (u : WithTop ℝ) < R.holdArrival p (r + 1) := by
            rw [ht_arr (r + 1) hr']
            exact WithTop.coe_lt_coe.mpr hu.2
          rw [hval r (Nat.le_of_lt hrm) u hu0 huT h1 h2])
      refine ⟨hint_prev.trans hpiece.1, ?_⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals hint_prev hpiece.1,
        hval_prev, hpiece.2, Finset.sum_range_succ]
      have hdiff : t (r + 1) - t r = p.2 r / R.rate (p.1 r) := by
        dsimp [t]; rw [Finset.sum_range_succ]; ring
      rw [hdiff]
  obtain ⟨hint_m, hval_m⟩ := hprefix m le_rfl
  have htail := intervalIntegral_const_of_eq_Ioo (ht_le_T m le_rfl)
    (f := fun u => g (R.globalPath u.toNNReal p)) (c := g (p.1 m)) (fun u hu => by
      have hu0 : 0 ≤ u := (ht_nonneg m le_rfl).trans hu.1.le
      have huT : u ≤ T := hu.2.le
      have h1 : R.holdArrival p m ≤ (u : WithTop ℝ) := by
        rw [ht_arr m le_rfl]
        exact WithTop.coe_le_coe.mpr hu.1.le
      have h2 : (u : WithTop ℝ) < R.holdArrival p (m + 1) :=
        (WithTop.coe_lt_coe.mpr hu.2).trans hp.2.2
      rw [hval m le_rfl u hu0 huT h1 h2])
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_m htail.1, hval_m, htail.2]
  unfold occTime
  have hsum_eq : ∑ i ∈ range m, g (p.1 i) * (p.2 i / R.rate (p.1 i)) =
      ∑ j : Fin m, g (p.1 j.val) * (p.2 j.val / R.rate (p.1 j.val)) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => g (p.1 i) * (p.2 i / R.rate (p.1 i))) m]
  have htm_eq : t m = ∑ j : Fin m, p.2 j.val / R.rate (p.1 j.val) := by
    dsimp [t]
    rw [Fin.sum_univ_eq_sum_range (fun i => p.2 i / R.rate (p.1 i)) m]
  rw [hsum_eq, htm_eq]
  rfl

private theorem clockLaw_map_fin (m : ℕ) :
    clockLaw.map (fun e (i : Fin (m + 1)) => e i.val) =
      Measure.pi (fun _ : Fin (m + 1) => expMeasure 1) := by
  have hmeas : Measurable (fun (e : ℕ → ℝ) (i : Fin (m + 1)) => e i.val) :=
    Measurable.of_eval fun i => measurable_pi_apply i.val
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  let t : ℕ → Set ℝ := fun n => if h : n < m + 1 then s ⟨n, h⟩ else Set.univ
  have ht : ∀ n ∈ range (m + 1), MeasurableSet (t n) := fun n hn => by
    have hlt : n < m + 1 := Finset.mem_range.mp hn
    simp only [t, hlt, ↓reduceDIte]
    exact hs ⟨n, hlt⟩
  have hpre : (fun (e : ℕ → ℝ) (i : Fin (m + 1)) => e i.val) ⁻¹' Set.univ.pi s =
      ((range (m + 1) : Finset ℕ) : Set ℕ).pi t := by
    ext e
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, Finset.mem_coe,
      Finset.mem_range, t]
    constructor
    · intro h n hn
      simp only [hn, ↓reduceDIte]
      exact h ⟨n, hn⟩
    · intro h i
      simpa [i.isLt] using h i.val i.isLt
  rw [hpre, clockLaw, Measure.infinitePi_pi _ ht,
    ← Fin.prod_univ_eq_prod_range (fun n => expMeasure 1 (t n)) (m + 1)]
  apply prod_congr rfl
  intro i _
  simp only [t, i.isLt, ↓reduceDIte]

private theorem clockLaw_map_last_head (m : ℕ) :
    clockLaw.map (fun e : ℕ → ℝ => (e m, fun j : Fin m => e j.val)) =
      (expMeasure 1).prod (Measure.pi fun _ : Fin m => expMeasure 1) := by
  let f1 : (ℕ → ℝ) → (Fin (m + 1) → ℝ) := fun e i => e i.val
  let eEquiv := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) (Fin.last m)
  have hf1 : Measurable f1 := Measurable.of_eval fun i => measurable_pi_apply i.val
  have hcomp : (fun e : ℕ → ℝ => (e m, fun j : Fin m => e j.val)) = eEquiv ∘ f1 := by
    ext e
    · simp [eEquiv, f1]
    · simp [eEquiv, f1, Fin.init]
  rw [hcomp, ← Measure.map_map eEquiv.measurable hf1, clockLaw_map_fin m]
  exact (measurePreserving_piFinSuccAbove
    (fun _ : Fin (m + 1) => expMeasure 1) (Fin.last m)).map_eq

private theorem pi_expMeasure_one_map_div {m : ℕ} (r : Fin m → ℝ) (hr : ∀ j, 0 < r j) :
    (Measure.pi fun _ : Fin m => expMeasure 1).map (fun e j => e j / r j) =
      Measure.pi (fun j => expMeasure (r j)) := by
  have hmeas : Measurable (fun (e : Fin m → ℝ) j => e j / r j) :=
    measurable_pi_iff.mpr fun j => (measurable_pi_apply j).div measurable_const
  have _ (j : Fin m) : IsProbabilityMeasure (expMeasure (r j)) :=
    isProbabilityMeasure_expMeasure (hr j)
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (fun (e : Fin m → ℝ) j => e j / r j) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun j => (fun x : ℝ => x / r j) ⁻¹' s j) := by
    ext e; simp
  rw [hpre, Measure.pi_pi]
  apply prod_congr rfl
  intro j _
  have hdiv : Measurable (fun x : ℝ => x / r j) := measurable_id.div_const (r j)
  rw [← Measure.map_apply hdiv (hs j), expMeasure_one_map_div (hr j)]

private theorem lintegral_pi_prod : ∀ {m : ℕ} (μ : Fin m → Measure ℝ)
    [∀ j, SigmaFinite (μ j)] (g : Fin m → ℝ → ℝ≥0∞),
    (∀ j, Measurable (g j)) →
    ∫⁻ h, (∏ j : Fin m, g j (h j)) ∂(Measure.pi μ) =
      ∏ j : Fin m, ∫⁻ t, g j t ∂(μ j)
  | 0, μ, _, g, _ => by
    simp
  | m + 1, μ, _, g, hg => by
    let eEquiv := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) (0 : Fin (m + 1))
    have hmp := measurePreserving_piFinSuccAbove μ (0 : Fin (m + 1))
    have hmap : (Measure.pi μ).map eEquiv = (μ 0).prod (Measure.pi fun j : Fin m => μ j.succ) :=
      hmp.map_eq
    have hmeas_prod : Measurable (fun p : ℝ × (Fin m → ℝ) =>
        g 0 p.1 * ∏ j : Fin m, g j.succ (p.2 j)) :=
      ((hg 0).comp measurable_fst).mul
        (Finset.measurable_prod _ fun j _ =>
          (hg j.succ).comp ((measurable_pi_apply j).comp measurable_snd))
    have hcomp (h : Fin (m + 1) → ℝ) :
        (∏ j : Fin (m + 1), g j (h j)) =
          g 0 (eEquiv h).1 * ∏ j : Fin m, g j.succ ((eEquiv h).2 j) := by
      simp [eEquiv, Fin.prod_univ_succ, Fin.tail]
    simp_rw [hcomp]
    rw [← lintegral_map hmeas_prod eEquiv.measurable, hmap]
    refine (lintegral_prod_mul (f := g 0)
      (g := fun v : Fin m → ℝ => ∏ j : Fin m, g j.succ (v j))
      (hg 0).aemeasurable
      (Finset.measurable_prod _ fun j _ =>
        (hg j.succ).comp (measurable_pi_apply j)).aemeasurable).trans ?_
    rw [lintegral_pi_prod (fun j : Fin m => μ j.succ) (fun j => g j.succ) (fun j => hg j.succ),
      Fin.prod_univ_succ]

private theorem pi_expMeasure_eq_withDensity {m : ℕ} (r : Fin m → ℝ) (hr : ∀ j, 0 < r j) :
    Measure.pi (fun j : Fin m => expMeasure (r j)) =
      (Measure.pi fun _ : Fin m => volume).withDensity
        (fun h => ∏ j : Fin m, exponentialPDF (r j) (h j)) := by
  have _ (j : Fin m) : IsProbabilityMeasure (expMeasure (r j)) :=
    isProbabilityMeasure_expMeasure (hr j)
  have hpdf (j : Fin m) : Measurable (exponentialPDF (r j)) :=
    (measurable_exponentialPDFReal (r j)).ennreal_ofReal
  have hmeas_prod : Measurable (fun h : Fin m → ℝ => ∏ j : Fin m, exponentialPDF (r j) (h j)) :=
    Finset.measurable_prod _ fun j _ => (hpdf j).comp (measurable_pi_apply j)
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have hind : (Set.univ.pi s).indicator (fun h : Fin m → ℝ =>
      ∏ j : Fin m, exponentialPDF (r j) (h j)) =
      fun h => ∏ j : Fin m, (s j).indicator (exponentialPDF (r j)) (h j) := by
    funext h
    by_cases hh : h ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hh]
      apply prod_congr rfl
      intro j _
      rw [Set.indicator_of_mem (hh j (Set.mem_univ j))]
    · rw [Set.indicator_of_notMem hh]
      simp only [Set.mem_pi, Set.mem_univ, forall_const, not_forall] at hh
      obtain ⟨j, hj⟩ := hh
      exact (Finset.prod_eq_zero (Finset.mem_univ j) (Set.indicator_of_notMem hj _)).symm
  rw [hind, lintegral_pi_prod (fun _ => volume) (fun j => (s j).indicator (exponentialPDF (r j)))
    (fun j => (hpdf j).indicator (hs j))]
  apply prod_congr rfl
  intro j _
  rw [lintegral_indicator (hs j)]
  exact (withDensity_apply (exponentialPDF (r j)) (hs j)).symm

private theorem skeleton_pathLaw_singleton [Fintype A] [DecidableEq A] [MeasurableSpace A]
    [DiscreteMeasurableSpace A] (R : RateChain A) (k : A) (m : ℕ)
    (x : Fin (m + 1) → A) :
    ((R.jumpChain.pathLaw k).map (fun (ω : ℕ → A) (i : Fin (m + 1)) => ω i.val)).real {x} =
      if x 0 = k then ∏ j : Fin m, R.jumpChain.P (x j.castSucc) (x j.succ) else 0 := by
  have hmeas : Measurable (fun (ω : ℕ → A) (i : Fin (m + 1)) => ω i.val) :=
    Measurable.of_eval fun i => measurable_pi_apply i.val
  rw [Measure.real, Measure.map_apply hmeas (measurableSet_singleton x)]
  have hpre : (fun (ω : ℕ → A) (i : Fin (m + 1)) => ω i.val) ⁻¹' {x} =
      {ω : ℕ → A | ∀ i : Fin (m + 1), ω i.val = x i} := by
    ext ω; simp [funext_iff]
  rw [hpre, ← Measure.real,
    R.jumpChain.pathLaw_real_fdd (fun i : Fin (m + 1) => i.val) (fun _ _ h => h) k x]
  have hconst_prod : ∀ (n : ℕ) (y : Fin (n + 1) → A),
      chainProd (fun _ : Fin n => R.jumpChain.P) (y 0) (Fin.tail y) =
        ∏ j : Fin n, R.jumpChain.P (y j.castSucc) (y j.succ) := by
    intro n
    induction n with
    | zero =>
      intro y
      simp [chainProd]
    | succ n ihn =>
      intro y
      rw [chainProd_succ, Fin.prod_univ_succ]
      congr 1
      simpa [Fin.tail] using ihn (Fin.tail y)
  rw [chainProd_succ]
  have h0 : (0 : Fin (m + 1)).val -
      (Fin.cons 0 (fun j : Fin (m + 1) => j.val) : Fin (m + 2) → ℕ) (0 : Fin (m + 1)).castSucc =
      0 := by simp
  rw [h0, FinChain.stepN_zero, Matrix.one_apply]
  by_cases hxk : x 0 = k
  · rw [ite_eq_left hxk.symm, one_mul, ite_eq_left hxk]
    have hstep : ∀ i : Fin m,
        i.succ.val - (Fin.cons 0 (fun j : Fin (m + 1) => j.val) : Fin (m + 2) → ℕ)
          i.succ.castSucc = 1 := fun i => by
      simp only [← Fin.succ_castSucc, Fin.cons_succ, Fin.val_succ, Fin.val_castSucc]
      omega
    simp_rw [hstep, FinChain.stepN_one]
    exact hconst_prod m x
  · rw [ite_eq_right (Ne.symm hxk), zero_mul, ite_eq_right hxk]

private theorem rateChain_Q_eq_zero_of_rate_eq_zero [Fintype A] {R : RateChain A} {a b : A}
    (hr : R.rate a = 0) : R.Q a b = 0 := by
  classical
  by_cases hab : a = b
  · subst hab
    unfold RateChain.rate at hr
    linarith
  · have hsum : ∑ y ∈ univ.erase a, R.Q a y = 0 := by rw [← R.rate_eq_sum a, hr]
    exact (sum_eq_zero_iff_of_nonneg fun y hy =>
      R.off_diag_nonneg a y (Finset.ne_of_mem_erase hy).symm).mp hsum b
        (Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩)

private theorem rateChain_jumpCount_integral_eq [Fintype A] [DecidableEq A] [MeasurableSpace A]
    [DiscreteMeasurableSpace A] (R : RateChain A) (k : A) (m : ℕ)
    {T : ℝ} (_hT : 0 < T) (G : (Fin (m + 1) → A) → (Fin m → ℝ) → ℝ)
    (hGm : ∀ x, Measurable (G x)) (B : ℝ) (hGb : ∀ x h, ‖G x h‖ ≤ B) :
    ∫ p in jumpCountSet R T m,
        G (fun i : Fin (m + 1) => p.1 i.val)
          (fun j : Fin m => p.2 j.val / R.rate (p.1 j.val)) ∂(R.jumpHoldLaw k) =
      ∑ x ∈ univ.filter (fun x : Fin (m + 1) → A =>
          x 0 = k ∧ ∀ j : Fin m, x j.castSucc ≠ x j.succ),
        (∏ j : Fin m, R.Q (x j.castSucc) (x j.succ)) *
          ∫ h in Simplex m T, G x h * Real.exp (-occTime x h T R.rate)
            ∂(Measure.pi fun _ : Fin m => volume) := by
  classical
  have hpos_ae : ∀ᵐ p ∂R.jumpHoldLaw k, ∀ j : ℕ, 0 < p.2 j := by
    unfold RateChain.jumpHoldLaw
    exact Measure.quasiMeasurePreserving_snd.ae ae_clockLaw_pos
  have hset_ae : (jumpCountSet R T m : Set ((ℕ → A) × (ℕ → ℝ))) =ᵐ[R.jumpHoldLaw k]
      jumpCountFinSet R T m := by
    filter_upwards [hpos_ae] with p hp
    apply propext
    exact ⟨fun h => ⟨fun j => h.1 j.val, h.2⟩, fun h => ⟨hp, h.2⟩⟩
  rw [setIntegral_congr_set hset_ae]
  let finCond (x : Fin (m + 1) → A) (eLast : ℝ) (eHead : Fin m → ℝ) : Prop :=
    0 < eLast ∧ (∀ j : Fin m, 0 < eHead j) ∧
      clockArrival (fun i => if hi : i < m then
        exponentialHold (R.rate (x ⟨i, Nat.lt_succ_of_lt hi⟩)) (eHead ⟨i, hi⟩)
        else exponentialHold (R.rate (x (Fin.last m))) eLast) m ≤ (T : WithTop ℝ) ∧
      (T : WithTop ℝ) < clockArrival (fun i => if hi : i < m then
        exponentialHold (R.rate (x ⟨i, Nat.lt_succ_of_lt hi⟩)) (eHead ⟨i, hi⟩)
        else exponentialHold (R.rate (x (Fin.last m))) eLast) (m + 1)
  have hfinCond_iff (p : (ℕ → A) × (ℕ → ℝ)) :
      p ∈ jumpCountFinSet R T m ↔
        finCond (fun i => p.1 i.val) (p.2 m) (fun j => p.2 j.val) := by
    have hclk : ∀ r ≤ m + 1, R.holdArrival p r = clockArrival (fun i => if hi : i < m then
        exponentialHold (R.rate (p.1 i)) (p.2 i)
        else exponentialHold (R.rate (p.1 m)) (p.2 m)) r := by
      intro r hr
      induction r with
      | zero => simp [RateChain.holdArrival, clockArrival]
      | succ r ih =>
        rw [RateChain.holdArrival, clockArrival, ← RateChain.holdArrival, ih (Nat.le_of_lt hr),
          clockArrival]
        by_cases hrm : r < m
        · simp [hrm]
        · have heq : r = m := by omega
          subst heq
          simp
    simp only [jumpCountFinSet, Set.mem_ofPred_eq, finCond, hclk m (Nat.le_succ m),
      hclk (m + 1) le_rfl]
    constructor
    · rintro ⟨hpos, h1, h2⟩
      exact ⟨hpos (Fin.last m), fun j => hpos j.castSucc, h1, h2⟩
    · rintro ⟨hlast, hhead, h1, h2⟩
      refine ⟨fun j => ?_, h1, h2⟩
      induction j using Fin.lastCases with
      | last => exact hlast
      | cast j => exact hhead j
  have hmeas_finSet : MeasurableSet (jumpCountFinSet R T m) := by
    have h1 : MeasurableSet {p : (ℕ → A) × (ℕ → ℝ) | ∀ j : Fin (m + 1), 0 < p.2 j.val} := by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun j =>
        measurableSet_lt measurable_const ((measurable_pi_apply j.val).comp measurable_snd)
    exact h1.inter ((measurableSet_le (R.measurable_holdArrival m) measurable_const).inter
      (measurableSet_lt measurable_const (R.measurable_holdArrival (m + 1))))
  have hmeas_integrand : Measurable (fun p : (ℕ → A) × (ℕ → ℝ) =>
      G (fun i : Fin (m + 1) => p.1 i.val)
        (fun j : Fin m => p.2 j.val / R.rate (p.1 j.val))) := by
    have hpair : Measurable (fun q : (Fin (m + 1) → A) × (Fin m → ℝ) => G q.1 q.2) :=
      measurable_from_prod_countable_right hGm
    refine hpair.comp ((Measurable.of_eval fun i =>
      (measurable_pi_apply i.val).comp measurable_fst).prodMk (Measurable.of_eval fun j => ?_))
    exact ((measurable_pi_apply j.val).comp measurable_snd).div
      ((Measurable.of_discrete (f := R.rate)).comp
        ((measurable_pi_apply j.val).comp measurable_fst))
  have hint_all : Integrable ((jumpCountFinSet R T m).indicator (fun p : (ℕ → A) × (ℕ → ℝ) =>
      G (fun i : Fin (m + 1) => p.1 i.val)
        (fun j : Fin m => p.2 j.val / R.rate (p.1 j.val)))) (R.jumpHoldLaw k) := by
    refine Integrable.of_bound (hmeas_integrand.indicator hmeas_finSet).aestronglyMeasurable
      (max B 0) (Eventually.of_forall fun p => ?_)
    by_cases hp : p ∈ jumpCountFinSet R T m
    · rw [Set.indicator_of_mem hp]
      exact (hGb _ _).trans (le_max_left B 0)
    · rw [Set.indicator_of_notMem hp, norm_zero]
      exact le_max_right B 0
  rw [← integral_indicator hmeas_finSet, RateChain.jumpHoldLaw, integral_prod _ hint_all]
  let innerFn (x : Fin (m + 1) → A) : ℝ :=
    ∫ z : ℝ × (Fin m → ℝ),
      if finCond x z.1 z.2 then G x (fun j => z.2 j / R.rate (x j.castSucc)) else 0
      ∂((expMeasure 1).prod (Measure.pi fun _ : Fin m => expMeasure 1))
  have hinner_eq (ω : ℕ → A) :
      (∫ e : ℕ → ℝ, (jumpCountFinSet R T m).indicator (fun p : (ℕ → A) × (ℕ → ℝ) =>
        G (fun i : Fin (m + 1) => p.1 i.val)
          (fun j : Fin m => p.2 j.val / R.rate (p.1 j.val))) (ω, e) ∂clockLaw) =
      innerFn (fun i => ω i.val) := by
    have hfun (e : ℕ → ℝ) :
        (jumpCountFinSet R T m).indicator
          (fun p : (ℕ → A) × (ℕ → ℝ) =>
            G (fun i : Fin (m + 1) => p.1 i.val)
              (fun j : Fin m => p.2 j.val / R.rate (p.1 j.val))) (ω, e) =
        (fun z : ℝ × (Fin m → ℝ) =>
          if finCond (fun i => ω i.val) z.1 z.2 then
            G (fun i => ω i.val) (fun j => z.2 j / R.rate (ω j.val))
          else 0) (e m, fun j : Fin m => e j.val) := by
      rw [Set.indicator_apply]
      dsimp only
      by_cases hmem : (ω, e) ∈ jumpCountFinSet R T m
      · rw [ite_eq_left hmem, ite_eq_left ((hfinCond_iff (ω, e)).mp hmem)]
      · rw [ite_eq_right hmem, ite_eq_right (fun hc => hmem ((hfinCond_iff (ω, e)).mpr hc))]
    have hmeas_z : Measurable (fun z : ℝ × (Fin m → ℝ) =>
        if finCond (fun i => ω i.val) z.1 z.2 then
          G (fun i => ω i.val) (fun j => z.2 j / R.rate (ω j.val))
        else 0) := by
      have hclk_m (r : ℕ) : Measurable (fun z : ℝ × (Fin m → ℝ) =>
          clockArrival (fun i => if hi : i < m then
            exponentialHold (R.rate (ω i)) (z.2 ⟨i, hi⟩)
            else exponentialHold (R.rate (ω m)) z.1) r) := by
        apply measurable_clockArrival
        intro i
        by_cases hi : i < m
        · simp only [hi, ↓reduceDIte]
          exact (measurable_exponentialHold _).comp
            ((measurable_pi_apply (⟨i, hi⟩ : Fin m)).comp measurable_snd)
        · simp only [hi, ↓reduceDIte]
          exact (measurable_exponentialHold _).comp measurable_fst
      have hset2 : MeasurableSet {z : ℝ × (Fin m → ℝ) | ∀ j : Fin m, 0 < z.2 j} := by
        rw [Set.ofPred_forall]
        exact MeasurableSet.iInter fun j =>
          measurableSet_lt measurable_const ((measurable_pi_apply j).comp measurable_snd)
      have hset : MeasurableSet {z : ℝ × (Fin m → ℝ) | finCond (fun i => ω i.val) z.1 z.2} :=
        (measurableSet_lt measurable_const measurable_fst).inter
          (hset2.inter ((measurableSet_le (hclk_m m) measurable_const).inter
            (measurableSet_lt measurable_const (hclk_m (m + 1)))))
      have hG_m : Measurable (fun z : ℝ × (Fin m → ℝ) =>
          G (fun i => ω i.val) (fun j => z.2 j / R.rate (ω j.val))) :=
        (hGm _).comp (measurable_pi_iff.mpr fun j =>
          ((measurable_pi_apply j).comp measurable_snd).div measurable_const)
      exact Measurable.ite hset hG_m measurable_const
    have hmap_meas : Measurable (fun e : ℕ → ℝ => (e m, fun j : Fin m => e j.val)) :=
      (measurable_pi_apply m).prodMk (Measurable.of_eval fun j => measurable_pi_apply j.val)
    simp_rw [hfun]
    rw [← integral_map hmap_meas.aemeasurable hmeas_z.aestronglyMeasurable,
      clockLaw_map_last_head m]
    rfl
  simp_rw [hinner_eq]
  have hproj_meas : Measurable (fun (ω : ℕ → A) (i : Fin (m + 1)) => ω i.val) :=
    Measurable.of_eval fun i => measurable_pi_apply i.val
  let μX := (R.jumpChain.pathLaw k).map (fun (ω : ℕ → A) (i : Fin (m + 1)) => ω i.val)
  have hsum_x : (∫ ω, innerFn (fun i => ω i.val) ∂R.jumpChain.pathLaw k) =
      ∑ x : Fin (m + 1) → A, μX.real {x} * innerFn x := by
    rw [← integral_map hproj_meas.aemeasurable
      (Measurable.of_discrete (f := innerFn)).aestronglyMeasurable]
    change ∫ x, innerFn x ∂μX = _
    rw [integral_fintype (Integrable.of_finite)]
    apply sum_congr rfl
    intro x _
    rw [smul_eq_mul]
  rw [hsum_x]
  have hinner_eval (x : Fin (m + 1) → A) (hx0 : x 0 = k)
      (hne : ∀ j : Fin m, x j.castSucc ≠ x j.succ) :
      μX.real {x} * innerFn x =
        (∏ j : Fin m, R.Q (x j.castSucc) (x j.succ)) *
          ∫ h in Simplex m T, G x h * Real.exp (-occTime x h T R.rate)
            ∂(Measure.pi fun _ : Fin m => volume) := by
    by_cases hrate : ∀ j : Fin m, 0 < R.rate (x j.castSucc)
    · have hrne (j : Fin m) : R.rate (x j.castSucc) ≠ 0 := (hrate j).ne'
      have hskel : μX.real {x} =
          (∏ j : Fin m, R.Q (x j.castSucc) (x j.succ)) /
            (∏ j : Fin m, R.rate (x j.castSucc)) := by
        rw [skeleton_pathLaw_singleton R k m x, ite_eq_left hx0, ← Finset.prod_div_distrib]
        apply prod_congr rfl
        intro j _
        exact R.jumpChain_P_of_ne (hrne j) (hne j)
      have hclk_val (eLast : ℝ) (eHead : Fin m → ℝ) :
          finCond x eLast eHead ↔
            0 < eLast ∧ (∀ j : Fin m, 0 < eHead j) ∧
              (∑ j : Fin m, eHead j / R.rate (x j.castSucc)) ≤ T ∧
              ((T - ∑ j : Fin m, eHead j / R.rate (x j.castSucc) : ℝ) : WithTop ℝ) <
                exponentialHold (R.rate (x (Fin.last m))) eLast := by
        have hstep (r : ℕ) (hrm : r ≤ m) :
            clockArrival (fun i => if hi : i < m then
              exponentialHold (R.rate (x ⟨i, Nat.lt_succ_of_lt hi⟩)) (eHead ⟨i, hi⟩)
              else exponentialHold (R.rate (x (Fin.last m))) eLast) r =
            ((∑ i ∈ range r, if hi : i < m then
              eHead ⟨i, hi⟩ / R.rate (x ⟨i, Nat.lt_succ_of_lt hi⟩) else 0 : ℝ) : WithTop ℝ) := by
          induction r with
          | zero => simp [clockArrival]
          | succ r ih =>
            have hlt : r < m := hrm
            have hrr : R.rate (x ⟨r, Nat.lt_succ_of_lt hlt⟩) ≠ 0 := hrne ⟨r, hlt⟩
            rw [clockArrival, ih (Nat.le_of_lt hlt)]
            simp only [hlt, ↓reduceDIte, exponentialHold]
            rw [ite_eq_right hrr, ← WithTop.coe_add, Finset.sum_range_succ]
            simp only [hlt, ↓reduceDIte]
        have hm_eq : clockArrival (fun i => if hi : i < m then
              exponentialHold (R.rate (x ⟨i, Nat.lt_succ_of_lt hi⟩)) (eHead ⟨i, hi⟩)
              else exponentialHold (R.rate (x (Fin.last m))) eLast) m =
            ((∑ j : Fin m, eHead j / R.rate (x j.castSucc) : ℝ) : WithTop ℝ) := by
          rw [hstep m le_rfl]
          congr 1
          rw [← Fin.sum_univ_eq_sum_range (fun i => if hi : i < m then
            eHead ⟨i, hi⟩ / R.rate (x ⟨i, Nat.lt_succ_of_lt hi⟩) else 0) m]
          apply sum_congr rfl
          intro j _
          simp only [j.isLt, ↓reduceDIte]
          rfl
        have hm1_eq : clockArrival (fun i => if hi : i < m then
              exponentialHold (R.rate (x ⟨i, Nat.lt_succ_of_lt hi⟩)) (eHead ⟨i, hi⟩)
              else exponentialHold (R.rate (x (Fin.last m))) eLast) (m + 1) =
            ((∑ j : Fin m, eHead j / R.rate (x j.castSucc) : ℝ) : WithTop ℝ) +
              exponentialHold (R.rate (x (Fin.last m))) eLast := by
          rw [clockArrival, hm_eq]
          simp
        simp only [finCond, hm_eq, hm1_eq, WithTop.coe_le_coe]
        constructor
        · rintro ⟨h1, h2, h3, h4⟩
          refine ⟨h1, h2, h3, ?_⟩
          by_cases hrm : R.rate (x (Fin.last m)) = 0
          · simp only [exponentialHold, hrm, ↓reduceIte]
            exact WithTop.coe_lt_top _
          · simp only [exponentialHold, hrm, ↓reduceIte, ← WithTop.coe_add,
              WithTop.coe_lt_coe] at h4 ⊢
            linarith
        · rintro ⟨h1, h2, h3, h4⟩
          refine ⟨h1, h2, h3, ?_⟩
          by_cases hrm : R.rate (x (Fin.last m)) = 0
          · simp only [exponentialHold, hrm, ↓reduceIte, WithTop.add_top]
            exact WithTop.coe_lt_top _
          · simp only [exponentialHold, hrm, ↓reduceIte, ← WithTop.coe_add,
              WithTop.coe_lt_coe] at h4 ⊢
            linarith
      have hint_z : Integrable (fun z : ℝ × (Fin m → ℝ) =>
          if finCond x z.1 z.2 then G x (fun j => z.2 j / R.rate (x j.castSucc)) else 0)
          ((expMeasure 1).prod (Measure.pi fun _ : Fin m => expMeasure 1)) := by
        have hset : MeasurableSet {z : ℝ × (Fin m → ℝ) | finCond x z.1 z.2} := by
          have h1 : MeasurableSet {z : ℝ × (Fin m → ℝ) | 0 < z.1} :=
            measurableSet_lt measurable_const measurable_fst
          have h2 : MeasurableSet {z : ℝ × (Fin m → ℝ) | ∀ j : Fin m, 0 < z.2 j} := by
            rw [Set.ofPred_forall]
            exact MeasurableSet.iInter fun j =>
              measurableSet_lt measurable_const ((measurable_pi_apply j).comp measurable_snd)
          have hsum_m : Measurable (fun z : ℝ × (Fin m → ℝ) =>
              ∑ j : Fin m, z.2 j / R.rate (x j.castSucc)) :=
            Finset.measurable_sum _ fun j _ =>
              ((measurable_pi_apply j).comp measurable_snd).div_const _
          have h3 : MeasurableSet {z : ℝ × (Fin m → ℝ) |
              ∑ j : Fin m, z.2 j / R.rate (x j.castSucc) ≤ T} :=
            measurableSet_le hsum_m measurable_const
          have h4 : MeasurableSet {z : ℝ × (Fin m → ℝ) |
              ((T - ∑ j : Fin m, z.2 j / R.rate (x j.castSucc) : ℝ) : WithTop ℝ) <
                exponentialHold (R.rate (x (Fin.last m))) z.1} :=
            measurableSet_lt (WithTop.measurable_coe.comp (measurable_const.sub hsum_m))
              ((measurable_exponentialHold _).comp measurable_fst)
          have heq : {z : ℝ × (Fin m → ℝ) | finCond x z.1 z.2} =
              {z | 0 < z.1} ∩ ({z | ∀ j, 0 < z.2 j} ∩
                ({z | ∑ j, z.2 j / R.rate (x j.castSucc) ≤ T} ∩
                  {z | ((T - ∑ j, z.2 j / R.rate (x j.castSucc) : ℝ) : WithTop ℝ) <
                    exponentialHold (R.rate (x (Fin.last m))) z.1})) := by
            ext z; exact hclk_val z.1 z.2
          rw [heq]
          exact h1.inter (h2.inter (h3.inter h4))
        have hGm' : Measurable (fun z : ℝ × (Fin m → ℝ) =>
            G x (fun j => z.2 j / R.rate (x j.castSucc))) :=
          (hGm x).comp (measurable_pi_iff.mpr fun j =>
            ((measurable_pi_apply j).comp measurable_snd).div_const _)
        refine Integrable.of_bound (Measurable.ite hset hGm' measurable_const).aestronglyMeasurable
          (max B 0) (Eventually.of_forall fun z => ?_)
        split_ifs
        · exact (hGb _ _).trans (le_max_left B 0)
        · rw [norm_zero]; exact le_max_right B 0
      have hinner_step1 : innerFn x =
          ∫ eHead : Fin m → ℝ,
            (if (fun j : Fin m => eHead j / R.rate (x j.castSucc)) ∈ Simplex m T then
              G x (fun j => eHead j / R.rate (x j.castSucc)) *
                Real.exp (-(R.rate (x (Fin.last m)) *
                  (T - ∑ j, eHead j / R.rate (x j.castSucc))))
            else 0) ∂(Measure.pi fun _ : Fin m => expMeasure 1) := by
        unfold innerFn
        rw [integral_prod_symm _ hint_z]
        apply integral_congr_ae
        refine Eventually.of_forall fun eHead => ?_
        dsimp only
        by_cases hcond : (fun j : Fin m => eHead j / R.rate (x j.castSucc)) ∈ Simplex m T
        · rw [ite_eq_left hcond]
          have hpos_e : ∀ j : Fin m, 0 < eHead j := fun j =>
            (div_pos_iff_of_pos_right (hrate j)).mp (hcond.1 j)
          have hpos_ae1 : ∀ᵐ eLast ∂expMeasure 1, 0 < eLast := by
            have h := ae_clockLaw_pos
            rw [← Measure.infinitePi_map_eval (fun _ : ℕ => expMeasure 1) 0]
            exact (ae_map_iff (measurable_pi_apply 0).aemeasurable measurableSet_Ioi).mpr
              (h.mono fun e he => he 0)
          have hrem : 0 ≤ T - ∑ j : Fin m, eHead j / R.rate (x j.castSucc) :=
            sub_nonneg.mpr hcond.2
          let Slast : Set ℝ := {eLast |
            ((T - ∑ j : Fin m, eHead j / R.rate (x j.castSucc) : ℝ) : WithTop ℝ) <
              exponentialHold (R.rate (x (Fin.last m))) eLast}
          have hSlast : MeasurableSet Slast :=
            measurableSet_lt measurable_const (measurable_exponentialHold _)
          have hae_eq : (fun eLast : ℝ =>
              if finCond x eLast eHead then G x (fun j => eHead j / R.rate (x j.castSucc)) else 0)
              =ᵐ[expMeasure 1]
              Slast.indicator (fun _ => G x (fun j => eHead j / R.rate (x j.castSucc))) := by
            filter_upwards [hpos_ae1] with eLast heLast
            rw [Set.indicator_apply]
            by_cases hm : eLast ∈ Slast
            · rw [ite_eq_left hm,
                ite_eq_left ((hclk_val eLast eHead).mpr ⟨heLast, hpos_e, hcond.2, hm⟩)]
            · rw [ite_eq_right hm,
                ite_eq_right (fun hc => hm ((hclk_val eLast eHead).mp hc).2.2.2)]
          rw [integral_congr_ae hae_eq, integral_indicator hSlast, setIntegral_const, smul_eq_mul,
            mul_comm, expMeasure_real_exponentialHold_survival (R.rate_nonneg _) hrem]
        · rw [ite_eq_right hcond]
          have hzero : ∀ eLast : ℝ, ¬ finCond x eLast eHead := fun eLast hc => by
            have hc' := (hclk_val eLast eHead).mp hc
            exact hcond ⟨fun j => div_pos (hc'.2.1 j) (hrate j), hc'.2.2.1⟩
          simp [hzero]
      have hdiv_meas : Measurable (fun (e : Fin m → ℝ) j => e j / R.rate (x j.castSucc)) :=
        measurable_pi_iff.mpr fun j => (measurable_pi_apply j).div measurable_const
      have hmeas_g : Measurable (fun h : Fin m → ℝ =>
          if h ∈ Simplex m T then
            G x h * Real.exp (-(R.rate (x (Fin.last m)) * (T - ∑ j, h j)))
          else 0) := by
        refine Measurable.ite (measurableSet_simplex m T) ?_ measurable_const
        exact (hGm x).mul (Real.measurable_exp.comp
          (measurable_const.mul (measurable_const.sub
            (Finset.measurable_sum _ fun j _ => measurable_pi_apply j))).neg)
      have hinner_step2 : innerFn x =
          (∏ j : Fin m, R.rate (x j.castSucc)) *
            ∫ h in Simplex m T, G x h * Real.exp (-occTime x h T R.rate)
              ∂(Measure.pi fun _ : Fin m => volume) := by
        rw [hinner_step1]
        change (∫ eHead, (fun h : Fin m → ℝ =>
            if h ∈ Simplex m T then
              G x h * Real.exp (-(R.rate (x (Fin.last m)) * (T - ∑ j, h j)))
            else 0) (fun j => eHead j / R.rate (x j.castSucc))
          ∂(Measure.pi fun _ : Fin m => expMeasure 1)) = _
        rw [← integral_map hdiv_meas.aemeasurable hmeas_g.aestronglyMeasurable,
          pi_expMeasure_one_map_div (fun j => R.rate (x j.castSucc)) hrate,
          pi_expMeasure_eq_withDensity (fun j => R.rate (x j.castSucc)) hrate]
        have hpdf_meas : AEMeasurable
            (fun h : Fin m → ℝ => ∏ j : Fin m, exponentialPDF (R.rate (x j.castSucc)) (h j))
            (Measure.pi fun _ : Fin m => volume) :=
          (Finset.measurable_prod _ fun j _ =>
            ((measurable_exponentialPDFReal _).ennreal_ofReal).comp
              (measurable_pi_apply j)).aemeasurable
        have hpdf_lt : ∀ᵐ h ∂(Measure.pi fun _ : Fin m => volume),
            (∏ j : Fin m, exponentialPDF (R.rate (x j.castSucc)) (h j)) < ⊤ :=
          Eventually.of_forall fun h =>
            ENNReal.prod_lt_top fun j _ => ENNReal.ofReal_lt_top
        rw [integral_withDensity_eq_integral_toReal_smul₀ hpdf_meas hpdf_lt,
          ← integral_indicator (measurableSet_simplex m T), ← integral_const_mul]
        apply integral_congr_ae
        refine Eventually.of_forall fun h => ?_
        dsimp only
        by_cases hh : h ∈ Simplex m T
        · rw [ite_eq_left hh, Set.indicator_of_mem hh, smul_eq_mul, ENNReal.toReal_prod]
          have hprod_eq : (∏ j : Fin m, (exponentialPDF (R.rate (x j.castSucc)) (h j)).toReal) =
              (∏ j : Fin m, R.rate (x j.castSucc)) *
                Real.exp (-(∑ j : Fin m, R.rate (x j.castSucc) * h j)) := by
            have hterm (j : Fin m) :
                (exponentialPDF (R.rate (x j.castSucc)) (h j)).toReal =
                  R.rate (x j.castSucc) * Real.exp (-(R.rate (x j.castSucc) * h j)) := by
              rw [exponentialPDF_of_nonneg (hh.1 j).le,
                ENNReal.toReal_ofReal (mul_nonneg (hrate j).le (Real.exp_nonneg _))]
            simp_rw [hterm, Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_neg_distrib]
          rw [hprod_eq]
          unfold occTime
          rw [neg_add, Real.exp_add]
          ring
        · simp [hh]
      rw [hskel, hinner_step2]
      have hprod_ne : (∏ j : Fin m, R.rate (x j.castSucc)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ => hrne j
      field_simp [hprod_ne]
    · push Not at hrate
      obtain ⟨j₀, hj₀⟩ := hrate
      have hzero_r : R.rate (x j₀.castSucc) = 0 := le_antisymm hj₀ (R.rate_nonneg _)
      have hzero_q : ∏ j : Fin m, R.Q (x j.castSucc) (x j.succ) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j₀) (rateChain_Q_eq_zero_of_rate_eq_zero hzero_r)
      have hzero_inner : innerFn x = 0 := by
        unfold innerFn
        have hfalse : ∀ z : ℝ × (Fin m → ℝ), ¬ finCond x z.1 z.2 := fun z hz => by
          have hzero_r' : R.rate (x ⟨j₀.val, Nat.lt_succ_of_lt j₀.isLt⟩) = 0 := hzero_r
          have htop1 : clockArrival (fun i => if hi : i < m then
              exponentialHold (R.rate (x ⟨i, Nat.lt_succ_of_lt hi⟩)) (z.2 ⟨i, hi⟩)
              else exponentialHold (R.rate (x (Fin.last m))) z.1) (j₀.val + 1) = ⊤ := by
            rw [clockArrival]
            simp only [j₀.isLt, ↓reduceDIte, exponentialHold, hzero_r', ↓reduceIte, WithTop.add_top]
          have htopm : clockArrival (fun i => if hi : i < m then
              exponentialHold (R.rate (x ⟨i, Nat.lt_succ_of_lt hi⟩)) (z.2 ⟨i, hi⟩)
              else exponentialHold (R.rate (x (Fin.last m))) z.1) m = ⊤ := by
            have hstep (r : ℕ) (hr : j₀.val + 1 ≤ r) :
                clockArrival (fun i => if hi : i < m then
                  exponentialHold (R.rate (x ⟨i, Nat.lt_succ_of_lt hi⟩)) (z.2 ⟨i, hi⟩)
                  else exponentialHold (R.rate (x (Fin.last m))) z.1) r = ⊤ := by
              induction r, hr using Nat.le_induction with
              | base => exact htop1
              | succ r _ ih => rw [clockArrival, ih, WithTop.top_add]
            exact hstep m j₀.isLt
          have : (⊤ : WithTop ℝ) ≤ (T : WithTop ℝ) := htopm ▸ hz.2.2.1
          exact (WithTop.coe_lt_top T).not_ge this
        simp [hfalse]
      rw [hzero_inner, hzero_q, mul_zero, zero_mul]
  rw [← Finset.sum_filter_add_sum_filter_not univ
    (fun x : Fin (m + 1) → A => x 0 = k ∧ ∀ j : Fin m, x j.castSucc ≠ x j.succ)]
  have hzero_other : ∑ x ∈ univ.filter (fun x : Fin (m + 1) → A =>
      ¬ (x 0 = k ∧ ∀ j : Fin m, x j.castSucc ≠ x j.succ)), μX.real {x} * innerFn x = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    have hnot := (Finset.mem_filter.mp hx).2
    by_cases hx0 : x 0 = k
    · have hex : ∃ j : Fin m, x j.castSucc = x j.succ := by
        by_contra hall
        push Not at hall
        exact hnot ⟨hx0, hall⟩
      obtain ⟨j₀, hj₀⟩ := hex
      by_cases hr0 : R.rate (x j₀.castSucc) = 0
      · have hzero_inner : innerFn x = 0 := by
          unfold innerFn
          have hfalse : ∀ z : ℝ × (Fin m → ℝ), ¬ finCond x z.1 z.2 := fun z hz => by
            have hr0' : R.rate (x ⟨j₀.val, Nat.lt_succ_of_lt j₀.isLt⟩) = 0 := hr0
            have htop1 : clockArrival (fun i => if hi : i < m then
                exponentialHold (R.rate (x ⟨i, Nat.lt_succ_of_lt hi⟩)) (z.2 ⟨i, hi⟩)
                else exponentialHold (R.rate (x (Fin.last m))) z.1) (j₀.val + 1) = ⊤ := by
              rw [clockArrival]
              simp only [j₀.isLt, ↓reduceDIte, exponentialHold, hr0', ↓reduceIte, WithTop.add_top]
            have htopm : clockArrival (fun i => if hi : i < m then
                exponentialHold (R.rate (x ⟨i, Nat.lt_succ_of_lt hi⟩)) (z.2 ⟨i, hi⟩)
                else exponentialHold (R.rate (x (Fin.last m))) z.1) m = ⊤ := by
              have hstep (r : ℕ) (hr : j₀.val + 1 ≤ r) :
                  clockArrival (fun i => if hi : i < m then
                    exponentialHold (R.rate (x ⟨i, Nat.lt_succ_of_lt hi⟩)) (z.2 ⟨i, hi⟩)
                    else exponentialHold (R.rate (x (Fin.last m))) z.1) r = ⊤ := by
                induction r, hr using Nat.le_induction with
                | base => exact htop1
                | succ r _ ih => rw [clockArrival, ih, WithTop.top_add]
              exact hstep m j₀.isLt
            have : (⊤ : WithTop ℝ) ≤ (T : WithTop ℝ) := htopm ▸ hz.2.2.1
            exact (WithTop.coe_lt_top T).not_ge this
          simp [hfalse]
        rw [hzero_inner, mul_zero]
      · have hzero_p : μX.real {x} = 0 := by
          rw [skeleton_pathLaw_singleton R k m x, ite_eq_left hx0]
          refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
          rw [RateChain.jumpChain_P, RateChain.jumpMatrix, ite_eq_right hr0, ite_eq_left hj₀]
        rw [hzero_p, zero_mul]
    · have hzero_p : μX.real {x} = 0 := by
        rw [skeleton_pathLaw_singleton R k m x, ite_eq_right hx0]
      rw [hzero_p, zero_mul]
  rw [hzero_other, add_zero]
  apply sum_congr rfl
  intro x hx
  have hx' := (Finset.mem_filter.mp hx).2
  exact hinner_eval x hx'.1 hx'.2

private theorem telescoping_fin_sum {m : ℕ} (Φ : A → ℝ) (x : Fin (m + 1) → A) :
    ∑ j : Fin m, (Φ (x j.succ) - Φ (x j.castSucc)) = Φ (x (Fin.last m)) - Φ (x 0) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp_rw [Fin.succ_castSucc]
    rw [ih (fun i => x i.castSucc)]
    have h0 : (0 : Fin (m + 1)).castSucc = (0 : Fin (m + 2)) := Fin.castSucc_zero
    have hlast : (Fin.last m).succ = Fin.last (m + 1) := Fin.succ_last m
    rw [h0, hlast]
    ring

private def occTimeRange [Fintype A] (R : RateChain A) (p : (ℕ → A) × (ℕ → ℝ))
    (m : ℕ) (T : ℝ) (f : A → ℝ) : ℝ :=
  (∑ i ∈ range m, f (p.1 i) * (p.2 i / R.rate (p.1 i))) +
    f (p.1 m) * (T - ∑ i ∈ range m, p.2 i / R.rate (p.1 i))

private theorem occTimeRange_eq_occTime [Fintype A] (R : RateChain A) (p : (ℕ → A) × (ℕ → ℝ))
    (m : ℕ) (T : ℝ) (f : A → ℝ) :
    occTimeRange R p m T f =
      occTime (fun i : Fin (m + 1) => p.1 i.val)
        (fun j : Fin m => p.2 j.val / R.rate (p.1 j.val)) T f := by
  dsimp only [occTimeRange, occTime, Fin.val_castSucc, Fin.val_last]
  rw [← Fin.sum_univ_eq_sum_range (fun i => f (p.1 i) * (p.2 i / R.rate (p.1 i))) m,
    ← Fin.sum_univ_eq_sum_range (fun i => p.2 i / R.rate (p.1 i)) m]

private theorem measurable_occTimeRange [Fintype A] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (R : RateChain A) (m : ℕ) (T : ℝ) (f : A → ℝ) :
    Measurable (fun p : (ℕ → A) × (ℕ → ℝ) => occTimeRange R p m T f) := by
  unfold occTimeRange
  refine (Finset.measurable_sum _ fun i _ => ?_).add ?_
  · exact ((Measurable.of_discrete (f := f)).comp
      ((measurable_pi_apply i).comp measurable_fst)).mul
      (((measurable_pi_apply i).comp measurable_snd).div
        ((Measurable.of_discrete (f := R.rate)).comp
          ((measurable_pi_apply i).comp measurable_fst)))
  · exact ((Measurable.of_discrete (f := f)).comp
      ((measurable_pi_apply m).comp measurable_fst)).mul
      (measurable_const.sub (Finset.measurable_sum _ fun i _ =>
        ((measurable_pi_apply i).comp measurable_snd).div
          ((Measurable.of_discrete (f := R.rate)).comp
            ((measurable_pi_apply i).comp measurable_fst))))

private theorem measurable_comp_prod {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ]
    {h : β × γ → δ} {f : α → β} {g : α → γ}
    (hh : Measurable h) (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => h (f x, g x)) :=
  hh.comp (hf.prodMk hg)

private theorem aeStronglyMeasurable_girsanov_exp [Fintype A] [DecidableEq A]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    {E : Type*} [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {T : ℝ} (hT : 0 < T) [MeasurableSpace (D T E)] [BorelSpace (D T E)]
    (R₀ : RateChain A) (k : A) (label : A → E) (F : D T E → ℝ) (hFm : Measurable F)
    (Φ g : A → ℝ) :
    AEStronglyMeasurable (fun p : (ℕ → A) × (ℕ → ℝ) =>
      F (R₀.uncappedJumpHoldPath hT label p) *
        Real.exp (Φ (R₀.globalPath ⟨T, hT.le⟩ p) - Φ k -
          ∫ u in (0 : ℝ)..T, g (R₀.globalPath u.toNNReal p))) (R₀.jumpHoldLaw k) := by
  let Hpiece : ℕ × ((ℕ → A) × (ℕ → ℝ)) → ℝ := fun z =>
    F (R₀.uncappedJumpHoldPath hT label z.2) *
      Real.exp (Φ (z.2.1 z.1) - Φ k - occTimeRange R₀ z.2 z.1 T g)
  have hpiece : Measurable Hpiece := by
    apply measurable_from_prod_countable_right
    intro m
    refine (hFm.comp (R₀.measurable_uncappedJumpHoldPath hT label)).mul
      (Real.measurable_exp.comp ?_)
    have hm1 : Measurable (fun p : (ℕ → A) × (ℕ → ℝ) => Φ (p.1 m)) :=
      (Measurable.of_discrete (f := Φ)).comp ((measurable_pi_apply m).comp measurable_fst)
    exact (hm1.sub measurable_const).sub (measurable_occTimeRange R₀ m T g)
  have hMeas : Measurable (fun p : (ℕ → A) × (ℕ → ℝ) => Hpiece (R₀.horizonJumpCap T p, p)) :=
    measurable_comp_prod hpiece (R₀.measurable_horizonJumpCap T) measurable_id
  refine hMeas.aestronglyMeasurable.congr ?_
  filter_upwards [ae_mem_iUnion_jumpCountSet R₀ k hT,
    R₀.ae_globalPath_eq_bounded k,
    R₀.ae_uncappedJumpHoldPath_observation k hT id] with p hp hglob hobs
  obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hp
  have hcap := horizonJumpCap_eq_of_mem hm
  have hT_eq : R₀.globalPath ⟨T, hT.le⟩ p = p.1 m := by
    rw [hglob hT ⟨T, hT.le⟩ le_rfl]
    obtain ⟨_, _, huniq⟩ := hobs ⟨T, hT.le, le_rfl⟩
    exact huniq (p.1 m) ⟨m, hm.2.1, hm.2.2, rfl⟩
  have hint_eq := integral_globalPath_eq_occTime hT hm (fun t ht => hglob hT t ht) hobs g
  dsimp only [Hpiece]
  rw [hcap, hT_eq, hint_eq, occTimeRange_eq_occTime]

private theorem integrable_girsanov_exp [Fintype A] [DecidableEq A]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    {E : Type*} [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {T : ℝ} (hT : 0 < T) [MeasurableSpace (D T E)] [BorelSpace (D T E)]
    (R₀ : RateChain A) (k : A) (label : A → E) (F : D T E → ℝ) (hFm : Measurable F)
    (BF : ℝ) (hFb : ∀ w, ‖F w‖ ≤ BF) (Φ g : A → ℝ) :
    Integrable (fun p : (ℕ → A) × (ℕ → ℝ) =>
      F (R₀.uncappedJumpHoldPath hT label p) *
        Real.exp (Φ (R₀.globalPath ⟨T, hT.le⟩ p) - Φ k -
          ∫ u in (0 : ℝ)..T, g (R₀.globalPath u.toNNReal p))) (R₀.jumpHoldLaw k) := by
  let BΦ : ℝ := ∑ a : A, |Φ a|
  let Br : ℝ := ∑ a : A, |g a|
  have hBΦ (a : A) : |Φ a| ≤ BΦ :=
    Finset.single_le_sum (fun b _ => abs_nonneg (Φ b)) (Finset.mem_univ a)
  have hBr (a : A) : |g a| ≤ Br :=
    Finset.single_le_sum (fun b _ => abs_nonneg (g b)) (Finset.mem_univ a)
  refine Integrable.of_bound
    (aeStronglyMeasurable_girsanov_exp hT R₀ k label F hFm Φ g)
    (max BF 0 * Real.exp (2 * BΦ + T * Br)) ?_
  filter_upwards [ae_mem_iUnion_jumpCountSet R₀ k hT,
    R₀.ae_globalPath_eq_bounded k,
    R₀.ae_uncappedJumpHoldPath_observation k hT id] with p hp hglob hobs
  obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hp
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine mul_le_mul ((hFb _).trans (le_max_left BF 0)) ?_ (Real.exp_pos _).le (le_max_right BF 0)
  apply Real.exp_le_exp.mpr
  have hint_eq := integral_globalPath_eq_occTime hT hm (fun t ht => hglob hT t ht) hobs g
  rw [hint_eq]
  have hhr : ∀ j < m, 0 < R₀.rate (p.1 j) := fun j hj =>
    rate_pos_of_holdArrival_le (fun i => hm.1 i.val) hm.2.1 hj
  have hsum_le : ∑ j : Fin m, p.2 j.val / R₀.rate (p.1 j.val) ≤ T := by
    have h1 := holdArrival_eq_coe_sum (fun j hj => (hhr j hj).ne') (k := m) le_rfl
    have h2 := WithTop.coe_le_coe.mp (h1 ▸ hm.2.1)
    rwa [Fin.sum_univ_eq_sum_range (fun i => p.2 i / R₀.rate (p.1 i)) m]
  have hocc_le : |occTime (fun i : Fin (m + 1) => p.1 i.val)
      (fun j : Fin m => p.2 j.val / R₀.rate (p.1 j.val)) T g| ≤ T * Br := by
    unfold occTime
    have hrem : 0 ≤ T - ∑ j : Fin m, p.2 j.val / R₀.rate (p.1 j.val) := sub_nonneg.mpr hsum_le
    calc
      _ ≤ |∑ j : Fin m, g (p.1 j.val) * (p.2 j.val / R₀.rate (p.1 j.val))| +
          |g (p.1 m) * (T - ∑ j : Fin m, p.2 j.val / R₀.rate (p.1 j.val))| :=
        abs_add_le _ _
      _ ≤ (∑ j : Fin m, |g (p.1 j.val) * (p.2 j.val / R₀.rate (p.1 j.val))|) +
          Br * (T - ∑ j : Fin m, p.2 j.val / R₀.rate (p.1 j.val)) := by
        apply add_le_add (abs_sum_le_sum_abs _ _)
        rw [abs_mul, abs_of_nonneg hrem]
        exact mul_le_mul_of_nonneg_right (hBr _) hrem
      _ ≤ (∑ j : Fin m, Br * (p.2 j.val / R₀.rate (p.1 j.val))) +
          Br * (T - ∑ j : Fin m, p.2 j.val / R₀.rate (p.1 j.val)) := by
        gcongr with j _
        have hpos : 0 < p.2 j.val / R₀.rate (p.1 j.val) :=
          div_pos (hm.1 j.val) (hhr j.val j.isLt)
        rw [abs_mul, abs_of_pos hpos]
        exact mul_le_mul_of_nonneg_right (hBr _) hpos.le
      _ = T * Br := by rw [← Finset.mul_sum]; ring
  have h1 : Φ (R₀.globalPath ⟨T, hT.le⟩ p) - Φ k ≤ 2 * BΦ := by
    have ha := le_abs_self (Φ (R₀.globalPath ⟨T, hT.le⟩ p))
    have hb := neg_le_abs (Φ k)
    linarith [hBΦ (R₀.globalPath ⟨T, hT.le⟩ p), hBΦ k]
  linarith [neg_le_abs (occTime (fun i : Fin (m + 1) => p.1 i.val)
    (fun j : Fin m => p.2 j.val / R₀.rate (p.1 j.val)) T g)]

private theorem rateChain_girsanov_jumpCount_slice [Fintype A] [DecidableEq A]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    {E : Type*} [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {T : ℝ} (hT : 0 < T) [MeasurableSpace (D T E)] [BorelSpace (D T E)]
    (R₀ R₁ : RateChain A) (Φ : A → ℝ)
    (hTilt : ∀ x y, x ≠ y → R₁.Q x y = Real.exp (Φ y - Φ x) * R₀.Q x y)
    (k : A) (label : A → E) (F : D T E → ℝ) (hFm : Measurable F)
    (BF : ℝ) (hFb : ∀ w, ‖F w‖ ≤ BF) (m : ℕ) :
    ∫ p in jumpCountSet R₁ T m, F (R₁.uncappedJumpHoldPath hT label p) ∂(R₁.jumpHoldLaw k) =
      ∫ p in jumpCountSet R₀ T m, F (R₀.uncappedJumpHoldPath hT label p) *
        Real.exp (Φ (R₀.globalPath ⟨T, hT.le⟩ p) - Φ k -
          ∫ u in (0 : ℝ)..T, (R₁.rate (R₀.globalPath u.toNNReal p) -
            R₀.rate (R₀.globalPath u.toNNReal p))) ∂(R₀.jumpHoldLaw k) := by
  let gRate : A → ℝ := fun a => R₁.rate a - R₀.rate a
  let BΦ : ℝ := ∑ a : A, |Φ a|
  let Br : ℝ := ∑ a : A, |gRate a|
  have hBΦ (a : A) : |Φ a| ≤ BΦ :=
    Finset.single_le_sum (fun b _ => abs_nonneg (Φ b)) (Finset.mem_univ a)
  have hBr (a : A) : |gRate a| ≤ Br :=
    Finset.single_le_sum (fun b _ => abs_nonneg (gRate b)) (Finset.mem_univ a)
  let G₁ : (Fin (m + 1) → A) → (Fin m → ℝ) → ℝ := fun x h => F (stepPath hT label x h)
  let G₀ : (Fin (m + 1) → A) → (Fin m → ℝ) → ℝ := fun x =>
    (Simplex m T).indicator fun h =>
      F (stepPath hT label x h) * Real.exp (Φ (x (Fin.last m)) - Φ k - occTime x h T gRate)
  have hG₁_eq :
      ∫ p in jumpCountSet R₁ T m, F (R₁.uncappedJumpHoldPath hT label p) ∂(R₁.jumpHoldLaw k) =
      ∫ p in jumpCountSet R₁ T m,
        G₁ (fun i : Fin (m + 1) => p.1 i.val)
          (fun j : Fin m => p.2 j.val / R₁.rate (p.1 j.val)) ∂(R₁.jumpHoldLaw k) := by
    apply setIntegral_congr_fun (measurableSet_jumpCountSet R₁ T m)
    intro p hp
    dsimp only [G₁]
    rw [uncappedJumpHoldPath_eq_stepPath hT label hp]
  have hG₀_eq :
      ∫ p in jumpCountSet R₀ T m, F (R₀.uncappedJumpHoldPath hT label p) *
        Real.exp (Φ (R₀.globalPath ⟨T, hT.le⟩ p) - Φ k -
          ∫ u in (0 : ℝ)..T, gRate (R₀.globalPath u.toNNReal p)) ∂(R₀.jumpHoldLaw k) =
      ∫ p in jumpCountSet R₀ T m,
        G₀ (fun i : Fin (m + 1) => p.1 i.val)
          (fun j : Fin m => p.2 j.val / R₀.rate (p.1 j.val)) ∂(R₀.jumpHoldLaw k) := by
    refine setIntegral_congr_ae (measurableSet_jumpCountSet R₀ T m) ?_
    filter_upwards [R₀.ae_globalPath_eq_bounded k,
      R₀.ae_uncappedJumpHoldPath_observation k hT id] with p hglob hobs hp
    have hhr : ∀ j < m, 0 < R₀.rate (p.1 j) := fun j hj =>
      rate_pos_of_holdArrival_le (fun i => hp.1 i.val) hp.2.1 hj
    have hmem : (fun j : Fin m => p.2 j.val / R₀.rate (p.1 j.val)) ∈ Simplex m T := by
      refine ⟨fun j => div_pos (hp.1 j.val) (hhr j.val j.isLt), ?_⟩
      have h1 := holdArrival_eq_coe_sum (fun j hj => (hhr j hj).ne') (k := m) le_rfl
      have h2 := WithTop.coe_le_coe.mp (h1 ▸ hp.2.1)
      rwa [Fin.sum_univ_eq_sum_range (fun i => p.2 i / R₀.rate (p.1 i)) m]
    have hT_eq : R₀.globalPath ⟨T, hT.le⟩ p = p.1 m := by
      rw [hglob hT ⟨T, hT.le⟩ le_rfl]
      obtain ⟨_, _, huniq⟩ := hobs ⟨T, hT.le, le_rfl⟩
      exact huniq (p.1 m) ⟨m, hp.2.1, hp.2.2, rfl⟩
    have hint_eq := integral_globalPath_eq_occTime hT hp (fun t ht => hglob hT t ht) hobs gRate
    dsimp only [G₀]
    rw [Set.indicator_of_mem hmem, uncappedJumpHoldPath_eq_stepPath hT label hp, hT_eq, hint_eq]
    rfl
  have hG₀_m (x : Fin (m + 1) → A) : Measurable (G₀ x) := by
    refine Measurable.indicator ?_ (measurableSet_simplex m T)
    refine (hFm.comp (measurable_stepPath hT label x)).mul (Real.measurable_exp.comp ?_)
    refine measurable_const.sub ?_
    unfold occTime
    exact (Finset.measurable_sum _ fun j _ =>
      measurable_const.mul (measurable_pi_apply j)).add
      (measurable_const.mul (measurable_const.sub
        (Finset.measurable_sum _ fun j _ => measurable_pi_apply j)))
  have hG₀_b (x : Fin (m + 1) → A) (h : Fin m → ℝ) :
      ‖G₀ x h‖ ≤ max BF 0 * Real.exp (2 * BΦ + T * Br) := by
    by_cases hh : h ∈ Simplex m T
    · dsimp only [G₀]
      rw [Set.indicator_of_mem hh, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      refine mul_le_mul ((hFb _).trans (le_max_left BF 0)) ?_
        (Real.exp_pos _).le (le_max_right BF 0)
      apply Real.exp_le_exp.mpr
      have hrem : 0 ≤ T - ∑ j : Fin m, h j := sub_nonneg.mpr hh.2
      have hocc_le : |occTime x h T gRate| ≤ T * Br := by
        unfold occTime
        calc
          _ ≤ |∑ j : Fin m, gRate (x j.castSucc) * h j| +
              |gRate (x (Fin.last m)) * (T - ∑ j : Fin m, h j)| := abs_add_le _ _
          _ ≤ (∑ j : Fin m, |gRate (x j.castSucc) * h j|) + Br * (T - ∑ j : Fin m, h j) := by
            apply add_le_add (abs_sum_le_sum_abs _ _)
            rw [abs_mul, abs_of_nonneg hrem]
            exact mul_le_mul_of_nonneg_right (hBr _) hrem
          _ ≤ (∑ j : Fin m, Br * h j) + Br * (T - ∑ j : Fin m, h j) := by
            gcongr with j _
            rw [abs_mul, abs_of_pos (hh.1 j)]
            exact mul_le_mul_of_nonneg_right (hBr _) (hh.1 j).le
          _ = T * Br := by rw [← Finset.mul_sum]; ring
      have h1 : Φ (x (Fin.last m)) - Φ k ≤ 2 * BΦ := by
        linarith [le_abs_self (Φ (x (Fin.last m))), neg_le_abs (Φ k), hBΦ (x (Fin.last m)), hBΦ k]
      linarith [neg_le_abs (occTime x h T gRate)]
    · dsimp only [G₀]
      rw [Set.indicator_of_notMem hh, norm_zero]
      exact mul_nonneg (le_max_right BF 0) (Real.exp_pos _).le
  change _ = ∫ p in jumpCountSet R₀ T m, F (R₀.uncappedJumpHoldPath hT label p) *
    Real.exp (Φ (R₀.globalPath ⟨T, hT.le⟩ p) - Φ k -
      ∫ u in (0 : ℝ)..T, gRate (R₀.globalPath u.toNNReal p)) ∂(R₀.jumpHoldLaw k)
  rw [hG₁_eq, hG₀_eq,
    rateChain_jumpCount_integral_eq R₁ k m hT G₁
      (fun x => hFm.comp (measurable_stepPath hT label x)) BF (fun x h => hFb _),
    rateChain_jumpCount_integral_eq R₀ k m hT G₀ hG₀_m _ hG₀_b]
  apply sum_congr rfl
  intro x hx
  obtain ⟨hx0, hne⟩ := (Finset.mem_filter.mp hx).2
  have hprod_tilt : ∏ j : Fin m, R₁.Q (x j.castSucc) (x j.succ) =
      Real.exp (Φ (x (Fin.last m)) - Φ k) * ∏ j : Fin m, R₀.Q (x j.castSucc) (x j.succ) := by
    have hterm (j : Fin m) : R₁.Q (x j.castSucc) (x j.succ) =
        Real.exp (Φ (x j.succ) - Φ (x j.castSucc)) * R₀.Q (x j.castSucc) (x j.succ) :=
      hTilt _ _ (hne j)
    simp_rw [hterm, Finset.prod_mul_distrib, ← Real.exp_sum, telescoping_fin_sum Φ x, hx0]
  rw [hprod_tilt, mul_assoc, mul_comm (Real.exp (Φ (x (Fin.last m)) - Φ k)), mul_assoc]
  congr 1
  rw [mul_comm, ← integral_const_mul]
  apply setIntegral_congr_fun (measurableSet_simplex m T)
  intro h hh
  dsimp only [G₁, G₀]
  rw [Set.indicator_of_mem hh]
  have hocc_sub : occTime x h T gRate = occTime x h T R₁.rate - occTime x h T R₀.rate := by
    unfold occTime gRate
    simp only [sub_mul, Finset.sum_sub_distrib]
    ring
  rw [hocc_sub]
  calc
    Real.exp (Φ (x (Fin.last m)) - Φ k) *
        (F (stepPath hT label x h) * Real.exp (-occTime x h T R₁.rate))
      = F (stepPath hT label x h) *
          (Real.exp (Φ (x (Fin.last m)) - Φ k) * Real.exp (-occTime x h T R₁.rate)) := by ring
    _ = F (stepPath hT label x h) *
          (Real.exp (Φ (x (Fin.last m)) - Φ k - (occTime x h T R₁.rate - occTime x h T R₀.rate)) *
            Real.exp (-occTime x h T R₀.rate)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 2; ring
    _ = F (stepPath hT label x h) *
          Real.exp (Φ (x (Fin.last m)) - Φ k - (occTime x h T R₁.rate - occTime x h T R₀.rate)) *
            Real.exp (-occTime x h T R₀.rate) := by ring

/-- Source: ethier_kurtz1986, ch. 4, sec. 2, pp. 161–169. -/
theorem rateChain_girsanov_integral_eq [Fintype A] [DecidableEq A] [TopologicalSpace A]
    [DiscreteTopology A] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    {E : Type*} [MetricSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {T : ℝ} (hT : 0 < T) [MeasurableSpace (D T E)] [BorelSpace (D T E)]
    (R₀ R₁ : RateChain A) (Φ : A → ℝ)
    (hTilt : ∀ x y, x ≠ y → R₁.Q x y = Real.exp (Φ y - Φ x) * R₀.Q x y)
    (k : A) (label : A → E) (F : D T E → ℝ) (hFm : Measurable F)
    (BF : ℝ) (hFb : ∀ w, ‖F w‖ ≤ BF) :
    ∫ p, F (R₁.uncappedJumpHoldPath hT label p) ∂(R₁.jumpHoldLaw k) =
      ∫ p, F (R₀.uncappedJumpHoldPath hT label p) *
        Real.exp (Φ (R₀.globalPath ⟨T, hT.le⟩ p) - Φ k -
          ∫ u in (0 : ℝ)..T, (R₁.rate (R₀.globalPath u.toNNReal p) -
            R₀.rate (R₀.globalPath u.toNNReal p))) ∂(R₀.jumpHoldLaw k) := by
  have hInt1 : Integrable (fun p => F (R₁.uncappedJumpHoldPath hT label p)) (R₁.jumpHoldLaw k) :=
    Integrable.of_bound
      (hFm.comp (R₁.measurable_uncappedJumpHoldPath hT label)).aestronglyMeasurable
      (max BF 0) (Eventually.of_forall fun p => (hFb _).trans (le_max_left BF 0))
  have hInt0 := integrable_girsanov_exp hT R₀ k label F hFm BF hFb Φ
    (fun a => R₁.rate a - R₀.rate a)
  have huniv1 : (⋃ m : ℕ, jumpCountSet R₁ T m) =ᵐ[R₁.jumpHoldLaw k] Set.univ := by
    filter_upwards [ae_mem_iUnion_jumpCountSet R₁ k hT] with p hp; simp [hp]
  have huniv0 : (⋃ m : ℕ, jumpCountSet R₀ T m) =ᵐ[R₀.jumpHoldLaw k] Set.univ := by
    filter_upwards [ae_mem_iUnion_jumpCountSet R₀ k hT] with p hp; simp [hp]
  have hL : ∫ p, F (R₁.uncappedJumpHoldPath hT label p) ∂(R₁.jumpHoldLaw k) =
      ∑' m : ℕ, ∫ p in jumpCountSet R₁ T m,
        F (R₁.uncappedJumpHoldPath hT label p) ∂(R₁.jumpHoldLaw k) := by
    rw [← setIntegral_univ (μ := R₁.jumpHoldLaw k), ← setIntegral_congr_set huniv1,
      integral_iUnion (measurableSet_jumpCountSet R₁ T)
        (pairwiseDisjoint_jumpCountSet R₁ T) hInt1.integrableOn]
  have hR : ∫ p, F (R₀.uncappedJumpHoldPath hT label p) *
        Real.exp (Φ (R₀.globalPath ⟨T, hT.le⟩ p) - Φ k -
          ∫ u in (0 : ℝ)..T, (R₁.rate (R₀.globalPath u.toNNReal p) -
            R₀.rate (R₀.globalPath u.toNNReal p))) ∂(R₀.jumpHoldLaw k) =
      ∑' m : ℕ, ∫ p in jumpCountSet R₀ T m,
        F (R₀.uncappedJumpHoldPath hT label p) *
          Real.exp (Φ (R₀.globalPath ⟨T, hT.le⟩ p) - Φ k -
            ∫ u in (0 : ℝ)..T, (R₁.rate (R₀.globalPath u.toNNReal p) -
              R₀.rate (R₀.globalPath u.toNNReal p))) ∂(R₀.jumpHoldLaw k) := by
    rw [← setIntegral_univ (μ := R₀.jumpHoldLaw k), ← setIntegral_congr_set huniv0,
      integral_iUnion (measurableSet_jumpCountSet R₀ T)
        (pairwiseDisjoint_jumpCountSet R₀ T) hInt0.integrableOn]
  exact hL.trans ((tsum_congr fun m =>
    rateChain_girsanov_jumpCount_slice hT R₀ R₁ Φ hTilt k label F hFm BF hFb m).trans hR.symm)

end Girsanov

def clampIcc {T : ℝ} (hT : 0 ≤ T) (u : ℝ) : Set.Icc (0 : ℝ) T :=
  ⟨max 0 (min T u), le_max_left _ _, max_le hT (min_le_left _ _)⟩

private theorem continuous_clampIcc {T : ℝ} (hT : 0 ≤ T) : Continuous (clampIcc hT) :=
  (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _

private theorem clampIcc_of_mem {T : ℝ} (hT : 0 ≤ T) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) T) :
    (clampIcc hT u : ℝ) = u := by
  simp [clampIcc, min_eq_right hu.2, max_eq_right hu.1]

private theorem tendsto_aligned_value_gen {T : ℝ} {E ι : Type*} [MetricSpace E]
    {l : Filter ι} {u : ι → D T E} {f : D T E} {σ : ι → TimeChange T}
    (h : Tendsto (fun i => ⨆ t, dist (u i (σ i t)) (f t)) l (𝓝 0))
    (s : Set.Icc (0 : ℝ) T) :
    Tendsto (fun i => u i (σ i s)) l (𝓝 (f s)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) h
  have hb : BddAbove (Set.range fun t => dist (u i (σ i t)) (f t)) := by
    simpa only [dist_comm] using bddAbove_range_dist f (u i) (σ i)
  exact le_ciSup hb s

private theorem tendsto_aligned_time_gen {T : ℝ} {ι : Type*} {l : Filter ι}
    {σ : ι → TimeChange T}
    (h : Tendsto (fun i => ⨆ t, |((σ i t : ℝ)) - t|) l (𝓝 0))
    (s : Set.Icc (0 : ℝ) T) :
    Tendsto (fun i => (σ i s : ℝ)) l (𝓝 (s : ℝ)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [Real.dist_eq]
  refine squeeze_zero (fun _ => abs_nonneg _) (fun i => ?_) h
  have hT : 0 ≤ T := s.property.1.trans s.property.2
  have hb : BddAbove (Set.range fun t : Set.Icc (0 : ℝ) T => |((σ i t : ℝ)) - t|) := by
    refine ⟨T, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact TimeChange.abs_sub_le (σ i) hT t
  exact le_ciSup hb s

private theorem continuous_skorokhod_eval_zero {T : ℝ} {E : Type*} [MetricSpace E] (hT : 0 ≤ T) :
    Continuous (fun f : D T E => f ⟨0, le_rfl, hT⟩) := by
  apply continuous_iff_continuousAt.mpr
  intro f
  obtain ⟨σ, _, hv⟩ := tendsto_iff_exists_timeChange.mp
    (tendsto_id : Tendsto (id : D T E → D T E) (𝓝 f) (𝓝 f))
  simpa only [ContinuousAt, TimeChange.apply_zero _ hT, id_eq] using
    tendsto_aligned_value_gen hv ⟨0, le_rfl, hT⟩

omit [DecidableEq S] in
private theorem isOpen_skorokhod_occurs_cube {T : ℝ} (a b : ℝ) {U : Set (Cube S)} (hU : IsOpen U) :
    IsOpen {f : D T (Cube S) | ∃ s : Set.Icc (0 : ℝ) T, a < (s : ℝ) ∧ (s : ℝ) < b ∧ f s ∈ U} := by
  apply isOpen_iff_mem_nhds.mpr
  intro f hf
  obtain ⟨s, ha, hb, hx⟩ := hf
  obtain ⟨σ, ht, hv⟩ := tendsto_iff_exists_timeChange.mp
    (tendsto_id : Tendsto (id : D T (Cube S) → D T (Cube S)) (𝓝 f) (𝓝 f))
  have htime := tendsto_aligned_time_gen ht s
  have hval := tendsto_aligned_value_gen hv s
  filter_upwards [htime.eventually_const_lt ha, htime.eventually_lt_const hb,
    hval.eventually (hU.mem_nhds hx)] with g hga hgb hg
  exact ⟨σ g s, hga, hgb, hg⟩

omit [DecidableEq S] in
private theorem measurable_skorokhod_eval_cube {T : ℝ}
    [MeasurableSpace (D T (Cube S))] [BorelSpace (D T (Cube S))]
    (g : Cube S → ℝ) (hg : Continuous g) (t : Set.Icc (0 : ℝ) T) :
    Measurable (fun f : D T (Cube S) => g (f t)) := by
  rcases t.property.2.lt_or_eq with ht | ht
  · apply measurable_of_Iic
    intro c
    have hset : (fun f : D T (Cube S) => g (f t)) ⁻¹' Set.Iic c =
        ⋂ n : ℕ, ⋂ k : ℕ, {f : D T (Cube S) | ∃ s : Set.Icc (0 : ℝ) T,
          (t : ℝ) < (s : ℝ) ∧ (s : ℝ) < (t : ℝ) + 1 / ((k : ℝ) + 1) ∧
            f s ∈ g ⁻¹' Set.Iio (c + 1 / ((n : ℝ) + 1))} := by
      ext f
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_Iio]
      constructor
      · intro hfc n k
        have hrc : ContinuousWithinAt (fun s => g (f s)) (Set.Ioi t) t :=
          (hg.continuousAt.comp_continuousWithinAt ((isCadlag f).isRightContinuous t))
        have hpos_n : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        have hlt : g (f t) < c + 1 / ((n : ℝ) + 1) := by linarith
        obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp
          (hrc.eventually (isOpen_Iio.mem_nhds hlt))
        let δ := min ε (min (T - (t : ℝ)) (1 / ((k : ℝ) + 1)))
        have hδ : 0 < δ := lt_min hε (lt_min (sub_pos.mpr ht) (by positivity))
        have hδε : δ ≤ ε := min_le_left _ _
        have hδT : δ ≤ T - (t : ℝ) := (min_le_right _ _).trans (min_le_left _ _)
        have hδk : δ ≤ 1 / ((k : ℝ) + 1) := (min_le_right _ _).trans (min_le_right _ _)
        let s : Set.Icc (0 : ℝ) T :=
          ⟨(t : ℝ) + δ / 2, by constructor <;> linarith [t.property.1]⟩
        have hs1 : (t : ℝ) < (s : ℝ) := by dsimp [s]; linarith
        have hs2 : (s : ℝ) < (t : ℝ) + 1 / ((k : ℝ) + 1) := by dsimp [s]; linarith
        refine ⟨s, hs1, hs2, hball ⟨?_, hs1⟩⟩
        change dist s t < ε
        rw [Subtype.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr hs1)]
        dsimp [s]; linarith
      · intro hall
        apply le_of_forall_pos_le_add
        intro η hη
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hη
        have hle_n : g (f t) ≤ c + 1 / ((n : ℝ) + 1) := by
          by_contra hgt
          push Not at hgt
          have hrc : ContinuousWithinAt (fun s => g (f s)) (Set.Ioi t) t :=
            (hg.continuousAt.comp_continuousWithinAt ((isCadlag f).isRightContinuous t))
          obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp
            (hrc.eventually (isOpen_Ioi.mem_nhds hgt))
          obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
          obtain ⟨s, hs1, hs2, hgs⟩ := hall n k
          have hs_mem : s ∈ Metric.ball t ε ∩ Set.Ioi t := by
            refine ⟨?_, hs1⟩
            change dist s t < ε
            rw [Subtype.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr hs1)]
            linarith
          exact (not_lt_of_ge hgs.le) (hball hs_mem)
        linarith
    rw [hset]
    exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun k =>
      (isOpen_skorokhod_occurs_cube _ _ (isOpen_Iio.preimage hg)).measurableSet
  · have hT : 0 ≤ T := t.property.1.trans t.property.2
    have htop : t = ⟨T, hT, le_rfl⟩ := Subtype.ext ht
    rw [htop]
    exact (hg.comp (continuous_skorokhod_eval_top hT)).measurable

omit [DecidableEq S] in
private theorem measurable_skorokhod_jointEval_cube {T : ℝ} (hT : 0 ≤ T)
    [MeasurableSpace (D T (Cube S))] [BorelSpace (D T (Cube S))]
    (g : Cube S → ℝ) (hg : Continuous g) :
    Measurable (fun z : D T (Cube S) × Set.Icc (0 : ℝ) T => g (z.1 z.2)) := by
  let G (n : ℕ) (z : D T (Cube S) × Set.Icc (0 : ℝ) T) :=
    g (z.1 (dyadicGridTime hT n (dyadicTimeIndex n z.2)))
  have hG (n : ℕ) : Measurable (G n) := by
    let e (z : D T (Cube S) × Fin (⌈T * (2 : ℝ) ^ n⌉₊ + 1)) :=
      g (z.1 (dyadicGridTime hT n z.2))
    have he : Measurable e := by
      apply measurable_from_prod_countable_left
      intro k
      exact measurable_skorokhod_eval_cube g hg (dyadicGridTime hT n k)
    exact he.comp (measurable_fst.prodMk ((measurable_dyadicTimeIndex n).comp measurable_snd))
  refine measurable_of_tendsto_metrizable hG (tendsto_pi_nhds.mpr fun z => ?_)
  have hr := (isCadlag z.1).isRightContinuous z.2
  have hrc : ContinuousWithinAt (fun s => g (z.1 s)) (Set.Ioi z.2) z.2 :=
    hg.continuousAt.comp_continuousWithinAt hr
  exact (continuousWithinAt_Ioi_iff_Ici.mp hrc).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨tendsto_dyadicGridTime_index hT z.2,
      .of_forall fun n => dyadicGridTime_index_le hT n z.2⟩)

omit [DecidableEq S] in
private theorem continuous_girsanovDrift (q : S → S → ℝ) (s : S → ℝ) :
    Continuous (girsanovDrift q s) := by
  unfold girsanovDrift
  apply continuous_finsetSum
  intro i _
  refine (continuous_const.mul (continuous_finsetSum _ fun j _ =>
    continuous_const.mul ((continuous_subtype_val.comp (continuous_apply j)).sub
      (continuous_subtype_val.comp (continuous_apply i))))).add ?_
  exact (continuous_const.mul (continuous_subtype_val.comp (continuous_apply i))).mul
    (continuous_const.sub (continuous_subtype_val.comp (continuous_apply i)))

omit [DecidableEq S] in
private theorem girsanovDrift_abs_le (q : S → S → ℝ) (hq : ∀ i j, 0 ≤ q i j) (s : S → ℝ)
    (x : Cube S) :
    |girsanovDrift q s x| ≤ ∑ i, (|s i| * rowRate q i + (s i) ^ 2 / 2) := by
  unfold girsanovDrift
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  have h1 : |s i * ∑ j, q i j * ((x j : ℝ) - (x i : ℝ))| ≤ |s i| * rowRate q i := by
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    unfold rowRate
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_of_nonneg (hq i j)]
    have hdiff : |(x j : ℝ) - (x i : ℝ)| ≤ 1 :=
      abs_le.mpr ⟨by linarith [(x j).property.1, (x i).property.2],
        by linarith [(x j).property.2, (x i).property.1]⟩
    exact mul_le_of_le_one_right (hq i j) hdiff
  have h2 : |(s i) ^ 2 / 2 * (x i : ℝ) * (1 - (x i : ℝ))| ≤ (s i) ^ 2 / 2 := by
    have hnn : 0 ≤ (s i) ^ 2 / 2 * (x i : ℝ) * (1 - (x i : ℝ)) :=
      mul_nonneg (mul_nonneg (by positivity) (x i).property.1) (sub_nonneg.mpr (x i).property.2)
    rw [abs_of_nonneg hnn]
    have hv : (x i : ℝ) * (1 - (x i : ℝ)) ≤ 1 := by
      nlinarith [(x i).property.1, (x i).property.2]
    calc
      (s i) ^ 2 / 2 * (x i : ℝ) * (1 - (x i : ℝ)) =
          (s i) ^ 2 / 2 * ((x i : ℝ) * (1 - (x i : ℝ))) := by ring
      _ ≤ (s i) ^ 2 / 2 * 1 := mul_le_mul_of_nonneg_left hv (by positivity)
      _ = (s i) ^ 2 / 2 := mul_one _
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

omit [DecidableEq S] in
/--
Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131; ethier_kurtz1986, ch. 4, sec. 2, pp. 161–169.
-/
def limitGirsanovLogWeight (q : S → S → ℝ) (s : S → ℝ) {T : ℝ} (hT : 0 < T)
    (w : D T (Cube S)) : ℝ :=
  (∑ i, s i * ((w ⟨T, hT.le, le_rfl⟩ i : ℝ) - (w ⟨0, le_rfl, hT.le⟩ i : ℝ))) -
    ∫ u in (0 : ℝ)..T, girsanovDrift q s (w (clampIcc hT.le u))

omit [DecidableEq S] in
/--
Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131; ethier_kurtz1986, ch. 4, sec. 2, pp. 161–169.
-/
def limitGirsanovWeight (q : S → S → ℝ) (s : S → ℝ) {T : ℝ} (hT : 0 < T)
    (w : D T (Cube S)) : ℝ :=
  Real.exp (limitGirsanovLogWeight q s hT w)

omit [DecidableEq S] in
private theorem intervalIntegrable_girsanovDrift (q : S → S → ℝ) (hq : ∀ i j, 0 ≤ q i j)
    (s : S → ℝ) {T : ℝ} (hT : 0 < T) (w : D T (Cube S)) :
    IntervalIntegrable (fun u => girsanovDrift q s (w (clampIcc hT.le u))) volume 0 T := by
  have hm : Measurable (fun u : ℝ => girsanovDrift q s (w (clampIcc hT.le u))) := by
    let G (n : ℕ) (u : ℝ) : ℝ :=
      girsanovDrift q s (w (dyadicGridTime hT.le n (dyadicTimeIndex n (clampIcc hT.le u))))
    have hG (n : ℕ) : Measurable (G n) :=
      (Measurable.of_discrete (f := fun k => girsanovDrift q s (w (dyadicGridTime hT.le n k)))).comp
        ((measurable_dyadicTimeIndex n).comp (continuous_clampIcc hT.le).measurable)
    refine measurable_of_tendsto_metrizable hG (tendsto_pi_nhds.mpr fun u => ?_)
    have hr := (isCadlag w).isRightContinuous (clampIcc hT.le u)
    have hrc : ContinuousWithinAt (fun t => girsanovDrift q s (w t))
        (Set.Ioi (clampIcc hT.le u)) (clampIcc hT.le u) :=
      (continuous_girsanovDrift q s).continuousAt.comp_continuousWithinAt hr
    exact (continuousWithinAt_Ioi_iff_Ici.mp hrc).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨tendsto_dyadicGridTime_index hT.le (clampIcc hT.le u),
        .of_forall fun n => dyadicGridTime_index_le hT.le n (clampIcc hT.le u)⟩)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
  have _ : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) T)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  refine Integrable.of_bound hm.aestronglyMeasurable
    (∑ i, (|s i| * rowRate q i + (s i) ^ 2 / 2)) (Eventually.of_forall fun u => ?_)
  rw [Real.norm_eq_abs]
  exact girsanovDrift_abs_le q hq s _

omit [DecidableEq S] in
theorem limitGirsanovLogWeight_abs_le (q : S → S → ℝ) (hq : ∀ i j, 0 ≤ q i j)
    (s : S → ℝ) {T : ℝ} (hT : 0 < T) (w : D T (Cube S)) :
    |limitGirsanovLogWeight q s hT w| ≤
      (∑ i, |s i|) + T * (∑ i, (|s i| * rowRate q i + (s i) ^ 2 / 2)) := by
  unfold limitGirsanovLogWeight
  have h1 : |∑ i, s i * ((w ⟨T, hT.le, le_rfl⟩ i : ℝ) - (w ⟨0, le_rfl, hT.le⟩ i : ℝ))| ≤
      ∑ i, |s i| := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    have hdiff : |(w ⟨T, hT.le, le_rfl⟩ i : ℝ) - (w ⟨0, le_rfl, hT.le⟩ i : ℝ)| ≤ 1 :=
      abs_le.mpr ⟨by linarith [(w ⟨T, hT.le, le_rfl⟩ i).property.1,
          (w ⟨0, le_rfl, hT.le⟩ i).property.2],
        by linarith [(w ⟨T, hT.le, le_rfl⟩ i).property.2,
          (w ⟨0, le_rfl, hT.le⟩ i).property.1]⟩
    exact mul_le_of_le_one_right (abs_nonneg _) hdiff
  have h2 : |∫ u in (0 : ℝ)..T, girsanovDrift q s (w (clampIcc hT.le u))| ≤
      T * (∑ i, (|s i| * rowRate q i + (s i) ^ 2 / 2)) := by
    have hn := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := T)
      (f := fun u => girsanovDrift q s (w (clampIcc hT.le u)))
      (C := ∑ i, (|s i| * rowRate q i + (s i) ^ 2 / 2))
      (fun u _ => by rw [Real.norm_eq_abs]; exact girsanovDrift_abs_le q hq s _)
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hT, mul_comm] at hn
    exact hn
  exact (abs_sub _ _).trans (add_le_add h1 h2)

omit [DecidableEq S] in
theorem limitGirsanovWeight_pos (q : S → S → ℝ) (s : S → ℝ) {T : ℝ} (hT : 0 < T)
    (w : D T (Cube S)) : 0 < limitGirsanovWeight q s hT w :=
  Real.exp_pos _

omit [DecidableEq S] in
theorem limitGirsanovWeight_le (q : S → S → ℝ) (hq : ∀ i j, 0 ≤ q i j)
    (s : S → ℝ) {T : ℝ} (hT : 0 < T) (w : D T (Cube S)) :
    limitGirsanovWeight q s hT w ≤
      Real.exp ((∑ i, |s i|) + T * (∑ i, (|s i| * rowRate q i + (s i) ^ 2 / 2))) :=
  Real.exp_le_exp.mpr ((le_abs_self _).trans (limitGirsanovLogWeight_abs_le q hq s hT w))

omit [DecidableEq S] in
/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem measurable_limitGirsanovWeight (q : S → S → ℝ) (s : S → ℝ) {T : ℝ} (hT : 0 < T)
    [MeasurableSpace (D T (Cube S))] [BorelSpace (D T (Cube S))] :
    Measurable (limitGirsanovWeight q s hT) := by
  apply Real.measurable_exp.comp
  unfold limitGirsanovLogWeight
  have hend : Continuous (fun w : D T (Cube S) =>
      ∑ i, s i * ((w ⟨T, hT.le, le_rfl⟩ i : ℝ) - (w ⟨0, le_rfl, hT.le⟩ i : ℝ))) :=
    continuous_finsetSum _ fun i _ =>
      continuous_const.mul
        ((continuous_subtype_val.comp ((continuous_apply i).comp
          (continuous_skorokhod_eval_top hT.le))).sub
        (continuous_subtype_val.comp ((continuous_apply i).comp
          (continuous_skorokhod_eval_zero hT.le))))
  refine hend.measurable.sub ?_
  have hjoint : Measurable (fun z : D T (Cube S) × ℝ =>
      girsanovDrift q s (z.1 (clampIcc hT.le z.2))) :=
    measurable_comp_prod
      (h := fun p : D T (Cube S) × Set.Icc (0 : ℝ) T => girsanovDrift q s (p.1 p.2))
      (f := Prod.fst) (g := fun z : D T (Cube S) × ℝ => clampIcc hT.le z.2)
      (measurable_skorokhod_jointEval_cube hT.le (girsanovDrift q s)
        (continuous_girsanovDrift q s))
      measurable_fst
      ((continuous_clampIcc hT.le).measurable.comp measurable_snd)
  have hint_eq : (fun w : D T (Cube S) =>
      ∫ u in (0 : ℝ)..T, girsanovDrift q s (w (clampIcc hT.le u))) =
      fun w => ∫ u in Set.Ioc (0 : ℝ) T, girsanovDrift q s (w (clampIcc hT.le u)) := by
    funext w
    exact intervalIntegral.integral_of_le hT.le
  rw [hint_eq]
  exact (hjoint.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Set.Ioc (0 : ℝ) T))).measurable

private theorem tendsto_uniform_of_tendsto_of_continuous {T : ℝ} (hT : 0 ≤ T) {E ι : Type*}
    [MetricSpace E] {l : Filter ι} {u : ι → D T E} {w : D T E}
    (hu : Tendsto u l (𝓝 w)) (hw : Continuous (fun t : Set.Icc (0 : ℝ) T => w t)) :
    Tendsto (fun a => ⨆ t : Set.Icc (0 : ℝ) T, dist (u a t) (w t)) l (𝓝 0) := by
  obtain ⟨σ, hdisp, hpath⟩ := tendsto_iff_exists_timeChange.mp hu
  have huc : UniformContinuous (fun t : Set.Icc (0 : ℝ) T => w t) :=
    CompactSpace.uniformContinuous_of_continuous hw
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuous_iff.mp huc (ε / 3) (by positivity)
  filter_upwards [hdisp.eventually (gt_mem_nhds hδ),
    hpath.eventually (gt_mem_nhds (show 0 < ε / 3 by positivity))] with a ha_disp ha_path
  have hnonneg : 0 ≤ ⨆ t : Set.Icc (0 : ℝ) T, dist (u a t) (w t) :=
    le_ciSup_of_le (bddAbove_range_dist (u a) w (OrderIso.refl _)) ⟨0, le_rfl, hT⟩ dist_nonneg
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  have hbound : (⨆ t : Set.Icc (0 : ℝ) T, dist (u a t) (w t)) ≤ 2 * (ε / 3) := by
    have : Nonempty (Set.Icc (0 : ℝ) T) := ⟨⟨0, le_rfl, hT⟩⟩
    apply ciSup_le
    intro t
    let r : Set.Icc (0 : ℝ) T := (σ a).symm t
    have hσr : σ a r = t := (σ a).apply_symm_apply t
    have hrt : dist r t < δ := by
      have hb : BddAbove (Set.range fun s : Set.Icc (0 : ℝ) T => |(σ a s : ℝ) - s|) := by
        refine ⟨T, ?_⟩
        rintro _ ⟨s, rfl⟩
        exact TimeChange.abs_sub_le (σ a) hT s
      have h1 : |(σ a r : ℝ) - (r : ℝ)| < δ :=
        lt_of_le_of_lt (le_ciSup hb r) ha_disp
      rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm]
      simpa [hσr] using h1
    have h1 : dist (u a t) (w r) < ε / 3 := by
      have hb : BddAbove (Set.range fun s => dist (u a (σ a s)) (w s)) := by
        simpa only [dist_comm] using bddAbove_range_dist w (u a) (σ a)
      have h := lt_of_le_of_lt (le_ciSup hb r) ha_path
      simpa [hσr] using h
    have h2 : dist (w r) (w t) < ε / 3 := hmod hrt
    linarith [dist_triangle (u a t) (w r) (w t)]
  linarith

omit [DecidableEq S] in
/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem continuousAt_limitGirsanovWeight_of_continuous (q : S → S → ℝ) (hq : ∀ i j, 0 ≤ q i j)
    (s : S → ℝ) {T : ℝ} (hT : 0 < T) (w : D T (Cube S))
    (hw : Continuous (fun t : Set.Icc (0 : ℝ) T => w t)) :
    ContinuousAt (limitGirsanovWeight q s hT) w := by
  apply (Real.continuous_exp.continuousAt).comp
  unfold limitGirsanovLogWeight
  have hend : Continuous (fun g : D T (Cube S) =>
      ∑ i, s i * ((g ⟨T, hT.le, le_rfl⟩ i : ℝ) - (g ⟨0, le_rfl, hT.le⟩ i : ℝ))) :=
    continuous_finsetSum _ fun i _ =>
      continuous_const.mul
        ((continuous_subtype_val.comp ((continuous_apply i).comp
          (continuous_skorokhod_eval_top hT.le))).sub
        (continuous_subtype_val.comp ((continuous_apply i).comp
          (continuous_skorokhod_eval_zero hT.le))))
  refine hend.continuousAt.sub ?_
  have hunif := tendsto_uniform_of_tendsto_of_continuous hT.le
    (tendsto_id : Tendsto (id : D T (Cube S) → D T (Cube S)) (𝓝 w) (𝓝 w)) hw
  have huc : UniformContinuous (girsanovDrift q s) :=
    CompactSpace.uniformContinuous_of_continuous (continuous_girsanovDrift q s)
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨η, hη, hmod⟩ := Metric.uniformContinuous_iff.mp huc (ε / (2 * T)) (by positivity)
  filter_upwards [hunif.eventually (gt_mem_nhds hη)] with g hg
  rw [Real.dist_eq,
    ← intervalIntegral.integral_sub (intervalIntegrable_girsanovDrift q hq s hT g)
      (intervalIntegrable_girsanovDrift q hq s hT w)]
  have hsub (u : ℝ) (hu : u ∈ Set.uIoc (0 : ℝ) T) :
      ‖girsanovDrift q s (g (clampIcc hT.le u)) -
        girsanovDrift q s (w (clampIcc hT.le u))‖ ≤ ε / (2 * T) := by
    rw [Real.norm_eq_abs, ← Real.dist_eq]
    have hdist : dist (g (clampIcc hT.le u)) (w (clampIcc hT.le u)) < η := by
      have hb : BddAbove (Set.range fun t => dist (g t) (w t)) :=
        bddAbove_range_dist g w (OrderIso.refl _)
      exact lt_of_le_of_lt (le_ciSup hb (clampIcc hT.le u)) hg
    exact (hmod hdist).le
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hsub
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos hT] at hnorm
  have hlt : ε / (2 * T) * T = ε / 2 := by field_simp [hT.ne']
  linarith

private theorem tendsto_integral_of_tendsto_of_aeContinuousAt
    {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {μ : ℕ → ProbabilityMeasure E} {ν : ProbabilityMeasure E}
    (hμ : Tendsto μ atTop (𝓝 ν)) (g : E → ℝ) (hgm : Measurable g)
    (B : ℝ) (hB : 0 ≤ B) (hgb : ∀ w, |g w| ≤ B)
    (hgc : ∀ᵐ w ∂(ν : Measure E), ContinuousAt g w) :
    Tendsto (fun n => ∫ w, g w ∂(μ n : Measure E)) atTop (𝓝 (∫ w, g w ∂(ν : Measure E))) := by
  have hdist : TendstoInDistribution (fun _ : ℕ => (id : E → E)) atTop (id : E → E)
      (fun n => (μ n : Measure E)) (ν : Measure E) := by
    refine ⟨fun _ => measurable_id.aemeasurable, measurable_id.aemeasurable, ?_⟩
    have hid (P : ProbabilityMeasure E) :
        (⟨(P : Measure E).map (id : E → E),
          (Measure.isProbabilityMeasure_map_iff measurable_id.aemeasurable).mpr inferInstance⟩ :
          ProbabilityMeasure E) = P :=
      ProbabilityMeasure.toMeasure_injective (by simp)
    have hfun : (fun n => (⟨(μ n : Measure E).map (id : E → E),
        (Measure.isProbabilityMeasure_map_iff measurable_id.aemeasurable).mpr inferInstance⟩ :
        ProbabilityMeasure E)) = μ := funext fun n => hid (μ n)
    rw [hfun, hid ν]
    exact hμ
  have hmap := (tendsto_map_of_aeContinuousAt_agree g hdist
    (fun _ => hgm.aemeasurable) hgm.aemeasurable (fun _ _ => rfl)
    (Eventually.of_forall fun _ => rfl) hgc).tendsto
  let clipFun : C(ℝ, ℝ) := ⟨fun r => max (-B) (min B r),
    continuous_const.max (continuous_const.min continuous_id)⟩
  let clip : BoundedContinuousFunction ℝ ℝ := BoundedContinuousFunction.mkOfBound clipFun (2 * B)
    fun x y => by
      have hx : |clipFun x| ≤ B := abs_le.mpr
        ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
      have hy : |clipFun y| ≤ B := abs_le.mpr
        ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
      rw [Real.dist_eq]
      exact (abs_sub _ _).trans (by linarith)
  have hclip_eq (w : E) : clip (g w) = g w := by
    have hle := abs_le.mp (hgb w)
    change max (-B) (min B (g w)) = g w
    rw [min_eq_right hle.2, max_eq_right hle.1]
  have ht := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hmap) clip
  change Tendsto (fun n => ∫ r, clip r ∂((μ n : Measure E).map g)) atTop
    (𝓝 (∫ r, clip r ∂((ν : Measure E).map g))) at ht
  have hLHS (n : ℕ) : (∫ r, clip r ∂((μ n : Measure E).map g)) =
      ∫ w, g w ∂(μ n : Measure E) := by
    rw [integral_map hgm.aemeasurable clip.continuous.measurable.aestronglyMeasurable]
    simp_rw [hclip_eq]
  have hRHS : (∫ r, clip r ∂((ν : Measure E).map g)) = ∫ w, g w ∂(ν : Measure E) := by
    rw [integral_map hgm.aemeasurable clip.continuous.measurable.aestronglyMeasurable]
    simp_rw [hclip_eq]
  simpa only [hLHS, hRHS] using ht

/-- Source: ewens2004, ch. 4, pp. 136–142. -/
def selGridSourceLaw {N : ℕ} (hN : 0 < N) (q : S → S → ℝ) (hq : ∀ i j, 0 ≤ q i j)
    (s : S → ℝ) (k : Grid S N) : ProbabilityMeasure (GridSource S N) :=
  ⟨(selChain hN q hq s).jumpHoldLaw k, inferInstance⟩

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
def selGridTrajectory {N : ℕ} (hN : 0 < N) (q : S → S → ℝ) (hq : ∀ i j, 0 ≤ q i j)
    (s : S → ℝ) {T : ℝ} (hT : 0 < T) : GridSource S N → D T (Cube S) :=
  (selChain hN q hq s).uncappedJumpHoldPath hT (gridCube hN)

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem measurable_selGridTrajectory {N : ℕ} (hN : 0 < N) (q : S → S → ℝ) (hq : ∀ i j, 0 ≤ q i j)
    (s : S → ℝ) {T : ℝ} (hT : 0 < T) [MeasurableSpace (D T (Cube S))]
    [BorelSpace (D T (Cube S))] :
    Measurable (selGridTrajectory hN q hq s hT) :=
  (selChain hN q hq s).measurable_uncappedJumpHoldPath hT (gridCube hN)

private theorem tendsto_sel_integral_of_neutral_skorokhod {T : ℝ} (hT : 0 < T)
    [MeasurableSpace (D T (Cube S))] [BorelSpace (D T (Cube S))]
    (q : S → S → ℝ) (hq : ∀ i j, 0 ≤ q i j) (s : S → ℝ)
    (census : ℕ → ℕ) (hN : ∀ n, 0 < census n) (hbig : Tendsto census atTop atTop)
    (k : ∀ n, Grid S (census n)) (ν₀ : ProbabilityMeasure (D T (Cube S)))
    (hcont : ∀ᵐ w ∂(ν₀ : Measure (D T (Cube S))),
      Continuous (fun t : Set.Icc (0 : ℝ) T => w t))
    (hneut : Tendsto
      (fun n => (gridSourceLaw (hN n) q hq (k n)).map (gridTrajectory (hN n) q hq hT))
      atTop (𝓝 ν₀))
    (f : BoundedContinuousFunction (D T (Cube S)) ℝ) :
    Tendsto (fun n => ∫ w, f w ∂(((selGridSourceLaw (hN n) q hq s (k n)).map
        (selGridTrajectory (hN n) q hq s hT) : ProbabilityMeasure _) : Measure _))
      atTop (𝓝 (∫ w, f w * limitGirsanovWeight q s hT w ∂(ν₀ : Measure _))) := by
  obtain ⟨Cr, hCr, hrate_err⟩ := selRateDiff_error_le q hq s
  let B_log : ℝ := (∑ i, |s i|) + T * (∑ i, (|s i| * rowRate q i + (s i) ^ 2 / 2))
  let M_log : ℝ := B_log + T * Cr
  have hmain_tendsto :
      Tendsto (fun n => ∫ w, f w * limitGirsanovWeight q s hT w
          ∂(((gridSourceLaw (hN n) q hq (k n)).map (gridTrajectory (hN n) q hq hT) :
            ProbabilityMeasure _) : Measure _))
        atTop (𝓝 (∫ w, f w * limitGirsanovWeight q s hT w ∂(ν₀ : Measure _))) := by
    refine tendsto_integral_of_tendsto_of_aeContinuousAt hneut
      (fun w => f w * limitGirsanovWeight q s hT w)
      (f.continuous.measurable.mul (measurable_limitGirsanovWeight q s hT))
      (‖f‖ * Real.exp B_log) (mul_nonneg (norm_nonneg f) (Real.exp_pos _).le)
      (fun w => by
        rw [abs_mul, abs_of_pos (limitGirsanovWeight_pos q s hT w)]
        exact mul_le_mul (f.norm_coe_le_norm w) (limitGirsanovWeight_le q hq s hT w)
          (limitGirsanovWeight_pos q s hT w).le (norm_nonneg f)) ?_
    filter_upwards [hcont] with w hw
    exact f.continuous.continuousAt.mul
      (continuousAt_limitGirsanovWeight_of_continuous q hq s hT w hw)
  have hdiff_bound (n : ℕ) :
      |(∫ w, f w ∂(((selGridSourceLaw (hN n) q hq s (k n)).map
            (selGridTrajectory (hN n) q hq s hT) : ProbabilityMeasure _) : Measure _)) -
        (∫ w, f w * limitGirsanovWeight q s hT w
          ∂(((gridSourceLaw (hN n) q hq (k n)).map (gridTrajectory (hN n) q hq hT) :
            ProbabilityMeasure _) : Measure _))| ≤
      ‖f‖ * Real.exp M_log * (T * Cr) / (census n : ℝ) := by
    let R₀ := chain (hN n) q hq
    let R₁ := selChain (hN n) q hq s
    have hmap1 :
        (∫ w, f w ∂(((selGridSourceLaw (hN n) q hq s (k n)).map
          (selGridTrajectory (hN n) q hq s hT) : ProbabilityMeasure _) : Measure _)) =
        ∫ p, f (R₁.uncappedJumpHoldPath hT (gridCube (hN n)) p) ∂(R₁.jumpHoldLaw (k n)) := by
      simp only [selGridSourceLaw, selGridTrajectory]
      exact integral_map (measurable_selGridTrajectory (hN n) q hq s hT).aemeasurable
        f.continuous.measurable.aestronglyMeasurable
    have hmap0 :
        (∫ w, f w * limitGirsanovWeight q s hT w
          ∂(((gridSourceLaw (hN n) q hq (k n)).map (gridTrajectory (hN n) q hq hT) :
            ProbabilityMeasure _) : Measure _)) =
        ∫ p, f (R₀.uncappedJumpHoldPath hT (gridCube (hN n)) p) *
          limitGirsanovWeight q s hT (R₀.uncappedJumpHoldPath hT (gridCube (hN n)) p)
          ∂(R₀.jumpHoldLaw (k n)) := by
      simp only [gridSourceLaw, gridTrajectory]
      exact integral_map (measurable_gridTrajectory (hN n) q hq hT).aemeasurable
        (f.continuous.measurable.mul
          (measurable_limitGirsanovWeight q s hT)).aestronglyMeasurable
    have hgirs := rateChain_girsanov_integral_eq hT R₀ R₁ (selPotential s)
      (fun a b hab => selChain_Q_eq_tilt (hN n) q hq s hab) (k n) (gridCube (hN n))
      f f.continuous.measurable ‖f‖ (fun w => f.norm_coe_le_norm w)
    rw [hmap1, hmap0, hgirs]
    let Wdisc (p : GridSource S (census n)) : ℝ :=
      Real.exp (selPotential s (R₀.globalPath ⟨T, hT.le⟩ p) - selPotential s (k n) -
        ∫ u in (0 : ℝ)..T, selRateDiff (hN n) q hq s (R₀.globalPath u.toNNReal p))
    let Wlim (p : GridSource S (census n)) : ℝ :=
      limitGirsanovWeight q s hT (R₀.uncappedJumpHoldPath hT (gridCube (hN n)) p)
    have hN1 : (1 : ℝ) ≤ (census n : ℝ) := by exact_mod_cast hN n
    have hae_eval := gridTrajectory_eval (hN n) q hq (k n) hT
    have h0_ae : ∀ᵐ p ∂(R₀.jumpHoldLaw (k n)), R₀.globalPath 0 p = k n := by
      have h0p : ∀ᵐ p ∂(R₀.jumpHoldLaw (k n)), p.1 0 = k n := by
        unfold RateChain.jumpHoldLaw
        exact Measure.quasiMeasurePreserving_fst.ae (R₀.jumpChain.ae_eval_zero (k n))
      have hpos : ∀ᵐ p ∂(R₀.jumpHoldLaw (k n)), ∀ j, 0 < p.2 j := by
        unfold RateChain.jumpHoldLaw
        exact Measure.quasiMeasurePreserving_snd.ae ae_clockLaw_pos
      filter_upwards [h0p, hpos, R₀.ae_globalPath_eq_bounded (k n),
        R₀.ae_uncappedJumpHoldPath_observation (k n) hT id] with p hp0 hpos hglob hobs
      rw [hglob hT 0 hT.le]
      obtain ⟨_, _, huniq⟩ := hobs ⟨0, le_rfl, hT.le⟩
      have h0arr : R₀.holdArrival p 0 = 0 := by simp [RateChain.holdArrival, clockArrival]
      have h1pos : (0 : WithTop ℝ) < R₀.holdArrival p 1 := by
        have h := exponentialHold_pos (R₀.rate_nonneg (p.1 0)) (hpos 0)
        simpa [RateChain.holdArrival, clockArrival] using h
      exact huniq (k n) ⟨0, h0arr.le, h1pos, hp0⟩
    have hae_diff : ∀ᵐ p ∂(R₀.jumpHoldLaw (k n)),
        |f (R₀.uncappedJumpHoldPath hT (gridCube (hN n)) p) * Wdisc p -
          f (R₀.uncappedJumpHoldPath hT (gridCube (hN n)) p) * Wlim p| ≤
        ‖f‖ * Real.exp M_log * (T * Cr) / (census n : ℝ) := by
      filter_upwards [hae_eval, h0_ae, ae_mem_iUnion_jumpCountSet R₀ (k n) hT,
        R₀.ae_globalPath_eq_bounded (k n),
        R₀.ae_uncappedJumpHoldPath_observation (k n) hT id] with p hte h0p hmU hglob hobs
      set w := R₀.uncappedJumpHoldPath hT (gridCube (hN n)) p
      have hpot_eq :
          selPotential s (R₀.globalPath ⟨T, hT.le⟩ p) - selPotential s (k n) =
            ∑ i, s i * ((w ⟨T, hT.le, le_rfl⟩ i : ℝ) - (w ⟨0, le_rfl, hT.le⟩ i : ℝ)) := by
        have hT' : w ⟨T, hT.le, le_rfl⟩ = gridCube (hN n) (R₀.globalPath ⟨T, hT.le⟩ p) :=
          hte ⟨T, hT.le, le_rfl⟩
        have h0' : w ⟨0, le_rfl, hT.le⟩ = gridCube (hN n) (k n) :=
          (hte ⟨0, le_rfl, hT.le⟩).trans (congrArg (gridCube (hN n)) h0p)
        rw [hT', h0']
        unfold selPotential
        rw [← sum_sub_distrib]
        apply sum_congr rfl
        intro i _
        change s i * freq (R₀.globalPath ⟨T, hT.le⟩ p i) - s i * freq (k n i) =
          s i * (freq (R₀.globalPath ⟨T, hT.le⟩ p i) - freq (k n i))
        ring
      have hint_disc : IntervalIntegrable
          (fun u => selRateDiff (hN n) q hq s (R₀.globalPath u.toNNReal p)) volume 0 T := by
        obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hmU
        have hhr : ∀ j < m, 0 < R₀.rate (p.1 j) := fun j hj =>
          rate_pos_of_holdArrival_le (fun i => hm.1 i.val) hm.2.1 hj
        let t : ℕ → ℝ := fun r => ∑ i ∈ range r, p.2 i / R₀.rate (p.1 i)
        have ht_arr (r : ℕ) (hr' : r ≤ m) : R₀.holdArrival p r = (t r : WithTop ℝ) :=
          holdArrival_eq_coe_sum (fun j hj => (hhr j hj).ne') hr'
        have ht_nn (r : ℕ) (hr' : r ≤ m) : 0 ≤ t r :=
          sum_nonneg fun i _ => div_nonneg (hm.1 i).le (R₀.rate_nonneg _)
        have ht_le_T (r : ℕ) (hr' : r ≤ m) : t r ≤ T := by
          have h1 := R₀.monotone_holdArrival p hm.1 hr'
          rw [ht_arr r hr'] at h1
          exact WithTop.coe_le_coe.mp (h1.trans hm.2.1)
        have hval (j : ℕ) (u : ℝ) (hu0 : 0 ≤ u) (huT : u ≤ T)
            (h1 : R₀.holdArrival p j ≤ (u : WithTop ℝ))
            (h2 : (u : WithTop ℝ) < R₀.holdArrival p (j + 1)) :
            R₀.globalPath u.toNNReal p = p.1 j := by
          have huNN : (u.toNNReal : ℝ) = u := Real.coe_toNNReal u hu0
          have hle : (u.toNNReal : ℝ) ≤ T := huNN.le.trans huT
          rw [hglob hT u.toNNReal hle]
          obtain ⟨_, _, huniq⟩ := hobs (RateChain.timeIn T u.toNNReal hle)
          exact huniq (p.1 j) ⟨j, by simpa [RateChain.timeIn, huNN] using h1,
            by simpa [RateChain.timeIn, huNN] using h2, rfl⟩
        have hpref (r : ℕ) (hr' : r ≤ m) : IntervalIntegrable
            (fun u => selRateDiff (hN n) q hq s (R₀.globalPath u.toNNReal p)) volume 0 (t r) := by
          induction r with
          | zero => simp [t]
          | succ r ih =>
            have hstep : t r ≤ t (r + 1) := by
              dsimp [t]; rw [Finset.sum_range_succ]; linarith [div_pos (hm.1 r) (hhr r hr')]
            refine (ih (Nat.le_of_lt hr')).trans (intervalIntegral_const_of_eq_Ioo hstep
              (c := selRateDiff (hN n) q hq s (p.1 r)) (fun u hu => ?_)).1
            rw [hval r u ((ht_nn r (Nat.le_of_lt hr')).trans hu.1.le)
              (hu.2.le.trans (ht_le_T (r + 1) hr'))
              (by rw [ht_arr r (Nat.le_of_lt hr')]; exact WithTop.coe_le_coe.mpr hu.1.le)
              (by rw [ht_arr (r + 1) hr']; exact WithTop.coe_lt_coe.mpr hu.2)]
        refine (hpref m le_rfl).trans (intervalIntegral_const_of_eq_Ioo (ht_le_T m le_rfl)
          (c := selRateDiff (hN n) q hq s (p.1 m)) (fun u hu => ?_)).1
        rw [hval m u ((ht_nn m le_rfl).trans hu.1.le) hu.2.le
          (by rw [ht_arr m le_rfl]; exact WithTop.coe_le_coe.mpr hu.1.le)
          ((WithTop.coe_lt_coe.mpr hu.2).trans hm.2.2)]
      have hlog_diff :
          |(selPotential s (R₀.globalPath ⟨T, hT.le⟩ p) - selPotential s (k n) -
              ∫ u in (0 : ℝ)..T, selRateDiff (hN n) q hq s (R₀.globalPath u.toNNReal p)) -
            limitGirsanovLogWeight q s hT w| ≤ T * Cr / (census n : ℝ) := by
        unfold limitGirsanovLogWeight
        rw [hpot_eq]
        have hsub_eq :
            ((∑ i, s i * ((w ⟨T, hT.le, le_rfl⟩ i : ℝ) - (w ⟨0, le_rfl, hT.le⟩ i : ℝ))) -
                ∫ u in (0 : ℝ)..T, selRateDiff (hN n) q hq s (R₀.globalPath u.toNNReal p)) -
              ((∑ i, s i * ((w ⟨T, hT.le, le_rfl⟩ i : ℝ) - (w ⟨0, le_rfl, hT.le⟩ i : ℝ))) -
                ∫ u in (0 : ℝ)..T, girsanovDrift q s (w (clampIcc hT.le u))) =
            ∫ u in (0 : ℝ)..T, (girsanovDrift q s (w (clampIcc hT.le u)) -
              selRateDiff (hN n) q hq s (R₀.globalPath u.toNNReal p)) := by
          rw [intervalIntegral.integral_sub (intervalIntegrable_girsanovDrift q hq s hT w)
            hint_disc]
          ring
        rw [hsub_eq]
        have hpt (u : ℝ) (hu : u ∈ Set.uIoc (0 : ℝ) T) :
            ‖girsanovDrift q s (w (clampIcc hT.le u)) -
              selRateDiff (hN n) q hq s (R₀.globalPath u.toNNReal p)‖ ≤ Cr / (census n : ℝ) := by
          rw [Set.uIoc_of_le hT.le] at hu
          have hmem : u ∈ Set.Icc (0 : ℝ) T := ⟨hu.1.le, hu.2⟩
          have hw_eq : w (clampIcc hT.le u) = gridCube (hN n) (R₀.globalPath u.toNNReal p) := by
            have h2 : (⟨(clampIcc hT.le u : ℝ), (clampIcc hT.le u).property.1⟩ : ℝ≥0) =
                u.toNNReal :=
              NNReal.eq ((clampIcc_of_mem hT.le hmem).trans (Real.coe_toNNReal u hmem.1).symm)
            exact (hte (clampIcc hT.le u)).trans
              (congrArg (fun r => gridCube (hN n) (R₀.globalPath r p)) h2)
          rw [hw_eq, Real.norm_eq_abs, abs_sub_comm]
          exact hrate_err (hN n) (R₀.globalPath u.toNNReal p)
        have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hpt
        rw [Real.norm_eq_abs, sub_zero, abs_of_pos hT] at hnorm
        exact hnorm.trans_eq (by ring)
      have hlog_lim_le : limitGirsanovLogWeight q s hT w ≤ M_log := by
        have h1 := (le_abs_self _).trans (limitGirsanovLogWeight_abs_le q hq s hT w)
        dsimp [M_log, B_log] at h1 ⊢
        linarith [mul_nonneg hT.le hCr]
      have hlog_disc_le :
          selPotential s (R₀.globalPath ⟨T, hT.le⟩ p) - selPotential s (k n) -
            ∫ u in (0 : ℝ)..T, selRateDiff (hN n) q hq s (R₀.globalPath u.toNNReal p) ≤
            M_log := by
        have h1 := (le_abs_self _).trans (limitGirsanovLogWeight_abs_le q hq s hT w)
        have h2 := (le_abs_self _).trans hlog_diff
        have h3 : T * Cr / (census n : ℝ) ≤ T * Cr :=
          div_le_self (mul_nonneg hT.le hCr) hN1
        dsimp [M_log, B_log] at h1 ⊢
        linarith
      rw [← mul_sub, abs_mul]
      have hW : |Wdisc p - Wlim p| ≤ Real.exp M_log * (T * Cr / (census n : ℝ)) :=
        (abs_exp_sub_exp_le hlog_disc_le hlog_lim_le).trans
          (mul_le_mul_of_nonneg_left hlog_diff (Real.exp_pos _).le)
      calc
        |f w| * |Wdisc p - Wlim p|
          ≤ ‖f‖ * (Real.exp M_log * (T * Cr / (census n : ℝ))) :=
            mul_le_mul (f.norm_coe_le_norm w) hW (abs_nonneg _) (norm_nonneg f)
        _ = ‖f‖ * Real.exp M_log * (T * Cr) / (census n : ℝ) := by ring
    have hInt_lim : Integrable
        (fun p => f (R₀.uncappedJumpHoldPath hT (gridCube (hN n)) p) * Wlim p)
        (R₀.jumpHoldLaw (k n)) := by
      refine Integrable.of_bound
        ((f.continuous.measurable.comp
          (R₀.measurable_uncappedJumpHoldPath hT (gridCube (hN n)))).mul
          ((measurable_limitGirsanovWeight q s hT).comp
            (R₀.measurable_uncappedJumpHoldPath hT (gridCube (hN n))))).aestronglyMeasurable
        (‖f‖ * Real.exp B_log) (Eventually.of_forall fun p => ?_)
      rw [norm_mul, Real.norm_of_nonneg (limitGirsanovWeight_pos q s hT _).le]
      exact mul_le_mul (f.norm_coe_le_norm _) (limitGirsanovWeight_le q hq s hT _)
        (limitGirsanovWeight_pos q s hT _).le (norm_nonneg f)
    have hInt_disc : Integrable
        (fun p => f (R₀.uncappedJumpHoldPath hT (gridCube (hN n)) p) * Wdisc p)
        (R₀.jumpHoldLaw (k n)) := by
      have hmeas_diff : AEStronglyMeasurable
          (fun p => f (R₀.uncappedJumpHoldPath hT (gridCube (hN n)) p) * Wdisc p)
          (R₀.jumpHoldLaw (k n)) :=
        aeStronglyMeasurable_girsanov_exp hT R₀ (k n) (gridCube (hN n)) f
          f.continuous.measurable (selPotential s) (selRateDiff (hN n) q hq s)
      refine Integrable.of_bound hmeas_diff
        (‖f‖ * Real.exp B_log + ‖f‖ * Real.exp M_log * (T * Cr) / (census n : ℝ)) ?_
      filter_upwards [hae_diff] with p hp
      rw [Real.norm_eq_abs]
      have hlim_b : |f (R₀.uncappedJumpHoldPath hT (gridCube (hN n)) p) * Wlim p| ≤
          ‖f‖ * Real.exp B_log := by
        rw [abs_mul, abs_of_pos (limitGirsanovWeight_pos q s hT _)]
        exact mul_le_mul (f.norm_coe_le_norm _) (limitGirsanovWeight_le q hq s hT _)
          (limitGirsanovWeight_pos q s hT _).le (norm_nonneg f)
      have htri := abs_add_le (f (R₀.uncappedJumpHoldPath hT (gridCube (hN n)) p) * Wdisc p -
        f (R₀.uncappedJumpHoldPath hT (gridCube (hN n)) p) * Wlim p)
        (f (R₀.uncappedJumpHoldPath hT (gridCube (hN n)) p) * Wlim p)
      have heq : (f (R₀.uncappedJumpHoldPath hT (gridCube (hN n)) p) * Wdisc p -
        f (R₀.uncappedJumpHoldPath hT (gridCube (hN n)) p) * Wlim p) +
        f (R₀.uncappedJumpHoldPath hT (gridCube (hN n)) p) * Wlim p =
        f (R₀.uncappedJumpHoldPath hT (gridCube (hN n)) p) * Wdisc p := by ring
      rw [heq] at htri
      linarith
    change |(∫ p, f (R₀.uncappedJumpHoldPath hT (gridCube (hN n)) p) * Wdisc p
        ∂(R₀.jumpHoldLaw (k n))) -
      (∫ p, f (R₀.uncappedJumpHoldPath hT (gridCube (hN n)) p) * Wlim p
        ∂(R₀.jumpHoldLaw (k n)))| ≤ _
    rw [← integral_sub hInt_disc hInt_lim]
    calc
      |∫ p, (f (R₀.uncappedJumpHoldPath hT (gridCube (hN n)) p) * Wdisc p -
          f (R₀.uncappedJumpHoldPath hT (gridCube (hN n)) p) * Wlim p) ∂(R₀.jumpHoldLaw (k n))|
        ≤ ∫ p, |f (R₀.uncappedJumpHoldPath hT (gridCube (hN n)) p) * Wdisc p -
            f (R₀.uncappedJumpHoldPath hT (gridCube (hN n)) p) * Wlim p|
            ∂(R₀.jumpHoldLaw (k n)) := abs_integral_le_integral_abs
      _ ≤ ∫ _p, (‖f‖ * Real.exp M_log * (T * Cr) / (census n : ℝ)) ∂(R₀.jumpHoldLaw (k n)) :=
          integral_mono_ae (hInt_disc.sub hInt_lim).abs (integrable_const _) hae_diff
      _ = ‖f‖ * Real.exp M_log * (T * Cr) / (census n : ℝ) := by simp
  have herr_zero :
      Tendsto (fun n => (∫ w, f w ∂(((selGridSourceLaw (hN n) q hq s (k n)).map
          (selGridTrajectory (hN n) q hq s hT) : ProbabilityMeasure _) : Measure _)) -
        (∫ w, f w * limitGirsanovWeight q s hT w
          ∂(((gridSourceLaw (hN n) q hq (k n)).map (gridTrajectory (hN n) q hq hT) :
            ProbabilityMeasure _) : Measure _)))
        atTop (𝓝 0) := by
    have htop : Tendsto (fun n => ‖f‖ * Real.exp M_log * (T * Cr) / (census n : ℝ))
        atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hbig)
    exact squeeze_zero_norm hdiff_bound htop
  have hsum := herr_zero.add hmain_tendsto
  simpa using hsum

omit [Fintype S] [DecidableEq S] in
private def approxGrid (N : ℕ) (x : Cube S) : Grid S N :=
  fun i => ⟨min N ⌊(x i : ℝ) * (N : ℝ)⌋₊, Nat.lt_succ_of_le (min_le_left _ _)⟩

omit [Fintype S] [DecidableEq S] in
private theorem tendsto_gridCube_approxGrid (x : Cube S) :
    Tendsto (fun n : ℕ => gridCube (Nat.succ_pos n) (approxGrid (n + 1) x)) atTop (𝓝 x) := by
  rw [tendsto_pi_nhds]
  intro i
  rw [tendsto_subtype_rng, Metric.tendsto_nhds]
  intro ε hε
  have hlim : Tendsto (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_natCast_atTop_atTop (R := ℝ)).comp
      (tendsto_add_atTop_nat 1))
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn
  have hNp : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hfl_le : ⌊(x i : ℝ) * ((n + 1 : ℕ) : ℝ)⌋₊ ≤ n + 1 :=
    Nat.floor_le_of_le (by
      calc (x i : ℝ) * ((n + 1 : ℕ) : ℝ) ≤ 1 * ((n + 1 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right (x i).property.2 hNp.le
        _ = ((n + 1 : ℕ) : ℝ) := one_mul _)
  have hfreq : (gridCube (Nat.succ_pos n) (approxGrid (n + 1) x) i : ℝ) =
      (⌊(x i : ℝ) * ((n + 1 : ℕ) : ℝ)⌋₊ : ℝ) / ((n + 1 : ℕ) : ℝ) := by
    change ((min (n + 1) ⌊(x i : ℝ) * ((n + 1 : ℕ) : ℝ)⌋₊ : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) = _
    rw [min_eq_right hfl_le]
  rw [Real.dist_eq, hfreq]
  have h1 : (⌊(x i : ℝ) * ((n + 1 : ℕ) : ℝ)⌋₊ : ℝ) ≤ (x i : ℝ) * ((n + 1 : ℕ) : ℝ) :=
    Nat.floor_le (mul_nonneg (x i).property.1 hNp.le)
  have h2 : (x i : ℝ) * ((n + 1 : ℕ) : ℝ) - 1 < (⌊(x i : ℝ) * ((n + 1 : ℕ) : ℝ)⌋₊ : ℝ) := by
    have := Nat.lt_floor_add_one ((x i : ℝ) * ((n + 1 : ℕ) : ℝ))
    linarith
  have hdist_le : |(⌊(x i : ℝ) * ((n + 1 : ℕ) : ℝ)⌋₊ : ℝ) / ((n + 1 : ℕ) : ℝ) - (x i : ℝ)| ≤
      1 / ((n + 1 : ℕ) : ℝ) := by
    rw [abs_le]
    constructor
    · rw [le_sub_iff_add_le]
      have hmul : (-(1 / ((n + 1 : ℕ) : ℝ)) + (x i : ℝ)) * ((n + 1 : ℕ) : ℝ) =
          (x i : ℝ) * ((n + 1 : ℕ) : ℝ) - 1 := by field_simp [hNp.ne']; ring
      rw [le_div_iff₀ hNp, hmul]
      exact h2.le
    · rw [sub_le_iff_le_add, div_le_iff₀ hNp]
      have : (x i : ℝ) * ((n + 1 : ℕ) : ℝ) + 1 =
          ((x i : ℝ) + 1 / ((n + 1 : ℕ) : ℝ)) * ((n + 1 : ℕ) : ℝ) := by
        field_simp [hNp.ne']
      linarith
  exact hdist_le.trans_lt hn

private theorem isClosed_continuous_paths {T : ℝ} {E : Type*} [MetricSpace E] :
    IsClosed {w : D T E | Continuous (fun t : Set.Icc (0 : ℝ) T => w t)} := by
  apply IsSeqClosed.isClosed
  intro u w hu hlim
  obtain ⟨σ, _, hpath⟩ := tendsto_iff_exists_timeChange.mp hlim
  have hunif : TendstoUniformly (fun n (t : Set.Icc (0 : ℝ) T) => u n (σ n t))
      (fun t => w t) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [hpath.eventually (gt_mem_nhds hε)] with n hn t
    have hb : BddAbove (Set.range fun s => dist (u n (σ n s)) (w s)) := by
      simpa only [dist_comm] using bddAbove_range_dist w (u n) (σ n)
    rw [dist_comm]
    exact lt_of_le_of_lt (le_ciSup hb t) hn
  exact hunif.continuous (Eventually.of_forall fun n => (hu n).comp (σ n).continuous).frequently

omit [DecidableEq S] in
private theorem ae_continuous_map_continuousTrajectory {Ω : Type*} [MeasurableSpace Ω]
    {T : ℝ} (hT : 0 < T) [MeasurableSpace (D T (Cube S))] [BorelSpace (D T (Cube S))]
    (P : ProbabilityMeasure Ω) (Y : ℝ≥0 → Ω → Cube S)
    (hY : ∀ t, Measurable (Y t)) (hC : ∀ p, Continuous (fun t => Y t p)) :
    ∀ᵐ w ∂((P.map (continuousTrajectory (T := T) Y hC) : ProbabilityMeasure _) :
      Measure (D T (Cube S))), Continuous (fun t : Set.Icc (0 : ℝ) T => w t) := by
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [ae_map_iff (measurable_continuousTrajectory Y hY hC hT).aemeasurable
    isClosed_continuous_paths.measurableSet]
  exact Eventually.of_forall fun p => (hC p).comp (continuous_subtype_val.subtype_mk _)

/--
Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131; ethier_kurtz1986, ch. 4, sec. 2, pp. 161–169.
-/
theorem lintegral_limitGirsanovWeight_eq_one {T : ℝ} (hT : 0 < T)
    [MeasurableSpace (D T (Cube S))] [BorelSpace (D T (Cube S))]
    (q : S → S → ℝ) (hq : ∀ i j, 0 ≤ q i j) (s : S → ℝ) (x : Cube S)
    (P : ProbabilityMeasure (Path S)) (Y : ℝ≥0 → Path S → Cube S)
    (hY : ∀ t, Measurable (Y t)) (hC : ∀ p, Continuous (fun t => Y t p))
    (hObs : realizes q hq x P Y) :
    ∫⁻ w, ENNReal.ofReal (limitGirsanovWeight q s hT w)
      ∂((P.map (continuousTrajectory (T := T) Y hC) : ProbabilityMeasure _) :
        Measure (D T (Cube S))) = 1 := by
  let ν₀ := P.map (continuousTrajectory (T := T) Y hC)
  have hcont := ae_continuous_map_continuousTrajectory hT P Y hY hC
  have hbig : Tendsto (fun n : ℕ => n + 1) atTop atTop := tendsto_add_atTop_nat 1
  have hneut := moran_tendsto_skorokhod hT q hq (fun n => n + 1)
    (fun n => Nat.succ_pos n) hbig (fun n => approxGrid (n + 1) x) x
    (tendsto_gridCube_approxGrid x) P Y hY hC hObs
  have h1 := tendsto_sel_integral_of_neutral_skorokhod hT q hq s (fun n => n + 1)
    (fun n => Nat.succ_pos n) hbig (fun n => approxGrid (n + 1) x) ν₀ hcont hneut
    (BoundedContinuousFunction.const (D T (Cube S)) (1 : ℝ))
  have hconst : (fun n : ℕ => ∫ w, (BoundedContinuousFunction.const (D T (Cube S)) (1 : ℝ)) w
      ∂(((selGridSourceLaw (Nat.succ_pos n) q hq s (approxGrid (n + 1) x)).map
        (selGridTrajectory (Nat.succ_pos n) q hq s hT) : ProbabilityMeasure _) : Measure _)) =
      fun _ => (1 : ℝ) := by
    funext n
    simp
  rw [hconst] at h1
  have hint_eq : ∫ w, limitGirsanovWeight q s hT w ∂(ν₀ : Measure _) = 1 := by
    have heq := tendsto_nhds_unique tendsto_const_nhds h1
    simpa [one_mul] using heq.symm
  have hW_int : Integrable (limitGirsanovWeight q s hT) (ν₀ : Measure _) :=
    Integrable.of_bound (measurable_limitGirsanovWeight q s hT).aestronglyMeasurable
      (Real.exp ((∑ i, |s i|) + T * (∑ i, (|s i| * rowRate q i + (s i) ^ 2 / 2))))
      (Eventually.of_forall fun w => by
        rw [Real.norm_of_nonneg (limitGirsanovWeight_pos q s hT w).le]
        exact limitGirsanovWeight_le q hq s hT w)
  rw [← ofReal_integral_eq_lintegral_ofReal hW_int
    (Eventually.of_forall fun w => (limitGirsanovWeight_pos q s hT w).le),
    hint_eq, ENNReal.ofReal_one]

/--
Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131; ethier_kurtz1986, ch. 4, sec. 2, pp. 161–169.
-/
def selectedLimitLaw {T : ℝ} (hT : 0 < T)
    [MeasurableSpace (D T (Cube S))] [BorelSpace (D T (Cube S))]
    (q : S → S → ℝ) (hq : ∀ i j, 0 ≤ q i j) (s : S → ℝ) (x : Cube S)
    (P : ProbabilityMeasure (Path S)) (Y : ℝ≥0 → Path S → Cube S)
    (hY : ∀ t, Measurable (Y t)) (hC : ∀ p, Continuous (fun t => Y t p))
    (hObs : realizes q hq x P Y) : ProbabilityMeasure (D T (Cube S)) :=
  ⟨((P.map (continuousTrajectory (T := T) Y hC) : ProbabilityMeasure _) : Measure _).withDensity
      (fun w => ENNReal.ofReal (limitGirsanovWeight q s hT w)),
    ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      exact lintegral_limitGirsanovWeight_eq_one hT q hq s x P Y hY hC hObs⟩⟩

theorem ae_continuous_selectedLimitLaw {T : ℝ} (hT : 0 < T)
    [MeasurableSpace (D T (Cube S))] [BorelSpace (D T (Cube S))]
    (q : S → S → ℝ) (hq : ∀ i j, 0 ≤ q i j) (s : S → ℝ) (x : Cube S)
    (P : ProbabilityMeasure (Path S)) (Y : ℝ≥0 → Path S → Cube S)
    (hY : ∀ t, Measurable (Y t)) (hC : ∀ p, Continuous (fun t => Y t p))
    (hObs : realizes q hq x P Y) :
    ∀ᵐ w ∂((selectedLimitLaw hT q hq s x P Y hY hC hObs : ProbabilityMeasure _) :
      Measure (D T (Cube S))), Continuous (fun t : Set.Icc (0 : ℝ) T => w t) :=
  (withDensity_absolutelyContinuous _ _).ae_le
    (ae_continuous_map_continuousTrajectory hT P Y hY hC)

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131; ewens2004, ch. 4, pp. 136–142. -/
theorem selected_moran_tendsto_skorokhod {T : ℝ} (hT : 0 < T)
    [MeasurableSpace (D T (Cube S))] [BorelSpace (D T (Cube S))]
    (q : S → S → ℝ) (hq : ∀ i j, 0 ≤ q i j) (s : S → ℝ)
    (census : ℕ → ℕ) (hN : ∀ n, 0 < census n) (hbig : Tendsto census atTop atTop)
    (k : ∀ n, Grid S (census n)) (x : Cube S)
    (hx : Tendsto (fun n => gridCube (hN n) (k n)) atTop (𝓝 x))
    (P : ProbabilityMeasure (Path S)) (Y : ℝ≥0 → Path S → Cube S)
    (hY : ∀ t, Measurable (Y t)) (hC : ∀ p, Continuous (fun t => Y t p))
    (hObs : realizes q hq x P Y) :
    Tendsto (fun n => (selGridSourceLaw (hN n) q hq s (k n)).map
        (selGridTrajectory (hN n) q hq s hT))
      atTop (𝓝 (selectedLimitLaw hT q hq s x P Y hY hC hObs)) := by
  let ν₀ := P.map (continuousTrajectory (T := T) Y hC)
  have hcont := ae_continuous_map_continuousTrajectory hT P Y hY hC
  have hneut := moran_tendsto_skorokhod hT q hq census hN hbig k x hx P Y hY hC hObs
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  have ht := tendsto_sel_integral_of_neutral_skorokhod hT q hq s census hN hbig k ν₀ hcont hneut f
  have hlim_eq :
      (∫ w, f w ∂((selectedLimitLaw hT q hq s x P Y hY hC hObs : ProbabilityMeasure _) :
        Measure _)) =
      ∫ w, f w * limitGirsanovWeight q s hT w ∂(ν₀ : Measure _) := by
    change ∫ w, f w ∂((ν₀ : Measure _).withDensity
      (fun w => ENNReal.ofReal (limitGirsanovWeight q s hT w))) = _
    have hW_meas : AEMeasurable (fun w => ENNReal.ofReal (limitGirsanovWeight q s hT w))
        (ν₀ : Measure (D T (Cube S))) :=
      (ENNReal.measurable_ofReal.comp (measurable_limitGirsanovWeight q s hT)).aemeasurable
    rw [integral_withDensity_eq_integral_toReal_smul₀ hW_meas
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    refine Eventually.of_forall fun w => ?_
    dsimp only
    rw [ENNReal.toReal_ofReal (limitGirsanovWeight_pos q s hT w).le, smul_eq_mul, mul_comm]
  simpa only [hlim_eq] using ht

/--
Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131; ewens2004, ch. 4, pp. 136–142; nagylaki1992,
ch. 6, pp. 131–146. -/
theorem exists_selected_moran_skorokhod_limit {T : ℝ} (hT : 0 < T)
    [MeasurableSpace (D T (Cube S))] [BorelSpace (D T (Cube S))]
    (q : S → S → ℝ) (hq : ∀ i j, 0 ≤ q i j) (s : S → ℝ) (x : Cube S) :
    ∃ μ : ProbabilityMeasure (D T (Cube S)),
      (∀ᵐ w ∂(μ : Measure (D T (Cube S))),
        Continuous (fun t : Set.Icc (0 : ℝ) T => w t)) ∧
      ∀ (census : ℕ → ℕ) (hN : ∀ n, 0 < census n) (_hbig : Tendsto census atTop atTop)
        (k : ∀ n, Grid S (census n))
        (_hx : Tendsto (fun n => gridCube (hN n) (k n)) atTop (𝓝 x)),
        Tendsto (fun n => (selGridSourceLaw (hN n) q hq s (k n)).map
            (selGridTrajectory (hN n) q hq s hT))
          atTop (𝓝 μ) := by
  obtain ⟨P, Y, hC, hY, hObs, _⟩ := exists_moran_skorokhod_limit hT q hq x
  exact ⟨selectedLimitLaw hT q hq s x P Y hY hC hObs,
    ae_continuous_selectedLimitLaw hT q hq s x P Y hY hC hObs,
    fun census hN hbig k hx =>
      selected_moran_tendsto_skorokhod hT q hq s census hN hbig k x hx P Y hY hC hObs⟩

end Rhone.MarkovChain.StructuredMoranSelectedSkorokhodLimit
