/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.TwoLocus.MoranSelectedAncestry
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Uniform exponential moments for small initial Moran ancestry sets -/

@[expose] public section

namespace Rhone.Diffusion

open Finset MarkovChain

variable {N KA KB : ℕ} {θA θB ρ : ℝ} (σ : ℝ)
variable (hN : 0 < N) (hA : 0 ≤ θA) (hB : 0 ≤ θB) (hρ : 0 ≤ ρ)
variable (hNθ : θA + θB + ρ + |σ| ≤ (N : ℝ))
variable {πA : Fin KA → ℝ} {πB : Fin KB → ℝ}
variable (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
variable (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1) (i₀ : Fin KA)

def moranTerminalGameteTrace (k : Fin N) : MoranAncestryTrace N KA KB where
  output := fun x _ => x k
  activeA := {k}
  activeB := {k}
  isDetermined := by
    intro x y hAx hBx
    funext j
    exact Prod.ext (hAx k (Finset.mem_singleton_self _)) (hBx k (Finset.mem_singleton_self _))

@[simp] theorem moranAncestrySize_terminalGameteTrace (k : Fin N) :
    moranAncestrySize (moranTerminalGameteTrace (KA := KA) (KB := KB) k) = 2 := by
  simp [moranAncestrySize, moranTerminalGameteTrace]

noncomputable def moranAncestryExpBound (σ : ℝ) : ℝ :=
  let K := ⌈112 * |σ| + 18⌉₊
  (2 + 7 * |σ| * (K : ℝ)) * (2 : ℝ) ^ K

theorem moranSelectedTraceChain_ancestry_expMoment_le
    (hNlarge : 2 * (θA + θB + ρ + |σ|) ≤ (N : ℝ)) (j : ℕ)
    (a : MoranAncestryTrace N KA KB) :
    (moranSelectedTraceChain hN σ hA hB hρ hNθ hπA0 hπB0 hπA hπB i₀).expectN j
      (fun b => (2 : ℝ) ^ moranAncestrySize b) a ≤
        max ((2 : ℝ) ^ moranAncestrySize a) (moranAncestryExpBound σ) := by
  classical
  let T := moranSelectedTraceChain hN σ hA hB hρ hNθ hπA0 hπB0 hπA hπB i₀
  let f (b : MoranAncestryTrace N KA KB) : ℝ := (2 : ℝ) ^ moranAncestrySize b
  let A := moranAncestryExpBound σ
  let d : ℝ := ((N : ℝ)^2)⁻¹
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hd0 : 0 ≤ d := by dsimp only [d]; positivity
  have hd1 : d ≤ 1 := by
    dsimp only [d]
    apply inv_le_one_of_one_le₀
    exact one_le_pow₀ hN1
  have hmass (b : MoranAncestryTrace N KA KB) :
      T.expect f b - f b ≤ (7 * f b) * T.expect
        (fun c => if moranAncestrySize b < moranAncestrySize c then 1 else 0) b -
        (f b / 2) * T.expect
          (fun c => if moranAncestrySize c < moranAncestrySize b then 1 else 0) b := by
    let w := moranSelectedLabelWeight N θA θB ρ σ πA πB
    have hnorm : ∑ e, w e = 1 := sum_moranSelectedLabelWeight hN θA θB ρ σ hπA hπB
    have hs (G : MoranAncestryTrace N KA KB → ℝ) :
        T.expect G b = ∑ e, w e * G (moranSelectedLabelTrace i₀ σ b e) :=
      FinChain.expect_ofWeightedUpdate _ _ _ _ _ _
    simp only [hs, mul_sum]
    nth_rw 1 [← one_mul (f b), ← hnorm, sum_mul]
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    apply sum_le_sum
    intro e _
    rw [← mul_left_comm (w e) (7 * f b), ← mul_left_comm (w e) (f b / 2),
      ← mul_sub, ← mul_sub]
    apply mul_le_mul_of_nonneg_left _ (moranSelectedLabelWeight_nonneg hN hA hB hρ hNθ hπA0 hπB0 e)
    let c := moranSelectedLabelTrace i₀ σ b e
    change f c - f b ≤ (7 * f b) *
      (if moranAncestrySize b < moranAncestrySize c then 1 else 0) -
        (f b / 2) * (if moranAncestrySize c < moranAncestrySize b then 1 else 0)
    rcases lt_trichotomy (moranAncestrySize c) (moranAncestrySize b) with ht | ht | ht
    · have hpow : f c * 2 ≤ f b := by
        dsimp only [f]
        rw [← pow_succ]
        exact pow_le_pow_right₀ (by norm_num) (Nat.succ_le_iff.mpr ht)
      simp only [ite_eq_right (not_lt_of_ge ht.le), ite_eq_left ht, mul_zero, mul_one]
      linarith only [hpow]
    · simp [f, ht]
    · have hpow : f c ≤ f b * 8 := by
        dsimp only [f]
        rw [show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (moranAncestrySize_selectedLabelTrace_le i₀ σ b e)
      simp only [ite_eq_left ht, ite_eq_right (not_lt_of_ge ht.le), mul_one, mul_zero, sub_zero]
      linarith only [hpow]
  have hstep (b : MoranAncestryTrace N KA KB) :
      T.expect f b ≤ (1 - d) * f b + d * A := by
    let k := moranAncestrySize b
    let K := ⌈112 * |σ| + 18⌉₊
    have hK : 112 * |σ| + 18 ≤ (K : ℝ) := Nat.le_ceil _
    have hA0 : 0 ≤ A := by dsimp only [A, moranAncestryExpBound]; positivity
    have hf0 : 0 ≤ f b := by dsimp only [f]; positivity
    have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
    have hu := moranSelectedTraceChain_birth_probability_le hN σ hA hB hρ hNθ
      hπA0 hπB0 hπA hπB i₀ b
    have hl := moranSelectedTraceChain_death_probability_ge hN σ hA hB hρ hNθ
      hπA0 hπB0 hπA hπB i₀ hNlarge b
    have hD : ((k : ℝ)^2 / 2 - k) / 4 ≤ ancestryDeathBound (min θA θB) k := by
      unfold ancestryDeathBound
      linarith only [le_max_right 0 ((k : ℝ)^2 / 2 - k),
        mul_nonneg (le_min hA hB) hk0]
    have hu' := mul_le_mul_of_nonneg_left hu (mul_nonneg (by norm_num : 0 ≤ (7 : ℝ)) hf0)
    have hhalf : 0 ≤ f b / 2 := by positivity
    have hl' := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hD hd0).trans hl) hhalf
    have hbd : T.expect f b - f b ≤
        d * (f b * (7 * |σ| * (k : ℝ) - ((k : ℝ)^2 / 2 - k) / 8)) := by
      have hh := (hmass b).trans (sub_le_sub hu' hl')
      apply hh.trans_eq
      dsimp only [d, k]
      ring
    by_cases hb : K ≤ k
    · have hk : 112 * |σ| + 18 ≤ (k : ℝ) := hK.trans (by exact_mod_cast hb)
      have hcoef : 7 * |σ| * (k : ℝ) - ((k : ℝ)^2 / 2 - k) / 8 ≤ -1 := by
        have hk1 : 1 ≤ (k : ℝ) := by linarith [abs_nonneg σ]
        nlinarith only [hk1, mul_nonneg hk0 (show 0 ≤ (k : ℝ) - (112 * |σ| + 18)
          from sub_nonneg.mpr hk)]
      have hh := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hcoef hf0) hd0
      nlinarith only [hbd, hh, mul_nonneg hd0 hA0]
    · have hk : k ≤ K := Nat.le_of_lt (Nat.lt_of_not_ge hb)
      have hk' : (k : ℝ) ≤ K := by exact_mod_cast hk
      have hcoef : 7 * |σ| * (k : ℝ) - ((k : ℝ)^2 / 2 - k) / 8 + 1 ≤
          2 + 7 * |σ| * (K : ℝ) := by
        have hkc := mul_le_mul_of_nonneg_left hk'
          (show 0 ≤ 7 * |σ| by positivity)
        nlinarith only [hkc, sq_nonneg ((k : ℝ) - 1)]
      have hfK : f b ≤ (2 : ℝ) ^ K := pow_le_pow_right₀ (by norm_num) hk
      have hh : f b * (7 * |σ| * (k : ℝ) - ((k : ℝ)^2 / 2 - k) / 8 + 1) ≤ A := by
        exact (mul_le_mul_of_nonneg_left hcoef hf0).trans (by
          change f b * (2 + 7 * |σ| * (K : ℝ)) ≤ (2 + 7 * |σ| * (K : ℝ)) * 2 ^ K
          rw [mul_comm (f b)]
          exact mul_le_mul_of_nonneg_left hfK (by positivity))
      have hha := mul_le_mul_of_nonneg_left hh hd0
      nlinarith only [hbd, hha]
  let C := max (f a) A
  change T.expectN j f a ≤ C
  induction j with
  | zero => simpa only [FinChain.expectN_zero] using le_max_left (f a) A
  | succ j ih =>
      rw [T.expectN_succ']
      have h := T.expectN_mono j hstep a
      change T.expectN j (T.expect f) a ≤
        T.expectN j ((1 - d) • f + fun _ => d * A) a at h
      rw [T.expectN_add_fun, T.expectN_smul, T.expectN_const] at h
      change _ ≤ (1 - d) * T.expectN j f a + d * A at h
      refine h.trans ?_
      have h₁ := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hd1)
      have h₂ := mul_le_mul_of_nonneg_left (le_max_right (f a) A) hd0
      change d * A ≤ d * C at h₂
      nlinarith only [h₁, h₂]

theorem moranSelectedTraceChain_ancestry_moment_le
    (hNlarge : 2 * (θA + θB + ρ + |σ|) ≤ (N : ℝ)) (j m : ℕ)
    (a : MoranAncestryTrace N KA KB) :
    (moranSelectedTraceChain hN σ hA hB hρ hNθ hπA0 hπB0 hπA hπB i₀).expectN j
      (fun b => (moranAncestrySize b : ℝ) ^ m) a ≤
        ((m.factorial : ℝ) / (Real.log 2) ^ m) *
          max ((2 : ℝ) ^ moranAncestrySize a) (moranAncestryExpBound σ) := by
  classical
  let T := moranSelectedTraceChain hN σ hA hB hρ hNθ hπA0 hπB0 hπA hπB i₀
  let C := (m.factorial : ℝ) / (Real.log 2) ^ m
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hFac : 0 < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hPow (k : ℕ) : (k : ℝ) ^ m ≤ C * (2 : ℝ) ^ k := by
    have h := Real.pow_div_factorial_le_exp ((k : ℝ) * Real.log 2)
      (mul_nonneg (Nat.cast_nonneg k) hlog.le) m
    rw [mul_pow, Real.exp_nat_mul, Real.exp_log (by norm_num)] at h
    have h' := (div_le_iff₀ hFac).1 h
    dsimp only [C]
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (pow_pos hlog _)).2
    rw [mul_comm (m.factorial : ℝ)]
    exact h'
  have hs := T.expectN_mono j (fun b => hPow (moranAncestrySize b)) a
  change _ ≤ T.expectN j (C • fun b => (2 : ℝ) ^ moranAncestrySize b) a at hs
  rw [T.expectN_smul] at hs
  change _ ≤ C * T.expectN j (fun b => (2 : ℝ) ^ moranAncestrySize b) a at hs
  exact hs.trans (mul_le_mul_of_nonneg_left
    (moranSelectedTraceChain_ancestry_expMoment_le σ hN hA hB hρ hNθ
      hπA0 hπB0 hπA hπB i₀ hNlarge j a) (div_nonneg hFac.le (pow_nonneg hlog.le _)))

theorem moranSelectedTraceChain_terminalGamete_moment_le
    (hNlarge : 2 * (θA + θB + ρ + |σ|) ≤ (N : ℝ)) (j m : ℕ) (k : Fin N) :
    (moranSelectedTraceChain hN σ hA hB hρ hNθ hπA0 hπB0 hπA hπB i₀).expectN j
      (fun b => (moranAncestrySize b : ℝ) ^ m) (moranTerminalGameteTrace k) ≤
        ((m.factorial : ℝ) / (Real.log 2) ^ m) * max 4 (moranAncestryExpBound σ) := by
  have h := moranSelectedTraceChain_ancestry_moment_le σ hN hA hB hρ hNθ
    hπA0 hπB0 hπA hπB i₀ hNlarge j m (moranTerminalGameteTrace k)
  norm_num at h
  exact h

end Rhone.Diffusion
