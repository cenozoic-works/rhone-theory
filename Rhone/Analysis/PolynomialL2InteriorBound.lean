/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Algebra.Polynomial

/-! # Bounding a polynomial on the unit interval from an interior squared integral -/

@[expose] public section

namespace Rhone.Analysis

open MeasureTheory Set Polynomial
open scoped BigOperators

private theorem polynomial_eval_abs_le_of_separated_nodes
    (p : ℝ[X]) {n : ℕ} (hp : p.natDegree ≤ n)
    (v : Fin (n + 1) → ℝ) (hv : ∀ i, v i ∈ Icc (0 : ℝ) 1) {d B : ℝ} (hd : 0 < d)
    (hsep : ∀ i j, i ≠ j → d ≤ |v i - v j|) (hB : ∀ i, |p.eval (v i)| ≤ B)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |p.eval x| ≤ ((n : ℝ) + 1) * d⁻¹ ^ n * B := by
  have hInj : Set.InjOn v (↑(Finset.univ : Finset (Fin (n + 1))) : Set (Fin (n + 1))) := by
    intro i _ j _ hij
    by_contra hne
    have h := hsep i j hne
    rw [hij, sub_self, abs_zero] at h
    exact hd.not_ge h
  have hdegree : p.degree < (Finset.univ : Finset (Fin (n + 1))).card := by
    refine p.degree_le_natDegree.trans_lt ?_
    simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_lt]
    exact Nat.lt_succ_of_le hp
  have hInterp : p.eval x = ∑ i, p.eval (v i) * (Lagrange.basis Finset.univ v i).eval x := by
    have he := congrArg (Polynomial.eval x) (Lagrange.eq_interpolate hInj hdegree)
    simpa only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C] using he
  have hBasis (i : Fin (n + 1)) : |(Lagrange.basis Finset.univ v i).eval x| ≤ d⁻¹ ^ n := by
    rw [Lagrange.basis, eval_prod, Finset.abs_prod]
    have hAbs (j : Fin (n + 1)) (hj : j ∈ Finset.univ.erase i) :
        |(Lagrange.basisDivisor (v i) (v j)).eval x| ≤ d⁻¹ := by
      have hn : |x - v j| ≤ 1 := abs_le.mpr ⟨by linarith [(hv j).2, hx.1],
        by linarith [(hv j).1, hx.2]⟩
      have hdij := hsep i j (Ne.symm (Finset.ne_of_mem_erase hj))
      simp only [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, abs_mul, abs_inv]
      calc
        _ ≤ |v i - v j|⁻¹ * 1 := mul_le_mul_of_nonneg_left hn (inv_nonneg.mpr (abs_nonneg _))
        _ ≤ _ := by rw [mul_one]; exact (inv_le_inv₀ (hd.trans_le hdij) hd).2 hdij
    calc
      _ ≤ ∏ _j ∈ (Finset.univ : Finset (Fin (n + 1))).erase i, d⁻¹ :=
        Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) hAbs
      _ = _ := by simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
  rw [hInterp]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin (n + 1), B * d⁻¹ ^ n := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul (hB i) (hBasis i) (abs_nonneg _) ((abs_nonneg _).trans (hB i))
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
        Nat.cast_one]
      ring

private theorem exists_polynomial_eval_sq_le_global_interval_average
    (p : ℝ[X]) {a b l r : ℝ} (hlr : l < r) (hsub : Icc l r ⊆ Icc a b) :
    ∃ x ∈ Icc l r, p.eval x ^ 2 ≤ (∫ y in Icc a b, p.eval y ^ 2) / (r - l) := by
  have hc : Continuous (fun x : ℝ => p.eval x ^ 2) := p.continuous.pow 2
  obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hlr.le) hc.continuousOn
  have hb : IntegrableOn (fun y => p.eval y ^ 2) (Icc a b) :=
    hc.continuousOn.integrableOn_compact isCompact_Icc
  have hi : IntegrableOn (fun y => p.eval y ^ 2) (Icc l r) := hb.mono_set hsub
  have hconst : IntegrableOn (fun _ : ℝ => p.eval x ^ 2) (Icc l r) :=
    continuousOn_const.integrableOn_compact isCompact_Icc
  have hLow := setIntegral_mono_on hconst hi measurableSet_Icc fun y hy => hmin hy
  have hHigh := setIntegral_mono_set hb (ae_of_all _ fun y => sq_nonneg (p.eval y))
    (ae_of_all _ hsub)
  have hVol : volume.real (Icc l r) = r - l := by
    rw [measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hlr.le)]
  refine ⟨x, hx, (le_div_iff₀ (sub_pos.mpr hlr)).mpr ?_⟩
  simpa only [setIntegral_const, smul_eq_mul, hVol, mul_comm (r - l)] using hLow.trans hHigh

theorem polynomial_eval_abs_le_of_interior_L2
    (p : ℝ[X]) {n : ℕ} (hp : p.natDegree ≤ n)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    let d := (b - a) / (2 * ((n : ℝ) + 1))
    |p.eval x| ≤ ((n : ℝ) + 1) * d⁻¹ ^ n *
      Real.sqrt ((∫ y in Icc a b, p.eval y ^ 2) / d) := by
  intro d
  have hd : 0 < d := div_pos (sub_pos.mpr hab) (by positivity)
  have hdEq : 2 * ((n : ℝ) + 1) * d = b - a := by
    dsimp only [d]
    field_simp
  let l (i : Fin (n + 1)) := a + 2 * (i.val : ℝ) * d
  let r (i : Fin (n + 1)) := l i + d
  have hr (i : Fin (n + 1)) : l i < r i := lt_add_of_pos_right _ hd
  have hl (i : Fin (n + 1)) : a ≤ l i := by
    dsimp only [l]
    exact le_add_of_nonneg_right (by positivity)
  have hupper (i : Fin (n + 1)) : r i ≤ b := by
    have hi : (i.val : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.le_of_lt_succ i.isLt)
    have hm := mul_le_mul_of_nonneg_right hi hd.le
    dsimp only [l, r]
    nlinarith
  have hw (i : Fin (n + 1)) : Icc (l i) (r i) ⊆ Icc a b :=
    Icc_subset_Icc (hl i) (hupper i)
  choose v hv hvb using fun i =>
    exists_polynomial_eval_sq_le_global_interval_average p (hr i) (hw i)
  have hnodes (i : Fin (n + 1)) : v i ∈ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc ha hb (hw i (hv i))
  have hcoeff (i : Fin (n + 1)) :
      |p.eval (v i)| ≤ Real.sqrt ((∫ y in Icc a b, p.eval y ^ 2) / d) := by
    apply Real.abs_le_sqrt
    simpa only [r, add_sub_cancel_left] using hvb i
  have hgap (i j : Fin (n + 1)) (hij : i < j) : d ≤ v j - v i := by
    have hi : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hij)
    have hm := mul_le_mul_of_nonneg_right hi hd.le
    have hi' := (hv i).2
    have hj' := (hv j).1
    dsimp only [l, r] at hi' hj'
    linarith
  have hsep (i j : Fin (n + 1)) (hne : i ≠ j) : d ≤ |v i - v j| := by
    rcases lt_or_gt_of_ne hne with hij | hji
    · calc
        d ≤ v j - v i := hgap i j hij
        _ = -(v i - v j) := by ring
        _ ≤ |v i - v j| := neg_le_abs _
    · exact (hgap j i hji).trans (le_abs_self _)
  exact polynomial_eval_abs_le_of_separated_nodes p hp v hnodes hd hsep hcoeff hx

end Rhone.Analysis
