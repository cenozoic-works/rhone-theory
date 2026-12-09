/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Duality.MoranMutationFunctionDuality
public import Rhone.MarkovChain.Cannings
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Finite Moran mutation along merger paths

The ancestral arity decreases by one at every marked merger. Grouping by the
last merger gives a finite renewal expansion for expectations of the
function-valued ancestral process.

Sources: etheridge2009_orsay, notes 2, Definition 1.11 and §1.7;
birkner_blath_mohle_steinrucken_tams2009, §5.2, (5.4)–(5.5).
-/

@[expose] public section

namespace Rhone.Coalescent

open NormedSpace MeasureTheory
open scoped Matrix.Norms.Operator

noncomputable section

variable {S : Type*} [Fintype S] [DecidableEq S]

private theorem matrix_duhamel_entries (A D : Matrix S S ℝ) (t : ℝ) (i j : S) :
    exp (t • D) i j = exp (t • A) i j +
      ∫ u in (0 : ℝ)..t, (exp ((t - u) • A) * (D - A) * exp (u • D)) i j := by
  let L : Matrix S S ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i j)
  have hd (u : ℝ) : HasDerivAt (fun v => exp ((t - v) • A) * exp (v • D))
      (exp ((t - u) • A) * (D - A) * exp (u • D)) u := by
    have ha := (hasDerivAt_exp_smul_const (𝕂 := ℝ) A (t - u)).scomp u
      ((hasDerivAt_id u).const_sub t)
    have hb := hasDerivAt_exp_smul_const' (𝕂 := ℝ) D u
    convert ha.mul hb using 1
    all_goals first
      | rfl
      | simp only [neg_smul, one_smul, neg_mul, Function.comp_apply]
        noncomm_ring
        exact add_comm _ _
  have he (u : ℝ) : HasDerivAt (fun v => (exp ((t - v) • A) * exp (v • D)) i j)
      ((exp ((t - u) • A) * (D - A) * exp (u • D)) i j) u := by
    exact (L.hasFDerivAt (x := exp ((t - u) • A) * exp (u • D))).comp_hasDerivAt u (hd u)
  have hcA : Continuous (fun u : ℝ => exp (u • A)) :=
    continuous_iff_continuousAt.mpr fun u => (hasDerivAt_exp_smul_const (𝕂 := ℝ) A u).continuousAt
  have hcD : Continuous (fun u : ℝ => exp (u • D)) :=
    continuous_iff_continuousAt.mpr fun u => (hasDerivAt_exp_smul_const (𝕂 := ℝ) D u).continuousAt
  have hcont : Continuous (fun u : ℝ => (exp ((t - u) • A) * (D - A) * exp (u • D)) i j) :=
    L.continuous.comp (((hcA.comp (continuous_const.sub continuous_id)).mul
      (continuous_const (y := D - A))).mul hcD)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => he u)
    (hcont.intervalIntegrable 0 t)]
  simp

open Finset in
omit [DecidableEq S] in
private theorem matrix_mul_grade (grade : S → ℕ) (A J : Matrix S S ℝ)
    (hA : ∀ i j, grade i ≠ grade j → A i j = 0)
    (hJ : ∀ i j, grade i + 1 ≠ grade j → J i j = 0)
    (i j : S) (hij : grade i + 1 ≠ grade j) : (A * J) i j = 0 := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases h : grade i = grade k
  · rw [hJ k j (by rwa [← h]), mul_zero]
  · rw [hA i k h, zero_mul]

/-- Finite iteration of the integral that inserts the last merger into a path. -/
def pathIterate (P : ℝ → Matrix S S ℝ) (J : Matrix S S ℝ) :
    ℕ → ℝ → Matrix S S ℝ
  | 0, t => P t
  | k + 1, t => fun i j => P t i j +
      ∫ u in (0 : ℝ)..t, (P (t - u) * J * pathIterate P J k u) i j

open Finset in
omit [DecidableEq S] in
private theorem pathIterate_eq_of_renewal (grade : S → ℕ) (M : ℕ)
    (P F : ℝ → Matrix S S ℝ) (J : Matrix S S ℝ) (hM : ∀ i, grade i ≤ M)
    (hP : ∀ t i j, grade i ≠ grade j → P t i j = 0)
    (hJ : ∀ i j, grade i + 1 ≠ grade j → J i j = 0)
    (hF : ∀ t i j, F t i j = P t i j +
      ∫ u in (0 : ℝ)..t, (P (t - u) * J * F u) i j)
    (k : ℕ) (i j : S) (t : ℝ) (hi : M ≤ grade i + k) :
    pathIterate P J k t i j = F t i j := by
  induction k generalizing i j t with
  | zero =>
    rw [pathIterate, hF]
    have hzero (u : ℝ) : (P (t - u) * J * F u) i j = 0 := by
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro l _
      rw [matrix_mul_grade grade _ _ (hP _) hJ i l (by have := hM l; omega), zero_mul]
    simp_rw [hzero, intervalIntegral.integral_zero, add_zero]
  | succ k ih =>
    rw [pathIterate, hF]
    change P t i j + (∫ u in (0 : ℝ)..t, (P (t - u) * J * pathIterate P J k u) i j) =
      P t i j + (∫ u in (0 : ℝ)..t, (P (t - u) * J * F u) i j)
    apply congrArg (P t i j + ·)
    apply intervalIntegral.integral_congr
    intro u _
    change (P (t - u) * J * pathIterate P J k u) i j = (P (t - u) * J * F u) i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro l _
    by_cases hel : grade i + 1 = grade l
    · rw [ih l j u (by omega)]
    · rw [matrix_mul_grade grade _ _ (hP _) hJ i l hel, zero_mul, zero_mul]

open Finset

variable {E : Type*} [Fintype E] [DecidableEq E]

def moranHoldGenerator (B : Matrix E E ℝ) (M : ℕ) : Matrix (DualIdx E M) (DualIdx E M) ℝ :=
  fun a b => (∑ k : Fin a.1, ∑ y, B (a.2 k) y *
      if b = ⟨a.1, Function.update a.2 k y⟩ then 1 else 0) -
    if a = b then (a.1 : ℝ) * ((a.1 : ℝ) - 1) / M else 0

private theorem moranHoldGenerator_action (B : Matrix E E ℝ) (M : ℕ)
    (v : DualIdx E M → ℝ) (a : DualIdx E M) :
    (moranHoldGenerator B M).mulVec v a =
      (∑ k : Fin a.1, ∑ y, B (a.2 k) y * v ⟨a.1, Function.update a.2 k y⟩) -
        ((a.1 : ℝ) * ((a.1 : ℝ) - 1) / M) * v a := by
  unfold Matrix.mulVec dotProduct moranHoldGenerator
  simp only [sub_mul, sum_sub_distrib, sum_mul]
  congr 1
  · rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    simp [ite_mul]
  · simp [ite_mul]

private theorem moranHoldGenerator_grade (B : Matrix E E ℝ) (M : ℕ) (a b : DualIdx E M)
    (h : (a.1 : ℕ) ≠ b.1) : moranHoldGenerator B M a b = 0 := by
  have hne : a ≠ b := fun eq => h (congrArg (fun x : DualIdx E M => (x.1 : ℕ)) eq)
  have hne' (k : Fin a.1) (y : E) : b ≠ ⟨a.1, Function.update a.2 k y⟩ :=
    fun eq => h ((congrArg (fun x : DualIdx E M => (x.1 : ℕ)) eq).symm)
  simp [moranHoldGenerator, hne, hne']

private theorem dualGenMatrix_action (B : Matrix E E ℝ) (M : ℕ) (u : DualIdx E M → ℝ) :
    (dualGenMatrix B M).mulVec u = moranMutDualGen B M u := by
  rw [dualGenMatrix, ← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  rfl

/-- Each last-merger mark identifies the two indicated coordinates and contributes
rate `2 / M`. The condition `k < l` counts each unordered pair once. -/
theorem moranAncestralMerger_action (B : Matrix E E ℝ) (M : ℕ)
    (u : DualIdx E M → ℝ) (a : DualIdx E M) :
    ((dualGenMatrix B M - moranHoldGenerator B M).mulVec u) a =
      if h : (a.1 : ℕ) + 1 ≤ M then
        (2 / (M : ℝ)) * ∑ l : Fin ((a.1 : ℕ) + 1), ∑ k : Fin a.1,
          if (k : ℕ) < l then
            u ⟨⟨(a.1 : ℕ) + 1, by omega⟩, Fin.insertNth (α := fun _ => E) l (a.2 k) a.2⟩
          else 0
      else 0 := by
  have hsub : ((dualGenMatrix B M - moranHoldGenerator B M).mulVec u) a =
      ((dualGenMatrix B M).mulVec u) a - ((moranHoldGenerator B M).mulVec u) a := by
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, sub_mul, sum_sub_distrib]
  rw [hsub, dualGenMatrix_action, moranHoldGenerator_action]
  unfold moranMutDualGen
  ring

private theorem sum_fin_val_real (m : ℕ) :
    (∑ l : Fin m, ((l : ℕ) : ℝ)) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_succ, ih]
    ring

/-- The rates of all pair marks at arity `m + 1` add up to the rate of
leaving the hold at that arity. -/
theorem moranAncestralMerger_sum_rates (M m : ℕ) :
    (∑ l : Fin (m + 1), ∑ k : Fin m,
      if (k : ℕ) < (l : ℕ) then 2 / (M : ℝ) else 0) =
      ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1) / M := by
  have hmark (l : Fin (m + 1)) :
      (∑ k : Fin m, if (k : ℕ) < (l : ℕ) then 2 / (M : ℝ) else 0) =
        (2 / (M : ℝ)) * ((l : ℕ) : ℝ) := by
    rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul,
      Fin.card_filter_val_lt, min_eq_right (Nat.le_of_lt_succ l.isLt), mul_comm]
  simp_rw [hmark, ← Finset.mul_sum, sum_fin_val_real]
  ring

private theorem moranJumpGenerator_grade (B : Matrix E E ℝ) (M : ℕ) (a b : DualIdx E M)
    (h : (a.1 : ℕ) + 1 ≠ b.1) :
    (dualGenMatrix B M - moranHoldGenerator B M) a b = 0 := by
  have hm (A : Matrix (DualIdx E M) (DualIdx E M) ℝ) :
      A.mulVec (Pi.single b 1) a = A a b := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite]
  rw [← hm (dualGenMatrix B M - moranHoldGenerator B M), moranAncestralMerger_action]
  split_ifs with hM
  · have hz (l : Fin ((a.1 : ℕ) + 1)) (k : Fin a.1) :
        (Pi.single b 1 : DualIdx E M → ℝ)
          (⟨⟨(a.1 : ℕ) + 1, by omega⟩, Fin.insertNth (α := fun _ => E) l (a.2 k) a.2⟩ :
            DualIdx E M) = 0 := by
      apply Pi.single_eq_of_ne
      intro he
      exact h (congrArg (fun x : DualIdx E M => (x.1 : ℕ)) he)
    simp [hz]
  · rfl

open Finset in
private theorem matrix_exp_grade {A : Matrix S S ℝ} (grade : S → ℕ)
    (hA : ∀ i j, grade i ≠ grade j → A i j = 0) (t : ℝ)
    (i j : S) (hij : grade i ≠ grade j) : exp (t • A) i j = 0 := by
  have hp (n : ℕ) (i j : S) (hij : grade i ≠ grade j) : ((t • A) ^ n) i j = 0 := by
    induction n generalizing i j with
    | zero =>
      have hne : i ≠ j := fun he => hij (congrArg grade he)
      simp [hne]
    | succ n ih =>
      rw [pow_succ, Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro k _
      by_cases h : grade i = grade k
      · rw [Matrix.smul_apply, hA k j (by rwa [← h]), smul_zero, mul_zero]
      · rw [ih i k h, zero_mul]
  let L : Matrix S S ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i j)
  have hh := L.hasSum (exp_series_hasSum_exp' (𝕂 := ℝ) (t • A))
  have hz (n : ℕ) : L (((n.factorial : ℝ)⁻¹) • (t • A) ^ n) = 0 := by
    change (((n.factorial : ℝ)⁻¹) • (t • A) ^ n) i j = 0
    rw [Matrix.smul_apply, hp n i j hij, smul_zero]
  simp only [hz] at hh
  exact hh.unique hasSum_zero

/-- The no-merger contribution is exponential survival times independent mutation
on all active coordinates. -/
def moranAncestralHold (B : Matrix E E ℝ) (M : ℕ) (t : ℝ) :
    Matrix (DualIdx E M) (DualIdx E M) ℝ :=
  fun a b =>
    if h : a.1 = b.1 then
      Real.exp (-(((a.1 : ℝ) * ((a.1 : ℝ) - 1) / M) * t)) *
        ∏ k : Fin a.1, exp (t • B) (a.2 k) (b.2 (Fin.cast (congrArg Fin.val h) k))
    else 0

/-- Summing the no-merger kernel over final types leaves just the waiting-time
survival probability. -/
theorem moranAncestralHold_sum (B : Matrix E E ℝ)
    (hB : ∀ x y, x ≠ y → 0 ≤ B x y) (hB0 : ∀ x, ∑ y, B x y = 0)
    (M : ℕ) (m : Fin (M + 1)) (x : Fin m → E) (t : ℝ) :
    (∑ y : Fin m → E, moranAncestralHold B M t ⟨m, x⟩ ⟨m, y⟩) =
      Real.exp (-(((m : ℝ) * ((m : ℝ) - 1) / M) * t)) := by
  let R : MarkovChain.RateChain E := ⟨B, hB, hB0⟩
  simp only [moranAncestralHold, dite_true, Fin.cast_eq_self, ← mul_sum]
  rw [← Fintype.prod_sum]
  have hrow (k : Fin m) : (∑ e, exp (t • B) (x k) e) = 1 :=
    R.semigroup_row_sum t (x k)
  simp only [hrow, prod_const_one, mul_one]

private theorem hasDerivAt_exp_entry (A : Matrix S S ℝ) (t : ℝ) (i j : S) :
    HasDerivAt (fun u => exp (u • A) i j) ((A * exp (t • A)) i j) t :=
  by
    let L : Matrix S S ℝ →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i j)
    have h := (L.hasFDerivAt (x := exp (t • A))).comp_hasDerivAt t
      (hasDerivAt_exp_smul_const' (𝕂 := ℝ) A t)
    exact h

private theorem moranAncestralHold_update (B : Matrix E E ℝ) (M : ℕ) (t : ℝ)
    (m : Fin (M + 1)) (x y : Fin m → E) (k : Fin m) (e : E) :
    moranAncestralHold B M t ⟨m, Function.update x k e⟩ ⟨m, y⟩ =
      Real.exp (-(((m : ℝ) * ((m : ℝ) - 1) / M) * t)) *
        ((∏ l ∈ univ.erase k, exp (t • B) (x l) (y l)) * exp (t • B) e (y k)) := by
  simp only [moranAncestralHold, dite_true, Fin.cast_eq_self]
  congr 1
  rw [← Finset.prod_erase_mul _ _ (mem_univ k), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun l hl => by rw [Function.update_of_ne (ne_of_mem_erase hl)]

private theorem hasDerivAt_moranAncestralHold (B : Matrix E E ℝ) (M : ℕ)
    (t : ℝ) (a b : DualIdx E M) :
    HasDerivAt (fun u => moranAncestralHold B M u a b)
      ((moranHoldGenerator B M * moranAncestralHold B M t) a b) t := by
  change HasDerivAt _ ((moranHoldGenerator B M).mulVec (fun c =>
    moranAncestralHold B M t c b) a) t
  rw [moranHoldGenerator_action]
  obtain ⟨m, x⟩ := a
  obtain ⟨m', y⟩ := b
  by_cases h : m = m'
  · subst m'
    let rate : ℝ := (m : ℝ) * ((m : ℝ) - 1) / M
    have hs : HasDerivAt (fun u : ℝ => Real.exp (-(rate * u)))
        (-rate * Real.exp (-(rate * t))) t := by
      simpa [mul_comm] using (((hasDerivAt_id t).const_mul rate).neg.exp)
    have hp := HasDerivAt.fun_finsetProd (u := univ) fun k _ =>
      hasDerivAt_exp_entry B t (x k) (y k)
    simp only [moranAncestralHold_update]
    simp only [moranAncestralHold, dite_true, Fin.cast_eq_self]
    simp only [Matrix.mul_apply, smul_eq_mul] at hp
    convert hs.mul hp using 1
    have hsums :
        (∑ k : Fin m, ∑ e : E,
          B (x k) e * (Real.exp (-(rate * t)) *
            ((∏ l ∈ univ.erase k, exp (t • B) (x l) (y l)) * exp (t • B) e (y k)))) =
        Real.exp (-(rate * t)) * ∑ k : Fin m,
          (∏ l ∈ univ.erase k, exp (t • B) (x l) (y l)) *
            (∑ e : E, B (x k) e * exp (t • B) e (y k)) := by
      simp only [Finset.mul_sum]
      refine sum_congr rfl fun k _ => sum_congr rfl fun e _ => ?_
      ring
    rw [hsums]
    ring
  · simpa [moranAncestralHold, h] using (hasDerivAt_const t (0 : ℝ))

private theorem moranAncestralHold_zero (B : Matrix E E ℝ) (M : ℕ) :
    moranAncestralHold B M 0 = 1 := by
  ext ⟨m, x⟩ ⟨m', y⟩
  by_cases h : m = m'
  · subst m'
    by_cases he : x = y
    · subst y
      simp [moranAncestralHold]
    · have hn : ∃ k, x k ≠ y k := by
        by_contra! hall
        exact he (funext hall)
      obtain ⟨k, hk⟩ := hn
      have hprod : (∏ l : Fin m, (1 : Matrix E E ℝ) (x l) (y l)) = 0 :=
        Finset.prod_eq_zero (mem_univ k) (by simp [hk])
      have hne : (⟨m, x⟩ : DualIdx E M) ≠ ⟨m, y⟩ := by simpa using he
      rw [Matrix.one_apply, ite_eq_right hne]
      simpa only [moranAncestralHold, dite_true, Fin.cast_eq_self, zero_smul, exp_zero,
        mul_zero, neg_zero, Real.exp_zero, one_mul] using hprod
  · have hne : (⟨m, x⟩ : DualIdx E M) ≠ ⟨m', y⟩ :=
      fun he => h (congrArg Sigma.fst he)
    simp [moranAncestralHold, h, hne]

private theorem moranAncestralHold_eq_exp (B : Matrix E E ℝ) (M : ℕ) (t : ℝ) :
    moranAncestralHold B M t = exp (t • moranHoldGenerator B M) := by
  let A := moranHoldGenerator B M
  let F := moranAncestralHold B M
  ext i j
  have hd (s : ℝ) :
      HasDerivAt (fun u => (exp ((t - u) • A) * F u) i j) 0 s := by
    have he (k : DualIdx E M) :
        HasDerivAt (fun u => exp ((t - u) • A) i k)
          (-((exp ((t - s) • A) * A) i k)) s := by
      let L : Matrix (DualIdx E M) (DualIdx E M) ℝ →L[ℝ] ℝ :=
        LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i k)
      have ha : HasDerivAt (fun u => exp (u • A) i k) ((exp ((t - s) • A) * A) i k) (t - s) := by
        exact (L.hasFDerivAt (x := exp ((t - s) • A))).comp_hasDerivAt (t - s)
          (hasDerivAt_exp_smul_const (𝕂 := ℝ) A (t - s))
      have hs : HasDerivAt (fun u : ℝ => t - u) (-1) s :=
        (hasDerivAt_id s).const_sub t
      convert ha.comp s hs using 1 <;> first | rfl | ring
    have h := HasDerivAt.fun_sum (u := univ) fun k _ =>
      (he k).mul (hasDerivAt_moranAncestralHold B M s k j)
    have hz : (∑ k, (-((exp ((t - s) • A) * A) i k) * F s k j +
        exp ((t - s) • A) i k * (A * F s) k j)) = 0 := by
      rw [sum_add_distrib]
      simp only [neg_mul, sum_neg_distrib]
      change -((exp ((t - s) • A) * A) * F s) i j + (exp ((t - s) • A) * (A * F s)) i j = 0
      rw [Matrix.mul_assoc, neg_add_cancel]
    rw [← hz]
    exact h
  have h := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  simpa [F, A, moranAncestralHold_zero] using h

/-- Sum of the path integrals with at most `k` mergers. Within each hold
the integrand uses independent mutation and exponential survival. Each marked
merger multiplies by its rate and identifies its two coordinates. -/
def moranMergerPathUpTo (B : Matrix E E ℝ) (M k : ℕ) :
    ℝ → Matrix (DualIdx E M) (DualIdx E M) ℝ :=
  pathIterate (moranAncestralHold B M)
    (dualGenMatrix B M - moranHoldGenerator B M) k

theorem moranMergerPathUpTo_zero (B : Matrix E E ℝ) (M : ℕ) :
    moranMergerPathUpTo B M 0 = moranAncestralHold B M := rfl

/-- Integrating over the last marked merger adds paths with a merger to
the no-merger contribution. Recursive integrals run over earlier merger times. -/
theorem moranMergerPathUpTo_succ (B : Matrix E E ℝ) (M k : ℕ) (t : ℝ)
    (a b : DualIdx E M) :
    moranMergerPathUpTo B M (k + 1) t a b = moranAncestralHold B M t a b +
      ∫ u in (0 : ℝ)..t,
        (moranAncestralHold B M (t - u) * (dualGenMatrix B M - moranHoldGenerator B M) *
          moranMergerPathUpTo B M k u) a b := rfl

/-- The full merger-path integral. The initial arity is at most `M`, so
allowing `M` mergers covers every history. -/
def moranMergerPathKernel (B : Matrix E E ℝ) (M : ℕ) :
    ℝ → Matrix (DualIdx E M) (DualIdx E M) ℝ :=
  moranMergerPathUpTo B M M

theorem moranMergerPathKernel_eq_exp (B : Matrix E E ℝ) (M : ℕ) (t : ℝ) :
    moranMergerPathKernel B M t = exp (t • dualGenMatrix B M) := by
  have hold := funext (moranAncestralHold_eq_exp B M)
  unfold moranMergerPathKernel moranMergerPathUpTo
  rw [hold]
  ext i j
  exact pathIterate_eq_of_renewal (fun a : DualIdx E M => (a.1 : ℕ)) M
    (fun t => exp (t • moranHoldGenerator B M)) (fun t => exp (t • dualGenMatrix B M))
    (dualGenMatrix B M - moranHoldGenerator B M)
    (fun a => Nat.lt_succ_iff.mp a.1.isLt)
    (matrix_exp_grade _ (moranHoldGenerator_grade B M))
    (moranJumpGenerator_grade B M)
    (matrix_duhamel_entries (moranHoldGenerator B M) (dualGenMatrix B M))
    M i j t (by omega)

theorem moran_mutation_function_duality_path (B : Matrix E E ℝ)
    (hB : ∀ x y, x ≠ y → 0 ≤ B x y) (hB0 : ∀ x, ∑ y, B x y = 0)
    (M n : ℕ) (hn : n ≤ M) (f : (Fin n → E) → ℝ) (t : ℝ) (z : Fin M → E) :
    ∑ z' : Fin M → E, (moranMutRateChain B hB hB0 M).semigroup t z z' * sampleInj M n f z' =
      pairH M ((moranMergerPathKernel B M t).mulVec (moranTestVec M n f)) z := by
  rw [moranMergerPathKernel_eq_exp]
  exact moran_mutation_function_duality_sample B hB hB0 M n hn f t z

/-- A parent/victim mark changes the parent of just the victim label. -/
def oneReplacementParent {M : ℕ} (pd : Fin M × Fin M) (k : Fin M) : Fin M :=
  if k = pd.2 then pd.1 else k

/-- The labelled parent map realizes the exchangeable offspring counts
of the Moran Cannings mark law. -/
theorem oneReplacementParent_offspring (M : ℕ) (hM : 0 < M)
    (pd : Fin M × Fin M) (i : Fin M) :
    (univ.filter fun k => oneReplacementParent pd k = i).card =
      (MarkovChain.moranModel M hM).ν pd i := by
  have hmark (k : Fin M) :
      (if oneReplacementParent pd k = i then (1 : ℕ) else 0) =
        (if k = i then (if i = pd.2 then 0 else 1) else 0) +
          (if k = pd.2 then (if i = pd.1 then 1 else 0) else 0) := by
    by_cases hv : k = pd.2
    · subst k
      by_cases hi : pd.2 = i <;> simp [oneReplacementParent, hi, eq_comm]
    · by_cases hi : k = i
      · subst k
        simp [oneReplacementParent, hv]
      · simp [oneReplacementParent, hv, hi]
  calc
    _ = ∑ k : Fin M, if oneReplacementParent pd k = i then (1 : ℕ) else 0 := by
      simp
    _ = _ := by
      simp only [hmark, sum_add_distrib, sum_ite_eq', mem_univ, ite_true,
        MarkovChain.moranModel, MarkovChain.moranOffspring]

omit [Fintype E] [DecidableEq E] in
private theorem oneReplacementParent_update {M : ℕ} (pd : Fin M × Fin M) (z : Fin M → E) :
    (z ∘ oneReplacementParent pd) = Function.update z pd.2 (z pd.1) := by
  funext k
  by_cases hk : k = pd.2
  · subst k
    simp [oneReplacementParent]
  · simp [oneReplacementParent, hk, Function.update_of_ne]

/-- The rate-`M` Poisson law on ordered parent/victim marks. The mark weights and
exchangeable offspring vector are those of `MarkovChain.moranModel`. -/
def poissonizedOneReplacementQ (B : Matrix E E ℝ) (M : ℕ) (hM : 0 < M) :
    Matrix (Fin M → E) (Fin M → E) ℝ :=
  fun z z' =>
    (∑ i, ∑ y, B (z i) y * (if z' = Function.update z i y then 1 else 0)) +
    (M : ℝ) * ∑ pd : Fin M × Fin M, (MarkovChain.moranModel M hM).w pd *
      ((if z' = z ∘ oneReplacementParent pd then 1 else 0) - (if z' = z then 1 else 0))

/-- Poissonization of the exchangeable one-replacement Cannings marks gives
the ordered-pair Moran generator, including the between-event mutation. -/
theorem poissonizedOneReplacementQ_eq_moranMutQ (B : Matrix E E ℝ) (M : ℕ) (hM : 0 < M) :
    poissonizedOneReplacementQ B M hM = moranMutQ B M := by
  ext z z'
  have hMr : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hc : (M : ℝ) * (1 / (M : ℝ) ^ 2) = 1 / M := by
    field_simp [hMr]
  have hmark (i j : Fin M) :
      ((if z' = Function.update z j (z i) then (1 : ℝ) else 0) - (if z' = z then 1 else 0)) =
      if i = j then 0 else
        ((if z' = Function.update z j (z i) then 1 else 0) - (if z' = z then 1 else 0)) := by
    by_cases hij : i = j
    · subst j
      simp
    · simp [hij]
  simp only [poissonizedOneReplacementQ, moranMutQ, MarkovChain.moranModel,
    oneReplacementParent_update, Fintype.sum_prod_type, ← Finset.mul_sum, ← mul_assoc, hc]
  congr 2
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => hmark i j

/-- The labelled continuous-time chain for the Poissonized Cannings subclass. -/
def poissonizedOneReplacementRateChain (B : Matrix E E ℝ)
    (hB : ∀ x y, x ≠ y → 0 ≤ B x y) (hB0 : ∀ x, ∑ y, B x y = 0)
    (M : ℕ) (hM : 0 < M) : MarkovChain.RateChain (Fin M → E) where
  Q := poissonizedOneReplacementQ B M hM
  off_diag_nonneg := by
    rw [poissonizedOneReplacementQ_eq_moranMutQ]
    exact (moranMutRateChain B hB hB0 M).off_diag_nonneg
  row_sum := by
    rw [poissonizedOneReplacementQ_eq_moranMutQ]
    exact (moranMutRateChain B hB hB0 M).row_sum

theorem poissonized_cannings_mutation_function_duality_path (B : Matrix E E ℝ)
    (hB : ∀ x y, x ≠ y → 0 ≤ B x y) (hB0 : ∀ x, ∑ y, B x y = 0)
    (M n : ℕ) (hM : 0 < M) (hn : n ≤ M) (f : (Fin n → E) → ℝ) (t : ℝ) (z : Fin M → E) :
    ∑ z' : Fin M → E,
      (poissonizedOneReplacementRateChain B hB hB0 M hM).semigroup t z z' * sampleInj M n f z' =
      pairH M ((moranMergerPathKernel B M t).mulVec (moranTestVec M n f)) z := by
  have h : poissonizedOneReplacementRateChain B hB hB0 M hM =
      moranMutRateChain B hB hB0 M := by
    have hext (R R' : MarkovChain.RateChain (Fin M → E)) (hQ : R.Q = R'.Q) : R = R' := by
      cases R
      cases R'
      cases hQ
      rfl
    exact hext _ _ (poissonizedOneReplacementQ_eq_moranMutQ B M hM)
  rw [h]
  exact moran_mutation_function_duality_path B hB hB0 M n hn f t z

end

end Rhone.Coalescent
