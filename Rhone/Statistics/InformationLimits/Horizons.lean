/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Statistics.DependenceBudget.Transfer
public import Rhone.Statistics.DependentPairedTest.FiniteProbability
public import Rhone.Statistics.DependentPairedTest.FiniteProduct
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Non-asymptotic Le Cam, total-variation, and KL information horizons -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace Rhone.Statistics.InformationLimits

open DependenceBudget DependentPairedTest Filter

section PushforwardAndDPI

variable {X Y D : Type*} [Fintype X] [Fintype Y] [Fintype D]

def kernelPushforward (P : Law X) (K : X → Law Y) : Law Y where
  mass := fun y => ∑ x, P.mass x * (K x).mass y
  nonneg := fun y => Finset.sum_nonneg fun x _ => mul_nonneg (P.nonneg x) ((K x).nonneg y)
  total := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, fun x => (K x).total, mul_one, P.total]

def jointLaw (P : Law X) (K : X → Law Y) : Law (X × Y) where
  mass := fun xy => P.mass xy.1 * (K xy.1).mass xy.2
  nonneg := fun xy => mul_nonneg (P.nonneg xy.1) ((K xy.1).nonneg xy.2)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, fun x => (K x).total, mul_one, P.total]

def mapLaw (P : Law X) (f : X → D) : Law D where
  mass := fun d => by
    classical
    exact ∑ x, if f x = d then P.mass x else 0
  nonneg := fun d => by
    classical
    exact Finset.sum_nonneg fun x _ => by split_ifs <;> [exact P.nonneg x; exact le_rfl]
  total := by
    classical
    rw [Finset.sum_comm]
    have h : ∀ x : X, (∑ d : D, if f x = d then P.mass x else 0) = P.mass x := by
      intro x
      simp
    simp only [h, P.total]

def klDiv (P Q : Law X) : ℝ :=
  ∑ x, P.mass x * Real.log (P.mass x / Q.mass x)

theorem rejection_mapLaw (P : Law X) (f : X → D) (φ : D → ℝ) :
    rejection (mapLaw P f) φ = rejection P (fun x => φ (f x)) := by
  classical
  unfold rejection mapLaw
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  have h : (∑ d : D, (if f x = d then P.mass x else 0) * φ d) = P.mass x * φ (f x) := by
    simp
  exact h

theorem dpi_totalVariation_kernel (P Q : Law X) (K : X → Law Y) :
    totalVariation (kernelPushforward P K) (kernelPushforward Q K) ≤ totalVariation P Q := by
  unfold totalVariation kernelPushforward
  apply div_le_div_of_nonneg_right _ (by norm_num)
  calc
    ∑ y, |(∑ x, P.mass x * (K x).mass y) - ∑ x, Q.mass x * (K x).mass y|
        = ∑ y, |∑ x, (P.mass x - Q.mass x) * (K x).mass y| := by
          apply Finset.sum_congr rfl
          intro y _
          simp only [← Finset.sum_sub_distrib, ← sub_mul]
    _ ≤ ∑ y, ∑ x, |(P.mass x - Q.mass x) * (K x).mass y| :=
          Finset.sum_le_sum fun y _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x, ∑ y, |P.mass x - Q.mass x| * (K x).mass y := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro x _
          apply Finset.sum_congr rfl
          intro y _
          rw [abs_mul, abs_of_nonneg ((K x).nonneg y)]
    _ = ∑ x, |P.mass x - Q.mass x| := by
          simp only [← Finset.mul_sum, fun x => (K x).total, mul_one]

theorem dpi_totalVariation_map (P Q : Law X) (f : X → D) :
    totalVariation (mapLaw P f) (mapLaw Q f) ≤ totalVariation P Q := by
  classical
  unfold totalVariation mapLaw
  apply div_le_div_of_nonneg_right _ (by norm_num)
  calc
    ∑ d, |(∑ x, if f x = d then P.mass x else 0) - ∑ x, if f x = d then Q.mass x else 0|
        = ∑ d, |∑ x, if f x = d then P.mass x - Q.mass x else 0| := by
          apply Finset.sum_congr rfl
          intro d _
          rw [← Finset.sum_sub_distrib]
          congr 1
          apply Finset.sum_congr rfl
          intro x _
          split_ifs <;> ring
    _ ≤ ∑ d, ∑ x, |if f x = d then P.mass x - Q.mass x else 0| :=
          Finset.sum_le_sum fun d _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x, ∑ d, if f x = d then |P.mass x - Q.mass x| else 0 := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro x _
          apply Finset.sum_congr rfl
          intro d _
          split_ifs <;> simp
    _ = ∑ x, |P.mass x - Q.mass x| := by
          apply Finset.sum_congr rfl
          intro x _
          simp

theorem totalVariation_jointLaw_eq (P Q : Law X) (K : X → Law Y) :
    totalVariation (jointLaw P K) (jointLaw Q K) = totalVariation P Q := by
  unfold totalVariation jointLaw
  congr 1
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  calc
    ∑ y, |P.mass x * (K x).mass y - Q.mass x * (K x).mass y|
        = ∑ y, |P.mass x - Q.mass x| * (K x).mass y := by
          apply Finset.sum_congr rfl
          intro y _
          rw [← sub_mul, abs_mul, abs_of_nonneg ((K x).nonneg y)]
    _ = |P.mass x - Q.mass x| := by
          rw [← Finset.mul_sum, (K x).total, mul_one]

theorem log_sum_ineq_finset {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i)
    (hab : ∀ i ∈ s, b i = 0 → a i = 0) :
    (∑ i ∈ s, a i) * Real.log ((∑ i ∈ s, a i) / (∑ i ∈ s, b i)) ≤
      ∑ i ∈ s, a i * Real.log (a i / b i) := by
  set A := ∑ i ∈ s, a i
  set B := ∑ i ∈ s, b i
  have hA_nonneg : 0 ≤ A := Finset.sum_nonneg ha
  have hB_nonneg : 0 ≤ B := Finset.sum_nonneg hb
  rcases hA_nonneg.eq_or_lt with hA0 | hA_pos
  · have ha0 : ∀ i ∈ s, a i = 0 := (Finset.sum_eq_zero_iff_of_nonneg ha).mp hA0.symm
    have hsum0 : ∑ i ∈ s, a i * Real.log (a i / b i) = 0 :=
      Finset.sum_eq_zero fun i hi => by simp [ha0 i hi]
    rw [← hA0, zero_mul, hsum0]
  · have hB_pos : 0 < B := by
      rcases hB_nonneg.eq_or_lt with hB0 | hB_pos
      · have hb0 : ∀ i ∈ s, b i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hb).mp hB0.symm
        have hA_eq : A = 0 := Finset.sum_eq_zero fun i hi => hab i hi (hb0 i hi)
        linarith
      · exact hB_pos
    have hterm : ∀ i ∈ s,
        a i - b i * (A / B) ≤ a i * Real.log (a i / b i) - a i * Real.log (A / B) := by
      intro i hi
      rcases (ha i hi).eq_or_lt with hai0 | hai_pos
      · rw [← hai0]
        simp only [zero_sub, zero_mul, sub_zero, Left.neg_nonpos_iff]
        exact mul_nonneg (hb i hi) (div_nonneg hA_pos.le hB_pos.le)
      · have hbi_pos : 0 < b i := by
          rcases (hb i hi).eq_or_lt with hbi0 | hbi_pos
          · exfalso
            exact hai_pos.ne' (hab i hi hbi0.symm)
          · exact hbi_pos
        set r := b i * A / (a i * B)
        have hr_pos : 0 < r := div_pos (mul_pos hbi_pos hA_pos) (mul_pos hai_pos hB_pos)
        have hlog_le : Real.log r ≤ r - 1 := Real.log_le_sub_one_of_pos hr_pos
        have hr_eq : r = (A / B) / (a i / b i) := by
          dsimp [r]
          field_simp [hai_pos.ne', hbi_pos.ne', hB_pos.ne']
        have hlog_eq : Real.log r = Real.log (A / B) - Real.log (a i / b i) := by
          rw [hr_eq, Real.log_div (div_pos hA_pos hB_pos).ne' (div_pos hai_pos hbi_pos).ne']
        rw [hlog_eq] at hlog_le
        have hmul := mul_le_mul_of_nonneg_left hlog_le hai_pos.le
        have hsimp : a i * (r - 1) = b i * (A / B) - a i := by
          dsimp [r]
          field_simp [hai_pos.ne', hB_pos.ne']
        rw [hsimp] at hmul
        linarith
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul] at hsum
    have hcancel : A - B * (A / B) = 0 := by
      rw [mul_div_cancel₀ A hB_pos.ne', sub_self]
    change A - B * (A / B) ≤ (∑ i ∈ s, a i * Real.log (a i / b i)) - A * Real.log (A / B) at hsum
    linarith

theorem klDiv_jointLaw_eq (P Q : Law X) (K : X → Law Y) :
    klDiv (jointLaw P K) (jointLaw Q K) = klDiv P Q := by
  unfold klDiv jointLaw
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  have hinner : ∀ y : Y,
      P.mass x * (K x).mass y * Real.log ((P.mass x * (K x).mass y) / (Q.mass x * (K x).mass y)) =
        (K x).mass y * (P.mass x * Real.log (P.mass x / Q.mass x)) := by
    intro y
    by_cases hky : (K x).mass y = 0
    · simp [hky]
    · rw [mul_div_mul_right _ _ hky]
      ring
  simp only [hinner, ← Finset.sum_mul, (K x).total, one_mul]

theorem dpi_kl_map (P Q : Law X) (f : X → D) (hPQ : ∀ x, Q.mass x = 0 → P.mass x = 0) :
    klDiv (mapLaw P f) (mapLaw Q f) ≤ klDiv P Q := by
  classical
  unfold klDiv
  have hfiber : ∀ d : D,
      (mapLaw P f).mass d * Real.log ((mapLaw P f).mass d / (mapLaw Q f).mass d) ≤
        ∑ x ∈ Finset.univ.filter (fun x => f x = d), P.mass x * Real.log (P.mass x / Q.mass x) := by
    intro d
    have hP : (mapLaw P f).mass d = ∑ x ∈ Finset.univ.filter (fun x => f x = d), P.mass x := by
      simp [mapLaw, Finset.sum_filter]
    have hQ : (mapLaw Q f).mass d = ∑ x ∈ Finset.univ.filter (fun x => f x = d), Q.mass x := by
      simp [mapLaw, Finset.sum_filter]
    rw [hP, hQ]
    exact log_sum_ineq_finset _ P.mass Q.mass (fun x _ => P.nonneg x) (fun x _ => Q.nonneg x)
      (fun x _ hx => hPQ x hx)
  calc
    ∑ d : D, (mapLaw P f).mass d * Real.log ((mapLaw P f).mass d / (mapLaw Q f).mass d)
        ≤ ∑ d : D, ∑ x ∈ Finset.univ.filter (fun x => f x = d),
            P.mass x * Real.log (P.mass x / Q.mass x) :=
          Finset.sum_le_sum fun d _ => hfiber d
    _ = ∑ x : X, P.mass x * Real.log (P.mass x / Q.mass x) := by
          simp only [Finset.sum_filter]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro x _
          simp

theorem absCont_jointLaw {P Q : Law X} (K : X → Law Y)
    (hPQ : ∀ x, Q.mass x = 0 → P.mass x = 0) :
    ∀ xy : X × Y, (jointLaw Q K).mass xy = 0 → (jointLaw P K).mass xy = 0 := by
  intro xy hxy
  dsimp [jointLaw] at hxy ⊢
  rcases mul_eq_zero.mp hxy with hq | hk
  · rw [hPQ xy.1 hq, zero_mul]
  · rw [hk, mul_zero]

theorem absCont_mapLaw {P Q : Law X} (f : X → D)
    (hPQ : ∀ x, Q.mass x = 0 → P.mass x = 0) :
    ∀ d : D, (mapLaw Q f).mass d = 0 → (mapLaw P f).mass d = 0 := by
  classical
  intro d hd
  have hQ0 : ∀ x ∈ Finset.univ, (if f x = d then Q.mass x else 0) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => by
      split_ifs <;> [exact Q.nonneg x; exact le_rfl])).mp hd
  apply Finset.sum_eq_zero
  intro x hx
  have hx0 := hQ0 x hx
  split_ifs with hfx
  · rw [ite_eq_left hfx] at hx0
    exact hPQ x hx0
  · rfl

theorem count_path_tv_ceiling {Path Linked : Type*} [Fintype Path] [Fintype Linked]
    (pathLaw : ℝ → Law Path) (linkedKernel : Path → Law Linked)
    (obs : Path × Linked → D) (s : ℝ) :
    totalVariation (mapLaw (jointLaw (pathLaw s) linkedKernel) obs)
        (mapLaw (jointLaw (pathLaw 0) linkedKernel) obs) ≤
      totalVariation (pathLaw s) (pathLaw 0) :=
  (dpi_totalVariation_map _ _ obs).trans_eq (totalVariation_jointLaw_eq _ _ linkedKernel)

theorem kl_joint_map_le {Path Linked : Type*} [Fintype Path] [Fintype Linked]
    (P Q : Law Path) (linkedKernel : Path → Law Linked) (obs : Path × Linked → D)
    (hPQ : ∀ x, Q.mass x = 0 → P.mass x = 0) :
    klDiv (mapLaw (jointLaw P linkedKernel) obs) (mapLaw (jointLaw Q linkedKernel) obs) ≤
      klDiv P Q :=
  (dpi_kl_map _ _ obs (absCont_jointLaw linkedKernel hPQ)).trans_eq
    (klDiv_jointLaw_eq P Q linkedKernel)

theorem count_path_kl_ceiling {Path Linked : Type*} [Fintype Path] [Fintype Linked]
    (pathLaw : ℝ → Law Path) (linkedKernel : Path → Law Linked)
    (obs : Path × Linked → D) (s : ℝ)
    (hAC : ∀ x, (pathLaw 0).mass x = 0 → (pathLaw s).mass x = 0) :
    klDiv (mapLaw (jointLaw (pathLaw s) linkedKernel) obs)
        (mapLaw (jointLaw (pathLaw 0) linkedKernel) obs) ≤
      klDiv (pathLaw s) (pathLaw 0) :=
  kl_joint_map_le (pathLaw s) (pathLaw 0) linkedKernel obs hAC

end PushforwardAndDPI

section SelectionDetection

variable {X : Type*} [Fintype X]

def wfSelectedFreq (p s : ℝ) : ℝ :=
  p * Real.exp s / (1 - p + p * Real.exp s)

private lemma wf_denom_pos {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (s : ℝ) :
    0 < 1 - p + p * Real.exp s := by
  have hp0 : 0 < p := hp.1
  have hp1 : 0 < 1 - p := sub_pos.mpr hp.2
  linarith [mul_pos hp0 (Real.exp_pos s)]

private lemma bernoulli_kl_wfSelected_eq {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (s : ℝ) :
    p * Real.log (p / wfSelectedFreq p s) +
      (1 - p) * Real.log ((1 - p) / (1 - wfSelectedFreq p s)) =
    Real.log (1 - p + p * Real.exp s) - p * s := by
  have hp0 : 0 < p := hp.1
  have hp1 : 0 < 1 - p := sub_pos.mpr hp.2
  have hD : 0 < 1 - p + p * Real.exp s := wf_denom_pos hp s
  have hexp : 0 < Real.exp s := Real.exp_pos s
  have hq : p / wfSelectedFreq p s = (1 - p + p * Real.exp s) / Real.exp s := by
    unfold wfSelectedFreq
    field_simp [hp0.ne', hD.ne', hexp.ne']
  have h1q : (1 - p) / (1 - wfSelectedFreq p s) = 1 - p + p * Real.exp s := by
    have hsub : 1 - wfSelectedFreq p s = (1 - p) / (1 - p + p * Real.exp s) := by
      unfold wfSelectedFreq
      field_simp [hD.ne']
      ring
    rw [hsub]
    field_simp [hp1.ne', hD.ne']
  rw [hq, h1q, Real.log_div hD.ne' hexp.ne', Real.log_exp]
  ring

private lemma exp_div_denom_sq_le {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (u : ℝ) :
    Real.exp u / (1 - p + p * Real.exp u) ^ 2 ≤ Real.exp |u| := by
  have hp0 : 0 < p := hp.1
  have hp1 : 0 < 1 - p := sub_pos.mpr hp.2
  have hD : 0 < 1 - p + p * Real.exp u := wf_denom_pos hp u
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu]
    have h1 : 1 ≤ Real.exp u := Real.one_le_exp hu
    have hD1 : 1 ≤ 1 - p + p * Real.exp u := by nlinarith
    have hD2 : 1 ≤ (1 - p + p * Real.exp u) ^ 2 := by nlinarith
    calc
      Real.exp u / (1 - p + p * Real.exp u) ^ 2 ≤ Real.exp u / 1 :=
        div_le_div_of_nonneg_left (Real.exp_pos u).le zero_lt_one hD2
      _ = Real.exp u := div_one _
  · rw [abs_of_nonpos hu]
    have h1 : Real.exp u ≤ 1 := Real.exp_le_one_iff.mpr hu
    have hDe : Real.exp u ≤ 1 - p + p * Real.exp u := by nlinarith
    have hDe2 : (Real.exp u) ^ 2 ≤ (1 - p + p * Real.exp u) ^ 2 := by
      nlinarith [Real.exp_pos u]
    calc
      Real.exp u / (1 - p + p * Real.exp u) ^ 2 ≤ Real.exp u / (Real.exp u) ^ 2 :=
        div_le_div_of_nonneg_left (Real.exp_pos u).le (sq_pos_of_pos (Real.exp_pos u)) hDe2
      _ = Real.exp (-u) := by
        rw [Real.exp_neg, sq, div_mul_eq_div_div, div_self (Real.exp_pos u).ne', one_div]

theorem bernoulli_kl_wfSelected_le {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (s : ℝ) :
    p * Real.log (p / wfSelectedFreq p s) +
      (1 - p) * Real.log ((1 - p) / (1 - wfSelectedFreq p s)) ≤
    (1 / 2) * p * (1 - p) * s ^ 2 * Real.exp |s| := by
  rw [bernoulli_kl_wfSelected_eq hp s]
  set M : ℝ := p * (1 - p) * Real.exp |s|
  let h : ℝ → ℝ := fun u => (1 / 2) * M * u ^ 2 - (Real.log (1 - p + p * Real.exp u) - p * u)
  let h' : ℝ → ℝ := fun u => M * u - (p * Real.exp u / (1 - p + p * Real.exp u) - p)
  have hh_deriv : ∀ u : ℝ, HasDerivAt h (h' u) u := by
    intro u
    have hD : 1 - p + p * Real.exp u ≠ 0 := (wf_denom_pos hp u).ne'
    have h1 : HasDerivAt (fun x => (1 / 2) * M * x ^ 2) (M * u) u := by
      have hd := (hasDerivAt_pow 2 u).const_mul ((1 / 2) * M)
      convert hd using 1
      ring
    have h2 : HasDerivAt (fun x => 1 - p + p * Real.exp x) (p * Real.exp u) u := by
      have hd := ((Real.hasDerivAt_exp u).const_mul p).const_add (1 - p)
      simpa using hd
    have h3 : HasDerivAt (fun x => Real.log (1 - p + p * Real.exp x))
        (p * Real.exp u / (1 - p + p * Real.exp u)) u := h2.log hD
    have h4 : HasDerivAt (fun x => p * x) p u := by
      simpa using (hasDerivAt_id u).const_mul p
    exact h1.sub (h3.sub h4)
  have hh'_deriv : ∀ u : ℝ,
      HasDerivAt h' (M - p * (1 - p) * Real.exp u / (1 - p + p * Real.exp u) ^ 2) u := by
    intro u
    have hD : 1 - p + p * Real.exp u ≠ 0 := (wf_denom_pos hp u).ne'
    have h1 : HasDerivAt (fun x => M * x) M u := by
      simpa using (hasDerivAt_id u).const_mul M
    have hnum : HasDerivAt (fun x => p * Real.exp x) (p * Real.exp u) u := by
      simpa using (Real.hasDerivAt_exp u).const_mul p
    have hden : HasDerivAt (fun x => 1 - p + p * Real.exp x) (p * Real.exp u) u := by
      simpa using ((Real.hasDerivAt_exp u).const_mul p).const_add (1 - p)
    have hq : HasDerivAt (fun x => p * Real.exp x / (1 - p + p * Real.exp x))
        (p * (1 - p) * Real.exp u / (1 - p + p * Real.exp u) ^ 2) u := by
      convert hnum.div hden hD using 1
      ring
    have hq' : HasDerivAt (fun x => p * Real.exp x / (1 - p + p * Real.exp x) - p)
        (p * (1 - p) * Real.exp u / (1 - p + p * Real.exp u) ^ 2) u :=
      hq.sub_const p
    exact h1.sub hq'
  have hh'_nonneg_deriv : ∀ u : ℝ, |u| ≤ |s| → 0 ≤ deriv h' u := by
    intro u hu
    rw [(hh'_deriv u).deriv]
    have hbound : Real.exp u / (1 - p + p * Real.exp u) ^ 2 ≤ Real.exp |s| :=
      (exp_div_denom_sq_le hp u).trans (Real.exp_le_exp.mpr hu)
    have hp1 : 0 ≤ p * (1 - p) := mul_nonneg hp.1.le (sub_pos.mpr hp.2).le
    have hmul := mul_le_mul_of_nonneg_left hbound hp1
    dsimp [M]
    linarith [show p * (1 - p) * (Real.exp u / (1 - p + p * Real.exp u) ^ 2) =
      p * (1 - p) * Real.exp u / (1 - p + p * Real.exp u) ^ 2 by ring]
  have hh0 : h 0 = 0 := by
    dsimp [h]
    simp
  have hh'0 : h' 0 = 0 := by
    dsimp [h']
    simp
  have hh_cont : Continuous h :=
    continuous_iff_continuousAt.mpr fun u => (hh_deriv u).differentiableAt.continuousAt
  have hh'_cont : Continuous h' :=
    continuous_iff_continuousAt.mpr fun u => (hh'_deriv u).differentiableAt.continuousAt
  have hhs : 0 ≤ h s := by
    rcases le_total 0 s with hs | hs
    · have hmono' : MonotoneOn h' (Set.Icc 0 s) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 s)
        · exact hh'_cont.continuousOn
        · exact fun u _ => (hh'_deriv u).differentiableAt.differentiableWithinAt
        · intro u hu
          have hu' : u ∈ Set.Icc 0 s := interior_subset hu
          apply hh'_nonneg_deriv u
          rw [abs_of_nonneg hu'.1, abs_of_nonneg hs]
          exact hu'.2
      have hmono : MonotoneOn h (Set.Icc 0 s) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 s)
        · exact hh_cont.continuousOn
        · exact fun u _ => (hh_deriv u).differentiableAt.differentiableWithinAt
        · intro u hu
          have hu' : u ∈ Set.Icc 0 s := interior_subset hu
          rw [(hh_deriv u).deriv, ← hh'0]
          exact hmono' ⟨le_rfl, hs⟩ hu' hu'.1
      rw [← hh0]
      exact hmono ⟨le_rfl, hs⟩ ⟨hs, le_rfl⟩ hs
    · have hmono' : MonotoneOn h' (Set.Icc s 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc s 0)
        · exact hh'_cont.continuousOn
        · exact fun u _ => (hh'_deriv u).differentiableAt.differentiableWithinAt
        · intro u hu
          have hu' : u ∈ Set.Icc s 0 := interior_subset hu
          apply hh'_nonneg_deriv u
          rw [abs_of_nonpos hu'.2, abs_of_nonpos hs]
          linarith [hu'.1]
      have hanti : AntitoneOn h (Set.Icc s 0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc s 0)
        · exact hh_cont.continuousOn
        · exact fun u _ => (hh_deriv u).differentiableAt.differentiableWithinAt
        · intro u hu
          have hu' : u ∈ Set.Icc s 0 := interior_subset hu
          rw [(hh_deriv u).deriv, ← hh'0]
          exact hmono' hu' ⟨hs, le_rfl⟩ hu'.2
      rw [← hh0]
      exact hanti ⟨le_rfl, hs⟩ ⟨hs, le_rfl⟩ hs
  dsimp [h, M] at hhs
  linarith

private lemma mul_log_div_eq {x b : ℝ} (hx : 0 ≤ x) (hb : 0 < b) :
    x * Real.log (x / b) = x * Real.log x - x * Real.log b := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp
  · rw [Real.log_div hx_pos.ne' hb.ne']
    ring

theorem binary_pinsker {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (h0 : b = 0 → a = 0) (h1 : b = 1 → a = 1) :
    2 * (a - b) ^ 2 ≤
      a * Real.log (a / b) + (1 - a) * Real.log ((1 - a) / (1 - b)) := by
  rcases hb0.eq_or_lt with rfl | hb_pos
  · rw [h0 rfl]
    simp
  rcases hb1.eq_or_lt with rfl | hb_lt1
  · rw [h1 rfl]
    simp
  have h1b_pos : 0 < 1 - b := sub_pos.mpr hb_lt1
  let f : ℝ → ℝ := fun x =>
    (x * Real.log x - x * Real.log b) +
      ((1 - x) * Real.log (1 - x) - (1 - x) * Real.log (1 - b)) - 2 * (x - b) ^ 2
  let f' : ℝ → ℝ := fun x =>
    Real.log x - Real.log b - Real.log (1 - x) + Real.log (1 - b) - 4 * (x - b)
  have hf_cont : Continuous f := by
    have hc1 : Continuous (fun x : ℝ => x * Real.log x) := Real.continuous_mul_log
    have hc2 : Continuous (fun x : ℝ => (1 - x) * Real.log (1 - x)) :=
      Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
    dsimp [f]
    fun_prop
  have hf_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f (f' x) x := by
    intro x hx
    have hx0 : x ≠ 0 := hx.1.ne'
    have hx1 : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
    have h1 : HasDerivAt (fun t => t * Real.log t) (Real.log x + 1) x := by
      have hd := (hasDerivAt_id' x).mul (Real.hasDerivAt_log hx0)
      convert hd using 1
      field_simp [hx0]
    have h2 : HasDerivAt (fun t => t * Real.log b) (Real.log b) x := by
      simpa using (hasDerivAt_id' x).mul_const (Real.log b)
    have h3a : HasDerivAt (fun t => 1 - t) (-1) x := by
      simpa using (hasDerivAt_id' x).const_sub 1
    have h3 : HasDerivAt (fun t => (1 - t) * Real.log (1 - t)) (-(Real.log (1 - x) + 1)) x := by
      have hd := h3a.mul (h3a.log hx1)
      convert hd using 1
      field_simp [hx1]
      ring
    have h4 : HasDerivAt (fun t => (1 - t) * Real.log (1 - b)) (-Real.log (1 - b)) x := by
      simpa using h3a.mul_const (Real.log (1 - b))
    have h5 : HasDerivAt (fun t => 2 * (t - b) ^ 2) (4 * (x - b)) x := by
      have hd := (((hasDerivAt_id' x).sub_const b).pow 2).const_mul 2
      convert hd using 1
      ring
    have htot := ((h1.sub h2).add (h3.sub h4)).sub h5
    convert htot using 1
    dsimp [f']
    ring
  have hf'_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt f' (1 / x + 1 / (1 - x) - 4) x := by
    intro x hx
    have hx0 : x ≠ 0 := hx.1.ne'
    have hx1 : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
    have h1 : HasDerivAt Real.log (x⁻¹) x := Real.hasDerivAt_log hx0
    have h2 : HasDerivAt (fun t => 1 - t) (-1) x := by
      simpa using (hasDerivAt_id' x).const_sub 1
    have h3 : HasDerivAt (fun t => Real.log (1 - t)) ((-1) / (1 - x)) x := h2.log hx1
    have h4 : HasDerivAt (fun t => 4 * (t - b)) 4 x := by
      have hd := ((hasDerivAt_id' x).sub_const b).const_mul 4
      simpa using hd
    have htot := (((h1.sub_const (Real.log b)).sub h3).add_const (Real.log (1 - b))).sub h4
    convert htot using 1
    field_simp [hx0, hx1]
    ring
  have hf'_mono : MonotoneOn f' (Set.Ioo (0 : ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo 0 1)
    · exact fun x hx => (hf'_deriv x hx).differentiableAt.continuousAt.continuousWithinAt
    · exact fun x hx =>
        (hf'_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : x ∈ Set.Ioo (0 : ℝ) 1 := interior_subset hx
      rw [(hf'_deriv x hx').deriv]
      have hx0 : 0 < x := hx'.1
      have hx1 : 0 < 1 - x := sub_pos.mpr hx'.2
      have hsq : 0 ≤ (1 - 2 * x) ^ 2 := sq_nonneg _
      have hpos : 0 < x * (1 - x) := mul_pos hx0 hx1
      have heq : 1 / x + 1 / (1 - x) - 4 = (1 - 2 * x) ^ 2 / (x * (1 - x)) := by
        field_simp [hx0.ne', hx1.ne']
        ring
      rw [heq]
      exact div_nonneg hsq hpos.le
  have hfb : f b = 0 := by
    dsimp [f]
    ring
  have hf'b : f' b = 0 := by
    dsimp [f']
    ring
  have hfa : 0 ≤ f a := by
    rcases le_total b a with hba | hab
    · have hmono : MonotoneOn f (Set.Icc b 1) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc b 1)
        · exact hf_cont.continuousOn
        · intro x hx
          rw [interior_Icc] at hx
          exact (hf_deriv x ⟨hb_pos.trans hx.1, hx.2⟩).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          have hxoo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hb_pos.trans hx.1, hx.2⟩
          rw [(hf_deriv x hxoo).deriv, ← hf'b]
          exact hf'_mono ⟨hb_pos, hb_lt1⟩ hxoo hx.1.le
      rw [← hfb]
      exact hmono ⟨le_rfl, hb1⟩ ⟨hba, ha1⟩ hba
    · have hanti : AntitoneOn f (Set.Icc 0 b) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc 0 b)
        · exact hf_cont.continuousOn
        · intro x hx
          rw [interior_Icc] at hx
          exact (hf_deriv x ⟨hx.1, hx.2.trans hb_lt1⟩).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          have hxoo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1, hx.2.trans hb_lt1⟩
          rw [(hf_deriv x hxoo).deriv, ← hf'b]
          exact hf'_mono hxoo ⟨hb_pos, hb_lt1⟩ hx.2.le
      rw [← hfb]
      exact hanti ⟨ha0, hab⟩ ⟨hb0, le_rfl⟩ hab
  have hfa_eq : f a = a * Real.log (a / b) + (1 - a) * Real.log ((1 - a) / (1 - b)) -
      2 * (a - b) ^ 2 := by
    dsimp [f]
    rw [mul_log_div_eq ha0 hb_pos, mul_log_div_eq (sub_nonneg.mpr ha1) h1b_pos]
  linarith

theorem pinsker_finite (P Q : Law X) (hPQ : ∀ x, Q.mass x = 0 → P.mass x = 0) :
    2 * (totalVariation P Q) ^ 2 ≤ klDiv P Q := by
  classical
  let f : X → Bool := fun x => decide (Q.mass x ≤ P.mass x)
  let Pb : Law Bool := mapLaw P f
  let Qb : Law Bool := mapLaw Q f
  set a : ℝ := Pb.mass true
  set b : ℝ := Qb.mass true
  have ha0 : 0 ≤ a := Pb.nonneg true
  have ha1 : a ≤ 1 := by
    have ht := Pb.total
    rw [Fintype.sum_bool] at ht
    linarith [Pb.nonneg false]
  have hb0 : 0 ≤ b := Qb.nonneg true
  have hb1 : b ≤ 1 := by
    have ht := Qb.total
    rw [Fintype.sum_bool] at ht
    linarith [Qb.nonneg false]
  have hPa_false : Pb.mass false = 1 - a := by
    have ht := Pb.total
    rw [Fintype.sum_bool] at ht
    linarith
  have hQb_false : Qb.mass false = 1 - b := by
    have ht := Qb.total
    rw [Fintype.sum_bool] at ht
    linarith
  have hAC_b := absCont_mapLaw f hPQ
  have h0 : b = 0 → a = 0 := fun hb => hAC_b true hb
  have h1 : b = 1 → a = 1 := by
    intro hb
    have hqf : Qb.mass false = 0 := by linarith
    have hpf : Pb.mass false = 0 := hAC_b false hqf
    linarith
  have htv : totalVariation P Q = a - b := by
    have hsum0 : ∑ x : X, (P.mass x - Q.mass x) = 0 := by
      rw [Finset.sum_sub_distrib, P.total, Q.total, sub_self]
    have hsplit : ∑ x : X, |P.mass x - Q.mass x| =
        2 * ∑ x : X, if Q.mass x ≤ P.mass x then P.mass x - Q.mass x else 0 := by
      have hterm : ∀ x : X,
          |P.mass x - Q.mass x| + (P.mass x - Q.mass x) =
            2 * (if Q.mass x ≤ P.mass x then P.mass x - Q.mass x else 0) := by
        intro x
        by_cases hx : Q.mass x ≤ P.mass x
        · rw [ite_eq_left hx, abs_of_nonneg (sub_nonneg.mpr hx)]
          ring
        · rw [ite_eq_right hx, abs_of_neg (sub_neg.mpr (lt_of_not_ge hx))]
          ring
      have hadd : (∑ x : X, |P.mass x - Q.mass x|) + ∑ x : X, (P.mass x - Q.mass x) =
          2 * ∑ x : X, if Q.mass x ≤ P.mass x then P.mass x - Q.mass x else 0 := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => hterm x
      linarith
    have hab_eq : a - b = ∑ x : X, if Q.mass x ≤ P.mass x then P.mass x - Q.mass x else 0 := by
      dsimp [a, b, Pb, Qb, mapLaw, f]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : Q.mass x ≤ P.mass x <;> simp [hx]
    unfold totalVariation
    rw [hsplit, ← hab_eq]
    ring
  have hkl_b : klDiv Pb Qb = a * Real.log (a / b) + (1 - a) * Real.log ((1 - a) / (1 - b)) := by
    unfold klDiv
    rw [Fintype.sum_bool, hPa_false, hQb_false]
  calc
    2 * (totalVariation P Q) ^ 2 = 2 * (a - b) ^ 2 := by rw [htv]
    _ ≤ klDiv Pb Qb := by
      rw [hkl_b]
      exact binary_pinsker ha0 ha1 hb0 hb1 h0 h1
    _ ≤ klDiv P Q := dpi_kl_map P Q f hPQ

theorem klDiv_iid (P Q : Law X) (L : ℕ) (hPQ : ∀ x, Q.mass x = 0 → P.mass x = 0) :
    klDiv (iid P L) (iid Q L) = (L : ℝ) * klDiv P Q := by
  have hpoint : ∀ x : Fin L → X,
      (iid P L).mass x * Real.log ((iid P L).mass x / (iid Q L).mass x) =
        ∑ i : Fin L, (iid P L).mass x * Real.log (P.mass (x i) / Q.mass (x i)) := by
    intro x
    by_cases hzero : ∃ i : Fin L, P.mass (x i) = 0
    · rcases hzero with ⟨i, hi⟩
      have hprod0 : (iid P L).mass x = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) hi
      simp [hprod0]
    · push Not at hzero
      have hratio_ne : ∀ i ∈ (Finset.univ : Finset (Fin L)), P.mass (x i) / Q.mass (x i) ≠ 0 := by
        intro i _
        have hp : P.mass (x i) ≠ 0 := hzero i
        have hq : Q.mass (x i) ≠ 0 := fun hq0 => hp (hPQ (x i) hq0)
        exact div_ne_zero hp hq
      have hdiv : (iid P L).mass x / (iid Q L).mass x =
          ∏ i : Fin L, P.mass (x i) / Q.mass (x i) := by
        dsimp [iid]
        rw [Finset.prod_div_distrib]
      rw [hdiv, Real.log_prod hratio_ne, Finset.mul_sum]
  calc
    klDiv (iid P L) (iid Q L)
        = ∑ x : Fin L → X,
            ∑ i : Fin L, (iid P L).mass x * Real.log (P.mass (x i) / Q.mass (x i)) := by
          unfold klDiv
          exact Finset.sum_congr rfl fun x _ => hpoint x
    _ = ∑ i : Fin L,
          rejection (iid P L) (fun x => Real.log (P.mass (x i) / Q.mass (x i))) := by
          rw [Finset.sum_comm]
          rfl
    _ = ∑ _i : Fin L, klDiv P Q := by
          apply Finset.sum_congr rfl
          intro i _
          exact expectation_coordinate P L (fun y => Real.log (P.mass y / Q.mass y)) i
    _ = (L : ℝ) * klDiv P Q := by
          simp

theorem neutral_het_decay_sum_le {N : ℝ} (hN : 1 ≤ N) (T : ℕ) :
    ∑ t ∈ Finset.range T, (1 - 1 / N) ^ t ≤ min (T : ℝ) N := by
  have hNpos : 0 < N := by linarith
  set r : ℝ := 1 - 1 / N
  have hr0 : 0 ≤ r := by
    dsimp [r]
    rw [sub_nonneg, div_le_one hNpos]
    exact hN
  have hr1 : r < 1 := by
    dsimp [r]
    linarith [one_div_pos.mpr hNpos]
  apply le_min
  · calc
      ∑ t ∈ Finset.range T, r ^ t ≤ ∑ _t ∈ Finset.range T, (1 : ℝ) :=
        Finset.sum_le_sum fun t _ => pow_le_one₀ hr0 hr1.le
      _ = (T : ℝ) := by simp
  · have hgeom : (1 - r) * ∑ t ∈ Finset.range T, r ^ t = 1 - r ^ T := by
      induction T with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        ring
    have h1r : 1 - r = 1 / N := by
      dsimp [r]
      ring
    have hpow : 0 ≤ r ^ T := pow_nonneg hr0 T
    rw [h1r] at hgeom
    have hmul : (1 / N) * ∑ t ∈ Finset.range T, r ^ t ≤ 1 := by linarith
    have hNmul := mul_le_mul_of_nonneg_left hmul hNpos.le
    rw [← mul_assoc, mul_one_div_cancel hNpos.ne', one_mul, mul_one] at hNmul
    exact hNmul

private lemma detection_necessary_of_kl_le {P₀ Pₛ : Law X} {B s : ℝ} (hB : 0 < B)
    (hAC : ∀ x, Pₛ.mass x = 0 → P₀.mass x = 0)
    (hkl : klDiv P₀ Pₛ ≤ (1 / 2) * B * s ^ 2 * Real.exp |s|)
    (φ : X → ℝ) (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1)
    (herr : rejection P₀ φ + (1 - rejection Pₛ φ) ≤ 2 / 3) :
    4 / 9 ≤ B * s ^ 2 * Real.exp |s| ∧
      (2 / 3) * Real.exp (-|s| / 2) / Real.sqrt B ≤ |s| := by
  have hdiff : 1 / 3 ≤ totalVariation P₀ Pₛ := by
    have h1 : 1 / 3 ≤ rejection Pₛ φ - rejection P₀ φ := by linarith
    have h2 : rejection Pₛ φ - rejection P₀ φ ≤ |rejection P₀ φ - rejection Pₛ φ| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    exact h1.trans (h2.trans (rejection_difference_le P₀ Pₛ φ hφ))
  have hsq : 1 / 9 ≤ (totalVariation P₀ Pₛ) ^ 2 := by nlinarith
  have hpin : 2 * (totalVariation P₀ Pₛ) ^ 2 ≤ klDiv P₀ Pₛ := pinsker_finite P₀ Pₛ hAC
  have hmain : 4 / 9 ≤ B * s ^ 2 * Real.exp |s| := by linarith
  refine ⟨hmain, ?_⟩
  have hexp_pos : 0 < Real.exp (-|s|) := Real.exp_pos _
  have hmul : (4 / 9) * Real.exp (-|s|) ≤ B * s ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hmain hexp_pos.le
    have hcancel : B * s ^ 2 * Real.exp |s| * Real.exp (-|s|) = B * s ^ 2 := by
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    linarith
  have hdiv : (4 / 9) * Real.exp (-|s|) / B ≤ s ^ 2 := (div_le_iff₀ hB).mpr (by linarith)
  have hsqrt := Real.sqrt_le_sqrt hdiv
  rw [Real.sqrt_sq_eq_abs] at hsqrt
  have hlhs : Real.sqrt ((4 / 9) * Real.exp (-|s|) / B) =
      (2 / 3) * Real.exp (-|s| / 2) / Real.sqrt B := by
    rw [Real.sqrt_div (mul_nonneg (by norm_num) hexp_pos.le),
      Real.sqrt_mul (by norm_num)]
    have h49 : Real.sqrt (4 / 9 : ℝ) = 2 / 3 := by
      rw [show (4 / 9 : ℝ) = (2 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hexp_sq : Real.sqrt (Real.exp (-|s|)) = Real.exp (-|s| / 2) := by
      have hsq_exp : Real.exp (-|s|) = (Real.exp (-|s| / 2)) ^ 2 := by
        rw [sq, ← Real.exp_add]
        congr 1
        ring
      rw [hsq_exp, Real.sqrt_sq (Real.exp_pos _).le]
    rw [h49, hexp_sq]
  linarith

theorem wf_selection_detection_necessary_T {P₀ Pₛ : Law X} {L N T p₀ s : ℝ}
    (hL : 0 < L) (hN : 0 < N) (hT : 0 < T) (hp : p₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hAC : ∀ x, Pₛ.mass x = 0 → P₀.mass x = 0)
    (hkl : klDiv P₀ Pₛ ≤ (1 / 2) * L * N * T * p₀ * (1 - p₀) * s ^ 2 * Real.exp |s|)
    (φ : X → ℝ) (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1)
    (herr : rejection P₀ φ + (1 - rejection Pₛ φ) ≤ 2 / 3) :
    4 / 9 ≤ L * N * T * p₀ * (1 - p₀) * s ^ 2 * Real.exp |s| ∧
      (2 / 3) * Real.exp (-|s| / 2) / Real.sqrt (L * N * T * p₀ * (1 - p₀)) ≤ |s| := by
  have hB : 0 < L * N * T * p₀ * (1 - p₀) := by
    have hp0 : 0 < p₀ := hp.1
    have h1 : 0 < 1 - p₀ := sub_pos.mpr hp.2
    positivity
  have hkl' : klDiv P₀ Pₛ ≤ (1 / 2) * (L * N * T * p₀ * (1 - p₀)) * s ^ 2 * Real.exp |s| := by
    linarith
  simpa only [mul_assoc] using detection_necessary_of_kl_le hB hAC hkl' φ hφ herr

theorem wf_selection_detection_necessary_absorption {P₀ Pₛ : Law X} {L N p₀ s : ℝ}
    (hL : 0 < L) (hN : 0 < N) (hp : p₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hAC : ∀ x, Pₛ.mass x = 0 → P₀.mass x = 0)
    (hkl : klDiv P₀ Pₛ ≤ (1 / 2) * L * N * N * p₀ * (1 - p₀) * s ^ 2 * Real.exp |s|)
    (φ : X → ℝ) (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1)
    (herr : rejection P₀ φ + (1 - rejection Pₛ φ) ≤ 2 / 3) :
    4 / 9 ≤ L * N * N * p₀ * (1 - p₀) * s ^ 2 * Real.exp |s| ∧
      (2 / 3) * Real.exp (-|s| / 2) / Real.sqrt (L * p₀ * (1 - p₀)) ≤ N * |s| := by
  have hT := wf_selection_detection_necessary_T hL hN hN hp hAC hkl φ hφ herr
  refine ⟨hT.1, ?_⟩
  have hsqrt_eq : Real.sqrt (L * N * N * p₀ * (1 - p₀)) = N * Real.sqrt (L * p₀ * (1 - p₀)) := by
    have hrearr : L * N * N * p₀ * (1 - p₀) = N ^ 2 * (L * p₀ * (1 - p₀)) := by ring
    rw [hrearr, Real.sqrt_mul (sq_nonneg N), Real.sqrt_sq hN.le]
  have hbound := hT.2
  rw [hsqrt_eq] at hbound
  have hmul := mul_le_mul_of_nonneg_left hbound hN.le
  have hcancel : N * ((2 / 3) * Real.exp (-|s| / 2) / (N * Real.sqrt (L * p₀ * (1 - p₀)))) =
      (2 / 3) * Real.exp (-|s| / 2) / Real.sqrt (L * p₀ * (1 - p₀)) := by
    field_simp [hN.ne']
  linarith

theorem linked_region_detection_necessary {Path Linked D : Type*}
    [Fintype Path] [Fintype Linked] [Fintype D]
    (pathLaw : ℝ → Law Path) (linkedKernel : Path → Law Linked) (obs : Path × Linked → D)
    {L N T p₀ s : ℝ} (hL : 0 < L) (hN : 0 < N) (hT : 0 < T) (hp : p₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hAC : ∀ x, (pathLaw s).mass x = 0 → (pathLaw 0).mass x = 0)
    (hkl : klDiv (pathLaw 0) (pathLaw s) ≤
      (1 / 2) * L * N * T * p₀ * (1 - p₀) * s ^ 2 * Real.exp |s|)
    (φ : D → ℝ) (hφ : ∀ d, 0 ≤ φ d ∧ φ d ≤ 1)
    (herr : rejection (mapLaw (jointLaw (pathLaw 0) linkedKernel) obs) φ +
      (1 - rejection (mapLaw (jointLaw (pathLaw s) linkedKernel) obs) φ) ≤ 2 / 3) :
    4 / 9 ≤ L * N * T * p₀ * (1 - p₀) * s ^ 2 * Real.exp |s| ∧
      (2 / 3) * Real.exp (-|s| / 2) / Real.sqrt (L * N * T * p₀ * (1 - p₀)) ≤ |s| := by
  have hAC_obs := absCont_mapLaw obs (absCont_jointLaw linkedKernel hAC)
  have hkl_obs : klDiv (mapLaw (jointLaw (pathLaw 0) linkedKernel) obs)
      (mapLaw (jointLaw (pathLaw s) linkedKernel) obs) ≤
      (1 / 2) * L * N * T * p₀ * (1 - p₀) * s ^ 2 * Real.exp |s| :=
    (kl_joint_map_le (pathLaw 0) (pathLaw s) linkedKernel obs hAC).trans hkl
  exact wf_selection_detection_necessary_T hL hN hT hp hAC_obs hkl_obs φ hφ herr

end SelectionDetection

section EpochResolutionAndHorizon

variable {X : Type*} [Fintype X]

def bhattacharyya (P Q : Law X) : ℝ :=
  ∑ x, Real.sqrt (P.mass x * Q.mass x)

theorem totalVariation_sq_le_one_sub_bhattacharyya_sq (P Q : Law X) :
    (totalVariation P Q) ^ 2 ≤ 1 - (bhattacharyya P Q) ^ 2 := by
  have he : ∀ x : X, |P.mass x - Q.mass x| =
      |Real.sqrt (P.mass x) - Real.sqrt (Q.mass x)| *
        (Real.sqrt (P.mass x) + Real.sqrt (Q.mass x)) := by
    intro x
    rw [← abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)), ← abs_mul]
    congr 1
    nlinarith [Real.sq_sqrt (P.nonneg x), Real.sq_sqrt (Q.nonneg x)]
  have hc := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset X)
    (fun x => |Real.sqrt (P.mass x) - Real.sqrt (Q.mass x)|)
    (fun x => Real.sqrt (P.mass x) + Real.sqrt (Q.mass x))
  have hm : ∀ x : X, (Real.sqrt (P.mass x) - Real.sqrt (Q.mass x)) ^ 2 =
      P.mass x + Q.mass x - 2 * Real.sqrt (P.mass x * Q.mass x) := by
    intro x
    rw [Real.sqrt_mul (P.nonneg x)]
    nlinarith [Real.sq_sqrt (P.nonneg x), Real.sq_sqrt (Q.nonneg x)]
  have hp : ∀ x : X, (Real.sqrt (P.mass x) + Real.sqrt (Q.mass x)) ^ 2 =
      P.mass x + Q.mass x + 2 * Real.sqrt (P.mass x * Q.mass x) := by
    intro x
    rw [Real.sqrt_mul (P.nonneg x)]
    nlinarith [Real.sq_sqrt (P.nonneg x), Real.sq_sqrt (Q.nonneg x)]
  simp only [← he, sq_abs, hm, hp, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, P.total, Q.total] at hc
  change (∑ x, |P.mass x - Q.mass x|) ^ 2 ≤
    (1 + 1 - 2 * bhattacharyya P Q) * (1 + 1 + 2 * bhattacharyya P Q) at hc
  unfold totalVariation
  nlinarith

theorem bhattacharyya_iid (P Q : Law X) (L : ℕ) :
    bhattacharyya (iid P L) (iid Q L) = (bhattacharyya P Q) ^ L := by
  unfold bhattacharyya iid
  have hterm : ∀ x : Fin L → X,
      Real.sqrt ((∏ i, P.mass (x i)) * ∏ i, Q.mass (x i)) =
        ∏ i, Real.sqrt (P.mass (x i) * Q.mass (x i)) := by
    intro x
    rw [← Finset.prod_mul_distrib,
      Real.sqrt_prod Finset.univ (fun i _ => mul_nonneg (P.nonneg (x i)) (Q.nonneg (x i)))]
  simp only [hterm]
  rw [← Fintype.prod_sum (fun (_ : Fin L) (x : X) => Real.sqrt (P.mass x * Q.mass x))]
  simp

theorem gamma_bc_sq_lower {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    Real.exp (-ε ^ 2 / (1 - ε)) ≤
      (2 * Real.sqrt ((1 - ε) ^ 2) / (1 + (1 - ε) ^ 2)) ^ 2 := by
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε.2
  rw [Real.sqrt_sq h1ε.le]
  have hden : 0 < 1 + (1 - ε) ^ 2 := by positivity
  have hnum : 0 < 2 * (1 - ε) := by linarith
  have hinv_eq : (1 + (1 - ε) ^ 2) / (2 * (1 - ε)) = 1 + ε ^ 2 / (2 * (1 - ε)) := by
    field_simp [h1ε.ne']
    ring
  have hexp1 : (1 + (1 - ε) ^ 2) / (2 * (1 - ε)) ≤ Real.exp (ε ^ 2 / (2 * (1 - ε))) := by
    rw [hinv_eq, add_comm]
    exact Real.add_one_le_exp _
  have hpos_lhs : 0 < (1 + (1 - ε) ^ 2) / (2 * (1 - ε)) := div_pos hden hnum
  have hsq : ((1 + (1 - ε) ^ 2) / (2 * (1 - ε))) ^ 2 ≤ Real.exp (ε ^ 2 / (1 - ε)) := by
    have h1 := sq_le_sq₀ hpos_lhs.le (Real.exp_pos _).le |>.mpr hexp1
    have h2 : (Real.exp (ε ^ 2 / (2 * (1 - ε)))) ^ 2 = Real.exp (ε ^ 2 / (1 - ε)) := by
      rw [sq, ← Real.exp_add]
      congr 1
      field_simp [h1ε.ne']
      ring
    linarith
  have hrecip := inv_anti₀ (sq_pos_of_pos hpos_lhs) hsq
  have hlhs : (Real.exp (ε ^ 2 / (1 - ε)))⁻¹ = Real.exp (-ε ^ 2 / (1 - ε)) := by
    rw [← Real.exp_neg, neg_div]
  have hrhs : (((1 + (1 - ε) ^ 2) / (2 * (1 - ε))) ^ 2)⁻¹ =
      (2 * (1 - ε) / (1 + (1 - ε) ^ 2)) ^ 2 := by
    rw [← inv_pow, inv_div]
  rw [hlhs, hrhs] at hrecip
  exact hrecip

theorem epoch_size_two_point_impossibility {P₀ P₁ : Law X} {N₀ L κ ε : ℝ}
    (hN₀ : 0 < N₀) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hbc : Real.exp (-L * κ * ε ^ 2 / (1 - ε)) ≤ (bhattacharyya P₀ P₁) ^ 2)
    (hsmall : L * κ * ε ^ 2 < (1 - ε) * Real.log (9 / 8))
    (N_hat : X → ℝ) :
    let N₁ := N₀ / (1 - ε) ^ 2
    (1 / 3 : ℝ) <
      max (probability P₀ (fun x => ε * N₀ ≤ |N_hat x - N₀|))
          (probability P₁ (fun x => ε * N₁ ≤ |N_hat x - N₁|)) := by
  classical
  intro N₁
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε.2
  have hdiv_lt : L * κ * ε ^ 2 / (1 - ε) < Real.log (9 / 8) :=
    (div_lt_iff₀ h1ε).mpr (by linarith)
  have hexp_gt : (8 / 9 : ℝ) < Real.exp (-L * κ * ε ^ 2 / (1 - ε)) := by
    have hneg : Real.log (8 / 9 : ℝ) < -L * κ * ε ^ 2 / (1 - ε) := by
      have hlog : Real.log (8 / 9 : ℝ) = -Real.log (9 / 8 : ℝ) := by
        rw [← Real.log_inv]
        norm_num
      have hneg_eq : -L * κ * ε ^ 2 / (1 - ε) = -(L * κ * ε ^ 2 / (1 - ε)) := by ring
      linarith
    have := Real.exp_lt_exp.mpr hneg
    rwa [Real.exp_log (by norm_num)] at this
  have hbc_gt : (8 / 9 : ℝ) < (bhattacharyya P₀ P₁) ^ 2 := hexp_gt.trans_le hbc
  have htv_sq : (totalVariation P₀ P₁) ^ 2 < 1 / 9 := by
    have h1 := totalVariation_sq_le_one_sub_bhattacharyya_sq P₀ P₁
    linarith
  have htv_nonneg : 0 ≤ totalVariation P₀ P₁ := by
    unfold totalVariation
    exact div_nonneg (Finset.sum_nonneg fun x _ => abs_nonneg _) (by norm_num)
  have htv_lt : totalVariation P₀ P₁ < 1 / 3 := by nlinarith
  let A : X → Prop := fun x => |N_hat x - N₀| < ε * N₀
  have hdisj : ∀ x, A x → ε * N₁ ≤ |N_hat x - N₁| := by
    intro x hx
    have hx_hi : N_hat x < (1 + ε) * N₀ := by
      have := (abs_lt.mp hx).2
      linarith
    have hsep : (1 + ε) * N₀ < (1 - ε) * N₁ := by
      have h1 : (1 - ε) * N₁ = N₀ / (1 - ε) := by
        dsimp [N₁]
        field_simp [h1ε.ne']
      rw [h1, lt_div_iff₀ h1ε]
      have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε.1
      nlinarith
    have hlt : N_hat x < (1 - ε) * N₁ := hx_hi.trans hsep
    have hsub : ε * N₁ < N₁ - N_hat x := by linarith
    have habs : N₁ - N_hat x ≤ |N_hat x - N₁| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    linarith
  have herr0 : probability P₀ (fun x => ε * N₀ ≤ |N_hat x - N₀|) = 1 - probability P₀ A := by
    rw [← probability_complement P₀ A]
    unfold probability
    apply Finset.sum_congr rfl
    intro x _
    simp [A, not_lt]
  have herr1 : probability P₁ A ≤ probability P₁ (fun x => ε * N₁ ≤ |N_hat x - N₁|) :=
    probability_mono P₁ hdisj
  have hprob_eq : ∀ P : Law X, probability P A = rejection P (fun x => if A x then 1 else 0) := by
    intro P
    unfold probability rejection
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : A x <;> simp [hx]
  have hdiff : probability P₀ A - probability P₁ A ≤ totalVariation P₀ P₁ := by
    rw [hprob_eq P₀, hprob_eq P₁]
    have hφ : ∀ x : X, 0 ≤ (if A x then (1 : ℝ) else 0) ∧ (if A x then (1 : ℝ) else 0) ≤ 1 := by
      intro x
      split_ifs <;> norm_num
    exact (le_abs_self _).trans (rejection_difference_le P₀ P₁ _ hφ)
  have hsum_gt : (2 / 3 : ℝ) <
      probability P₀ (fun x => ε * N₀ ≤ |N_hat x - N₀|) +
        probability P₁ (fun x => ε * N₁ ≤ |N_hat x - N₁|) := by
    linarith
  have hle_max :
      probability P₀ (fun x => ε * N₀ ≤ |N_hat x - N₀|) +
        probability P₁ (fun x => ε * N₁ ≤ |N_hat x - N₁|) ≤
      2 * max (probability P₀ (fun x => ε * N₀ ≤ |N_hat x - N₀|))
              (probability P₁ (fun x => ε * N₁ ≤ |N_hat x - N₁|)) := by
    linarith [le_max_left (probability P₀ (fun x => ε * N₀ ≤ |N_hat x - N₀|))
        (probability P₁ (fun x => ε * N₁ ≤ |N_hat x - N₁|)),
      le_max_right (probability P₀ (fun x => ε * N₀ ≤ |N_hat x - N₀|))
        (probability P₁ (fun x => ε * N₁ ≤ |N_hat x - N₁|))]
  linarith

theorem epoch_mle_chebyshev_upper (P : Law X) (K S : X → ℝ) {N L κ ε : ℝ}
    (hN : 0 < N) (hL : 0 < L) (hκ : 0 < κ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hK : rejection P (fun x => (K x - L * κ) ^ 2) ≤ L * κ)
    (hS : rejection P (fun x => (S x - N * K x) ^ 2) ≤ N ^ 2 * L * κ) :
    probability P (fun x => K x ≤ 0 ∨ ε * N ≤ |S x / K x - N|) ≤ 8 / (ε ^ 2 * L * κ) := by
  have hLK : 0 < L * κ := mul_pos hL hκ
  let A : X → Prop := fun x => (1 / 2) * (L * κ) ≤ |K x - L * κ|
  let B : X → Prop := fun x => (1 / 2) * ε * N * (L * κ) ≤ |S x - N * K x|
  have hsub : ∀ x, (K x ≤ 0 ∨ ε * N ≤ |S x / K x - N|) → A x ∨ B x := by
    intro x hx
    by_contra hnot
    dsimp only [A, B] at hnot
    push Not at hnot
    have hK_gt : (1 / 2) * (L * κ) < K x := by
      have := (abs_lt.mp hnot.1).1
      linarith
    have hK_pos : 0 < K x := by linarith
    rcases hx with hle0 | herr
    · linarith
    · have hratio : |S x / K x - N| = |S x - N * K x| / K x := by
        rw [show S x / K x - N = (S x - N * K x) / K x by field_simp [hK_pos.ne'],
          abs_div, abs_of_pos hK_pos]
      rw [hratio, le_div_iff₀ hK_pos] at herr
      have hprod : ε * N * ((1 / 2) * (L * κ)) < ε * N * K x :=
        mul_lt_mul_of_pos_left hK_gt (mul_pos hε0 hN)
      linarith [hnot.2]
  have hA : probability P A ≤ 4 / (L * κ) := by
    have ht : 0 < (1 / 2) * (L * κ) := by linarith
    calc
      probability P A ≤ rejection P (fun x => (K x - L * κ) ^ 2) / ((1 / 2) * (L * κ)) ^ 2 :=
        finite_chebyshev P K (L * κ) ht
      _ ≤ (L * κ) / ((1 / 2) * (L * κ)) ^ 2 :=
        div_le_div_of_nonneg_right hK (sq_nonneg _)
      _ = 4 / (L * κ) := by
        field_simp [hLK.ne']
        ring
  have hB : probability P B ≤ 4 / (ε ^ 2 * L * κ) := by
    have ht : 0 < (1 / 2) * ε * N * (L * κ) := by positivity
    have hcheb := finite_chebyshev P (fun x => S x - N * K x) 0 ht
    simp only [sub_zero] at hcheb
    calc
      probability P B ≤
          rejection P (fun x => (S x - N * K x) ^ 2) / ((1 / 2) * ε * N * (L * κ)) ^ 2 := hcheb
      _ ≤ (N ^ 2 * L * κ) / ((1 / 2) * ε * N * (L * κ)) ^ 2 :=
        div_le_div_of_nonneg_right hS (sq_nonneg _)
      _ = 4 / (ε ^ 2 * L * κ) := by
        field_simp [hε0.ne', hN.ne', hL.ne', hκ.ne']
        ring
  have hA' : 4 / (L * κ) ≤ 4 / (ε ^ 2 * L * κ) := by
    have hε2 : ε ^ 2 ≤ 1 := by nlinarith
    have hden : ε ^ 2 * L * κ ≤ L * κ := by nlinarith
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
  calc
    probability P (fun x => K x ≤ 0 ∨ ε * N ≤ |S x / K x - N|)
        ≤ probability P (fun x => A x ∨ B x) := probability_mono P hsub
    _ ≤ probability P A + probability P B := probability_union_le P A B
    _ ≤ 4 / (ε ^ 2 * L * κ) + 4 / (ε ^ 2 * L * κ) := by linarith
    _ = 8 / (ε ^ 2 * L * κ) := by ring

def kingmanHorizonConst (n : ℕ) : ℝ :=
  3 * ((n : ℝ) - 1) / ((n : ℝ) + 1)

private lemma kingmanHorizonConst_pos {n : ℕ} (hn : 2 ≤ n) : 0 < kingmanHorizonConst n := by
  unfold kingmanHorizonConst
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact div_pos (by linarith) (by linarith)

theorem demography_horizon_logarithmic {n : ℕ} (hn : 2 ≤ n) {M c t_plus : ℝ}
    (hM : 0 < M) (hc : 0 < c) (E_above : ℝ → ℝ)
    (heq : M * E_above t_plus = c)
    (hlo : Real.exp (-t_plus - 0.55) * kingmanHorizonConst n ≤ E_above t_plus)
    (hhi : E_above t_plus ≤ Real.exp (-t_plus + 0.55) * kingmanHorizonConst n) :
    |t_plus - Real.log (kingmanHorizonConst n * M / c)| ≤ 0.55 := by
  have ha : 0 < kingmanHorizonConst n := kingmanHorizonConst_pos hn
  have hE : E_above t_plus = c / M := (eq_div_iff hM.ne').mpr (by linarith)
  have hlo' : Real.exp (-t_plus - 0.55) ≤ c / (kingmanHorizonConst n * M) := by
    rw [hE] at hlo
    rw [le_div_iff₀ (mul_pos ha hM)]
    have hmul := mul_le_mul_of_nonneg_right hlo hM.le
    rw [div_mul_cancel₀ c hM.ne'] at hmul
    linarith
  have hhi' : c / (kingmanHorizonConst n * M) ≤ Real.exp (-t_plus + 0.55) := by
    rw [hE] at hhi
    rw [div_le_iff₀ (mul_pos ha hM)]
    have hmul := mul_le_mul_of_nonneg_right hhi hM.le
    rw [div_mul_cancel₀ c hM.ne'] at hmul
    linarith
  have hlog_inv : Real.log (c / (kingmanHorizonConst n * M)) =
      -Real.log (kingmanHorizonConst n * M / c) := by
    rw [← Real.log_inv, inv_div]
  have hlog_lo : -t_plus - 0.55 ≤ -Real.log (kingmanHorizonConst n * M / c) := by
    have h := Real.log_le_log (Real.exp_pos _) hlo'
    rwa [Real.log_exp, hlog_inv] at h
  have hlog_hi : -Real.log (kingmanHorizonConst n * M / c) ≤ -t_plus + 0.55 := by
    have h := Real.log_le_log (div_pos hc (mul_pos ha hM)) hhi'
    rwa [Real.log_exp, hlog_inv] at h
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem demography_horizon_unbounded {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c)
    (E_above t_plus : ℝ → ℝ)
    (ht1 : ∀ᶠ M in atTop, 1 ≤ t_plus M)
    (heq : ∀ᶠ M in atTop, M * E_above (t_plus M) = c)
    (henv : ∀ t, 1 ≤ t → Real.exp (-t - 0.55) * kingmanHorizonConst n ≤ E_above t ∧
      E_above t ≤ Real.exp (-t + 0.55) * kingmanHorizonConst n) :
    Tendsto t_plus atTop atTop := by
  have ha : 0 < kingmanHorizonConst n := kingmanHorizonConst_pos hn
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp ht1
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp heq
  rw [tendsto_atTop_atTop]
  intro B
  refine ⟨max (max M₁ M₂) (max 1 (c / kingmanHorizonConst n * Real.exp (B + 0.55))), ?_⟩
  intro M hM
  have hM12 : max M₁ M₂ ≤ M := (le_max_left _ _).trans hM
  have hM_right : max 1 (c / kingmanHorizonConst n * Real.exp (B + 0.55)) ≤ M :=
    (le_max_right _ _).trans hM
  have hMt1 : 1 ≤ t_plus M := hM₁ M ((le_max_left _ _).trans hM12)
  have hMeq : M * E_above (t_plus M) = c := hM₂ M ((le_max_right _ _).trans hM12)
  have hM1 : 1 ≤ M := (le_max_left _ _).trans hM_right
  have hM_pos : 0 < M := by linarith
  have hM2 : c / kingmanHorizonConst n * Real.exp (B + 0.55) ≤ M :=
    (le_max_right _ _).trans hM_right
  have hlog_band := demography_horizon_logarithmic hn hM_pos hc E_above hMeq
    (henv (t_plus M) hMt1).1 (henv (t_plus M) hMt1).2
  have hlow : Real.log (kingmanHorizonConst n * M / c) - 0.55 ≤ t_plus M := by
    linarith [(abs_le.mp hlog_band).1]
  have harg : Real.exp (B + 0.55) ≤ kingmanHorizonConst n * M / c := by
    rw [le_div_iff₀ hc]
    have hmul := mul_le_mul_of_nonneg_left hM2 ha.le
    have hsimp : kingmanHorizonConst n * (c / kingmanHorizonConst n * Real.exp (B + 0.55)) =
        c * Real.exp (B + 0.55) := by
      field_simp [ha.ne']
    linarith
  have hlog_ge : B + 0.55 ≤ Real.log (kingmanHorizonConst n * M / c) := by
    have h := Real.log_le_log (Real.exp_pos _) harg
    rwa [Real.log_exp] at h
  linarith

end EpochResolutionAndHorizon

end Rhone.Statistics.InformationLimits
