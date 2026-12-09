/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Rhone.Statistics.EvolutionaryForecasting

/-! # Statistical mechanics of evolution, free fitness, fitness flux, and speed limits -/

@[expose] public section

namespace Rhone.Statistics.EvolutionaryStatMech

section SellaHirshStatMech

noncomputable def meanFitness {K : ℕ} (F p : Fin K → ℝ) : ℝ :=
  ∑ i : Fin K, p i * F i

noncomputable def shannonEntropy {K : ℕ} (p : Fin K → ℝ) : ℝ :=
  - ∑ i : Fin K, p i * Real.log (p i)

noncomputable def simplexKL {K : ℕ} (p q : Fin K → ℝ) : ℝ :=
  ∑ i : Fin K, p i * Real.log (p i / q i)

noncomputable def boltzmannZ {K : ℕ} (ν : ℝ) (F : Fin K → ℝ) : ℝ :=
  ∑ i : Fin K, Real.exp (ν * F i)

noncomputable def boltzmannLaw {K : ℕ} (ν : ℝ) (F : Fin K → ℝ) (i : Fin K) : ℝ :=
  Real.exp (ν * F i) / boltzmannZ ν F

noncomputable def freeFitness {K : ℕ} (ν : ℝ) (F p : Fin K → ℝ) : ℝ :=
  meanFitness F p + shannonEntropy p / ν

noncomputable def substRate {K : ℕ} (μ π : Fin K → Fin K → ℝ) (i j : Fin K) : ℝ :=
  μ i j * π i j

noncomputable def schnakenbergRate {K : ℕ} (Q : Fin K → Fin K → ℝ) (p : Fin K → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin K, ∑ j : Fin K,
    (p i * Q i j - p j * Q j i) * Real.log ((p i * Q i j) / (p j * Q j i))

noncomputable def moranFixProb (N : ℕ) (wI wJ : ℝ) : ℝ :=
  if wI = wJ then 1 / (N : ℝ) else (1 - wI / wJ) / (1 - (wI / wJ) ^ N)

noncomputable def kimuraFixProb (ν dF : ℝ) : ℝ :=
  if dF = 0 then 1 / ν else dF / (1 - Real.exp (-ν * dF))

theorem boltzmannZ_pos {K : ℕ} [NeZero K] (ν : ℝ) (F : Fin K → ℝ) :
    0 < boltzmannZ ν F :=
  Finset.sum_pos (fun i _ => Real.exp_pos (ν * F i)) Finset.univ_nonempty

theorem boltzmannLaw_pos {K : ℕ} [NeZero K] (ν : ℝ) (F : Fin K → ℝ) (i : Fin K) :
    0 < boltzmannLaw ν F i :=
  div_pos (Real.exp_pos (ν * F i)) (boltzmannZ_pos ν F)

theorem boltzmannLaw_nonneg {K : ℕ} (ν : ℝ) (F : Fin K → ℝ) (i : Fin K) :
    0 ≤ boltzmannLaw ν F i :=
  div_nonneg (Real.exp_pos (ν * F i)).le
    (Finset.sum_nonneg fun j _ => (Real.exp_pos (ν * F j)).le)

theorem sum_boltzmannLaw_eq_one {K : ℕ} [NeZero K] (ν : ℝ) (F : Fin K → ℝ) :
    ∑ i : Fin K, boltzmannLaw ν F i = 1 := by
  simp_rw [boltzmannLaw, div_eq_mul_inv, ← Finset.sum_mul, ← div_eq_mul_inv]
  exact div_self (boltzmannZ_pos ν F).ne'

theorem boltzmannLaw_shift_invariant {K : ℕ} (ν c : ℝ) (F : Fin K → ℝ) (i : Fin K) :
    boltzmannLaw ν (fun j => F j + c) i = boltzmannLaw ν F i := by
  have hZ : boltzmannZ ν (fun j => F j + c) = boltzmannZ ν F * Real.exp (ν * c) := by
    simp only [boltzmannZ, mul_add, Real.exp_add, ← Finset.sum_mul]
  rw [boltzmannLaw, boltzmannLaw, hZ, mul_add, Real.exp_add]
  exact mul_div_mul_right _ _ (Real.exp_pos (ν * c)).ne'

theorem moranFixProb_ratio {N : ℕ} (hN : 1 ≤ N) {wI wJ : ℝ} (hwI : 0 < wI) (hwJ : 0 < wJ) :
    moranFixProb N wI wJ =
      Real.exp (((N : ℝ) - 1) * (Real.log wJ - Real.log wI)) * moranFixProb N wJ wI := by
  by_cases h : wI = wJ
  · subst h
    simp [moranFixProb]
  · have h' : wJ ≠ wI := Ne.symm h
    simp only [moranFixProb, h, h', ↓reduceIte]
    have hrpos : 0 < wI / wJ := div_pos hwI hwJ
    have hrinvpos : 0 < wJ / wI := div_pos hwJ hwI
    have hexp : Real.exp (((N : ℝ) - 1) * (Real.log wJ - Real.log wI)) = (wJ / wI) ^ (N - 1) := by
      rw [← Real.log_div hwJ.ne' hwI.ne', ← Nat.cast_one, ← Nat.cast_sub hN,
        Real.exp_nat_mul, Real.exp_log hrinvpos]
    rw [hexp]
    have hrpow : (wI / wJ) ^ N ≠ 0 := pow_ne_zero N hrpos.ne'
    have hprod : (wI / wJ) * (wJ / wI) = 1 := by field_simp
    have hpow_mul : (wI / wJ) ^ N * (wJ / wI) ^ N = 1 := by
      rw [← mul_pow, hprod, one_pow]
    have hpow_sub : (wI / wJ) ^ N * (wJ / wI) ^ (N - 1) = wI / wJ := by
      have hN' : (wI / wJ) ^ N = (wI / wJ) ^ (N - 1) * (wI / wJ) := by
        rw [← pow_succ, Nat.sub_add_cancel hN]
      rw [hN', mul_right_comm, ← mul_pow, hprod, one_pow, one_mul]
    have hnum : (wI / wJ) ^ N * ((wJ / wI) ^ (N - 1) * (1 - wJ / wI)) = -(1 - wI / wJ) := by
      calc (wI / wJ) ^ N * ((wJ / wI) ^ (N - 1) * (1 - wJ / wI))
          = ((wI / wJ) ^ N * (wJ / wI) ^ (N - 1)) * (1 - wJ / wI) := by ring
        _ = (wI / wJ) * (1 - wJ / wI) := by rw [hpow_sub]
        _ = wI / wJ - (wI / wJ) * (wJ / wI) := by ring
        _ = -(1 - wI / wJ) := by rw [hprod]; ring
    have hden : (wI / wJ) ^ N * (1 - (wJ / wI) ^ N) = -(1 - (wI / wJ) ^ N) := by
      calc (wI / wJ) ^ N * (1 - (wJ / wI) ^ N)
          = (wI / wJ) ^ N - (wI / wJ) ^ N * (wJ / wI) ^ N := by ring
        _ = -(1 - (wI / wJ) ^ N) := by rw [hpow_mul]; ring
    symm
    rw [← mul_div_assoc, ← mul_div_mul_left _ _ hrpow, hnum, hden, neg_div_neg_eq]

theorem kimuraFixProb_ratio {ν : ℝ} (dF : ℝ) :
    kimuraFixProb ν dF = Real.exp (ν * dF) * kimuraFixProb ν (-dF) := by
  by_cases h : dF = 0
  · subst h
    simp [kimuraFixProb]
  · have h' : -dF ≠ 0 := neg_ne_zero.mpr h
    simp only [kimuraFixProb, h, h', ↓reduceIte]
    have hden : Real.exp (ν * dF) * (1 - Real.exp (-ν * dF)) = -(1 - Real.exp (ν * dF)) := by
      have hexp : Real.exp (ν * dF) * Real.exp (-ν * dF) = 1 := by
        rw [← Real.exp_add]
        have : ν * dF + -ν * dF = 0 := by ring
        rw [this, Real.exp_zero]
      calc Real.exp (ν * dF) * (1 - Real.exp (-ν * dF))
          = Real.exp (ν * dF) - Real.exp (ν * dF) * Real.exp (-ν * dF) := by ring
        _ = -(1 - Real.exp (ν * dF)) := by rw [hexp]; ring
    calc dF / (1 - Real.exp (-ν * dF))
        = (Real.exp (ν * dF) * dF) / (Real.exp (ν * dF) * (1 - Real.exp (-ν * dF))) :=
            (mul_div_mul_left _ _ (Real.exp_pos (ν * dF)).ne').symm
      _ = (Real.exp (ν * dF) * dF) / -(1 - Real.exp (ν * dF)) := by rw [hden]
      _ = Real.exp (ν * dF) * (-dF / (1 - Real.exp (-ν * -dF))) := by
            rw [neg_mul_neg, div_neg]
            ring

theorem sellaHirsh_detailed_balance {K : ℕ} (ν : ℝ) (F : Fin K → ℝ)
    (μ π : Fin K → Fin K → ℝ)
    (hμ : ∀ i j, μ i j = μ j i)
    (hπ : ∀ i j, π i j = Real.exp (ν * (F j - F i)) * π j i)
    (i j : Fin K) :
    boltzmannLaw ν F i * substRate μ π i j = boltzmannLaw ν F j * substRate μ π j i := by
  simp only [boltzmannLaw, substRate]
  rw [hμ i j, hπ i j]
  have hexp : Real.exp (ν * F i) * Real.exp (ν * (F j - F i)) = Real.exp (ν * F j) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc Real.exp (ν * F i) / boltzmannZ ν F * (μ j i * (Real.exp (ν * (F j - F i)) * π j i))
      = (Real.exp (ν * F i) * Real.exp (ν * (F j - F i))) / boltzmannZ ν F * (μ j i * π j i) := by
          ring
    _ = Real.exp (ν * F j) / boltzmannZ ν F * (μ j i * π j i) := by rw [hexp]

theorem sellaHirsh_stationary {K : ℕ} (ν : ℝ) (F : Fin K → ℝ)
    (μ π : Fin K → Fin K → ℝ)
    (hμ : ∀ i j, μ i j = μ j i)
    (hπ : ∀ i j, π i j = Real.exp (ν * (F j - F i)) * π j i)
    (i : Fin K) :
    ∑ j : Fin K,
      (boltzmannLaw ν F j * substRate μ π j i - boltzmannLaw ν F i * substRate μ π i j) = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  rw [sellaHirsh_detailed_balance ν F μ π hμ hπ j i, sub_self]

private lemma kl_term_ge_sub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    a - b ≤ a * Real.log (a / b) := by
  rcases ha.eq_or_lt with rfl | ha'
  · simp [hb.le]
  · have h1 : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos hb ha')
    have h2 : a * Real.log (b / a) ≤ a * (b / a - 1) :=
      mul_le_mul_of_nonneg_left h1 ha'.le
    have h3 : a * (b / a - 1) = b - a := by field_simp [ha'.ne']
    have h4 : Real.log (b / a) = -Real.log (a / b) := by
      rw [Real.log_div hb.ne' ha'.ne', Real.log_div ha'.ne' hb.ne']
      ring
    rw [h3, h4] at h2
    linarith

theorem simplexKL_nonneg {K : ℕ} {p q : Fin K → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i : Fin K, p i = 1)
    (hq : ∀ i, 0 < q i) (hq1 : ∑ i : Fin K, q i = 1) :
    0 ≤ simplexKL p q := by
  have hsum : ∑ i : Fin K, (p i - q i) ≤ ∑ i : Fin K, p i * Real.log (p i / q i) :=
    Finset.sum_le_sum fun i _ => kl_term_ge_sub (hp i) (hq i)
  rw [Finset.sum_sub_distrib, hp1, hq1, sub_self] at hsum
  exact hsum

theorem simplexKL_eq_zero_iff {K : ℕ} {p q : Fin K → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i : Fin K, p i = 1)
    (hq : ∀ i, 0 < q i) (hq1 : ∑ i : Fin K, q i = 1) :
    simplexKL p q = 0 ↔ p = q := by
  constructor
  · intro hzero
    have hdiff : ∑ i : Fin K, (p i * Real.log (p i / q i) - (p i - q i)) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hp1, hq1, sub_self, sub_zero]
      exact hzero
    have hnn : ∀ i ∈ (Finset.univ : Finset (Fin K)),
        0 ≤ p i * Real.log (p i / q i) - (p i - q i) :=
      fun i _ => sub_nonneg.mpr (kl_term_ge_sub (hp i) (hq i))
    have heach := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdiff
    funext i
    have hi : p i * Real.log (p i / q i) = p i - q i := sub_eq_zero.mp (heach i (Finset.mem_univ i))
    rcases (hp i).eq_or_lt with hp0 | hp'
    · rw [← hp0, zero_mul, zero_sub] at hi
      linarith [hq i]
    · have hlog : Real.log (q i / p i) = q i / p i - 1 := by
        have h4 : Real.log (q i / p i) = -Real.log (p i / q i) := by
          rw [Real.log_div (hq i).ne' hp'.ne', Real.log_div hp'.ne' (hq i).ne']
          ring
        have hmul : p i * Real.log (q i / p i) = q i - p i := by
          rw [h4]
          linarith
        have hmul' : p i * Real.log (q i / p i) = p i * (q i / p i - 1) := by
          rw [hmul]
          field_simp [hp'.ne']
        exact mul_left_cancel₀ hp'.ne' hmul'
      by_contra hne
      have hne1 : q i / p i ≠ 1 := by
        intro h1
        exact hne ((div_eq_one_iff_eq hp'.ne').mp h1).symm
      have hlt : Real.log (q i / p i) < q i / p i - 1 :=
        Real.log_lt_sub_one_of_pos (div_pos (hq i) hp') hne1
      linarith
  · rintro rfl
    simp only [simplexKL]
    apply Finset.sum_eq_zero
    intro i _
    rw [div_self (hq i).ne', Real.log_one, mul_zero]

theorem freeFitness_boltzmann {K : ℕ} [NeZero K] {ν : ℝ} (hν : ν ≠ 0) (F : Fin K → ℝ) :
    freeFitness ν F (boltzmannLaw ν F) = Real.log (boltzmannZ ν F) / ν := by
  have hZ : 0 < boltzmannZ ν F := boltzmannZ_pos ν F
  have hlog : ∀ i : Fin K,
      Real.log (boltzmannLaw ν F i) = ν * F i - Real.log (boltzmannZ ν F) := by
    intro i
    rw [boltzmannLaw, Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
  have hS : shannonEntropy (boltzmannLaw ν F) =
      -ν * meanFitness F (boltzmannLaw ν F) + Real.log (boltzmannZ ν F) := by
    simp only [shannonEntropy, meanFitness, hlog]
    have h1 : ∑ i : Fin K, boltzmannLaw ν F i * (ν * F i - Real.log (boltzmannZ ν F)) =
        ν * (∑ i : Fin K, boltzmannLaw ν F i * F i) -
          (∑ i : Fin K, boltzmannLaw ν F i) * Real.log (boltzmannZ ν F) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [h1, sum_boltzmannLaw_eq_one, one_mul]
    ring
  rw [freeFitness, hS]
  field_simp [hν]
  ring

theorem freeFitness_gap_eq_kl_div {K : ℕ} [NeZero K] {ν : ℝ} (hν : ν ≠ 0)
    (F : Fin K → ℝ) {p : Fin K → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i : Fin K, p i = 1) :
    freeFitness ν F (boltzmannLaw ν F) - freeFitness ν F p =
      simplexKL p (boltzmannLaw ν F) / ν := by
  have hZ : 0 < boltzmannZ ν F := boltzmannZ_pos ν F
  have hq : ∀ i : Fin K, 0 < boltzmannLaw ν F i := boltzmannLaw_pos ν F
  have hsplit : ∀ i : Fin K,
      p i * Real.log (p i / boltzmannLaw ν F i) =
        p i * Real.log (p i) - p i * (ν * F i - Real.log (boltzmannZ ν F)) := by
    intro i
    rcases (hp i).eq_or_lt with hp0 | hp'
    · simp [← hp0]
    · rw [Real.log_div hp'.ne' (hq i).ne', boltzmannLaw,
        Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
      ring
  have hkl : simplexKL p (boltzmannLaw ν F) =
      -shannonEntropy p - ν * meanFitness F p + Real.log (boltzmannZ ν F) := by
    simp only [simplexKL, hsplit, Finset.sum_sub_distrib]
    have h2 : ∑ i : Fin K, p i * (ν * F i - Real.log (boltzmannZ ν F)) =
        ν * meanFitness F p - Real.log (boltzmannZ ν F) := by
      simp only [meanFitness, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp1, one_mul,
        Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [h2, shannonEntropy]
    ring
  rw [freeFitness_boltzmann hν F, freeFitness, hkl]
  field_simp [hν]
  ring

theorem sellaHirsh_freeFitness_unique_maximizer {K : ℕ} [NeZero K] {ν : ℝ} (hν : 0 < ν)
    (F : Fin K → ℝ) {p : Fin K → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i : Fin K, p i = 1) :
    freeFitness ν F p ≤ freeFitness ν F (boltzmannLaw ν F) ∧
      (freeFitness ν F p = freeFitness ν F (boltzmannLaw ν F) ↔ p = boltzmannLaw ν F) := by
  have hgap := freeFitness_gap_eq_kl_div hν.ne' F hp hp1
  have hkl_nn : 0 ≤ simplexKL p (boltzmannLaw ν F) :=
    simplexKL_nonneg hp hp1 (boltzmannLaw_pos ν F) (sum_boltzmannLaw_eq_one ν F)
  have hkl_zero : simplexKL p (boltzmannLaw ν F) = 0 ↔ p = boltzmannLaw ν F :=
    simplexKL_eq_zero_iff hp hp1 (boltzmannLaw_pos ν F) (sum_boltzmannLaw_eq_one ν F)
  constructor
  · have hdiv : 0 ≤ simplexKL p (boltzmannLaw ν F) / ν := div_nonneg hkl_nn hν.le
    linarith
  · constructor
    · intro heq
      have hdiv : simplexKL p (boltzmannLaw ν F) / ν = 0 := by linarith
      exact hkl_zero.mp ((div_eq_zero_iff.mp hdiv).resolve_right hν.ne')
    · intro heq
      rw [heq]

private lemma flux_log_term_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hsupp : a = 0 ↔ b = 0) :
    0 ≤ (a - b) * Real.log (a / b) := by
  rcases ha.eq_or_lt with rfl | ha'
  · have hb0 : b = 0 := hsupp.mp rfl
    simp [hb0]
  · have hb' : 0 < b := lt_of_le_of_ne hb (fun h => ha'.ne' (hsupp.mpr h.symm))
    rcases le_total a b with hab | hba
    · apply mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hab)
      exact Real.log_nonpos (div_pos ha' hb').le ((div_le_one hb').mpr hab)
    · apply mul_nonneg (sub_nonneg.mpr hba)
      exact Real.log_nonneg ((one_le_div hb').mpr hba)

private lemma flux_log_term_pos {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hsupp : a = 0 ↔ b = 0) (hne : a ≠ b) :
    0 < (a - b) * Real.log (a / b) := by
  have ha' : 0 < a := lt_of_le_of_ne ha (fun h => hne (h.symm.trans (hsupp.mp h.symm).symm))
  have hb' : 0 < b := lt_of_le_of_ne hb (fun h => hne ((hsupp.mpr h.symm).trans h))
  rcases lt_or_gt_of_ne hne with hab | hba
  · apply mul_pos_of_neg_of_neg (sub_neg.mpr hab)
    exact Real.log_neg (div_pos ha' hb') ((div_lt_one hb').mpr hab)
  · apply mul_pos (sub_pos.mpr hba)
    exact Real.log_pos ((one_lt_div hb').mpr hba)

theorem schnakenbergRate_nonneg {K : ℕ} {Q : Fin K → Fin K → ℝ} {p : Fin K → ℝ}
    (hp : ∀ i, 0 < p i) (hQ : ∀ i j, 0 ≤ Q i j)
    (hsupp : ∀ i j, Q i j = 0 ↔ Q j i = 0) :
    0 ≤ schnakenbergRate Q p := by
  rw [schnakenbergRate]
  apply mul_nonneg (by norm_num)
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  apply flux_log_term_nonneg (mul_nonneg (hp i).le (hQ i j)) (mul_nonneg (hp j).le (hQ j i))
  simp only [mul_eq_zero, (hp i).ne', (hp j).ne', false_or]
  exact hsupp i j

theorem schnakenbergRate_pos_of_flux_ne {K : ℕ} {Q : Fin K → Fin K → ℝ} {p : Fin K → ℝ}
    (hp : ∀ i, 0 < p i) (hQ : ∀ i j, 0 ≤ Q i j)
    (hsupp : ∀ i j, Q i j = 0 ↔ Q j i = 0)
    (hne : ∃ i j, p i * Q i j ≠ p j * Q j i) :
    0 < schnakenbergRate Q p := by
  rcases hne with ⟨i₀, j₀, hflux⟩
  rw [schnakenbergRate]
  apply mul_pos (by norm_num)
  have hterm_nn : ∀ i j : Fin K,
      0 ≤ (p i * Q i j - p j * Q j i) * Real.log ((p i * Q i j) / (p j * Q j i)) := by
    intro i j
    apply flux_log_term_nonneg (mul_nonneg (hp i).le (hQ i j)) (mul_nonneg (hp j).le (hQ j i))
    simp only [mul_eq_zero, (hp i).ne', (hp j).ne', false_or]
    exact hsupp i j
  have hterm_pos :
      0 < (p i₀ * Q i₀ j₀ - p j₀ * Q j₀ i₀) * Real.log ((p i₀ * Q i₀ j₀) / (p j₀ * Q j₀ i₀)) := by
    apply flux_log_term_pos (mul_nonneg (hp i₀).le (hQ i₀ j₀))
      (mul_nonneg (hp j₀).le (hQ j₀ i₀)) _ hflux
    simp only [mul_eq_zero, (hp i₀).ne', (hp j₀).ne', false_or]
    exact hsupp i₀ j₀
  have hinner_pos :
      0 < ∑ j : Fin K,
        (p i₀ * Q i₀ j - p j * Q j i₀) * Real.log ((p i₀ * Q i₀ j) / (p j * Q j i₀)) :=
    Finset.sum_pos' (fun j _ => hterm_nn i₀ j) ⟨j₀, Finset.mem_univ j₀, hterm_pos⟩
  exact Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ => hterm_nn i j)
    ⟨i₀, Finset.mem_univ i₀, hinner_pos⟩

private lemma supp_symm_of_detailed_balance {K : ℕ} [NeZero K] {ν : ℝ} {F : Fin K → ℝ}
    {Q : Fin K → Fin K → ℝ}
    (hdb : ∀ i j, boltzmannLaw ν F i * Q i j = boltzmannLaw ν F j * Q j i) :
    ∀ i j, Q i j = 0 ↔ Q j i = 0 := by
  intro i j
  have h1 := hdb i j
  have hi : boltzmannLaw ν F i ≠ 0 := (boltzmannLaw_pos ν F i).ne'
  have hj : boltzmannLaw ν F j ≠ 0 := (boltzmannLaw_pos ν F j).ne'
  constructor
  · intro h
    rw [h, mul_zero] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left hj
  · intro h
    rw [h, mul_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left hi

theorem hasDerivAt_freeFitness_eq_schnakenberg {K : ℕ} [NeZero K] {ν : ℝ} (hν : ν ≠ 0)
    (F : Fin K → ℝ) {p : ℝ → Fin K → ℝ} {t : ℝ} {Q : Fin K → Fin K → ℝ}
    (hp : ∀ i, 0 < p t i) (hQ : ∀ i j, 0 ≤ Q i j)
    (hdb : ∀ i j, boltzmannLaw ν F i * Q i j = boltzmannLaw ν F j * Q j i)
    (hderiv : ∀ i, HasDerivAt (fun s => p s i)
      (∑ j : Fin K, (p t j * Q j i - p t i * Q i j)) t) :
    HasDerivAt (fun s => freeFitness ν F (p s)) (schnakenbergRate Q (p t) / ν) t := by
  let dp : Fin K → ℝ := fun i => ∑ j : Fin K, (p t j * Q j i - p t i * Q i j)
  have hdp_sum : ∑ i : Fin K, dp i = 0 := by
    simp only [dp, Finset.sum_sub_distrib]
    rw [Finset.sum_comm (f := fun i j => p t j * Q j i), sub_self]
  have hmean : HasDerivAt (fun s => meanFitness F (p s)) (∑ i : Fin K, dp i * F i) t := by
    simpa only [meanFitness] using
      HasDerivAt.fun_sum fun i _ => (hderiv i).mul_const (F i)
  have hterm : ∀ i : Fin K,
      HasDerivAt (fun s => p s i * Real.log (p s i)) (dp i * Real.log (p t i) + dp i) t := by
    intro i
    have hlog := (hderiv i).log (hp i).ne'
    have hmul := (hderiv i).mul hlog
    have hsimp : dp i * Real.log (p t i) + p t i * (dp i / p t i) =
        dp i * Real.log (p t i) + dp i := by
      rw [mul_div_cancel₀ _ (hp i).ne']
    rwa [hsimp] at hmul
  have hent : HasDerivAt (fun s => shannonEntropy (p s))
      (-∑ i : Fin K, dp i * Real.log (p t i)) t := by
    have hsum := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hterm i).fun_neg
    have hsimp : -(∑ i : Fin K, (dp i * Real.log (p t i) + dp i)) =
        -∑ i : Fin K, dp i * Real.log (p t i) := by
      rw [Finset.sum_add_distrib, hdp_sum, add_zero]
    simpa only [shannonEntropy, hsimp] using hsum
  have hff : HasDerivAt (fun s => freeFitness ν F (p s))
      ((∑ i : Fin K, dp i * F i) + (-∑ i : Fin K, dp i * Real.log (p t i)) / ν) t :=
    hmean.add (hent.div_const ν)
  have hval : (∑ i : Fin K, dp i * F i) + (-∑ i : Fin K, dp i * Real.log (p t i)) / ν =
      schnakenbergRate Q (p t) / ν := by
    have hZ : 0 < boltzmannZ ν F := boltzmannZ_pos ν F
    have hsupp := supp_symm_of_detailed_balance hdb
    let A : Fin K → ℝ := fun i => Real.log (boltzmannLaw ν F i / p t i)
    have hnum1 : ν * (∑ i : Fin K, dp i * F i) - ∑ i : Fin K, dp i * Real.log (p t i) =
        ∑ i : Fin K, dp i * A i := by
      have hA : ∀ i : Fin K,
          ν * F i - Real.log (p t i) = A i + Real.log (boltzmannZ ν F) := by
        intro i
        simp only [A]
        rw [Real.log_div (boltzmannLaw_pos ν F i).ne' (hp i).ne', boltzmannLaw,
          Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
        ring
      calc ν * (∑ i : Fin K, dp i * F i) - ∑ i : Fin K, dp i * Real.log (p t i)
          = ∑ i : Fin K, dp i * (ν * F i - Real.log (p t i)) := by
              rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
              apply Finset.sum_congr rfl
              intro i _
              ring
        _ = ∑ i : Fin K, dp i * (A i + Real.log (boltzmannZ ν F)) := by
              apply Finset.sum_congr rfl
              intro i _
              rw [hA i]
        _ = (∑ i : Fin K, dp i * A i) + (∑ i : Fin K, dp i) * Real.log (boltzmannZ ν F) := by
              simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
        _ = ∑ i : Fin K, dp i * A i := by rw [hdp_sum, zero_mul, add_zero]
    have hnum2 : ∑ i : Fin K, dp i * A i = schnakenbergRate Q (p t) := by
      have hrew : ∑ i : Fin K, dp i * A i =
          ∑ i : Fin K, ∑ j : Fin K, p t i * Q i j * (A j - A i) := by
        simp only [dp, Finset.sum_mul, sub_mul, Finset.sum_sub_distrib]
        rw [Finset.sum_comm (f := fun i j => p t j * Q j i * A i)]
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        ring
      have hsymm : ∑ i : Fin K, ∑ j : Fin K, p t i * Q i j * (A j - A i) =
          (1 / 2 : ℝ) * ∑ i : Fin K, ∑ j : Fin K,
            (p t i * Q i j - p t j * Q j i) * (A j - A i) := by
        have hswap : ∑ i : Fin K, ∑ j : Fin K, p t i * Q i j * (A j - A i) =
            ∑ i : Fin K, ∑ j : Fin K, p t j * Q j i * (A i - A j) :=
          Finset.sum_comm
        have hadd : 2 * ∑ i : Fin K, ∑ j : Fin K, p t i * Q i j * (A j - A i) =
            ∑ i : Fin K, ∑ j : Fin K,
              (p t i * Q i j - p t j * Q j i) * (A j - A i) := by
          calc 2 * ∑ i : Fin K, ∑ j : Fin K, p t i * Q i j * (A j - A i)
              = (∑ i : Fin K, ∑ j : Fin K, p t i * Q i j * (A j - A i)) +
                  (∑ i : Fin K, ∑ j : Fin K, p t j * Q j i * (A i - A j)) := by
                  rw [two_mul]; nth_rw 2 [hswap]
            _ = ∑ i : Fin K, ∑ j : Fin K,
                  (p t i * Q i j - p t j * Q j i) * (A j - A i) := by
                  rw [← Finset.sum_add_distrib]
                  apply Finset.sum_congr rfl
                  intro i _
                  rw [← Finset.sum_add_distrib]
                  apply Finset.sum_congr rfl
                  intro j _
                  ring
        linarith
      rw [hrew, hsymm, schnakenbergRate]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      by_cases hQ0 : Q i j = 0
      · have hQ0' : Q j i = 0 := (hsupp i j).mp hQ0
        simp [hQ0, hQ0']
      · have hQpos : 0 < Q i j := lt_of_le_of_ne (hQ i j) (Ne.symm hQ0)
        have hQpos' : 0 < Q j i :=
          lt_of_le_of_ne (hQ j i) (Ne.symm (mt (hsupp i j).mpr hQ0))
        have hratio : boltzmannLaw ν F j / boltzmannLaw ν F i = Q i j / Q j i := by
          rw [div_eq_div_iff (boltzmannLaw_pos ν F i).ne' hQpos'.ne']
          linarith [hdb i j]
        have hlog_eq : A j - A i = Real.log ((p t i * Q i j) / (p t j * Q j i)) := by
          simp only [A]
          rw [Real.log_div (boltzmannLaw_pos ν F j).ne' (hp j).ne',
            Real.log_div (boltzmannLaw_pos ν F i).ne' (hp i).ne',
            Real.log_div (mul_pos (hp i) hQpos).ne' (mul_pos (hp j) hQpos').ne',
            Real.log_mul (hp i).ne' hQpos.ne', Real.log_mul (hp j).ne' hQpos'.ne']
          have hlog_ratio : Real.log (boltzmannLaw ν F j) - Real.log (boltzmannLaw ν F i) =
              Real.log (Q i j) - Real.log (Q j i) := by
            rw [← Real.log_div (boltzmannLaw_pos ν F j).ne' (boltzmannLaw_pos ν F i).ne',
              ← Real.log_div hQpos.ne' hQpos'.ne', hratio]
          linarith
        rw [hlog_eq]
    rw [← hnum2, ← hnum1]
    field_simp [hν]
    ring
  rwa [hval] at hff

theorem hasDerivAt_freeFitness_nonneg {K : ℕ} [NeZero K] {ν : ℝ} (hν : 0 < ν)
    (F : Fin K → ℝ) {p : ℝ → Fin K → ℝ} {t : ℝ} {Q : Fin K → Fin K → ℝ}
    (hp : ∀ i, 0 < p t i) (hQ : ∀ i j, 0 ≤ Q i j)
    (hdb : ∀ i j, boltzmannLaw ν F i * Q i j = boltzmannLaw ν F j * Q j i)
    (hderiv : ∀ i, HasDerivAt (fun s => p s i)
      (∑ j : Fin K, (p t j * Q j i - p t i * Q i j)) t) :
    0 ≤ deriv (fun s => freeFitness ν F (p s)) t := by
  rw [(hasDerivAt_freeFitness_eq_schnakenberg hν.ne' F hp hQ hdb hderiv).deriv]
  exact div_nonneg (schnakenbergRate_nonneg hp hQ (supp_symm_of_detailed_balance hdb)) hν.le

theorem hasDerivAt_freeFitness_pos_of_irreducible {K : ℕ} [NeZero K] {ν : ℝ} (hν : 0 < ν)
    (F : Fin K → ℝ) {p : ℝ → Fin K → ℝ} {t : ℝ} {Q : Fin K → Fin K → ℝ}
    (hp : ∀ i, 0 < p t i) (hp1 : ∑ i : Fin K, p t i = 1)
    (hQ : ∀ i j, 0 ≤ Q i j) (hQpos : ∀ i j, i ≠ j → 0 < Q i j)
    (hdb : ∀ i j, boltzmannLaw ν F i * Q i j = boltzmannLaw ν F j * Q j i)
    (hderiv : ∀ i, HasDerivAt (fun s => p s i)
      (∑ j : Fin K, (p t j * Q j i - p t i * Q i j)) t)
    (hne : p t ≠ boltzmannLaw ν F) :
    0 < deriv (fun s => freeFitness ν F (p s)) t := by
  rw [(hasDerivAt_freeFitness_eq_schnakenberg hν.ne' F hp hQ hdb hderiv).deriv]
  apply div_pos _ hν
  apply schnakenbergRate_pos_of_flux_ne hp hQ (supp_symm_of_detailed_balance hdb)
  by_contra hbal
  push Not at hbal
  apply hne
  funext i
  have hcross : ∀ j : Fin K, p t i * boltzmannLaw ν F j = p t j * boltzmannLaw ν F i := by
    intro j
    by_cases hij : i = j
    · subst hij; ring
    · have hQji : Q j i ≠ 0 := (hQpos j i (Ne.symm hij)).ne'
      apply mul_right_cancel₀ hQji
      calc p t i * boltzmannLaw ν F j * Q j i
          = p t i * (boltzmannLaw ν F j * Q j i) := by ring
        _ = p t i * (boltzmannLaw ν F i * Q i j) := by rw [← hdb i j]
        _ = boltzmannLaw ν F i * (p t i * Q i j) := by ring
        _ = boltzmannLaw ν F i * (p t j * Q j i) := by rw [hbal i j]
        _ = p t j * boltzmannLaw ν F i * Q j i := by ring
  have hsum : p t i * (∑ j : Fin K, boltzmannLaw ν F j) =
      (∑ j : Fin K, p t j) * boltzmannLaw ν F i := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => hcross j
  rw [sum_boltzmannLaw_eq_one, hp1, mul_one, one_mul] at hsum
  exact hsum

end SellaHirshStatMech

section MustonenLassigFlux

open Finset
open scoped BigOperators

noncomputable def forwardPathProb {K T : ℕ} (p0 : Fin K → ℝ)
    (M : Fin T → Fin K → Fin K → ℝ) (γ : Fin (T + 1) → Fin K) : ℝ :=
  p0 (γ 0) * ∏ t : Fin T, M t (γ t.castSucc) (γ t.succ)

noncomputable def reversePathProb {K T : ℕ} (qT : Fin K → ℝ)
    (M : Fin T → Fin K → Fin K → ℝ) (γ : Fin (T + 1) → Fin K) : ℝ :=
  qT (γ (Fin.last T)) * ∏ t : Fin T, M t (γ t.succ) (γ t.castSucc)

noncomputable def terminalLaw {K T : ℕ} (p0 : Fin K → ℝ)
    (M : Fin T → Fin K → Fin K → ℝ) (j : Fin K) : ℝ :=
  ∑ γ : Fin (T + 1) → Fin K, if γ (Fin.last T) = j then forwardPathProb p0 M γ else 0

noncomputable def fitnessFlux {K T : ℕ} (ν : ℝ)
    (F : Fin T → Fin K → ℝ) (γ : Fin (T + 1) → Fin K) : ℝ :=
  ∑ t : Fin T, ν * (F t (γ t.succ) - F t (γ t.castSucc))

noncomputable def totalEvoEntropyProd {K T : ℕ} (ν : ℝ) (F : Fin T → Fin K → ℝ)
    (p0 qT : Fin K → ℝ) (γ : Fin (T + 1) → Fin K) : ℝ :=
  Real.log (p0 (γ 0) / qT (γ (Fin.last T))) + fitnessFlux ν F γ

noncomputable def meanFitnessFlux {K T : ℕ} (ν : ℝ) (F : Fin T → Fin K → ℝ)
    (p0 : Fin K → ℝ) (M : Fin T → Fin K → Fin K → ℝ) : ℝ :=
  ∑ γ : Fin (T + 1) → Fin K, forwardPathProb p0 M γ * fitnessFlux ν F γ

noncomputable def meanTotalEvoEntropyProd {K T : ℕ} (ν : ℝ) (F : Fin T → Fin K → ℝ)
    (p0 qT : Fin K → ℝ) (M : Fin T → Fin K → Fin K → ℝ) : ℝ :=
  ∑ γ : Fin (T + 1) → Fin K, forwardPathProb p0 M γ * totalEvoEntropyProd ν F p0 qT γ

private def pathSnocEquiv (K T : ℕ) :
    ((Fin (T + 1) → Fin K) × Fin K) ≃ (Fin (T + 2) → Fin K) where
  toFun p := Fin.snoc p.1 p.2
  invFun γ := (Fin.init γ, γ (Fin.last (T + 1)))
  left_inv p := by
    rcases p with ⟨γ, x⟩
    ext i
    · simp
    · simp
  right_inv γ := Fin.snoc_init_self γ

private def pathConsEquiv (K T : ℕ) :
    (Fin K × (Fin (T + 1) → Fin K)) ≃ (Fin (T + 2) → Fin K) where
  toFun p := Fin.cons p.1 p.2
  invFun γ := (γ 0, Fin.tail γ)
  left_inv p := by
    rcases p with ⟨x, γ⟩
    ext i
    · simp
    · simp
  right_inv γ := Fin.cons_self_tail γ

private lemma forwardPathProb_snoc {K T : ℕ} (p0 : Fin K → ℝ)
    (M : Fin (T + 1) → Fin K → Fin K → ℝ) (γ : Fin (T + 1) → Fin K) (x : Fin K) :
    forwardPathProb p0 M (Fin.snoc γ x) =
      forwardPathProb p0 (fun t => M t.castSucc) γ * M (Fin.last T) (γ (Fin.last T)) x := by
  unfold forwardPathProb
  rw [Fin.prod_univ_castSucc]
  have h0 : Fin.snoc (α := fun _ => Fin K) γ x (0 : Fin (T + 2)) = γ 0 := by
    simp
  have hlast1 : Fin.snoc (α := fun _ => Fin K) γ x (Fin.last T).castSucc = γ (Fin.last T) :=
    Fin.snoc_castSucc (α := fun _ => Fin K) x γ (Fin.last T)
  have hlast2 : Fin.snoc (α := fun _ => Fin K) γ x (Fin.last T).succ = x := by
    simp
  have hprod :
      ∏ t : Fin T, M t.castSucc (Fin.snoc (α := fun _ => Fin K) γ x t.castSucc.castSucc)
          (Fin.snoc (α := fun _ => Fin K) γ x t.castSucc.succ) =
        ∏ t : Fin T, M t.castSucc (γ t.castSucc) (γ t.succ) := by
    refine Finset.prod_congr rfl fun t _ => ?_
    have h1 : Fin.snoc (α := fun _ => Fin K) γ x t.castSucc.castSucc = γ t.castSucc :=
      Fin.snoc_castSucc (α := fun _ => Fin K) x γ t.castSucc
    have h2 : Fin.snoc (α := fun _ => Fin K) γ x t.castSucc.succ = γ t.succ := by
      have hidx : (t.castSucc : Fin (T + 1)).succ = t.succ.castSucc := by
        ext
        simp
      rw [hidx]
      exact Fin.snoc_castSucc (α := fun _ => Fin K) x γ t.succ
    rw [h1, h2]
  rw [h0, hlast1, hlast2, hprod]
  ring

private lemma reversePathProb_cons {K T : ℕ} (qT : Fin K → ℝ)
    (M : Fin (T + 1) → Fin K → Fin K → ℝ) (x : Fin K) (γ : Fin (T + 1) → Fin K) :
    reversePathProb qT M (Fin.cons x γ) =
      reversePathProb qT (fun t => M t.succ) γ * M 0 (γ 0) x := by
  unfold reversePathProb
  rw [Fin.prod_univ_succ]
  have hlast : Fin.cons (α := fun _ => Fin K) x γ (Fin.last (T + 1)) = γ (Fin.last T) := by
    have hidx : Fin.last (T + 1) = (Fin.last T).succ := by
      ext
      simp
    rw [hidx]
    exact Fin.cons_succ (α := fun _ => Fin K) x γ (Fin.last T)
  have h0a : Fin.cons (α := fun _ => Fin K) x γ (0 : Fin (T + 1)).castSucc = x := by
    simp
  have h0b : Fin.cons (α := fun _ => Fin K) x γ (0 : Fin (T + 1)).succ = γ 0 :=
    Fin.cons_succ (α := fun _ => Fin K) x γ 0
  have hprod :
      ∏ t : Fin T,
          M t.succ (Fin.cons (α := fun _ => Fin K) x γ t.succ.succ)
            (Fin.cons (α := fun _ => Fin K) x γ t.succ.castSucc) =
        ∏ t : Fin T, M t.succ (γ t.succ) (γ t.castSucc) := by
    refine Finset.prod_congr rfl fun t _ => ?_
    have h1 : Fin.cons (α := fun _ => Fin K) x γ t.succ.succ = γ t.succ :=
      Fin.cons_succ (α := fun _ => Fin K) x γ t.succ
    have h2 : Fin.cons (α := fun _ => Fin K) x γ t.succ.castSucc = γ t.castSucc := by
      have hidx : (t.succ : Fin (T + 1)).castSucc = t.castSucc.succ := by
        ext
        simp
      rw [hidx]
      exact Fin.cons_succ (α := fun _ => Fin K) x γ t.castSucc
    rw [h1, h2]
  rw [hlast, h0a, h0b, hprod]
  ring

theorem forwardPathProb_nonneg {K T : ℕ} (p0 : Fin K → ℝ)
    (M : Fin T → Fin K → Fin K → ℝ) (γ : Fin (T + 1) → Fin K)
    (hp0 : ∀ i, 0 ≤ p0 i) (hM : ∀ t i j, 0 ≤ M t i j) :
    0 ≤ forwardPathProb p0 M γ :=
  mul_nonneg (hp0 (γ 0)) (Finset.prod_nonneg fun t _ => hM t (γ t.castSucc) (γ t.succ))

theorem reversePathProb_nonneg {K T : ℕ} (qT : Fin K → ℝ)
    (M : Fin T → Fin K → Fin K → ℝ) (γ : Fin (T + 1) → Fin K)
    (hqT : ∀ i, 0 ≤ qT i) (hM : ∀ t i j, 0 ≤ M t i j) :
    0 ≤ reversePathProb qT M γ :=
  mul_nonneg (hqT (γ (Fin.last T)))
    (Finset.prod_nonneg fun t _ => hM t (γ t.succ) (γ t.castSucc))

theorem initialMarginal_forwardPathProb {K T : ℕ} (p0 : Fin K → ℝ)
    (M : Fin T → Fin K → Fin K → ℝ) (hM : ∀ t a, ∑ b : Fin K, M t a b = 1) (i : Fin K) :
    (∑ γ : Fin (T + 1) → Fin K, if γ 0 = i then forwardPathProb p0 M γ else 0) = p0 i := by
  induction T with
  | zero =>
    rw [← (Equiv.funUnique (Fin 1) (Fin K)).symm.sum_comp]
    simp [forwardPathProb]
  | succ T ih =>
    rw [← (pathSnocEquiv K T).sum_comp, Fintype.sum_prod_type]
    have hstep :
        ∀ γ : Fin (T + 1) → Fin K,
          (∑ x : Fin K,
            if pathSnocEquiv K T (γ, x) 0 = i then forwardPathProb p0 M (pathSnocEquiv K T (γ, x))
            else 0) =
          if γ 0 = i then forwardPathProb p0 (fun t => M t.castSucc) γ else 0 := by
      intro γ
      have h0 : ∀ x : Fin K, pathSnocEquiv K T (γ, x) 0 = γ 0 := by
        intro x
        simp [pathSnocEquiv]
      by_cases hγ : γ 0 = i
      · simp_rw [h0, hγ]
        simp only [↓reduceIte, pathSnocEquiv, Equiv.coe_fn_mk, forwardPathProb_snoc]
        rw [← Finset.mul_sum, hM (Fin.last T) (γ (Fin.last T)), mul_one]
      · simp [h0, hγ]
    simp_rw [hstep]
    exact ih (fun t => M t.castSucc) (fun t a => hM t.castSucc a)

theorem sum_forwardPathProb_eq_one {K T : ℕ} (p0 : Fin K → ℝ)
    (M : Fin T → Fin K → Fin K → ℝ) (hp0 : ∑ i : Fin K, p0 i = 1)
    (hM : ∀ t i, ∑ j : Fin K, M t i j = 1) :
    ∑ γ : Fin (T + 1) → Fin K, forwardPathProb p0 M γ = 1 := by
  have hdecomp :
      ∑ γ : Fin (T + 1) → Fin K, forwardPathProb p0 M γ =
        ∑ i : Fin K, ∑ γ : Fin (T + 1) → Fin K, if γ 0 = i then forwardPathProb p0 M γ else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ => ?_
    simp
  rw [hdecomp]
  simp_rw [initialMarginal_forwardPathProb p0 M hM]
  exact hp0

theorem sum_reversePathProb_eq_one {K T : ℕ} (qT : Fin K → ℝ)
    (M : Fin T → Fin K → Fin K → ℝ) (hqT : ∑ i : Fin K, qT i = 1)
    (hM : ∀ t i, ∑ j : Fin K, M t i j = 1) :
    ∑ γ : Fin (T + 1) → Fin K, reversePathProb qT M γ = 1 := by
  induction T with
  | zero =>
    rw [← (Equiv.funUnique (Fin 1) (Fin K)).symm.sum_comp]
    simpa [reversePathProb] using hqT
  | succ T ih =>
    rw [← (pathConsEquiv K T).sum_comp, Fintype.sum_prod_type_right]
    have hstep :
        ∀ γ : Fin (T + 1) → Fin K,
          (∑ x : Fin K, reversePathProb qT M (pathConsEquiv K T (x, γ))) =
            reversePathProb qT (fun t => M t.succ) γ := by
      intro γ
      simp only [pathConsEquiv, Equiv.coe_fn_mk, reversePathProb_cons]
      rw [← Finset.mul_sum, hM 0 (γ 0), mul_one]
    simp_rw [hstep]
    exact ih (fun t => M t.succ) (fun t i => hM t.succ i)

theorem terminalLaw_nonneg {K T : ℕ} (p0 : Fin K → ℝ)
    (M : Fin T → Fin K → Fin K → ℝ) (hp0 : ∀ i, 0 ≤ p0 i) (hM : ∀ t i j, 0 ≤ M t i j)
    (j : Fin K) :
    0 ≤ terminalLaw p0 M j := by
  unfold terminalLaw
  refine Finset.sum_nonneg fun γ _ => ?_
  split_ifs
  · exact forwardPathProb_nonneg p0 M γ hp0 hM
  · exact le_rfl

theorem sum_terminalLaw_eq_one {K T : ℕ} (p0 : Fin K → ℝ)
    (M : Fin T → Fin K → Fin K → ℝ) (hp0 : ∑ i : Fin K, p0 i = 1)
    (hM : ∀ t i, ∑ j : Fin K, M t i j = 1) :
    ∑ j : Fin K, terminalLaw p0 M j = 1 := by
  unfold terminalLaw
  rw [Finset.sum_comm]
  have hinner :
      ∀ γ : Fin (T + 1) → Fin K,
        (∑ j : Fin K, if γ (Fin.last T) = j then forwardPathProb p0 M γ else 0) =
          forwardPathProb p0 M γ := by
    intro γ
    simp
  simp_rw [hinner]
  exact sum_forwardPathProb_eq_one p0 M hp0 hM

theorem path_detailed_fluctuation {K T : ℕ} (ν : ℝ) (F : Fin T → Fin K → ℝ)
    (p0 qT : Fin K → ℝ) (M : Fin T → Fin K → Fin K → ℝ) (γ : Fin (T + 1) → Fin K)
    (hp0 : ∀ i, 0 < p0 i) (hqT : ∀ i, 0 < qT i)
    (hdb : ∀ t i j, M t i j = Real.exp (ν * (F t j - F t i)) * M t j i) :
    forwardPathProb p0 M γ * Real.exp (- totalEvoEntropyProd ν F p0 qT γ) =
      reversePathProb qT M γ := by
  unfold forwardPathProb reversePathProb totalEvoEntropyProd fitnessFlux
  have hlog :
      Real.exp (- Real.log (p0 (γ 0) / qT (γ (Fin.last T)))) =
        qT (γ (Fin.last T)) / p0 (γ 0) := by
    rw [Real.exp_neg, Real.exp_log (div_pos (hp0 (γ 0)) (hqT (γ (Fin.last T)))), inv_div]
  have hprod :
      ∏ t : Fin T, M t (γ t.castSucc) (γ t.succ) =
        Real.exp (∑ t : Fin T, ν * (F t (γ t.succ) - F t (γ t.castSucc))) *
          ∏ t : Fin T, M t (γ t.succ) (γ t.castSucc) := by
    calc
      ∏ t : Fin T, M t (γ t.castSucc) (γ t.succ)
          = ∏ t : Fin T,
              (Real.exp (ν * (F t (γ t.succ) - F t (γ t.castSucc))) *
                M t (γ t.succ) (γ t.castSucc)) := by
            refine Finset.prod_congr rfl fun t _ => hdb t (γ t.castSucc) (γ t.succ)
      _ = (∏ t : Fin T, Real.exp (ν * (F t (γ t.succ) - F t (γ t.castSucc)))) *
            ∏ t : Fin T, M t (γ t.succ) (γ t.castSucc) := Finset.prod_mul_distrib
      _ = Real.exp (∑ t : Fin T, ν * (F t (γ t.succ) - F t (γ t.castSucc))) *
            ∏ t : Fin T, M t (γ t.succ) (γ t.castSucc) := by
            rw [Real.exp_sum]
  rw [neg_add, Real.exp_add, hlog, hprod]
  have hp0ne : p0 (γ 0) ≠ 0 := (hp0 (γ 0)).ne'
  have hexp_cancel :
      Real.exp (∑ t : Fin T, ν * (F t (γ t.succ) - F t (γ t.castSucc))) *
        Real.exp (- ∑ t : Fin T, ν * (F t (γ t.succ) - F t (γ t.castSucc))) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc
    p0 (γ 0) *
        (Real.exp (∑ t : Fin T, ν * (F t (γ t.succ) - F t (γ t.castSucc))) *
          ∏ t : Fin T, M t (γ t.succ) (γ t.castSucc)) *
        (qT (γ (Fin.last T)) / p0 (γ 0) *
          Real.exp (- ∑ t : Fin T, ν * (F t (γ t.succ) - F t (γ t.castSucc))))
        = (p0 (γ 0) * (qT (γ (Fin.last T)) / p0 (γ 0))) *
            (Real.exp (∑ t : Fin T, ν * (F t (γ t.succ) - F t (γ t.castSucc))) *
              Real.exp (- ∑ t : Fin T, ν * (F t (γ t.succ) - F t (γ t.castSucc)))) *
            ∏ t : Fin T, M t (γ t.succ) (γ t.castSucc) := by
          ring
    _ = qT (γ (Fin.last T)) * ∏ t : Fin T, M t (γ t.succ) (γ t.castSucc) := by
          rw [mul_div_cancel₀ _ hp0ne, hexp_cancel, mul_one]

theorem mustonenLassig_fluctuation_theorem {K T : ℕ} (ν : ℝ) (F : Fin T → Fin K → ℝ)
    (p0 qT : Fin K → ℝ) (M : Fin T → Fin K → Fin K → ℝ)
    (hp0 : ∀ i, 0 < p0 i) (hqT : ∀ i, 0 < qT i)
    (hqT_sum : ∑ i : Fin K, qT i = 1) (hM_sum : ∀ t i, ∑ j : Fin K, M t i j = 1)
    (hdb : ∀ t i j, M t i j = Real.exp (ν * (F t j - F t i)) * M t j i) :
    ∑ γ : Fin (T + 1) → Fin K,
      forwardPathProb p0 M γ * Real.exp (- totalEvoEntropyProd ν F p0 qT γ) = 1 := by
  simp_rw [path_detailed_fluctuation ν F p0 qT M _ hp0 hqT hdb]
  exact sum_reversePathProb_eq_one qT M hqT_sum hM_sum

theorem mustonenLassig_second_law {K T : ℕ} (ν : ℝ) (F : Fin T → Fin K → ℝ)
    (p0 qT : Fin K → ℝ) (M : Fin T → Fin K → Fin K → ℝ)
    (hp0 : ∀ i, 0 < p0 i) (hp0_sum : ∑ i : Fin K, p0 i = 1)
    (hqT : ∀ i, 0 < qT i) (hqT_sum : ∑ i : Fin K, qT i = 1)
    (hM_nonneg : ∀ t i j, 0 ≤ M t i j) (hM_sum : ∀ t i, ∑ j : Fin K, M t i j = 1)
    (hdb : ∀ t i j, M t i j = Real.exp (ν * (F t j - F t i)) * M t j i) :
    0 ≤ meanTotalEvoEntropyProd ν F p0 qT M := by
  have hterm :
      ∀ γ : Fin (T + 1) → Fin K,
        forwardPathProb p0 M γ * (1 - totalEvoEntropyProd ν F p0 qT γ) ≤
          forwardPathProb p0 M γ * Real.exp (- totalEvoEntropyProd ν F p0 qT γ) := by
    intro γ
    have hp : 0 ≤ forwardPathProb p0 M γ :=
      forwardPathProb_nonneg p0 M γ (fun i => (hp0 i).le) hM_nonneg
    have hexp : 1 - totalEvoEntropyProd ν F p0 qT γ ≤
        Real.exp (- totalEvoEntropyProd ν F p0 qT γ) := by
      linarith [Real.add_one_le_exp (- totalEvoEntropyProd ν F p0 qT γ)]
    exact mul_le_mul_of_nonneg_left hexp hp
  have hsum :
      ∑ γ : Fin (T + 1) → Fin K,
        forwardPathProb p0 M γ * (1 - totalEvoEntropyProd ν F p0 qT γ) ≤
      ∑ γ : Fin (T + 1) → Fin K,
        forwardPathProb p0 M γ * Real.exp (- totalEvoEntropyProd ν F p0 qT γ) :=
    Finset.sum_le_sum fun γ _ => hterm γ
  have hlhs :
      ∑ γ : Fin (T + 1) → Fin K,
        forwardPathProb p0 M γ * (1 - totalEvoEntropyProd ν F p0 qT γ) =
      1 - meanTotalEvoEntropyProd ν F p0 qT M := by
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
    rw [sum_forwardPathProb_eq_one p0 M hp0_sum hM_sum]
    rfl
  have hrhs := mustonenLassig_fluctuation_theorem ν F p0 qT M hp0 hqT hqT_sum hM_sum hdb
  linarith

theorem mustonenLassig_strict_pos_of_irreversible {K T : ℕ} (ν : ℝ) (F : Fin T → Fin K → ℝ)
    (p0 qT : Fin K → ℝ) (M : Fin T → Fin K → Fin K → ℝ)
    (hp0 : ∀ i, 0 < p0 i) (hp0_sum : ∑ i : Fin K, p0 i = 1)
    (hqT : ∀ i, 0 < qT i) (hqT_sum : ∑ i : Fin K, qT i = 1)
    (hM_nonneg : ∀ t i j, 0 ≤ M t i j) (hM_sum : ∀ t i, ∑ j : Fin K, M t i j = 1)
    (hdb : ∀ t i j, M t i j = Real.exp (ν * (F t j - F t i)) * M t j i)
    (hirr : ∃ γ : Fin (T + 1) → Fin K,
      0 < forwardPathProb p0 M γ ∧ forwardPathProb p0 M γ ≠ reversePathProb qT M γ) :
    0 < meanTotalEvoEntropyProd ν F p0 qT M := by
  obtain ⟨γ0, hγ0_pos, hγ0_ne⟩ := hirr
  have hterm :
      ∀ γ : Fin (T + 1) → Fin K,
        forwardPathProb p0 M γ * (1 - totalEvoEntropyProd ν F p0 qT γ) ≤
          forwardPathProb p0 M γ * Real.exp (- totalEvoEntropyProd ν F p0 qT γ) := by
    intro γ
    have hp : 0 ≤ forwardPathProb p0 M γ :=
      forwardPathProb_nonneg p0 M γ (fun i => (hp0 i).le) hM_nonneg
    have hexp : 1 - totalEvoEntropyProd ν F p0 qT γ ≤
        Real.exp (- totalEvoEntropyProd ν F p0 qT γ) := by
      linarith [Real.add_one_le_exp (- totalEvoEntropyProd ν F p0 qT γ)]
    exact mul_le_mul_of_nonneg_left hexp hp
  have hσ0_ne : totalEvoEntropyProd ν F p0 qT γ0 ≠ 0 := by
    intro hzero
    have hfluct := path_detailed_fluctuation ν F p0 qT M γ0 hp0 hqT hdb
    rw [hzero, neg_zero, Real.exp_zero, mul_one] at hfluct
    exact hγ0_ne hfluct
  have hstrict0 :
      forwardPathProb p0 M γ0 * (1 - totalEvoEntropyProd ν F p0 qT γ0) <
        forwardPathProb p0 M γ0 * Real.exp (- totalEvoEntropyProd ν F p0 qT γ0) := by
    have hexp_lt :
        1 - totalEvoEntropyProd ν F p0 qT γ0 <
          Real.exp (- totalEvoEntropyProd ν F p0 qT γ0) := by
      have hlt := Real.add_one_lt_exp (neg_ne_zero.mpr hσ0_ne)
      linarith
    exact mul_lt_mul_of_pos_left hexp_lt hγ0_pos
  have hsum :
      ∑ γ : Fin (T + 1) → Fin K,
        forwardPathProb p0 M γ * (1 - totalEvoEntropyProd ν F p0 qT γ) <
      ∑ γ : Fin (T + 1) → Fin K,
        forwardPathProb p0 M γ * Real.exp (- totalEvoEntropyProd ν F p0 qT γ) :=
    Finset.sum_lt_sum (fun γ _ => hterm γ) ⟨γ0, Finset.mem_univ γ0, hstrict0⟩
  have hlhs :
      ∑ γ : Fin (T + 1) → Fin K,
        forwardPathProb p0 M γ * (1 - totalEvoEntropyProd ν F p0 qT γ) =
      1 - meanTotalEvoEntropyProd ν F p0 qT M := by
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
    rw [sum_forwardPathProb_eq_one p0 M hp0_sum hM_sum]
    rfl
  have hrhs := mustonenLassig_fluctuation_theorem ν F p0 qT M hp0 hqT hqT_sum hM_sum hdb
  linarith

theorem meanTotalEvoEntropyProd_eq_pathKL {K T : ℕ} (ν : ℝ) (F : Fin T → Fin K → ℝ)
    (p0 qT : Fin K → ℝ) (M : Fin T → Fin K → Fin K → ℝ)
    (hp0 : ∀ i, 0 < p0 i) (hqT : ∀ i, 0 < qT i)
    (hdb : ∀ t i j, M t i j = Real.exp (ν * (F t j - F t i)) * M t j i)
    (hrev_pos : ∀ γ : Fin (T + 1) → Fin K, 0 < reversePathProb qT M γ) :
    meanTotalEvoEntropyProd ν F p0 qT M =
      ∑ γ : Fin (T + 1) → Fin K,
        forwardPathProb p0 M γ * Real.log (forwardPathProb p0 M γ / reversePathProb qT M γ) := by
  unfold meanTotalEvoEntropyProd
  refine Finset.sum_congr rfl fun γ _ => ?_
  have hfluct := path_detailed_fluctuation ν F p0 qT M γ hp0 hqT hdb
  have hratio :
      forwardPathProb p0 M γ / reversePathProb qT M γ =
        Real.exp (totalEvoEntropyProd ν F p0 qT γ) := by
    have hmul :
        forwardPathProb p0 M γ =
          reversePathProb qT M γ * Real.exp (totalEvoEntropyProd ν F p0 qT γ) := by
      calc
        forwardPathProb p0 M γ
            = forwardPathProb p0 M γ * Real.exp (- totalEvoEntropyProd ν F p0 qT γ) *
                Real.exp (totalEvoEntropyProd ν F p0 qT γ) := by
              rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        _ = reversePathProb qT M γ * Real.exp (totalEvoEntropyProd ν F p0 qT γ) := by
              rw [hfluct]
    rw [hmul, mul_div_cancel_left₀ _ (hrev_pos γ).ne']
  rw [hratio, Real.log_exp]

theorem meanTotalEvoEntropyProd_eq_delta_entropy_add_flux {K T : ℕ} (ν : ℝ)
    (F : Fin T → Fin K → ℝ) (p0 : Fin K → ℝ) (M : Fin T → Fin K → Fin K → ℝ)
    (hp0 : ∀ i, 0 < p0 i) (hpT : ∀ j, 0 < terminalLaw p0 M j)
    (hM_sum : ∀ t i, ∑ j : Fin K, M t i j = 1) :
    meanTotalEvoEntropyProd ν F p0 (terminalLaw p0 M) M =
      (shannonEntropy (terminalLaw p0 M) - shannonEntropy p0) + meanFitnessFlux ν F p0 M := by
  unfold meanTotalEvoEntropyProd totalEvoEntropyProd meanFitnessFlux
  have hsplit :
      ∑ γ : Fin (T + 1) → Fin K,
        forwardPathProb p0 M γ *
          (Real.log (p0 (γ 0) / terminalLaw p0 M (γ (Fin.last T))) + fitnessFlux ν F γ) =
      (∑ γ : Fin (T + 1) → Fin K,
        forwardPathProb p0 M γ * Real.log (p0 (γ 0))) -
      (∑ γ : Fin (T + 1) → Fin K,
        forwardPathProb p0 M γ * Real.log (terminalLaw p0 M (γ (Fin.last T)))) +
      ∑ γ : Fin (T + 1) → Fin K, forwardPathProb p0 M γ * fitnessFlux ν F γ := by
    have hlog :
        ∀ γ : Fin (T + 1) → Fin K,
          forwardPathProb p0 M γ *
            (Real.log (p0 (γ 0) / terminalLaw p0 M (γ (Fin.last T))) + fitnessFlux ν F γ) =
          (forwardPathProb p0 M γ * Real.log (p0 (γ 0)) -
            forwardPathProb p0 M γ * Real.log (terminalLaw p0 M (γ (Fin.last T)))) +
          forwardPathProb p0 M γ * fitnessFlux ν F γ := by
      intro γ
      rw [Real.log_div (hp0 (γ 0)).ne' (hpT (γ (Fin.last T))).ne']
      ring
    simp_rw [hlog, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hinit :
      ∑ γ : Fin (T + 1) → Fin K, forwardPathProb p0 M γ * Real.log (p0 (γ 0)) =
        - shannonEntropy p0 := by
    have hgroup :
        ∑ γ : Fin (T + 1) → Fin K, forwardPathProb p0 M γ * Real.log (p0 (γ 0)) =
          ∑ i : Fin K,
            (∑ γ : Fin (T + 1) → Fin K, if γ 0 = i then forwardPathProb p0 M γ else 0) *
              Real.log (p0 i) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun γ _ => ?_
      have hite :
          ∀ i : Fin K,
            (if γ 0 = i then forwardPathProb p0 M γ else 0) * Real.log (p0 i) =
              if γ 0 = i then forwardPathProb p0 M γ * Real.log (p0 (γ 0)) else 0 := by
        intro i
        split_ifs with h
        · rw [h]
        · rw [zero_mul]
      simp_rw [hite]
      simp
    rw [hgroup]
    simp_rw [initialMarginal_forwardPathProb p0 M hM_sum]
    unfold shannonEntropy
    ring
  have hterm :
      ∑ γ : Fin (T + 1) → Fin K,
        forwardPathProb p0 M γ * Real.log (terminalLaw p0 M (γ (Fin.last T))) =
        - shannonEntropy (terminalLaw p0 M) := by
    have hgroup :
        ∑ γ : Fin (T + 1) → Fin K,
          forwardPathProb p0 M γ * Real.log (terminalLaw p0 M (γ (Fin.last T))) =
          ∑ j : Fin K,
            terminalLaw p0 M j * Real.log (terminalLaw p0 M j) := by
      change
        ∑ γ : Fin (T + 1) → Fin K,
          forwardPathProb p0 M γ * Real.log (terminalLaw p0 M (γ (Fin.last T))) =
          ∑ j : Fin K,
            (∑ γ : Fin (T + 1) → Fin K, if γ (Fin.last T) = j then forwardPathProb p0 M γ else 0) *
              Real.log (terminalLaw p0 M j)
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun γ _ => ?_
      have hite :
          ∀ j : Fin K,
            (if γ (Fin.last T) = j then forwardPathProb p0 M γ else 0) *
                Real.log (terminalLaw p0 M j) =
              if γ (Fin.last T) = j then
                forwardPathProb p0 M γ * Real.log (terminalLaw p0 M (γ (Fin.last T)))
              else 0 := by
        intro j
        split_ifs with h
        · rw [h]
        · rw [zero_mul]
      simp_rw [hite]
      simp
    rw [hgroup]
    unfold shannonEntropy
    ring
  rw [hsplit, hinit, hterm]
  ring

theorem mustonenLassig_entropy_plus_flux_nonneg {K T : ℕ} (ν : ℝ)
    (F : Fin T → Fin K → ℝ) (p0 : Fin K → ℝ) (M : Fin T → Fin K → Fin K → ℝ)
    (hp0 : ∀ i, 0 < p0 i) (hp0_sum : ∑ i : Fin K, p0 i = 1)
    (hpT : ∀ j, 0 < terminalLaw p0 M j)
    (hM_nonneg : ∀ t i j, 0 ≤ M t i j) (hM_sum : ∀ t i, ∑ j : Fin K, M t i j = 1)
    (hdb : ∀ t i j, M t i j = Real.exp (ν * (F t j - F t i)) * M t j i) :
    0 ≤ (shannonEntropy (terminalLaw p0 M) - shannonEntropy p0) + meanFitnessFlux ν F p0 M := by
  rw [← meanTotalEvoEntropyProd_eq_delta_entropy_add_flux ν F p0 M hp0 hpT hM_sum]
  exact mustonenLassig_second_law ν F p0 (terminalLaw p0 M) M hp0 hp0_sum hpT
    (sum_terminalLaw_eq_one p0 M hp0_sum hM_sum) hM_nonneg hM_sum hdb

end MustonenLassigFlux

section ItoDechantSpeedLimit

open Finset
open scoped BigOperators

noncomputable def obsMean {K : ℕ} (p f : Fin K → ℝ) : ℝ :=
  ∑ i : Fin K, p i * f i

noncomputable def obsVar {K : ℕ} (p f : Fin K → ℝ) : ℝ :=
  ∑ i : Fin K, p i * (f i - obsMean p f) ^ 2

noncomputable def fisherInfoRate {K : ℕ} (p pDot : Fin K → ℝ) : ℝ :=
  ∑ i : Fin K, (pDot i) ^ 2 / p i

noncomputable def replicatorVel {K : ℕ} (p f : Fin K → ℝ) (i : Fin K) : ℝ :=
  p i * (f i - obsMean p f)

noncomputable def speedLimitEfficiency {K : ℕ} (p pDot f : Fin K → ℝ) : ℝ :=
  (∑ i : Fin K, f i * pDot i) ^ 2 / (obsVar p f * fisherInfoRate p pDot)

def obsMeanRat {K : ℕ} (p f : Fin K → ℚ) : ℚ :=
  ∑ i : Fin K, p i * f i

def obsVarRat {K : ℕ} (p f : Fin K → ℚ) : ℚ :=
  ∑ i : Fin K, p i * (f i - obsMeanRat p f) ^ 2

def fisherInfoRateRat {K : ℕ} (p pDot : Fin K → ℚ) : ℚ :=
  ∑ i : Fin K, (pDot i) ^ 2 / p i

def replicatorVelRat {K : ℕ} (p f : Fin K → ℚ) (i : Fin K) : ℚ :=
  p i * (f i - obsMeanRat p f)

def moranFixProbRat (N : ℕ) (wI wJ : ℚ) : ℚ :=
  if wI = wJ then 1 / (N : ℚ) else (1 - wI / wJ) / (1 - (wI / wJ) ^ N)

theorem obsVar_nonneg {K : ℕ} {p : Fin K → ℝ} (hp : ∀ i, 0 ≤ p i) (f : Fin K → ℝ) :
    0 ≤ obsVar p f :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)

theorem fisherInfoRate_nonneg {K : ℕ} {p : Fin K → ℝ} (hp : ∀ i, 0 ≤ p i) (pDot : Fin K → ℝ) :
    0 ≤ fisherInfoRate p pDot :=
  Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hp i)

theorem fisherInfoRate_eq_zero_iff {K : ℕ} {p : Fin K → ℝ} (hp : ∀ i, 0 < p i)
    (pDot : Fin K → ℝ) :
    fisherInfoRate p pDot = 0 ↔ ∀ i, pDot i = 0 := by
  unfold fisherInfoRate
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => div_nonneg (sq_nonneg _) (hp i).le]
  constructor
  · intro h i
    have hi := h i (Finset.mem_univ i)
    rcases div_eq_zero_iff.mp hi with hsq | hp0
    · exact sq_eq_zero_iff.mp hsq
    · exact absurd hp0 (hp i).ne'
  · intro h i _
    simp [h i]

theorem universal_evolutionary_speed_limit {K : ℕ} {p pDot : Fin K → ℝ}
    (hp : ∀ i, 0 < p i) (hpDot : ∑ i : Fin K, pDot i = 0) (f : Fin K → ℝ) :
    (|∑ i : Fin K, f i * pDot i|) ^ 2 ≤ obsVar p f * fisherInfoRate p pDot := by
  rw [sq_abs]
  set μ := obsMean p f
  have hshift : ∑ i : Fin K, f i * pDot i = ∑ i : Fin K, (f i - μ) * pDot i := by
    have hsub :
        ∑ i : Fin K, (f i - μ) * pDot i =
          (∑ i : Fin K, f i * pDot i) - μ * ∑ i : Fin K, pDot i := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsub, hpDot, mul_zero, sub_zero]
  rw [hshift]
  have hnn :
      0 ≤ ∑ i : Fin K, ∑ j : Fin K,
        p i * p j * ((f i - μ) * (pDot j / p j) - (f j - μ) * (pDot i / p i)) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hp i).le (hp j).le) (sq_nonneg _)
  have hid :
      ∑ i : Fin K, ∑ j : Fin K,
        p i * p j * ((f i - μ) * (pDot j / p j) - (f j - μ) * (pDot i / p i)) ^ 2 =
      2 * (obsVar p f * fisherInfoRate p pDot - (∑ i : Fin K, (f i - μ) * pDot i) ^ 2) := by
    have hterm : ∀ i j : Fin K,
        p i * p j * ((f i - μ) * (pDot j / p j) - (f j - μ) * (pDot i / p i)) ^ 2 =
        (p i * (f i - μ) ^ 2) * ((pDot j) ^ 2 / p j) +
          ((pDot i) ^ 2 / p i) * (p j * (f j - μ) ^ 2) -
          2 * (((f i - μ) * pDot i) * ((f j - μ) * pDot j)) := by
      intro i j
      have hi : p i ≠ 0 := (hp i).ne'
      have hj : p j ≠ 0 := (hp j).ne'
      field_simp [hi, hj]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]
    unfold obsVar fisherInfoRate
    ring
  linarith

theorem universal_evolutionary_speed_limit_sqrt {K : ℕ} {p pDot : Fin K → ℝ}
    (hp : ∀ i, 0 < p i) (hpDot : ∑ i : Fin K, pDot i = 0) (f : Fin K → ℝ) :
    |∑ i : Fin K, f i * pDot i| ≤ Real.sqrt (obsVar p f * fisherInfoRate p pDot) :=
  Real.le_sqrt_of_sq_le (universal_evolutionary_speed_limit hp hpDot f)

theorem hasDerivAt_obsMean {K : ℕ} {p : ℝ → Fin K → ℝ} {pDot : Fin K → ℝ} {t : ℝ}
    (hp_deriv : ∀ i, HasDerivAt (fun s => p s i) (pDot i) t) (f : Fin K → ℝ) :
    HasDerivAt (fun s => obsMean (p s) f) (∑ i : Fin K, f i * pDot i) t := by
  have hterm : ∀ i : Fin K, HasDerivAt (fun s => p s i * f i) (f i * pDot i) t := by
    intro i
    simpa [mul_comm] using (hp_deriv i).mul_const (f i)
  exact HasDerivAt.fun_sum fun i _ => hterm i

theorem hasDerivAt_obsMean_speed_limit {K : ℕ} {p : ℝ → Fin K → ℝ} {pDot : Fin K → ℝ} {t : ℝ}
    (hp_pos : ∀ i, 0 < p t i) (hp_sum : ∀ s, ∑ i : Fin K, p s i = 1)
    (hp_deriv : ∀ i, HasDerivAt (fun s => p s i) (pDot i) t) (f : Fin K → ℝ) :
    |deriv (fun s => obsMean (p s) f) t| ≤
      Real.sqrt (obsVar (p t) f * fisherInfoRate (p t) pDot) := by
  have hsum_deriv :
      HasDerivAt (fun s => ∑ i : Fin K, p s i) (∑ i : Fin K, pDot i) t :=
    HasDerivAt.fun_sum fun i _ => hp_deriv i
  have hconst : (fun s => ∑ i : Fin K, p s i) = fun _ => (1 : ℝ) := funext hp_sum
  rw [hconst] at hsum_deriv
  have hpDot : ∑ i : Fin K, pDot i = 0 := hsum_deriv.unique (hasDerivAt_const t (1 : ℝ))
  rw [(hasDerivAt_obsMean hp_deriv f).deriv]
  exact universal_evolutionary_speed_limit_sqrt hp_pos hpDot f

theorem sum_replicatorVel_eq_zero {K : ℕ} {p : Fin K → ℝ} (hp1 : ∑ i : Fin K, p i = 1)
    (f : Fin K → ℝ) :
    ∑ i : Fin K, replicatorVel p f i = 0 := by
  unfold replicatorVel
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [hp1, one_mul]
  unfold obsMean
  ring

theorem fisherInfoRate_replicatorVel {K : ℕ} {p : Fin K → ℝ} (hp : ∀ i, 0 < p i)
    (f : Fin K → ℝ) :
    fisherInfoRate p (replicatorVel p f) = obsVar p f := by
  unfold fisherInfoRate replicatorVel obsVar
  refine Finset.sum_congr rfl fun i _ => ?_
  have hne : p i ≠ 0 := (hp i).ne'
  field_simp [hne]

theorem mean_deriv_replicatorVel {K : ℕ} {p : Fin K → ℝ} (hp1 : ∑ i : Fin K, p i = 1)
    (f : Fin K → ℝ) :
    ∑ i : Fin K, f i * replicatorVel p f i = obsVar p f := by
  set μ := obsMean p f
  have hdiff :
      ∑ i : Fin K, f i * (p i * (f i - μ)) - ∑ i : Fin K, p i * (f i - μ) ^ 2 = 0 := by
    rw [← Finset.sum_sub_distrib]
    have hrew :
        ∑ i : Fin K, (f i * (p i * (f i - μ)) - p i * (f i - μ) ^ 2) =
          μ * (∑ i : Fin K, p i * f i - μ * ∑ i : Fin K, p i) := by
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hrew, hp1]
    change μ * (μ - μ * 1) = 0
    ring
  unfold replicatorVel obsVar
  linarith

theorem replicator_attains_speed_limit {K : ℕ} {p : Fin K → ℝ} (hp : ∀ i, 0 < p i)
    (hp1 : ∑ i : Fin K, p i = 1) (f : Fin K → ℝ) :
    fisherInfoRate p (replicatorVel p f) = obsVar p f ∧
      ∑ i : Fin K, f i * replicatorVel p f i =
        Real.sqrt (obsVar p f * fisherInfoRate p (replicatorVel p f)) := by
  refine ⟨fisherInfoRate_replicatorVel hp f, ?_⟩
  rw [mean_deriv_replicatorVel hp1 f, fisherInfoRate_replicatorVel hp f]
  exact (Real.sqrt_mul_self (obsVar_nonneg (fun i => (hp i).le) f)).symm

theorem speedLimitEfficiency_le_one {K : ℕ} {p pDot : Fin K → ℝ}
    (hp : ∀ i, 0 < p i) (hpDot : ∑ i : Fin K, pDot i = 0) (f : Fin K → ℝ) :
    speedLimitEfficiency p pDot f ≤ 1 := by
  unfold speedLimitEfficiency
  set D := obsVar p f * fisherInfoRate p pDot
  have hD_nn : 0 ≤ D :=
    mul_nonneg (obsVar_nonneg (fun i => (hp i).le) f)
      (fisherInfoRate_nonneg (fun i => (hp i).le) pDot)
  by_cases hD : D = 0
  · rw [hD, div_zero]
    norm_num
  · have hD_pos : 0 < D := lt_of_le_of_ne hD_nn (Ne.symm hD)
    rw [div_le_one hD_pos]
    have hlim := universal_evolutionary_speed_limit hp hpDot f
    rwa [sq_abs] at hlim

theorem speedLimitEfficiency_replicator_eq_one {K : ℕ} {p : Fin K → ℝ} (hp : ∀ i, 0 < p i)
    (hp1 : ∑ i : Fin K, p i = 1) {f : Fin K → ℝ} (hvar : 0 < obsVar p f) :
    speedLimitEfficiency p (replicatorVel p f) f = 1 := by
  unfold speedLimitEfficiency
  rw [mean_deriv_replicatorVel hp1 f, fisherInfoRate_replicatorVel hp f, sq]
  exact div_self (mul_ne_zero hvar.ne' hvar.ne')

theorem forecastFreq_attains_speed_limit {K : ℕ} {x : Fin K → ℝ}
    (hp : ∀ k, 0 < x k) (hx1 : ∑ k, x k = 1) (f : Fin K → ℝ) (t : ℝ) :
    deriv (fun s => obsMean (Rhone.Statistics.EvolutionaryForecasting.forecastFreq x f s) f) t =
      Real.sqrt (obsVar (Rhone.Statistics.EvolutionaryForecasting.forecastFreq x f t) f *
        fisherInfoRate (Rhone.Statistics.EvolutionaryForecasting.forecastFreq x f t)
          (replicatorVel (Rhone.Statistics.EvolutionaryForecasting.forecastFreq x f t) f)) := by
  have hx0 : ∀ k, 0 ≤ x k := fun k => (hp k).le
  have hp_t : ∀ k, 0 < Rhone.Statistics.EvolutionaryForecasting.forecastFreq x f t k :=
    fun k => Rhone.Statistics.EvolutionaryForecasting.forecastFreq_pos hx0 hx1 f t (hp k)
  have hp1_t : ∑ k : Fin K, Rhone.Statistics.EvolutionaryForecasting.forecastFreq x f t k = 1 :=
    Rhone.Statistics.EvolutionaryForecasting.sum_forecastFreq_eq_one hx0 hx1 f t
  have hderiv :
      ∀ k : Fin K,
        HasDerivAt (fun s => Rhone.Statistics.EvolutionaryForecasting.forecastFreq x f s k)
          (replicatorVel (Rhone.Statistics.EvolutionaryForecasting.forecastFreq x f t) f k) t :=
    fun k => Rhone.Statistics.EvolutionaryForecasting.hasDerivAt_forecastFreq hx0 hx1 f t k
  rw [(hasDerivAt_obsMean hderiv f).deriv]
  exact (replicator_attains_speed_limit hp_t hp1_t f).2

theorem witness_statmech_speed_limit_rat :
    let p : Fin 3 → ℚ := ![1 / 2, 1 / 4, 1 / 4]
    let f : Fin 3 → ℚ := ![2, 1, 0]
    let v : Fin 3 → ℚ := ![1 / 8, -(1 / 8), 0]
    obsVarRat p f = 11 / 16 ∧
      fisherInfoRateRat p (replicatorVelRat p f) = 11 / 16 ∧
      (∑ i : Fin 3, f i * replicatorVelRat p f i) ^ 2 =
        obsVarRat p f * fisherInfoRateRat p (replicatorVelRat p f) ∧
      (∑ i : Fin 3, f i * v i) ^ 2 < obsVarRat p f * fisherInfoRateRat p v ∧
      (∑ i : Fin 3, f i * v i) ^ 2 / (obsVarRat p f * fisherInfoRateRat p v) = 8 / 33 ∧
      (8 / 33 : ℚ) < 1 ∧
      moranFixProbRat 3 1 2 = 4 / 7 ∧
      moranFixProbRat 3 2 1 = 1 / 7 ∧
      (1 / 5 : ℚ) * moranFixProbRat 3 1 2 = (4 / 5 : ℚ) * moranFixProbRat 3 2 1 := by
  decide +kernel

end ItoDechantSpeedLimit

end Rhone.Statistics.EvolutionaryStatMech
