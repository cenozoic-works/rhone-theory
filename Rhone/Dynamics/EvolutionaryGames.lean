/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Order.MonotoneConvergence
public import Rhone.Dynamics.Replicator

/-!
# Evolutionary game theory, Nowak's 1/3-law, sex ratios, Lande runaway, and meiotic drive

Source: nowak2004_one_third; hamilton1967_sex_ratio; lande1981_sexual_selection. -/

@[expose] public section

namespace Rhone.Dynamics.EvolutionaryGames

section GamesAndNowak

open Finset Filter Topology

structure Game2 where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

def Game2.payoffMatrix (G : Game2) : Fin 2 → Fin 2 → ℝ :=
  fun i j => if i = 0 then (if j = 0 then G.a else G.b) else (if j = 0 then G.c else G.d)

def simplex2 (x : ℝ) : Fin 2 → ℝ := fun i => if i = 0 then x else 1 - x

def fitA (G : Game2) (x : ℝ) : ℝ := G.a * x + G.b * (1 - x)

def fitB (G : Game2) (x : ℝ) : ℝ := G.c * x + G.d * (1 - x)

def meanFit (G : Game2) (x : ℝ) : ℝ := x * fitA G x + (1 - x) * fitB G x

def payoffDiff (G : Game2) (x : ℝ) : ℝ := fitA G x - fitB G x

def replicatorRHS (G : Game2) (x : ℝ) : ℝ := x * (1 - x) * payoffDiff G x

noncomputable def interiorNash (G : Game2) : ℝ :=
  (G.b - G.d) / ((G.b - G.d) + (G.c - G.a))

def IsESS2 (G : Game2) (p : ℝ) : Prop :=
  Rhone.Dynamics.IsESS G.payoffMatrix (simplex2 p)

theorem simplex2_iff (x : ℝ) : Rhone.Dynamics.simplex (simplex2 x) ↔ 0 ≤ x ∧ x ≤ 1 := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  unfold Rhone.Dynamics.simplex simplex2
  constructor
  · rintro ⟨hnonneg, _⟩
    have h0 := hnonneg 0
    have h1 := hnonneg 1
    simp only [↓reduceIte, h10] at h0 h1
    exact ⟨h0, by linarith⟩
  · rintro ⟨h0, h1⟩
    refine ⟨?_, ?_⟩
    · intro i
      fin_cases i
      · simp [h0]
      · simp only [Fin.mk_one, h10, ↓reduceIte]
        linarith
    · rw [Fin.sum_univ_two]
      simp [h10]

private theorem simplex_eq_simplex2 {q : Fin 2 → ℝ} (hq : Rhone.Dynamics.simplex q) :
    q = simplex2 (q 0) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  funext i
  fin_cases i
  · simp [simplex2]
  · have hsum := hq.2
    rw [Fin.sum_univ_two] at hsum
    simp only [Fin.mk_one, simplex2, h10, ↓reduceIte]
    linarith

private theorem simplex2_inj {x y : ℝ} (h : simplex2 x = simplex2 y) : x = y := by
  simpa [simplex2] using congrFun h 0

theorem replicator_bridge (G : Game2) (x : ℝ) :
    Rhone.Dynamics.replicator G.payoffMatrix (simplex2 x) 0 = replicatorRHS G x := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  unfold Rhone.Dynamics.replicator Rhone.Dynamics.payoff Rhone.Dynamics.marginalFit
  unfold Game2.payoffMatrix simplex2 replicatorRHS payoffDiff fitA fitB
  simp only [Fin.sum_univ_two, ↓reduceIte, h10]
  ring

theorem payoff_simplex2_sub (G : Game2) (q p : ℝ) :
    Rhone.Dynamics.payoff G.payoffMatrix (simplex2 q) (simplex2 p) -
      Rhone.Dynamics.payoff G.payoffMatrix (simplex2 p) (simplex2 p) =
      (q - p) * payoffDiff G p := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  unfold Rhone.Dynamics.payoff Rhone.Dynamics.marginalFit Game2.payoffMatrix simplex2
  unfold payoffDiff fitA fitB
  simp only [Fin.sum_univ_two, ↓reduceIte, h10]
  ring

private theorem isESS2_iff_scalar (G : Game2) (p : ℝ) :
    IsESS2 G p ↔ (0 ≤ p ∧ p ≤ 1) ∧
      ∀ q, 0 ≤ q → q ≤ 1 → q ≠ p →
        (q - p) * payoffDiff G p < 0 ∨
          ((q - p) * payoffDiff G p = 0 ∧ (q - p) * payoffDiff G q < 0) := by
  unfold IsESS2
  rw [Rhone.Dynamics.ess_iff_invasion_criterion_general, simplex2_iff]
  apply and_congr_right
  intro _
  constructor
  · intro h q hq0 hq1 hqp
    have hsq : Rhone.Dynamics.simplex (simplex2 q) := (simplex2_iff q).mpr ⟨hq0, hq1⟩
    have hne : simplex2 q ≠ simplex2 p := fun heq => hqp (simplex2_inj heq)
    have hinv := h (simplex2 q) hsq hne
    have h1 := payoff_simplex2_sub G q p
    have h2 := payoff_simplex2_sub G p q
    rcases hinv with hlt | ⟨heq, hlt⟩
    · left
      linarith
    · right
      exact ⟨by linarith, by linarith⟩
  · intro h q hsq hne
    have hqeq := simplex_eq_simplex2 hsq
    rw [hqeq] at hsq hne ⊢
    have hq01 := (simplex2_iff (q 0)).mp hsq
    have hqp : q 0 ≠ p := fun heq => hne (by rw [heq])
    have hinv := h (q 0) hq01.1 hq01.2 hqp
    have h1 := payoff_simplex2_sub G (q 0) p
    have h2 := payoff_simplex2_sub G p (q 0)
    rcases hinv with hlt | ⟨heq, hlt⟩
    · left
      linarith
    · right
      exact ⟨by linarith, by linarith⟩

private theorem payoffDiff_one (G : Game2) : payoffDiff G 1 = G.a - G.c := by
  unfold payoffDiff fitA fitB
  ring

private theorem payoffDiff_zero (G : Game2) : payoffDiff G 0 = G.b - G.d := by
  unfold payoffDiff fitA fitB
  ring

theorem isESS2_iff_one (G : Game2) :
    IsESS2 G 1 ↔ G.c < G.a ∨ (G.a = G.c ∧ G.d < G.b) := by
  rw [isESS2_iff_scalar]
  constructor
  · rintro ⟨_, h⟩
    have h0 := h 0 (by norm_num) (by norm_num) (by norm_num)
    rw [payoffDiff_one, payoffDiff_zero] at h0
    rcases h0 with hlt | ⟨heq, hlt⟩
    · left
      linarith
    · right
      exact ⟨by linarith, by linarith⟩
  · intro h
    refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
    intro q hq0 hq1 hqne
    have hqlt : q < 1 := lt_of_le_of_ne hq1 hqne
    rcases h with hca | ⟨hac, hdb⟩
    · left
      rw [payoffDiff_one]
      nlinarith
    · right
      rw [payoffDiff_one]
      refine ⟨by rw [hac]; ring, ?_⟩
      have hdq : payoffDiff G q = (G.b - G.d) * (1 - q) := by
        unfold payoffDiff fitA fitB
        rw [hac]
        ring
      have hsq : 0 < (1 - q) ^ 2 := sq_pos_of_pos (by linarith)
      rw [hdq]
      nlinarith

theorem isESS2_iff_zero (G : Game2) :
    IsESS2 G 0 ↔ G.b < G.d ∨ (G.d = G.b ∧ G.a < G.c) := by
  rw [isESS2_iff_scalar]
  constructor
  · rintro ⟨_, h⟩
    have h1 := h 1 (by norm_num) (by norm_num) (by norm_num)
    rw [payoffDiff_zero, payoffDiff_one] at h1
    rcases h1 with hlt | ⟨heq, hlt⟩
    · left
      linarith
    · right
      exact ⟨by linarith, by linarith⟩
  · intro h
    refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
    intro q hq0 hq1 hqne
    have hqpos : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hqne)
    rcases h with hbd | ⟨hdb, hac⟩
    · left
      rw [payoffDiff_zero]
      nlinarith
    · right
      rw [payoffDiff_zero]
      refine ⟨by rw [hdb]; ring, ?_⟩
      have hdq : payoffDiff G q = (G.a - G.c) * q := by
        unfold payoffDiff fitA fitB
        rw [hdb]
        ring
      have hsq : 0 < q ^ 2 := sq_pos_of_pos hqpos
      rw [hdq]
      nlinarith

theorem payoffDiff_eq_linear (G : Game2) (hdenom : (G.b - G.d) + (G.c - G.a) ≠ 0) (x : ℝ) :
    payoffDiff G x = ((G.b - G.d) + (G.c - G.a)) * (interiorNash G - x) := by
  unfold payoffDiff fitA fitB interiorNash
  field_simp [hdenom]
  ring

theorem isESS2_iff_interior (G : Game2) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    IsESS2 G p ↔ G.d < G.b ∧ G.a < G.c ∧ p = interiorNash G := by
  rw [isESS2_iff_scalar]
  constructor
  · rintro ⟨_, h⟩
    have h0 := h 0 (by norm_num) (by norm_num) (ne_of_lt hp0)
    have h1 := h 1 (by norm_num) (by norm_num) (ne_of_gt hp1)
    have hdp0 : 0 ≤ payoffDiff G p := by
      rcases h0 with hlt | ⟨heq, _⟩ <;> nlinarith
    have hdp1 : payoffDiff G p ≤ 0 := by
      rcases h1 with hlt | ⟨heq, _⟩ <;> nlinarith
    have hdp : payoffDiff G p = 0 := le_antisymm hdp1 hdp0
    have hbd : G.d < G.b := by
      rcases h0 with hlt | ⟨_, hlt⟩
      · rw [hdp] at hlt
        linarith
      · rw [payoffDiff_zero] at hlt
        nlinarith
    have hac : G.a < G.c := by
      rcases h1 with hlt | ⟨_, hlt⟩
      · rw [hdp] at hlt
        linarith
      · rw [payoffDiff_one] at hlt
        nlinarith
    have hdenom : (G.b - G.d) + (G.c - G.a) ≠ 0 := by linarith
    have hlin := payoffDiff_eq_linear G hdenom p
    rw [hdp] at hlin
    have hpeq : p = interiorNash G := by
      have := mul_eq_zero.mp hlin.symm
      rcases this with hz | hz
      · exact absurd hz hdenom
      · linarith
    exact ⟨hbd, hac, hpeq⟩
  · rintro ⟨hbd, hac, hpeq⟩
    refine ⟨⟨hp0.le, hp1.le⟩, ?_⟩
    intro q _ _ hqp
    have hdenom : 0 < (G.b - G.d) + (G.c - G.a) := by linarith
    have hdp : payoffDiff G p = 0 := by
      rw [payoffDiff_eq_linear G hdenom.ne', hpeq]
      ring
    right
    refine ⟨by rw [hdp, mul_zero], ?_⟩
    rw [payoffDiff_eq_linear G hdenom.ne', ← hpeq]
    have hsq : 0 < (q - p) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hqp)
    nlinarith

theorem interiorNash_mem_Ioo_coexistence (G : Game2) (hbd : G.d < G.b) (hca : G.a < G.c) :
    0 < interiorNash G ∧ interiorNash G < 1 := by
  unfold interiorNash
  have hnum : 0 < G.b - G.d := by linarith
  have hden : 0 < (G.b - G.d) + (G.c - G.a) := by linarith
  exact ⟨div_pos hnum hden, (div_lt_one hden).mpr (by linarith)⟩

theorem interiorNash_mem_Ioo_coordination (G : Game2) (hac : G.c < G.a) (hdb : G.b < G.d) :
    0 < interiorNash G ∧ interiorNash G < 1 := by
  unfold interiorNash
  have hnum : G.b - G.d < 0 := by linarith
  have hden : (G.b - G.d) + (G.c - G.a) < 0 := by linarith
  refine ⟨div_pos_of_neg_of_neg hnum hden, ?_⟩
  rw [div_lt_one_of_neg hden]
  linarith

theorem replicatorRHS_interiorNash (G : Game2) (hdenom : (G.b - G.d) + (G.c - G.a) ≠ 0) :
    replicatorRHS G (interiorNash G) = 0 := by
  unfold replicatorRHS
  rw [payoffDiff_eq_linear G hdenom]
  ring

theorem coordination_interiorNash_not_ess (G : Game2) (hac : G.c < G.a) (hdb : G.b < G.d) :
    ¬ IsESS2 G (interiorNash G) := by
  have h := interiorNash_mem_Ioo_coordination G hac hdb
  rw [isESS2_iff_interior G h.1 h.2]
  intro ⟨hbd, _, _⟩
  linarith

noncomputable def klLyapunov (p x : ℝ) : ℝ :=
  -(p * Real.log (x / p) + (1 - p) * Real.log ((1 - x) / (1 - p)))

theorem klLyapunov_nonneg {p x : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hx0 : 0 < x) (hx1 : x < 1) : 0 ≤ klLyapunov p x := by
  unfold klLyapunov
  have h1 : Real.log (x / p) ≤ x / p - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hx0 hp0)
  have h2 : Real.log ((1 - x) / (1 - p)) ≤ (1 - x) / (1 - p) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))
  have hm1 : p * Real.log (x / p) ≤ p * (x / p - 1) :=
    mul_le_mul_of_nonneg_left h1 hp0.le
  have hm2 : (1 - p) * Real.log ((1 - x) / (1 - p)) ≤
      (1 - p) * ((1 - x) / (1 - p) - 1) :=
    mul_le_mul_of_nonneg_left h2 (by linarith)
  have he1 : p * (x / p - 1) = x - p := by
    field_simp [hp0.ne']
  have he2 : (1 - p) * ((1 - x) / (1 - p) - 1) = p - x := by
    have h1p : 1 - p ≠ 0 := by linarith
    field_simp [h1p]
    ring
  linarith

theorem klLyapunov_eq_zero_iff {p x : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hx0 : 0 < x) (hx1 : x < 1) : klLyapunov p x = 0 ↔ x = p := by
  constructor
  · intro hzero
    by_contra hne
    have hdivne : x / p ≠ 1 := by
      intro h1
      apply hne
      have := (div_eq_one_iff_eq hp0.ne').mp h1
      exact this
    have h1 : Real.log (x / p) < x / p - 1 :=
      Real.log_lt_sub_one_of_pos (div_pos hx0 hp0) hdivne
    have h2 : Real.log ((1 - x) / (1 - p)) ≤ (1 - x) / (1 - p) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))
    have hm1 : p * Real.log (x / p) < p * (x / p - 1) :=
      mul_lt_mul_of_pos_left h1 hp0
    have hm2 : (1 - p) * Real.log ((1 - x) / (1 - p)) ≤
        (1 - p) * ((1 - x) / (1 - p) - 1) :=
      mul_le_mul_of_nonneg_left h2 (by linarith)
    have he1 : p * (x / p - 1) = x - p := by
      field_simp [hp0.ne']
    have he2 : (1 - p) * ((1 - x) / (1 - p) - 1) = p - x := by
      have h1p : 1 - p ≠ 0 := by linarith
      field_simp [h1p]
      ring
    unfold klLyapunov at hzero
    linarith
  · intro hxp
    subst hxp
    have h1p : 1 - x ≠ 0 := by linarith
    unfold klLyapunov
    rw [div_self hx0.ne', div_self h1p, Real.log_one]
    ring

theorem ess_strict_lyapunov_decay (G : Game2) (hbd : G.d < G.b) (hca : G.a < G.c)
    (x : ℝ → ℝ) (t : ℝ) (hx : HasDerivAt x (replicatorRHS G (x t)) t)
    (hx0 : 0 < x t) (hx1 : x t < 1) :
    HasDerivAt (fun u => klLyapunov (interiorNash G) (x u))
      (-((G.b - G.d) + (G.c - G.a)) * (interiorNash G - x t) ^ 2) t ∧
    (x t ≠ interiorNash G →
      -((G.b - G.d) + (G.c - G.a)) * (interiorNash G - x t) ^ 2 < 0) := by
  set p := interiorNash G
  have hp : 0 < p ∧ p < 1 := interiorNash_mem_Ioo_coexistence G hbd hca
  have hden : 0 < (G.b - G.d) + (G.c - G.a) := by linarith
  have h1x : 1 - x t ≠ 0 := by linarith
  have h1p : 1 - p ≠ 0 := by linarith
  have hd1 : HasDerivAt (fun u => x u / p) (replicatorRHS G (x t) / p) t :=
    hx.div_const p
  have hdlog1 : HasDerivAt (fun u => Real.log (x u / p))
      ((replicatorRHS G (x t) / p) / (x t / p)) t :=
    hd1.log (div_pos hx0 hp.1).ne'
  have hdterm1 : HasDerivAt (fun u => p * Real.log (x u / p))
      (p * ((replicatorRHS G (x t) / p) / (x t / p))) t :=
    hdlog1.const_mul p
  have hd1mx : HasDerivAt (fun u => 1 - x u) (-replicatorRHS G (x t)) t :=
    hx.const_sub 1
  have hd2 : HasDerivAt (fun u => (1 - x u) / (1 - p))
      ((-replicatorRHS G (x t)) / (1 - p)) t :=
    hd1mx.div_const (1 - p)
  have hdlog2 : HasDerivAt (fun u => Real.log ((1 - x u) / (1 - p)))
      (((-replicatorRHS G (x t)) / (1 - p)) / ((1 - x t) / (1 - p))) t :=
    hd2.log (div_pos (by linarith) (by linarith)).ne'
  have hdterm2 : HasDerivAt (fun u => (1 - p) * Real.log ((1 - x u) / (1 - p)))
      ((1 - p) * (((-replicatorRHS G (x t)) / (1 - p)) / ((1 - x t) / (1 - p)))) t :=
    hdlog2.const_mul (1 - p)
  have hdall : HasDerivAt (fun u => klLyapunov p (x u))
      (-(p * ((replicatorRHS G (x t) / p) / (x t / p)) +
        (1 - p) * (((-replicatorRHS G (x t)) / (1 - p)) / ((1 - x t) / (1 - p))))) t :=
    (hdterm1.add hdterm2).neg
  have hval : -(p * ((replicatorRHS G (x t) / p) / (x t / p)) +
      (1 - p) * (((-replicatorRHS G (x t)) / (1 - p)) / ((1 - x t) / (1 - p)))) =
      -((G.b - G.d) + (G.c - G.a)) * (p - x t) ^ 2 := by
    unfold replicatorRHS
    rw [payoffDiff_eq_linear G hden.ne']
    have hp0 : p ≠ 0 := hp.1.ne'
    have hx0' : x t ≠ 0 := hx0.ne'
    field_simp [hp0, h1p, hx0', h1x]
    ring
  refine ⟨?_, ?_⟩
  · simpa only [hval] using hdall
  · intro hne
    have hsq : 0 < (p - x t) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hne))
    nlinarith

theorem ess_quadratic_lyapunov_decay (G : Game2) (hbd : G.d < G.b) (hca : G.a < G.c)
    (x : ℝ → ℝ) (t : ℝ) (hx : HasDerivAt x (replicatorRHS G (x t)) t) :
    HasDerivAt (fun u => (x u - interiorNash G) ^ 2)
      (-2 * ((G.b - G.d) + (G.c - G.a)) * x t * (1 - x t) *
        (x t - interiorNash G) ^ 2) t := by
  have hden : (G.b - G.d) + (G.c - G.a) ≠ 0 := by linarith
  have hd : HasDerivAt (fun u => (x u - interiorNash G) ^ 2)
      (2 * (x t - interiorNash G) ^ (2 - 1) * replicatorRHS G (x t)) t :=
    (hx.sub_const (interiorNash G)).pow 2
  have hval : 2 * (x t - interiorNash G) ^ (2 - 1) * replicatorRHS G (x t) =
      -2 * ((G.b - G.d) + (G.c - G.a)) * x t * (1 - x t) *
        (x t - interiorNash G) ^ 2 := by
    unfold replicatorRHS
    rw [payoffDiff_eq_linear G hden]
    ring
  simpa only [hval] using hd

theorem ess_implies_interior_or_boundary_stable (G : Game2) (p : ℝ) (hp : IsESS2 G p) :
    ∃ δ > 0, ∀ x, 0 < x → x < 1 → |x - p| < δ → x ≠ p →
      (x - p) * replicatorRHS G x < 0 := by
  have hp01 : 0 ≤ p ∧ p ≤ 1 := (simplex2_iff p).mp hp.1
  rcases eq_or_lt_of_le hp01.1 with h0 | hp0
  · subst h0
    have hzero := (isESS2_iff_zero G).mp hp
    rcases hzero with hbd | ⟨hdb, hac⟩
    · refine ⟨(G.d - G.b) / (|(G.a - G.c) - (G.b - G.d)| + 1), by positivity, ?_⟩
      intro x hx0 hx1 hxd _
      have hxb : x < (G.d - G.b) / (|(G.a - G.c) - (G.b - G.d)| + 1) := by
        simpa [sub_zero, abs_of_pos hx0] using hxd
      have hmul : x * (|(G.a - G.c) - (G.b - G.d)| + 1) < G.d - G.b :=
        (lt_div_iff₀ (by positivity)).mp hxb
      have habs : (G.a - G.c) - (G.b - G.d) ≤ |(G.a - G.c) - (G.b - G.d)| := le_abs_self _
      have hdiff : payoffDiff G x =
          (G.b - G.d) + ((G.a - G.c) - (G.b - G.d)) * x := by
        unfold payoffDiff fitA fitB
        ring
      have hneg : payoffDiff G x < 0 := by
        rw [hdiff]
        nlinarith
      have hfac : 0 < x * (x * (1 - x)) := mul_pos hx0 (mul_pos hx0 (by linarith))
      unfold replicatorRHS
      nlinarith
    · refine ⟨1, by norm_num, ?_⟩
      intro x hx0 hx1 _ _
      have hdiff : payoffDiff G x = (G.a - G.c) * x := by
        unfold payoffDiff fitA fitB
        rw [hdb]
        ring
      have hneg : payoffDiff G x < 0 := by
        rw [hdiff]
        nlinarith
      have hfac : 0 < x * (x * (1 - x)) := mul_pos hx0 (mul_pos hx0 (by linarith))
      unfold replicatorRHS
      nlinarith
  · rcases eq_or_lt_of_le hp01.2 with h1 | hp1
    · subst h1
      have hone := (isESS2_iff_one G).mp hp
      rcases hone with hca | ⟨hac, hdb⟩
      · refine ⟨(G.a - G.c) / (|(G.b - G.d) - (G.a - G.c)| + 1), by positivity, ?_⟩
        intro x hx0 hx1 hxd _
        have h1x : 1 - x < (G.a - G.c) / (|(G.b - G.d) - (G.a - G.c)| + 1) := by
          have hab : |x - 1| = 1 - x := by
            rw [abs_of_neg (by linarith)]
            ring
          linarith
        have hmul : (1 - x) * (|(G.b - G.d) - (G.a - G.c)| + 1) < G.a - G.c :=
          (lt_div_iff₀ (by positivity)).mp h1x
        have habs : -|(G.b - G.d) - (G.a - G.c)| ≤ (G.b - G.d) - (G.a - G.c) := neg_abs_le _
        have hdiff : payoffDiff G x =
            (G.a - G.c) + ((G.b - G.d) - (G.a - G.c)) * (1 - x) := by
          unfold payoffDiff fitA fitB
          ring
        have hpos : 0 < payoffDiff G x := by
          rw [hdiff]
          nlinarith
        have hfac : 0 < (1 - x) * (x * (1 - x)) :=
          mul_pos (by linarith) (mul_pos hx0 (by linarith))
        unfold replicatorRHS
        nlinarith
      · refine ⟨1, by norm_num, ?_⟩
        intro x hx0 hx1 _ _
        have hdiff : payoffDiff G x = (G.b - G.d) * (1 - x) := by
          unfold payoffDiff fitA fitB
          rw [hac]
          ring
        have hpos : 0 < payoffDiff G x := by
          rw [hdiff]
          nlinarith
        have hfac : 0 < (1 - x) * (x * (1 - x)) :=
          mul_pos (by linarith) (mul_pos hx0 (by linarith))
        unfold replicatorRHS
        nlinarith
    · rcases (isESS2_iff_interior G hp0 hp1).mp hp with ⟨hbd, hac, hpeq⟩
      refine ⟨1, by norm_num, ?_⟩
      intro x hx0 hx1 _ hne
      have hden : 0 < (G.b - G.d) + (G.c - G.a) := by linarith
      have hsq : 0 < (x - p) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
      have hprod : 0 < ((G.b - G.d) + (G.c - G.a)) * x * (1 - x) :=
        mul_pos (mul_pos hden hx0) (by linarith)
      have hfac : (x - p) * replicatorRHS G x =
          -((G.b - G.d) + (G.c - G.a)) * x * (1 - x) * (x - p) ^ 2 := by
        unfold replicatorRHS
        rw [payoffDiff_eq_linear G hden.ne', ← hpeq]
        ring
      rw [hfac]
      nlinarith

theorem ess_invasion_barrier_sq_decay (G : Game2) (p : ℝ) (hp : IsESS2 G p) :
    ∃ δ > 0, ∀ (x : ℝ → ℝ) (t : ℝ),
      HasDerivAt x (replicatorRHS G (x t)) t →
      0 < x t → x t < 1 → |x t - p| < δ → x t ≠ p →
      HasDerivAt (fun u => (x u - p) ^ 2) (2 * (x t - p) * replicatorRHS G (x t)) t ∧
        2 * (x t - p) * replicatorRHS G (x t) < 0 := by
  rcases ess_implies_interior_or_boundary_stable G p hp with ⟨δ, hδ, hstab⟩
  refine ⟨δ, hδ, ?_⟩
  intro x t hx hx0 hx1 hxd hne
  have hneg := hstab (x t) hx0 hx1 hxd hne
  have hd : HasDerivAt (fun u => (x u - p) ^ 2)
      (2 * (x t - p) ^ (2 - 1) * replicatorRHS G (x t)) t :=
    (hx.sub_const p).pow 2
  refine ⟨?_, by linarith⟩
  simpa [pow_one] using hd

noncomputable def moranPayoffA (G : Game2) (N j : ℕ) : ℝ :=
  (G.a * ((j : ℝ) - 1) + G.b * ((N : ℝ) - (j : ℝ))) / ((N : ℝ) - 1)

noncomputable def moranPayoffB (G : Game2) (N j : ℕ) : ℝ :=
  (G.c * (j : ℝ) + G.d * ((N : ℝ) - 1 - (j : ℝ))) / ((N : ℝ) - 1)

noncomputable def moranFitA (G : Game2) (N : ℕ) (w : ℝ) (j : ℕ) : ℝ :=
  1 - w + w * moranPayoffA G N j

noncomputable def moranFitB (G : Game2) (N : ℕ) (w : ℝ) (j : ℕ) : ℝ :=
  1 - w + w * moranPayoffB G N j

noncomputable def moranGamma (G : Game2) (N : ℕ) (w : ℝ) (j : ℕ) : ℝ :=
  moranFitB G N w j / moranFitA G N w j

noncomputable def moranTotalFit (G : Game2) (N : ℕ) (w : ℝ) (j : ℕ) : ℝ :=
  (j : ℝ) * moranFitA G N w j + ((N : ℝ) - (j : ℝ)) * moranFitB G N w j

noncomputable def moranTransitionUp (G : Game2) (N : ℕ) (w : ℝ) (j : ℕ) : ℝ :=
  ((j : ℝ) * moranFitA G N w j / moranTotalFit G N w j) * (((N : ℝ) - (j : ℝ)) / (N : ℝ))

noncomputable def moranTransitionDown (G : Game2) (N : ℕ) (w : ℝ) (j : ℕ) : ℝ :=
  (((N : ℝ) - (j : ℝ)) * moranFitB G N w j / moranTotalFit G N w j) * ((j : ℝ) / (N : ℝ))

theorem moranTransitionDown_div_up (G : Game2) (N j : ℕ) (w : ℝ)
    (hj1 : 1 ≤ j) (hjN : j < N) (hfA : moranFitA G N w j ≠ 0)
    (htot : moranTotalFit G N w j ≠ 0) :
    moranTransitionDown G N w j / moranTransitionUp G N w j = moranGamma G N w j := by
  unfold moranTransitionDown moranTransitionUp moranGamma
  have hjpos : (0 : ℝ) < j := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hj1)
  have hNpos : (0 : ℝ) < N := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_trans hj1 hjN.le))
  have hNj : (N : ℝ) - (j : ℝ) ≠ 0 := by
    have : (j : ℝ) < (N : ℝ) := by exact_mod_cast hjN
    linarith
  field_simp [hjpos.ne', hNpos.ne', hNj, hfA, htot]

noncomputable def moranGammaProd (G : Game2) (N : ℕ) (w : ℝ) (k : ℕ) : ℝ :=
  ∏ j ∈ Finset.Icc 1 k, moranGamma G N w j

noncomputable def moranFixDenom (G : Game2) (N : ℕ) (w : ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, moranGammaProd G N w k

noncomputable def moranFixProbAt (G : Game2) (N : ℕ) (w : ℝ) (i : ℕ) : ℝ :=
  (∑ k ∈ Finset.range i, moranGammaProd G N w k) / moranFixDenom G N w

noncomputable def moranGameFixProb (G : Game2) (N : ℕ) (w : ℝ) : ℝ :=
  moranFixProbAt G N w 1

private theorem moranGammaProd_zero (G : Game2) (N : ℕ) (w : ℝ) :
    moranGammaProd G N w 0 = 1 := by
  simp [moranGammaProd]

private theorem moranGammaProd_succ (G : Game2) (N : ℕ) (w : ℝ) (k : ℕ) :
    moranGammaProd G N w (k + 1) = moranGammaProd G N w k * moranGamma G N w (k + 1) := by
  unfold moranGammaProd
  have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc, Finset.prod_insert (by simp), mul_comm]

theorem moranFixProbAt_zero (G : Game2) (N : ℕ) (w : ℝ) :
    moranFixProbAt G N w 0 = 0 := by
  simp [moranFixProbAt]

theorem moranFixProbAt_self (G : Game2) (N : ℕ) (w : ℝ)
    (hden : moranFixDenom G N w ≠ 0) :
    moranFixProbAt G N w N = 1 := by
  unfold moranFixProbAt
  exact div_self hden

theorem moranGameFixProb_eq_inv (G : Game2) (N : ℕ) (w : ℝ) :
    moranGameFixProb G N w = 1 / moranFixDenom G N w := by
  unfold moranGameFixProb moranFixProbAt
  simp [moranGammaProd_zero]

private theorem moranGamma_zero (G : Game2) (N j : ℕ) :
    moranGamma G N 0 j = 1 := by
  simp [moranGamma, moranFitA, moranFitB]

private theorem moranGammaProd_w_zero (G : Game2) (N k : ℕ) :
    moranGammaProd G N 0 k = 1 := by
  unfold moranGammaProd
  simp [moranGamma_zero]

private theorem moranFixDenom_w_zero (G : Game2) (N : ℕ) :
    moranFixDenom G N 0 = (N : ℝ) := by
  unfold moranFixDenom
  simp [moranGammaProd_w_zero]

theorem moranGameFixProb_zero (G : Game2) (N : ℕ) :
    moranGameFixProb G N 0 = 1 / (N : ℝ) := by
  rw [moranGameFixProb_eq_inv, moranFixDenom_w_zero]

private theorem moranTotalFit_pos (G : Game2) (N j : ℕ) (w : ℝ)
    (hj1 : 1 ≤ j) (hjN : j < N) (hfA : 0 < moranFitA G N w j)
    (hfB : 0 < moranFitB G N w j) :
    0 < moranTotalFit G N w j := by
  unfold moranTotalFit
  have hjpos : (0 : ℝ) < j := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hj1)
  have hNj : (0 : ℝ) < (N : ℝ) - (j : ℝ) := by
    have : (j : ℝ) < (N : ℝ) := by exact_mod_cast hjN
    linarith
  nlinarith

private theorem moranTransitionUp_pos (G : Game2) (N j : ℕ) (w : ℝ)
    (hj1 : 1 ≤ j) (hjN : j < N) (hfA : 0 < moranFitA G N w j)
    (hfB : 0 < moranFitB G N w j) :
    0 < moranTransitionUp G N w j := by
  unfold moranTransitionUp
  have hjpos : (0 : ℝ) < j := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hj1)
  have hNpos : (0 : ℝ) < N := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_trans hj1 hjN.le))
  have hNj : (0 : ℝ) < (N : ℝ) - (j : ℝ) := by
    have : (j : ℝ) < (N : ℝ) := by exact_mod_cast hjN
    linarith
  have htot := moranTotalFit_pos G N j w hj1 hjN hfA hfB
  positivity

theorem moranFixProbAt_harmonic (G : Game2) (N i : ℕ) (w : ℝ)
    (hi1 : 1 ≤ i) (hiN : i < N)
    (hfA : 0 < moranFitA G N w i) (hfB : 0 < moranFitB G N w i) :
    moranTransitionUp G N w i * (moranFixProbAt G N w (i + 1) - moranFixProbAt G N w i) +
      moranTransitionDown G N w i *
        (moranFixProbAt G N w (i - 1) - moranFixProbAt G N w i) = 0 := by
  have htot := moranTotalFit_pos G N i w hi1 hiN hfA hfB
  have hup := moranTransitionUp_pos G N i w hi1 hiN hfA hfB
  have hdiv := moranTransitionDown_div_up G N i w hi1 hiN hfA.ne' htot.ne'
  have hdown : moranTransitionDown G N w i =
      moranTransitionUp G N w i * moranGamma G N w i := by
    rw [← hdiv]
    field_simp [hup.ne']
  have hstep1 : moranFixProbAt G N w (i + 1) - moranFixProbAt G N w i =
      moranGammaProd G N w i / moranFixDenom G N w := by
    unfold moranFixProbAt
    rw [Finset.sum_range_succ, add_div, add_sub_cancel_left]
  have hi_eq : i - 1 + 1 = i := Nat.sub_add_cancel hi1
  have hstep2 : moranFixProbAt G N w (i - 1) - moranFixProbAt G N w i =
      -(moranGammaProd G N w (i - 1) / moranFixDenom G N w) := by
    have hsplit : ∑ k ∈ Finset.range i, moranGammaProd G N w k =
        (∑ k ∈ Finset.range (i - 1), moranGammaProd G N w k) +
          moranGammaProd G N w (i - 1) := by
      have h := Finset.sum_range_succ (moranGammaProd G N w) (i - 1)
      rwa [hi_eq] at h
    unfold moranFixProbAt
    rw [hsplit, add_div]
    ring
  have hprod : moranGammaProd G N w i =
      moranGammaProd G N w (i - 1) * moranGamma G N w i := by
    conv_lhs => rw [← hi_eq]
    rw [moranGammaProd_succ, hi_eq]
  rw [hstep1, hstep2, hdown, hprod]
  ring

theorem moranFixProbAt_unique (G : Game2) (N : ℕ) (w : ℝ) (hN : 1 ≤ N)
    (hfit : ∀ j, 1 ≤ j → j < N → 0 < moranFitA G N w j ∧ 0 < moranFitB G N w j)
    (ρ : ℕ → ℝ) (h0 : ρ 0 = 0) (h1 : ρ N = 1)
    (hharm : ∀ i, 1 ≤ i → i < N →
      moranTransitionUp G N w i * (ρ (i + 1) - ρ i) +
        moranTransitionDown G N w i * (ρ (i - 1) - ρ i) = 0) :
    ∀ i ≤ N, ρ i = moranFixProbAt G N w i := by
  have hdiff : ∀ k < N, ρ (k + 1) - ρ k = moranGammaProd G N w k * ρ 1 := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [moranGammaProd_zero, h0]
      ring
    | succ k ih =>
      intro hkN
      have hk1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
      have hfk := hfit (k + 1) hk1 hkN
      have htot := moranTotalFit_pos G N (k + 1) w hk1 hkN hfk.1 hfk.2
      have hup := moranTransitionUp_pos G N (k + 1) w hk1 hkN hfk.1 hfk.2
      have hdiv := moranTransitionDown_div_up G N (k + 1) w hk1 hkN hfk.1.ne' htot.ne'
      have hdown : moranTransitionDown G N w (k + 1) =
          moranTransitionUp G N w (k + 1) * moranGamma G N w (k + 1) := by
        rw [← hdiv]
        field_simp [hup.ne']
      have hh := hharm (k + 1) hk1 hkN
      simp only [Nat.add_sub_cancel] at hh
      rw [hdown] at hh
      have hfac : moranTransitionUp G N w (k + 1) *
          ((ρ (k + 2) - ρ (k + 1)) - moranGamma G N w (k + 1) * (ρ (k + 1) - ρ k)) = 0 := by
        linarith
      have hstep : ρ (k + 2) - ρ (k + 1) = moranGamma G N w (k + 1) * (ρ (k + 1) - ρ k) := by
        rcases mul_eq_zero.mp hfac with hz | hz
        · exact absurd hz hup.ne'
        · linarith
      rw [hstep, ih (Nat.lt_of_succ_lt hkN), moranGammaProd_succ]
      ring
  have hsum : ∀ i ≤ N, ρ i = (∑ k ∈ Finset.range i, moranGammaProd G N w k) * ρ 1 := by
    intro i
    induction i with
    | zero =>
      intro _
      simp [h0]
    | succ i ih =>
      intro hiN
      rw [Finset.sum_range_succ, add_mul, ← ih (Nat.le_of_succ_le hiN)]
      have hd := hdiff i hiN
      linarith
  have hden_pos : 0 < moranFixDenom G N w := by
    unfold moranFixDenom
    have h0mem : 0 ∈ Finset.range N := Finset.mem_range.mpr (lt_of_lt_of_le Nat.zero_lt_one hN)
    have hnonneg : ∀ k ∈ Finset.range N, 0 ≤ moranGammaProd G N w k := by
      intro k hk
      unfold moranGammaProd
      apply Finset.prod_nonneg
      intro j hj
      rw [Finset.mem_Icc] at hj
      have hjN : j < N := lt_of_le_of_lt hj.2 (Finset.mem_range.mp hk)
      have hfj := hfit j hj.1 hjN
      exact (div_pos hfj.2 hfj.1).le
    have hge := Finset.single_le_sum hnonneg h0mem
    rw [moranGammaProd_zero] at hge
    linarith
  have hrho1 : ρ 1 = 1 / moranFixDenom G N w := by
    have hNsum := hsum N le_rfl
    rw [h1] at hNsum
    change 1 = moranFixDenom G N w * ρ 1 at hNsum
    field_simp [hden_pos.ne']
    linarith
  intro i hiN
  rw [hsum i hiN, hrho1]
  unfold moranFixProbAt
  ring

noncomputable def nowakFirstOrderSlope (G : Game2) (N : ℕ) : ℝ :=
  (G.a * ((N : ℝ) - 2) + G.b * (2 * (N : ℝ) - 1) -
    G.c * ((N : ℝ) + 1) - G.d * (2 * (N : ℝ) - 4)) / (6 * (N : ℝ))

private theorem sum_Icc_one_cast (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, (j : ℝ) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp), ih]
    push_cast
    ring

private theorem sum_Icc_one_sq_cast (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, (j : ℝ) ^ 2 =
      (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp), ih]
    push_cast
    ring

private theorem sum_Icc_one_const (n : ℕ) :
    ∑ _j ∈ Finset.Icc 1 n, (1 : ℝ) = (n : ℝ) := by
  simp

theorem sum_moran_weight_a (N : ℕ) :
    ∑ j ∈ Finset.Icc 1 (N - 1), ((N : ℝ) - j) * ((j : ℝ) - 1) =
      (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) / 6 := by
  cases N with
  | zero => simp
  | succ n =>
    simp only [Nat.add_sub_cancel]
    have hterm : ∀ j : ℕ, (((n + 1 : ℕ) : ℝ) - (j : ℝ)) * ((j : ℝ) - 1) =
        -((j : ℝ) ^ 2) + (((n + 1 : ℕ) : ℝ) + 1) * (j : ℝ) - (((n + 1 : ℕ) : ℝ)) * 1 := by
      intro j
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      ← Finset.mul_sum, sum_Icc_one_sq_cast, sum_Icc_one_cast, sum_Icc_one_const]
    push_cast
    ring

theorem sum_moran_weight_b (N : ℕ) :
    ∑ j ∈ Finset.Icc 1 (N - 1), ((N : ℝ) - j) ^ 2 =
      (N : ℝ) * ((N : ℝ) - 1) * (2 * (N : ℝ) - 1) / 6 := by
  cases N with
  | zero => simp
  | succ n =>
    simp only [Nat.add_sub_cancel]
    have hterm : ∀ j : ℕ, (((n + 1 : ℕ) : ℝ) - (j : ℝ)) ^ 2 =
        (j : ℝ) ^ 2 - (2 * ((n + 1 : ℕ) : ℝ)) * (j : ℝ) + (((n + 1 : ℕ) : ℝ) ^ 2) * 1 := by
      intro j
      ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, sum_Icc_one_sq_cast, sum_Icc_one_cast, sum_Icc_one_const]
    push_cast
    ring

theorem sum_moran_weight_c (N : ℕ) :
    ∑ j ∈ Finset.Icc 1 (N - 1), ((N : ℝ) - j) * (j : ℝ) =
      (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) + 1) / 6 := by
  cases N with
  | zero => simp
  | succ n =>
    simp only [Nat.add_sub_cancel]
    have hterm : ∀ j : ℕ, (((n + 1 : ℕ) : ℝ) - (j : ℝ)) * (j : ℝ) =
        (((n + 1 : ℕ) : ℝ)) * (j : ℝ) - (j : ℝ) ^ 2 := by
      intro j
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_Icc_one_cast, sum_Icc_one_sq_cast]
    push_cast
    ring

theorem sum_moran_weight_d (N : ℕ) :
    ∑ j ∈ Finset.Icc 1 (N - 1), ((N : ℝ) - j) * ((N : ℝ) - 1 - (j : ℝ)) =
      (N : ℝ) * ((N : ℝ) - 1) * (2 * (N : ℝ) - 4) / 6 := by
  cases N with
  | zero => simp
  | succ n =>
    simp only [Nat.add_sub_cancel]
    have hterm : ∀ j : ℕ, (((n + 1 : ℕ) : ℝ) - (j : ℝ)) * (((n + 1 : ℕ) : ℝ) - 1 - (j : ℝ)) =
        (j : ℝ) ^ 2 - (2 * ((n + 1 : ℕ) : ℝ) - 1) * (j : ℝ) +
          (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1)) * 1 := by
      intro j
      ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, sum_Icc_one_sq_cast, sum_Icc_one_cast, sum_Icc_one_const]
    push_cast
    ring

private theorem sum_range_sum_Icc (g : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ Finset.range N, ∑ j ∈ Finset.Icc 1 k, g j =
      ∑ j ∈ Finset.Icc 1 (N - 1), ((N : ℝ) - (j : ℝ)) * g j := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hIcc, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      have hshift : ∑ j ∈ Finset.Icc 1 m, (((m + 1 + 1 : ℕ) : ℝ) - (j : ℝ)) * g j =
          ∑ j ∈ Finset.Icc 1 m, (((m + 1 : ℕ) : ℝ) - (j : ℝ)) * g j +
            ∑ j ∈ Finset.Icc 1 m, g j := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        push_cast
        ring
      rw [hshift]
      push_cast
      ring

theorem hasDerivAt_moranGamma_zero (G : Game2) (N j : ℕ) :
    HasDerivAt (fun w => moranGamma G N w j) (moranPayoffB G N j - moranPayoffA G N j) 0 := by
  have hdA : HasDerivAt (fun w => moranFitA G N w j) (moranPayoffA G N j - 1) 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).const_sub 1).fun_add
      ((hasDerivAt_id (0 : ℝ)).mul_const (moranPayoffA G N j))
    convert h1 using 1
    · rfl
    · ring
  have hdB : HasDerivAt (fun w => moranFitB G N w j) (moranPayoffB G N j - 1) 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).const_sub 1).fun_add
      ((hasDerivAt_id (0 : ℝ)).mul_const (moranPayoffB G N j))
    convert h1 using 1
    · rfl
    · ring
  have hA0 : moranFitA G N 0 j = 1 := by simp [moranFitA]
  have hB0 : moranFitB G N 0 j = 1 := by simp [moranFitB]
  have hd := hdB.fun_div hdA (by rw [hA0]; norm_num)
  convert hd using 1
  · rfl
  · rw [hA0, hB0]
    ring

theorem hasDerivAt_moranGammaProd_zero (G : Game2) (N k : ℕ) :
    HasDerivAt (fun w => moranGammaProd G N w k)
      (∑ j ∈ Finset.Icc 1 k, (moranPayoffB G N j - moranPayoffA G N j)) 0 := by
  induction k with
  | zero =>
    simpa [moranGammaProd_zero] using hasDerivAt_const (0 : ℝ) (1 : ℝ)
  | succ k ih =>
    have hmul := ih.mul (hasDerivAt_moranGamma_zero G N (k + 1))
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    convert hmul using 1
    · ext w
      exact moranGammaProd_succ G N w k
    · rw [moranGamma_zero, moranGammaProd_w_zero, hIcc, Finset.sum_insert (by simp)]
      ring

theorem hasDerivAt_moranGameFixProb_zero (G : Game2) (N : ℕ) (hN : 2 ≤ N) :
    HasDerivAt (moranGameFixProb G N) (nowakFirstOrderSlope G N) 0 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hN)
  have hNm1 : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hdDen : HasDerivAt (fun w => moranFixDenom G N w)
      (∑ k ∈ Finset.range N,
        ∑ j ∈ Finset.Icc 1 k, (moranPayoffB G N j - moranPayoffA G N j)) 0 := by
    unfold moranFixDenom
    exact HasDerivAt.fun_sum (fun k _ => hasDerivAt_moranGammaProd_zero G N k)
  have hdInv : HasDerivAt (fun w => (moranFixDenom G N w)⁻¹)
      (-(∑ k ∈ Finset.range N,
        ∑ j ∈ Finset.Icc 1 k, (moranPayoffB G N j - moranPayoffA G N j)) /
        (moranFixDenom G N 0) ^ 2) 0 :=
    hdDen.inv (by rw [moranFixDenom_w_zero]; exact hNpos.ne')
  have hsum_eval : ∑ k ∈ Finset.range N,
      ∑ j ∈ Finset.Icc 1 k, (moranPayoffB G N j - moranPayoffA G N j) =
      (N : ℝ) * (G.c * ((N : ℝ) + 1) + G.d * (2 * (N : ℝ) - 4) -
        G.a * ((N : ℝ) - 2) - G.b * (2 * (N : ℝ) - 1)) / 6 := by
    rw [sum_range_sum_Icc]
    have hsplit : ∀ j : ℕ, ((N : ℝ) - (j : ℝ)) * (moranPayoffB G N j - moranPayoffA G N j) =
        (1 / ((N : ℝ) - 1)) * (G.c * (((N : ℝ) - (j : ℝ)) * (j : ℝ)) +
          G.d * (((N : ℝ) - (j : ℝ)) * ((N : ℝ) - 1 - (j : ℝ))) -
          G.a * (((N : ℝ) - (j : ℝ)) * ((j : ℝ) - 1)) -
          G.b * (((N : ℝ) - (j : ℝ)) ^ 2)) := by
      intro j
      unfold moranPayoffA moranPayoffB
      field_simp [hNm1]
      ring
    simp_rw [hsplit, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, sum_moran_weight_c, sum_moran_weight_d,
      sum_moran_weight_a, sum_moran_weight_b]
    field_simp [hNm1]
  convert hdInv using 1
  · ext w
    rw [moranGameFixProb_eq_inv, one_div]
  · rw [hsum_eval, moranFixDenom_w_zero]
    unfold nowakFirstOrderSlope
    field_simp [hNpos.ne']
    ring

theorem moranGameFixProb_gt_neutral_of_pos_slope (G : Game2) (N : ℕ) (hN : 2 ≤ N)
    (hpos : 0 < nowakFirstOrderSlope G N) :
    ∃ w₀ > 0, ∀ w, 0 < w → w < w₀ → 1 / (N : ℝ) < moranGameFixProb G N w := by
  have hd := (hasDerivAt_moranGameFixProb_zero G N hN).tendsto_slope_zero_right
  have hev := hd.eventually (Ioi_mem_nhds hpos)
  rw [Filter.Eventually, mem_nhdsWithin] at hev
  rcases hev with ⟨u, huo, hu0, husub⟩
  rcases Metric.isOpen_iff.mp huo 0 hu0 with ⟨w₀, hw₀, hball⟩
  refine ⟨w₀, hw₀, ?_⟩
  intro w hwpos hww₀
  have hwball : w ∈ Metric.ball (0 : ℝ) w₀ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hwpos]
    exact hww₀
  have hslope : 0 < w⁻¹ * (moranGameFixProb G N w - moranGameFixProb G N 0) := by
    simpa [smul_eq_mul, zero_add] using husub ⟨hball hwball, hwpos⟩
  have hsub : 0 < moranGameFixProb G N w - moranGameFixProb G N 0 := by
    have hmul := mul_pos hwpos hslope
    rwa [← mul_assoc, mul_inv_cancel₀ hwpos.ne', one_mul] at hmul
  rw [moranGameFixProb_zero] at hsub
  linarith

theorem moranGameFixProb_lt_neutral_of_neg_slope (G : Game2) (N : ℕ) (hN : 2 ≤ N)
    (hneg : nowakFirstOrderSlope G N < 0) :
    ∃ w₀ > 0, ∀ w, 0 < w → w < w₀ → moranGameFixProb G N w < 1 / (N : ℝ) := by
  have hd := (hasDerivAt_moranGameFixProb_zero G N hN).tendsto_slope_zero_right
  have hev := hd.eventually (Iio_mem_nhds hneg)
  rw [Filter.Eventually, mem_nhdsWithin] at hev
  rcases hev with ⟨u, huo, hu0, husub⟩
  rcases Metric.isOpen_iff.mp huo 0 hu0 with ⟨w₀, hw₀, hball⟩
  refine ⟨w₀, hw₀, ?_⟩
  intro w hwpos hww₀
  have hwball : w ∈ Metric.ball (0 : ℝ) w₀ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hwpos]
    exact hww₀
  have hslope : w⁻¹ * (moranGameFixProb G N w - moranGameFixProb G N 0) < 0 := by
    simpa [smul_eq_mul, zero_add] using husub ⟨hball hwball, hwpos⟩
  have hsub : moranGameFixProb G N w - moranGameFixProb G N 0 < 0 := by
    have hmul := mul_neg_of_pos_of_neg hwpos hslope
    rwa [← mul_assoc, mul_inv_cancel₀ hwpos.ne', one_mul] at hmul
  rw [moranGameFixProb_zero] at hsub
  linarith

theorem nowak_slope_tendsto (G : Game2) :
    Tendsto (fun N : ℕ => nowakFirstOrderSlope G N) atTop
      (𝓝 ((G.a + 2 * G.b - G.c - 2 * G.d) / 6)) := by
  have h1 : Tendsto (fun N : ℕ =>
      (G.a + 2 * G.b - G.c - 2 * G.d) / 6 +
        ((-2 * G.a - G.b - G.c + 4 * G.d) / 6) / (N : ℝ)) atTop
      (𝓝 ((G.a + 2 * G.b - G.c - 2 * G.d) / 6 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat _)
  rw [add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
  unfold nowakFirstOrderSlope
  field_simp [hN0]
  ring

theorem nowak_one_third_law (G : Game2) (h : G.c + 2 * G.d < G.a + 2 * G.b) :
    ∀ᶠ N : ℕ in atTop, 0 < nowakFirstOrderSlope G N :=
  (nowak_slope_tendsto G).eventually (Ioi_mem_nhds (by linarith))

theorem nowak_one_third_law_neg (G : Game2) (h : G.a + 2 * G.b < G.c + 2 * G.d) :
    ∀ᶠ N : ℕ in atTop, nowakFirstOrderSlope G N < 0 :=
  (nowak_slope_tendsto G).eventually (Iio_mem_nhds (by linarith))

theorem nowak_one_third_law_iff (G : Game2) (hac : G.c < G.a) (hdb : G.b < G.d) :
    G.c + 2 * G.d < G.a + 2 * G.b ↔ interiorNash G < 1 / 3 := by
  unfold interiorNash
  have hden : (G.b - G.d) + (G.c - G.a) < 0 := by linarith
  rw [div_lt_iff_of_neg hden]
  constructor <;> intro h <;> linarith

def moranPayoffARat (a b : ℚ) (N j : ℕ) : ℚ :=
  (a * ((j : ℚ) - 1) + b * ((N : ℚ) - (j : ℚ))) / ((N : ℚ) - 1)

def moranPayoffBRat (c d : ℚ) (N j : ℕ) : ℚ :=
  (c * (j : ℚ) + d * ((N : ℚ) - 1 - (j : ℚ))) / ((N : ℚ) - 1)

def moranGammaRat (a b c d : ℚ) (N : ℕ) (w : ℚ) (j : ℕ) : ℚ :=
  (1 - w + w * moranPayoffBRat c d N j) / (1 - w + w * moranPayoffARat a b N j)

def moranGammaProdRat (a b c d : ℚ) (N : ℕ) (w : ℚ) : ℕ → ℚ
  | 0 => 1
  | k + 1 => moranGammaProdRat a b c d N w k * moranGammaRat a b c d N w (k + 1)

def moranFixDenomRat (a b c d : ℚ) (N : ℕ) (w : ℚ) : ℕ → ℚ
  | 0 => 0
  | k + 1 => moranFixDenomRat a b c d N w k + moranGammaProdRat a b c d N w k

def moranGameFixProbRat (a b c d : ℚ) (N : ℕ) (w : ℚ) : ℚ :=
  1 / moranFixDenomRat a b c d N w N

def nowakFirstOrderSlopeRat (a b c d : ℚ) (N : ℕ) : ℚ :=
  (a * ((N : ℚ) - 2) + b * (2 * (N : ℚ) - 1) -
    c * ((N : ℚ) + 1) - d * (2 * (N : ℚ) - 4)) / (6 * (N : ℚ))

theorem witness_nowak_one_third_rat :
    (1 : ℚ) / 4 < moranGameFixProbRat 4 1 1 2 4 (1 / 10) ∧
      (0 : ℚ) < nowakFirstOrderSlopeRat 4 1 1 2 4 := by
  decide +kernel

end GamesAndNowak

section SexRatioLandeDrive

open Filter
open scoped Topology

section SexRatioAndLmc

noncomputable def shawMohlerFitness (r rbar : ℝ) : ℝ :=
  (r / rbar + (1 - r) / (1 - rbar)) / 2

theorem shawMohlerFitness_self {rbar : ℝ} (h0 : 0 < rbar) (h1 : rbar < 1) :
    shawMohlerFitness rbar rbar = 1 := by
  unfold shawMohlerFitness
  have hne0 : rbar ≠ 0 := ne_of_gt h0
  have hne1 : 1 - rbar ≠ 0 := sub_ne_zero.mpr (ne_of_gt h1)
  field_simp [hne0, hne1]
  ring

theorem shawMohlerFitness_sub_one {r rbar : ℝ} (h0 : 0 < rbar) (h1 : rbar < 1) :
    shawMohlerFitness r rbar - 1 =
      (r - rbar) * (1 - 2 * rbar) / (2 * rbar * (1 - rbar)) := by
  unfold shawMohlerFitness
  have hne0 : rbar ≠ 0 := ne_of_gt h0
  have hne1 : 1 - rbar ≠ 0 := sub_ne_zero.mpr (ne_of_gt h1)
  field_simp [hne0, hne1]
  ring

theorem fisher_sex_ratio_nash_iff {rbar : ℝ} (h0 : 0 < rbar) (h1 : rbar < 1) :
    (∀ r ∈ Set.Icc (0 : ℝ) 1, shawMohlerFitness r rbar ≤ shawMohlerFitness rbar rbar) ↔
      rbar = 1 / 2 := by
  constructor
  · intro h
    have hden : 0 < 2 * rbar * (1 - rbar) := by nlinarith
    have hle1 : shawMohlerFitness 1 rbar - 1 ≤ 0 := by
      have := h 1 ⟨by norm_num, le_rfl⟩
      rw [shawMohlerFitness_self h0 h1] at this
      linarith
    rw [shawMohlerFitness_sub_one h0 h1] at hle1
    have hnum1 : (1 - rbar) * (1 - 2 * rbar) ≤ 0 := by
      rcases div_nonpos_iff.mp hle1 with ⟨_, h2⟩ | ⟨h1', _⟩
      · linarith
      · exact h1'
    have hge : 1 / 2 ≤ rbar := by nlinarith
    have hle0 : shawMohlerFitness 0 rbar - 1 ≤ 0 := by
      have := h 0 ⟨le_rfl, by norm_num⟩
      rw [shawMohlerFitness_self h0 h1] at this
      linarith
    rw [shawMohlerFitness_sub_one h0 h1] at hle0
    have hnum0 : (0 - rbar) * (1 - 2 * rbar) ≤ 0 := by
      rcases div_nonpos_iff.mp hle0 with ⟨_, h2⟩ | ⟨h1', _⟩
      · linarith
      · exact h1'
    have hle : rbar ≤ 1 / 2 := by nlinarith
    linarith
  · intro h r _
    rw [h, shawMohlerFitness_self (by norm_num) (by norm_num)]
    have hsub := shawMohlerFitness_sub_one (r := r) (rbar := 1 / 2) (by norm_num) (by norm_num)
    have hzero : shawMohlerFitness r (1 / 2) - 1 = 0 := by
      rw [hsub]
      ring
    linarith

theorem fisher_sex_ratio_ess_half {r ε : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hrne : r ≠ 1 / 2)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    let rε := (1 - ε) * (1 / 2) + ε * r
    shawMohlerFitness (1 / 2) rε - shawMohlerFitness r rε =
        ε * (r - 1 / 2) ^ 2 / (rε * (1 - rε)) ∧
      shawMohlerFitness r rε < shawMohlerFitness (1 / 2) rε := by
  intro rε
  have hrε0 : 0 < rε := by dsimp [rε]; nlinarith
  have hrε1 : rε < 1 := by dsimp [rε]; nlinarith
  have hdiff : shawMohlerFitness (1 / 2) rε - shawMohlerFitness r rε =
      ε * (r - 1 / 2) ^ 2 / (rε * (1 - rε)) := by
    have h1 := shawMohlerFitness_sub_one (r := 1 / 2) hrε0 hrε1
    have h2 := shawMohlerFitness_sub_one (r := r) hrε0 hrε1
    have hsub : shawMohlerFitness (1 / 2) rε - shawMohlerFitness r rε =
        (shawMohlerFitness (1 / 2) rε - 1) - (shawMohlerFitness r rε - 1) := by ring
    rw [hsub, h1, h2]
    have hne0 : rε ≠ 0 := ne_of_gt hrε0
    have hne1 : 1 - rε ≠ 0 := sub_ne_zero.mpr (ne_of_gt hrε1)
    dsimp [rε]
    field_simp [hne0, hne1]
    ring
  refine ⟨hdiff, ?_⟩
  have hsq : 0 < (r - 1 / 2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hrne)
  have hden : 0 < rε * (1 - rε) := mul_pos hrε0 (sub_pos.mpr hrε1)
  have hpos : 0 < ε * (r - 1 / 2) ^ 2 / (rε * (1 - rε)) :=
    div_pos (mul_pos hε0 hsq) hden
  linarith

theorem fisher_restoring_selection_below {r rbar : ℝ} (h0 : 0 < rbar) (h1 : rbar < 1 / 2)
    (hr : rbar < r) : shawMohlerFitness rbar rbar < shawMohlerFitness r rbar := by
  have hlt1 : rbar < 1 := by linarith
  rw [shawMohlerFitness_self h0 hlt1]
  have hsub := shawMohlerFitness_sub_one (r := r) h0 hlt1
  have hnum : 0 < (r - rbar) * (1 - 2 * rbar) := by nlinarith
  have hden : 0 < 2 * rbar * (1 - rbar) := by nlinarith
  have hpos : 0 < (r - rbar) * (1 - 2 * rbar) / (2 * rbar * (1 - rbar)) := div_pos hnum hden
  linarith

theorem fisher_restoring_selection_above {r rbar : ℝ} (h0 : 1 / 2 < rbar) (h1 : rbar < 1)
    (hr : r < rbar) : shawMohlerFitness rbar rbar < shawMohlerFitness r rbar := by
  have hgt0 : 0 < rbar := by linarith
  rw [shawMohlerFitness_self hgt0 h1]
  have hsub := shawMohlerFitness_sub_one (r := r) hgt0 h1
  have hnum : 0 < (r - rbar) * (1 - 2 * rbar) := by nlinarith
  have hden : 0 < 2 * rbar * (1 - rbar) := by nlinarith
  have hpos : 0 < (r - rbar) * (1 - 2 * rbar) / (2 * rbar * (1 - rbar)) := div_pos hnum hden
  linarith

noncomputable def hamiltonLmcFitness (N : ℕ) (r rbar : ℝ) : ℝ :=
  (1 - r) +
    (r / (r + ((N : ℝ) - 1) * rbar)) * ((1 - r) + ((N : ℝ) - 1) * (1 - rbar))

noncomputable def hamiltonLmcEss (N : ℕ) : ℝ :=
  ((N : ℝ) - 1) / (2 * (N : ℝ))

theorem hamiltonLmcFitness_eq_simplified {N : ℕ} {r rbar : ℝ}
    (hden : r + ((N : ℝ) - 1) * rbar ≠ 0) :
    hamiltonLmcFitness N r rbar = 1 - 2 * r + (N : ℝ) * r / (r + ((N : ℝ) - 1) * rbar) := by
  unfold hamiltonLmcFitness
  field_simp [hden]
  ring

theorem hamilton_lmc_female_biased {N : ℕ} (hN : 2 ≤ N) :
    0 < hamiltonLmcEss N ∧ hamiltonLmcEss N < 1 / 2 := by
  have hNr : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  unfold hamiltonLmcEss
  constructor
  · exact div_pos (by linarith) (by linarith)
  · rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith

theorem hamilton_lmc_ess_gap {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hr0 : 0 ≤ r) :
    hamiltonLmcFitness N (hamiltonLmcEss N) (hamiltonLmcEss N) -
        hamiltonLmcFitness N r (hamiltonLmcEss N) =
      2 * (r - hamiltonLmcEss N) ^ 2 / (r + ((N : ℝ) - 1) * hamiltonLmcEss N) := by
  have hNr : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hEssPos : 0 < hamiltonLmcEss N := (hamilton_lmc_female_biased hN).1
  have hden1 : hamiltonLmcEss N + ((N : ℝ) - 1) * hamiltonLmcEss N ≠ 0 := by nlinarith
  have hden2 : r + ((N : ℝ) - 1) * hamiltonLmcEss N ≠ 0 := by nlinarith
  rw [hamiltonLmcFitness_eq_simplified hden1, hamiltonLmcFitness_eq_simplified hden2]
  have hN0 : (N : ℝ) ≠ 0 := by linarith
  have hN1 : (N : ℝ) - 1 ≠ 0 := by linarith
  unfold hamiltonLmcEss at hden1 hden2 ⊢
  field_simp [hden1, hden2, hN0, hN1]
  ring

private theorem hasDerivAt_hamiltonLmcFitness_self {N : ℕ} (hN : 2 ≤ N) {rbar : ℝ}
    (h0 : 0 < rbar) :
    HasDerivAt (fun r => hamiltonLmcFitness N r rbar)
      (-2 + ((N : ℝ) - 1) / ((N : ℝ) * rbar)) rbar := by
  have hNr : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hdenPos : 0 < rbar + ((N : ℝ) - 1) * rbar := by nlinarith
  have hdenNe : rbar + ((N : ℝ) - 1) * rbar ≠ 0 := ne_of_gt hdenPos
  have hsimp : HasDerivAt (fun r => 1 - 2 * r + (N : ℝ) * r / (r + ((N : ℝ) - 1) * rbar))
      (-2 + ((N : ℝ) - 1) / ((N : ℝ) * rbar)) rbar := by
    have hlin : HasDerivAt (fun r : ℝ => 1 - 2 * r) (-2) rbar := by
      simpa using ((hasDerivAt_id rbar).const_mul (2 : ℝ)).const_sub (1 : ℝ)
    have hnum : HasDerivAt (fun r : ℝ => (N : ℝ) * r) (N : ℝ) rbar := by
      simpa using (hasDerivAt_id rbar).const_mul (N : ℝ)
    have hden : HasDerivAt (fun r : ℝ => r + ((N : ℝ) - 1) * rbar) 1 rbar := by
      simpa using (hasDerivAt_id rbar).add_const (((N : ℝ) - 1) * rbar)
    have hdiv := hnum.fun_div hden hdenNe
    have hsum := hlin.fun_add hdiv
    convert hsum using 1
    have hN0 : (N : ℝ) ≠ 0 := by linarith
    have hr0 : rbar ≠ 0 := ne_of_gt h0
    field_simp [hdenNe, hN0, hr0]
    ring
  have hev : (fun r => hamiltonLmcFitness N r rbar) =ᶠ[𝓝 rbar]
      (fun r => 1 - 2 * r + (N : ℝ) * r / (r + ((N : ℝ) - 1) * rbar)) := by
    have hcont : Continuous (fun r : ℝ => r + ((N : ℝ) - 1) * rbar) := by fun_prop
    have hopen : IsOpen {r : ℝ | r + ((N : ℝ) - 1) * rbar ≠ 0} :=
      isOpen_ne.preimage hcont
    filter_upwards [hopen.mem_nhds hdenNe] with r hr
    exact hamiltonLmcFitness_eq_simplified hr
  exact hsimp.congr_of_eventuallyEq hev

theorem hamilton_lmc_ess_eq {N : ℕ} (hN : 2 ≤ N) :
    (∀ r ∈ Set.Icc (0 : ℝ) 1, r ≠ hamiltonLmcEss N →
      hamiltonLmcFitness N r (hamiltonLmcEss N) <
        hamiltonLmcFitness N (hamiltonLmcEss N) (hamiltonLmcEss N)) ∧
    (∀ rbar ∈ Set.Ioo (0 : ℝ) 1,
      (∀ r ∈ Set.Icc (0 : ℝ) 1, hamiltonLmcFitness N r rbar ≤ hamiltonLmcFitness N rbar rbar) →
      rbar = hamiltonLmcEss N) := by
  have hNr : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  constructor
  · intro r hr hne
    have hgap := hamilton_lmc_ess_gap hN hr.1
    have hEssPos : 0 < hamiltonLmcEss N := (hamilton_lmc_female_biased hN).1
    have hden : 0 < r + ((N : ℝ) - 1) * hamiltonLmcEss N := by nlinarith [hr.1]
    have hsq : 0 < (r - hamiltonLmcEss N) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    have hpos : 0 < 2 * (r - hamiltonLmcEss N) ^ 2 / (r + ((N : ℝ) - 1) * hamiltonLmcEss N) :=
      div_pos (by nlinarith) hden
    linarith
  · intro rbar hrbar hmax
    have hloc : IsLocalMax (fun r => hamiltonLmcFitness N r rbar) rbar := by
      have hnhds : Set.Icc (0 : ℝ) 1 ∈ 𝓝 rbar :=
        Filter.mem_of_superset (Ioo_mem_nhds hrbar.1 hrbar.2) Set.Ioo_subset_Icc_self
      filter_upwards [hnhds] with r hr
      exact hmax r hr
    have hderiv := hasDerivAt_hamiltonLmcFitness_self hN hrbar.1
    have hzero : -2 + ((N : ℝ) - 1) / ((N : ℝ) * rbar) = 0 := hloc.hasDerivAt_eq_zero hderiv
    have hN0 : (N : ℝ) ≠ 0 := by linarith
    have hr0 : rbar ≠ 0 := ne_of_gt hrbar.1
    unfold hamiltonLmcEss
    have hmul : ((N : ℝ) - 1) = 2 * ((N : ℝ) * rbar) := by
      have h1 : ((N : ℝ) - 1) / ((N : ℝ) * rbar) = 2 := by linarith
      exact (div_eq_iff (mul_ne_zero hN0 hr0)).mp h1
    field_simp [hN0]
    linarith

theorem hamilton_lmc_strictMono {N₁ N₂ : ℕ} (h1 : 2 ≤ N₁) (h12 : N₁ < N₂) :
    hamiltonLmcEss N₁ < hamiltonLmcEss N₂ := by
  have hN1 : (2 : ℝ) ≤ (N₁ : ℝ) := by exact_mod_cast h1
  have hlt : (N₁ : ℝ) < (N₂ : ℝ) := by exact_mod_cast h12
  unfold hamiltonLmcEss
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem hamilton_lmc_tendsto_half :
    Tendsto hamiltonLmcEss atTop (𝓝 (1 / 2)) := by
  have hinv : Tendsto (fun N : ℕ => (1 : ℝ) / (2 * (N : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => ((N : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have h2 := h1.const_mul (1 / 2 : ℝ)
    simp only [mul_zero] at h2
    refine h2.congr (fun N => ?_)
    ring
  have hsub : Tendsto (fun N : ℕ => (1 / 2 : ℝ) - 1 / (2 * (N : ℝ))) atTop (𝓝 (1 / 2 - 0)) :=
    tendsto_const_nhds.sub hinv
  rw [sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : (N : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  unfold hamiltonLmcEss
  field_simp [hN0]

theorem hamilton_lmc_fitness_tendsto_fisher {r rbar : ℝ} (hr0 : 0 ≤ r) (h0 : 0 < rbar)
    (h1 : rbar < 1) :
    Tendsto (fun N : ℕ => hamiltonLmcFitness N r rbar) atTop
      (𝓝 (2 * (1 - rbar) * shawMohlerFitness r rbar)) := by
  have hlimEq : 2 * (1 - rbar) * shawMohlerFitness r rbar = 1 - 2 * r + r / rbar := by
    unfold shawMohlerFitness
    have hne0 : rbar ≠ 0 := ne_of_gt h0
    have hne1 : 1 - rbar ≠ 0 := sub_ne_zero.mpr (ne_of_gt h1)
    field_simp [hne0, hne1]
    ring
  rw [hlimEq]
  have hinv : Tendsto (fun N : ℕ => ((N : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hden : Tendsto (fun N : ℕ => r * ((N : ℝ))⁻¹ + (1 - ((N : ℝ))⁻¹) * rbar) atTop
      (𝓝 (r * 0 + (1 - 0) * rbar)) :=
    (hinv.const_mul r).add ((tendsto_const_nhds.sub hinv).mul_const rbar)
  simp only [mul_zero, sub_zero, one_mul, zero_add] at hden
  have hfrac : Tendsto (fun N : ℕ => r / (r * ((N : ℝ))⁻¹ + (1 - ((N : ℝ))⁻¹) * rbar)) atTop
      (𝓝 (r / rbar)) :=
    tendsto_const_nhds.div hden (ne_of_gt h0)
  have htot : Tendsto
      (fun N : ℕ => 1 - 2 * r + r / (r * ((N : ℝ))⁻¹ + (1 - ((N : ℝ))⁻¹) * rbar)) atTop
      (𝓝 (1 - 2 * r + r / rbar)) :=
    tendsto_const_nhds.add hfrac
  refine htot.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hNr : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN0 : (N : ℝ) ≠ 0 := by linarith
  have hdenNe : r + ((N : ℝ) - 1) * rbar ≠ 0 := by nlinarith
  rw [hamiltonLmcFitness_eq_simplified hdenNe]
  have hden2Ne : r * ((N : ℝ))⁻¹ + (1 - ((N : ℝ))⁻¹) * rbar ≠ 0 := by
    have : r * ((N : ℝ))⁻¹ + (1 - ((N : ℝ))⁻¹) * rbar =
        (r + ((N : ℝ) - 1) * rbar) / (N : ℝ) := by
      field_simp [hN0]
    rw [this]
    exact div_ne_zero hdenNe hN0
  field_simp [hdenNe, hden2Ne, hN0]

end SexRatioAndLmc

section LandeRunaway

structure LandeSystem where
  G : ℝ
  H : ℝ
  B : ℝ
  α : ℝ
  V_S : ℝ
  θ : ℝ
  hG : 0 < G
  hH : 0 < H
  hα : 0 < α
  hVS : 0 < V_S
  hCov : B ^ 2 ≤ G * H

noncomputable def LandeSystem.selectionGrad (L : LandeSystem) (z y : ℝ) : ℝ :=
  L.α * y - (z - L.θ) / L.V_S

noncomputable def LandeSystem.dz (L : LandeSystem) (z y : ℝ) : ℝ :=
  (1 / 2) * L.G * L.selectionGrad z y

noncomputable def LandeSystem.dy (L : LandeSystem) (z y : ℝ) : ℝ :=
  (1 / 2) * L.B * L.selectionGrad z y

noncomputable def LandeSystem.eigenvalue (L : LandeSystem) : ℝ :=
  (1 / 2) * (L.α * L.B - L.G / L.V_S)

def LandeSystem.onEquilibriumLine (L : LandeSystem) (z y : ℝ) : Prop :=
  L.α * y = (z - L.θ) / L.V_S

theorem lande_line_of_equilibria (L : LandeSystem) (z y : ℝ) :
    (L.dz z y = 0 ∧ L.dy z y = 0) ↔ L.onEquilibriumLine z y := by
  unfold LandeSystem.dz LandeSystem.dy LandeSystem.onEquilibriumLine LandeSystem.selectionGrad
  have hG : L.G ≠ 0 := ne_of_gt L.hG
  constructor
  · intro ⟨hz, _⟩
    have hmul : (1 / 2 : ℝ) * L.G ≠ 0 := mul_ne_zero (by norm_num) hG
    have hzero : L.α * y - (z - L.θ) / L.V_S = 0 := (mul_eq_zero.mp hz).resolve_left hmul
    linarith
  · intro h
    have hzero : L.α * y - (z - L.θ) / L.V_S = 0 := sub_eq_zero.mpr h
    simp [hzero]

theorem lande_line_explicit (L : LandeSystem) (z y : ℝ) :
    L.onEquilibriumLine z y ↔ z = L.θ + L.α * L.V_S * y := by
  unfold LandeSystem.onEquilibriumLine
  have hVS : L.V_S ≠ 0 := ne_of_gt L.hVS
  constructor
  · intro h
    have hmul : L.α * y * L.V_S = z - L.θ := by
      have := congrArg (· * L.V_S) h
      field_simp [hVS] at this
      linarith
    linarith
  · intro h
    rw [h]
    field_simp [hVS]
    ring

theorem lande_eigenvalue_pos_iff (L : LandeSystem) :
    0 < L.eigenvalue ↔ 1 / (L.α * L.V_S) < L.B / L.G := by
  unfold LandeSystem.eigenvalue
  have hαVS : 0 < L.α * L.V_S := mul_pos L.hα L.hVS
  rw [div_lt_div_iff₀ hαVS L.hG]
  have hVS : 0 < L.V_S := L.hVS
  constructor
  · intro h
    have h1 : L.G / L.V_S < L.α * L.B := by linarith
    have h2 := (div_lt_iff₀ hVS).mp h1
    linarith
  · intro h
    have h1 : L.G < L.α * L.B * L.V_S := by linarith
    have h2 : L.G / L.V_S < L.α * L.B := (div_lt_iff₀ hVS).mpr h1
    linarith

theorem lande_eigenvalue_neg_iff (L : LandeSystem) :
    L.eigenvalue < 0 ↔ L.B / L.G < 1 / (L.α * L.V_S) := by
  unfold LandeSystem.eigenvalue
  have hαVS : 0 < L.α * L.V_S := mul_pos L.hα L.hVS
  rw [div_lt_div_iff₀ L.hG hαVS]
  have hVS : 0 < L.V_S := L.hVS
  constructor
  · intro h
    have h1 : L.α * L.B < L.G / L.V_S := by linarith
    have h2 := (lt_div_iff₀ hVS).mp h1
    linarith
  · intro h
    have h1 : L.α * L.B * L.V_S < L.G := by linarith
    have h2 : L.α * L.B < L.G / L.V_S := (lt_div_iff₀ hVS).mpr h1
    linarith

noncomputable def LandeSystem.flowZ (L : LandeSystem) (z₀ y₀ t : ℝ) : ℝ :=
  z₀ + (L.G / (2 * L.eigenvalue)) * L.selectionGrad z₀ y₀ * (Real.exp (L.eigenvalue * t) - 1)

noncomputable def LandeSystem.flowY (L : LandeSystem) (z₀ y₀ t : ℝ) : ℝ :=
  y₀ + (L.B / (2 * L.eigenvalue)) * L.selectionGrad z₀ y₀ * (Real.exp (L.eigenvalue * t) - 1)

theorem flow_selectionGrad_eq (L : LandeSystem) (hlam : L.eigenvalue ≠ 0) (z₀ y₀ t : ℝ) :
    L.selectionGrad (L.flowZ z₀ y₀ t) (L.flowY z₀ y₀ t) =
      L.selectionGrad z₀ y₀ * Real.exp (L.eigenvalue * t) := by
  have hVS : L.V_S ≠ 0 := ne_of_gt L.hVS
  have h2lam : 2 * L.eigenvalue ≠ 0 := mul_ne_zero (by norm_num) hlam
  have heig : L.α * L.B - L.G / L.V_S = 2 * L.eigenvalue := by
    unfold LandeSystem.eigenvalue
    ring
  have h1 : L.selectionGrad (L.flowZ z₀ y₀ t) (L.flowY z₀ y₀ t) =
      L.selectionGrad z₀ y₀ +
        (L.α * L.B - L.G / L.V_S) / (2 * L.eigenvalue) *
          L.selectionGrad z₀ y₀ * (Real.exp (L.eigenvalue * t) - 1) := by
    simp only [LandeSystem.flowZ, LandeSystem.flowY, LandeSystem.selectionGrad]
    field_simp [hVS, h2lam]
    ring
  rw [h1, heig, div_self h2lam]
  ring

theorem hasDerivAt_flowZ (L : LandeSystem) (hlam : L.eigenvalue ≠ 0) (z₀ y₀ t : ℝ) :
    HasDerivAt (L.flowZ z₀ y₀) (L.dz (L.flowZ z₀ y₀ t) (L.flowY z₀ y₀ t)) t := by
  rw [LandeSystem.dz, flow_selectionGrad_eq L hlam z₀ y₀ t]
  unfold LandeSystem.flowZ
  have hexp : HasDerivAt (fun s => Real.exp (L.eigenvalue * s) - 1)
      (Real.exp (L.eigenvalue * t) * L.eigenvalue) t := by
    have hmul : HasDerivAt (fun s => L.eigenvalue * s) L.eigenvalue t := by
      simpa using (hasDerivAt_id t).const_mul L.eigenvalue
    exact (hmul.exp).sub_const (1 : ℝ)
  have htot := (hexp.const_mul
    ((L.G / (2 * L.eigenvalue)) * L.selectionGrad z₀ y₀)).const_add z₀
  convert htot using 1
  field_simp [hlam]

theorem hasDerivAt_flowY (L : LandeSystem) (hlam : L.eigenvalue ≠ 0) (z₀ y₀ t : ℝ) :
    HasDerivAt (L.flowY z₀ y₀) (L.dy (L.flowZ z₀ y₀ t) (L.flowY z₀ y₀ t)) t := by
  rw [LandeSystem.dy, flow_selectionGrad_eq L hlam z₀ y₀ t]
  unfold LandeSystem.flowY
  have hexp : HasDerivAt (fun s => Real.exp (L.eigenvalue * s) - 1)
      (Real.exp (L.eigenvalue * t) * L.eigenvalue) t := by
    have hmul : HasDerivAt (fun s => L.eigenvalue * s) L.eigenvalue t := by
      simpa using (hasDerivAt_id t).const_mul L.eigenvalue
    exact (hmul.exp).sub_const (1 : ℝ)
  have htot := (hexp.const_mul
    ((L.B / (2 * L.eigenvalue)) * L.selectionGrad z₀ y₀)).const_add y₀
  convert htot using 1
  field_simp [hlam]

theorem flow_invariant_slope (L : LandeSystem) (z₀ y₀ t : ℝ) :
    L.G * (L.flowY z₀ y₀ t - y₀) = L.B * (L.flowZ z₀ y₀ t - z₀) := by
  unfold LandeSystem.flowZ LandeSystem.flowY
  ring

theorem lande_ode_selectionGrad_unique (L : LandeSystem) {z y : ℝ → ℝ}
    (hz : ∀ t, HasDerivAt z (L.dz (z t) (y t)) t)
    (hy : ∀ t, HasDerivAt y (L.dy (z t) (y t)) t) (t : ℝ) :
    L.selectionGrad (z t) (y t) = L.selectionGrad (z 0) (y 0) * Real.exp (L.eigenvalue * t) := by
  let g : ℝ → ℝ := fun s => L.selectionGrad (z s) (y s)
  have hg : ∀ s, HasDerivAt g (L.eigenvalue * g s) s := by
    intro s
    have h1 : HasDerivAt (fun u => L.α * y u) (L.α * L.dy (z s) (y s)) s :=
      (hy s).const_mul L.α
    have h2 : HasDerivAt (fun u => (z u - L.θ) / L.V_S) (L.dz (z s) (y s) / L.V_S) s :=
      ((hz s).sub_const L.θ).div_const L.V_S
    have h3 : HasDerivAt g (L.α * L.dy (z s) (y s) - L.dz (z s) (y s) / L.V_S) s :=
      h1.fun_sub h2
    convert h3 using 1
    unfold LandeSystem.eigenvalue LandeSystem.dz LandeSystem.dy g
    ring
  let h : ℝ → ℝ := fun s => g s * Real.exp (-L.eigenvalue * s)
  have hh : ∀ s, HasDerivAt h 0 s := by
    intro s
    have hexp : HasDerivAt (fun u => Real.exp (-L.eigenvalue * u))
        (Real.exp (-L.eigenvalue * s) * (-L.eigenvalue)) s := by
      have hmul : HasDerivAt (fun u => -L.eigenvalue * u) (-L.eigenvalue) s := by
        simpa using (hasDerivAt_id s).const_mul (-L.eigenvalue)
      exact hmul.exp
    have hprod := (hg s).fun_mul hexp
    convert hprod using 1
    ring
  have hconst : h t = h 0 := is_const_of_deriv_eq_zero
    (fun s => (hh s).differentiableAt) (fun s => (hh s).deriv) t 0
  have h0 : h 0 = g 0 := by simp [h]
  rw [h0] at hconst
  calc
    g t = h t * Real.exp (L.eigenvalue * t) := by
      dsimp [h]
      rw [mul_assoc, ← Real.exp_add]
      simp
    _ = g 0 * Real.exp (L.eigenvalue * t) := by rw [hconst]

theorem lande_stable_convergence (L : LandeSystem) (hstab : L.B / L.G < 1 / (L.α * L.V_S))
    (z₀ y₀ : ℝ) :
    let zInf := z₀ - (L.G / (2 * L.eigenvalue)) * L.selectionGrad z₀ y₀
    let yInf := y₀ - (L.B / (2 * L.eigenvalue)) * L.selectionGrad z₀ y₀
    L.onEquilibriumLine zInf yInf ∧
      Tendsto (fun t => L.flowZ z₀ y₀ t) atTop (𝓝 zInf) ∧
      Tendsto (fun t => L.flowY z₀ y₀ t) atTop (𝓝 yInf) ∧
      Tendsto (fun t => L.selectionGrad (L.flowZ z₀ y₀ t) (L.flowY z₀ y₀ t)) atTop (𝓝 0) := by
  intro zInf yInf
  have hlamNeg : L.eigenvalue < 0 := (lande_eigenvalue_neg_iff L).mpr hstab
  have hlamNe : L.eigenvalue ≠ 0 := ne_of_lt hlamNeg
  have hexp : Tendsto (fun t => Real.exp (L.eigenvalue * t)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun t => L.eigenvalue * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg hlamNeg tendsto_id
    exact Real.tendsto_exp_atBot.comp hmul
  have hon : L.onEquilibriumLine zInf yInf := by
    unfold LandeSystem.onEquilibriumLine
    have hzero : L.selectionGrad zInf yInf = 0 := by
      have hVS : L.V_S ≠ 0 := ne_of_gt L.hVS
      have h2lam : 2 * L.eigenvalue ≠ 0 := mul_ne_zero (by norm_num) hlamNe
      have heig : L.α * L.B - L.G / L.V_S = 2 * L.eigenvalue := by
        unfold LandeSystem.eigenvalue
        ring
      have h1 : L.selectionGrad zInf yInf =
          L.selectionGrad z₀ y₀ -
            (L.α * L.B - L.G / L.V_S) / (2 * L.eigenvalue) * L.selectionGrad z₀ y₀ := by
        dsimp [zInf, yInf]
        simp only [LandeSystem.selectionGrad]
        field_simp [hVS, h2lam]
        ring
      rw [h1, heig, div_self h2lam]
      ring
    unfold LandeSystem.selectionGrad at hzero
    linarith
  have hZ : Tendsto (fun t => L.flowZ z₀ y₀ t) atTop (𝓝 zInf) := by
    unfold LandeSystem.flowZ
    have h1 := (hexp.sub_const (1 : ℝ)).const_mul
      ((L.G / (2 * L.eigenvalue)) * L.selectionGrad z₀ y₀)
    have h2 := h1.const_add z₀
    convert h2 using 2
    dsimp [zInf]
    ring
  have hY : Tendsto (fun t => L.flowY z₀ y₀ t) atTop (𝓝 yInf) := by
    unfold LandeSystem.flowY
    have h1 := (hexp.sub_const (1 : ℝ)).const_mul
      ((L.B / (2 * L.eigenvalue)) * L.selectionGrad z₀ y₀)
    have h2 := h1.const_add y₀
    convert h2 using 2
    dsimp [yInf]
    ring
  have hS : Tendsto (fun t => L.selectionGrad (L.flowZ z₀ y₀ t) (L.flowY z₀ y₀ t)) atTop (𝓝 0) := by
    have h1 := hexp.const_mul (L.selectionGrad z₀ y₀)
    simp only [mul_zero] at h1
    refine h1.congr (fun t => ?_)
    exact (flow_selectionGrad_eq L hlamNe z₀ y₀ t).symm
  exact ⟨hon, hZ, hY, hS⟩

private theorem tendsto_abs_add_mul_exp_atTop {a c lam : ℝ} (hc : c ≠ 0) (hlam : 0 < lam) :
    Tendsto (fun t => |a + c * Real.exp (lam * t)|) atTop atTop := by
  have hexp : Tendsto (fun t => Real.exp (lam * t)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop hlam tendsto_id)
  have hlin : Tendsto (fun t => |c| * Real.exp (lam * t) - |a|) atTop atTop :=
    (Tendsto.const_mul_atTop (abs_pos.mpr hc) hexp).atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono (fun t => ?_) hlin
  have h1 : |c * Real.exp (lam * t)| - |a| ≤ |a + c * Real.exp (lam * t)| := by
    have htri := abs_add_le (a + c * Real.exp (lam * t)) (-a)
    simp only [add_neg_cancel_comm, abs_neg] at htri
    linarith
  have h2 : |c * Real.exp (lam * t)| = |c| * Real.exp (lam * t) := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  linarith

theorem lande_runaway_divergence (L : LandeSystem) (hrun : 1 / (L.α * L.V_S) < L.B / L.G)
    {z₀ y₀ : ℝ} (hne : ¬ L.onEquilibriumLine z₀ y₀) :
    Tendsto (fun t => |L.selectionGrad (L.flowZ z₀ y₀ t) (L.flowY z₀ y₀ t)|) atTop atTop ∧
      Tendsto (fun t => |L.flowZ z₀ y₀ t|) atTop atTop ∧
      Tendsto (fun t => |L.flowY z₀ y₀ t|) atTop atTop := by
  have hlamPos : 0 < L.eigenvalue := (lande_eigenvalue_pos_iff L).mpr hrun
  have hlamNe : L.eigenvalue ≠ 0 := ne_of_gt hlamPos
  have hS0 : L.selectionGrad z₀ y₀ ≠ 0 := by
    intro h0
    apply hne
    unfold LandeSystem.selectionGrad at h0
    unfold LandeSystem.onEquilibriumLine
    linarith
  have hBpos : 0 < L.B := by
    have h1 : 0 < 1 / (L.α * L.V_S) := div_pos zero_lt_one (mul_pos L.hα L.hVS)
    have h2 : 0 < L.B / L.G := lt_trans h1 hrun
    exact (div_pos_iff_of_pos_right L.hG).mp h2
  have hS : Tendsto (fun t => |L.selectionGrad (L.flowZ z₀ y₀ t) (L.flowY z₀ y₀ t)|)
      atTop atTop := by
    have h1 := tendsto_abs_add_mul_exp_atTop (a := 0) hS0 hlamPos
    refine h1.congr (fun t => ?_)
    rw [zero_add, flow_selectionGrad_eq L hlamNe z₀ y₀ t]
  have hZ : Tendsto (fun t => |L.flowZ z₀ y₀ t|) atTop atTop := by
    have hc : (L.G / (2 * L.eigenvalue)) * L.selectionGrad z₀ y₀ ≠ 0 :=
      mul_ne_zero (div_ne_zero (ne_of_gt L.hG) (mul_ne_zero (by norm_num) hlamNe)) hS0
    have h1 := tendsto_abs_add_mul_exp_atTop
      (a := z₀ - (L.G / (2 * L.eigenvalue)) * L.selectionGrad z₀ y₀) hc hlamPos
    refine h1.congr (fun t => ?_)
    unfold LandeSystem.flowZ
    ring_nf
  have hY : Tendsto (fun t => |L.flowY z₀ y₀ t|) atTop atTop := by
    have hc : (L.B / (2 * L.eigenvalue)) * L.selectionGrad z₀ y₀ ≠ 0 :=
      mul_ne_zero (div_ne_zero (ne_of_gt hBpos) (mul_ne_zero (by norm_num) hlamNe)) hS0
    have h1 := tendsto_abs_add_mul_exp_atTop
      (a := y₀ - (L.B / (2 * L.eigenvalue)) * L.selectionGrad z₀ y₀) hc hlamPos
    refine h1.congr (fun t => ?_)
    unfold LandeSystem.flowY
    ring_nf
  exact ⟨hS, hZ, hY⟩

theorem lande_runaway_stability_threshold (L : LandeSystem) :
    (L.B / L.G < 1 / (L.α * L.V_S) →
      ∀ z₀ y₀ : ℝ,
        let zInf := z₀ - (L.G / (2 * L.eigenvalue)) * L.selectionGrad z₀ y₀
        let yInf := y₀ - (L.B / (2 * L.eigenvalue)) * L.selectionGrad z₀ y₀
        L.onEquilibriumLine zInf yInf ∧
        Tendsto (fun t => L.flowZ z₀ y₀ t) atTop (𝓝 zInf) ∧
        Tendsto (fun t => L.flowY z₀ y₀ t) atTop (𝓝 yInf) ∧
        Tendsto (fun t => L.selectionGrad (L.flowZ z₀ y₀ t) (L.flowY z₀ y₀ t))
          atTop (𝓝 0)) ∧
    (1 / (L.α * L.V_S) < L.B / L.G →
      ∀ z₀ y₀ : ℝ, ¬ L.onEquilibriumLine z₀ y₀ →
        Tendsto (fun t => |L.selectionGrad (L.flowZ z₀ y₀ t) (L.flowY z₀ y₀ t)|)
          atTop atTop ∧
        Tendsto (fun t => |L.flowZ z₀ y₀ t|) atTop atTop ∧
        Tendsto (fun t => |L.flowY z₀ y₀ t|) atTop atTop) :=
  ⟨fun hstab z₀ y₀ => lande_stable_convergence L hstab z₀ y₀,
   fun hrun _ _ hne => lande_runaway_divergence L hrun hne⟩

noncomputable def LandeSystem.step (L : LandeSystem) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 + L.dz p.1 p.2, p.2 + L.dy p.1 p.2)

theorem lande_discrete_step (L : LandeSystem) (z y : ℝ) :
    L.selectionGrad (L.step (z, y)).1 (L.step (z, y)).2 =
      (1 + L.eigenvalue) * L.selectionGrad z y := by
  simp only [LandeSystem.step, LandeSystem.dz, LandeSystem.dy, LandeSystem.selectionGrad,
    LandeSystem.eigenvalue]
  have hVS : L.V_S ≠ 0 := ne_of_gt L.hVS
  field_simp [hVS]
  ring

theorem lande_discrete_selectionGrad_iter (L : LandeSystem) (z₀ y₀ : ℝ) (n : ℕ) :
    L.selectionGrad (L.step^[n] (z₀, y₀)).1 (L.step^[n] (z₀, y₀)).2 =
      (1 + L.eigenvalue) ^ n * L.selectionGrad z₀ y₀ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have hstep := lande_discrete_step L (L.step^[n] (z₀, y₀)).1 (L.step^[n] (z₀, y₀)).2
    rw [Prod.mk.eta] at hstep
    rw [hstep, ih]
    ring

theorem lande_genetic_variance_necessary_for_runaway (L : LandeSystem)
    (h : 1 / (L.α * L.V_S) < L.B / L.G) :
    1 / (L.α * L.V_S) ^ 2 < L.H / L.G := by
  have hpos : 0 < 1 / (L.α * L.V_S) := div_pos zero_lt_one (mul_pos L.hα L.hVS)
  have hsq : (1 / (L.α * L.V_S)) ^ 2 < (L.B / L.G) ^ 2 := by nlinarith
  have hle : (L.B / L.G) ^ 2 ≤ L.H / L.G := by
    rw [div_pow, div_le_div_iff₀ (pow_pos L.hG 2) L.hG]
    nlinarith [L.hCov, L.hG]
  have heq : (1 / (L.α * L.V_S)) ^ 2 = 1 / (L.α * L.V_S) ^ 2 := by
    rw [div_pow, one_pow]
  linarith

end LandeRunaway

section MeioticDriveConflict

def meioticDriveMeanFit (s p : ℝ) : ℝ :=
  1 - s * p ^ 2

noncomputable def meioticDriveStep (k s p : ℝ) : ℝ :=
  (p ^ 2 * (1 - s) + 2 * k * p * (1 - p)) / (1 - s * p ^ 2)

noncomputable def meioticDriveIter (k s p₀ : ℝ) : ℕ → ℝ
  | 0 => p₀
  | n + 1 => meioticDriveStep k s (meioticDriveIter k s p₀ n)

noncomputable def meioticDriveEq (k s : ℝ) : ℝ :=
  (2 * k - 1) / s

theorem meioticDriveMeanFit_pos {s p : ℝ} (hs1 : s ≤ 1) (hp0 : 0 ≤ p) (hp1 : p < 1) :
    0 < meioticDriveMeanFit s p := by
  unfold meioticDriveMeanFit
  have hp2 : p ^ 2 < 1 := by nlinarith
  have hsp2 : s * p ^ 2 ≤ p ^ 2 := mul_le_of_le_one_left (sq_nonneg p) hs1
  linarith

theorem meioticDriveStep_sub_self {k s p : ℝ} (hden : 1 - s * p ^ 2 ≠ 0) :
    meioticDriveStep k s p - p =
      p * (1 - p) * ((2 * k - 1) - s * p) / (1 - s * p ^ 2) := by
  unfold meioticDriveStep
  rw [eq_div_iff hden, sub_mul, div_mul_cancel₀ _ hden]
  ring

theorem meioticDriveStep_sub_eq {k s p : ℝ} (hs : s ≠ 0) (hden : 1 - s * p ^ 2 ≠ 0) :
    meioticDriveStep k s p - meioticDriveEq k s =
      (p - meioticDriveEq k s) * (1 - s * p) / (1 - s * p ^ 2) := by
  unfold meioticDriveStep meioticDriveEq
  rw [eq_div_iff hden, sub_mul, div_mul_cancel₀ _ hden]
  field_simp [hs]
  ring

theorem hasDerivAt_meioticDriveStep_zero (k s : ℝ) :
    HasDerivAt (meioticDriveStep k s) (2 * k) 0 := by
  unfold meioticDriveStep
  have hnum : HasDerivAt (fun p : ℝ => p ^ 2 * (1 - s) + 2 * k * p * (1 - p)) (2 * k) 0 := by
    have h1 : HasDerivAt (fun p : ℝ => p ^ 2 * (1 - s)) 0 0 := by
      simpa using ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (1 - s))
    have h2 : HasDerivAt (fun p : ℝ => 2 * k * p * (1 - p)) (2 * k) 0 := by
      have ha : HasDerivAt (fun p : ℝ => 2 * k * p) (2 * k) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * k)
      have hb : HasDerivAt (fun p : ℝ => 1 - p) (-1) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_sub (1 : ℝ)
      simpa using ha.fun_mul hb
    simpa using h1.fun_add h2
  have hden : HasDerivAt (fun p : ℝ => 1 - s * p ^ 2) 0 0 := by
    have h1 : HasDerivAt (fun p : ℝ => s * p ^ 2) 0 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_mul s
    simpa using h1.const_sub (1 : ℝ)
  have hdiv := hnum.fun_div hden (by norm_num)
  simpa using hdiv

theorem meiotic_drive_invasion_iff {k s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    (∃ δ > 0, ∀ p, 0 < p → p < δ → p < meioticDriveStep k s p) ↔ 1 / 2 < k := by
  constructor
  · rintro ⟨δ, hδ0, hinv⟩
    let p : ℝ := min (δ / 2) (1 / 2)
    have hp0 : 0 < p := lt_min (by linarith) (by norm_num)
    have hpδ : p < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hp1 : p < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hstep : p < meioticDriveStep k s p := hinv p hp0 hpδ
    have hden : 0 < 1 - s * p ^ 2 := meioticDriveMeanFit_pos hs1 (le_of_lt hp0) hp1
    have hsub := meioticDriveStep_sub_self (k := k) (ne_of_gt hden)
    have hpos : 0 < p * (1 - p) * ((2 * k - 1) - s * p) / (1 - s * p ^ 2) := by linarith
    have hnum : 0 < p * (1 - p) * ((2 * k - 1) - s * p) :=
      (div_pos_iff_of_pos_right hden).mp hpos
    have hfac : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
    have hlin : 0 < (2 * k - 1) - s * p := (mul_pos_iff_of_pos_left hfac).mp hnum
    have hsp : 0 < s * p := mul_pos hs0 hp0
    linarith
  · intro hk
    refine ⟨min 1 ((2 * k - 1) / s), lt_min zero_lt_one (div_pos (by linarith) hs0), ?_⟩
    intro p hp0 hpδ
    have hp1 : p < 1 := lt_of_lt_of_le hpδ (min_le_left _ _)
    have hp2 : p < (2 * k - 1) / s := lt_of_lt_of_le hpδ (min_le_right _ _)
    have hsp : s * p < 2 * k - 1 := by
      have := (lt_div_iff₀ hs0).mp hp2
      linarith
    have hden : 0 < 1 - s * p ^ 2 := meioticDriveMeanFit_pos hs1 (le_of_lt hp0) hp1
    have hsub := meioticDriveStep_sub_self (k := k) (ne_of_gt hden)
    have hpos : 0 < p * (1 - p) * ((2 * k - 1) - s * p) / (1 - s * p ^ 2) :=
      div_pos (mul_pos (mul_pos hp0 (sub_pos.mpr hp1)) (by linarith)) hden
    linarith

theorem meiotic_drive_polymorphic_eq {k s : ℝ} (hk : 1 / 2 < k) (hks : 2 * k - 1 < s)
    (hs1 : s ≤ 1) :
    0 < meioticDriveEq k s ∧
      meioticDriveEq k s < 1 ∧
      meioticDriveStep k s (meioticDriveEq k s) = meioticDriveEq k s ∧
      ∀ p ∈ Set.Ioo (0 : ℝ) 1, meioticDriveStep k s p = p → p = meioticDriveEq k s := by
  have hs0 : 0 < s := by linarith
  have heq0 : 0 < meioticDriveEq k s := div_pos (by linarith) hs0
  have heq1 : meioticDriveEq k s < 1 := (div_lt_one hs0).mpr hks
  have hdenEq : 1 - s * (meioticDriveEq k s) ^ 2 ≠ 0 :=
    ne_of_gt (meioticDriveMeanFit_pos hs1 (le_of_lt heq0) heq1)
  have hfix : meioticDriveStep k s (meioticDriveEq k s) = meioticDriveEq k s := by
    have hsub := meioticDriveStep_sub_eq (k := k) (ne_of_gt hs0) hdenEq
    simp only [sub_self, zero_mul, zero_div] at hsub
    linarith
  refine ⟨heq0, heq1, hfix, ?_⟩
  intro p hp hfp
  have hden : 1 - s * p ^ 2 ≠ 0 :=
    ne_of_gt (meioticDriveMeanFit_pos hs1 (le_of_lt hp.1) hp.2)
  have hsub := meioticDriveStep_sub_self (k := k) hden
  rw [hfp, sub_self] at hsub
  have hnum : p * (1 - p) * ((2 * k - 1) - s * p) = 0 :=
    (div_eq_zero_iff.mp hsub.symm).resolve_right hden
  have hfac : p * (1 - p) ≠ 0 := mul_ne_zero (ne_of_gt hp.1) (sub_ne_zero.mpr (ne_of_gt hp.2))
  have hzero : (2 * k - 1) - s * p = 0 := (mul_eq_zero.mp hnum).resolve_left hfac
  unfold meioticDriveEq
  exact (eq_div_iff (ne_of_gt hs0)).mpr (by linarith)

private theorem continuousAt_meioticDriveStep {k s L : ℝ} (hden : 1 - s * L ^ 2 ≠ 0) :
    ContinuousAt (meioticDriveStep k s) L := by
  unfold meioticDriveStep
  refine ContinuousAt.div ?_ ?_ hden
  · fun_prop
  · fun_prop

theorem meiotic_drive_global_convergence {k s p₀ : ℝ} (hk : 1 / 2 < k) (hks : 2 * k - 1 < s)
    (hs1 : s ≤ 1) (hp0 : 0 < p₀) (hp1 : p₀ < 1) :
    Tendsto (meioticDriveIter k s p₀) atTop (𝓝 (meioticDriveEq k s)) := by
  have hs0 : 0 < s := by linarith
  have hpoly := meiotic_drive_polymorphic_eq hk hks hs1
  have heq0 : 0 < meioticDriveEq k s := hpoly.1
  have heq1 : meioticDriveEq k s < 1 := hpoly.2.1
  have huniq := hpoly.2.2.2
  rcases le_or_gt p₀ (meioticDriveEq k s) with hle | hgt
  · have hinv : ∀ n, 0 < meioticDriveIter k s p₀ n ∧
        meioticDriveIter k s p₀ n ≤ meioticDriveEq k s := by
      intro n
      induction n with
      | zero => exact ⟨hp0, hle⟩
      | succ n ih =>
        have hlt1 : meioticDriveIter k s p₀ n < 1 := lt_of_le_of_lt ih.2 heq1
        have hden : 0 < 1 - s * (meioticDriveIter k s p₀ n) ^ 2 :=
          meioticDriveMeanFit_pos hs1 (le_of_lt ih.1) hlt1
        have hsubSelf := meioticDriveStep_sub_self (k := k) (ne_of_gt hden)
        have hsubEq := meioticDriveStep_sub_eq (k := k) (ne_of_gt hs0) (ne_of_gt hden)
        have hsp : s * meioticDriveIter k s p₀ n ≤ 2 * k - 1 := by
          have := mul_le_mul_of_nonneg_left ih.2 (le_of_lt hs0)
          unfold meioticDriveEq at this
          rw [mul_div_cancel₀ _ (ne_of_gt hs0)] at this
          exact this
        have hinc : meioticDriveIter k s p₀ n ≤ meioticDriveIter k s p₀ (n + 1) := by
          dsimp [meioticDriveIter]
          have hnn : 0 ≤ meioticDriveIter k s p₀ n * (1 - meioticDriveIter k s p₀ n) *
              ((2 * k - 1) - s * meioticDriveIter k s p₀ n) /
              (1 - s * (meioticDriveIter k s p₀ n) ^ 2) :=
            div_nonneg (mul_nonneg (mul_nonneg (le_of_lt ih.1) (sub_nonneg.mpr (le_of_lt hlt1)))
              (by linarith)) (le_of_lt hden)
          linarith
        have hupper : meioticDriveIter k s p₀ (n + 1) ≤ meioticDriveEq k s := by
          dsimp [meioticDriveIter]
          have h1sp : 0 < 1 - s * meioticDriveIter k s p₀ n := by nlinarith
          have hnp : (meioticDriveIter k s p₀ n - meioticDriveEq k s) *
              (1 - s * meioticDriveIter k s p₀ n) /
              (1 - s * (meioticDriveIter k s p₀ n) ^ 2) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonpos_of_nonneg (by linarith [ih.2]) (le_of_lt h1sp))
              (le_of_lt hden)
          linarith
        exact ⟨lt_of_lt_of_le ih.1 hinc, hupper⟩
    have hmono : Monotone (meioticDriveIter k s p₀) := by
      refine monotone_nat_of_le_succ (fun n => ?_)
      have hlt1 : meioticDriveIter k s p₀ n < 1 := lt_of_le_of_lt (hinv n).2 heq1
      have hden : 0 < 1 - s * (meioticDriveIter k s p₀ n) ^ 2 :=
        meioticDriveMeanFit_pos hs1 (le_of_lt (hinv n).1) hlt1
      have hsubSelf := meioticDriveStep_sub_self (k := k) (ne_of_gt hden)
      have hsp : s * meioticDriveIter k s p₀ n ≤ 2 * k - 1 := by
        have := mul_le_mul_of_nonneg_left (hinv n).2 (le_of_lt hs0)
        unfold meioticDriveEq at this
        rw [mul_div_cancel₀ _ (ne_of_gt hs0)] at this
        exact this
      dsimp [meioticDriveIter]
      have hnn : 0 ≤ meioticDriveIter k s p₀ n * (1 - meioticDriveIter k s p₀ n) *
          ((2 * k - 1) - s * meioticDriveIter k s p₀ n) /
          (1 - s * (meioticDriveIter k s p₀ n) ^ 2) :=
        div_nonneg (mul_nonneg (mul_nonneg (le_of_lt (hinv n).1) (sub_nonneg.mpr (le_of_lt hlt1)))
          (by linarith)) (le_of_lt hden)
      linarith
    have hbdd : BddAbove (Set.range (meioticDriveIter k s p₀)) :=
      ⟨meioticDriveEq k s, by rintro _ ⟨n, rfl⟩; exact (hinv n).2⟩
    have htend : Tendsto (meioticDriveIter k s p₀) atTop
        (𝓝 (⨆ n, meioticDriveIter k s p₀ n)) :=
      tendsto_atTop_ciSup hmono hbdd
    set L := ⨆ n, meioticDriveIter k s p₀ n
    have hL0 : 0 < L := lt_of_lt_of_le hp0 (le_ciSup hbdd 0)
    have hLle : L ≤ meioticDriveEq k s := ciSup_le (fun n => (hinv n).2)
    have hL1 : L < 1 := lt_of_le_of_lt hLle heq1
    have hdenL : 1 - s * L ^ 2 ≠ 0 := ne_of_gt (meioticDriveMeanFit_pos hs1 (le_of_lt hL0) hL1)
    have hstepTend : Tendsto (fun n => meioticDriveStep k s (meioticDriveIter k s p₀ n)) atTop
        (𝓝 (meioticDriveStep k s L)) :=
      (continuousAt_meioticDriveStep hdenL).tendsto.comp htend
    have hshift : Tendsto (fun n => meioticDriveIter k s p₀ (n + 1)) atTop (𝓝 L) :=
      (tendsto_add_atTop_iff_nat 1).mpr htend
    have hfp : meioticDriveStep k s L = L := tendsto_nhds_unique hstepTend hshift
    have hLeq : L = meioticDriveEq k s := huniq L ⟨hL0, hL1⟩ hfp
    rwa [hLeq] at htend
  · have hinv : ∀ n, meioticDriveEq k s ≤ meioticDriveIter k s p₀ n ∧
        meioticDriveIter k s p₀ n < 1 := by
      intro n
      induction n with
      | zero => exact ⟨le_of_lt hgt, hp1⟩
      | succ n ih =>
        have hgt0 : 0 < meioticDriveIter k s p₀ n := lt_of_lt_of_le heq0 ih.1
        have hden : 0 < 1 - s * (meioticDriveIter k s p₀ n) ^ 2 :=
          meioticDriveMeanFit_pos hs1 (le_of_lt hgt0) ih.2
        have hsubSelf := meioticDriveStep_sub_self (k := k) (ne_of_gt hden)
        have hsubEq := meioticDriveStep_sub_eq (k := k) (ne_of_gt hs0) (ne_of_gt hden)
        have hsp : 2 * k - 1 ≤ s * meioticDriveIter k s p₀ n := by
          have := mul_le_mul_of_nonneg_left ih.1 (le_of_lt hs0)
          unfold meioticDriveEq at this
          rw [mul_div_cancel₀ _ (ne_of_gt hs0)] at this
          exact this
        have hdec : meioticDriveIter k s p₀ (n + 1) ≤ meioticDriveIter k s p₀ n := by
          dsimp [meioticDriveIter]
          have hnp : meioticDriveIter k s p₀ n * (1 - meioticDriveIter k s p₀ n) *
              ((2 * k - 1) - s * meioticDriveIter k s p₀ n) /
              (1 - s * (meioticDriveIter k s p₀ n) ^ 2) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonneg_of_nonpos
                (mul_nonneg (le_of_lt hgt0) (sub_nonneg.mpr (le_of_lt ih.2))) (by linarith))
              (le_of_lt hden)
          linarith
        have hlower : meioticDriveEq k s ≤ meioticDriveIter k s p₀ (n + 1) := by
          dsimp [meioticDriveIter]
          have h1sp : 0 < 1 - s * meioticDriveIter k s p₀ n := by nlinarith
          have hnn : 0 ≤ (meioticDriveIter k s p₀ n - meioticDriveEq k s) *
              (1 - s * meioticDriveIter k s p₀ n) /
              (1 - s * (meioticDriveIter k s p₀ n) ^ 2) :=
            div_nonneg (mul_nonneg (by linarith [ih.1]) (le_of_lt h1sp)) (le_of_lt hden)
          linarith
        exact ⟨hlower, lt_of_le_of_lt hdec ih.2⟩
    have hanti : Antitone (meioticDriveIter k s p₀) := by
      refine antitone_nat_of_succ_le (fun n => ?_)
      have hgt0 : 0 < meioticDriveIter k s p₀ n := lt_of_lt_of_le heq0 (hinv n).1
      have hden : 0 < 1 - s * (meioticDriveIter k s p₀ n) ^ 2 :=
        meioticDriveMeanFit_pos hs1 (le_of_lt hgt0) (hinv n).2
      have hsubSelf := meioticDriveStep_sub_self (k := k) (ne_of_gt hden)
      have hsp : 2 * k - 1 ≤ s * meioticDriveIter k s p₀ n := by
        have := mul_le_mul_of_nonneg_left (hinv n).1 (le_of_lt hs0)
        unfold meioticDriveEq at this
        rw [mul_div_cancel₀ _ (ne_of_gt hs0)] at this
        exact this
      dsimp [meioticDriveIter]
      have hnp : meioticDriveIter k s p₀ n * (1 - meioticDriveIter k s p₀ n) *
          ((2 * k - 1) - s * meioticDriveIter k s p₀ n) /
          (1 - s * (meioticDriveIter k s p₀ n) ^ 2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos
            (mul_nonneg (le_of_lt hgt0) (sub_nonneg.mpr (le_of_lt (hinv n).2))) (by linarith))
          (le_of_lt hden)
      linarith
    have hbdd : BddBelow (Set.range (meioticDriveIter k s p₀)) :=
      ⟨meioticDriveEq k s, by rintro _ ⟨n, rfl⟩; exact (hinv n).1⟩
    have htend : Tendsto (meioticDriveIter k s p₀) atTop
        (𝓝 (⨅ n, meioticDriveIter k s p₀ n)) :=
      tendsto_atTop_ciInf hanti hbdd
    set L := ⨅ n, meioticDriveIter k s p₀ n
    have hLge : meioticDriveEq k s ≤ L := le_ciInf (fun n => (hinv n).1)
    have hL0 : 0 < L := lt_of_lt_of_le heq0 hLge
    have hL1 : L < 1 := lt_of_le_of_lt (ciInf_le hbdd 0) hp1
    have hdenL : 1 - s * L ^ 2 ≠ 0 := ne_of_gt (meioticDriveMeanFit_pos hs1 (le_of_lt hL0) hL1)
    have hstepTend : Tendsto (fun n => meioticDriveStep k s (meioticDriveIter k s p₀ n)) atTop
        (𝓝 (meioticDriveStep k s L)) :=
      (continuousAt_meioticDriveStep hdenL).tendsto.comp htend
    have hshift : Tendsto (fun n => meioticDriveIter k s p₀ (n + 1)) atTop (𝓝 L) :=
      (tendsto_add_atTop_iff_nat 1).mpr htend
    have hfp : meioticDriveStep k s L = L := tendsto_nhds_unique hstepTend hshift
    have hLeq : L = meioticDriveEq k s := huniq L ⟨hL0, hL1⟩ hfp
    rwa [hLeq] at htend

theorem meiotic_drive_fixation_of_strong_drive {k s p₀ : ℝ} (hk : 1 / 2 < k) (hk1 : k ≤ 1)
    (hs0 : 0 < s) (hsle : s ≤ 2 * k - 1) (hp0 : 0 < p₀) (hp1 : p₀ < 1) :
    Tendsto (meioticDriveIter k s p₀) atTop (𝓝 1) := by
  have hs1 : s ≤ 1 := by linarith
  have hinv : ∀ n, 0 < meioticDriveIter k s p₀ n ∧ meioticDriveIter k s p₀ n < 1 := by
    intro n
    induction n with
    | zero => exact ⟨hp0, hp1⟩
    | succ n ih =>
      have hden : 0 < 1 - s * (meioticDriveIter k s p₀ n) ^ 2 :=
        meioticDriveMeanFit_pos hs1 (le_of_lt ih.1) ih.2
      have hsubSelf := meioticDriveStep_sub_self (k := k) (ne_of_gt hden)
      have hsp : s * meioticDriveIter k s p₀ n < 2 * k - 1 := by nlinarith [ih.2]
      have hinc : meioticDriveIter k s p₀ n < meioticDriveIter k s p₀ (n + 1) := by
        dsimp [meioticDriveIter]
        have hpos : 0 < meioticDriveIter k s p₀ n * (1 - meioticDriveIter k s p₀ n) *
            ((2 * k - 1) - s * meioticDriveIter k s p₀ n) /
            (1 - s * (meioticDriveIter k s p₀ n) ^ 2) :=
          div_pos (mul_pos (mul_pos ih.1 (sub_pos.mpr ih.2)) (by linarith)) hden
        linarith
      have hlt1 : meioticDriveIter k s p₀ (n + 1) < 1 := by
        dsimp [meioticDriveIter]
        have h1sub : 1 - meioticDriveStep k s (meioticDriveIter k s p₀ n) =
            (1 - meioticDriveIter k s p₀ n) * (1 - (2 * k - 1) * meioticDriveIter k s p₀ n) /
              (1 - s * (meioticDriveIter k s p₀ n) ^ 2) := by
          unfold meioticDriveStep
          rw [eq_div_iff (ne_of_gt hden), sub_mul, div_mul_cancel₀ _ (ne_of_gt hden)]
          ring
        have hfac : 0 < 1 - (2 * k - 1) * meioticDriveIter k s p₀ n := by nlinarith [ih.1, ih.2]
        have hpos : 0 < (1 - meioticDriveIter k s p₀ n) *
            (1 - (2 * k - 1) * meioticDriveIter k s p₀ n) /
            (1 - s * (meioticDriveIter k s p₀ n) ^ 2) :=
          div_pos (mul_pos (sub_pos.mpr ih.2) hfac) hden
        linarith
      exact ⟨lt_trans ih.1 hinc, hlt1⟩
  have hmono : Monotone (meioticDriveIter k s p₀) := by
    refine monotone_nat_of_le_succ (fun n => ?_)
    have hden : 0 < 1 - s * (meioticDriveIter k s p₀ n) ^ 2 :=
      meioticDriveMeanFit_pos hs1 (le_of_lt (hinv n).1) (hinv n).2
    have hsubSelf := meioticDriveStep_sub_self (k := k) (ne_of_gt hden)
    have hsp : s * meioticDriveIter k s p₀ n < 2 * k - 1 := by nlinarith [(hinv n).2]
    dsimp [meioticDriveIter]
    have hpos : 0 < meioticDriveIter k s p₀ n * (1 - meioticDriveIter k s p₀ n) *
        ((2 * k - 1) - s * meioticDriveIter k s p₀ n) /
        (1 - s * (meioticDriveIter k s p₀ n) ^ 2) :=
      div_pos (mul_pos (mul_pos (hinv n).1 (sub_pos.mpr (hinv n).2)) (by linarith)) hden
    linarith
  have hbdd : BddAbove (Set.range (meioticDriveIter k s p₀)) :=
    ⟨1, by rintro _ ⟨n, rfl⟩; exact le_of_lt (hinv n).2⟩
  have htend : Tendsto (meioticDriveIter k s p₀) atTop
      (𝓝 (⨆ n, meioticDriveIter k s p₀ n)) :=
    tendsto_atTop_ciSup hmono hbdd
  set L := ⨆ n, meioticDriveIter k s p₀ n
  have hL0 : 0 < L := lt_of_lt_of_le hp0 (le_ciSup hbdd 0)
  have hLle1 : L ≤ 1 := ciSup_le (fun n => le_of_lt (hinv n).2)
  have hLeq1 : L = 1 := by
    by_contra hne1
    have hLlt1 : L < 1 := lt_of_le_of_ne hLle1 hne1
    have hdenL : 0 < 1 - s * L ^ 2 := meioticDriveMeanFit_pos hs1 (le_of_lt hL0) hLlt1
    have hstepTend : Tendsto (fun n => meioticDriveStep k s (meioticDriveIter k s p₀ n)) atTop
        (𝓝 (meioticDriveStep k s L)) :=
      (continuousAt_meioticDriveStep (ne_of_gt hdenL)).tendsto.comp htend
    have hshift : Tendsto (fun n => meioticDriveIter k s p₀ (n + 1)) atTop (𝓝 L) :=
      (tendsto_add_atTop_iff_nat 1).mpr htend
    have hfp : meioticDriveStep k s L = L := tendsto_nhds_unique hstepTend hshift
    have hsub := meioticDriveStep_sub_self (k := k) (ne_of_gt hdenL)
    rw [hfp, sub_self] at hsub
    have hsp : s * L < 2 * k - 1 := by nlinarith
    have hpos : 0 < L * (1 - L) * ((2 * k - 1) - s * L) / (1 - s * L ^ 2) :=
      div_pos (mul_pos (mul_pos hL0 (sub_pos.mpr hLlt1)) (by linarith)) hdenL
    linarith
  rwa [hLeq1] at htend

theorem meiotic_drive_depresses_mean_fitness {k s : ℝ} (hk : 1 / 2 < k) (hks : 2 * k - 1 < s)
    (hs1 : s ≤ 1) :
    meioticDriveMeanFit s (meioticDriveEq k s) = 1 - (2 * k - 1) ^ 2 / s ∧
      meioticDriveMeanFit s (meioticDriveEq k s) < meioticDriveMeanFit s 0 := by
  have hs0 : 0 < s := by linarith
  have _ := hs1
  have heq : meioticDriveMeanFit s (meioticDriveEq k s) = 1 - (2 * k - 1) ^ 2 / s := by
    unfold meioticDriveMeanFit meioticDriveEq
    field_simp [ne_of_gt hs0]
  refine ⟨heq, ?_⟩
  rw [heq]
  unfold meioticDriveMeanFit
  have hpos : 0 < (2 * k - 1) ^ 2 / s := div_pos (sq_pos_of_pos (by linarith)) hs0
  linarith

theorem meiotic_drive_invasion_decreases_mean_fitness {k s p₀ : ℝ} (hk : 1 / 2 < k)
    (hks : 2 * k - 1 < s) (hs1 : s ≤ 1) (hp0 : 0 < p₀) (hplt : p₀ < meioticDriveEq k s)
    (n : ℕ) :
    meioticDriveIter k s p₀ n < meioticDriveIter k s p₀ (n + 1) ∧
      meioticDriveMeanFit s (meioticDriveIter k s p₀ (n + 1)) <
        meioticDriveMeanFit s (meioticDriveIter k s p₀ n) := by
  have hs0 : 0 < s := by linarith
  have heq1 : meioticDriveEq k s < 1 := (div_lt_one hs0).mpr hks
  have hinv : ∀ m, 0 < meioticDriveIter k s p₀ m ∧
      meioticDriveIter k s p₀ m < meioticDriveEq k s := by
    intro m
    induction m with
    | zero => exact ⟨hp0, hplt⟩
    | succ m ih =>
      have hlt1 : meioticDriveIter k s p₀ m < 1 := lt_trans ih.2 heq1
      have hden : 0 < 1 - s * (meioticDriveIter k s p₀ m) ^ 2 :=
        meioticDriveMeanFit_pos hs1 (le_of_lt ih.1) hlt1
      have hsubSelf := meioticDriveStep_sub_self (k := k) (ne_of_gt hden)
      have hsubEq := meioticDriveStep_sub_eq (k := k) (ne_of_gt hs0) (ne_of_gt hden)
      have hsp : s * meioticDriveIter k s p₀ m < 2 * k - 1 := by
        have := mul_lt_mul_of_pos_left ih.2 hs0
        unfold meioticDriveEq at this
        rw [mul_div_cancel₀ _ (ne_of_gt hs0)] at this
        exact this
      have hinc : meioticDriveIter k s p₀ m < meioticDriveIter k s p₀ (m + 1) := by
        dsimp [meioticDriveIter]
        have hpos : 0 < meioticDriveIter k s p₀ m * (1 - meioticDriveIter k s p₀ m) *
            ((2 * k - 1) - s * meioticDriveIter k s p₀ m) /
            (1 - s * (meioticDriveIter k s p₀ m) ^ 2) :=
          div_pos (mul_pos (mul_pos ih.1 (sub_pos.mpr hlt1)) (by linarith)) hden
        linarith
      have hupper : meioticDriveIter k s p₀ (m + 1) < meioticDriveEq k s := by
        dsimp [meioticDriveIter]
        have h1sp : 0 < 1 - s * meioticDriveIter k s p₀ m := by nlinarith
        have hneg : (meioticDriveIter k s p₀ m - meioticDriveEq k s) *
            (1 - s * meioticDriveIter k s p₀ m) /
            (1 - s * (meioticDriveIter k s p₀ m) ^ 2) < 0 :=
          div_neg_of_neg_of_pos
            (mul_neg_of_neg_of_pos (by linarith [ih.2]) h1sp) hden
        linarith
      exact ⟨lt_trans ih.1 hinc, hupper⟩
  have hlt1 : meioticDriveIter k s p₀ n < 1 := lt_trans (hinv n).2 heq1
  have hden : 0 < 1 - s * (meioticDriveIter k s p₀ n) ^ 2 :=
    meioticDriveMeanFit_pos hs1 (le_of_lt (hinv n).1) hlt1
  have hsubSelf := meioticDriveStep_sub_self (k := k) (ne_of_gt hden)
  have hsp : s * meioticDriveIter k s p₀ n < 2 * k - 1 := by
    have := mul_lt_mul_of_pos_left (hinv n).2 hs0
    unfold meioticDriveEq at this
    rw [mul_div_cancel₀ _ (ne_of_gt hs0)] at this
    exact this
  have hinc : meioticDriveIter k s p₀ n < meioticDriveIter k s p₀ (n + 1) := by
    dsimp [meioticDriveIter]
    have hpos : 0 < meioticDriveIter k s p₀ n * (1 - meioticDriveIter k s p₀ n) *
        ((2 * k - 1) - s * meioticDriveIter k s p₀ n) /
        (1 - s * (meioticDriveIter k s p₀ n) ^ 2) :=
      div_pos (mul_pos (mul_pos (hinv n).1 (sub_pos.mpr hlt1)) (by linarith)) hden
    linarith
  refine ⟨hinc, ?_⟩
  unfold meioticDriveMeanFit
  have hsq : (meioticDriveIter k s p₀ n) ^ 2 < (meioticDriveIter k s p₀ (n + 1)) ^ 2 := by
    nlinarith [(hinv n).1]
  nlinarith

end MeioticDriveConflict

section RationalWitnesses

def hamiltonLmcFitnessRat (N : ℕ) (r rbar : ℚ) : ℚ :=
  (1 - r) +
    (r / (r + ((N : ℚ) - 1) * rbar)) * ((1 - r) + ((N : ℚ) - 1) * (1 - rbar))

def meioticDriveStepRat (k s p : ℚ) : ℚ :=
  (p ^ 2 * (1 - s) + 2 * k * p * (1 - p)) / (1 - s * p ^ 2)

def meioticDriveMeanFitRat (s p : ℚ) : ℚ :=
  1 - s * p ^ 2

theorem witness_hamilton_lmc_rat :
    hamiltonLmcFitnessRat 3 (1 / 2) (1 / 3) < hamiltonLmcFitnessRat 3 (1 / 3) (1 / 3) ∧
      hamiltonLmcFitnessRat 3 (1 / 3) (1 / 3) = 4 / 3 := by
  decide +kernel

theorem witness_lande_runaway_rat :
    (1 : ℚ) / (1 * 2) < (2 : ℚ) / 2 ∧
      (2 : ℚ) ^ 2 ≤ 2 * 4 ∧
      (1 / 2 : ℚ) / 2 < 1 / (1 * 2) := by
  decide +kernel

theorem witness_meiotic_drive_conflict_rat :
    (1 : ℚ) / 4 < meioticDriveStepRat (3 / 4) (4 / 5) (1 / 4) ∧
      meioticDriveMeanFitRat (4 / 5) (meioticDriveStepRat (3 / 4) (4 / 5) (1 / 4)) <
        meioticDriveMeanFitRat (4 / 5) (1 / 4) ∧
      meioticDriveMeanFitRat (4 / 5) (5 / 8) < meioticDriveMeanFitRat (4 / 5) 0 := by
  decide +kernel

end RationalWitnesses

end SexRatioLandeDrive

end Rhone.Dynamics.EvolutionaryGames
