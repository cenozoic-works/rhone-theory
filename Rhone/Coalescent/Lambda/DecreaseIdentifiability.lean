/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.Lambda.DecreaseRates
public import Rhone.Coalescent.PitmanConverse

/-! # Identification of Λ from its block-count decrease rates -/

@[expose] public section

namespace Rhone.Coalescent

open MeasureTheory Set
open ExchangeablePartition

/-- Source: berestycki2009, eq. (66), p. 76. -/
theorem lambdaRate_pair_eq_of_decreaseRate_eq {Λ Ξ : Measure ℝ}
    (hΛ : Λ (Icc 0 1) ≠ ⊤) (hΞ : Ξ (Icc 0 1) ≠ ⊤)
    (hγ : ∀ b, decreaseRate (lambdaRate Λ) b = decreaseRate (lambdaRate Ξ) b)
    (b : ℕ) (hb : 2 ≤ b) : lambdaRate Λ b 2 = lambdaRate Ξ b 2 := by
  by_cases hb2 : b = 2
  · subst b
    have h := hγ 2
    norm_num [decreaseRate] at h
    exact h
  · have hΛ2 := decreaseRate_second_difference Λ hΛ (b - 2) (by omega)
    have hΞ2 := decreaseRate_second_difference Ξ hΞ (b - 2) (by omega)
    have hb' : b - 2 + 2 = b := by omega
    rw [hb'] at hΛ2 hΞ2
    simp_rw [hγ] at hΛ2
    exact hΛ2.symm.trans hΞ2

/-- Source: pitman1999, Lemma 18, eq. (22). -/
theorem lambdaRate_eq_of_decreaseRate_eq {Λ Ξ : Measure ℝ}
    (hΛ : Λ (Icc 0 1) ≠ ⊤) (hΞ : Ξ (Icc 0 1) ≠ ⊤)
    (hγ : ∀ b, decreaseRate (lambdaRate Λ) b = decreaseRate (lambdaRate Ξ) b)
    (b k : ℕ) (hk : 2 ≤ k) (hkb : k ≤ b) : lambdaRate Λ b k = lambdaRate Ξ b k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  clear hk
  induction j generalizing b with
  | zero => exact lambdaRate_pair_eq_of_decreaseRate_eq hΛ hΞ hγ b hkb
  | succ j ih =>
    have h1 := lambdaRate_consistency hΛ (by omega : 2 ≤ j + 2)
      (by omega : j + 2 ≤ b - 1)
    have h2 := lambdaRate_consistency hΞ (by omega : 2 ≤ j + 2)
      (by omega : j + 2 ≤ b - 1)
    have h3 := ih (b - 1) (by omega)
    have h4 := ih b (by omega)
    rw [show b - 1 + 1 = b by omega] at h1 h2
    have hj : j + 2 + 1 = j + 1 + 2 := by omega
    rw [hj] at h1 h2
    linarith

/-- Source: pitman1999, Section 3.1, Lemma 18, eq. (22). -/
theorem measure_eq_of_decreaseRate_eq {Λ Ξ : Measure ℝ} [IsFiniteMeasure Λ]
    [IsFiniteMeasure Ξ] (hΛ : Λ (Icc (0 : ℝ) 1)ᶜ = 0) (hΞ : Ξ (Icc (0 : ℝ) 1)ᶜ = 0)
    (hγ : ∀ b, decreaseRate (lambdaRate Λ) b = decreaseRate (lambdaRate Ξ) b) : Λ = Ξ := by
  apply Rhone.Analysis.HausdorffMoment.eq_of_moments_eq hΛ hΞ
  intro n
  rw [← lambdaRate_diag_eq_moment hΛ, ← lambdaRate_diag_eq_moment hΞ]
  exact lambdaRate_eq_of_decreaseRate_eq (measure_ne_top Λ _) (measure_ne_top Ξ _) hγ
    (n + 2) (n + 2) (by omega) le_rfl

/-- Source: berestycki2009, eq. (66), p. 76. -/
theorem decreaseRate_eq_iff_measure_eq {Λ Ξ : Measure ℝ} [IsFiniteMeasure Λ]
    [IsFiniteMeasure Ξ] (hΛ : Λ (Icc (0 : ℝ) 1)ᶜ = 0) (hΞ : Ξ (Icc (0 : ℝ) 1)ᶜ = 0) :
    (∀ b, decreaseRate (lambdaRate Λ) b = decreaseRate (lambdaRate Ξ) b) ↔ Λ = Ξ := by
  constructor
  · exact measure_eq_of_decreaseRate_eq hΛ hΞ
  · intro h
    subst Ξ
    exact fun _ => rfl

/-- Source: berestycki2009, eq. (66), p. 76. -/
theorem decreaseRate_kingman_iff {Λ : Measure ℝ} [IsFiniteMeasure Λ]
    (hΛ : Λ (Icc (0 : ℝ) 1)ᶜ = 0) :
    (∀ b, decreaseRate (lambdaRate Λ) b = (b.choose 2 : ℝ)) ↔ Λ = Measure.dirac 0 := by
  constructor
  · intro h
    apply measure_eq_of_decreaseRate_eq hΛ (by simp)
    intro b
    rw [h b, decreaseRate_dirac_zero]
  · intro h
    subst Λ
    exact decreaseRate_dirac_zero

/-- Source: berestycki2009, sec. 3.1.4, 4, pp. 72–73. -/
theorem decreaseRate_star_iff {Λ : Measure ℝ} [IsFiniteMeasure Λ]
    (hΛ : Λ (Icc (0 : ℝ) 1)ᶜ = 0) :
    (∀ b, 1 ≤ b → decreaseRate (lambdaRate Λ) b = (b : ℝ) - 1) ↔
      Λ = Measure.dirac 1 := by
  constructor
  · intro h
    apply measure_eq_of_decreaseRate_eq hΛ (by simp)
    intro b
    by_cases hb : 1 ≤ b
    · rw [h b hb, decreaseRate_dirac_one b hb]
    · have : b = 0 := by omega
      subst b
      simp [decreaseRate]
  · intro h
    subst Λ
    exact decreaseRate_dirac_one

/-- Source: berestycki2009, sec. 3.1.4, eq. (62), p. 72;
berestycki2009, eq. (66), p. 76. -/
theorem decreaseRate_bolthausenSznitman_iff {Λ : Measure ℝ} [IsFiniteMeasure Λ]
    (hΛ : Λ (Icc (0 : ℝ) 1)ᶜ = 0) :
    (∀ b, decreaseRate (lambdaRate Λ) b =
      (b : ℝ) * ∑ k ∈ Finset.Icc 2 b, (1 / (k : ℝ))) ↔
      Λ = volume.restrict (Icc 0 1) := by
  constructor
  · intro h
    apply measure_eq_of_decreaseRate_eq hΛ (by simp)
    intro b
    rw [h b, decreaseRate_lebesgue]
  · intro h
    subst Λ
    exact decreaseRate_lebesgue

end Rhone.Coalescent
