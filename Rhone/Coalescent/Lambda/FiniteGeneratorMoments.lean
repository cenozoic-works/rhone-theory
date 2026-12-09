/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.Lambda.MomentSharpness
public import Rhone.Coalescent.LambdaBlockChain
public import Rhone.Coalescent.PitmanConverse

/-! # Truncated moments identified by a finite Λ block-count generator -/

@[expose] public section

namespace Rhone.Coalescent

open MeasureTheory Set

/-- Source: koskela_jenkins_spano2018, sec. 4, Lemma 4, eq. (9). -/
theorem lambdaRate_eq_through_iff_moments_eq_through {Λ ν : Measure ℝ}
    (hf : Λ (Icc 0 1) ≠ ⊤) (hg : ν (Icc 0 1) ≠ ⊤)
    (hs : Λ (Icc (0 : ℝ) 1)ᶜ = 0) (ht : ν (Icc (0 : ℝ) 1)ᶜ = 0) (n : ℕ) :
    (∀ b k, 2 ≤ k → k ≤ b → b ≤ n → lambdaRate Λ b k = lambdaRate ν b k) ↔
      ∀ i : ℕ, i + 2 ≤ n → (∫ x, x ^ i ∂Λ) = ∫ x, x ^ i ∂ν := by
  constructor
  · intro h i hi
    simpa only [lambdaRate_diag_eq_moment hs, lambdaRate_diag_eq_moment ht] using
      h (i + 2) (i + 2) (by omega) le_rfl hi
  · intro hm b k hk hkb hn
    generalize he : b - k = d
    induction d generalizing b k with
    | zero =>
      have ek : k = b := by omega
      subst k
      obtain ⟨i, rfl⟩ : ∃ i, b = i + 2 := ⟨b - 2, by omega⟩
      simpa only [lambdaRate_diag_eq_moment hs, lambdaRate_diag_eq_moment ht] using hm i hn
    | succ d ih =>
      obtain ⟨a, rfl⟩ : ∃ a, b = a + 1 := ⟨b - 1, by omega⟩
      have h₁ := ih a k hk (by omega) (by omega) (by omega)
      have h₂ := ih (a + 1) (k + 1) (by omega) (by omega) hn (by omega)
      have h₃ := lambdaRate_consistency hf hk (show k ≤ a by omega)
      have h₄ := lambdaRate_consistency hg hk (show k ≤ a by omega)
      linarith

theorem lambdaBlockQ_eq_of_rates_eq_through {Λ ν : Measure ℝ} {n : ℕ}
    (hr : ∀ b k, 2 ≤ k → k ≤ b → b ≤ n → lambdaRate Λ b k = lambdaRate ν b k) :
    lambdaBlockQ Λ n = lambdaBlockQ ν n := by
  have hrow (b j : Fin (n + 1)) : lambdaMergeRate Λ b j = lambdaMergeRate ν b j := by
    unfold lambdaMergeRate
    split_ifs with hj
    · rw [hr _ _ (by omega) (by omega) (by omega)]
    · rfl
  ext b j
  simp only [lambdaBlockQ, hrow]

/-- Source: koskela_jenkins_spano2018, sec. 4, Lemma 4, eq. (9). -/
theorem lambdaBlockQ_eq_iff_moments_eq_through {Λ ν : Measure ℝ}
    (hf : Λ (Icc 0 1) ≠ ⊤) (hg : ν (Icc 0 1) ≠ ⊤)
    (hs : Λ (Icc (0 : ℝ) 1)ᶜ = 0) (ht : ν (Icc (0 : ℝ) 1)ᶜ = 0) (n : ℕ) :
    lambdaBlockQ Λ n = lambdaBlockQ ν n ↔
      ∀ i : ℕ, i + 2 ≤ n → (∫ x, x ^ i ∂Λ) = ∫ x, x ^ i ∂ν := by
  constructor
  · intro h i hi
    let b : Fin (n + 1) := ⟨i + 2, by omega⟩
    let j : Fin (n + 1) := ⟨1, by omega⟩
    have hjb : j ≠ b := by simp [j, b]
    have hstar := congrFun (congrFun h b) j
    simp only [lambdaBlockQ, ite_eq_right hjb, sub_zero, lambdaMergeRate, j, b] at hstar
    simpa [lambdaRate_diag_eq_moment hs, lambdaRate_diag_eq_moment ht] using hstar
  · intro h
    exact lambdaBlockQ_eq_of_rates_eq_through
      ((lambdaRate_eq_through_iff_moments_eq_through hf hg hs ht n).2 h)

theorem half_atom_uniform_three_block_generator :
    lambdaBlockQ (Measure.dirac (1 / 2 : ℝ)) 3 = lambdaBlockQ (volume.restrict (Icc 0 1)) 3 := by
  apply lambdaBlockQ_eq_of_rates_eq_through
  intro b k hk hkb hb
  have hx : (1 / 2 : ℝ) ∈ Icc 0 1 := ⟨by norm_num, by norm_num⟩
  rw [lambdaRate_lebesgue hk hkb, lambdaRate, setIntegral_dirac]
  interval_cases b <;> interval_cases k <;> norm_num [hx, Nat.factorial]

theorem half_atom_uniform_four_star_rates :
    lambdaRate (Measure.dirac (1 / 2 : ℝ)) 4 4 = 1 / 4 ∧
      lambdaRate (volume.restrict (Icc 0 1)) 4 4 = 1 / 3 := by
  have hx : (1 / 2 : ℝ) ∈ Icc 0 1 := ⟨by norm_num, by norm_num⟩
  constructor
  · norm_num [lambdaRate, setIntegral_dirac, hx]
  · rw [lambdaRate_lebesgue (by decide) (by decide)]
    norm_num [Nat.factorial]

theorem half_atom_uniform_four_block_generators_ne :
    lambdaBlockQ (Measure.dirac (1 / 2 : ℝ)) 4 ≠ lambdaBlockQ (volume.restrict (Icc 0 1)) 4 := by
  intro h
  have he := congrFun (congrFun h (4 : Fin 5)) (1 : Fin 5)
  norm_num [lambdaBlockQ, lambdaMergeRate, half_atom_uniform_four_star_rates.1,
    half_atom_uniform_four_star_rates.2] at he

theorem exists_lambdaBlockQ_eq_and_next_ne (n : ℕ) (hn : 2 ≤ n) :
    ∃ Λ ν : Measure ℝ, Λ univ = 1 ∧ ν univ = 1 ∧
      Λ (Icc (0 : ℝ) 1)ᶜ = 0 ∧ ν (Icc (0 : ℝ) 1)ᶜ = 0 ∧
      lambdaBlockQ Λ n = lambdaBlockQ ν n ∧ lambdaBlockQ Λ (n + 1) ≠ lambdaBlockQ ν (n + 1) := by
  obtain ⟨Λ, ν, hΛ, hν, sΛ, sν, hmatch, hnext⟩ :=
    exists_lambda_moments_agree_through_and_differ_next n hn
  have fΛ : Λ (Icc (0 : ℝ) 1) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono (subset_univ _)) (hΛ.trans_lt (by simp))).ne
  have fν : ν (Icc (0 : ℝ) 1) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono (subset_univ _)) (hν.trans_lt (by simp))).ne
  refine ⟨Λ, ν, hΛ, hν, sΛ, sν, (lambdaBlockQ_eq_iff_moments_eq_through fΛ fν sΛ sν n).2 hmatch, ?_⟩
  intro he
  exact hnext ((lambdaBlockQ_eq_iff_moments_eq_through fΛ fν sΛ sν (n + 1)).1 he (n - 1) (by omega))

end Rhone.Coalescent
