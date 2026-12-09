/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.HouseOfCards.FinitePopulation
public import Rhone.MarkovChain.PerronFrobenius.PositiveMatrixConditionalAttraction

/-! # Attraction to the deterministic optimum-free mutation–selection equilibrium -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain.HouseOfCards

open Finset Matrix Filter
open scoped Topology

variable {A : Type*} [Fintype A] [DecidableEq A]

def effectFaceMatrix (ν a : A → ℝ) (S u : ℝ) : Matrix A A ℝ :=
  fun i j => fitness a S (some i) * Dynamics.MutationModels.pimTransition u ν i j

def effectFaceUpdate (ν a : A → ℝ) (S u : ℝ) (p : A → ℝ) : A → ℝ :=
  fun j => mutationSelection ν a S u (Option.elim' 0 p) (some j)

omit [Fintype A] in
theorem effectFaceMatrix_pos (ν a : A → ℝ) (S u : ℝ)
    (hu₀ : 0 < u) (hu₁ : u ≤ 1) (hν : ∀ j, 0 < ν j) (i j : A) :
    0 < effectFaceMatrix ν a S u i j := by
  apply mul_pos (fitness_pos a S _)
  unfold Dynamics.MutationModels.pimTransition
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hu₁) (by positivity))
    (mul_pos hu₀ (hν j))

theorem effectFaceMatrix_sum_row (ν a : A → ℝ) (S u : ℝ)
    (hν₀ : ∀ j, 0 ≤ ν j) (hν : ∑ j, ν j = 1) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1) (i : A) :
    ∑ j, effectFaceMatrix ν a S u i j = fitness a S (some i) := by
  unfold effectFaceMatrix
  rw [← mul_sum, (Dynamics.MutationModels.pim_markov u ν hν₀ hν hu₀ hu₁).2 i, mul_one]

theorem effectFaceUpdate_eq_normalized (ν a : A → ℝ) (S u : ℝ)
    (hν₀ : ∀ j, 0 ≤ ν j) (hν : ∑ j, ν j = 1) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)
    (p : A → ℝ) :
    effectFaceUpdate ν a S u p = normalizedPositiveMatrixStep (effectFaceMatrix ν a S u) p := by
  funext j
  have hden : (∑ k, ∑ i, p i * effectFaceMatrix ν a S u i k) =
      ∑ i, p i * fitness a S (some i) := by
    rw [sum_comm]
    simp only [← mul_sum, effectFaceMatrix_sum_row ν a S u hν₀ hν hu₀ hu₁]
  unfold effectFaceUpdate mutationSelection normalizedPositiveMatrixStep
  rw [hden]
  simp only [Fintype.sum_option, Option.elim'_none, Option.elim'_some,
    zero_mul, zero_div, zero_add, sum_div]
  apply sum_congr rfl
  intro i _
  have he : Dynamics.MutationModels.pimTransition u (redraw ν) (some i) (some j) =
      Dynamics.MutationModels.pimTransition u ν i j := by
    simp [Dynamics.MutationModels.pimTransition, redraw]
  rw [he]
  unfold effectFaceMatrix
  ring

private theorem power_transport_nonneg_sum_pos [Nonempty A]
    (G : Matrix A A ℝ) (hG : ∀ i j, 0 < G i j) (μ : A → ℝ)
    (hμ₀ : ∀ i, 0 ≤ μ i) (hμ : ∑ i, μ i = 1) (n : ℕ) :
    (∀ j, 0 ≤ (μ ᵥ* G ^ n) j) ∧ 0 < ∑ j, (μ ᵥ* G ^ n) j := by
  induction n with
  | zero => simp [hμ₀, hμ]
  | succ n ih =>
    rw [pow_succ G, ← vecMul_vecMul]
    have hpos (j : A) : 0 < ((μ ᵥ* G ^ n) ᵥ* G) j := by
      obtain ⟨i, hi, hpos⟩ := (sum_pos_iff_of_nonneg (fun i _ => ih.1 i)).1 ih.2
      exact sum_pos' (fun i _ => mul_nonneg (ih.1 i) (hG i j).le)
        ⟨i, hi, mul_pos hpos (hG i j)⟩
    obtain ⟨j⟩ := ‹Nonempty A›
    exact ⟨fun i => (hpos i).le, sum_pos' (fun i _ => (hpos i).le) ⟨j, mem_univ _, hpos j⟩⟩

private theorem normalized_matrix_iterate_eq_power [Nonempty A]
    (G : Matrix A A ℝ) (hG : ∀ i j, 0 < G i j) (μ : A → ℝ)
    (hμ₀ : ∀ i, 0 ≤ μ i) (hμ : ∑ i, μ i = 1) (n : ℕ) :
    ((normalizedPositiveMatrixStep G)^[n]) μ = normalizedPositiveMatrixStep (G ^ n) μ := by
  induction n with
  | zero =>
    funext j
    change μ j = _
    change μ j = (μ ᵥ* G ^ 0) j / (∑ k, (μ ᵥ* G ^ 0) k)
    rw [pow_zero, vecMul_one, hμ, div_one]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    let x := μ ᵥ* G ^ n
    let m := ∑ k, x k
    have hm : 0 < m := (power_transport_nonneg_sum_pos G hG μ hμ₀ hμ n).2
    funext j
    change (∑ i, (x i / m) * G i j) / (∑ k, ∑ i, (x i / m) * G i k) =
      normalizedPositiveMatrixStep (G ^ (n + 1)) μ j
    have he (k : A) : (∑ i, (x i / m) * G i k) = (x ᵥ* G) k / m := by
      rw [Matrix.vecMul, dotProduct, sum_div]
      exact sum_congr rfl fun _ _ => div_mul_eq_mul_div _ _ _
    simp_rw [he, ← sum_div]
    change _ = (μ ᵥ* G ^ (n + 1)) j / (∑ k, (μ ᵥ* G ^ (n + 1)) k)
    rw [pow_succ G, ← vecMul_vecMul]
    exact div_div_div_cancel_right₀ hm.ne' _ _

variable [Nonempty A]

theorem effectFaceUpdate_iterate_sum_abs_sub_le (ν a : A → ℝ) (S u : ℝ)
    (hν : ∑ j, ν j = 1) (hνpos : ∀ j, 0 < ν j) (hu₀ : 0 < u) (hu₁ : u ≤ 1)
    {r d : ℝ} {p : A → ℝ} (hp : IsPositiveMatrixEigenlaw (effectFaceMatrix ν a S u) r p)
    (hr : r ≤ 1) (hd : 0 < d) (hfloor : ∀ i j, d ≤ effectFaceMatrix ν a S u i j)
    (μ : A → ℝ) (hμ₀ : ∀ i, 0 ≤ μ i) (hμ : ∑ i, μ i = 1)
    (t : ℕ) (ht : 0 < t) :
    ∑ i, |((effectFaceUpdate ν a S u)^[t]) μ i - p i| ≤ (1 - d) ^ t / d ^ 2 := by
  have hnorm := effectFaceUpdate_eq_normalized ν a S u (fun i => (hνpos i).le) hν hu₀.le hu₁
  have hG := effectFaceMatrix_pos ν a S u hu₀ hu₁ hνpos
  rw [funext hnorm, normalized_matrix_iterate_eq_power _ hG μ hμ₀ hμ t]
  exact normalizedPositiveMatrixPower_sum_abs_sub_le _ hp hr hd hfloor μ hμ₀ hμ t ht

theorem exists_attracting_effectFace_equilibrium (ν a : A → ℝ) (S u : ℝ) (hS : 0 < S)
    (hν : ∑ j, ν j = 1) (hνpos : ∀ j, 0 < ν j) (hu₀ : 0 < u) (hu₁ : u ≤ 1) :
    ∃ p : A → ℝ, (∀ i, 0 < p i) ∧ (∑ i, p i = 1) ∧ effectFaceUpdate ν a S u p = p ∧
      ∀ μ : A → ℝ, (∀ i, 0 ≤ μ i) → (∑ i, μ i = 1) →
        Tendsto (fun t : ℕ => ((effectFaceUpdate ν a S u)^[t]) μ) atTop (𝓝 p) := by
  classical
  let G := effectFaceMatrix ν a S u
  have hG := effectFaceMatrix_pos ν a S u hu₀ hu₁ hνpos
  have hGsum (i : A) : ∑ j, G i j ≤ 1 := by
    unfold G
    rw [effectFaceMatrix_sum_row ν a S u (fun i => (hνpos i).le) hν hu₀.le hu₁]
    exact fitness_le_one a S hS _
  obtain ⟨r, p, hp⟩ := exists_isPositiveMatrixEigenlaw G hG 1 hGsum
  have hnorm := effectFaceUpdate_eq_normalized ν a S u (fun i => (hνpos i).le) hν hu₀.le hu₁
  have hr : r ≤ 1 := calc
    r = ∑ j, r * p j := by rw [← mul_sum, hp.2.2.1, mul_one]
    _ = ∑ j, ∑ i, p i * G i j := sum_congr rfl fun j _ => (hp.2.2.2 j).symm
    _ = ∑ i, p i * ∑ j, G i j := by simp_rw [mul_sum]; exact sum_comm
    _ ≤ ∑ i, p i := sum_le_sum fun i _ => mul_le_of_le_one_right (hp.2.1 i).le (hGsum i)
    _ = 1 := hp.2.2.1
  refine ⟨p, hp.2.1, hp.2.2.1, ?_, ?_⟩
  · rw [hnorm p]
    exact (normalizedPositiveMatrixStep_eq_iff hG p (fun i => (hp.2.1 i).le) hp.2.2.1).2 ⟨r, hp⟩
  · intro μ hμ₀ hμ
    let i₀ : A := Classical.choice inferInstance
    let f (z : A × A) := G z.1 z.2
    obtain ⟨z, _, hz⟩ := exists_min_image univ f ⟨(i₀, i₀), mem_univ _⟩
    let d := min (1 / 2 : ℝ) (f z)
    have hd : 0 < d := lt_min (by norm_num) (hG z.1 z.2)
    have hd₁ : d < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hfloor (i j : A) : d ≤ G i j :=
      (min_le_right _ _).trans (hz (i, j) (mem_univ _))
    rw [show effectFaceUpdate ν a S u = normalizedPositiveMatrixStep G from funext hnorm]
    simp_rw [normalized_matrix_iterate_eq_power G hG μ hμ₀ hμ]
    exact tendsto_normalizedPositiveMatrixPower G hp hr hd hd₁ hfloor μ hμ₀ hμ

end Rhone.MarkovChain.HouseOfCards
