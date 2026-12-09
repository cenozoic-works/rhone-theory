/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.JumpProcesses.PhaseTypeRewardMoments
public import Rhone.Coalescent.LambdaBlockChain

/-! # Height and length moments of the Λ-coalescent block-counting chain -/

@[expose] public section

namespace Rhone.Coalescent

open MeasureTheory Set Finset Matrix MarkovChain MarkovChain.PhaseType
open scoped ENNReal

variable {Λ : Measure ℝ}

theorem lambdaTotalRate_eq_zero {b : ℕ} (hb : b ≤ 1) : lambdaTotalRate Λ b = 0 := by
  unfold lambdaTotalRate
  rw [Finset.Icc_eq_empty (by omega), sum_empty]

theorem half_pow_mul_le_lambdaRate (hfin : Λ (Icc 0 1) ≠ ⊤) (b : ℕ) :
    (1 / 2 : ℝ) ^ (b - 2) * Λ.real (Icc 0 1) ≤ lambdaRate Λ b 2 + lambdaRate Λ b b := by
  have h2 : lambdaRate Λ b 2 = ∫ x in Icc (0 : ℝ) 1, x ^ 0 * (1 - x) ^ (b - 2) ∂Λ := rfl
  have hb' : lambdaRate Λ b b = ∫ x in Icc (0 : ℝ) 1, x ^ (b - 2) * (1 - x) ^ 0 ∂Λ := by
    rw [lambdaRate, Nat.sub_self]
  rw [h2, hb', ← integral_add (integrableOn_lambdaIntegrand hfin _ _)
    (integrableOn_lambdaIntegrand hfin _ _)]
  rw [show (1 / 2 : ℝ) ^ (b - 2) * Λ.real (Icc 0 1) =
    ∫ x in Icc (0 : ℝ) 1, (1 / 2 : ℝ) ^ (b - 2) ∂Λ by rw [setIntegral_const, smul_eq_mul, mul_comm]]
  refine setIntegral_mono_on (integrableOn_const hfin)
    ((integrableOn_lambdaIntegrand hfin _ _).add (integrableOn_lambdaIntegrand hfin _ _))
    measurableSet_Icc fun x hx => ?_
  obtain ⟨h0, h1⟩ := hx
  simp only [pow_zero, one_mul, mul_one]
  rcases le_total (1 / 2 : ℝ) x with hx2 | hx2
  · have := pow_le_pow_left₀ (by norm_num) hx2 (b - 2)
    have := pow_nonneg (by linarith : (0 : ℝ) ≤ 1 - x) (b - 2)
    linarith
  · have := pow_le_pow_left₀ (by norm_num) (by linarith : (1 / 2 : ℝ) ≤ 1 - x) (b - 2)
    have := pow_nonneg h0 (b - 2)
    linarith

theorem lambdaTotalRate_pos (hfin : Λ (Icc 0 1) ≠ ⊤) (hne : Λ (Icc 0 1) ≠ 0) {b : ℕ}
    (hb : 2 ≤ b) : 0 < lambdaTotalRate Λ b := by
  have hmass : 0 < Λ.real (Icc 0 1) := ENNReal.toReal_pos hne hfin
  have hkey := half_pow_mul_le_lambdaRate hfin b
  have hpos : 0 < lambdaRate Λ b 2 + lambdaRate Λ b b :=
    lt_of_lt_of_le (mul_pos (pow_pos (by norm_num) _) hmass) hkey
  have hbound : (lambdaRate Λ b 2 + lambdaRate Λ b b) / 2 ≤ lambdaTotalRate Λ b := by
    unfold lambdaTotalRate
    rcases Nat.eq_or_lt_of_le hb with h | h
    · subst h
      simp
    · have hsub : ({2, b} : Finset ℕ) ⊆ Finset.Icc 2 b := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl <;> simp [Finset.mem_Icc] <;> omega
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fun k =>
        (b.choose k : ℝ) * lambdaRate Λ b k) fun k _ _ =>
          mul_nonneg (Nat.cast_nonneg _) (lambdaRate_nonneg _ _)
      rw [sum_pair (by omega : (2 : ℕ) ≠ b), Nat.choose_self, Nat.cast_one, one_mul] at hle
      have hc : (1 : ℝ) ≤ (b.choose 2 : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.choose_pos (by omega)).ne'
      have h2n := lambdaRate_nonneg (Λ := Λ) b 2
      have hbn := lambdaRate_nonneg (Λ := Λ) b b
      nlinarith
  linarith

theorem lambdaBlockChain_isAbsorbingSet (n : ℕ) :
    (lambdaBlockChain Λ n).jumpChain.IsAbsorbingSet (coalesced n) :=
  RateChain.jumpChain_isAbsorbingSet fun a ha => by
    rw [lambdaBlockChain_rate, lambdaTotalRate_eq_zero (mem_coalesced.1 ha)]

theorem lambdaBlockChain_reaches (hfin : Λ (Icc 0 1) ≠ ⊤) (hne : Λ (Icc 0 1) ≠ 0) (n : ℕ) :
    (lambdaBlockChain Λ n).jumpChain.Reaches (coalesced n) := by
  refine FinChain.reaches_of_rank _ _ (fun k => (k : ℕ)) fun k hk => ?_
  have hk2 : 2 ≤ (k : ℕ) := by
    rw [mem_coalesced, not_le] at hk
    exact hk
  have hpos : 0 < (lambdaBlockChain Λ n).rate k := by
    rw [lambdaBlockChain_rate]
    exact lambdaTotalRate_pos hfin hne hk2
  obtain ⟨j, hjk, hj⟩ : ∃ j, j ≠ k ∧ 0 < (lambdaBlockChain Λ n).Q k j := by
    by_contra h
    simp only [not_exists, not_and, not_lt] at h
    have hs := (lambdaBlockChain Λ n).rate_eq_sum k
    have hle : ∑ y ∈ univ.erase k, (lambdaBlockChain Λ n).Q k y ≤ 0 :=
      Finset.sum_nonpos fun y hy => h y (Finset.ne_of_mem_erase hy)
    linarith
  refine ⟨j, ?_, ?_⟩
  · rw [RateChain.jumpChain_P_of_ne hpos.ne' (Ne.symm hjk)]
    exact div_pos hj hpos
  · rw [lambdaBlockChain_Q, lambdaBlockQ, ite_eq_right hjk, sub_zero, lambdaMergeRate] at hj
    split_ifs at hj with h
    · exact h.2
    · exact absurd hj (lt_irrefl 0)

/-- Source: hobolth_siri_jegousse_bladt2018, sec. 2.4, Thm 2.5, eq. 7–11, p. 11. -/
theorem coalescent_tree_height_moments_lambda_neutral (hfin : Λ (Icc 0 1) ≠ ⊤)
    (hne : Λ (Icc 0 1) ≠ 0) (n : ℕ) (α : Tr (coalesced n) → ℝ) (hα : ∀ x, 0 ≤ α x) :
    (∑ x : Tr (coalesced n), ENNReal.ofReal (α x) *
        ∫⁻ p, (lambdaBlockChain Λ n).timeBefore (coalesced n) p
          ∂(lambdaBlockChain Λ n).jumpHoldLaw x.1 =
      ENNReal.ofReal (α ⬝ᵥ (occ (lambdaBlockChain Λ n) (coalesced n) *ᵥ fun _ => 1))) ∧
    (∑ x : Tr (coalesced n), ENNReal.ofReal (α x) *
        ∫⁻ p, (lambdaBlockChain Λ n).timeBefore (coalesced n) p ^ 2
          ∂(lambdaBlockChain Λ n).jumpHoldLaw x.1 =
      ENNReal.ofReal (2 * (α ⬝ᵥ (occ (lambdaBlockChain Λ n) (coalesced n) *ᵥ
        (diagonal (fun _ => 1) *ᵥ (occ (lambdaBlockChain Λ n) (coalesced n) *ᵥ
          fun _ => 1)))))) := by
  have hA := lambdaBlockChain_isAbsorbingSet (Λ := Λ) n
  have hR := lambdaBlockChain_reaches hfin hne n
  have h1 := phaseType_moment hA hR (r := fun _ => 1) (fun _ => zero_le_one) 1 α hα
  have h2 := phaseType_moment hA hR (r := fun _ => 1) (fun _ => zero_le_one) 2 α hα
  simp only [pow_one] at h1
  rw [momentVec_one] at h1
  rw [momentVec_two, dotProduct_smul, smul_eq_mul] at h2
  exact ⟨h1, h2⟩

/-- Source: hobolth_siri_jegousse_bladt2018, sec. 2.4, Thm 2.5, eq. 7–11, p. 11. -/
theorem coalescent_tree_length_moments_lambda_neutral (hfin : Λ (Icc 0 1) ≠ ⊤)
    (hne : Λ (Icc 0 1) ≠ 0) (n : ℕ) (α : Tr (coalesced n) → ℝ) (hα : ∀ x, 0 ≤ α x) :
    (∑ x : Tr (coalesced n), ENNReal.ofReal (α x) *
        ∫⁻ p, (lambdaBlockChain Λ n).costBefore (coalesced n) (fun b => ((b : ℕ) : ℝ)) p
          ∂(lambdaBlockChain Λ n).jumpHoldLaw x.1 =
      ENNReal.ofReal (α ⬝ᵥ (occ (lambdaBlockChain Λ n) (coalesced n) *ᵥ
        fun b => ((b.1 : ℕ) : ℝ)))) ∧
    (∑ x : Tr (coalesced n), ENNReal.ofReal (α x) *
        ∫⁻ p, (lambdaBlockChain Λ n).costBefore (coalesced n) (fun b => ((b : ℕ) : ℝ)) p ^ 2
          ∂(lambdaBlockChain Λ n).jumpHoldLaw x.1 =
      ENNReal.ofReal (2 * (α ⬝ᵥ (occ (lambdaBlockChain Λ n) (coalesced n) *ᵥ
        (diagonal (fun b => ((b.1 : ℕ) : ℝ)) *ᵥ (occ (lambdaBlockChain Λ n) (coalesced n) *ᵥ
          fun b => ((b.1 : ℕ) : ℝ))))))) := by
  have hA := lambdaBlockChain_isAbsorbingSet (Λ := Λ) n
  have hR := lambdaBlockChain_reaches hfin hne n
  have hr : ∀ b : Fin (n + 1), 0 ≤ ((b : ℕ) : ℝ) := fun b => Nat.cast_nonneg _
  have h1 := phaseType_moment hA hR hr 1 α hα
  have h2 := phaseType_moment hA hR hr 2 α hα
  simp only [pow_one] at h1
  rw [momentVec_one] at h1
  rw [momentVec_two, dotProduct_smul, smul_eq_mul] at h2
  exact ⟨h1, h2⟩

theorem coalescent_tree_height_moment_lambda_neutral (hfin : Λ (Icc 0 1) ≠ ⊤)
    (hne : Λ (Icc 0 1) ≠ 0) (n m : ℕ) (α : Tr (coalesced n) → ℝ) (hα : ∀ x, 0 ≤ α x) :
    ∑ x : Tr (coalesced n), ENNReal.ofReal (α x) *
        ∫⁻ p, (lambdaBlockChain Λ n).timeBefore (coalesced n) p ^ m
          ∂(lambdaBlockChain Λ n).jumpHoldLaw x.1 =
      ENNReal.ofReal (α ⬝ᵥ momentVec (lambdaBlockChain Λ n) (coalesced n) (fun _ => 1) m) :=
  phaseType_moment (lambdaBlockChain_isAbsorbingSet n) (lambdaBlockChain_reaches hfin hne n)
    (fun _ => zero_le_one) m α hα

theorem coalescent_tree_length_moment_lambda_neutral (hfin : Λ (Icc 0 1) ≠ ⊤)
    (hne : Λ (Icc 0 1) ≠ 0) (n m : ℕ) (α : Tr (coalesced n) → ℝ) (hα : ∀ x, 0 ≤ α x) :
    ∑ x : Tr (coalesced n), ENNReal.ofReal (α x) *
        ∫⁻ p, (lambdaBlockChain Λ n).costBefore (coalesced n) (fun b => ((b : ℕ) : ℝ)) p ^ m
          ∂(lambdaBlockChain Λ n).jumpHoldLaw x.1 =
      ENNReal.ofReal (α ⬝ᵥ momentVec (lambdaBlockChain Λ n) (coalesced n)
        (fun b => ((b : ℕ) : ℝ)) m) :=
  phaseType_moment (lambdaBlockChain_isAbsorbingSet n) (lambdaBlockChain_reaches hfin hne n)
    (fun _ => Nat.cast_nonneg _) m α hα

theorem coalescent_tree_height_length_cross_moment_lambda_neutral
    (hfin : Λ (Icc 0 1) ≠ ⊤) (hne : Λ (Icc 0 1) ≠ 0) (n : ℕ) (x : Tr (coalesced n)) :
    let U := occ (lambdaBlockChain Λ n) (coalesced n)
    let r : Tr (coalesced n) → ℝ := fun _ => 1
    let s : Tr (coalesced n) → ℝ := fun b => ((b.1 : ℕ) : ℝ)
    ∫⁻ p, (lambdaBlockChain Λ n).timeBefore (coalesced n) p *
        (lambdaBlockChain Λ n).costBefore (coalesced n) (fun b => ((b : ℕ) : ℝ)) p
          ∂(lambdaBlockChain Λ n).jumpHoldLaw x.1 =
      ENNReal.ofReal ((U *ᵥ (diagonal r *ᵥ (U *ᵥ s))) x + (U *ᵥ (diagonal s *ᵥ (U *ᵥ r))) x) :=
  phaseType_cross_moment (lambdaBlockChain_isAbsorbingSet n)
    (lambdaBlockChain_reaches hfin hne n) (fun _ => zero_le_one) (fun _ => Nat.cast_nonneg _) x

end Rhone.Coalescent
