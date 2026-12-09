/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.FrequencyDependentMoran.PayoffModel

/-!
# Stochastic admissible payoff Moran kernels -/

@[expose] public section

namespace Rhone.Diffusion

open MarkovChain

theorem moranPayoffKernel_isStochastic {w a b c d : ℝ}
    (h : moranPayoffAdmissible w a b c d) (N : ℕ) :
    (moranPayoffKernel w a b c d N).IsStochastic := by
  by_cases hN : 3 ≤ N
  · rw [moranPayoffKernel, ite_eq_left hN]
    have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hNm : (0 : ℝ) < (N : ℝ) - 1 := by
      have : (3 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    have hA (i : ℕ) : moranExcludedFitnessA w a b N i =
        ((1 - w + w * a) * ((i : ℝ) - 1) +
          (1 - w + w * b) * ((N : ℝ) - i)) / ((N : ℝ) - 1) := by
      unfold moranExcludedFitnessA moranExcludedPayoffA
      field_simp
      ring
    have hB (i : ℕ) : moranExcludedFitnessB w c d N i =
        ((1 - w + w * c) * (i : ℝ) +
          (1 - w + w * d) * ((N : ℝ) - i - 1)) / ((N : ℝ) - 1) := by
      unfold moranExcludedFitnessB moranExcludedPayoffB
      field_simp
      ring
    have hup0 : moranPayoffUp w a b c d N 0 = 0 := by simp [moranPayoffUp]
    have hdown0 : moranPayoffDown w a b c d N 0 = 0 := by simp [moranPayoffDown]
    have hupN : moranPayoffUp w a b c d N N = 0 := by simp [moranPayoffUp]
    have hdownN : moranPayoffDown w a b c d N N = 0 := by simp [moranPayoffDown]
    have hprob (i : ℕ) (hi : i ≤ N) :
        0 ≤ moranPayoffUp w a b c d N i ∧
        0 ≤ moranPayoffDown w a b c d N i ∧
        moranPayoffUp w a b c d N i + moranPayoffDown w a b c d N i ≤ 1 := by
      by_cases hi0 : i = 0
      · subst i
        rw [hup0, hdown0]
        norm_num
      by_cases hiN : i = N
      · subst i
        rw [hupN, hdownN]
        norm_num
      have hip : (0 : ℝ) < i := by exact_mod_cast (show 0 < i by omega)
      have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i by omega)
      have hiNr : (i : ℝ) < N := by exact_mod_cast (show i < N by omega)
      have hiN1 : (i : ℝ) + 1 ≤ N := by exact_mod_cast (show i + 1 ≤ N by omega)
      have hfa : 0 ≤ moranExcludedFitnessA w a b N i := by
        rw [hA]
        exact div_nonneg (add_nonneg
          (mul_nonneg h.2.1.le (by linarith))
          (mul_nonneg h.2.2.2.1 (by linarith))) hNm.le
      have hfb : 0 ≤ moranExcludedFitnessB w c d N i := by
        rw [hB]
        exact div_nonneg (add_nonneg
          (mul_nonneg h.2.2.2.2 hip.le)
          (mul_nonneg h.2.2.1.le (by linarith))) hNm.le
      have hQ : 0 < moranTotalFitness w a b c d N i := by
        unfold moranTotalFitness
        rcases le_or_gt 2 i with hi2 | hi2
        · have hi2r : (2 : ℝ) ≤ i := by exact_mod_cast hi2
          have hfaPos : 0 < moranExcludedFitnessA w a b N i := by
            rw [hA]
            exact div_pos (add_pos_of_pos_of_nonneg
              (mul_pos h.2.1 (by linarith))
              (mul_nonneg h.2.2.2.1 (by linarith))) hNm
          exact add_pos_of_pos_of_nonneg (mul_pos hip hfaPos)
            (mul_nonneg (by linarith) hfb)
        · have hiEq : i = 1 := by omega
          have hfbPos : 0 < moranExcludedFitnessB w c d N i := by
            rw [hB]
            have hNr : (3 : ℝ) ≤ N := by exact_mod_cast hN
            have hir : (i : ℝ) = 1 := by exact_mod_cast hiEq
            exact div_pos (add_pos_of_nonneg_of_pos
              (mul_nonneg h.2.2.2.2 hip.le)
              (mul_pos h.2.2.1 (by linarith))) hNm
          exact add_pos_of_nonneg_of_pos (mul_nonneg hip.le hfa)
            (mul_pos (by linarith) hfbPos)
      have hden : 0 < (N : ℝ) * moranTotalFitness w a b c d N i := mul_pos hNp hQ
      refine ⟨?_, ?_, ?_⟩
      · exact div_nonneg (mul_nonneg (mul_nonneg hfa hip.le) (by linarith)) hden.le
      · exact div_nonneg (mul_nonneg (mul_nonneg hfb hip.le) (by linarith)) hden.le
      · unfold moranPayoffUp moranPayoffDown
        rw [← add_div, div_le_one hden]
        unfold moranTotalFitness
        nlinarith [mul_nonneg hfa (sq_nonneg (i : ℝ)),
          mul_nonneg hfb (sq_nonneg ((N : ℝ) - i))]
    refine ⟨fun i j => ?_, fun i => ?_⟩
    · obtain ⟨hu, hd, hs⟩ := hprob i (Nat.lt_succ_iff.mp i.2)
      simp only [moranPayoffSourceRow, moranPayoffStay]
      split_ifs <;> linarith
    · have hi : (i : ℕ) ≤ N := Nat.lt_succ_iff.mp i.2
      rw [Fin.sum_univ_eq_sum_range (fun j => moranPayoffSourceRow w a b c d N i j)]
      simp only [moranPayoffSourceRow, Finset.sum_add_distrib]
      rw [Finset.sum_ite_eq' (Finset.range (N + 1)) (i : ℕ),
        Finset.sum_ite_eq' (Finset.range (N + 1)) ((i : ℕ) + 1)]
      have himem : (i : ℕ) ∈ Finset.range (N + 1) := Finset.mem_range.mpr i.2
      have hdsum : (∑ j ∈ Finset.range (N + 1),
          if (i : ℕ) = j + 1 then moranPayoffDown w a b c d N i else 0) =
            moranPayoffDown w a b c d N i := by
        rcases Nat.eq_zero_or_pos (i : ℕ) with hiz | hiz
        · simp [hiz, hdown0]
        · rw [Finset.sum_eq_single ((i : ℕ) - 1)]
          · simp [Nat.sub_add_cancel hiz]
          · intro j _ hj
            have : ¬ (i : ℕ) = j + 1 := by omega
            simp [this]
          · intro hnmem
            exact absurd (Finset.mem_range.mpr (by omega)) hnmem
      rw [hdsum]
      rcases lt_or_ge (i : ℕ) N with hiLt | hiGe
      · have humem : (i : ℕ) + 1 ∈ Finset.range (N + 1) :=
          Finset.mem_range.mpr (by omega)
        simp only [himem, humem, ite_true, moranPayoffStay]
        ring
      · have hiEq : (i : ℕ) = N := by omega
        simp only [hiEq, hupN, moranPayoffStay]
        simp
  · rw [moranPayoffKernel, ite_eq_right hN]
    exact moran_isStochastic (by norm_num) N

noncomputable def moranPayoffChain (w a b c d : ℝ)
    (h : moranPayoffAdmissible w a b c d) (N : ℕ) :
    FinChain (Fin (N + 1)) :=
  (moranPayoffKernel w a b c d N).toFinChain
    (moranPayoffKernel_isStochastic h N)

end Rhone.Diffusion
