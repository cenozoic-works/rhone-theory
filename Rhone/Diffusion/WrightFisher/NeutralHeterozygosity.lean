/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.Mutation.Diversity
public import Rhone.Diffusion.WrightFisher.NeutralMarkov
public import Rhone.Diffusion.WrightFisherPathLimit
public import Rhone.MarkovChain.DriftHeterozygosity

/-! # Neutral Wright–Fisher diffusion heterozygosity on the gene-copy clock

The generator is `x * (1 - x) / 2` times the second derivative. The finite
Wright–Fisher comparison uses the path limit's gene-copy clock. With `M`
copies, `k` generations correspond to diffusion time `k / M`.
-/

@[expose] public section
namespace Rhone.Diffusion

open MeasureTheory Polynomial
open scoped NNReal

/-- Heterozygosity of two independent draws at allele frequency `x`. -/
noncomputable def neutralHeterozygosity (x : ℝ) : ℝ := 2 * x * (1 - x)

/-- The observable is an eigenfunction of the half-normalized neutral generator. -/
theorem wfGenerator_neutralHeterozygosity (x : ℝ) :
    wfGenerator neutralHeterozygosity x = -neutralHeterozygosity x := by
  let p : ℝ[X] := Polynomial.C 2 * (Polynomial.X - Polynomial.X ^ 2)
  have he : (fun y => p.eval y) = neutralHeterozygosity := by
    funext y
    simp [p, neutralHeterozygosity]
    ring
  rw [← he, wfGenerator_eval]
  simp [p, Polynomial.derivative_mul]
  ring

/-- The actual neutral path law has exponential heterozygosity decay. -/
theorem IsWrightFisherDiffusionLaw.integral_neutralHeterozygosity {x : ℝ}
    {P : Measure C(ℝ≥0, ℝ)} (hP : IsWrightFisherDiffusionLaw x P) (t : ℝ≥0) :
    (∫ w, neutralHeterozygosity (w t) ∂P) =
      Real.exp (-(t : ℝ)) * neutralHeterozygosity x := by
  have h0 := isWrightFisherDiffusionLaw_iff_selectionMutation_zero.mp hP
  have hm : (∫ w, w t * (1 - w t) ∂P) = x * (1 - x) * Real.exp (-(t : ℝ)) := by
    simpa using h0.mutation_diversity le_rfl le_rfl hP.start_mem t
  simp only [neutralHeterozygosity, mul_assoc]
  rw [integral_const_mul, hm]
  ring

/-- The time `k / M` reads the actual `k`th generation in the interpolated path. -/
theorem rescaledPath_gene_copy_step (a : ℕ → ℝ) {M : ℕ} (hM : 0 < M) (k : ℕ) :
    rescaledPath (M : ℝ) a ((k : ℝ≥0) / (M : ℝ≥0)) = a k := by
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  simp only [rescaledPath_apply, NNReal.coe_div, NNReal.coe_natCast]
  rw [mul_comm (M : ℝ), div_mul_cancel₀ _ hMr, interpolate_natCast]

/-- At a common gene-copy time the finite factor is strictly below the diffusion factor. -/
theorem wf_finite_heterozygosity_factor_pow_lt_exp {M k : ℕ}
    (hM : 0 < M) (hk : 0 < k) :
    (1 - 1 / (M : ℝ)) ^ k < Real.exp (-(k : ℝ) / (M : ℝ)) := by
  have hMr : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have h1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M from hM)
  have hn : 0 ≤ 1 - 1 / (M : ℝ) := sub_nonneg.mpr ((div_le_one hMr).2 h1)
  have hbase : 1 - 1 / (M : ℝ) < Real.exp (-(1 / (M : ℝ))) :=
    Real.one_sub_lt_exp_neg (ne_of_gt (one_div_pos.mpr hMr))
  rw [show -(k : ℝ) / (M : ℝ) = (k : ℝ) * (-(1 / (M : ℝ))) by ring, Real.exp_nat_mul]
  exact pow_lt_pow_left₀ hbase hn hk.ne'

/-- The two actual models started at the same interior count give distinct expectations. -/
theorem wf_finite_expectIter_het_lt_diffusion {M k : ℕ} (hM : 0 < M) (hk : 0 < k)
    (i : Fin (M + 1)) (hi : 0 < (i : ℕ)) (hiM : (i : ℕ) < M)
    {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherDiffusionLaw (((i : ℕ) : ℝ) / M) P) :
    (MarkovChain.wf M).expectIter k (fun j => MarkovChain.het M j) i <
      ∫ w, neutralHeterozygosity (w ((k : ℝ≥0) / (M : ℝ≥0))) ∂P := by
  rw [MarkovChain.wf_expectIter_het, hP.integral_neutralHeterozygosity]
  have hMr : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hi' : (0 : ℝ) < ((i : ℕ) : ℝ) := by exact_mod_cast hi
  have hiM' : ((i : ℕ) : ℝ) < (M : ℝ) := by exact_mod_cast hiM
  have hH : 0 < MarkovChain.het M i := by
    unfold MarkovChain.het
    exact mul_pos (mul_pos (by norm_num) (div_pos hi' hMr))
      (sub_pos.mpr ((div_lt_one hMr).2 hiM'))
  simpa only [neutralHeterozygosity, MarkovChain.het, NNReal.coe_div, NNReal.coe_natCast,
    neg_div] using mul_lt_mul_of_pos_right (wf_finite_heterozygosity_factor_pow_lt_exp hM hk) hH

/-- One diploid generation is time `1 / (2 * N)` in the path limit's clock. -/
theorem IsWrightFisherDiffusionLaw.neutralHeterozygosity_one_generation_gt_literal {x : ℝ}
    {P : Measure C(ℝ≥0, ℝ)} (hP : IsWrightFisherDiffusionLaw x P)
    {N : ℕ} (hN : 0 < N) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    (1 - 1 / ((2 * N : ℕ) : ℝ)) * neutralHeterozygosity x <
      ∫ w, neutralHeterozygosity (w (1 / ((2 * N : ℕ) : ℝ≥0))) ∂P := by
  rw [hP.integral_neutralHeterozygosity]
  have hM : 0 < 2 * N := by omega
  have hH : 0 < neutralHeterozygosity x :=
    mul_pos (mul_pos (by norm_num) hx.1) (sub_pos.mpr hx.2)
  simpa only [pow_one, Nat.cast_one, NNReal.coe_div, NNReal.coe_one, NNReal.coe_natCast,
    neg_div] using mul_lt_mul_of_pos_right (wf_finite_heterozygosity_factor_pow_lt_exp hM
      Nat.one_pos) hH

/-- At initial frequency one half, the one-diploid-generation value exceeds one quarter. -/
theorem wf_neutral_heterozygosity_literal_counterexample :
    ∃ P : Measure C(ℝ≥0, ℝ), IsWrightFisherDiffusionLaw (1 / 2) P ∧
      (1 / 4 : ℝ) < ∫ w, neutralHeterozygosity (w (1 / 2)) ∂P := by
  have hx : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  obtain ⟨P, hP⟩ := wrightFisherDiffusionLaw_exists (x := 1 / 2) ⟨hx.1.le, hx.2.le⟩
  refine ⟨P, hP, ?_⟩
  have h := hP.neutralHeterozygosity_one_generation_gt_literal (N := 1) Nat.one_pos hx
  norm_num [neutralHeterozygosity] at h ⊢
  exact h

end Rhone.Diffusion
