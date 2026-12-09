/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.MohleSagitov.RankedCentralLimit

/-! # A weakly convergent subsequence of the ranked offspring measures -/

@[expose] public section

noncomputable section
namespace Rhone.Coalescent.MohleSagitov.XiExpansion

open MeasureTheory Finset Filter Topology
open Rhone.Coalescent Rhone.MarkovChain
open scoped ENNReal NNReal

section Sequence

variable {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)]

/-- Source: mohle_sagitov1999_preprint, Thm. 2.1, p. 5. -/
theorem exists_subseq_weak_limit_central_moments (M : ∀ N, CanningsModel N (Ω N))
    (c : ℕ → ℝ) (hc : ∀ᶠ N in atTop, 0 < c N)
    (hordered : ∀ (r : ℕ) (b : Fin r → ℕ), 0 < r → (∀ i, 2 ≤ b i) → Antitone b →
      ∃ L : ℝ, Tendsto (fun N => (M N).canonicalFactorialMoment b /
        (c N * (N : ℝ) ^ ((∑ i, b i) - r))) atTop (𝓝 L)) :
    ∃ (ν : Measure RankedSimplex) (φ : ℕ → ℕ), IsFiniteMeasure ν ∧ StrictMono φ ∧
      ∃ L : ℕ → ℝ,
      (∀ k, 2 ≤ k → Tendsto (fun N => (M N).canonicalFactorialMoment (fun _ : Fin 1 => k) /
        (c N * (N : ℝ) ^ (k - 1))) atTop (𝓝 (L k))) ∧
      (∀ k, 2 ≤ k → ∫ x, rankedSimplexCentralPower k x ∂ν = L k) ∧
      ∀ f : RankedSimplex → ℝ, Continuous f →
        Tendsto (fun n => ∫ x, f x ∂rankedOffspringMeasureSeq M c (φ n)) atTop
          (𝓝 (∫ x, f x ∂ν)) := by
  have key : ∀ k, 2 ≤ k → ∃ L : ℝ, Tendsto (fun N => (M N).canonicalFactorialMoment
      (fun _ : Fin 1 => k) / (c N * (N : ℝ) ^ (k - 1))) atTop (𝓝 L) ∧
      Tendsto (fun N => ∫ x, rankedSimplexCentralPower k x ∂rankedOffspringMeasureSeq M c N)
        atTop (𝓝 L) := fun k hk => tendsto_rankedCentral_moment M c hc hordered k hk
  choose! L hL1 hL2 using key
  set W := rankedOffspringMeasureSeq M c with hW
  have hm : ∀ N, ∫ x, rankedSimplexCentralPower 2 x ∂W N = (W N).real Set.univ := by
    intro N
    simp [rankedSimplexCentralPower_two]
  have hmt : Tendsto (fun N => (W N).real Set.univ) atTop (𝓝 (L 2)) :=
    (hL2 2 le_rfl).congr hm
  by_cases h0 : L 2 = 0
  · refine ⟨0, id, inferInstance, strictMono_id, L, hL1, fun k hk => ?_, fun f hf => ?_⟩
    · have hz : Tendsto (fun N => ∫ x, rankedSimplexCentralPower k x ∂W N) atTop (𝓝 0) := by
        rw [h0] at hmt
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmt
          (fun N => (integral_central_mem_Icc (W N) hk).1)
          (fun N => (integral_central_mem_Icc (W N) hk).2)
      rw [tendsto_nhds_unique (hL2 k hk) hz]
      simp
    · let g : BoundedContinuousFunction RankedSimplex ℝ := BoundedContinuousFunction.mkOfCompact
        ⟨f, hf⟩
      have hb : ∀ N, ‖∫ x, f x ∂W N‖ ≤ ‖g‖ * (W N).real Set.univ := fun N =>
        norm_integral_le_of_norm_le_const
          (Filter.Eventually.of_forall fun x => g.norm_coe_le_norm x)
      have hz : Tendsto (fun N => ∫ x, f x ∂W N) atTop (𝓝 0) := by
        rw [h0] at hmt
        have := hmt.const_mul ‖g‖
        rw [mul_zero] at this
        exact squeeze_zero_norm hb this
      simpa using hz
  · have hpos : 0 < L 2 :=
      lt_of_le_of_ne (ge_of_tendsto' hmt fun N => measureReal_nonneg) (Ne.symm h0)
    let μ : ℕ → ProbabilityMeasure RankedSimplex := fun N =>
      FiniteMeasure.normalize (⟨W N, inferInstance⟩ : FiniteMeasure RankedSimplex)
    have hev : ∀ᶠ N in atTop, 0 < (W N).real Set.univ := hmt.eventually (lt_mem_nhds hpos)
    obtain ⟨ν, φ, hφ, hμν, hμc⟩ := rankedSimplex_probability_subsequence_central μ
    have hμ : ∀ k, 2 ≤ k → Tendsto (fun N => ∫ x, rankedSimplexCentralPower k x
        ∂(μ N : Measure RankedSimplex)) atTop (𝓝 (L k / L 2)) := by
      intro k hk
      have h := (hmt.inv₀ h0).mul (hL2 k hk)
      rw [inv_mul_eq_div] at h
      refine h.congr' ?_
      filter_upwards [hev] with N hN
      rw [integral_normalize (W N) hN]
    refine ⟨(L 2).toNNReal • (ν : Measure RankedSimplex), φ, inferInstance, hφ, L, hL1,
      fun k hk => ?_, fun f hf => ?_⟩
    · have := tendsto_nhds_unique (hμc k hk) ((hμ k hk).comp hφ.tendsto_atTop)
      rw [integral_smul_nnreal_measure, this, NNReal.smul_def, Real.coe_toNNReal _ hpos.le,
        smul_eq_mul]
      field_simp
    · have hν := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμν)
        (BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩)
      have h2 := (hmt.comp hφ.tendsto_atTop).mul hν
      rw [integral_smul_nnreal_measure, NNReal.smul_def, Real.coe_toNNReal _ hpos.le,
        smul_eq_mul]
      refine h2.congr' ?_
      filter_upwards [hφ.tendsto_atTop.eventually hev] with n hn
      simp only [Function.comp]
      have h3 : ∫ x, f x ∂(μ (φ n) : Measure RankedSimplex) =
          ((W (φ n)).real Set.univ)⁻¹ * ∫ x, f x ∂W (φ n) := integral_normalize (W (φ n)) hn f
      change (W (φ n)).real Set.univ * ∫ x, f x ∂(μ (φ n) : Measure RankedSimplex) = _
      rw [h3]
      field_simp

end Sequence

end Rhone.Coalescent.MohleSagitov.XiExpansion
