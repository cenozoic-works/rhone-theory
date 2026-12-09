/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.MohleSagitov.RankedCentralMoment
public import Rhone.Coalescent.MohleSagitov.RankedSimplexWeakLimits

/-! # The central-power limits of a Cannings sequence are the moments of one finite measure -/

@[expose] public section

noncomputable section
namespace Rhone.Coalescent.MohleSagitov.XiExpansion

open MeasureTheory Finset Filter Topology
open Rhone.Coalescent Rhone.MarkovChain
open scoped ENNReal NNReal

instance : Nonempty RankedSimplex := ⟨zeroSimplex⟩

theorem rankedSimplexCentralPower_le_one (x : RankedSimplex) {k : ℕ} (hk : 2 ≤ k) :
    rankedSimplexCentralPower k x ≤ 1 := by
  by_cases h2 : k = 2
  · subst h2
    exact (rankedSimplexCentralPower_two x).le
  · exact (rankedSimplexCentralPower_le_first x (by omega)).trans
      (rankedSimplex_coord_mem_Icc x 0).2

section Sequence

variable {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)]

instance rankedOffspringMeasureSeq_isFinite (M : ∀ N, CanningsModel N (Ω N)) (c : ℕ → ℝ) (N : ℕ) :
    IsFiniteMeasure (rankedOffspringMeasureSeq M c N) := by
  unfold rankedOffspringMeasureSeq
  split_ifs <;> infer_instance

theorem integral_central_mem_Icc (μ : Measure RankedSimplex) [IsFiniteMeasure μ] {k : ℕ}
    (hk : 2 ≤ k) :
    0 ≤ ∫ x, rankedSimplexCentralPower k x ∂μ ∧
      ∫ x, rankedSimplexCentralPower k x ∂μ ≤ μ.real Set.univ := by
  have hi : Integrable (rankedSimplexCentralPower k) μ :=
    (BoundedContinuousFunction.mkOfCompact
      ⟨_, continuous_rankedSimplexCentralPower hk⟩).integrable _
  refine ⟨integral_nonneg (rankedSimplexCentralPower_nonneg · k), ?_⟩
  calc ∫ x, rankedSimplexCentralPower k x ∂μ ≤ ∫ _x, (1 : ℝ) ∂μ :=
        integral_mono hi (integrable_const _) fun x => rankedSimplexCentralPower_le_one x hk
    _ = μ.real Set.univ := by simp

theorem integral_normalize (μ : Measure RankedSimplex) [IsFiniteMeasure μ]
    (hμ : 0 < μ.real Set.univ) (f : RankedSimplex → ℝ) :
    ∫ x, f x ∂(FiniteMeasure.normalize (⟨μ, inferInstance⟩ : FiniteMeasure RankedSimplex) :
      Measure RankedSimplex) = (μ.real Set.univ)⁻¹ * ∫ x, f x ∂μ := by
  let ν : FiniteMeasure RankedSimplex := ⟨μ, inferInstance⟩
  have hν : ν ≠ 0 := by
    intro h
    have h2 : (ν : Measure RankedSimplex) = 0 := by rw [h]; rfl
    have h3 : μ = 0 := h2
    rw [h3] at hμ
    simp at hμ
  have hm : (ν.mass : ℝ) = μ.real Set.univ := by
    simp [FiniteMeasure.mass, ν, measureReal_def, ENNReal.coe_toNNReal_eq_toReal]
  rw [ν.toMeasure_normalize_eq_of_nonzero hν, integral_smul_nnreal_measure]
  simp only [NNReal.smul_def, smul_eq_mul, NNReal.coe_inv, hm]
  rfl

/-- Source: mohle_sagitov1999_preprint, Thm. 2.1, p. 5. -/
theorem exists_finiteMeasure_central_moments (M : ∀ N, CanningsModel N (Ω N)) (c : ℕ → ℝ)
    (hc : ∀ᶠ N in atTop, 0 < c N)
    (hordered : ∀ (r : ℕ) (b : Fin r → ℕ), 0 < r → (∀ i, 2 ≤ b i) → Antitone b →
      ∃ L : ℝ, Tendsto (fun N => (M N).canonicalFactorialMoment b /
        (c N * (N : ℝ) ^ ((∑ i, b i) - r))) atTop (𝓝 L)) :
    ∃ ν : Measure RankedSimplex, IsFiniteMeasure ν ∧ ∃ L : ℕ → ℝ,
      (∀ k, 2 ≤ k → Tendsto (fun N => (M N).canonicalFactorialMoment (fun _ : Fin 1 => k) /
        (c N * (N : ℝ) ^ (k - 1))) atTop (𝓝 (L k))) ∧
      ∀ k, 2 ≤ k → ∫ x, rankedSimplexCentralPower k x ∂ν = L k := by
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
  · refine ⟨0, inferInstance, L, hL1, fun k hk => ?_⟩
    have hz : Tendsto (fun N => ∫ x, rankedSimplexCentralPower k x ∂W N) atTop (𝓝 0) := by
      rw [h0] at hmt
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmt
        (fun N => (integral_central_mem_Icc (W N) hk).1)
        (fun N => (integral_central_mem_Icc (W N) hk).2)
    rw [tendsto_nhds_unique (hL2 k hk) hz]
    simp
  · have hpos : 0 < L 2 :=
      lt_of_le_of_ne (ge_of_tendsto' hmt fun N => measureReal_nonneg) (Ne.symm h0)
    let μ : ℕ → ProbabilityMeasure RankedSimplex := fun N =>
      FiniteMeasure.normalize (⟨W N, inferInstance⟩ : FiniteMeasure RankedSimplex)
    have hev : ∀ᶠ N in atTop, 0 < (W N).real Set.univ := hmt.eventually (lt_mem_nhds hpos)
    have hμ : ∀ k, 2 ≤ k → Tendsto (fun N => ∫ x, rankedSimplexCentralPower k x
        ∂(μ N : Measure RankedSimplex)) atTop (𝓝 (L k / L 2)) := by
      intro k hk
      have h := (hmt.inv₀ h0).mul (hL2 k hk)
      rw [inv_mul_eq_div] at h
      refine h.congr' ?_
      filter_upwards [hev] with N hN
      rw [integral_normalize (W N) hN]
    obtain ⟨ν, hν⟩ := rankedSimplex_central_moments_represented_of_tendsto μ (fun k => L k / L 2) hμ
    refine ⟨(L 2).toNNReal • (ν : Measure RankedSimplex), inferInstance, L, hL1, fun k hk => ?_⟩
    rw [integral_smul_nnreal_measure, hν k hk, NNReal.smul_def, Real.coe_toNNReal _ hpos.le,
      smul_eq_mul]
    field_simp

end Sequence

end Rhone.Coalescent.MohleSagitov.XiExpansion
