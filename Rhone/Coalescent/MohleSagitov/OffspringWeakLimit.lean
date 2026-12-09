/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.MohleSagitov.CrossMass

/-! # Weak convergence of tilted offspring measures on the finite simplex -/

@[expose] public section

namespace Rhone.Coalescent.MohleSagitov

open MeasureTheory Finset Filter Topology Rhone.MarkovChain
open scoped NNReal

/-- Source: mohle_sagitov2001, Lemma 3.1, pp. 1553–1554. -/
theorem tendsto_finiteSimplex_of_tendsto_monomial {r : ℕ}
    (W : ℕ → FiniteMeasure (FiniteCoalescentSimplex r))
    (F : FiniteMeasure (FiniteCoalescentSimplex r))
    (h : ∀ m : Fin r → ℕ, Tendsto
      (fun N => ∫ x, simplexMonomial m x ∂(W N : Measure (FiniteCoalescentSimplex r)))
      atTop (𝓝 (∫ x, simplexMonomial m x ∂(F : Measure (FiniteCoalescentSimplex r))))) :
    Tendsto W atTop (𝓝 F) := by
  have hzero : simplexMonomial (fun _ : Fin r => 0) = fun _ => 1 := by
    funext x
    simp [simplexMonomial]
  have hmass : Tendsto (fun N => ((W N).mass : ℝ)) atTop (𝓝 (F.mass : ℝ)) := by
    simpa only [hzero, integral_const, smul_eq_mul, mul_one,
      finiteSimplex_real_mass] using h (fun _ => 0)
  let C : ℝ≥0 := (|(F.mass : ℝ)| + 1).toNNReal
  have hC : ∀ᶠ N in atTop, (W N).mass ≤ C := by
    have hlt : (F.mass : ℝ) < |(F.mass : ℝ)| + 1 := by linarith [le_abs_self (F.mass : ℝ)]
    filter_upwards [hmass.eventually (eventually_lt_nhds hlt)] with N hN
    apply NNReal.coe_le_coe.mp
    rw [Real.coe_toNNReal _ (by positivity)]
    exact hN.le
  have hcompact := isCompact_setOfPred_finiteMeasure_le_of_compactSpace
    (FiniteCoalescentSimplex r) C
  apply hcompact.tendsto_nhds_of_unique_mapClusterPt hC
  intro μ _ hμ
  apply FiniteMeasure.toMeasure_injective
  apply simplex_measure_eq_of_monomials
  intro m
  have hc := FiniteMeasure.continuous_integral_continuousMap
    (⟨simplexMonomial m, continuous_simplexMonomial m⟩ : C(FiniteCoalescentSimplex r, ℝ))
  have ht : Tendsto (fun ρ : FiniteMeasure (FiniteCoalescentSimplex r) =>
    ∫ x, simplexMonomial m x ∂(ρ : Measure (FiniteCoalescentSimplex r)))
    (Filter.map W atTop)
    (𝓝 (∫ x, simplexMonomial m x ∂(F : Measure (FiniteCoalescentSimplex r)))) := by
    rw [tendsto_map'_iff]
    exact h m
  exact eq_of_nhds_neBot (hμ.map hc.continuousAt ht)

/-- Source: mohle_sagitov2001, Lemma 3.1, eq. (21), pp. 1552–1554. -/
theorem tendsto_offspringSimplexMeasureSequence_of_representation
    {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)]
    (M : ∀ N, CanningsModel N (Ω N)) (r : ℕ) (c : ℕ → ℝ)
    (hc : ∀ᶠ N in atTop, 0 < c N) (F : FiniteMeasure (FiniteCoalescentSimplex r))
    (hF : CentralMomentRepresentation M r c F) :
    Tendsto (offspringSimplexMeasureSequence M r c) atTop (𝓝 F) := by
  apply tendsto_finiteSimplex_of_tendsto_monomial
  have hB := offspringSimplexMeasureSequence_mass_tendsto M r c hc hF.mass_tendsto
  intro m
  apply offspringSimplexMeasureSequence_moment_tendsto M r c hc m hB
  have he (i : Fin r) : (m i + 2) - 2 = m i := by omega
  have hpow : (∑ i, (m i + 2)) - r = (∑ i, m i) + r := by
    simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  simpa only [he, hpow] using hF.2 (fun i => m i + 2) (fun _ => by omega)

/-- Source: mohle_sagitov2001, Lemma 3.1, eq. (21), pp. 1552–1554. -/
theorem canonicalFactorialMoment_pairVector_tendsto_of_offspringSimplexMeasureSequence
    {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)]
    (M : ∀ N, CanningsModel N (Ω N)) (r : ℕ) (c : ℕ → ℝ)
    (hc : ∀ᶠ N in atTop, 0 < c N) {F : FiniteMeasure (FiniteCoalescentSimplex r)}
    (hF : Tendsto (offspringSimplexMeasureSequence M r c) atTop (𝓝 F)) :
    Tendsto (fun N => (M N).canonicalFactorialMoment (fun _ : Fin r => 2) /
      (c N * (N : ℝ) ^ r)) atTop (𝓝 (F.mass : ℝ)) := by
  have hmass : Tendsto (fun N => ((offspringSimplexMeasureSequence M r c N).mass : ℝ))
      atTop (𝓝 (F.mass : ℝ)) :=
    NNReal.continuous_coe.continuousAt.tendsto.comp hF.mass
  apply hmass.congr'
  filter_upwards [offspringSimplexMeasureSequence_coe_eventually M r c, hc] with N hN hcN
  obtain ⟨hr, hpos, heq⟩ := hN
  rw [finiteSimplex_real_mass, heq, offspringSimplexMeasure_real_mass (M N) hr hpos hcN.le]

/-- Source: mohle_sagitov2001, Lemma 3.1, eq. (19), pp. 1551, 1553–1554. -/
theorem representation_of_tendsto_offspringSimplexMeasureSequence
    {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)]
    (M : ∀ N, CanningsModel N (Ω N)) (r : ℕ) (c : ℕ → ℝ)
    (hc : ∀ᶠ N in atTop, 0 < c N) {F : FiniteMeasure (FiniteCoalescentSimplex r)}
    (hF : Tendsto (offspringSimplexMeasureSequence M r c) atTop (𝓝 F)) :
    CentralMomentRepresentation M r c F := by
  let S := offspringSimplexMeasureSequence M r c
  have hmass : Tendsto (fun N => ((S N).mass : ℝ)) atTop (𝓝 (F.mass : ℝ)) :=
    NNReal.continuous_coe.continuousAt.tendsto.comp hF.mass
  have h (m : Fin r → ℕ) :
      Tendsto (fun N => (M N).canonicalFactorialMoment (fun i => m i + 2) /
        (c N * (N : ℝ) ^ ((∑ i, m i) + r))) atTop
        (𝓝 (∫ x, simplexMonomial m x ∂(F : Measure (FiniteCoalescentSimplex r)))) := by
    let E (N : ℕ) := (M N).canonicalFactorialMoment (fun i => m i + 2) /
      (c N * (N : ℝ) ^ ((∑ i, m i) + r))
    let I (N : ℕ) := ∫ x, simplexMonomial m x ∂(S N : Measure (FiniteCoalescentSimplex r))
    let K := ∑ i, (m i : ℝ) * (m i + 1)
    have hI : Tendsto I atTop
        (𝓝 (∫ x, simplexMonomial m x ∂(F : Measure (FiniteCoalescentSimplex r)))) :=
      (FiniteMeasure.continuous_integral_continuousMap
        (⟨simplexMonomial m, continuous_simplexMonomial m⟩ :
          C(FiniteCoalescentSimplex r, ℝ))).continuousAt.tendsto.comp hF
    have he : ∀ᶠ N in atTop, 0 ≤ I N - E N ∧
        I N - E N ≤ K / N * ((S N).mass : ℝ) := by
      filter_upwards [offspringSimplexMeasureSequence_coe_eventually M r c, hc]
        with N hN hcN
      obtain ⟨hr, hpos, heq⟩ := hN
      dsimp only [I, E, K, S]
      rw [finiteSimplex_real_mass, heq]
      exact integral_offspringSimplexMeasure_error (M N) hr hpos hcN.le m
    have he0 : Tendsto (fun N => I N - E N) atTop (𝓝 0) := by
      apply squeeze_zero' (he.mono fun _ hN => hN.1) (he.mono fun _ hN => hN.2)
      simpa only [zero_mul] using (tendsto_const_div_atTop_nhds_zero_nat K).mul hmass
    simpa only [sub_zero, sub_sub_cancel] using hI.sub he0
  refine ⟨symmetric_of_centralMomentLimits M r c F h, ?_⟩
  intro k hk
  have he (i : Fin r) : (k i - 2) + 2 = k i := Nat.sub_add_cancel (hk i)
  have hsum : (∑ i, k i) = (∑ i, (k i - 2)) + r * 2 := by
    calc
      (∑ i, k i) = ∑ i, ((k i - 2) + 2) := sum_congr rfl fun i _ => (he i).symm
      _ = _ := by simp [sum_add_distrib]
  have hpow : (∑ i, k i) - r = (∑ i, (k i - 2)) + r := by omega
  simpa only [he, hpow] using h (fun i => k i - 2)

/-- Source: mohle_sagitov2001, Lemma 3.1, eq. (19), pp. 1551, 1553–1554. -/
theorem tendsto_offspringSimplexMeasureSequence_iff_representation
    {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)]
    (M : ∀ N, CanningsModel N (Ω N)) (r : ℕ) (c : ℕ → ℝ)
    (hc : ∀ᶠ N in atTop, 0 < c N) (F : FiniteMeasure (FiniteCoalescentSimplex r)) :
    Tendsto (offspringSimplexMeasureSequence M r c) atTop (𝓝 F) ↔
      CentralMomentRepresentation M r c F :=
  ⟨representation_of_tendsto_offspringSimplexMeasureSequence M r _ hc,
    tendsto_offspringSimplexMeasureSequence_of_representation M r _ hc F⟩

end Rhone.Coalescent.MohleSagitov
