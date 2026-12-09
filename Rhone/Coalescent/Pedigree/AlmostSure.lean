/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Pedigree.MendelianFinitePedigree
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Probability.Distributions.Uniform

/-! # Almost-sure quenched pair survival along summable population sequences -/

@[expose] public section

namespace Rhone.Coalescent.PedigreeConditioning

open Filter Topology MeasureTheory Finset
open scoped ENNReal

theorem uniformProbability_real_eq_uniformAverage {A : Type*}
    [Fintype A] [Nonempty A] [MeasurableSpace A] [DiscreteMeasurableSpace A] (s : Set A) :
    letI : DecidablePred (· ∈ s) := Classical.decPred _
    (PMF.uniformOfFintype A).toMeasure.real s =
      uniformAverage (fun a => if a ∈ s then (1 : ℝ) else 0) := by
  classical
  let : Fintype s := Fintype.ofFinite s
  rw [measureReal_def, PMF.toMeasure_uniformOfFintype_apply s MeasurableSet.of_discrete,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast, uniformAverage,
    Fintype.card_subtype (· ∈ s), ← Finset.sum_filter]
  simp

open scoped Classical in
/-- Source: diamantidis_fan_birkner_wakeley2024, eq. (16), eq. (22)–(37). -/
theorem ae_pedigreePairSurvival_compact_of_summable_reciprocal
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (I : ℕ → Type*) [∀ n, Fintype (I n)] [∀ n, Nonempty (I n)] [∀ n, DecidableEq (I n)]
    [∀ n, MeasurableSpace (I n)] [∀ n, DiscreteMeasurableSpace (I n)]
    (hN : ∀ n, 2 ≤ Fintype.card (I n))
    (hSummable : Summable (fun n => 1 / (Fintype.card (I n) : ℝ)))
    (S : ℝ) (hS : 0 ≤ S)
    (G : (n : ℕ) → Ω → Fin ⌊S * (Fintype.card (I n) : ℝ)⌋₊ → PedigreeLayer (I n))
    (hG : ∀ n, Measurable (G n))
    (hUniform : ∀ n, μ.map (G n) =
      (PMF.uniformOfFintype (Fin ⌊S * (Fintype.card (I n) : ℝ)⌋₊ →
        PedigreeLayer (I n))).toMeasure)
    (x : (n : ℕ) → GenePair (I n)) (hx : ∀ n, (x n).1 ≠ (x n).2) :
    ∀ᵐ ω ∂μ, ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s ∈ Set.Icc 0 S,
      |pedigreePairSurvival (extendPedigree (G n ω)) 0 ⌊s * (Fintype.card (I n) : ℝ)⌋₊ (x n) -
        Real.exp (-s / 2)| < ε := by
  let error (n : ℕ) (ω : Ω) (s : ℝ) :=
    |pedigreePairSurvival (extendPedigree (G n ω)) 0 ⌊s * (Fintype.card (I n) : ℝ)⌋₊ (x n) -
      Real.exp (-s / 2)|
  have hOne (ε : ℝ) (hε : 0 < ε) :
      ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ∀ s ∈ Set.Icc 0 S, error n ω s < ε := by
    let b (n : ℕ) : ℝ := (S / 4 + 1 / 2) / (Fintype.card (I n) : ℝ)
    let B (n : ℕ) : Set (Fin ⌊S * (Fintype.card (I n) : ℝ)⌋₊ → PedigreeLayer (I n)) :=
      {g | ∃ s ∈ Set.Icc 0 S, ε / 2 + b n ≤
        |pedigreePairSurvival (extendPedigree g) 0 ⌊s * (Fintype.card (I n) : ℝ)⌋₊ (x n) -
          Real.exp (-s / 2)|}
    let A (n : ℕ) : Set Ω := (G n) ⁻¹' (B n)
    let C : ℝ := ((⌊S / (ε / 2)⌋₊ : ℝ) + 2) * (2 / 3 + 4 * S) / (ε / 2 / 2) ^ 2
    have hProb (n : ℕ) : μ (A n) ≤ ENNReal.ofReal (C * (1 / (Fintype.card (I n) : ℝ))) := by
      have hBound := uniform_average_pedigreePairSurvival_compact_deviation_bound
        (I := I n) (hN n) S hS (ε / 2) (half_pos hε) (x n) (hx n)
      dsimp only at hBound
      have hMeasured : μ.real (A n) = uniformAverage (fun g => if g ∈ B n then (1 : ℝ) else 0) := by
        change μ.real ((G n) ⁻¹' B n) = _
        rw [← map_measureReal_apply (hG n) MeasurableSet.of_discrete, hUniform n]
        exact uniformProbability_real_eq_uniformAverage (B n)
      rw [← ofReal_measureReal (measure_ne_top μ (A n)), hMeasured]
      apply ENNReal.ofReal_le_ofReal
      refine hBound.trans_eq ?_
      dsimp [C]
      have hM : (Fintype.card (I n) : ℝ) ≠ 0 := by positivity
      field_simp [hM, ne_of_gt hε]
    have hFinite : (∑' n, μ (A n)) ≠ ∞ :=
      ne_top_of_le_ne_top (hSummable.mul_left C).tsum_ofReal_ne_top (ENNReal.tsum_le_tsum hProb)
    have hbSmall : ∀ᶠ n in atTop, b n < ε / 2 := by
      have hzero : Tendsto b atTop (𝓝 0) := by
        simpa only [one_div, one_mul, div_eq_mul_inv, mul_zero, b] using
          hSummable.tendsto_atTop_zero.const_mul (S / 4 + 1 / 2)
      exact hzero.eventually_lt_const (half_pos hε)
    filter_upwards [ae_eventually_notMem (μ := μ) hFinite] with ω hω
    filter_upwards [hω, hbSmall] with n hn hn' s hs
    by_contra! hs'
    exact hn ⟨s, hs, (by linarith : ε / 2 + b n ≤ ε).trans hs'⟩
  have hall : ∀ᵐ ω ∂μ, ∀ k : ℕ,
      ∀ᶠ n in atTop, ∀ s ∈ Set.Icc 0 S, error n ω s < 1 / ((k : ℝ) + 1) :=
    ae_all_iff.mpr fun k => hOne _ (by positivity)
  filter_upwards [hall] with ω hω ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  exact (hω k).mono fun n hn s hs => (hn s hs).trans hk

/-- Source: diamantidis_fan_birkner_wakeley2024, eq. (16), eq. (22)–(37). -/
theorem ae_pedigreePairSurvival_locally_uniform_of_summable_reciprocal
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (I : ℕ → Type*) [∀ n, Fintype (I n)] [∀ n, Nonempty (I n)] [∀ n, DecidableEq (I n)]
    [∀ n, MeasurableSpace (I n)] [∀ n, DiscreteMeasurableSpace (I n)]
    (hN : ∀ n, 2 ≤ Fintype.card (I n))
    (hSummable : Summable (fun n => 1 / (Fintype.card (I n) : ℝ)))
    (G : (n : ℕ) → Ω → ℕ → PedigreeLayer (I n)) (hG : ∀ n, Measurable (G n))
    (hUniform : ∀ n (t : ℕ), μ.map (fun (ω : Ω) (i : Fin t) => G n ω i.val) =
      (PMF.uniformOfFintype (Fin t → PedigreeLayer (I n))).toMeasure)
    (x : (n : ℕ) → GenePair (I n)) (hx : ∀ n, (x n).1 ≠ (x n).2) :
    ∀ᵐ ω ∂μ, ∀ (S : ℝ) (ε : ℝ), 0 < ε → ∀ᶠ n in atTop, ∀ s ∈ Set.Icc 0 S,
      |pedigreePairSurvival (G n ω) 0 ⌊s * (Fintype.card (I n) : ℝ)⌋₊ (x n) -
        Real.exp (-s / 2)| < ε := by
  let time (n : ℕ) (s : ℝ) := ⌊s * (Fintype.card (I n) : ℝ)⌋₊
  let layers (k n : ℕ) (ω : Ω) (i : Fin (time n k)) := G n ω i.val
  have hk (k : ℕ) :=
    ae_pedigreePairSurvival_compact_of_summable_reciprocal μ I hN hSummable (k : ℝ)
      (Nat.cast_nonneg k) (layers k)
      (fun n => Measurable.of_eval fun i => (measurable_pi_apply i.val).comp (hG n))
      (fun n => hUniform n (time n k)) x hx
  filter_upwards [ae_all_iff.mpr hk] with ω hω S ε hε
  obtain ⟨k, hkS⟩ := exists_nat_ge S
  filter_upwards [hω k ε hε] with n hn s hs
  have hle : s ≤ (k : ℝ) := hs.2.trans hkS
  have hFloor : time n s ≤ time n k :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _))
  have hEq : pedigreePairSurvival (extendPedigree (layers k n ω)) 0 (time n s) (x n) =
      pedigreePairSurvival (G n ω) 0 (time n s) (x n) := by
    apply pedigreePairSurvival_congr_layers
    intro j hj
    simp only [Nat.zero_add, extendPedigree, dite_eq_left (hj.trans_le hFloor), layers]
  rw [← hEq]
  exact hn s ⟨hs.1, hle⟩

end Rhone.Coalescent.PedigreeConditioning
