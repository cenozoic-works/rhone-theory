/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.MohleSagitov.XiGenerator.Bridge
public import Rhone.Coalescent.ScalingLimits.CanningsMoranSequence

/-! # The Moran sequence satisfies the hypotheses of the conditional Xi bridge -/

@[expose] public section

noncomputable section
namespace Rhone.Coalescent.MohleSagitov.XiExpansion

open MeasureTheory Filter Topology Finset
open Rhone.Coalescent Rhone.Coalescent.ExchangeablePartition
open Rhone.MarkovChain Rhone.MarkovChain.CanningsModel

def kingmanMass : RankedMass := ⟨PMF.pure 0, fun a b _ => by simp [PMF.pure_apply]⟩

theorem kingmanMass_collision : paintboxCollisionMass kingmanMass = 0 :=
  (paintboxCollisionMass_eq_zero_iff _).mpr fun n => by simp [kingmanMass, PMF.pure_apply]

/-- Source: mohle_sagitov1999_preprint, eq. (19), p. 5. -/
def moranF : (r : ℕ) → FiniteMeasure (FiniteCoalescentSimplex r)
  | 1 => ⟨Measure.dirac (simplexOrigin 1), inferInstance⟩
  | _ => 0

theorem simplexPermute_origin (r : ℕ) (τ : Equiv.Perm (Fin r)) :
    simplexPermute τ (simplexOrigin r) = simplexOrigin r := rfl

theorem moranF_int (r : ℕ) (b : Fin r → ℕ) :
    ∫ x, simplexMonomial b x ∂(moranF r : Measure (FiniteCoalescentSimplex r)) =
      if r = 1 then ∏ i, (0 : ℝ) ^ b i else 0 := by
  rcases r with _ | _ | r
  · change ∫ x, simplexMonomial b x ∂(0 : Measure (FiniteCoalescentSimplex 0)) = _
    simp
  · change ∫ x, simplexMonomial b x ∂(Measure.dirac (simplexOrigin 1)) = _
    rw [integral_dirac' _ _ (continuous_simplexMonomial b).stronglyMeasurable]
    simp [simplexMonomial, simplexCoordinate, simplexOrigin]
  · change ∫ x, simplexMonomial b x ∂(0 : Measure (FiniteCoalescentSimplex (r + 2))) = _
    simp

theorem moranF_symmetric (r : ℕ) :
    SymmetricSimplexMeasure (moranF r : Measure (FiniteCoalescentSimplex r)) := by
  intro τ
  rcases r with _ | _ | r
  · change Measure.map _ (0 : Measure (FiniteCoalescentSimplex 0)) = 0
    exact Measure.map_zero _
  · change Measure.map _ (Measure.dirac (simplexOrigin 1)) = Measure.dirac (simplexOrigin 1)
    rw [Measure.map_dirac' (continuous_simplexPermute τ).measurable, simplexPermute_origin]
  · change Measure.map _ (0 : Measure (FiniteCoalescentSimplex (r + 2))) = 0
    exact Measure.map_zero _

theorem moranSeq_pair_limit :
    Tendsto (fun N => (moranSeq N).canonicalFactorialMoment (fun _ : Fin 1 => 2) /
      ((moranSeq N).pairCoalProb * (N : ℝ) ^ ((∑ i : Fin 1, (fun _ : Fin 1 => 2) i) - 1)))
      atTop (𝓝 1) := by
  have hlim : Tendsto (fun N : ℕ => 1 - 1 / (N : ℝ)) atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_atTop_nhds_zero_nat
    simpa only [sub_zero] using this
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpc : (moranSeq N).pairCoalProb ≠ 0 := by
    rw [moranSeq_pairCoalProb N hN]
    positivity
  rw [moranSeq_canonical_pair N hN]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_two]
  field_simp
  ring

/-- Source: mohle_sagitov1999_preprint, eq. (19), p. 5. -/
theorem moranF_representation (r : ℕ) (hr : 0 < r) :
    CentralMomentRepresentation moranSeq r (fun N => (moranSeq N).pairCoalProb) (moranF r) := by
  refine ⟨moranF_symmetric r, ?_⟩
  intro k hk
  rw [moranF_int]
  rcases r with _ | _ | r
  · omega
  · by_cases h2 : k 0 = 2
    · have hk2 : k = fun _ => 2 := by
        funext i
        rw [show i = 0 from Fin.ext (Nat.lt_one_iff.mp i.2)]
        exact h2
      subst hk2
      simpa using moranSeq_pair_limit
    · have h3 : 3 ≤ k 0 := by have := hk 0; omega
      have hz : ∀ N, (moranSeq N).canonicalFactorialMoment k = 0 :=
        fun N => moranSeq_canonicalFactorialMoment_eq_zero N k hk (Or.inl ⟨0, h3⟩)
      simp only [hz, zero_div]
      have : ∏ i : Fin 1, (0 : ℝ) ^ (k i - 2) = 0 := by
        rw [Fin.prod_univ_one]
        exact zero_pow (by omega)
      simp only [↓reduceIte, this]
      exact tendsto_const_nhds
  · have hz : ∀ N, (moranSeq N).canonicalFactorialMoment k = 0 :=
      fun N => moranSeq_canonicalFactorialMoment_eq_zero N k hk (Or.inr (by omega))
    simp only [hz, zero_div]
    have : (r + 1 + 1 = 1) = False := by simp
    simp only [this, ↓reduceIte]
    exact tendsto_const_nhds

theorem prod_zero_pow {n : ℕ} (e : Fin n → ℕ) :
    ∏ j, (0 : ℝ) ^ e j = if ∀ j, e j = 0 then 1 else 0 := by
  by_cases h : ∀ j, e j = 0
  · rw [Finset.prod_eq_one (fun j _ => by rw [h j, pow_zero])]
    simp only [eq_true h, ↓reduceIte]
  · push Not at h
    obtain ⟨j, hj⟩ := h
    have hnot : ¬ ∀ j, e j = 0 := fun h' => hj (h' j)
    rw [Finset.prod_eq_zero (mem_univ j) (zero_pow hj)]
    simp only [hnot, ↓reduceIte]

/-- Source: mohle_sagitov1999_preprint, eq. (19), p. 5; schweinsberg2000, Thm 2, eq. (11). -/
theorem moranF_leaf (k : ℕ →₀ ℕ) (hk : ∀ i, k i ≠ 1) :
    IntegralRates.centralProfileIntegral moranF k =
      xiCentralLeaf (Measure.dirac kingmanMass) k := by
  have hR : xiCentralLeaf (Measure.dirac kingmanMass) k = kingLeaf k := by
    unfold xiCentralLeaf
    rw [integral_dirac' _ _ (measurable_xiCentralProfile k).stronglyMeasurable]
    simp only [xiCentralProfile, kingmanMass_collision, ↓reduceIte]
  rw [hR]
  unfold IntegralRates.centralProfileIntegral
  rw [moranF_int, prod_zero_pow]
  have hfa : (∀ j : Fin k.support.card, profileSizes k j - 2 = 0) ↔
      ∀ i ∈ k.support, k i - 2 = 0 := by
    constructor
    · intro h i hi
      have := h (k.support.equivFin ⟨i, hi⟩)
      simpa [profileSizes] using this
    · intro h j
      exact h _ ((k.support.equivFin).symm j).2
  have hiff : (k.support.card = 1 ∧ ∀ i ∈ k.support, k i - 2 = 0) ↔
      ∃ i, k = Finsupp.single i 2 := by
    constructor
    · rintro ⟨hc, h2⟩
      obtain ⟨i0, hi0⟩ := Finset.card_eq_one.mp hc
      have hmem : i0 ∈ k.support := by rw [hi0]; exact mem_singleton_self _
      have hk0 : k i0 ≠ 0 := Finsupp.mem_support_iff.mp hmem
      have hk1 := hk i0
      have h3 := h2 i0 hmem
      have : k i0 = 2 := by omega
      refine ⟨i0, ?_⟩
      ext j
      by_cases hj : j = i0
      · subst hj; simp [this]
      · have : j ∉ k.support := by rw [hi0]; simpa using hj
        rw [Finsupp.notMem_support_iff.mp this]
        simp [Ne.symm hj]
    · rintro ⟨i, rfl⟩
      refine ⟨by simp, ?_⟩
      intro j hj
      have : j = i := by simpa using Finsupp.support_single_subset hj
      subst this
      simp
  unfold kingLeaf
  by_cases hE : ∃ i, k = Finsupp.single i 2
  · obtain ⟨h1, h2⟩ := hiff.mpr hE
    simp only [h1, hfa, hE, ↓reduceIte]
    simp only [eq_true h2, ↓reduceIte]
  · by_cases h1 : k.support.card = 1
    · have h2 : ¬ ∀ i ∈ k.support, k i - 2 = 0 := fun h => hE (hiff.mp ⟨h1, h⟩)
      simp only [h1, hfa, hE, ↓reduceIte]
      simp only [eq_false h2, ↓reduceIte]
    · simp only [h1, hE, ↓reduceIte]

open Rhone.MarkovChain in
/-- Source: mohle_sagitov1999_preprint, Thm. 2.1, p. 5; kingman1982, Thm 3. -/
theorem moranSeq_generator_eq_kingman {α : Type} [Fintype α] [DecidableEq α]
    (R : RateChain (Finpartition (univ : Finset α)))
    (hR : Tendsto (fun N => fun π σ =>
      ((moranSeq N).ancestralMatrix α π σ - if π = σ then 1 else 0) /
        (moranSeq N).pairCoalProb) atTop (𝓝 R.Q)) :
    R.Q = (partitionChain α).Q := by
  rw [rateChain_Q_eq_xiPartitionChain_of_leaves moranSeq (fun N => (moranSeq N).pairCoalProb)
    moranF (fun r hr => moranF_representation r hr) (Measure.dirac kingmanMass)
    (fun k hk _ => moranF_leaf k hk) R hR]
  exact xiPartitionChain_dirac_zero_Q kingmanMass kingmanMass_collision

end Rhone.Coalescent.MohleSagitov.XiExpansion
