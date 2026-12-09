/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.MohleSagitov.XiGenerator.BridgeBounded
public import Rhone.Coalescent.MohleSagitov.XiGenerator.TwoGroupLeaf
public import Rhone.Coalescent.MohleSagitov.RankedCentralLeafTwo
public import Rhone.Coalescent.MohleSagitov.IntegralRates

/-! # Sample sizes up to five: the generator limit is the Xi generator -/

@[expose] public section

noncomputable section
namespace Rhone.Coalescent.MohleSagitov.XiExpansion

open MeasureTheory Finset Filter Topology
open Rhone.Coalescent Rhone.Coalescent.ExchangeablePartition Rhone.MarkovChain
open scoped ENNReal

theorem profile_cases (k : ℕ →₀ ℕ) (h1 : ∀ i, k i ≠ 1) (h2 : ∃ i, 2 ≤ k i)
    (h5 : profileSize k ≤ 5) :
    (∃ i m, 2 ≤ m ∧ k = Finsupp.single i m) ∨
      (∃ i j a b, i ≠ j ∧ 2 ≤ b ∧ b ≤ a ∧ k = Finsupp.single i a + Finsupp.single j b) := by
  classical
  have hge : ∀ i ∈ k.support, 2 ≤ k i := fun i hi => by
    have := Finsupp.mem_support_iff.mp hi
    have := h1 i
    omega
  have hs : 2 * k.support.card ≤ profileSize k := by
    unfold profileSize Finsupp.sum
    calc 2 * k.support.card = ∑ _i ∈ k.support, 2 := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum hge
  have hcard : k.support.card ≤ 2 := by omega
  have hpos : 0 < k.support.card := by
    obtain ⟨i, hi⟩ := h2
    exact card_pos.mpr ⟨i, Finsupp.mem_support_iff.mpr (by omega)⟩
  interval_cases hc : k.support.card
  · obtain ⟨i0, hi0⟩ := Finset.card_eq_one.mp hc
    have hmem : i0 ∈ k.support := by rw [hi0]; exact mem_singleton_self _
    left
    refine ⟨i0, k i0, hge i0 hmem, ?_⟩
    ext j
    by_cases hj : j = i0
    · subst hj; simp
    · have : j ∉ k.support := by rw [hi0]; simpa using hj
      rw [Finsupp.notMem_support_iff.mp this]
      simp [Ne.symm hj]
  · obtain ⟨x, y, hxy, hxy'⟩ := Finset.card_eq_two.mp hc
    have hx : x ∈ k.support := by rw [hxy']; simp
    have hy : y ∈ k.support := by rw [hxy']; simp
    have hk : k = Finsupp.single x (k x) + Finsupp.single y (k y) := by
      ext j
      by_cases hjx : j = x
      · subst hjx; simp [hxy]
      · by_cases hjy : j = y
        · subst hjy; simp [Ne.symm hxy]
        · have : j ∉ k.support := by rw [hxy']; simp [hjx, hjy]
          rw [Finsupp.notMem_support_iff.mp this]
          simp [Ne.symm hjx, Ne.symm hjy]
    right
    by_cases hle : k y ≤ k x
    · exact ⟨x, y, k x, k y, hxy, hge y hy, hle, hk⟩
    · refine ⟨y, x, k y, k x, hxy.symm, hge x hx, by omega, ?_⟩
      rw [add_comm]
      exact hk

section Leaf

variable {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)]

/-- Source: mohle_sagitov1999_preprint, eq. (19), p. 5; schweinsberg2000, Thm 2, eq. (11). -/
theorem leaf_identity_le_five (M : ∀ N, CanningsModel N (Ω N)) (c : ℕ → ℝ)
    (F : (r : ℕ) → FiniteMeasure (FiniteCoalescentSimplex r))
    (hF : ∀ r, 0 < r → CentralMomentRepresentation M r c (F r)) (ν : Measure RankedSimplex)
    (h1 : ∀ m, 2 ≤ m → ∃ L : ℝ, Tendsto (fun N => (M N).canonicalFactorialMoment
        (fun _ : Fin 1 => m) / (c N * (N : ℝ) ^ (m - 1))) atTop (𝓝 L) ∧
      ∫ x, rankedSimplexCentralPower m x ∂ν = L)
    (h2 : ∀ a b : ℕ, 2 ≤ b → b ≤ a → ∃ L : ℝ,
      Tendsto (fun N => (M N).canonicalFactorialMoment ![a, b] /
        (c N * (N : ℝ) ^ (a + b - 2))) atTop (𝓝 L) ∧
      ∫ x, rankedSimplexDistinctCentral ![a, b] x ∂ν = L) :
    ∀ k : ℕ →₀ ℕ, (∀ i, k i ≠ 1) → (∃ i, 2 ≤ k i) → profileSize k ≤ 5 →
      IntegralRates.centralProfileIntegral F k = xiCentralLeaf (ν.map simplexToMass) k := by
  intro k hk1 hk2 hk5
  have hsym : ∀ r, 0 < r →
      SymmetricSimplexMeasure (F r : Measure (FiniteCoalescentSimplex r)) :=
    fun r hr => (hF r hr).1
  rcases profile_cases k hk1 hk2 hk5 with ⟨i, m, hm, rfl⟩ | ⟨i, j, a, b, hij, hb, hba, rfl⟩
  · rw [xiCentralLeaf_map_single ν i m hm]
    rw [IntegralRates.centralProfileIntegral_eq_of_enum F hsym _ (g := 1) one_pos (fun _ => i)
      (fun a b _ => Subsingleton.elim a b) (by
        intro s
        have : m ≠ 0 := by omega
        simp [this, eq_comm])]
    obtain ⟨L, hL, hLν⟩ := h1 m hm
    have hlim := (hF 1 one_pos).2 (fun _ => m) (fun _ => hm)
    have hexp : (∑ _i : Fin 1, m) - 1 = m - 1 := by simp
    rw [hexp] at hlim
    rw [hLν, ← tendsto_nhds_unique hlim hL]
    simp
  · have ha : 2 ≤ a := le_trans hb hba
    rw [xiCentralLeaf_map_double ν hij ha hb]
    have hki : (Finsupp.single i a + Finsupp.single j b) i = a := by simp [hij]
    have hkj : (Finsupp.single i a + Finsupp.single j b) j = b := by simp [Ne.symm hij]
    have hinj : Function.Injective (![i, j] : Fin 2 → ℕ) := by
      intro x y hxy
      fin_cases x <;> fin_cases y <;> simp_all [Ne.symm hij]
    rw [IntegralRates.centralProfileIntegral_eq_of_enum F hsym _ (g := 2) two_pos ![i, j] hinj (by
        intro s
        have ha0 : a ≠ 0 := by omega
        have hb0 : b ≠ 0 := by omega
        rw [Finsupp.mem_support_iff]
        constructor
        · intro hs
          by_cases hsi : s = i
          · exact ⟨0, by simp [hsi]⟩
          · by_cases hsj : s = j
            · exact ⟨1, by simp [hsj]⟩
            · exfalso
              apply hs
              simp [hsi, hsj]
        · rintro ⟨l, rfl⟩
          fin_cases l
          · simp [hki, ha0]
          · simp [hkj, hb0])]
    obtain ⟨L, hL, hLν⟩ := h2 a b hb hba
    have hab : ∀ l : Fin 2, (Finsupp.single i a + Finsupp.single j b) (![i, j] l) =
        (![a, b] : Fin 2 → ℕ) l := by
      intro l
      fin_cases l
      · simpa using hki
      · simpa using hkj
    have hlim := (hF 2 two_pos).2 ![a, b] (fun l => by fin_cases l <;> simp [ha, hb])
    have hexp : (∑ l : Fin 2, (![a, b] : Fin 2 → ℕ) l) - 2 = a + b - 2 := by
      simp [Fin.sum_univ_two]
    rw [hexp] at hlim
    rw [hLν, ← tendsto_nhds_unique hlim hL]
    simp only [hab]

/-- Source: mohle_sagitov1999_preprint, Thm. 2.1, p. 5; schweinsberg2000, Thm 2, eq. (11). -/
theorem exists_xi_generator_limit_le_five (M : ∀ N, CanningsModel N (Ω N))
    (hc : ∀ᶠ N in atTop, 0 < (M N).pairCoalProb)
    (hordered : ∀ (r : ℕ) (k : Fin r → ℕ), 0 < r → (∀ i, 2 ≤ k i) → Antitone k →
      ∃ L : ℝ, Tendsto (fun N => (M N).canonicalFactorialMoment k /
        ((M N).pairCoalProb * (N : ℝ) ^ ((∑ i, k i) - r))) atTop (𝓝 L)) :
    ∃ (Ξ : Measure RankedMass) (_ : IsFiniteMeasure Ξ),
      ∀ (α : Type) [Fintype α] [DecidableEq α], Fintype.card α ≤ 5 →
        Tendsto (fun N => fun π σ : Finpartition (univ : Finset α) =>
          ((M N).ancestralMatrix α π σ - if π = σ then 1 else 0) / (M N).pairCoalProb)
          atTop (𝓝 (xiPartitionChain (α := α) Ξ).Q) := by
  obtain ⟨ν, hfin, h1, h2⟩ := exists_finiteMeasure_leaf_moments_two M
    (fun N => (M N).pairCoalProb) hc hordered
  have hΞ : IsFiniteMeasure (ν.map simplexToMass) := Measure.isFiniteMeasure_map ν simplexToMass
  refine ⟨ν.map simplexToMass, hΞ, ?_⟩
  intro α _ _ hα
  obtain ⟨F, hF, R, hR⟩ := IntegralRates.exists_sourceFamily_and_rateChain M hc hordered α
  have hQ := rateChain_Q_eq_xiPartitionChain_of_leaves_le 5 M (fun N => (M N).pairCoalProb) F hF
    (ν.map simplexToMass)
    (leaf_identity_le_five M (fun N => (M N).pairCoalProb) F hF ν
      (fun m hm => h1 m hm) (fun a b hb hba => h2 a b hb hba)) hα R hR
  rw [← hQ]
  exact hR

end Leaf

end Rhone.Coalescent.MohleSagitov.XiExpansion
