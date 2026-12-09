/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.MohleSagitov.XiGenerator.Bridge

/-! # Singleton elimination with a bound on the total profile size -/

@[expose] public section

noncomputable section
namespace Rhone.Coalescent.MohleSagitov.XiExpansion

open MeasureTheory Finset Filter
open Rhone.Coalescent Rhone.Coalescent.ExchangeablePartition

def profileSize (k : ℕ →₀ ℕ) : ℕ := k.sum fun _ v => v

theorem profileSize_add (k l : ℕ →₀ ℕ) : profileSize (k + l) = profileSize k + profileSize l :=
  Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl

theorem profileSize_single (i v : ℕ) : profileSize (Finsupp.single i v) = v := by
  unfold profileSize
  exact Finsupp.sum_single_index rfl

theorem profileSize_erase (k : ℕ →₀ ℕ) (a : ℕ) :
    profileSize (k.erase a) + k a = profileSize k := by
  have h := Finsupp.erase_add_single a k
  conv_rhs => rw [← h]
  rw [profileSize_add, profileSize_single]

theorem expansionWith_congr_size (S : ℕ) (l₁ l₂ : (ℕ →₀ ℕ) → ℝ)
    (h : ∀ k, (profileSingletons k).card = 0 → (∃ i, 2 ≤ k i) → profileSize k ≤ S →
      l₁ k = l₂ k) (n : ℕ) :
    ∀ k, (profileSingletons k).card ≤ n → (∃ i, 2 ≤ k i) → profileSize k ≤ S →
      expansionWith l₁ n k = expansionWith l₂ n k := by
  induction n with
  | zero =>
    intro k hk hh hs
    exact h k (by omega) hh hs
  | succ n ih =>
    intro k hk hh hs
    rw [expansionWith, expansionWith]
    by_cases hne : (profileSingletons k).Nonempty
    · simp only [hne, ↓reduceDIte]
      have ha := min'_mem (profileSingletons k) hne
      generalize (profileSingletons k).min' hne = a at ha ⊢
      have hq : (profileSingletons (k.erase a)).card ≤ n := by
        have h1 := Finset.card_erase_add_one ha
        rw [← profileSingletons_erase] at h1
        omega
      have hka : k a = 1 := (mem_profileSingletons k a).mp ha
      have hqh : ∃ i, 2 ≤ (k.erase a) i := by
        obtain ⟨i, hi⟩ := hh
        have hia : i ≠ a := by intro h; subst h; omega
        exact ⟨i, by rw [Finsupp.erase_ne hia]; exact hi⟩
      have hqs : profileSize (k.erase a) ≤ S := by
        have := profileSize_erase k a
        omega
      rw [ih _ hq hqh hqs]
      congr 1
      apply sum_congr rfl
      intro i hi
      have hi0 : (k.erase a) i ≠ 0 := Finsupp.mem_support_iff.mp hi
      apply ih
      · exact (card_le_card (profileSingletons_add_single_subset _ i hi0)).trans hq
      · obtain ⟨j, hj⟩ := hqh
        exact ⟨j, by
          change 2 ≤ (k.erase a) j + (Finsupp.single i 1 : ℕ →₀ ℕ) j
          omega⟩
      · rw [profileSize_add, profileSize_single]
        have := profileSize_erase k a
        omega
    · simp only [hne, ↓reduceDIte]
      apply h _ _ hh hs
      rw [Finset.card_eq_zero]
      exact Finset.not_nonempty_iff_eq_empty.mp hne

theorem profileSize_parentMapProfile {β : Type*} [Finite β] (h : β → ℕ) :
    profileSize (parentMapProfile h) = Nat.card β := by
  classical
  let : Fintype β := Fintype.ofFinite β
  unfold profileSize parentMapProfile
  rw [Finsupp.onFinset_sum _ (fun _ => rfl)]
  have hc := Fintype.card_congr (Equiv.sigmaFiberEquiv
    (fun b : β => (⟨h b, Finset.mem_image_of_mem h (Finset.mem_univ b)⟩ : (univ.image h))))
  rw [Fintype.card_sigma] at hc
  rw [Nat.card_eq_fintype_card, ← hc]
  refine Eq.trans (Finset.sum_coe_sort (univ.image h) (parentMultiplicity h)).symm ?_
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [parentMultiplicity, Nat.card_eq_fintype_card]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun b => by simp [Subtype.ext_iff])

theorem profileSize_ancestralMergerProfile_le {α : Type*} [Fintype α] [DecidableEq α]
    {π σ : Finpartition (univ : Finset α)} (hπσ : π ≤ σ) :
    profileSize (ancestralMergerProfile hπσ) ≤ Fintype.card α := by
  unfold ancestralMergerProfile
  rw [profileSize_parentMapProfile, Nat.card_eq_fintype_card, Fintype.card_coe]
  exact π.card_parts_le_card.trans (by simp)

section Conditional

open Rhone.MarkovChain Rhone.MarkovChain.CanningsModel Topology

variable {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)]

/-- Source: mohle_sagitov1999_preprint, eq. (11), p. 3; mohle_sagitov1999_preprint, eq. (19), p. 5;
schweinsberg2000, Thm 2, eq. (11). -/
theorem rateChain_Q_eq_xiPartitionChain_of_leaves_le (S : ℕ)
    (M : ∀ N, CanningsModel N (Ω N)) (c : ℕ → ℝ)
    (F : (r : ℕ) → FiniteMeasure (FiniteCoalescentSimplex r))
    (hF : ∀ r, 0 < r → CentralMomentRepresentation M r c (F r))
    (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (hleaf : ∀ k : ℕ →₀ ℕ, (∀ i, k i ≠ 1) → (∃ i, 2 ≤ k i) → profileSize k ≤ S →
      IntegralRates.centralProfileIntegral F k = xiCentralLeaf Ξ k)
    {α : Type} [Fintype α] [DecidableEq α] (hα : Fintype.card α ≤ S)
    (R : RateChain (Finpartition (univ : Finset α)))
    (hR : Tendsto (fun N => fun π σ =>
      ((M N).ancestralMatrix α π σ - if π = σ then 1 else 0) / c N) atTop (𝓝 R.Q)) :
    R.Q = (xiPartitionChain (α := α) Ξ).Q := by
  have hoff : ∀ π σ : Finpartition (univ : Finset α), π ≠ σ →
      R.Q π σ = (xiPartitionChain (α := α) Ξ).Q π σ := by
    intro π σ hne
    have h1 := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hR π) σ
    simp only [hne, ↓reduceIte, sub_zero] at h1
    by_cases hle : π ≤ σ
    · have hk := ancestralMergerProfile_nontrivial hle hne
      have h2 := IntegralRates.tendsto_profileIntegralExpansion M c F hF
        (profileSingletons (ancestralMergerProfile hle)).card (ancestralMergerProfile hle) le_rfl hk
      have h3 : R.Q π σ = IntegralRates.profileIntegralExpansion F
          (profileSingletons (ancestralMergerProfile hle)).card (ancestralMergerProfile hle) := by
        refine tendsto_nhds_unique h1 (h2.congr' ?_)
        filter_upwards [eventually_ge_atTop σ.parts.card] with N hN
        rw [(M N).ancestralMatrix_eq_profileSamplingWeight hle hN]
      rw [h3, xiPartitionChain_Q_eq_expansion Ξ hle hne, xiExpansion,
        profileIntegralExpansion_eq_expansionWith]
      apply expansionWith_congr_size S _ _ _ _ _ le_rfl hk
        ((profileSize_ancestralMergerProfile_le hle).trans hα)
      intro k hk0 hkh hks
      apply hleaf k _ hkh hks
      intro i hi
      have : i ∈ profileSingletons k := (mem_profileSingletons k i).mpr hi
      have := card_pos.mpr ⟨i, this⟩
      omega
    · rw [xiPartitionChain_Q_zero_of_not_le Ξ π σ hle]
      simp only [(M _).ancestralMatrix_eq_zero_of_not_refines hle, zero_div] at h1
      exact tendsto_nhds_unique h1 tendsto_const_nhds
  funext π σ
  by_cases h : π = σ
  · subst h
    have e1 := R.rate_eq_sum π
    have e2 := (xiPartitionChain (α := α) Ξ).rate_eq_sum π
    unfold RateChain.rate at e1 e2
    have : ∑ y ∈ univ.erase π, R.Q π y = ∑ y ∈ univ.erase π, (xiPartitionChain (α := α) Ξ).Q π y :=
      sum_congr rfl fun y hy => hoff π y (mem_erase.mp hy).1.symm
    linarith
  · exact hoff π σ h

end Conditional

end Rhone.Coalescent.MohleSagitov.XiExpansion
