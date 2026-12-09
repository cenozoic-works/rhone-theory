/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.ScalingLimits.CanningsFirstCollision
public import Rhone.Coalescent.MohleSagitov.IntegralRates
public import Mathlib.Algebra.BigOperators.Intervals

/-! # The published Möhle--Sagitov diagonal integral formula -/

@[expose] public section

namespace Rhone.Coalescent.MohleSagitov.IntegralRates

open Finset Filter Topology MeasureTheory Rhone.Combinatorics Rhone.MarkovChain

noncomputable section

/-- Source: mohle_sagitov2001, p. 1556. -/
def lastPairProfile {n : ℕ} (i : Fin n) : ℕ →₀ ℕ :=
  parentMapProfile (fun a => (lastPairParentMap i a).val)

/-- Source: mohle_sagitov2001, p. 1556. -/
theorem lastPairProfile_apply {n : ℕ} (i : Fin n) (k : ℕ) :
    lastPairProfile i k = (if k < n then 1 else 0) + (if i.val = k then 1 else 0) := by
  classical
  rw [lastPairProfile, parentMapProfile_apply, parentMultiplicity, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Finset.card_filter, Fin.sum_univ_castSucc]
  simp only [lastPairParentMap, Fin.snoc_castSucc, Fin.snoc_last, id_eq]
  congr 1
  by_cases hk : k < n
  · let j : Fin n := ⟨k, hk⟩
    have h (a : Fin n) : a.val = k ↔ a = j := by
      constructor
      · intro ha
        exact Fin.ext ha
      · intro ha
        exact congrArg Fin.val ha
    simp only [h, sum_ite_eq', mem_univ, ↓reduceIte, hk]
  · have h (a : Fin n) : a.val ≠ k := by
      intro he
      exact hk (he ▸ a.isLt)
    simp [h, hk]

/-- Source: mohle_sagitov2001, p. 1556. -/
theorem lastPairProfile_singletons_card {n : ℕ} (i : Fin n) :
    (profileSingletons (lastPairProfile i)).card = n - 1 := by
  classical
  have hs : profileSingletons (lastPairProfile i) =
      ((univ : Finset (Fin n)).erase i).image Fin.val := by
    ext k
    rw [mem_profileSingletons, lastPairProfile_apply, mem_image]
    by_cases hk : k < n
    · let j : Fin n := ⟨k, hk⟩
      constructor
      · intro h
        refine ⟨j, mem_erase.mpr ⟨?_, mem_univ j⟩, rfl⟩
        intro he
        have he' : i.val = k := (congrArg Fin.val he).symm
        simp [hk, he'] at h
      · rintro ⟨a, ha, rfl⟩
        have hne : i.val ≠ a.val := fun he =>
          (mem_erase.mp ha).1 (Fin.ext he.symm)
        simp [a.isLt, hne]
    · have hne : i.val ≠ k := fun he => hk (he ▸ i.isLt)
      simp only [ite_eq_right hk, ite_eq_right hne, add_zero, zero_ne_one, false_iff]
      rintro ⟨a, _, rfl⟩
      exact hk a.isLt
  rw [hs, card_image_of_injective _ Fin.val_injective, card_erase_of_mem (mem_univ i),
    card_univ, Fintype.card_fin]

/-- Source: mohle_sagitov2001, eq. (3), p. 1548, p. 1556. -/
theorem ancestralMatrix_lastPair_eq_profileSamplingWeight {N n : ℕ}
    {Ω : Type*} [Fintype Ω] (M : CanningsModel N Ω) (hn : n ≤ N) (i : Fin n) :
    M.ancestralMatrix (Fin (n + 1)) ⊥ (lastPairPartition i) =
      M.profileSamplingWeight (lastPairProfile i) := by
  classical
  let π : Finpartition (univ : Finset (Fin (n + 1))) := ⊥
  let e := discreteBlockEquiv (Fin (n + 1))
  let p (B : {B // B ∈ π.parts}) := Fin.castLE hn (lastPairParentMap i (e.symm B))
  have hker : kerPartition (fun a => p (blockOf π a)) = lastPairPartition i := by
    apply finpartition_eq_of_mem_part_iff
    intro a b
    rw [lastPairPartition, mem_part_kerPartition, mem_part_kerPartition]
    change Fin.castLE hn (lastPairParentMap i (e.symm (e a))) =
      Fin.castLE hn (lastPairParentMap i (e.symm (e b))) ↔ _
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact (Fin.castLE_injective hn).eq_iff
  have hprofile : parentMapProfile (fun B => (p B).val) = lastPairProfile i := by
    ext k
    rw [lastPairProfile, parentMapProfile_apply, parentMapProfile_apply, parentMultiplicity,
      parentMultiplicity]
    apply Nat.card_congr
    apply e.symm.subtypeEquiv
    intro B
    rfl
  change M.ancestralMatrix (Fin (n + 1)) π (lastPairPartition i) = _
  rw [← hker, M.ancestralMatrix_eq_shapeSamplingWeight π p, ← hprofile,
    CanningsModel.profileSamplingWeight, finiteProfileSupport_parentMapProfile,
    finiteProfileVector_parentMapProfile]

/-- Source: mohle_sagitov2001, eq. (11), p. 1550, p. 1556. -/
theorem tendsto_lastPairTransition_sourceRate
    {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)]
    (M : ∀ N, CanningsModel N (Ω N)) (c : ℕ → ℝ)
    (F : (r : ℕ) → FiniteMeasure (FiniteCoalescentSimplex r))
    (hF : ∀ r, 0 < r → CentralMomentRepresentation M r c (F r))
    {n : ℕ} (i : Fin n) :
    Tendsto (fun N => (M N).ancestralMatrix (Fin (n + 1)) ⊥ (lastPairPartition i) / c N)
      atTop (𝓝 (sourceRate F (fun _ : Fin 1 => 2) (n - 1))) := by
  let e : Fin 1 → ℕ := fun _ => i.val
  have he : Function.Injective e := fun _ _ _ => Subsingleton.elim _ _
  have hk : 2 ≤ lastPairProfile i i.val := by simp [lastPairProfile_apply, i.isLt]
  have her (k : ℕ) : 2 ≤ lastPairProfile i k ↔ ∃ l, e l = k := by
    by_cases h : i.val = k
    · subst k
      simp [hk, e]
    · change 2 ≤ lastPairProfile i k ↔ ∃ _ : Fin 1, i.val = k
      rw [lastPairProfile_apply, ite_eq_right h, add_zero]
      simp only [h, exists_false, iff_false]
      split_ifs <;> omega
  have hshape : (fun l => lastPairProfile i (e l)) = fun _ => 2 :=
    funext fun _ => by simp [e, lastPairProfile_apply, i.isLt]
  have h := tendsto_profileSamplingWeight_sourceRate M c F hF (lastPairProfile i)
    ⟨i.val, hk⟩ e he her
  rw [hshape, lastPairProfile_singletons_card] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop n] with N hN
  rw [ancestralMatrix_lastPair_eq_profileSamplingWeight (M N) hN i]

/-- Source: mohle_sagitov2001, eq. (15), p. 1550, p. 1556. -/
theorem tendsto_ancestralMatrix_diag_sourceRate
    {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)]
    (M : ∀ N, CanningsModel N (Ω N)) (c : ℕ → ℝ)
    (F : (r : ℕ) → FiniteMeasure (FiniteCoalescentSimplex r))
    (hF : ∀ r, 0 < r → CentralMomentRepresentation M r c (F r))
    {α : Type*} [Fintype α] [DecidableEq α] (π : Finpartition (univ : Finset α)) :
    Tendsto (fun N => ((M N).ancestralMatrix α π π - 1) / c N) atTop
      (𝓝 (-∑ j ∈ range π.parts.card,
        (j : ℝ) * sourceRate F (fun _ : Fin 1 => 2) (j - 1))) := by
  have h₁ (j : ℕ) := tendsto_finsetSum (univ : Finset (Fin j)) fun i _ =>
    tendsto_lastPairTransition_sourceRate M c F hF i
  have h₂ := tendsto_finsetSum (range π.parts.card) fun j _ => h₁ j
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h₂
  apply h₂.neg.congr'
  filter_upwards [eventually_ge_atTop π.parts.card] with N hN
  rw [(M N).ancestralMatrix_diag_eq_discrete π]
  simp only [← sum_div, ← neg_div]
  have he := (M N).ancestralMatrix_prefix_escape hN
  have hneg := congrArg (fun x : ℝ => -x / c N) he
  simpa only [neg_sub] using hneg.symm

/-- Source: mohle_sagitov2001, eq. (15), p. 1550. -/
theorem rateChain_diagonal_eq_firstCollision_sum
    {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)]
    (M : ∀ N, CanningsModel N (Ω N)) (c : ℕ → ℝ)
    (F : (r : ℕ) → FiniteMeasure (FiniteCoalescentSimplex r))
    (hF : ∀ r, 0 < r → CentralMomentRepresentation M r c (F r))
    {α : Type*} [Fintype α] [DecidableEq α]
    (R : RateChain (Finpartition (univ : Finset α)))
    (hR : Tendsto (fun N => fun π σ =>
      ((M N).ancestralMatrix α π σ - if π = σ then 1 else 0) / c N) atTop (𝓝 R.Q))
    (π : Finpartition (univ : Finset α)) :
    R.Q π π = -∑ j ∈ range π.parts.card,
      (j : ℝ) * sourceRate F (fun _ : Fin 1 => 2) (j - 1) := by
  have h := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hR π) π
  simp only [↓reduceIte] at h
  exact tendsto_nhds_unique h (tendsto_ancestralMatrix_diag_sourceRate M c F hF π)

/-- Source: mohle_sagitov2001, eq. (15), p. 1550. -/
theorem lastPairSourceRate_eq_integral (F : (r : ℕ) → FiniteMeasure (FiniteCoalescentSimplex r))
    {j : ℕ} (hj : 0 < j) :
    sourceRate F (fun _ : Fin 1 => 2) (j - 1) =
      ∑ r ∈ Icc 1 ((j + 1) / 2), ∫ x, sourceT r 1 (j - 1) x
        ∂(F r : Measure (FiniteCoalescentSimplex r)) := by
  let g (r : ℕ) : ℝ := ∫ x, sourceT r 1 (j - 1) x ∂(F r : Measure (FiniteCoalescentSimplex r))
  rw [sourceRate_eq_sum, show (j - 1) / 2 + 1 = (j + 1) / 2 by omega]
  simp only [Nat.sub_self, pow_zero, prod_const_one, one_mul]
  change (∑ r ∈ range ((j + 1) / 2), g (1 + r)) = ∑ r ∈ Icc 1 ((j + 1) / 2), g r
  rw [show Icc 1 ((j + 1) / 2) = Ico 1 ((j + 1) / 2 + 1) by
      ext r; simp only [mem_Icc, mem_Ico]; omega,
    range_eq_Ico, ← sum_Ico_add' g 0 ((j + 1) / 2) 1]
  simp only [Nat.add_comm 1]

/-- Source: mohle_sagitov2001, eq. (15), p. 1550. -/
theorem rateChain_diagonal_eq_firstCollision_integrals
    {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)]
    (M : ∀ N, CanningsModel N (Ω N)) (c : ℕ → ℝ)
    (F : (r : ℕ) → FiniteMeasure (FiniteCoalescentSimplex r))
    (hF : ∀ r, 0 < r → CentralMomentRepresentation M r c (F r))
    {α : Type*} [Fintype α] [DecidableEq α]
    (R : RateChain (Finpartition (univ : Finset α)))
    (hR : Tendsto (fun N => fun π σ =>
      ((M N).ancestralMatrix α π σ - if π = σ then 1 else 0) / c N) atTop (𝓝 R.Q))
    (π : Finpartition (univ : Finset α)) :
    R.Q π π = -∑ j ∈ Icc 1 (π.parts.card - 1), (j : ℝ) *
      ∑ r ∈ Icc 1 ((j + 1) / 2), ∫ x, sourceT r 1 (j - 1) x
        ∂(F r : Measure (FiniteCoalescentSimplex r)) := by
  rw [rateChain_diagonal_eq_firstCollision_sum M c F hF R hR π]
  congr 1
  have hs : Icc 1 (π.parts.card - 1) ⊆ range π.parts.card := by
    intro j hj
    have hn := mem_Icc.mp hj
    exact mem_range.mpr (by omega)
  rw [← sum_subset hs (fun j h1 h2 => by
    have hj : j = 0 := by
      have hn := mem_range.mp h1
      simp only [mem_Icc] at h2
      omega
    simp [hj])]
  apply sum_congr rfl
  intro j hj
  rw [lastPairSourceRate_eq_integral F (by have := (mem_Icc.mp hj).1; omega)]

/-- Source: mohle_sagitov2001, Thm. 2.1, eq. (15), pp. 1549--1550. -/
theorem exists_sourceFamily_and_rateChain_firstCollision_integrals
    {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)]
    (M : ∀ N, CanningsModel N (Ω N))
    (hc : ∀ᶠ N in atTop, 0 < (M N).pairCoalProb)
    (hordered : ∀ (r : ℕ) (k : Fin r → ℕ), 0 < r → (∀ i, 2 ≤ k i) → Antitone k →
      ∃ L : ℝ, Tendsto (fun N => (M N).canonicalFactorialMoment k /
        ((M N).pairCoalProb * (N : ℝ) ^ ((∑ i, k i) - r))) atTop (𝓝 L))
    (α : Type*) [Fintype α] [DecidableEq α] :
    ∃ F : (r : ℕ) → FiniteMeasure (FiniteCoalescentSimplex r),
      (∀ r, 0 < r → CentralMomentRepresentation M r (fun N => (M N).pairCoalProb) (F r)) ∧
      ∃ R : RateChain (Finpartition (univ : Finset α)),
        Tendsto (fun N => fun π σ =>
          ((M N).ancestralMatrix α π σ - if π = σ then 1 else 0) / (M N).pairCoalProb)
          atTop (𝓝 R.Q) ∧
        ∀ π, R.Q π π = -∑ j ∈ Icc 1 (π.parts.card - 1), (j : ℝ) *
          ∑ r ∈ Icc 1 ((j + 1) / 2), ∫ x, sourceT r 1 (j - 1) x
            ∂(F r : Measure (FiniteCoalescentSimplex r)) := by
  obtain ⟨F, hF, R, hR⟩ := exists_sourceFamily_and_rateChain M hc hordered α
  exact ⟨F, hF, R, hR, rateChain_diagonal_eq_firstCollision_integrals M _ F hF R hR⟩

end

end Rhone.Coalescent.MohleSagitov.IntegralRates
