/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.MohleSagitov.OrderedMoments
public import Rhone.Coalescent.KingmanRestriction

/-! # Canonical discrete-to-profile Cannings transitions -/

@[expose] public section

namespace Rhone.Coalescent.MohleSagitov

open Finset Filter Topology

noncomputable def discreteBlockEquiv (α : Type*) [Fintype α] [DecidableEq α] :
    α ≃ {B // B ∈ (⊥ : Finpartition (univ : Finset α)).parts} :=
  Equiv.ofBijective (blockOf ⊥) ⟨by
    intro a b hab
    have h := congrArg Subtype.val hab
    simpa only [blockOf, part_bot, singleton_inj] using h,
    fun B => by obtain ⟨a, _, ha⟩ := exists_blockOf_eq B; exact ⟨a, ha⟩⟩

theorem discreteBlockEquiv_apply (α : Type*) [Fintype α] [DecidableEq α] (a : α) :
    discreteBlockEquiv α a = blockOf ⊥ a := rfl

noncomputable def canonicalProfileParents {r N : ℕ} (b : Fin r → ℕ) (hN : r ≤ N) :
    {B // B ∈ (⊥ : Finpartition (univ : Finset (Σ i, Fin (b i)))).parts} → Fin N :=
  fun B => Fin.castLE hN ((discreteBlockEquiv (Σ i, Fin (b i))).symm B).1

theorem canonicalProfileParents_blockOf {r N : ℕ} (b : Fin r → ℕ) (hN : r ≤ N)
    (a : Σ i, Fin (b i)) :
    canonicalProfileParents b hN (blockOf ⊥ a) = Fin.castLE hN a.1 := by
  change Fin.castLE hN ((discreteBlockEquiv _).symm (discreteBlockEquiv _ a)).1 = _
  rw [Equiv.symm_apply_apply]

theorem canonicalProfileParents_multiplicity {r N : ℕ} (b : Fin r → ℕ) (hN : r ≤ N)
    (i : Fin r) : parentMultiplicity (canonicalProfileParents b hN) (Fin.castLE hN i) =
      b i := by
  unfold parentMultiplicity
  let e := discreteBlockEquiv (Σ i, Fin (b i))
  have he : {B // canonicalProfileParents b hN B = Fin.castLE hN i} ≃
      {a : Σ i, Fin (b i) // a.1 = i} :=
    e.symm.subtypeEquiv (fun B => Fin.castLE_inj)
  rw [Nat.card_congr (he.trans (Equiv.sigmaSubtype i)), Nat.card_eq_fintype_card,
    Fintype.card_fin]

theorem canonicalProfileParents_image {r N : ℕ} (b : Fin r → ℕ) (hN : r ≤ N)
    (hb : ∀ i, 0 < b i) :
    univ.image (canonicalProfileParents b hN) = univ.image (Fin.castLE hN) := by
  ext p
  simp only [mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨B, rfl⟩
    exact ⟨((discreteBlockEquiv _).symm B).1, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨blockOf ⊥ ⟨i, ⟨0, hb i⟩⟩, canonicalProfileParents_blockOf b hN _⟩

theorem canonicalProfileParents_multiplicity_zero {r N : ℕ} (b : Fin r → ℕ)
    (hN : r ≤ N) (p : Fin N) (hp : p ∉ univ.image (Fin.castLE hN)) :
    parentMultiplicity (canonicalProfileParents b hN) p = 0 := by
  by_contra hn
  obtain ⟨B, _, hB⟩ := mem_image.mp
    ((parentMultiplicity_pos_iff (canonicalProfileParents b hN) p).mp
      (Nat.pos_of_ne_zero hn))
  exact hp (mem_image.mpr ⟨((discreteBlockEquiv _).symm B).1, mem_univ _, hB⟩)

theorem canonicalProfileParents_sum {r N : ℕ} (b : Fin r → ℕ) (hN : r ≤ N) :
    ∑ p, parentMultiplicity (canonicalProfileParents b hN) p = ∑ i, b i := by
  rw [sum_parentMultiplicity, Nat.card_congr (discreteBlockEquiv _).symm,
    Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [Fintype.card_fin]

def canonicalProfilePartition {r : ℕ} (b : Fin r → ℕ) :
    Finpartition (univ : Finset (Σ i, Fin (b i))) := kerPartition Sigma.fst

theorem canonicalProfileParents_kernel {r N : ℕ} (b : Fin r → ℕ) (hN : r ≤ N) :
    kerPartition (fun a => canonicalProfileParents b hN (blockOf ⊥ a)) =
      canonicalProfilePartition b := by
  apply finpartition_eq_of_mem_part_iff
  intro a a'
  simp only [mem_part_kerPartition, canonicalProfileParents_blockOf,
    Fin.castLE_inj, canonicalProfilePartition]

theorem canonicalProfilePartition_ne_bot {r : ℕ} (b : Fin r → ℕ)
    (hr : 0 < r) (hb : ∀ i, 2 ≤ b i) : canonicalProfilePartition b ≠ ⊥ := by
  intro he
  let i : Fin r := ⟨0, hr⟩
  let a : Σ i, Fin (b i) := ⟨i, ⟨0, by have := hb i; omega⟩⟩
  let a' : Σ i, Fin (b i) := ⟨i, ⟨1, by have := hb i; omega⟩⟩
  have hm : a' ∈ (canonicalProfilePartition b).part a :=
    (mem_part_kerPartition Sigma.fst).mpr rfl
  rw [he, part_bot, mem_singleton] at hm
  have hh := congrArg (fun a : Σ i, Fin (b i) => a.2.val) hm
  change 1 = 0 at hh
  omega

end Rhone.Coalescent.MohleSagitov

namespace Rhone.MarkovChain.CanningsModel

open Finset Filter Topology Rhone.Coalescent Rhone.Coalescent.MohleSagitov

theorem canonicalProfileParents_factorialMoment
    {N : ℕ} {Ω : Type*} [Fintype Ω] (M : CanningsModel N Ω)
    {r : ℕ} (b : Fin r → ℕ) (hN : r ≤ N) :
    M.labelledFactorialMoment (parentMultiplicity (canonicalProfileParents b hN)) =
      M.canonicalFactorialMoment b := by
  classical
  rw [labelledFactorialMoment, canonicalFactorialMoment, dite_eq_left hN]
  apply sum_congr rfl
  intro ω _
  apply congrArg (fun x => M.w ω * x)
  calc
    _ = ∏ p ∈ univ.image (Fin.castLE hN),
        ((M.ν ω p).descFactorial (parentMultiplicity (canonicalProfileParents b hN) p) : ℝ) := by
      symm
      apply prod_subset (subset_univ _)
      intro p _ hp
      rw [canonicalProfileParents_multiplicity_zero b hN p hp]
      simp
    _ = _ := by
      rw [prod_image]
      · simp only [canonicalProfileParents_multiplicity]
      · intro i _ j _ hij
        exact Fin.castLE_inj.mp hij

/-- Source: mohle_sagitov1999_preprint, eq. (4), p. 2. -/
theorem ancestralMatrix_canonicalProfile
    {N : ℕ} {Ω : Type*} [Fintype Ω] (M : CanningsModel N Ω)
    {r : ℕ} (b : Fin r → ℕ) (hN : r ≤ N) (hb : ∀ i, 0 < b i) :
    M.ancestralMatrix (Σ i, Fin (b i)) ⊥ (canonicalProfilePartition b) =
      (N.descFactorial r : ℝ) * M.canonicalFactorialMoment b /
        (N.descFactorial (∑ i, b i) : ℝ) := by
  rw [← canonicalProfileParents_kernel b hN,
    M.ancestralMatrix_eq_shapeSamplingWeight ⊥ (canonicalProfileParents b hN)]
  rw [shapeSamplingWeight, canonicalProfileParents_image b hN hb,
    card_image_of_injective _ (fun _ _ h => Fin.castLE_inj.mp h), card_univ,
    Fintype.card_fin, labelledSamplingWeight, canonicalProfileParents_sum,
    M.canonicalProfileParents_factorialMoment b hN, mul_div_assoc]

end Rhone.MarkovChain.CanningsModel
