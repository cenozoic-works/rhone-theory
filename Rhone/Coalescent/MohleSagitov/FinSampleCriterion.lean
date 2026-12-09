/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.ScalingLimits.CanningsSamplingConsistency
public import Rhone.Coalescent.MohleSagitov.CentralConverse

/-! # The generator criterion tested on the canonical samples -/

@[expose] public section

namespace Rhone.MarkovChain.CanningsModel

open Finset Filter Topology Rhone.Coalescent Rhone.Combinatorics

private theorem visibleBlockEmb_surjective_of_equiv {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (π : Finpartition (univ : Finset β)) :
    Function.Surjective (visibleBlockEmb (e : α → β) π) := by
  intro B
  obtain ⟨b, hb⟩ := π.nonempty_of_mem_parts B.property
  refine ⟨blockOf (restrictAlong e π) (e.symm b), ?_⟩
  rw [visibleBlockEmb_blockOf, Equiv.apply_symm_apply]
  exact Subtype.ext (π.part_eq_of_mem B.property hb)

/-- Source: mohle_sagitov2001, eq. (3), p. 1548. -/
theorem ancestralMatrix_restrictAlong_equiv {N : ℕ} {Ω : Type*} [Fintype Ω]
    (M : CanningsModel N Ω) {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (π σ : Finpartition (univ : Finset β)) :
    M.ancestralMatrix α (restrictAlong e π) (restrictAlong e σ) =
      M.ancestralMatrix β π σ := by
  classical
  let u := Equiv.ofBijective (visibleBlockEmb (e : α → β) π)
    ⟨(visibleBlockEmb e π).injective, visibleBlockEmb_surjective_of_equiv e π⟩
  have hu : (restrictAlong e π).parts.card = π.parts.card := by
    simpa only [Fintype.card_coe] using Fintype.card_congr u
  unfold ancestralMatrix
  rw [hu]
  apply sum_congr rfl
  intro ω _
  have hcard :
      (univ.filter fun p : {B // B ∈ (restrictAlong e π).parts} ↪ M.Child ω =>
          M.parentPartition ω (restrictAlong e π) p = restrictAlong e σ).card =
        (univ.filter fun p : {B // B ∈ π.parts} ↪ M.Child ω =>
          M.parentPartition ω π p = σ).card := by
    let E := Equiv.embeddingCongr u.symm (Equiv.refl (M.Child ω))
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    apply (Fintype.card_congr (E.subtypeEquiv ?_)).symm
    intro p
    change M.parentPartition ω π p = σ ↔ M.parentPartition ω (restrictAlong e π)
      ((visibleBlockEmb e π).trans p) = restrictAlong e σ
    rw [← M.restrictAlong_parentPartition ω (e : α → β) π p]
    exact (restrictAlong_equiv_injective e).eq_iff.symm
  rw [hcard]

/-- Source: mohle_sagitov2001, Thm. 2.1, eq. (8), pp. 1549–1551. -/
theorem finiteGeneratorLimits_of_finSampleGeneratorLimits
    {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)] (M : ∀ N, CanningsModel N (Ω N))
    (c : ℕ → ℝ)
    (hG : ∀ n : ℕ, ∃ Q : Matrix (Finpartition (univ : Finset (Fin n)))
        (Finpartition (univ : Finset (Fin n))) ℝ,
      Tendsto (fun N => fun π σ =>
        ((M N).ancestralMatrix (Fin n) π σ - if π = σ then 1 else 0) / c N)
        atTop (𝓝 Q)) :
    ∀ (α : Type) [Fintype α] [DecidableEq α],
      ∃ Q : Matrix (Finpartition (univ : Finset α)) (Finpartition (univ : Finset α)) ℝ,
        Tendsto (fun N => fun π σ =>
          ((M N).ancestralMatrix α π σ - if π = σ then 1 else 0) / c N)
          atTop (𝓝 Q) := by
  intro α _ _
  let e : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
  obtain ⟨Q, hQ⟩ := hG (Fintype.card α)
  refine ⟨fun π σ => Q (restrictAlong e π) (restrictAlong e σ), ?_⟩
  apply tendsto_pi_nhds.mpr
  intro π
  apply tendsto_pi_nhds.mpr
  intro σ
  apply (tendsto_pi_nhds.mp
    (tendsto_pi_nhds.mp hQ (restrictAlong e π)) (restrictAlong e σ)).congr
  intro N
  simp only [ancestralMatrix_restrictAlong_equiv, (restrictAlong_equiv_injective e).eq_iff]

/-- Source: mohle_sagitov2001, Thm. 2.1, eq. (8), (16), pp. 1549–1551. -/
theorem orderedCentralMoment_limits_iff_finSampleGeneratorLimits
    {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)] (M : ∀ N, CanningsModel N (Ω N))
    (c : ℕ → ℝ) (hc : ∀ᶠ N in atTop, 0 < c N) :
    (∀ (r : ℕ) (b : Fin r → ℕ), 0 < r → (∀ i, 2 ≤ b i) → Antitone b →
      ∃ L : ℝ, Tendsto (fun N => (M N).canonicalFactorialMoment b /
        (c N * (N : ℝ) ^ ((∑ i, b i) - r))) atTop (𝓝 L)) ↔
    ∀ n : ℕ, ∃ Q : Matrix (Finpartition (univ : Finset (Fin n)))
        (Finpartition (univ : Finset (Fin n))) ℝ,
      Tendsto (fun N => fun π σ =>
        ((M N).ancestralMatrix (Fin n) π σ - if π = σ then 1 else 0) / c N)
        atTop (𝓝 Q) := by
  constructor
  · intro h n
    exact (orderedCentralMoment_limits_iff_finiteGeneratorLimits M c hc).mp h (Fin n)
  · intro h
    exact (orderedCentralMoment_limits_iff_finiteGeneratorLimits M c hc).mpr
      (finiteGeneratorLimits_of_finSampleGeneratorLimits M c h)

/-- Source: mohle_sagitov2001, eq. (3), (8), pp. 1548–1549. -/
theorem finSampleGeneratorLimit_zero_of_le_one
    {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)] (M : ∀ N, CanningsModel N (Ω N))
    (c : ℕ → ℝ) {n : ℕ} (hn : n ≤ 1) :
    Tendsto (fun N => fun π σ : Finpartition (univ : Finset (Fin n)) =>
      ((M N).ancestralMatrix (Fin n) π σ - if π = σ then 1 else 0) / c N)
      atTop (𝓝 (fun _ _ => 0)) := by
  have heq (π σ : Finpartition (univ : Finset (Fin n))) : π = σ := by
    apply finpartition_eq_of_mem_part_iff
    intro a b
    have h : a = b := Fin.ext (by have ha := a.isLt; have hb := b.isLt; omega)
    subst b
    exact iff_of_true (π.mem_part (mem_univ a)) (σ.mem_part (mem_univ a))
  apply tendsto_pi_nhds.mpr
  intro π
  apply tendsto_pi_nhds.mpr
  intro σ
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop n] with N hN
  have hs : (univ : Finset (Finpartition (univ : Finset (Fin n)))) = {σ} := by
    ext τ
    simp only [mem_univ, mem_singleton, true_iff]
    exact heq τ σ
  have hm := (M N).ancestralMatrix_row_sum (α := Fin n) (by simpa using hN) π
  rw [hs, sum_singleton] at hm
  rw [hm]
  simp only [heq π σ, ↓reduceIte, sub_self, zero_div]

/-- Source: mohle_sagitov2001, Thm. 2.1, eq. (8), (16), pp. 1549–1551. -/
theorem orderedCentralMoment_limits_iff_nontrivialFinSampleGeneratorLimits
    {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)] (M : ∀ N, CanningsModel N (Ω N))
    (c : ℕ → ℝ) (hc : ∀ᶠ N in atTop, 0 < c N) :
    (∀ (r : ℕ) (b : Fin r → ℕ), 0 < r → (∀ i, 2 ≤ b i) → Antitone b →
      ∃ L : ℝ, Tendsto (fun N => (M N).canonicalFactorialMoment b /
        (c N * (N : ℝ) ^ ((∑ i, b i) - r))) atTop (𝓝 L)) ↔
    ∀ n : ℕ, 2 ≤ n → ∃ Q : Matrix (Finpartition (univ : Finset (Fin n)))
        (Finpartition (univ : Finset (Fin n))) ℝ,
      Tendsto (fun N => fun π σ =>
        ((M N).ancestralMatrix (Fin n) π σ - if π = σ then 1 else 0) / c N)
        atTop (𝓝 Q) := by
  rw [orderedCentralMoment_limits_iff_finSampleGeneratorLimits M c hc]
  constructor
  · intro h n _
    exact h n
  · intro h n
    by_cases hn : 2 ≤ n
    · exact h n hn
    · exact ⟨fun _ _ => 0, finSampleGeneratorLimit_zero_of_le_one M c (by omega)⟩

end Rhone.MarkovChain.CanningsModel
