/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.MohleSagitov.SingletonLimits
public import Rhone.Coalescent.MohleSagitov.TransitionLimits

/-! # Central factorial moments determine finite Cannings ancestral limits -/

@[expose] public section

namespace Rhone.Coalescent.MohleSagitov

open Finset Filter Topology

noncomputable def parentMapProfile {β : Type*} [Finite β] (h : β → ℕ) : ℕ →₀ ℕ := by
  classical
  let : Fintype β := Fintype.ofFinite β
  exact Finsupp.onFinset (univ.image h) (parentMultiplicity h)
    (fun i hi => (parentMultiplicity_pos_iff h i).mp (Nat.pos_of_ne_zero hi))

theorem parentMapProfile_apply {β : Type*} [Finite β] (h : β → ℕ) (i : ℕ) :
    parentMapProfile h i = parentMultiplicity h i := by
  simp only [parentMapProfile, Finsupp.onFinset_apply]

theorem support_parentMapProfile {β : Type*} [Fintype β] (h : β → ℕ) :
    (parentMapProfile h).support = univ.image h := by
  ext i
  rw [Finsupp.mem_support_iff, parentMapProfile_apply, ← Nat.pos_iff_ne_zero,
    parentMultiplicity_pos_iff]

theorem parentMapProfile_nontrivial_of_not_injective {β : Type*} [Finite β]
    (h : β → ℕ) (hh : ¬Function.Injective h) : ∃ i, 2 ≤ parentMapProfile h i := by
  classical
  let : Fintype β := Fintype.ofFinite β
  obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.mp hh
  refine ⟨h a, ?_⟩
  have hc : 1 < Fintype.card {i : β // h i = h a} :=
    Fintype.one_lt_card_iff.mpr ⟨⟨a, rfl⟩, ⟨b, hab.symm⟩,
      fun he => hne (congrArg Subtype.val he)⟩
  rw [parentMapProfile_apply, parentMultiplicity, Nat.card_eq_fintype_card]
  omega

theorem finiteProfileVector_parentMapProfile {β : Type*} [Finite β] {N : ℕ}
    (h : β → Fin N) :
    finiteProfileVector (parentMapProfile (fun i => (h i).val)) N = parentMultiplicity h := by
  funext p
  rw [finiteProfileVector, parentMapProfile_apply]
  unfold parentMultiplicity
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun i => Fin.ext_iff.symm))

theorem finiteProfileSupport_parentMapProfile {β : Type*} [Fintype β] {N : ℕ}
    (h : β → Fin N) :
    finiteProfileSupport (parentMapProfile (fun i => (h i).val)) N = univ.image h := by
  ext p
  simp only [finiteProfileSupport, mem_filter, mem_univ, true_and]
  rw [parentMapProfile_apply, ← Nat.pos_iff_ne_zero, parentMultiplicity_pos_iff]
  constructor
  · intro hp
    obtain ⟨i, _, hi⟩ := mem_image.mp hp
    exact mem_image.mpr ⟨i, mem_univ _, Fin.ext hi⟩
  · intro hp
    obtain ⟨i, _, hi⟩ := mem_image.mp hp
    exact mem_image.mpr ⟨i, mem_univ _, congrArg Fin.val hi⟩

noncomputable def ancestralBlockParentMap {α : Type*} [Fintype α] [DecidableEq α]
    {π σ : Finpartition (univ : Finset α)} (hπσ : π ≤ σ) : {B // B ∈ π.parts} → ℕ :=
  fun B => (σ.parts.equivFin (refinementBlockMap hπσ B)).val

/-- Source: mohle_sagitov1999_preprint, eq. (4), p. 2. -/
noncomputable def ancestralMergerProfile {α : Type*} [Fintype α] [DecidableEq α]
    {π σ : Finpartition (univ : Finset α)} (hπσ : π ≤ σ) : ℕ →₀ ℕ :=
  parentMapProfile (ancestralBlockParentMap hπσ)

theorem ancestralMergerProfile_nontrivial {α : Type*} [Fintype α] [DecidableEq α]
    {π σ : Finpartition (univ : Finset α)} (hπσ : π ≤ σ) (hne : π ≠ σ) :
    ∃ i, 2 ≤ ancestralMergerProfile hπσ i := by
  apply parentMapProfile_nontrivial_of_not_injective
  intro hh
  have hp := Rhone.Coalescent.kerPartition_blockOf_of_injective
    (ancestralBlockParentMap hπσ) hh
  have hs := kerPartition_refinementBlockMap hπσ
    (σ.parts.equivFin.toEmbedding.trans Fin.valEmbedding)
  exact hne (hp.symm.trans hs)

end Rhone.Coalescent.MohleSagitov

namespace Rhone.MarkovChain.CanningsModel

open Finset Filter Topology Rhone.Coalescent.MohleSagitov

/-- Source: mohle_sagitov1999_preprint, eq. (4), p. 2. -/
theorem ancestralMatrix_eq_profileSamplingWeight
    {N : ℕ} {Ω : Type*} [Fintype Ω] (M : CanningsModel N Ω)
    {α : Type*} [Fintype α] [DecidableEq α]
    {π σ : Finpartition (univ : Finset α)} (hπσ : π ≤ σ) (hr : σ.parts.card ≤ N) :
    M.ancestralMatrix α π σ = M.profileSamplingWeight (ancestralMergerProfile hπσ) := by
  let j : {C // C ∈ σ.parts} ↪ Fin N :=
    σ.parts.equivFin.toEmbedding.trans (Fin.castLEEmb hr)
  let g : {B // B ∈ π.parts} → Fin N := fun B => j (refinementBlockMap hπσ B)
  rw [M.ancestralMatrix_eq_shapeSamplingWeight_of_refines hπσ j]
  change M.shapeSamplingWeight (univ.image g) (parentMultiplicity g) =
    M.profileSamplingWeight (parentMapProfile (fun B => (g B).val))
  rw [profileSamplingWeight, finiteProfileSupport_parentMapProfile,
    finiteProfileVector_parentMapProfile]

/-- Source: mohle_sagitov1999_preprint, eq. (4), p. 2, eq. (16), p. 4. -/
theorem exists_ancestralMatrix_div_limit_of_centralMoments
    {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)] (M : ∀ N, CanningsModel N (Ω N))
    {α : Type*} [Fintype α] [DecidableEq α]
    (c : ℕ → ℝ)
    (hcentral : ∀ (r : ℕ) (b : Fin r → ℕ), 0 < r → (∀ i, 2 ≤ b i) →
      ∃ L : ℝ, Tendsto (fun N => (M N).canonicalFactorialMoment b /
        (c N * (N : ℝ) ^ ((∑ i, b i) - r))) atTop (𝓝 L))
    {π σ : Finpartition (univ : Finset α)} (hne : π ≠ σ) :
    ∃ L : ℝ, Tendsto (fun N => (M N).ancestralMatrix α π σ / c N) atTop (𝓝 L) := by
  by_cases hπσ : π ≤ σ
  · obtain ⟨L, hL⟩ := exists_profileSamplingWeight_limit_of_centralMoments M c hcentral
      (ancestralMergerProfile hπσ) (ancestralMergerProfile_nontrivial hπσ hne)
    refine ⟨L, hL.congr' ?_⟩
    filter_upwards [eventually_ge_atTop σ.parts.card] with N hN
    rw [(M N).ancestralMatrix_eq_profileSamplingWeight hπσ hN]
  · refine ⟨0, ?_⟩
    have hz (N : ℕ) : (M N).ancestralMatrix α π σ = 0 :=
      (M N).ancestralMatrix_eq_zero_of_not_refines hπσ
    simpa only [hz, zero_div] using
      (tendsto_const_nhds : Tendsto (fun _N : ℕ => (0 : ℝ)) atTop (𝓝 0))

/-- Source: mohle_sagitov1999_preprint, eq. (4), p. 2, eq. (16), p. 4. -/
theorem existsUnique_ancestralRateChain_generatorLimit_of_centralMoments
    {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)] (M : ∀ N, CanningsModel N (Ω N))
    {α : Type*} [Fintype α] [DecidableEq α] (c : ℕ → ℝ)
    (hc : ∀ᶠ N in atTop, 0 < c N)
    (hcentral : ∀ (r : ℕ) (b : Fin r → ℕ), 0 < r → (∀ i, 2 ≤ b i) →
      ∃ L : ℝ, Tendsto (fun N => (M N).canonicalFactorialMoment b /
        (c N * (N : ℝ) ^ ((∑ i, b i) - r))) atTop (𝓝 L)) :
    ∃! R : Rhone.MarkovChain.RateChain (Finpartition (univ : Finset α)),
      Tendsto (fun N => fun π σ =>
        ((M N).ancestralMatrix α π σ - if π = σ then 1 else 0) / c N) atTop (𝓝 R.Q) := by
  classical
  let q : Matrix (Finpartition (univ : Finset α)) (Finpartition (univ : Finset α)) ℝ :=
    fun π σ => if hne : π ≠ σ then
      Classical.choose (exists_ancestralMatrix_div_limit_of_centralMoments M c hcentral hne)
    else 0
  have hlim : ∀ π σ, π ≠ σ → Tendsto
      (fun N => (M N).ancestralMatrix α π σ / c N) atTop (𝓝 (q π σ)) := by
    intro π σ hne
    dsimp only [q]
    rw [dite_eq_left hne]
    exact Classical.choose_spec
      (exists_ancestralMatrix_div_limit_of_centralMoments M c hcentral hne)
  obtain ⟨R, _, hG⟩ := exists_ancestralRateChain_tendsto_generator_of_offDiagonal M c q hc hlim
  refine ⟨R, hG, ?_⟩
  intro R' hG'
  have hQ : R'.Q = R.Q := by
    ext π σ
    exact tendsto_nhds_unique
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hG' π) σ)
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hG π) σ)
  cases R with
  | mk Q hnonneg hrow =>
    cases R' with
    | mk Q' hnonneg' hrow' =>
      dsimp only at hQ
      cases hQ
      rfl

theorem exists_ancestralRateChain_scalingLimits_of_centralMoments
    {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)] (M : ∀ N, CanningsModel N (Ω N))
    {α : Type*} [Fintype α] [DecidableEq α] (c : ℕ → ℝ)
    (hc : ∀ᶠ N in atTop, 0 < c N)
    (hcentral : ∀ (r : ℕ) (b : Fin r → ℕ), 0 < r → (∀ i, 2 ≤ b i) →
      ∃ L : ℝ, Tendsto (fun N => (M N).canonicalFactorialMoment b /
        (c N * (N : ℝ) ^ ((∑ i, b i) - r))) atTop (𝓝 L)) :
    ∃ R : Rhone.MarkovChain.RateChain (Finpartition (univ : Finset α)),
      Tendsto (fun N => fun π σ =>
        ((M N).ancestralMatrix α π σ - if π = σ then 1 else 0) / c N) atTop (𝓝 R.Q) ∧
      (Tendsto c atTop (𝓝 0) → ∀ t : ℝ, 0 ≤ t →
        Tendsto (fun N => (M N).ancestralMatrix α ^ ⌊t / c N⌋₊)
          atTop (𝓝 (R.semigroup t))) ∧
      ∀ a : ℝ, Tendsto c atTop (𝓝 a) →
        ∃ C : Rhone.MarkovChain.FinChain (Finpartition (univ : Finset α)),
          C.P = 1 + a • R.Q ∧
          ∀ k : ℕ, Tendsto (fun N => (M N).ancestralMatrix α ^ k) atTop (𝓝 (C.P ^ k)) := by
  obtain ⟨R, hG, _⟩ := existsUnique_ancestralRateChain_generatorLimit_of_centralMoments
    (α := α) M c hc hcentral
  refine ⟨R, hG, ?_, ?_⟩
  · intro hc0 t ht
    exact tendsto_ancestralMatrix_pow_floor_rateChain_semigroup M c R hc hc0 hG ht
  · intro a hca
    exact exists_ancestralFinChain_tendsto_fixedPowers_of_generator M c R a hc hca hG

end Rhone.MarkovChain.CanningsModel
