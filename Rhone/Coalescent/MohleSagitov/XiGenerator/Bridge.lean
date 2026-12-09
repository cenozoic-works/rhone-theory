/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.MohleSagitov.XiGenerator.Kingman

/-! # Xi generator entries as expansions with Xi central profile integrals -/

@[expose] public section

noncomputable section
namespace Rhone.Coalescent.MohleSagitov.XiExpansion

open MeasureTheory Finset Filter
open Rhone.Coalescent Rhone.Coalescent.ExchangeablePartition
open scoped ENNReal

/-- Source: mohle_sagitov1999_preprint, eq. (11)--(14), pp. 3--4. -/
theorem expansionWith_const_mul (l : (ℕ →₀ ℕ) → ℝ) (c : ℝ) (n : ℕ) :
    ∀ k, expansionWith (fun k => c * l k) n k = c * expansionWith l n k := by
  induction n with
  | zero => intro k; rfl
  | succ n ih =>
    intro k
    simp only [expansionWith]
    by_cases hne : (profileSingletons k).Nonempty
    · simp only [hne, ↓reduceDIte, ih]
      rw [mul_sub, Finset.mul_sum]
    · simp only [hne, ↓reduceDIte]

/-- Source: mohle_sagitov1999_preprint, eq. (11)--(14), pp. 3--4. -/
theorem expansionWith_congr_heavy (l₁ l₂ : (ℕ →₀ ℕ) → ℝ)
    (h : ∀ k, (profileSingletons k).card = 0 → (∃ i, 2 ≤ k i) → l₁ k = l₂ k) (n : ℕ) :
    ∀ k, (profileSingletons k).card ≤ n → (∃ i, 2 ≤ k i) →
      expansionWith l₁ n k = expansionWith l₂ n k := by
  induction n with
  | zero =>
    intro k hk hh
    exact h k (by omega) hh
  | succ n ih =>
    intro k hk hh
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
      rw [ih _ hq hqh]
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
    · simp only [hne, ↓reduceDIte]
      apply h _ _ hh
      rw [Finset.card_eq_zero]
      exact Finset.not_nonempty_iff_eq_empty.mp hne

section Realization

theorem exists_realization (k : ℕ →₀ ℕ) :
    ∃ (L : Type) (_ : Fintype L) (_ : DecidableEq L) (γ : L → ℕ), parentMapProfile γ = k := by
  classical
  refine ⟨Σ j : k.support, Fin (k j), inferInstance, inferInstance, fun x => x.1.1, ?_⟩
  ext i
  rw [parentMapProfile_apply, parentMultiplicity, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Finset.card_filter, Fintype.sum_sigma]
  by_cases hi : i ∈ k.support
  · rw [Finset.sum_eq_single (⟨i, hi⟩ : k.support)]
    · simp
    · intro j _ hj
      have : j.1 ≠ i := fun h => hj (Subtype.ext h)
      simp [this]
    · intro h
      exact absurd (mem_univ _) h
  · rw [Finsupp.notMem_support_iff.mp hi]
    apply Finset.sum_eq_zero
    intro j _
    have : j.1 ≠ i := fun h => hi (h ▸ j.2)
    simp [this]

end Realization

open Classical in
/-- Source: schweinsberg2000, sec. 3, eq. (14)--(18), pp. 10--11. -/
def xiCentralProfile (p : RankedMass) (k : ℕ →₀ ℕ) : ℝ :=
  if paintboxCollisionMass p = 0 then kingLeaf k
  else if (∀ i, k i ≠ 1) ∧ ∃ i, 2 ≤ k i then
    (xiInjPower p k / paintboxCollisionMass p).toReal else 0

/-- Source: schweinsberg2000, sec. 3, eq. (14)--(18), pp. 10--11. -/
def xiCentralLeaf (Ξ : Measure RankedMass) (k : ℕ →₀ ℕ) : ℝ := ∫ p, xiCentralProfile p k ∂Ξ

/-- Source: mohle_sagitov1999_preprint, eq. (11)--(14), pp. 3--4; schweinsberg2000, Thm 2. -/
def xiExpansion (Ξ : Measure RankedMass) : ℕ → (ℕ →₀ ℕ) → ℝ := expansionWith (xiCentralLeaf Ξ)

/-- Source: schweinsberg2000, sec. 3, eq. (14)--(18), pp. 10--11. -/
theorem xiInjPower_le_collision (p : RankedMass) (k : ℕ →₀ ℕ) (hk : ∀ i, k i ≠ 1)
    (hh : ∃ i, 2 ≤ k i) : xiInjPower p k ≤ paintboxCollisionMass p := by
  obtain ⟨L, _, _, γ, rfl⟩ := exists_realization k
  rw [← xiPaintboxLaw_bot_leaf p γ hk]
  obtain ⟨i, hi⟩ := hh
  have hmem : i ∈ (parentMapProfile γ).support := Finsupp.mem_support_iff.mpr (by omega)
  rw [support_parentMapProfile] at hmem
  obtain ⟨a, _, rfl⟩ := mem_image.mp hmem
  obtain ⟨b, hba, hγ⟩ := exists_other γ hk a
  rw [xiPaintboxLaw, Measure.map_apply (measurable_xiCoagulate _) (MeasurableSet.singleton _)]
  have hsub : xiCoagulate (⊥ : Finpartition (univ : Finset L)) ⁻¹' {kerPartition γ} ⊆
      {z | z (xiTau L a) = z (xiTau L b) ∧ 1 ≤ z (xiTau L a)} := by
    intro z hz
    have hz' : xiCoagulate (⊥ : Finpartition (univ : Finset L)) z = kerPartition γ := hz
    rw [xiCoagulate_bot_eq_iff] at hz'
    have := (hz' a b).mp ((ker_part_eq_iff γ a b).mpr hγ.symm)
    rcases this with h | h
    · exact absurd h.symm hba
    · exact h
  calc iidColourMeasure p.1 _ ≤ iidColourMeasure p.1
        {z | z (xiTau L a) = z (xiTau L b) ∧ 1 ≤ z (xiTau L a)} := measure_mono hsub
    _ = paintboxCollisionMass p :=
      iidColourMeasure_pair_collision p _ _ (fun h => hba (xiTau_injective h).symm)

/-- Source: schweinsberg2000, sec. 3, eq. (14)--(18), pp. 10--11. -/
theorem measurable_xiInjPower (k : ℕ →₀ ℕ) : Measurable (fun p => xiInjPower p k) := by
  unfold xiInjPower
  exact Measurable.tsum fun c =>
    Finset.measurable_prod _ fun j _ => (measurable_rankedMass_apply _).pow_const _

/-- Source: schweinsberg2000, sec. 3, eq. (14)--(18), pp. 10--11. -/
theorem measurable_xiCentralProfile (k : ℕ →₀ ℕ) :
    Measurable (fun p => xiCentralProfile p k) := by
  unfold xiCentralProfile
  refine Measurable.ite (measurableSet_eq_fun measurable_paintboxCollisionMass measurable_const)
    measurable_const ?_
  by_cases hc : (∀ i, k i ≠ 1) ∧ ∃ i, 2 ≤ k i
  · simp only [eq_true hc, ↓reduceIte]
    exact ((measurable_xiInjPower k).div measurable_paintboxCollisionMass).ennreal_toReal
  · simp only [eq_false hc, ↓reduceIte]
    exact measurable_const

/-- Source: schweinsberg2000, sec. 3, eq. (14)--(18), pp. 10--11. -/
theorem abs_xiCentralProfile_le_one (p : RankedMass) (k : ℕ →₀ ℕ) :
    |xiCentralProfile p k| ≤ 1 := by
  unfold xiCentralProfile
  by_cases hC : paintboxCollisionMass p = 0
  · simp only [hC, ↓reduceIte, kingLeaf]
    split_ifs <;> norm_num
  · simp only [hC, ↓reduceIte]
    by_cases hc : (∀ i, k i ≠ 1) ∧ ∃ i, 2 ≤ k i
    · simp only [eq_true hc, ↓reduceIte]
      rw [abs_of_nonneg ENNReal.toReal_nonneg]
      have hle := xiInjPower_le_collision p k hc.1 hc.2
      have hCtop : paintboxCollisionMass p ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top (paintboxCollisionMass_le_one p)
      have : xiInjPower p k / paintboxCollisionMass p ≤ 1 :=
        ENNReal.div_le_of_le_mul (by simpa using hle)
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)
    · simp only [eq_false hc, ↓reduceIte, abs_zero]
      exact zero_le_one

/-- Source: schweinsberg2000, sec. 3, eq. (14)--(18), pp. 10--11. -/
theorem integrable_xiCentralProfile (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (k : ℕ →₀ ℕ) : Integrable (fun p => xiCentralProfile p k) Ξ :=
  Integrable.of_bound (measurable_xiCentralProfile k).aestronglyMeasurable 1
    (ae_of_all _ fun p => by simpa only [Real.norm_eq_abs] using abs_xiCentralProfile_le_one p k)

section Pointwise

variable {α : Type} [Fintype α] [DecidableEq α]

/-- Source: schweinsberg2000, Thm 2, eq. (11); schweinsberg2000, sec. 3, eq. (14)--(18), pp. 10--11.
-/
theorem xiPaintboxQ_eq_expansion (p : RankedMass) {π σ : Finpartition (univ : Finset α)}
    (hπσ : π ≤ σ) (hne : π ≠ σ) (n : ℕ)
    (hn : (profileSingletons (ancestralMergerProfile hπσ)).card ≤ n) :
    xiPaintboxQ p π σ = expansionWith (xiCentralProfile p) n (ancestralMergerProfile hπσ) := by
  have hheavy : ∃ i, 2 ≤ ancestralMergerProfile hπσ i := ancestralMergerProfile_nontrivial hπσ hne
  by_cases hC : paintboxCollisionMass p = 0
  · have hfun : xiCentralProfile p = kingLeaf := by
      funext k
      simp only [xiCentralProfile, hC, ↓reduceIte]
    rw [hfun]
    simp only [xiPaintboxQ, hC, ↓reduceIte]
    rw [partitionChain_Q_eq_kingLaw hπσ]
    exact law_eq_expansion (fun L _ _ γ => kingLaw γ) kingLeaf
      (fun L _ _ γ x hx => kingLaw_restrict γ x hx)
      (fun L _ _ γ hk hh => kingLaw_leaf γ hk hh) _ n hn {B // B ∈ π.parts}
      (ancestralBlockParentMap hπσ) (le_refl _) hheavy
  · have hlaw := law_eq_expansion (fun L _ _ γ => xiLaw p γ) (xiInjLeaf p)
      (fun L _ _ γ x hx => xiLaw_restrict p γ x hx)
      (fun L _ _ γ hk _ => by
        unfold xiLaw xiInjLeaf
        rw [xiPaintboxLaw_bot_leaf p γ hk])
      _ n hn {B // B ∈ π.parts} (ancestralBlockParentMap hπσ)
      (le_refl _) hheavy
    have hσπ : σ ≠ π := fun h => hne h.symm
    have hQ : xiPaintboxQ p π σ =
        (xiPaintboxLaw p π {σ}).toReal / (paintboxCollisionMass p).toReal := by
      simp only [xiPaintboxQ, hC, hσπ, ↓reduceIte, sub_zero]
    have hcongr : expansionWith (xiCentralProfile p) n (ancestralMergerProfile hπσ) =
        expansionWith (fun k => (paintboxCollisionMass p).toReal⁻¹ * xiInjLeaf p k) n
          (ancestralMergerProfile hπσ) := by
      apply expansionWith_congr_heavy _ _ _ n _ hn hheavy
      intro k hk0 hkh
      have hk1 : ∀ i, k i ≠ 1 := by
        intro i hi
        have : i ∈ profileSingletons k := (mem_profileSingletons k i).mpr hi
        have := card_pos.mpr ⟨i, this⟩
        omega
      simp only [xiCentralProfile, hC, eq_true (And.intro hk1 hkh), ↓reduceIte, xiInjLeaf,
        ENNReal.toReal_div, div_eq_inv_mul]
    rw [hcongr, expansionWith_const_mul, hQ, xiPaintboxLaw_toReal_eq_xiLaw p hπσ]
    change _ = _ * expansionWith (xiInjLeaf p) n (parentMapProfile (ancestralBlockParentMap hπσ))
    rw [← hlaw, div_eq_inv_mul]

end Pointwise

section Integrated

variable {α : Type} [Fintype α] [DecidableEq α]

/-- Source: schweinsberg2000, Thm 2, eq. (11); mohle_sagitov1999_preprint, eq. (11), p. 3. -/
theorem xiPartitionChain_Q_eq_expansion (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    {π σ : Finpartition (univ : Finset α)} (hπσ : π ≤ σ) (hne : π ≠ σ) :
    (xiPartitionChain Ξ).Q π σ = xiExpansion Ξ
      (profileSingletons (ancestralMergerProfile hπσ)).card (ancestralMergerProfile hπσ) := by
  change ∫ p, xiPaintboxQ p π σ ∂Ξ = _
  have h : ∀ p, xiPaintboxQ p π σ = expansionWith (xiCentralProfile p)
      (profileSingletons (ancestralMergerProfile hπσ)).card (ancestralMergerProfile hπσ) :=
    fun p => xiPaintboxQ_eq_expansion p hπσ hne _ le_rfl
  simp_rw [h]
  exact integral_expansionWith Ξ (fun p k => xiCentralProfile p k)
    (integrable_xiCentralProfile Ξ) _ _

end Integrated

section Conditional

open Rhone.MarkovChain Rhone.MarkovChain.CanningsModel Topology

variable {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)]

/-- Source: mohle_sagitov1999_preprint, eq. (11), p. 3; mohle_sagitov1999_preprint, eq. (19), p. 5;
schweinsberg2000, Thm 2, eq. (11). -/
theorem rateChain_Q_eq_xiPartitionChain_of_leaves
    (M : ∀ N, CanningsModel N (Ω N)) (c : ℕ → ℝ)
    (F : (r : ℕ) → FiniteMeasure (FiniteCoalescentSimplex r))
    (hF : ∀ r, 0 < r → CentralMomentRepresentation M r c (F r))
    (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (hleaf : ∀ k : ℕ →₀ ℕ, (∀ i, k i ≠ 1) → (∃ i, 2 ≤ k i) →
      IntegralRates.centralProfileIntegral F k = xiCentralLeaf Ξ k)
    {α : Type} [Fintype α] [DecidableEq α]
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
      apply expansionWith_congr_heavy _ _ _ _ _ le_rfl hk
      intro k hk0 hkh
      apply hleaf k _ hkh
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
