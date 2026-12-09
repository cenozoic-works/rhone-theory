/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.MohleSagitov.XiGenerator.TwoGroupLeaf

/-! # The Xi central profile of an r-group profile on a ranked point -/

@[expose] public section

noncomputable section
namespace Rhone.Coalescent.MohleSagitov.XiExpansion

open MeasureTheory Finset Filter
open Rhone.Coalescent Rhone.Coalescent.ExchangeablePartition
open scoped ENNReal

/-- Source: schweinsberg2000, sec. 3, eq. (14)--(18), pp. 10--11. -/
theorem xiInjPower_enum (x : RankedSimplex) {r : ℕ} (e : Fin r → ℕ) (he : Function.Injective e)
    (k : ℕ →₀ ℕ) (hsupp : ∀ s, s ∈ k.support ↔ ∃ t, e t = s) (hk2 : ∀ t, 2 ≤ k (e t)) :
    xiInjPower (simplexToMass x) k =
      ENNReal.ofReal (rankedSimplexDistinctPower (fun t => k (e t)) x) := by
  classical
  let e0 : Fin r ≃ k.support :=
    Equiv.ofBijective (fun t => ⟨e t, (hsupp _).mpr ⟨t, rfl⟩⟩) (by
      constructor
      · intro s t hst
        exact he (congrArg Subtype.val hst)
      · intro y
        obtain ⟨t, ht⟩ := (hsupp y.1).mp y.2
        exact ⟨t, Subtype.ext ht⟩)
  let E : {c : k.support → ℕ // Function.Injective c} ≃ {c : Fin r → ℕ // Function.Injective c} :=
    Equiv.subtypeEquiv (Equiv.arrowCongr e0.symm (Equiv.refl ℕ)) (fun c => by
      simp [Equiv.arrowCongr])
  have h1 : ∀ c : {c : k.support → ℕ // Function.Injective c},
      ∏ s : k.support, ((simplexToMass x).1 (c.1 s + 1)) ^ (k s) =
        ∏ t : Fin r, ((simplexToMass x).1 ((E c).1 t + 1)) ^ (fun t => k (e t)) t := by
    intro c
    rw [← Equiv.prod_comp e0]
    refine Finset.prod_congr rfl fun t _ => ?_
    rfl
  unfold xiInjPower
  rw [tsum_congr h1]
  rw [E.tsum_eq (fun c' : {c : Fin r → ℕ // Function.Injective c} =>
    ∏ t : Fin r, ((simplexToMass x).1 (c'.1 t + 1)) ^ (fun t => k (e t)) t)]
  have hk2' : ∀ t : Fin r, 2 ≤ (fun t => k (e t)) t := hk2
  unfold rankedSimplexDistinctPower
  rw [ENNReal.ofReal_tsum_of_nonneg (fun c => by
      split_ifs
      · exact Finset.prod_nonneg fun t _ => pow_nonneg (x.property.1 _) _
      · exact le_rfl) (summable_distinct_terms _ hk2' x)]
  refine (tsum_subtype {c : Fin r → ℕ | Function.Injective c}
    (fun c' : Fin r → ℕ => ∏ t : Fin r, ((simplexToMass x).1 (c' t + 1)) ^
      (fun t => k (e t)) t)).trans ?_
  refine tsum_congr fun c => ?_
  by_cases hc : Function.Injective c
  · have hmem : c ∈ {c : Fin r → ℕ | Function.Injective c} := hc
    rw [Set.indicator_of_mem hmem]
    simp only [hc, ↓reduceIte]
    rw [ENNReal.ofReal_prod_of_nonneg (fun t _ => pow_nonneg (x.property.1 _) _)]
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [ENNReal.ofReal_pow (x.property.1 _)]
    rfl
  · have hmem : c ∉ {c : Fin r → ℕ | Function.Injective c} := hc
    rw [Set.indicator_of_notMem hmem]
    simp only [hc, ↓reduceIte, ENNReal.ofReal_zero]

/-- Source: schweinsberg2000, sec. 3, eq. (14)--(18), pp. 10--11.
-/
theorem xiCentralProfile_simplexToMass_enum (x : RankedSimplex) {r : ℕ} (hr : 1 ≤ r)
    (e : Fin r → ℕ) (he : Function.Injective e) (k : ℕ →₀ ℕ)
    (hsupp : ∀ s, s ∈ k.support ↔ ∃ t, e t = s) (hk2 : ∀ t, 2 ≤ k (e t)) :
    xiCentralProfile (simplexToMass x) k =
      rankedSimplexDistinctCentral (fun t => k (e t)) x := by
  classical
  have hcond : (∀ s, k s ≠ 1) ∧ ∃ s, 2 ≤ k s := by
    refine ⟨fun s => ?_, ⟨e ⟨0, by omega⟩, hk2 _⟩⟩
    by_cases hs : s ∈ k.support
    · obtain ⟨t, rfl⟩ := (hsupp s).mp hs
      have := hk2 t
      omega
    · rw [Finsupp.notMem_support_iff.mp hs]
      omega
  by_cases hx : ∀ n, x.val n = 0
  · have hC := (collisionMass_simplexToMass_eq_zero_iff x).mpr hx
    have hz := rankedSimplexDistinctCentral_zero (fun t => k (e t)) x hx
    simp only [xiCentralProfile, hC, ↓reduceIte, kingLeaf]
    rw [hz]
    have hiff : (∃ j, k = Finsupp.single j 2) ↔ (r = 1 ∧ ∀ t, k (e t) = 2) := by
      constructor
      · rintro ⟨j, hj⟩
        have hall : ∀ t, e t = j := by
          intro t
          have : e t ∈ k.support := (hsupp _).mpr ⟨t, rfl⟩
          rw [hj] at this
          simpa using Finsupp.support_single_subset this
        have hr1 : r = 1 := by
          have h0 := hall ⟨0, by omega⟩
          have : ∀ t : Fin r, t = ⟨0, by omega⟩ := fun t => he ((hall t).trans h0.symm)
          have hc := Fintype.card_le_one_iff.mpr (fun a b => (this a).trans (this b).symm)
          simp at hc
          omega
        refine ⟨hr1, fun t => ?_⟩
        rw [hj, hall t]
        simp
      · rintro ⟨hr1, h2⟩
        subst hr1
        refine ⟨e 0, ?_⟩
        ext s
        by_cases hs : s = e 0
        · subst hs
          simpa using h2 0
        · have : s ∉ k.support := by
            intro hmem
            obtain ⟨t, ht⟩ := (hsupp s).mp hmem
            have : t = 0 := Subsingleton.elim _ _
            subst this
            exact hs ht.symm
          rw [Finsupp.notMem_support_iff.mp this]
          simp [Ne.symm hs]
    simp only [hiff]
  · have hC : paintboxCollisionMass (simplexToMass x) ≠ 0 :=
      fun h => hx ((collisionMass_simplexToMass_eq_zero_iff x).mp h)
    have h2 : rankedSimplexPowerSum 2 x ≠ 0 :=
      fun h => hx ((rankedSimplexPowerSum_two_eq_zero_iff x).mp h)
    simp only [xiCentralProfile, hC, eq_true hcond, ↓reduceIte, rankedSimplexDistinctCentral, h2]
    rw [xiInjPower_enum x e he k hsupp hk2, paintboxCollisionMass_simplexToMass,
      ENNReal.toReal_div, ENNReal.toReal_ofReal (rankedSimplexDistinctPower_nonneg _ x),
      ENNReal.toReal_ofReal (rankedSimplexPowerSum_nonneg 2 x)]

/-- Source: schweinsberg2000, sec. 3, eq. (14)--(18), pp. 10--11.
-/
theorem xiCentralLeaf_map_enum (ν : Measure RankedSimplex) {r : ℕ} (hr : 1 ≤ r)
    (e : Fin r → ℕ) (he : Function.Injective e) (k : ℕ →₀ ℕ)
    (hsupp : ∀ s, s ∈ k.support ↔ ∃ t, e t = s) (hk2 : ∀ t, 2 ≤ k (e t)) :
    xiCentralLeaf (ν.map simplexToMass) k =
      ∫ x, rankedSimplexDistinctCentral (fun t => k (e t)) x ∂ν := by
  unfold xiCentralLeaf
  rw [integral_map measurable_simplexToMass.aemeasurable
    (measurable_xiCentralProfile _).aestronglyMeasurable]
  exact integral_congr_ae
    (ae_of_all _ fun x => xiCentralProfile_simplexToMass_enum x hr e he k hsupp hk2)

end Rhone.Coalescent.MohleSagitov.XiExpansion
