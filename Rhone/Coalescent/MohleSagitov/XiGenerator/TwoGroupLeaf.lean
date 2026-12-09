/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.MohleSagitov.XiGenerator.Bridge
public import Rhone.Coalescent.MohleSagitov.RankedSimplexMass
public import Rhone.Coalescent.MohleSagitov.RankedSimplexDistinctPower

/-! # The Xi central profile of a two-group profile on a ranked point -/

@[expose] public section

noncomputable section
namespace Rhone.Coalescent.MohleSagitov.XiExpansion

open MeasureTheory Finset Filter
open Rhone.Coalescent Rhone.Coalescent.ExchangeablePartition
open scoped ENNReal

/-- Source: schweinsberg2000, sec. 3, eq. (14)--(18), pp. 10--11. -/
theorem xiInjPower_double (x : RankedSimplex) {i j a b : ℕ} (hij : i ≠ j) (ha2 : 2 ≤ a)
    (hb2 : 2 ≤ b) :
    xiInjPower (simplexToMass x) (Finsupp.single i a + Finsupp.single j b) =
      ENNReal.ofReal (rankedSimplexDistinctPower ![a, b] x) := by
  classical
  have ha : a ≠ 0 := by omega
  have hb : b ≠ 0 := by omega
  set k : ℕ →₀ ℕ := Finsupp.single i a + Finsupp.single j b with hk
  have hki : k i = a := by simp [hk, hij]
  have hkj : k j = b := by simp [hk, Ne.symm hij]
  have hmem : ∀ s : ℕ, s ∈ k.support ↔ s = i ∨ s = j := by
    intro s
    rw [Finsupp.mem_support_iff]
    by_cases h1 : s = i
    · subst h1; simp [hki, ha]
    · by_cases h2 : s = j
      · subst h2; simp [hkj, hb]
      · simp [hk, h1, h2]
  let e : Fin 2 ≃ k.support :=
    Equiv.ofBijective (fun t => ⟨![i, j] t, (hmem _).mpr (by fin_cases t <;> simp)⟩) (by
      constructor
      · intro s t hst
        have := congrArg Subtype.val hst
        fin_cases s <;> fin_cases t <;> simp_all [Ne.symm hij]
      · intro y
        rcases (hmem y.1).mp y.2 with h | h
        · exact ⟨0, Subtype.ext (by simpa using h.symm)⟩
        · exact ⟨1, Subtype.ext (by simpa using h.symm)⟩)
  let E : {c : k.support → ℕ // Function.Injective c} ≃ {c : Fin 2 → ℕ // Function.Injective c} :=
    Equiv.subtypeEquiv (Equiv.arrowCongr e.symm (Equiv.refl ℕ)) (fun c => by
      simp [Equiv.arrowCongr])
  have h1 : ∀ c : {c : k.support → ℕ // Function.Injective c},
      ∏ s : k.support, ((simplexToMass x).1 (c.1 s + 1)) ^ (k s) =
        ∏ t : Fin 2, ((simplexToMass x).1 ((E c).1 t + 1)) ^ (![a, b] : Fin 2 → ℕ) t := by
    intro c
    rw [← Equiv.prod_comp e]
    refine Finset.prod_congr rfl fun t _ => ?_
    have he0 : (e 0 : ℕ) = i := rfl
    have he1 : (e 1 : ℕ) = j := rfl
    fin_cases t
    · change ((simplexToMass x).1 (c.1 (e 0) + 1)) ^ (k (e 0 : ℕ)) = _
      rw [he0, hki]
      rfl
    · change ((simplexToMass x).1 (c.1 (e 1) + 1)) ^ (k (e 1 : ℕ)) = _
      rw [he1, hkj]
      rfl
  unfold xiInjPower
  rw [tsum_congr h1]
  rw [E.tsum_eq (fun c' : {c : Fin 2 → ℕ // Function.Injective c} =>
    ∏ t : Fin 2, ((simplexToMass x).1 (c'.1 t + 1)) ^ (![a, b] : Fin 2 → ℕ) t)]
  have hk2 : ∀ t : Fin 2, 2 ≤ (![a, b] : Fin 2 → ℕ) t := fun t => by
    fin_cases t <;> simp [ha2, hb2]
  unfold rankedSimplexDistinctPower
  rw [ENNReal.ofReal_tsum_of_nonneg (fun c => by
      split_ifs
      · exact Finset.prod_nonneg fun t _ => pow_nonneg (x.property.1 _) _
      · exact le_rfl) (summable_distinct_terms ![a, b] hk2 x)]
  refine (tsum_subtype {c : Fin 2 → ℕ | Function.Injective c}
    (fun c' : Fin 2 → ℕ => ∏ t : Fin 2, ((simplexToMass x).1 (c' t + 1)) ^
      (![a, b] : Fin 2 → ℕ) t)).trans ?_
  refine tsum_congr fun c => ?_
  by_cases hc : Function.Injective c
  · have hmem : c ∈ {c : Fin 2 → ℕ | Function.Injective c} := hc
    rw [Set.indicator_of_mem hmem]
    simp only [hc, ↓reduceIte]
    rw [ENNReal.ofReal_prod_of_nonneg (fun t _ => pow_nonneg (x.property.1 _) _)]
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [ENNReal.ofReal_pow (x.property.1 _)]
    rfl
  · have hmem : c ∉ {c : Fin 2 → ℕ | Function.Injective c} := hc
    rw [Set.indicator_of_notMem hmem]
    simp only [hc, ↓reduceIte, ENNReal.ofReal_zero]

/-- Source: schweinsberg2000, sec. 3, eq. (14)--(18), pp. 10--11.
-/
theorem xiCentralProfile_simplexToMass_double (x : RankedSimplex) {i j a b : ℕ} (hij : i ≠ j)
    (ha2 : 2 ≤ a) (hb2 : 2 ≤ b) :
    xiCentralProfile (simplexToMass x) (Finsupp.single i a + Finsupp.single j b) =
      rankedSimplexDistinctCentral ![a, b] x := by
  classical
  have hki : (Finsupp.single i a + Finsupp.single j b) i = a := by simp [hij]
  have hkj : (Finsupp.single i a + Finsupp.single j b) j = b := by simp [Ne.symm hij]
  by_cases hx : ∀ n, x.val n = 0
  · have hC := (collisionMass_simplexToMass_eq_zero_iff x).mpr hx
    have hz := rankedSimplexDistinctCentral_zero (![a, b] : Fin 2 → ℕ) x hx
    simp only [xiCentralProfile, hC, ↓reduceIte, kingLeaf]
    rw [hz]
    have hno : ¬ ∃ s, Finsupp.single i a + Finsupp.single j b = Finsupp.single s 2 := by
      rintro ⟨s, hs⟩
      have h1 := congrArg (fun f => f i) hs
      have h2 := congrArg (fun f => f j) hs
      simp only [hki, hkj, Finsupp.single_apply] at h1 h2
      by_cases hsi : s = i
      · subst hsi
        have : s ≠ j := hij
        simp [this] at h2
        omega
      · simp [hsi] at h1
        omega
    have hr : ¬ (2 = 1 ∧ ∀ t : Fin 2, (![a, b] : Fin 2 → ℕ) t = 2) := by
      intro h; omega
    simp only [hno, hr, ↓reduceIte]
  · have hC : paintboxCollisionMass (simplexToMass x) ≠ 0 :=
      fun h => hx ((collisionMass_simplexToMass_eq_zero_iff x).mp h)
    have h2 : rankedSimplexPowerSum 2 x ≠ 0 :=
      fun h => hx ((rankedSimplexPowerSum_two_eq_zero_iff x).mp h)
    have hcond : (∀ s, (Finsupp.single i a + Finsupp.single j b) s ≠ 1) ∧
        ∃ s, 2 ≤ (Finsupp.single i a + Finsupp.single j b) s := by
      refine ⟨fun s => ?_, ⟨i, by omega⟩⟩
      simp only [Finsupp.add_apply, Finsupp.single_apply]
      split_ifs <;> omega
    simp only [xiCentralProfile, hC, eq_true hcond, ↓reduceIte, rankedSimplexDistinctCentral, h2]
    rw [xiInjPower_double x hij ha2 hb2, paintboxCollisionMass_simplexToMass,
      ENNReal.toReal_div, ENNReal.toReal_ofReal (rankedSimplexDistinctPower_nonneg _ x),
      ENNReal.toReal_ofReal (rankedSimplexPowerSum_nonneg 2 x)]

/-- Source: schweinsberg2000, sec. 3, eq. (14)--(18), pp. 10--11.
-/
theorem xiCentralLeaf_map_double (ν : Measure RankedSimplex) {i j a b : ℕ} (hij : i ≠ j)
    (ha2 : 2 ≤ a) (hb2 : 2 ≤ b) :
    xiCentralLeaf (ν.map simplexToMass) (Finsupp.single i a + Finsupp.single j b) =
      ∫ x, rankedSimplexDistinctCentral ![a, b] x ∂ν := by
  unfold xiCentralLeaf
  rw [integral_map measurable_simplexToMass.aemeasurable
    (measurable_xiCentralProfile _).aestronglyMeasurable]
  exact integral_congr_ae
    (ae_of_all _ fun x => xiCentralProfile_simplexToMass_double x hij ha2 hb2)

end Rhone.Coalescent.MohleSagitov.XiExpansion
