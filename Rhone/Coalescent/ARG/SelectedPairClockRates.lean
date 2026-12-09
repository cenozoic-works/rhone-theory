/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.ARG.SelectedCrossRates

/-! # Aggregated cross-carrier rates for two active selected pairs -/

@[expose] public section

namespace Rhone.Coalescent.IntervalProcess

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

theorem eventKernel_selectedPair_joinCount (R : ℝ) (x y : GenomicProbe)
    (z : AugmentedState) (hv : Valid z.1) (A B : Finset ℕ)
    (hA : ∀ i ∈ A, ancestorCarried z.1 (x.val : ℝ) i)
    (hB : ∀ j ∈ B, ancestorCarried z.1 (y.val : ℝ) j)
    (hcA : A.card = 2) (hcB : B.card = 2) :
    ∫⁻ w, ∑ p ∈ (A \ B) ×ˢ (B \ A), crossJoinMarker x y z w p.1 p.2
      ∂eventKernel false R z =
        (((2 - (A ∩ B).card) ^ 2 : ℕ) : ℝ≥0∞) *
          ENNReal.ofReal (1 / (totalRate false R z.1 : ℝ)) := by
  rw [lintegral_finsetSum _ (fun p _ => crossJoinMarker_measurable x y z p.1 p.2)]
  have h (p : ℕ × ℕ) (hp : p ∈ (A \ B) ×ˢ (B \ A)) :
      (∫⁻ w, crossJoinMarker x y z w p.1 p.2 ∂eventKernel false R z) =
        ENNReal.ofReal (1 / (totalRate false R z.1 : ℝ)) := by
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
    obtain ⟨ha, hn⟩ := Finset.mem_sdiff.mp ha
    exact eventKernel_crossJoinMarker R x y z hv (hA _ ha) (hB _ (Finset.mem_sdiff.mp hb).1)
      (fun he => hn (he ▸ (Finset.mem_sdiff.mp hb).1))
  rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul, Finset.card_product,
    Finset.card_sdiff, Finset.card_sdiff, hcA, hcB, Finset.inter_comm B A, pow_two]

theorem eventKernel_selectedPair_separateCount (R : ℝ) (hR : 0 ≤ R) (x y : GenomicProbe)
    (hxy : x < y) (z : AugmentedState) (hv : Valid z.1) (hm : 2 ≤ z.1.2.2.1)
    (A B : Finset ℕ)
    (hA : ∀ i ∈ A, ancestorCarried z.1 (x.val : ℝ) i)
    (hB : ∀ i ∈ B, ancestorCarried z.1 (y.val : ℝ) i) :
    ∫⁻ w, ∑ i ∈ A ∩ B, crossSeparateMarker x y z w i ∂eventKernel false R z =
      ((A ∩ B).card : ℝ≥0∞) *
        ENNReal.ofReal (R * ((y.val : ℝ) - (x.val : ℝ)) / 2 / (totalRate false R z.1 : ℝ)) := by
  rw [lintegral_finsetSum _ (fun i _ => crossSeparateMarker_measurable x y z i)]
  have h (i : ℕ) (hi : i ∈ A ∩ B) :
      (∫⁻ w, crossSeparateMarker x y z w i ∂eventKernel false R z) =
        ENNReal.ofReal (R * ((y.val : ℝ) - (x.val : ℝ)) / 2 / (totalRate false R z.1 : ℝ)) :=
    eventKernel_crossSeparateMarker R hR x y hxy z hv hm
      (hA _ (Finset.mem_inter.mp hi).1) (hB _ (Finset.mem_inter.mp hi).2)
  rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul]

end Rhone.Coalescent.IntervalProcess
