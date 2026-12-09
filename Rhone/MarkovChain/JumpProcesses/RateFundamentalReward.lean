/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as stated in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.JumpHold
public import Rhone.MarkovChain.ClosedFundamentalMatrix

/-!
# Fundamental-matrix formula for a finite continuous-time reward

Source: hobolth_siri_jegousse_bladt2018, Thm. 2.5, eq. (7)–(11). -/

@[expose] public section

namespace Rhone.MarkovChain.RateChain
open Finset Matrix MeasureTheory
open scoped ENNReal

variable {S : Type*} [Fintype S] [DecidableEq S]

def transientGenerator (R : RateChain S) (A : Finset S) :
    Matrix (FinChain.Transient A) (FinChain.Transient A) ℝ :=
  fun x y => R.Q x y

theorem neg_transientGenerator_eq (R : RateChain S) (A : Finset S)
    (hpos : ∀ x, x ∉ A → R.rate x ≠ 0) :
    -R.transientGenerator A =
      diagonal (fun x : FinChain.Transient A => R.rate x) * (1 - R.jumpChain.transientBlock A) := by
  classical
  ext x y
  rw [Matrix.diagonal_mul]
  change -R.Q x y = R.rate x * ((1 : Matrix _ _ ℝ) x y - R.jumpChain.P x y)
  by_cases h : x = y
  · subst y
    rw [Matrix.one_apply_eq, RateChain.jumpChain_P]
    have hn : R.Q x x ≠ 0 := fun h => hpos x x.2 (by simp [RateChain.rate, h])
    simp [RateChain.jumpMatrix, RateChain.rate, hn]
  · have hxy : (x : S) ≠ (y : S) := fun hxy => h (Subtype.ext hxy)
    rw [Matrix.one_apply_ne h, R.jumpChain_P_of_ne (hpos x x.2) hxy]
    field_simp [hpos x x.2]
    ring

theorem isUnit_neg_transientGenerator {R : RateChain S} {A : Finset S}
    (hA : R.jumpChain.IsAbsorbingSet A) (hR : R.jumpChain.Reaches A)
    (hpos : ∀ x, x ∉ A → R.rate x ≠ 0) : IsUnit (-R.transientGenerator A) := by
  rw [R.neg_transientGenerator_eq A hpos]
  apply IsUnit.mul _ (hA.isClosedSet.isUnit_one_sub_transientBlock hR)
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero]
  exact prod_ne_zero_iff.mpr fun x _ => hpos x x.2

theorem expectedCost_eq_inverse_transientGenerator {R : RateChain S} {A : Finset S}
    (hA : R.jumpChain.IsAbsorbingSet A) (hR : R.jumpChain.Reaches A)
    (hpos : ∀ x, x ∉ A → R.rate x ≠ 0) (c : S → ℝ) :
    (fun x : FinChain.Transient A => R.expectedCost A c x) =
      (-R.transientGenerator A)⁻¹ *ᵥ fun x : FinChain.Transient A => c x := by
  classical
  let B := 1 - R.jumpChain.transientBlock A
  let u (x : FinChain.Transient A) := R.expectedCost A c x
  let v (x : FinChain.Transient A) := c x / R.rate x
  have hu : u = B⁻¹ *ᵥ v :=
    hA.isClosedSet.potential_eq_fundamental_mulVec hR (fun y => c y / R.rate y)
  have hUnit := hA.isClosedSet.isUnit_one_sub_transientBlock hR
  have hInv : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp hUnit)
  have hBu : B *ᵥ u = v := by
    rw [hu, mulVec_mulVec, hInv, one_mulVec]
  have hvec : (-R.transientGenerator A) *ᵥ u = fun x : FinChain.Transient A => c x := by
    rw [R.neg_transientGenerator_eq A hpos, ← mulVec_mulVec]
    change (diagonal (fun x : FinChain.Transient A => R.rate x)) *ᵥ (B *ᵥ u) = _
    rw [hBu]
    funext x
    rw [Matrix.mulVec_diagonal]
    dsimp [v]
    field_simp [hpos x x.2]
  change u = _
  rw [← hvec, mulVec_mulVec, Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_neg_transientGenerator hA hR hpos)), one_mulVec]

theorem lintegral_costBefore_eq_inverse_transientGenerator [MeasurableSpace S]
    [DiscreteMeasurableSpace S] {R : RateChain S} {A : Finset S}
    (hA : R.jumpChain.IsAbsorbingSet A) (hR : R.jumpChain.Reaches A)
    (hpos : ∀ x, x ∉ A → R.rate x ≠ 0) {c : S → ℝ} (hc : ∀ x, 0 ≤ c x)
    (x : FinChain.Transient A) :
    ∫⁻ p, R.costBefore A c p ∂R.jumpHoldLaw x =
      ENNReal.ofReal (((-R.transientGenerator A)⁻¹ *ᵥ fun y : FinChain.Transient A => c y) x) := by
  rw [R.lintegral_costBefore hA hR hc, ← expectedCost_eq_inverse_transientGenerator hA hR hpos c]

end Rhone.MarkovChain.RateChain
