/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as stated in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.JumpProcesses.RateFundamentalReward
public import Rhone.MarkovChain.ClosedHitting

/-!
# Fundamental-matrix rewards before a closed stopping set

Source: hobolth_siri_jegousse_bladt2018, Thm. 2.5, eq. (7)–(11). -/

@[expose] public section

namespace Rhone.MarkovChain.RateChain
open Finset Matrix MeasureTheory
open scoped ENNReal

variable {S : Type*} [Fintype S] [DecidableEq S]

variable [MeasurableSpace S] [DiscreteMeasurableSpace S] {R : RateChain S} {A : Finset S}

theorem lintegral_costBefore_of_closed (hA : R.jumpChain.IsClosedSet A) (hR : R.jumpChain.Reaches A)
    {c : S → ℝ} (hc : ∀ y, 0 ≤ c y) (x : S) :
    ∫⁻ p, R.costBefore A c p ∂R.jumpHoldLaw x = ENNReal.ofReal (R.expectedCost A c x) := by
  set φ : S → ℝ≥0∞ := fun y => if y ∈ A then 0 else ENNReal.ofReal (c y / R.rate y) with hφ
  have hterm : ∀ (k : ℕ) (p : (ℕ → S) × (ℕ → ℝ)),
      (if p.1 k ∈ A then (0 : ℝ≥0∞) else ENNReal.ofReal (c (p.1 k) * R.holdTime p k)) =
        φ (p.1 k) * ENNReal.ofReal (p.2 k) := by
    intro k p
    by_cases hp : p.1 k ∈ A
    · simp [hφ, hp]
    · simp only [hφ, hp, ↓reduceIte, holdTime]
      rw [← ENNReal.ofReal_mul (div_nonneg (hc _) (R.rate_nonneg _))]
      congr 1
      ring
  have hmφ : ∀ k : ℕ, Measurable fun ω : ℕ → S => φ (ω k) := fun k =>
    (Measurable.of_discrete (f := φ)).comp (measurable_pi_apply k)
  have hme : ∀ k : ℕ, Measurable fun e : ℕ → ℝ => ENNReal.ofReal (e k) := fun k =>
    ENNReal.measurable_ofReal.comp (measurable_pi_apply k)
  have hmeas : ∀ k : ℕ, AEMeasurable
      (fun p : (ℕ → S) × (ℕ → ℝ) => φ (p.1 k) * ENNReal.ofReal (p.2 k)) (R.jumpHoldLaw x) :=
    fun k => (((hmφ k).comp measurable_fst).mul ((hme k).comp measurable_snd)).aemeasurable
  have hk : ∀ k : ℕ, ∫⁻ p : (ℕ → S) × (ℕ → ℝ), φ (p.1 k) * ENNReal.ofReal (p.2 k)
      ∂R.jumpHoldLaw x = ∫⁻ ω, φ (ω k) ∂R.jumpChain.pathLaw x := by
    intro k
    rw [jumpHoldLaw, lintegral_prod_mul (hmφ k).aemeasurable (hme k).aemeasurable,
      lintegral_ofReal_clockLaw, mul_one]
  unfold costBefore
  simp only [hterm]
  rw [lintegral_tsum hmeas]
  simp only [hk]
  rw [← lintegral_tsum fun k => (hmφ k).aemeasurable]
  exact hA.lintegral_pathCost hR
    (fun y => div_nonneg (hc y) (R.rate_nonneg y)) x

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
theorem isUnit_neg_transientGenerator_of_closed {R : RateChain S} {A : Finset S}
    (hA : R.jumpChain.IsClosedSet A) (hR : R.jumpChain.Reaches A)
    (hpos : ∀ x, x ∉ A → R.rate x ≠ 0) : IsUnit (-R.transientGenerator A) := by
  rw [R.neg_transientGenerator_eq A hpos]
  apply IsUnit.mul _ (hA.isUnit_one_sub_transientBlock hR)
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero]
  exact prod_ne_zero_iff.mpr fun x _ => hpos x x.2

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
theorem expectedCost_eq_inverse_transientGenerator_of_closed {R : RateChain S} {A : Finset S}
    (hA : R.jumpChain.IsClosedSet A) (hR : R.jumpChain.Reaches A)
    (hpos : ∀ x, x ∉ A → R.rate x ≠ 0) (c : S → ℝ) :
    (fun x : FinChain.Transient A => R.expectedCost A c x) =
      (-R.transientGenerator A)⁻¹ *ᵥ fun x : FinChain.Transient A => c x := by
  classical
  let B := 1 - R.jumpChain.transientBlock A
  let u (x : FinChain.Transient A) := R.expectedCost A c x
  let v (x : FinChain.Transient A) := c x / R.rate x
  have hu : u = B⁻¹ *ᵥ v :=
    hA.potential_eq_fundamental_mulVec hR (fun y => c y / R.rate y)
  have hUnit := hA.isUnit_one_sub_transientBlock hR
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
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_neg_transientGenerator_of_closed hA hR hpos)), one_mulVec]

end Rhone.MarkovChain.RateChain
