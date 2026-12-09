/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.JumpProcesses.FiniteReverseExcursion
public import Rhone.MarkovChain.Lumping

/-! # Stationary lifts that choose fresh labels within a count fibre -/

@[expose] public section

noncomputable section

namespace Rhone.MarkovChain.FinChain

open Matrix Finset

variable {S T : Type*} [Fintype S] [DecidableEq T]

def uniformFiberWeight (f : S → T) (x : S) : ℝ := (#{y ∈ univ | f y = f x} : ℝ)⁻¹

theorem uniformFiberWeight_pos (f : S → T) (x : S) : 0 < uniformFiberWeight f x := by
  apply inv_pos.mpr
  exact_mod_cast card_pos.mpr (show (univ.filter fun y => f y = f x).Nonempty from ⟨x, by simp⟩)

theorem sum_uniformFiberWeight (f : S → T) (hf : Function.Surjective f) (t : T) :
    ∑ x with f x = t, uniformFiberWeight f x = 1 := by
  classical
  have hp : 0 < #{x ∈ univ | f x = t} := by
    obtain ⟨x, rfl⟩ := hf t
    exact card_pos.mpr ⟨x, by simp⟩
  calc
    _ = ∑ _x with f _x = t, (#{y ∈ univ | f y = t} : ℝ)⁻¹ := by
      apply sum_congr rfl
      intro x hx
      rw [uniformFiberWeight, (mem_filter.mp hx).2]
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ (by exact_mod_cast hp.ne')]

variable [Fintype T]

private theorem sum_over_weightedFibers (f : S → T) (w : S → ℝ)
    (hsum : ∀ t, ∑ x with f x = t, w x = 1) (g : T → ℝ) :
    ∑ x, g (f x) * w x = ∑ t, g t := by
  refine (sum_fiberwise univ f (fun x => g (f x) * w x)).symm.trans ?_
  apply sum_congr rfl
  intro t _
  calc
    _ = ∑ x with f x = t, g t * w x := by
      apply sum_congr rfl
      intro x hx
      rw [(mem_filter.mp hx).2]
    _ = _ := by rw [← mul_sum, hsum t, mul_one]

def fiberLift (C : FinChain T) (f : S → T) (w : S → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hsum : ∀ t, ∑ x with f x = t, w x = 1) : FinChain S where
  P x y := C.P (f x) (f y) * w y
  nonneg x y := mul_nonneg (C.nonneg _ _) (hw y)
  row_sum x := by
    rw [sum_over_weightedFibers f w hsum, C.row_sum]

theorem fiberLift_lumps (C : FinChain T) (f : S → T) (w : S → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hsum : ∀ t, ∑ x with f x = t, w x = 1) :
    (fiberLift C f w hw hsum).Lumps f C := by
  intro x t
  change ∑ y with f y = t, (C.P (f x) (f y) * w y) = C.P (f x) t
  calc
    _ = ∑ y with f y = t, (C.P (f x) t * w y) := by
      apply sum_congr rfl
      intro y hy
      rw [(mem_filter.mp hy).2]
    _ = _ := by rw [← mul_sum, hsum t, mul_one]

theorem fiberLift_stationary (C : FinChain T) (f : S → T) (w : S → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hsum : ∀ t, ∑ x with f x = t, w x = 1)
    (π : T → ℝ) (hπ : π ᵥ* C.P = π) :
    (fun x => π (f x) * w x) ᵥ* (fiberLift C f w hw hsum).P = (fun x => π (f x) * w x) := by
  funext y
  change (∑ x, (π (f x) * w x) * (C.P (f x) (f y) * w y)) = π (f y) * w y
  calc
    _ = (∑ x, (π (f x) * C.P (f x) (f y)) * w x) * w y := by
      rw [sum_mul]
      apply sum_congr rfl
      intro x _
      ring
    _ = _ := by
      rw [sum_over_weightedFibers f w hsum (fun t => π t * C.P t (f y))]
      change (π ᵥ* C.P) (f y) * w y = _
      rw [hπ]

theorem fiberLift_stationary_sum (f : S → T) (w : S → ℝ)
    (hsum : ∀ t, ∑ x with f x = t, w x = 1) (π : T → ℝ) (hπsum : ∑ t, π t = 1) :
    ∑ x, π (f x) * w x = 1 := by
  rw [sum_over_weightedFibers f w hsum, hπsum]

private theorem finChain_eq {A B : FinChain S} (h : A.P = B.P) : A = B := by
  cases A
  cases B
  cases h
  rfl

theorem stationaryReverse_fiberLift (C : FinChain T) (f : S → T) (w : S → ℝ)
    (hw : ∀ x, 0 < w x) (hsum : ∀ t, ∑ x with f x = t, w x = 1)
    (π : T → ℝ) (hπ₀ : ∀ t, 0 ≤ π t) (hπ : π ᵥ* C.P = π) :
    (fiberLift C f w (fun x => (hw x).le) hsum).stationaryReverse (fun x => π (f x) * w x)
        (fun x => mul_nonneg (hπ₀ _) (hw x).le)
        (fiberLift_stationary C f w (fun x => (hw x).le) hsum π hπ) =
      fiberLift (C.stationaryReverse π hπ₀ hπ) f w (fun x => (hw x).le) hsum := by
  apply finChain_eq
  funext x y
  change (if π (f x) * w x = 0 then C.P (f x) (f y) * w y
      else (π (f y) * w y) * (C.P (f y) (f x) * w x) / (π (f x) * w x)) =
    (if π (f x) = 0 then C.P (f x) (f y) else π (f y) * C.P (f y) (f x) / π (f x)) * w y
  by_cases hx : π (f x) = 0
  · simp [hx]
  · simp only [mul_eq_zero, hx, (hw x).ne', or_self, ↓reduceIte]
    field_simp [(hw x).ne']

theorem eq_uniformFiberLift_of_lumps {A : FinChain S} {B : FinChain T} {f : S → T}
    (hf : Function.Surjective f) (hL : A.Lumps f B)
    (hc : ∀ x y z, f y = f z → A.P x y = A.P x z) :
    A = fiberLift B f (uniformFiberWeight f) (fun x => (uniformFiberWeight_pos f x).le)
      (sum_uniformFiberWeight f hf) := by
  apply finChain_eq
  funext x y
  let D := univ.filter (fun z => f z = f y)
  have hsum : ∑ z ∈ D, A.P x z = B.P (f x) (f y) := hL x (f y)
  have hconst : ∑ z ∈ D, A.P x z = D.card * A.P x y := by
    calc
      _ = ∑ _z ∈ D, A.P x y := by
        apply sum_congr rfl
        intro z hz
        exact hc x z y (mem_filter.mp hz).2
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have hpos : 0 < (D.card : ℝ) := by
    exact_mod_cast card_pos.mpr (show D.Nonempty from ⟨y, by simp [D]⟩)
  change A.P x y = B.P (f x) (f y) * (D.card : ℝ)⁻¹
  rw [← hsum, hconst]
  field_simp [hpos.ne']

end Rhone.MarkovChain.FinChain
