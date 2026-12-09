/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.ExchangeablePartition.UniformPaintboxFirstCorrection
public import Rhone.Coalescent.ExchangeablePartition.UniformPaintboxMergerProbabilities
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Data.Nat.Factorial.BigOperators

/-! # The derivative at zero of the uniform-paintbox nonbinary probability -/

@[expose] public section

namespace Rhone.Coalescent

open Polynomial Finset MeasureTheory
open scoped Polynomial

local notation "Parts" b => Finpartition (univ : Finset (Fin b))

theorem uniformPaletteNoLossPolynomial_eval_inverse (b m : ℕ) (hm : 0 < m) (hb : b ≤ m) :
    (uniformPaletteNoLossPolynomial b).eval (1 / (m : ℝ)) =
      (m.descFactorial b : ℝ) / (m : ℝ) ^ b := by
  have hm₀ : (m : ℝ) ≠ 0 := by positivity
  rw [uniformPaletteNoLossPolynomial, eval_prod, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  have he : (m : ℝ) ^ b = ∏ _ ∈ range b, (m : ℝ) := by simp
  rw [he, ← prod_div_distrib]
  apply prod_congr rfl
  intro i hi
  rw [Nat.cast_sub (Nat.le_of_lt ((mem_range.1 hi).trans_le hb))]
  simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X]
  field_simp

noncomputable def uniformPaletteLossSlopePolynomial (b : ℕ) : ℝ[X] :=
  ∑ i ∈ range b, C (i : ℝ) * uniformPaletteNoLossPolynomial i

theorem X_mul_uniformPaletteLossSlopePolynomial (b : ℕ) :
    X * uniformPaletteLossSlopePolynomial b = 1 - uniformPaletteNoLossPolynomial b := by
  induction b with
  | zero => simp [uniformPaletteLossSlopePolynomial, uniformPaletteNoLossPolynomial]
  | succ b ih =>
    simp only [uniformPaletteLossSlopePolynomial, uniformPaletteNoLossPolynomial,
      sum_range_succ, prod_range_succ] at ih ⊢
    rw [mul_add, ih]
    ring

theorem uniformPaletteLossSlopePolynomial_expand (b : ℕ) :
    ∃ rest : ℝ[X], uniformPaletteLossSlopePolynomial b =
      C (uniformPaletteFirstSum b) - C (uniformPaletteSecondSum b) * X - X ^ 2 * rest := by
  obtain ⟨rest, he⟩ := uniformPaletteNoLossPolynomial_expand_two b
  refine ⟨rest, mul_left_cancel₀ X_ne_zero ?_⟩
  rw [X_mul_uniformPaletteLossSlopePolynomial, he]
  ring

noncomputable def uniformPaletteNonbinaryProfile (b : ℕ) (z : ℝ) : ℝ :=
  1 - (uniformPaletteFirstSum b) * (uniformPaletteNoLossPolynomial (b - 1)).eval z /
    (uniformPaletteLossSlopePolynomial b).eval z

theorem uniformPaintboxColorLaw_any_loss_pos (b m : ℕ) (hb : 2 ≤ b) (hm : 0 < m)
    [MeasurableSpace (Fin b → Fin m)] [DiscreteMeasurableSpace (Fin b → Fin m)] :
    0 < (uniformPaintboxColorLaw b m hm).real {f | kerPartition f ≠ (⊥ : Parts b)} := by
  let S : Set (Fin b → Fin m) := {f | kerPartition f ≠ (⊥ : Parts b)}
  let f : Fin b → Fin m := fun _ => ⟨0, hm⟩
  have hf : f ∈ S := by
    intro h
    let i : Fin b := ⟨0, by omega⟩
    let j : Fin b := ⟨1, by omega⟩
    have hij : j ∈ (kerPartition f).part i := (mem_part_kerPartition f).2 rfl
    rw [h, part_bot, mem_singleton] at hij
    have h' : 1 = 0 := congrArg Fin.val hij
    omega
  let : Nonempty S := ⟨⟨f, hf⟩⟩
  have ht : 0 < Nat.card S := Nat.card_pos
  change 0 < (uniformPaintboxColorLaw b m hm).real S
  rw [uniformPaintboxColorLaw_real_eq_card]
  exact div_pos (by exact_mod_cast ht) (by positivity)

theorem uniformPaletteNonbinaryProfile_eval_inverse (b m : ℕ) (hm : 0 < m) (hb : b ≤ m)
    [MeasurableSpace (Fin b → Fin m)] [DiscreteMeasurableSpace (Fin b → Fin m)] :
    uniformPaletteNonbinaryProfile b (1 / (m : ℝ)) =
      1 - (uniformPaintboxColorLaw b m hm).real {f | kerPartition f ∈ merges (⊥ : Parts b)} /
        (uniformPaintboxColorLaw b m hm).real {f | kerPartition f ≠ (⊥ : Parts b)} := by
  let z := (1 : ℝ) / m
  have hz : z ≠ 0 := by positivity
  have hm₀ : (m : ℝ) ≠ 0 := by positivity
  have ha : (uniformPaintboxColorLaw b m hm).real {f | kerPartition f ≠ (⊥ : Parts b)} =
      z * (uniformPaletteLossSlopePolynomial b).eval z := by
    rw [uniformPaintboxColorLaw_any_loss, ← uniformPaletteNoLossPolynomial_eval_inverse b m hm hb]
    have he := congrArg (fun P : ℝ[X] => P.eval z) (X_mul_uniformPaletteLossSlopePolynomial b)
    simpa only [eval_mul, eval_X, eval_one, eval_sub] using he.symm
  by_cases hb₀ : b = 0
  · subst b
    simp [uniformPaletteNonbinaryProfile, uniformPaletteFirstSum,
      uniformPaintboxColorLaw_one_pair]
  have hb₁ : 1 ≤ b := Nat.one_le_iff_ne_zero.2 hb₀
  have hB : (uniformPaintboxColorLaw b m hm).real
      {f | kerPartition f ∈ merges (⊥ : Parts b)} =
      z * (uniformPaletteFirstSum b * (uniformPaletteNoLossPolynomial (b - 1)).eval z) := by
    rw [uniformPaintboxColorLaw_one_pair, uniformPaletteFirstSum_eq_choose,
      show z = 1 / (m : ℝ) from rfl,
      uniformPaletteNoLossPolynomial_eval_inverse _ _ hm ((Nat.sub_le _ _).trans hb)]
    conv_lhs => rw [← Nat.sub_add_cancel hb₁, pow_succ]
    rw [Nat.add_sub_cancel]
    field_simp
    rw [Nat.sub_add_cancel hb₁]
    ring
  rw [ha, hB, uniformPaletteNonbinaryProfile, mul_div_mul_left _ _ hz]

theorem uniformPaletteNonbinaryProfile_hasDerivAt_zero (b : ℕ) (hb : 2 ≤ b) :
    HasDerivAt (uniformPaletteNonbinaryProfile b)
      (((b : ℝ) - 2) * (3 * (b : ℝ) - 5) / 12) 0 := by
  let u := uniformPaletteFirstSum b
  let v := uniformPaletteSecondSum b
  let u' := uniformPaletteFirstSum (b - 1)
  let F := uniformPaletteNoLossPolynomial (b - 1)
  let L := uniformPaletteLossSlopePolynomial b
  obtain ⟨rF, hF⟩ := uniformPaletteNoLossPolynomial_expand_two (b - 1)
  obtain ⟨rL, hL⟩ := uniformPaletteLossSlopePolynomial_expand b
  have hFzero : F.eval 0 = 1 := by simp [F, hF]
  have hLzero : L.eval 0 = u := by simp [L, hL, u]
  have hFder : F.derivative.eval 0 = -u' := by
    rw [show F = _ from hF]
    simp [derivative_mul, derivative_pow, u']
  have hLder : L.derivative.eval 0 = -v := by
    rw [show L = _ from hL]
    simp [derivative_mul, derivative_pow, v]
  have hu : u ≠ 0 := by
    have hp := Nat.choose_pos hb
    dsimp [u]
    rw [uniformPaletteFirstSum_eq_choose]
    exact_mod_cast hp.ne'
  have hF' : HasDerivAt (fun z => F.eval z) (-u') 0 := hFder ▸ F.hasDerivAt 0
  have hL' : HasDerivAt (fun z => L.eval z) (-v) 0 := hLder ▸ L.hasDerivAt 0
  have h := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
    ((hF'.const_mul u).div hL' (hLzero.symm ▸ hu))
  rw [hFzero, hLzero] at h
  have he : 0 - (u * -u' * u - u * 1 * -v) / u ^ 2 = u' - v / u := by
    field_simp
    ring
  rw [he, show u' - v / u = _ from uniformPalette_nonbinary_first_coefficient b hb] at h
  exact h

end Rhone.Coalescent
