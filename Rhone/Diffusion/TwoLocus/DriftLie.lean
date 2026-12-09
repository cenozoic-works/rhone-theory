/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.TwoLocus.LiePolynomial
public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.Algebra.Polynomial.Derivation
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.Tactic.FinCases

/-! # Lie brackets of two-locus selection and recombination in linkage coordinates -/

@[expose] public section

namespace Rhone.Diffusion

open MvPolynomial
open scoped Polynomial

abbrev TwoLocusLDPolynomial := MvPolynomial (Fin 3) ℝ
abbrev TwoLocusLDDrift := Derivation ℝ TwoLocusLDPolynomial TwoLocusLDPolynomial

local notation "p" => (MvPolynomial.X (0 : Fin 3) : TwoLocusLDPolynomial)
local notation "q" => (MvPolynomial.X (1 : Fin 3) : TwoLocusLDPolynomial)
local notation "d" => (MvPolynomial.X (2 : Fin 3) : TwoLocusLDPolynomial)

noncomputable def twoLocusSelectionDrift : TwoLocusLDDrift :=
  MvPolynomial.mkDerivation ℝ fun i : Fin 3 =>
    if i = 0 then p * (1 - p) else if i = 1 then d else (1 - 2 * p) * d

noncomputable def twoLocusRecombinationDrift : TwoLocusLDDrift :=
  MvPolynomial.mkDerivation ℝ fun i : Fin 3 => if i = 2 then -d else 0

noncomputable def twoLocusMarkerShear : ℝ[X] →ₗ[ℝ] TwoLocusLDDrift where
  toFun f := MvPolynomial.mkDerivation ℝ fun i : Fin 3 =>
    if i = 1 then Polynomial.aeval p f * d else 0
  map_add' f g := by
    apply MvPolynomial.derivation_ext
    intro i
    by_cases hi : i = 1 <;> simp [hi, add_mul]
  map_smul' r f := by
    apply MvPolynomial.derivation_ext
    intro i
    by_cases hi : i = 1 <;> simp [hi, Algebra.smul_mul_assoc]

@[simp] theorem twoLocusSelectionDrift_X (i : Fin 3) :
    twoLocusSelectionDrift (MvPolynomial.X i) =
      if i = 0 then p * (1 - p) else if i = 1 then d else (1 - 2 * p) * d := by
  simp [twoLocusSelectionDrift]

@[simp] theorem twoLocusRecombinationDrift_X (i : Fin 3) :
    twoLocusRecombinationDrift (MvPolynomial.X i) = if i = 2 then -d else 0 := by
  simp [twoLocusRecombinationDrift]

@[simp] theorem twoLocusMarkerShear_X (f : ℝ[X]) (i : Fin 3) :
    twoLocusMarkerShear f (MvPolynomial.X i) =
      if i = 1 then Polynomial.aeval p f * d else 0 := by
  simp [twoLocusMarkerShear]

private theorem drift_two_eq_zero (D : TwoLocusLDDrift) : D 2 = 0 :=
  D.map_natCast 2

private theorem polynomial_C_two : MvPolynomial.C (σ := Fin 3) (2 : ℝ) = 2 :=
  map_ofNat _ 2

private theorem drift_aeval (D : TwoLocusLDDrift) (f : ℝ[X]) :
    D (Polynomial.aeval p f) = Polynomial.aeval p (Polynomial.derivative f) * D p := by
  simpa only [smul_eq_mul] using D.comp_aeval_eq p f

attribute [local simp] drift_two_eq_zero polynomial_C_two drift_aeval

theorem lie_recombination_selection_twoLocus :
    ⁅twoLocusRecombinationDrift, twoLocusSelectionDrift⁆ = -twoLocusMarkerShear 1 := by
  apply MvPolynomial.derivation_ext
  intro i
  fin_cases i <;>
    simp [Derivation.commutator_apply, Derivation.leibniz, smul_eq_mul]

theorem lie_selection_markerShear_twoLocus (f : ℝ[X]) :
    ⁅twoLocusSelectionDrift, twoLocusMarkerShear f⁆ =
      twoLocusMarkerShear (twoLocusLiePolyStep f) := by
  apply MvPolynomial.derivation_ext
  intro i
  fin_cases i <;>
    simp [Derivation.commutator_apply, Derivation.leibniz,
      twoLocusLiePolyStep, smul_eq_mul, Polynomial.aeval_C]; ring

theorem lie_recombination_markerShear_twoLocus (f : ℝ[X]) :
    ⁅twoLocusRecombinationDrift, twoLocusMarkerShear f⁆ = -twoLocusMarkerShear f := by
  apply MvPolynomial.derivation_ext
  intro i
  fin_cases i <;>
    simp [Derivation.commutator_apply, Derivation.leibniz,
      smul_eq_mul]

theorem lie_markerShear_markerShear_twoLocus (f g : ℝ[X]) :
    ⁅twoLocusMarkerShear f, twoLocusMarkerShear g⁆ = 0 := by
  apply MvPolynomial.derivation_ext
  intro i
  fin_cases i <;>
    simp [Derivation.commutator_apply, Derivation.leibniz,
      smul_eq_mul]

theorem twoLocusMarkerShear_injective : Function.Injective twoLocusMarkerShear := by
  intro f g h
  have hq := congrArg (fun D : TwoLocusLDDrift => D q) h
  have hq' : Polynomial.aeval p f * d = Polynomial.aeval p g * d := by simpa using hq
  have hE := mul_right_cancel₀ (MvPolynomial.X_ne_zero (2 : Fin 3)) hq'
  let r : TwoLocusLDPolynomial →ₐ[ℝ] ℝ[X] := MvPolynomial.aeval fun i : Fin 3 =>
    if i = 0 then Polynomial.X else 0
  have hr : r.comp (Polynomial.aeval p) = AlgHom.id ℝ ℝ[X] := by
    apply Polynomial.algHom_ext
    simp [r]
  have he := congrArg (fun h : TwoLocusLDPolynomial => r h) hE
  simpa only [← AlgHom.comp_apply, hr, AlgHom.id_apply] using he

noncomputable def twoLocusLieIterate : ℕ → TwoLocusLDDrift
  | 0 => twoLocusMarkerShear 1
  | n + 1 => ⁅twoLocusSelectionDrift, twoLocusLieIterate n⁆

theorem twoLocusLieIterate_eq_markerShear (n : ℕ) :
    twoLocusLieIterate n = twoLocusMarkerShear (twoLocusLiePoly n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [twoLocusLieIterate, twoLocusLiePoly, ih, lie_selection_markerShear_twoLocus]

theorem linearIndependent_twoLocusLieIterate :
    LinearIndependent ℝ twoLocusLieIterate := by
  have h := linearIndependent_twoLocusLiePoly.map' twoLocusMarkerShear
    (LinearMap.ker_eq_bot.mpr twoLocusMarkerShear_injective)
  simpa only [Function.comp_def, ← twoLocusLieIterate_eq_markerShear] using h

noncomputable def twoLocusDriftLieAlgebra : LieSubalgebra ℝ TwoLocusLDDrift :=
  LieSubalgebra.lieSpan ℝ TwoLocusLDDrift {twoLocusSelectionDrift, twoLocusRecombinationDrift}

theorem twoLocusLieIterate_mem_driftLieAlgebra (n : ℕ) :
    twoLocusLieIterate n ∈ twoLocusDriftLieAlgebra := by
  have hS : twoLocusSelectionDrift ∈ twoLocusDriftLieAlgebra :=
    LieSubalgebra.subset_lieSpan (by simp)
  have hR : twoLocusRecombinationDrift ∈ twoLocusDriftLieAlgebra :=
    LieSubalgebra.subset_lieSpan (by simp)
  induction n with
  | zero =>
    have h := twoLocusDriftLieAlgebra.lie_mem hR hS
    change twoLocusMarkerShear 1 ∈ twoLocusDriftLieAlgebra.toSubmodule
    rw [lie_recombination_selection_twoLocus] at h
    simpa only [neg_neg] using twoLocusDriftLieAlgebra.neg_mem h
  | succ n ih =>
    exact twoLocusDriftLieAlgebra.lie_mem hS ih

end Rhone.Diffusion
