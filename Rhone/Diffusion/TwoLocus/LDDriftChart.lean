/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.TwoLocus.DriftLie
public import Rhone.Diffusion.TwoLocusGenerator

/-! # The gamete simplex chart for the two-locus drift brackets -/

@[expose] public section

namespace Rhone.Diffusion

open MvPolynomial Finset

abbrev TwoLocusGametePolynomial := MvPolynomial (Fin 2 × Fin 2) ℝ

local notation "p" => (MvPolynomial.X (0 : Fin 3) : TwoLocusLDPolynomial)
local notation "q" => (MvPolynomial.X (1 : Fin 3) : TwoLocusLDPolynomial)
local notation "d" => (MvPolynomial.X (2 : Fin 3) : TwoLocusLDPolynomial)

noncomputable def twoLocusLDChart : TwoLocusGametePolynomial →ₐ[ℝ] TwoLocusLDPolynomial :=
  MvPolynomial.aeval fun g : Fin 2 × Fin 2 =>
    if g.1 = 0 then
      if g.2 = 0 then p * q + d else p * (1 - q) - d
    else if g.2 = 0 then (1 - p) * q - d else (1 - p) * (1 - q) + d

theorem twoLocusLDChart_margA (i : Fin 2) :
    twoLocusLDChart (margA i) = if i = 0 then p else 1 - p := by
  fin_cases i <;> simp [twoLocusLDChart, margA, Fin.sum_univ_two]
  all_goals ring

theorem twoLocusLDChart_margB (j : Fin 2) :
    twoLocusLDChart (margB j) = if j = 0 then q else 1 - q := by
  fin_cases j <;> simp [twoLocusLDChart, margB, Fin.sum_univ_two]
  all_goals ring

theorem twoLocusLDChart_ld :
    twoLocusLDChart (MvPolynomial.X ((0 : Fin 2), (0 : Fin 2)) - margA 0 * margB 0) = d := by
  rw [map_sub, map_mul, twoLocusLDChart_margA, twoLocusLDChart_margB]
  simp [twoLocusLDChart]

noncomputable def twoLocusGameteRecombination :
    Derivation ℝ TwoLocusGametePolynomial TwoLocusGametePolynomial :=
  MvPolynomial.mkDerivation ℝ fun g : Fin 2 × Fin 2 => margA g.1 * margB g.2 - X g

theorem twoLocusLDChart_selection (f : TwoLocusGametePolynomial) :
    twoLocusSelectionDrift (twoLocusLDChart f) = twoLocusLDChart (selDrift 0 f) := by
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f i hf =>
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, hf]
    simp only [smul_eq_mul, map_add, map_mul]
    congr 2
    · obtain ⟨i, j⟩ := i
      rw [selDrift_X, map_mul, map_sub, twoLocusLDChart_margA]
      simp only [twoLocusLDChart, MvPolynomial.aeval_X]
      fin_cases i <;> fin_cases j <;>
        simp [Derivation.leibniz, smul_eq_mul] <;> ring

theorem twoLocusLDChart_recombination (f : TwoLocusGametePolynomial) :
    twoLocusRecombinationDrift (twoLocusLDChart f) =
      twoLocusLDChart (twoLocusGameteRecombination f) := by
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f i hf =>
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, hf]
    simp only [smul_eq_mul, map_add, map_mul]
    congr 2
    · obtain ⟨i, j⟩ := i
      rw [twoLocusGameteRecombination, MvPolynomial.mkDerivation_X,
        map_sub, map_mul, twoLocusLDChart_margA, twoLocusLDChart_margB]
      simp only [twoLocusLDChart, MvPolynomial.aeval_X]
      fin_cases i <;> fin_cases j <;>
        simp [Derivation.leibniz, smul_eq_mul]

noncomputable def twoLocusLDCoordinates : TwoLocusLDPolynomial →ₐ[ℝ] TwoLocusGametePolynomial :=
  MvPolynomial.aeval fun i : Fin 3 =>
    if i = 0 then margA 0 else if i = 1 then margB 0
    else (MvPolynomial.X ((0 : Fin 2), (0 : Fin 2)) - margA 0 * margB 0)

theorem twoLocusLDChart_comp_coordinates :
    twoLocusLDChart.comp twoLocusLDCoordinates = AlgHom.id ℝ TwoLocusLDPolynomial := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply, AlgHom.id_apply, twoLocusLDCoordinates, MvPolynomial.aeval_X]
  fin_cases i <;>
    simp [twoLocusLDChart_margA, twoLocusLDChart_margB, twoLocusLDChart_ld]

theorem twoLocusLDChart_surjective : Function.Surjective twoLocusLDChart := by
  intro f
  refine ⟨twoLocusLDCoordinates f, ?_⟩
  change twoLocusLDChart.comp twoLocusLDCoordinates f = _
  rw [twoLocusLDChart_comp_coordinates]
  rfl

theorem twoLocusGameteRecombination_apply (f : TwoLocusGametePolynomial) :
    twoLocusGameteRecombination f =
      ∑ g : Fin 2 × Fin 2, (margA g.1 * margB g.2 - X g) * pderiv g f := by
  let B (g : Fin 2 × Fin 2) : Derivation ℝ TwoLocusGametePolynomial TwoLocusGametePolynomial :=
    (margA g.1 * margB g.2 - X g) • pderiv g
  have hSum (z : TwoLocusGametePolynomial) : (∑ g, B g) z =
      ∑ g, (margA g.1 * margB g.2 - X g) * pderiv g z := by
    change (Derivation.coeAddMonoidHom (∑ g, B g)) z = _
    simp only [map_sum, LinearMap.sum_apply, Derivation.coeAddMonoidHom_apply]
    simp [B, smul_eq_mul]
  have he : twoLocusGameteRecombination = ∑ g, B g := by
    apply MvPolynomial.derivation_ext
    intro i
    rw [hSum, twoLocusGameteRecombination, mkDerivation_X]
    simp [pderiv_X, Pi.single_apply]
  rw [he, hSum]

theorem neutralGenerator_recombination_unit_difference (θA θB ρ : ℝ)
    (πA πB : Fin 2 → ℝ) (f : TwoLocusGametePolynomial) :
    neutralGenerator θA θB (ρ + 1) πA πB f - neutralGenerator θA θB ρ πA πB f =
      twoLocusGameteRecombination f := by
  rw [twoLocusGameteRecombination_apply]
  simp only [neutralGenerator, add_sub_add_left_eq_sub, ← sum_sub_distrib]
  apply sum_congr rfl
  intro g _
  simp [neutralDrift]
  ring

end Rhone.Diffusion
