module

public import Mathlib

set_option maxSynthPendingDepth 3

@[expose] public section

elab "clear_aux_proof_cache" : command =>
  Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

elab "set_main_module " m:ident : command =>
  Lean.modifyEnv fun env => env.setMainModule m.getId

clear_aux_proof_cache
set_main_module Rhone.Diffusion.WeakSelectionGenerator

namespace Rhone.Diffusion

open MvPolynomial Finset

variable {KA KB : ℕ}

noncomputable def margA (i : Fin KA) : MvPolynomial (Fin KA × Fin KB) ℝ := ∑ j, X (i, j)

noncomputable def margB (j : Fin KB) : MvPolynomial (Fin KA × Fin KB) ℝ := ∑ i, X (i, j)

noncomputable def selDrift (i₀ : Fin KA) :
    Derivation ℝ (MvPolynomial (Fin KA × Fin KB) ℝ) (MvPolynomial (Fin KA × Fin KB) ℝ) :=
  mkDerivation ℝ fun ij => X ij * (C (if ij.1 = i₀ then 1 else 0) - margA i₀)

end Rhone.Diffusion

clear_aux_proof_cache
set_main_module Rhone.Diffusion.TwoLocusGenerator

namespace Rhone.Diffusion

open MvPolynomial Finset

variable {KA KB : ℕ}

def gameteSimplex (KA KB : ℕ) : Set (Fin KA × Fin KB → ℝ) :=
  {x | (∀ g, 0 ≤ x g) ∧ ∑ g, x g = 1}

noncomputable def neutralDrift (θA θB ρ : ℝ) (πA : Fin KA → ℝ) (πB : Fin KB → ℝ)
    (g : Fin KA × Fin KB) : MvPolynomial (Fin KA × Fin KB) ℝ :=
  C θA * (C (πA g.1) * margB g.2 - X g) + C θB * (C (πB g.2) * margA g.1 - X g) +
    C ρ * (margA g.1 * margB g.2 - X g)

noncomputable def neutralGenerator (θA θB ρ : ℝ) (πA : Fin KA → ℝ) (πB : Fin KB → ℝ)
    (f : MvPolynomial (Fin KA × Fin KB) ℝ) : MvPolynomial (Fin KA × Fin KB) ℝ :=
  (∑ g, ∑ h, X g * (C (if g = h then 1 else 0) - X h) * pderiv g (pderiv h f)) +
    ∑ g, neutralDrift θA θB ρ πA πB g * pderiv g f

noncomputable def twoLocusGenerator (θA θB ρ : ℝ) (πA : Fin KA → ℝ) (πB : Fin KB → ℝ)
    (i₀ : Fin KA) (σ : ℝ) (f : MvPolynomial (Fin KA × Fin KB) ℝ) :
    MvPolynomial (Fin KA × Fin KB) ℝ :=
  neutralGenerator θA θB ρ πA πB f + C σ * selDrift i₀ f

end Rhone.Diffusion

clear_aux_proof_cache
set_main_module Rhone.Diffusion.TwoLocusStationary

namespace Rhone.Diffusion

open MvPolynomial Finset Set MeasureTheory

variable {KA KB : ℕ}

def IsStationaryLaw (θA θB ρ : ℝ) (πA : Fin KA → ℝ) (πB : Fin KB → ℝ) (i₀ : Fin KA) (σ : ℝ)
    (ν : Measure (gameteSimplex KA KB)) : Prop :=
  IsProbabilityMeasure ν ∧ ∀ f : MvPolynomial (Fin KA × Fin KB) ℝ,
    ∫ x, eval (x : Fin KA × Fin KB → ℝ) (twoLocusGenerator θA θB ρ πA πB i₀ σ f) ∂ν = 0

end Rhone.Diffusion

clear_aux_proof_cache
set_main_module Palomar.TwoLocusStationaryLaw.Challenge

namespace Rhone.Palomar.TwoLocusStationaryLaw

open MeasureTheory Rhone.Diffusion

variable {KA KB : ℕ}

theorem exists_isStationaryLaw {θA θB ρ : ℝ} (hθA : 0 ≤ θA) (hθB : 0 ≤ θB) (hρ : 0 ≤ ρ)
    {πA : Fin KA → ℝ} {πB : Fin KB → ℝ} (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1) (i₀ : Fin KA) (σ : ℝ) :
    ∃ ν : Measure (gameteSimplex KA KB), IsStationaryLaw θA θB ρ πA πB i₀ σ ν := by
  sorry

theorem stationaryLaw_unique_of_zero {θA θB ρ : ℝ} {πA : Fin KA → ℝ} {πB : Fin KB → ℝ}
    {i₀ : Fin KA} {ν ν' : Measure (gameteSimplex KA KB)} (hθA : 0 < θA) (hθB : 0 < θB)
    (hρ : 0 ≤ ρ) (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1)
    (hν : IsStationaryLaw θA θB ρ πA πB i₀ 0 ν) (hν' : IsStationaryLaw θA θB ρ πA πB i₀ 0 ν') :
    ν = ν' := by
  sorry

end Rhone.Palomar.TwoLocusStationaryLaw
