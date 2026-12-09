module

public import Rhone.Diffusion.TwoLocusStationary
public import Rhone.Coalescent.TwoLocusStationaryUniqueness

@[expose] public section

namespace Rhone.Palomar.TwoLocusStationaryLaw

open MeasureTheory Rhone.Diffusion

variable {KA KB : ℕ}

theorem exists_isStationaryLaw {θA θB ρ : ℝ} (hθA : 0 ≤ θA) (hθB : 0 ≤ θB) (hρ : 0 ≤ ρ)
    {πA : Fin KA → ℝ} {πB : Fin KB → ℝ} (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1) (i₀ : Fin KA) (σ : ℝ) :
    ∃ ν : Measure (gameteSimplex KA KB), IsStationaryLaw θA θB ρ πA πB i₀ σ ν :=
  Rhone.Diffusion.exists_isStationaryLaw hθA hθB hρ hπA0 hπB0 hπA hπB i₀ σ

theorem stationaryLaw_unique_of_zero {θA θB ρ : ℝ} {πA : Fin KA → ℝ} {πB : Fin KB → ℝ}
    {i₀ : Fin KA} {ν ν' : Measure (gameteSimplex KA KB)} (hθA : 0 < θA) (hθB : 0 < θB)
    (hρ : 0 ≤ ρ) (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1)
    (hν : IsStationaryLaw θA θB ρ πA πB i₀ 0 ν) (hν' : IsStationaryLaw θA θB ρ πA πB i₀ 0 ν') :
    ν = ν' :=
  hν.eq_of_zero hθA hθB hρ hπA hπB hν'

end Rhone.Palomar.TwoLocusStationaryLaw
