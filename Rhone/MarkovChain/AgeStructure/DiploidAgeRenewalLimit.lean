module
public import Rhone.MarkovChain.AgeStructure.DiploidAgeEffectiveLimit
public import Rhone.MarkovChain.AgeStructure.DiploidAgeRenewalPhases

/-! # The finite-age inbreeding limit with sterile ages and renewal gcd one -/

@[expose] public section

namespace Rhone.MarkovChain.DiploidAgePhases

open Finset Filter
open scoped Topology

theorem generation_effective_limit_of_gcd_one {L : ℕ} (p κ : Age L → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (hκ : ∀ i, 0 < κ i)
    (hLast : 0 < p (Fin.last L)) (hg : Nat.setGcd (reproductiveLengths p) = 1)
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0)) (heps : ∀ n, 0 < ε n)
    (hscale : ∀ n j, ε n * κ j < 1) :
    ∃ u : Age L → ℝ, ∃ r : ℕ → ℝ, (∀ i, 0 ≤ u i) ∧ (∑ i, u i = 1) ∧ AgeStationary p u ∧
      (∀ n, r n ∈ Set.Ioo 0 1 ∧ EffectiveSpectrum.IsPerronRoot
        (killedStep p (fun j => ε n*κ j)) (r n)) ∧
      Tendsto (fun n => 2*ε n*EffectiveSize.eigenvalueEffective ((r n)^(generationLength p)))
        atTop (𝓝 ((generationLength p * ∑ j, κ j*((u j)^2-(survivorMass p u j)^2))⁻¹)) := by
  obtain ⟨m,hpow⟩ := phase_positive_power_of_gcd_one p hp hs hLast hg
  exact generation_effective_limit_of_primitive p κ hp hs hκ ε hε heps hscale m hpow

theorem gcd_one_of_consecutive_fertile_ages {L : ℕ} (p : Age L → ℝ)
    (i j : Age L) (hij : j.val = i.val + 1) (hpi : 0 < p i) (hpj : 0 < p j) :
    Nat.setGcd (reproductiveLengths p) = 1 := by
  have ha := Nat.setGcd_dvd_of_mem (s := reproductiveLengths p) (n := i.val+1) ⟨i,hpi,rfl⟩
  have hb := Nat.setGcd_dvd_of_mem (s := reproductiveLengths p) (n := j.val+1) ⟨j,hpj,rfl⟩
  rw [hij] at hb
  exact Nat.dvd_one.mp ((Nat.dvd_add_iff_right ha (n := 1)).mpr hb)

end Rhone.MarkovChain.DiploidAgePhases
