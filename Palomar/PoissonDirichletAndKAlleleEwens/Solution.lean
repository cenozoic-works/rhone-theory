module

public import Rhone.Statistics.SamplingFormulas.FlemingViotEwens
public import Rhone.Statistics.SamplingFormulas.WrightFisherKAlleleEwens
public import Rhone.Statistics.SamplingFormulas.MoranEwensGenealogy

set_option maxSynthPendingDepth 3

@[expose] public section

namespace Rhone.Palomar.PoissonDirichletAndKAlleleEwens

open Finset Matrix MeasureTheory
open Rhone.Coalescent Rhone.Statistics Rhone.Statistics.MoranEwensGenealogy
open scoped NNReal

/-- One-step transition probability matrix induced by a finite Moran event action. -/
noncomputable def eventTransition {N : ℕ} {S : Type*} [DecidableEq S] (u : ℝ)
    (action : Event N → S → S) (x y : S) : ℝ :=
  ∑ e : Event N, if action e x = y then eventWeight u e else 0

/-- Discrete measurable space on `Option (Constraints N κ)` for backward Moran constraint chains. -/
local instance moranConstraintsMeasurableSpace (N : ℕ) (κ : Type*) :
    MeasurableSpace (Option (Constraints N κ)) := ⊤

/-- Discrete measurable space witness on `Option (Constraints N κ)`. -/
local instance moranConstraintsDiscreteMeasurableSpace (N : ℕ) (κ : Type*) :
    DiscreteMeasurableSpace (Option (Constraints N κ)) :=
  ⟨fun _ => trivial⟩

/-- At any stationary law of the actual finite Moran roster chain (which exists for every
`N > 0` and `0 < u < 1`), the unordered sample size-profile probabilities at any fixed physical
embedding `sample : Fin m ↪ Fin N` obey Ewens' sampling formula with `θ = N u / (1 - u)`.
Source: ewens1972; moran1958; berestycki2009. -/
theorem stationarySampleProfile_eq_esf {N : ℕ} (hN : 0 < N) {u : ℝ}
    (hu : 0 < u) (hu' : u < 1) :
    ∃ (fresh : Roster N → Fin (N + 1)) (C : Rhone.MarkovChain.FinChain (Roster N)),
      (∀ z i, fresh z ≠ z i) ∧
      (∀ z z', C.P z z' = eventTransition u (fun e w => forwardEvent e (fresh w) w) z z') ∧
      (∃ π : Roster N → ℝ, (∀ z, 0 ≤ π z) ∧ (∑ z, π z = 1) ∧ π ᵥ* C.P = π) ∧
      (∀ (π : Roster N → ℝ), (∑ z, π z = 1) → π ᵥ* C.P = π →
        ∀ (m : ℕ) (sample : Fin m ↪ Fin N) (profile : Nat.Partition m),
          (∑ z, π z *
            (if (sampleFinpartition z sample).parts.val.map Finset.card = profile.parts
              then 1 else 0)) =
            Rhone.Probability.esf ((N : ℝ) * u / (1 - u)) profile) :=
  ⟨freshName, forwardChain hN hu.le hu'.le, freshName_ne,
    fun z z' => Finset.sum_congr rfl fun e _ => by
      by_cases h : forwardEvent e (freshName z) z = z' <;> simp [h],
    forwardChain_exists_stationary hN hu.le hu'.le,
    fun π hπsum hπ _ sample profile =>
      MoranEwensGenealogy.stationarySampleProfile_eq_esf hN hu hu' π hπsum hπ sample profile⟩

end Rhone.Palomar.PoissonDirichletAndKAlleleEwens
