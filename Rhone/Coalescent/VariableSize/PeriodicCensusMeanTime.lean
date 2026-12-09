/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.VariableSize.ChangingCensusWFFixation
public import Rhone.Coalescent.VariableSize.PeriodicAtomicMoranFixation
public import Rhone.MarkovChain.WrightFisher.DiploidCensusAbsorption

/-! # Mean time to loss or fixation on a finite periodic census

Each application of the phase-lifted kernel counts as one step. In the Moran model
this is one replacement followed by the single-copy moves to the next census.
-/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain.PeriodicCensusMeanTime

/-- Count one generation per advance and stop at the first monomorphic count. -/
theorem haploid {k : ℕ} (N : Fin (k + 1) → ℕ) (hN : ∀ a, 0 < N a) :
    MeanTimeSpec
      (ChangingCensusWFFixation.chain (ChangingCensusWFFixation.periodicEnvironment k) hN)
      (ChangingCensusCanningsFixation.boundary N) :=
  finchain_mean_time (ChangingCensusWFFixation.boundary_absorbing _ hN)
    (ChangingCensusWFFixation.reaches_boundary _ hN)

/-- The deterministic diploid lift advances one generation, sampling 2 * N copies. -/
theorem diploid {k : ℕ} (N : Fin (k + 1) → ℕ) (hN : ∀ a, 0 < N a) :
    MeanTimeSpec (WrightFisherDiploidCensusAbsorption.chain N hN (fun a => a + 1))
      (WrightFisherDiploidCensusAbsorption.boundary N) :=
  WrightFisherDiploidCensusAbsorption.mean_absorption_spec N hN _

open ChangingCensusCanningsFixation in
/-- A periodic exchangeable offspring law has a finite mean when its endpoints are accessible. -/
theorem cannings {k : ℕ} {N : Fin (k + 1) → ℕ} {Ω : Fin (k + 1) → Type*}
    [∀ a, Fintype (Ω a)]
    (W : ∀ a, Rhone.Coalescent.VariableCanningsIbd.OffspringLaw (N a) (N (a + 1)) (Ω a))
    (hR : (chain W).Reaches (boundary N)) : MeanTimeSpec (chain W) (boundary N) :=
  finchain_mean_time (boundary_absorbing W) hR

open ChangingCensusCanningsFixation in
/-- Uniform weak compositions enable a sweep at each phase for every positive census. -/
theorem cannings_uniform {k : ℕ} (N : Fin (k + 1) → ℕ) (hN : ∀ a, 0 < N a) :
    let W := fun a => uniformCompositions (N a) (N (a + 1)) (hN a)
    MeanTimeSpec (chain W) (boundary N) :=
  cannings _ (reaches_of_sweep _ fun a => uniformCompositions_hasSweep _ _ (hN a))

open PeriodicAtomicMoranFixation in
/-- The clock counts complete stages, including the stage that first enters the boundary. -/
theorem moran {k : ℕ} (N : Fin (k + 1) → ℕ) (hN : ∀ a, 0 < N a) :
    MeanTimeSpec (chain hN (fun a => a + 1)) (ChangingCensusCanningsFixation.boundary N) :=
  finchain_mean_time (boundary_absorbing hN _) (reaches_boundary hN _)

end Rhone.MarkovChain.PeriodicCensusMeanTime
