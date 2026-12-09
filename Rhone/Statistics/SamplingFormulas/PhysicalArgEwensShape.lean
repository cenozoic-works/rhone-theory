/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.ExchangeablePartition.PhysicalEsfPair
public import Rhone.Statistics.TwoLocusEwens

/-! The allele-count profile of a physically clocked ARG marginal. -/

@[expose] public section

namespace Rhone.Statistics

open Finset MeasureTheory Coalescent Coalescent.EsfPair
open scoped NNReal

variable {n : ℕ} {θA θB ρ : ℝ}

/-- For either locus, the coefficient of a size profile is the Ewens mass
with multiplicities `p.parts.count j` and the locus's own mutation parameter. -/
theorem physicalArgEwens_sizeProfile (hA : 0 < θA) (hB : 0 < θB) (hρ : 0 ≤ ρ)
    (p : Nat.Partition n) :
    (∑ ζA : Blocks n, if ζA.val.map Finset.card = p.parts then
      ∑ ζB : Blocks n, markedArgPartitionMass hA hB hρ ζA ζB else 0) =
      (n.factorial : ℝ) / (ascPochhammer ℝ n).eval θA *
        ∏ j ∈ Icc 1 n, (θA / j) ^ p.parts.count j / (p.parts.count j).factorial ∧
    (∑ ζB : Blocks n, if ζB.val.map Finset.card = p.parts then
      ∑ ζA : Blocks n, markedArgPartitionMass hA hB hρ ζA ζB else 0) =
      (n.factorial : ℝ) / (ascPochhammer ℝ n).eval θB *
        ∏ j ∈ Icc 1 n, (θB / j) ^ p.parts.count j / (p.parts.count j).factorial := by
  simp only [markedArgPartitionMass_eq, ← Rhone.Probability.esf_eq_prod]
  exact ⟨sum_esfKernel_blockType_eq_esf hA hB hρ p, sum_margB_blockType_eq_esf hA hB hρ p⟩


/-- The frozen-clade observables coincide with the one-locus
infinite-alleles observables under each locus's own physical mark rate. -/
theorem physicalArgEwens_markedKingman (θA θB : ℝ≥0) {ρ : ℝ}
    (hA : 0 < (θA : ℝ)) (hB : 0 < (θB : ℝ)) (hρ : 0 ≤ ρ)
    (ζA ζB : Blocks n) :
    (∑ v : Blocks n, markedArgPartitionMass hA hB hρ ζA v) =
      (markedKingmanLaw n θA).real {x | (allelicFinpartition n x).parts = ζA} ∧
    (∑ u : Blocks n, markedArgPartitionMass hA hB hρ u ζB) =
      (markedKingmanLaw n θB).real {x | (allelicFinpartition n x).parts = ζB} := by
  simp only [markedArgPartitionMass_eq]
  exact ⟨sum_esfKernel_eq_markedKingman θA hA hB hρ ζA,
    margB_eq_markedKingman θB hA hB hρ ζB⟩

end Rhone.Statistics
