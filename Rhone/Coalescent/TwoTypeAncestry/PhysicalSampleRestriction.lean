/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.TwoTypeAncestry.StationaryPhysicalInitialization
public import Rhone.Coalescent.ScalingLimits.CanningsSamplingConsistency

/-! # Restriction of the finite physical backward genealogy -/

@[expose] public section

namespace Rhone.MarkovChain.TwoTypeAugmented

open Finset MeasureTheory ProbabilityTheory Rhone.Coalescent

variable {N : ℕ} {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

def restrictPhysicalState (e : α → β) (x : PhysicalState N β) : PhysicalState N α :=
  (x.1, x.2 ∘ e)

theorem restrictPhysicalState_partition (e : α → β) (x : PhysicalState N β) :
    (projectPhysicalLineages (restrictPhysicalState e x).1
      (restrictPhysicalState e x).2).partition = restrictAlong e
        (projectPhysicalLineages x.1 x.2).partition := by
  exact (CanningsModel.restrictAlong_kerPartition e x.2).symm

variable (hN : 0 < N) (w : ℝ) (hw : 0 ≤ w) (ρ ε : unitInterval)

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] in
theorem physicalBackwardSampleRow_map_restrict (e : α → β) (r s : Fin N → Bool) (f : β → Fin N) :
    (physicalBackwardSampleRow hN w hw ρ ε r s f).map (fun g => g ∘ e) =
      physicalBackwardSampleRow hN w hw ρ ε r s (f ∘ e) := by
  unfold physicalBackwardSampleRow
  have hm : Measurable (fun g : β → Fin N => g ∘ e) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply (e i)
  rw [Measure.map_map hm (measurable_of_countable _)]
  rfl

theorem physicalBackwardChain_lumps_restrict (e : α → β) (R : FinChain (Fin N → Bool)) :
    (physicalBackwardChain (α := β) hN w hw ρ ε R).Lumps (restrictPhysicalState e)
      (physicalBackwardChain (α := α) hN w hw ρ ε R) := by
  classical
  intro x y
  let μ r := physicalBackwardSampleRow hN w hw ρ ε r x.1 x.2
  have hm (r : Fin N → Bool) :
      (∑ f : β → Fin N, if (r, f ∘ e) = y then R.P x.1 r * (μ r).real {f}
        else 0) =
        if r = y.1 then R.P x.1 r *
          (physicalBackwardSampleRow hN w hw ρ ε r x.1 (x.2 ∘ e)).real {y.2} else 0 := by
    by_cases hr : r = y.1
    · rw [ite_eq_left hr, ← sum_filter, ← mul_sum, sum_measureReal_singleton]
      have he : (↑(univ.filter (fun f : β → Fin N => (r, f ∘ e) = y)) : Set (β → Fin N)) =
          (fun g : β → Fin N => g ∘ e) ⁻¹' {y.2} := by
        ext f
        simp [hr, Prod.ext_iff]
      rw [he, ← map_measureReal_apply (measurable_of_countable _) (measurableSet_singleton _)]
      exact congrArg (fun ν => R.P x.1 r * ν.real {y.2})
        (physicalBackwardSampleRow_map_restrict hN w hw ρ ε e r x.1 x.2)
    · rw [ite_eq_right hr]
      exact sum_eq_zero fun f _ => ite_eq_right (fun h => hr (congrArg Prod.fst h))
  change (∑ z : PhysicalState N β with restrictPhysicalState e z = y,
    R.P x.1 z.1 * (μ z.1).real {z.2}) = _
  rw [sum_filter, Fintype.sum_prod_type]
  change (∑ r : Fin N → Bool, ∑ f : β → Fin N,
    if (r, f ∘ e) = y then R.P x.1 r * (μ r).real {f} else 0) = _
  simp_rw [hm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rfl

theorem physicalBackwardChain_map_pathLaw_restrict (e : α → β) (R : FinChain (Fin N → Bool))
    (x : PhysicalState N β) :
    ((physicalBackwardChain hN w hw ρ ε R).pathLaw x).map
      (fun ω t => restrictPhysicalState e (ω t)) =
      (physicalBackwardChain hN w hw ρ ε R).pathLaw (restrictPhysicalState e x) :=
  (physicalBackwardChain_lumps_restrict hN w hw ρ ε e R).map_pathLaw x

end Rhone.MarkovChain.TwoTypeAugmented
