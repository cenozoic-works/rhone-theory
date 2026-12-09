/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.LinkedSelection.RosterPath
public import Rhone.MarkovChain.WrightFisher.Information
public import Rhone.MarkovChain.LumpingTrajectory

/-! # The selected count path in the physical linked pedigree -/

@[expose] public section
namespace Rhone.MarkovChain.TwoTypeAugmented

open MeasureTheory ProbabilityTheory Finset Set
open scoped ENNReal

variable {N : ℕ}

abbrev LinkedGeneration (N : ℕ) := Fin N → Fin N × Bool

def linkedGenerationCount (z : LinkedGeneration N) : Fin (N+1) :=
  twoTypeRosterCountIndex (fun i => (z i).2)

noncomputable def linkedGenerationRow (hN : 0 < N) (s : ℝ) (r : unitInterval)
    (z : LinkedGeneration N) : Measure (LinkedGeneration N) :=
  Measure.pi (fun _ => physicalLinkedChild hN (Real.exp s) (Real.exp_pos s) r (fun i => (z i).2))

instance (hN : 0 < N) (s : ℝ) (r : unitInterval) (z : LinkedGeneration N) :
    IsProbabilityMeasure (linkedGenerationRow hN s r z) := by
  let : IsProbabilityMeasure (physicalLinkedChild hN (Real.exp s) (Real.exp_pos s) r (fun i => (z i).2)) :=
    recombiningChild_probability _ _ _
  unfold linkedGenerationRow
  infer_instance

noncomputable def linkedGenerationChain (hN : 0 < N) (s : ℝ) (r : unitInterval) :
    FinChain (LinkedGeneration N) where
  P z v := (linkedGenerationRow hN s r z).real {v}
  nonneg _ _ := ENNReal.toReal_nonneg
  row_sum z := by rw [sum_measureReal_singleton,Finset.coe_univ,probReal_univ]

theorem highParentFraction_exp (hN : 0 < N) (s : ℝ) (j : Fin (N+1)) :
    highParentFraction N (Real.exp s) j = wfSelectedFrequency s (((j:ℕ):ℝ)/N) := by
  have hn : (N:ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  unfold highParentFraction wfSelectedFrequency wfSelectionNormalizer
  rw [show 1-((j:ℕ):ℝ)/N+Real.exp s*(((j:ℕ):ℝ)/N) =
      ((((j:ℕ):ℝ)*Real.exp s+((N:ℝ)-(j:ℕ)))/N) by field_simp; ring]
  rw [div_div_eq_mul_div,mul_assoc,div_mul_cancel₀ _ hn,mul_comm (Real.exp s)]

theorem linkedGeneration_lumps (hN : 0 < N) (s : ℝ) (r : unitInterval) :
    (linkedGenerationChain hN s r).Lumps linkedGenerationCount (wfSelectedChain N s) := by
  intro z j
  let x i := (z i).2
  let p := rosterChildParameter (Real.exp s) (Real.exp_pos s).le 1 0 x
  let μ := physicalLinkedChild hN (Real.exp s) (Real.exp_pos s) r x
  let : IsProbabilityMeasure μ := recombiningChild_probability _ _ _
  have hp : (p:ℝ) = wfSelectedFrequency s (((linkedGenerationCount z:ℕ):ℝ)/N) := by
    simpa [p,rosterChildParameter,highChildProb,linkedGenerationCount,twoTypeRosterCountIndex,x] using highParentFraction_exp hN s (linkedGenerationCount z)
  have hm := twoTypeRosterCount_map_iidPairs (n:=N) μ p (physicalLinkedChild_selected hN _ _ r x)
  have he : (↑(univ.filter fun v : LinkedGeneration N => linkedGenerationCount v = j) : Set _) =
      (fun v : LinkedGeneration N => twoTypeRosterCount (fun i => (v i).2)) ⁻¹' {j.val} := by
    ext v
    simp [linkedGenerationCount,twoTypeRosterCountIndex,Fin.ext_iff]
  change (∑ v with linkedGenerationCount v = j, (Measure.pi (fun _ : Fin N => μ)).real {v}) = _
  rw [sum_measureReal_singleton,he,← map_measureReal_apply (measurable_of_countable _)
    (measurableSet_singleton j.val),hm,binomial_real_singleton]
  change binomRow N (p:ℝ) j = binomRow N _ j
  rw [hp]

theorem linkedGeneration_counts_pathLaw (hN : 0 < N) (s : ℝ) (r : unitInterval) (z : LinkedGeneration N) :
    ((linkedGenerationChain hN s r).pathLaw z).map (fun ω t => linkedGenerationCount (ω t)) =
      (wfSelectedChain N s).pathLaw (linkedGenerationCount z) :=
  (linkedGeneration_lumps hN s r).map_pathLaw z

end Rhone.MarkovChain.TwoTypeAugmented
