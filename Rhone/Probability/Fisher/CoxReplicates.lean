/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Probability.Fisher.Cox
public import Rhone.Probability.Fisher.ProductDensity

/-! # Likelihood density of independent Cox-count replicates -/

@[expose] public section
namespace Rhone.Probability.Fisher
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

theorem coxReplicateLaw_eq_withDensity (ρ : Measure ℝ≥0) [IsProbabilityMeasure ρ]
    (n : ℕ) (t : ℝ) :
    Measure.pi (fun _ : Fin n => coxCountLaw ρ t) =
      (Measure.pi (fun _ : Fin n => coxCountLaw ρ 0)).withDensity
        (fun z => ENNReal.ofReal (Real.exp (∑ k : Fin n, coxLogRatio t (z k)))) := by
  let f : (ℝ≥0 × ℕ) → ℝ≥0∞ := fun z => ENNReal.ofReal (Real.exp (coxLogRatio t z))
  have hm : AEMeasurable f (coxCountLaw ρ 0) := by
    apply Measurable.aemeasurable
    dsimp [f, coxLogRatio]
    fun_prop
  have hs : SigmaFinite ((coxCountLaw ρ 0).withDensity f) := by
    change SigmaFinite ((coxCountLaw ρ 0).withDensity
      (fun z => ENNReal.ofReal (Real.exp (coxLogRatio t z))))
    rw [← coxCountLaw_eq_withDensity ρ t]
    infer_instance
  let := hs
  calc
    Measure.pi (fun _ : Fin n => coxCountLaw ρ t) =
        Measure.pi (fun _ : Fin n => (coxCountLaw ρ 0).withDensity f) := by
      simp_rw [coxCountLaw_eq_withDensity ρ t]
      rfl
    _ = (Measure.pi (fun _ : Fin n => coxCountLaw ρ 0)).withDensity
        (fun z => ∏ k : Fin n, f (z k)) := MeasureProduct.pi_withDensity (fun _ => hm)
    _ = (Measure.pi (fun _ : Fin n => coxCountLaw ρ 0)).withDensity
        (fun z => ENNReal.ofReal (Real.exp (∑ k : Fin n, coxLogRatio t (z k)))) := by
      congr 1
      funext z
      dsimp [f]
      rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]

end Rhone.Probability.Fisher
