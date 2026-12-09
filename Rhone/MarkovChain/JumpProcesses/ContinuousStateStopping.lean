/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.JumpProcesses.DiscreteStateStopping

/-! # Feller conditioning at finite stopping times -/

@[expose] public section

namespace Rhone.MarkovChain

open MeasureTheory Filter Topology
open scoped NNReal

variable {Ω S : Type*} [MeasurableSpace Ω] [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
variable {F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)}
variable {μ : Measure Ω} [IsFiniteMeasure μ] {X : ℝ≥0 → Ω → S}
variable (hX : ∀ t, Measurable[F t] (X t)) (g k : S → ℝ) {C : ℝ}
  (hgC : ∀ i, ‖g i‖ ≤ C) (hkC : ∀ i, ‖k i‖ ≤ C) (d : ℝ≥0)

include hX hgC hkC in
theorem setIntegral_stopped_of_continuous_payoffs
    (hg : Continuous g) (hk : Continuous k)
    (hRight : ∀ᵐ p ∂μ, IsRightContinuous (fun t => X t p))
    (hMarkov : ∀ t {A : Set Ω}, MeasurableSet[F t] A →
      (∫ p in A, k (X t p) ∂μ) = ∫ p in A, g (X (t + d) p) ∂μ)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime F (fun p => (τ p : WithTop ℝ≥0)))
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A) :
    (∫ p in A, k (X (τ p) p) ∂μ) = ∫ p in A, g (X (τ p + d) p) ∂μ := by
  let τm (m : ℕ) (p : Ω) := dyadicCeilTime m (τ p)
  have hStop (m : ℕ) : IsStoppingTime F (fun p => (τm m p : WithTop ℝ≥0)) :=
    isStoppingTime_dyadicCeilTime hτ m
  have hRange (m : ℕ) : (Set.range (τm m)).Countable :=
    (countable_range_dyadicCeilTime m).mono (by rintro _ ⟨p, rfl⟩; exact ⟨τ p, rfl⟩)
  have hAm (m : ℕ) : MeasurableSet[(hStop m).measurableSpace] A :=
    hτ.measurableSpace_mono (hStop m)
      (fun p => WithTop.coe_le_coe.mpr (le_dyadicCeilTime m (τ p))) _ hA
  let f (s : Ω → ℝ≥0) (p : Ω) := k (X (s p) p)
  let q (s : Ω → ℝ≥0) (p : Ω) := g (X (s p + d) p)
  have hY (t : ℝ≥0) : Measurable (X t) := (hX t).mono (F.le t) le_rfl
  have hf (m : ℕ) : Measurable (f (τm m)) :=
    measurable_stoppingTime_comp_of_countable_range (hStop m) (hRange m)
      (fun t => hk.measurable.comp (hY t))
  have hq (m : ℕ) : Measurable (q (τm m)) :=
    measurable_stoppingTime_comp_of_countable_range (hStop m) (hRange m)
      (fun t => hg.measurable.comp (hY (t + d)))
  let ν := μ.restrict A
  have hF : Tendsto (fun m => ∫ p, f (τm m) p ∂ν) atTop (𝓝 (∫ p, f τ p ∂ν)) :=
    tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun m => (hf m).aestronglyMeasurable) (integrable_const _)
      (fun _ => ae_of_all _ fun _ => hkC _) (ae_restrict_of_ae (hRight.mono fun p hp => by
        exact hk.continuousAt.tendsto.comp
          (tendsto_comp_of_rightContinuous_of_eventually_ge hp (tendsto_dyadicCeilTime (τ p))
            (Eventually.of_forall fun m => le_dyadicCeilTime m (τ p)))))
  have hQ : Tendsto (fun m => ∫ p, q (τm m) p ∂ν) atTop (𝓝 (∫ p, q τ p ∂ν)) :=
    tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun m => (hq m).aestronglyMeasurable) (integrable_const _)
      (fun _ => ae_of_all _ fun _ => hgC _) (ae_restrict_of_ae (hRight.mono fun p hp => by
        exact hg.continuousAt.tendsto.comp
          (tendsto_comp_of_rightContinuous_of_eventually_ge hp
            ((tendsto_dyadicCeilTime (τ p)).add_const d)
            (Eventually.of_forall fun m => add_le_add_left (le_dyadicCeilTime m (τ p)) d))))
  have he (m : ℕ) : (∫ p, f (τm m) p ∂ν) = ∫ p, q (τm m) p ∂ν :=
    setIntegral_stopped_of_countable_range hX g k hg.measurable hk.measurable hgC hkC d hMarkov
      (hStop m) (hRange m) (hAm m)
  exact tendsto_nhds_unique hF (hQ.congr (fun m => (he m).symm))

end Rhone.MarkovChain
