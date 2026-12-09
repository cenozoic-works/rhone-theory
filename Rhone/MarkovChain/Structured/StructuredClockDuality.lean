module
public import Rhone.MarkovChain.Structured.StructuredMoranDiffusionProblem
public import Rhone.MarkovChain.JumpProcesses.TimeChangedReward

@[expose] public section
noncomputable section

open MeasureTheory
open scoped NNReal ENNReal

namespace Rhone.Probability.StructuredClockDuality

open Rhone.MarkovChain
open StructuredMoranCompactFDD StructuredMoranProductProcess
open StructuredMoranDiffusionProblem
open StructuredFlemingViotHorizon (Counts spatialChain)

variable {S : Type} [Fintype S] [DecidableEq S]

local instance {D : ℕ} : MeasurableSpace (Counts S D) := ⊤
local instance {D : ℕ} : DiscreteMeasurableSpace (Counts S D) := ⟨fun _ => trivial⟩
local instance {D : ℕ} : TopologicalSpace (Counts S D) := ⊥
local instance {D : ℕ} : DiscreteTopology (Counts S D) := ⟨rfl⟩

theorem lineageOperator_eq_jumpHold_integral {D : ℕ} (q : S → S → ℝ)
    (hq : ∀ i j, 0 ≤ q i j) (n : Counts S D) (x : Cube S) (u : ℝ≥0) :
    lineageOperator q hq (u : ℝ) n x =
      ∫ p, atom ((spatialChain D q hq).observedState (u : ℝ) p) x
        ∂(spatialChain D q hq).jumpHoldLaw n := by
  classical
  let R := spatialChain D q hq
  let e := R.observedState (u : ℝ)
  have he : Measurable e := R.measurable_observedState.comp
    (measurable_const.prodMk measurable_id)
  let f (b : Counts S D) := atom b x
  change _ = ∫ p, f (e p) ∂R.jumpHoldLaw n
  rw [← integral_map he.aemeasurable ((Measurable.of_discrete : Measurable f).aestronglyMeasurable)]
  simp only [lineageOperator, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
    integral_fintype .of_finite]
  apply Finset.sum_congr rfl
  intro b _
  rw [measureReal_def, R.observed_time_mass n b u]
  change R.semigroup (u : ℝ) n b * f b =
    (ENNReal.ofReal (R.semigroup (u : ℝ) n b)).toReal * f b
  exact (congrArg (fun z : ℝ => z * f b)
    (ENNReal.toReal_ofReal (R.semigroup_nonneg u.property n b))).symm

theorem common_clock_duality (q : S → S → ℝ) (hq : ∀ i j, 0 ≤ q i j)
    (x : Cube S) :
    ∃ (P : ProbabilityMeasure (Path S)) (Y : ℝ≥0 → Path S → Cube S),
      (∀ t, Measurable (Y t)) ∧ (∀ p, Continuous (fun t => Y t p)) ∧
      Y 0 =ᵐ[(P : Measure _)] (fun _ => x) ∧
      ∀ clock : ℝ≥0 → ℝ≥0, Continuous clock → Monotone clock → clock 0 = 0 →
        (∀ p, Continuous (fun t => Y (clock t) p)) ∧
        ∀ {D : ℕ} (n : Counts S D) (t : ℝ≥0),
          (∫ p, atom n (Y (clock t) p) ∂(P : Measure _)) =
            ∫ p, atom ((spatialChain D q hq).observedState (clock t : ℝ) p) x
              ∂(spatialChain D q hq).jumpHoldLaw n := by
  obtain ⟨P,Y,hY,hC,h0,hD,_⟩ := diffusion_identification q hq x
  refine ⟨P,Y,hY,hC,h0,fun clock hc _ _ => ⟨fun p => (hC p).comp hc,?_⟩⟩
  intro D n t
  rw [one_date_moment_of_historyDynkin P Y hY hC q hq hD x h0,
    lineageOperator_eq_jumpHold_integral]

end Rhone.Probability.StructuredClockDuality
