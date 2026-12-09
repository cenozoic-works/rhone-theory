/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.DiffusionLineageCountDuality
public import Rhone.Coalescent.Duality.WrightFisherKingmanCalendarDuality
public import Rhone.Coalescent.OverlappingGenerations.MoranOverlapLimitDuality
public import Rhone.Coalescent.Duality.WrightFisherWeylMutationProcess
public import Rhone.Diffusion.WrightFisher.Selection.MutationLaw
public import Rhone.Diffusion.WrightFisher.Selection.UnboundedDual
public import Rhone.Diffusion.GeneratorC2
public import Rhone.MarkovChain.Structured.StructuredClockDuality

/-!
# Process-level duality pairs for finite-type Fleming–Viot diffusions

Process-level duality theorems and sign/direction refutations for Fleming–Viot diffusions:
- neutral, varying size, overlapping generations, and structure (plus transposed-`q` refutation),
- mutation (biallelic two-way mutation Weyl semigroup),
- selection (deleterious-allele unbounded ASG dual, plus favoured-allele sign refutation).

Source: berestycki2009, Thm 2.6, Thm 2.7 Eq. (34), sec. 5.1.4 Eq. (143);
gonzalez_casanova_spano2018, Prop. 2.9 Eq. (17), Prop. 3.8;
birkner_blath_mohle_steinrucken_tams2009, Lemma 5.1 Eq. (5.1), Lemma 6.1. -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent.FVDuality

open MeasureTheory Filter Topology Set Finset
open Rhone.Diffusion Rhone.MarkovChain Rhone.Coalescent
open Rhone.Probability.StructuredMoranCompactFDD
open Rhone.Probability.StructuredMoranProductProcess
open Rhone.Probability.StructuredMoranDiffusionProblem
open Rhone.Probability.StructuredClockDuality
open Rhone.Probability.StructuredFlemingViotHorizon (Counts spatialChain)
open Rhone.Probability.StructuredFlemingViotCylinder (State generator kingmanLineageGenerator)
open scoped NNReal

/-- Neutral biallelic Fleming–Viot / Wright–Fisher diffusion moment duality against
Kingman's partition lineage-count process. -/
theorem flemingViot_neutral_biallelic_duality {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ∃! P : Measure C(ℝ≥0, ℝ), IsWrightFisherDiffusionLaw x P ∧
      ∀ (n : ℕ) (t : ℝ≥0), ∫ w, w t ^ n ∂P =
        ∫ p, x ^ lineageCountAt n t p ∂((partitionChain (Fin n)).jumpHoldLaw ⊥) :=
  existsUnique_wfLaw_lineageCount_duality hx

/-- Common deterministic monotone clock duality for the neutral biallelic
Fleming–Viot diffusion. -/
theorem flemingViot_varying_n_biallelic_duality {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (R : ℝ≥0 →o ℝ≥0) :
    ∃! P : Measure C(ℝ≥0, ℝ), IsWrightFisherDiffusionLaw x P ∧
      ∀ (n : ℕ) (t : ℝ≥0),
        (∫ w : ℝ≥0 → ℝ, w t ^ n ∂wfCalendarObservationLaw R P) =
          ∫ b : ℝ≥0 → ℕ, x ^ b t ∂kingmanCalendarLineageLaw R n := by
  obtain ⟨P, hP⟩ := wrightFisherDiffusionLaw_exists hx
  refine ⟨P, ⟨hP, fun n t => kingman_calendar_lineage_moment_duality hP R n t⟩, ?_⟩
  intro Q hQ
  exact hQ.1.unique hP

/-- Neutral Moran overlap limit (`M^2 / 2` time scale) and Kingman lineage-count
duality. -/
theorem flemingViot_overlapping_generations_duality {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ∃! P : Measure C(ℝ≥0, ℝ), IsWrightFisherDiffusionLaw x P ∧
      (∀ (n : ℕ) (t : ℝ≥0), ∫ w, w t ^ n ∂P =
        ∫ p, x ^ lineageCountAt n t p ∂((partitionChain (Fin n)).jumpHoldLaw ⊥)) ∧
      (∀ (i : ∀ M : ℕ, Fin (M + 1)),
        Tendsto (fun M : ℕ => ((i M : ℕ) : ℝ) / M) atTop (𝓝 x) →
        ∀ (n : ℕ) (t : ℝ≥0),
          Tendsto (fun M : ℕ => ∫ ω,
            (rescaledPath ((M : ℝ) ^ 2 / 2) (fun m => ((ω m : ℕ) : ℝ) / M) t) ^ n
            ∂((moranChain M 1 one_pos).pathLaw (i M))) atTop
            (𝓝 (∫ p, x ^ lineageCountAt n t p ∂((partitionChain (Fin n)).jumpHoldLaw ⊥)))) := by
  obtain ⟨P, hP⟩ := wrightFisherDiffusionLaw_exists hx
  refine ⟨P, ⟨hP, wf_lineageCount_duality hP,
    fun i hi n t => moran_overlap_moment_tendsto_lineageCount i hi hP n t⟩, ?_⟩
  intro Q hQ
  exact hQ.1.unique hP

section Structure

variable {S : Type} [Fintype S] [DecidableEq S]

local instance {D : ℕ} : MeasurableSpace (Counts S D) := ⊤
local instance {D : ℕ} : DiscreteMeasurableSpace (Counts S D) := ⟨fun _ => trivial⟩

/-- Interacting biallelic Fleming–Viot / Wright–Fisher diffusion on a finite site set `S`
with migration `q`, dual to the spatial Kingman jump-hold chain with matching migration
-/
theorem flemingViot_structure_duality
    (q : S → S → ℝ) (hq : ∀ i j, 0 ≤ q i j) (x : Cube S) :
    ∃ (P : ProbabilityMeasure (Path S)) (Y : ℝ≥0 → Path S → Cube S),
      (∀ t, Measurable (Y t)) ∧ (∀ p, Continuous (fun t => Y t p)) ∧
      Y 0 =ᵐ[(P : Measure _)] (fun _ => x) ∧
      HistoryDynkin q hq (P : Measure _) Y ∧
      ∀ {D : ℕ} (n : Counts S D) (t : ℝ≥0),
        (∫ p, atom n (Y t p) ∂(P : Measure _)) =
          ∫ p, atom ((spatialChain D q hq).observedState (t : ℝ) p) x
            ∂(spatialChain D q hq).jumpHoldLaw n := by
  obtain ⟨P, Y, hY, hC, h0, hD, _⟩ := diffusion_identification q hq x
  refine ⟨P, Y, hY, hC, h0, hD, ?_⟩
  intro D n t
  rw [one_date_moment_of_historyDynkin P Y hY hC q hq hD x h0 n t,
    lineageOperator_eq_jumpHold_integral q hq n x t]

end Structure

/-- Transposed migration refutation for interacting Fleming–Viot diffusions:
for asymmetric `q`, forward gene flow into `i` from `j` at rate `q i j` is NOT dual to a
lineage in `i` jumping to `j` at rate `q j i` (`1 ≠ 1/2`). -/
theorem flemingViot_structure_transposed_q_fails :
    ∃ (z : State (Fin 2)) (q : Fin 2 → Fin 2 → ℝ) (n : Fin 2 → ℕ),
      generator q z n ≠ kingmanLineageGenerator (fun i j => q j i) z.freq n := by
  obtain ⟨z, q, n, h1, h2⟩ :=
    Rhone.Probability.StructuredFlemingViotCylinder.reversed_migration_witness
  refine ⟨z, q, n, ?_⟩
  rw [h1, h2]
  norm_num

/-- Biallelic Fleming–Viot diffusion with two-way mutation rates `(a, b)`:
unique path law and exact moment duality with the Weyl mutation dual semigroup
(two-type process level). -/
theorem flemingViot_mutation_biallelic_duality {a b x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : x ∈ Icc (0 : ℝ) 1) :
    ∃! P : Measure C(ℝ≥0, ℝ),
      IsWrightFisherSelectionMutationDiffusionLaw 0 a b x P ∧
      ∀ (K : ℕ) (n : Fin (K + 1)) (t : ℝ≥0),
        (∫ w, w t ^ n.val ∂P) =
          ∑ j, (wfTruncatedDualChain 0 a b le_rfl ha hb K).semigroup t (some n) j *
            wfTruncatedDualMonomial K x j := by
  obtain ⟨P, hP, hU⟩ := wrightFisherSelectionMutationDiffusionLaw_existsUnique 0 ha hb hx
  refine ⟨P, ⟨hP, fun K n t => integral_pow_eq_wfMutationWeyl_semigroup ha hb hP K n t⟩, ?_⟩
  intro Q hQ
  exact hU Q hQ.1

/-- Deleterious-allele (`-σ`) selected Fleming–Viot / Wright–Fisher diffusion:
unique path law and exact moment duality against the unbounded ASG line-count
transition kernel. -/
theorem flemingViot_selection_deleterious_duality {σ x : ℝ} (hσ : 0 ≤ σ)
    (hx : x ∈ Icc (0 : ℝ) 1) :
    ∃! P : Measure C(ℝ≥0, ℝ),
      IsWrightFisherSelectionMutationDiffusionLaw (-σ) 0 0 x P ∧
      ∀ (n : ℕ) (t : ℝ≥0),
        (∫ w, w t ^ n ∂P) = ∑' m, wfUnboundedTransition σ 0 hσ le_rfl t n m * x ^ m := by
  obtain ⟨P, hP, hU⟩ :=
    wrightFisherSelectionMutationDiffusionLaw_existsUnique (-σ) le_rfl le_rfl hx
  refine ⟨P, ⟨hP, fun n t => integral_pow_eq_wfSelected_unboundedDual hσ le_rfl hP n t⟩, ?_⟩
  intro Q hQ
  exact hU Q hQ.1

/-- Favoured-allele sign refutation for selected diffusion ASG duality:
for `wfGeneratorSel σ` (drift `+σ x(1-x) f'`) with `σ > 0`, the branching dual
`n ↦ n + 1` at rate `σ n` gives `σ(x^2 - x)` at `n = 1` instead of `+σ x(1 - x)`,
failing at `x = 1/2` (`σ / 4 ≠ -σ / 4`). -/
theorem flemingViot_selection_favoured_sign_fails {σ : ℝ} (hσ : 0 < σ) :
    ∃ x ∈ Icc (0 : ℝ) 1,
      wfGeneratorSel σ (fun y => y ^ 1) x ≠ σ * ((x ^ 2) - (x ^ 1)) := by
  refine ⟨1 / 2, by constructor <;> norm_num, ?_⟩
  have hid : (fun y : ℝ => y ^ 1) = fun y => y := by funext y; simp
  rw [hid, wfGeneratorSel_id]
  have hL : σ * ((1 / 2 : ℝ) * (1 - 1 / 2)) = σ / 4 := by ring
  have hR : σ * ((1 / 2 : ℝ) ^ 2 - (1 / 2 : ℝ) ^ 1) = -(σ / 4) := by ring
  rw [hL, hR]
  linarith

end Rhone.Coalescent.FVDuality

end
