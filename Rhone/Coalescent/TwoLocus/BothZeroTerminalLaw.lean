/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.TwoLocus.ZeroMutationAbsorption
public import Rhone.Coalescent.TwoLocus.PureGameteStationarity
public import Rhone.Probability.FiniteLaws.FinitePoissonMixtureTruncation
public import Rhone.Probability.ProbabilityTotalVariation

/-! # Terminal purePoint gametes in the mutation-free two-locus process -/

@[expose] public section

namespace Rhone.Coalescent

open MeasureTheory ProbabilityTheory Diffusion Set Filter Finset
open Rhone.Probability
open scoped NNReal ENNReal

variable {KA KB : ℕ}
local notation "G" => Fin KA × Fin KB
local notation "W" => C(ℝ≥0, G → ℝ)

local notation "purePoint" => (fun g : G => Subtype.val (twoLocusPureGamete g))

private theorem pure_mem_raw_fixedA (g : G) :
    purePoint g ∈ Subtype.val '' twoLocusFixedAFace g.1 := by
  refine ⟨twoLocusPureGamete g, fun i hi j => ?_, rfl⟩
  exact ite_eq_right (fun he => hi (congrArg Prod.fst he))

private theorem pure_mem_raw_fixedB (g : G) :
    purePoint g ∈ Subtype.val '' twoLocusFixedBFace g.2 := by
  refine ⟨twoLocusPureGamete g, fun j hj i => ?_, rfl⟩
  exact ite_eq_right (fun he => hj (congrArg Prod.snd he))

private theorem eq_pure_of_raw_fixed {a : Fin KA} {b : Fin KB} {x : G → ℝ}
    (ha : x ∈ Subtype.val '' twoLocusFixedAFace a)
    (hb : x ∈ Subtype.val '' twoLocusFixedBFace b) : x = purePoint (a, b) := by
  obtain ⟨q, hqA, rfl⟩ := ha
  obtain ⟨q', hq'B, he⟩ := hb
  have hqB : q ∈ twoLocusFixedBFace b := Subtype.ext he ▸ hq'B
  exact congrArg Subtype.val (eq_twoLocusPureGamete_of_fixed_faces hqA hqB)

local notation "goodPure" => (fun (n : ℕ) (w : W) => w (n : ℝ≥0) ∈ Set.range purePoint)

noncomputable def twoLocusTerminalPureGamete (w : W) : G → ℝ :=
  firstSuccessfulTruncation goodPure (fun n w => w (n : ℝ≥0)) 0 w

theorem measurable_twoLocusTerminalPureGamete :
    Measurable (twoLocusTerminalPureGamete : W → G → ℝ) := by
  apply measurable_firstSuccessfulTruncation
  · intro n
    exact (Set.finite_range purePoint).measurableSet.preimage
      (ContinuousMap.measurable_eval (n : ℝ≥0))
  · exact fun n => ContinuousMap.measurable_eval (n : ℝ≥0)

variable {ρ : ℝ} {πA : Fin KA → ℝ} {πB : Fin KB → ℝ} {i₀ : Fin KA} {σ : ℝ}
variable {ν : Measure (gameteSimplex KA KB)}
variable {P : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ)}

theorem IsTwoLocusProcessLaw.pureGamete_absorbing_from_time
    (hP : IsTwoLocusProcessLaw 0 0 ρ πA πB i₀ σ ν P)
    (κ : Kernel (gameteSimplex KA KB) W) [IsMarkovKernel κ]
    (hκ : ∀ x, IsTwoLocusProcessLaw 0 0 ρ πA πB i₀ σ (Measure.dirac x) (κ x))
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1) (s : ℝ≥0) :
    ∀ᵐ w ∂P, ∀ g : G, w s = (twoLocusPureGamete g).val →
      ∀ t : ℝ≥0, s ≤ t → w t = (twoLocusPureGamete g).val := by
  have hA := ae_all_iff.2 fun a : Fin KA =>
    hP.fixedAFace_absorbing_from_time_of_zero_mutation κ hκ hπB s a
  have hB := ae_all_iff.2 fun b : Fin KB =>
    hP.fixedBFace_absorbing_from_time_of_zero_mutation κ hκ hπA s b
  refine (hA.and hB).mono ?_
  rintro w ⟨hA, hB⟩ g hg t hst
  have hsame : s + (t - s) = t := add_tsub_cancel_of_le hst
  have ha := hA g.1 (hg.symm ▸ pure_mem_raw_fixedA g) (t - s)
  have hb := hB g.2 (hg.symm ▸ pure_mem_raw_fixedB g) (t - s)
  rw [hsame] at ha hb
  exact eq_pure_of_raw_fixed ha hb

theorem IsTwoLocusProcessLaw.terminalPureGamete_ae
    (hP : IsTwoLocusProcessLaw 0 0 ρ πA πB i₀ σ ν P)
    (hρ : 0 ≤ ρ) (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1) :
    ∀ᵐ w ∂P, ∃ g : G, twoLocusTerminalPureGamete w = (twoLocusPureGamete g).val := by
  have hA := hP.eventually_forever_fixedA_of_zero_mutation le_rfl hρ hπA0 hπB0 hπA hπB
  have hB := hP.eventually_forever_fixedB_of_zero_mutation le_rfl hρ hπA0 hπB0 hπA hπB
  refine (hA.and hB).mono ?_
  rintro w ⟨⟨n, a, ha⟩, ⟨m, b, hb⟩⟩
  have he : w ((n + m : ℕ) : ℝ≥0) = purePoint (a, b) := by
    simpa only [Nat.cast_add] using eq_pure_of_raw_fixed (ha (m : ℝ≥0))
      (by simpa only [add_comm] using hb (n : ℝ≥0))
  classical
  have hg : ∃ i, goodPure i w := ⟨n + m, (a, b), he.symm⟩
  obtain ⟨g, hge⟩ := @Nat.find_spec (fun i => goodPure i w) (fun _ => Classical.propDecidable _) hg
  exact ⟨g, by simpa only [twoLocusTerminalPureGamete, firstSuccessfulTruncation,
    dite_eq_left hg] using hge.symm⟩

theorem IsTwoLocusProcessLaw.terminalPureGamete_eq_of_current_pure
    (hP : IsTwoLocusProcessLaw 0 0 ρ πA πB i₀ σ ν P)
    (κ : Kernel (gameteSimplex KA KB) W) [IsMarkovKernel κ]
    (hκ : ∀ x, IsTwoLocusProcessLaw 0 0 ρ πA πB i₀ σ (Measure.dirac x) (κ x))
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1) (t : ℝ≥0) :
    ∀ᵐ w ∂P, w t ∈ Set.range purePoint → twoLocusTerminalPureGamete w = w t := by
  have ht := hP.pureGamete_absorbing_from_time κ hκ hπA hπB t
  have hi := ae_all_iff.2 fun n : ℕ => hP.pureGamete_absorbing_from_time κ hκ hπA hπB n
  refine (ht.and hi).mono ?_
  rintro w ⟨ht, hi⟩ ⟨g, hg⟩
  obtain ⟨n, hn⟩ := exists_nat_ge t
  have hn' : w (n : ℝ≥0) = purePoint g := ht g hg.symm _ hn
  rw [show twoLocusTerminalPureGamete w = w (n : ℝ≥0) from
    firstSuccessfulTruncation_eq_of_success goodPure _ _ w n ⟨g, hn'.symm⟩ (by
      rintro m hmn ⟨j, hj⟩
      exact hj.symm.trans ((hi m j hj.symm n (Nat.cast_le.mpr hmn)).symm))]
  exact hn'.trans hg

theorem IsTwoLocusProcessLaw.time_mul_eventTV_terminalPureGamete_le
    (hP : IsTwoLocusProcessLaw 0 0 ρ πA πB i₀ σ ν P)
    (κ : Kernel (gameteSimplex KA KB) W) [IsMarkovKernel κ]
    (hκ : ∀ x, IsTwoLocusProcessLaw 0 0 ρ πA πB i₀ σ (Measure.dirac x) (κ x))
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1)
    (n : ℕ) (hn : |σ| ≤ (n + 1 : ℝ) / 2) (t : ℝ≥0) :
    (t : ℝ≥0∞) * eventTV (P.map (fun w => w t)) (P.map twoLocusTerminalPureGamete) ≤
      ((KA : ℝ≥0∞) + KB) * (ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 2)))⁻¹ := by
  let : IsProbabilityMeasure P := hP.isProbabilityMeasure
  let U := {w : W | w t ∉ ⋃ a : Fin KA, Subtype.val '' twoLocusFixedAFace a}
  let V := {w : W | w t ∉ ⋃ b : Fin KB, Subtype.val '' twoLocusFixedBFace b}
  have hd : P {w | w t ≠ twoLocusTerminalPureGamete w} ≤ P (U ∪ V) := by
    apply measure_mono_ae
    refine (hP.terminalPureGamete_eq_of_current_pure κ hκ hπA hπB t).mono ?_
    intro w hw hd
    by_contra hu
    have ha : w t ∈ (⋃ a : Fin KA, Subtype.val '' twoLocusFixedAFace a) :=
      not_not.mp (fun h => hu (Or.inl h))
    have hb : w t ∈ (⋃ b : Fin KB, Subtype.val '' twoLocusFixedBFace b) :=
      not_not.mp (fun h => hu (Or.inr h))
    obtain ⟨a, ha⟩ := mem_iUnion.1 ha
    obtain ⟨b, hb⟩ := mem_iUnion.1 hb
    exact hd ((hw ⟨(a, b), (eq_pure_of_raw_fixed ha hb).symm⟩).symm)
  calc
    _ ≤ (t : ℝ≥0∞) * P {w | w t ≠ twoLocusTerminalPureGamete w} := by
      exact mul_le_mul_right (coupling_inequality P _ _ (ContinuousMap.measurable_eval t)
        measurable_twoLocusTerminalPureGamete) _
    _ ≤ (t : ℝ≥0∞) * (P U + P V) := mul_le_mul_right (hd.trans (measure_union_le _ _)) _
    _ ≤ _ := by
      rw [mul_add, add_mul]
      exact add_le_add (hP.time_mul_unfixedA_mass_le_of_zero_mutation κ hκ hπB n hn t)
        (hP.time_mul_unfixedB_mass_le_of_zero_mutation κ hκ hπA n hn t)

theorem IsTwoLocusProcessLaw.exists_terminalPureGamete_stationary_limit
    (hP : IsTwoLocusProcessLaw 0 0 ρ πA πB i₀ σ ν P)
    (hρ : 0 ≤ ρ) (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1) :
    ∃ (π : Measure (gameteSimplex KA KB)) (Q : Measure W),
      IsProcessStationary 0 0 ρ πA πB i₀ σ π Q ∧
      ∀ n : ℕ, |σ| ≤ (n + 1 : ℝ) / 2 → ∀ t : ℝ≥0,
        (t : ℝ≥0∞) * eventTV (twoLocusMarginal P t) π ≤
          ((KA : ℝ≥0∞) + KB) * (ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 2)))⁻¹ := by
  let : IsProbabilityMeasure P := hP.isProbabilityMeasure
  let R : Measure (G → ℝ) := P.map twoLocusTerminalPureGamete
  let π : Measure (gameteSimplex KA KB) := R.comap Subtype.val
  have hEmb : MeasurableEmbedding (Subtype.val : gameteSimplex KA KB → G → ℝ) :=
    MeasurableEmbedding.subtype_coe isCompact_gameteSimplex.isClosed.measurableSet
  have hmeas : MeasurableSet (Set.range purePoint) := (Set.finite_range purePoint).measurableSet
  have hR : ∀ᵐ x ∂ R, x ∈ Set.range purePoint := by
    apply (ae_map_iff measurable_twoLocusTerminalPureGamete.aemeasurable hmeas).2
    exact (hP.terminalPureGamete_ae hρ hπA0 hπB0 hπA hπB).mono fun w ⟨g, hg⟩ => ⟨g, hg.symm⟩
  have hsubset : ∀ᵐ x ∂ R, x ∈ Set.range (Subtype.val : gameteSimplex KA KB → G → ℝ) :=
    hR.mono fun _ ⟨g, hg⟩ => ⟨twoLocusPureGamete g, hg⟩
  let : IsProbabilityMeasure R :=
    (Measure.isProbabilityMeasure_map_iff measurable_twoLocusTerminalPureGamete.aemeasurable).2
      inferInstance
  let : IsProbabilityMeasure π := hEmb.isProbabilityMeasure_comap hsubset
  have hmap : π.map Subtype.val = R := by
    rw [hEmb.map_comap]
    exact Measure.restrict_eq_self_of_ae_mem hsubset
  have hπ : ∀ᵐ x ∂ π, ∃ g : G, x = twoLocusPureGamete g := by
    have h := (ae_map_iff hEmb.measurable.aemeasurable hmeas).1 (hmap ▸ hR)
    exact h.mono fun x ⟨g, hg⟩ => ⟨g, Subtype.ext hg.symm⟩
  obtain ⟨Q, hQ⟩ := exists_isProcessStationary_of_pureGametes
    (ρ := ρ) (πA := πA) (πB := πB) (i₀ := i₀) (σ := σ) hπ
  obtain ⟨κ, hMarkov, hκ⟩ :=
    twoLocus_processPathKernel_exists le_rfl le_rfl hρ hπA0 hπB0 hπA hπB i₀ σ
  let : IsMarkovKernel κ := hMarkov
  refine ⟨π, Q, hQ, fun n hn t => ?_⟩
  have htv : eventTV (twoLocusMarginal P t) π ≤ eventTV (P.map (fun w => w t)) R := by
    apply (eventTV_le_iff _ _ _).2
    intro B hB
    have h := (eventTV_le_iff _ _ _).1
      (le_rfl : eventTV (P.map (fun w => w t)) R ≤ _)
      (Subtype.val '' B) (hEmb.measurableSet_image' hB)
    simpa only [twoLocusMarginal, Measure.real, π, hEmb.comap_apply] using h
  exact (mul_le_mul_right htv _).trans
    (hP.time_mul_eventTV_terminalPureGamete_le κ hκ hπA hπB n hn t)

end Rhone.Coalescent
