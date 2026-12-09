/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.TwoTypeAncestry.FounderAbsorptionStep
public import Rhone.Coalescent.TwoTypeAncestry.StationaryGenealogyLimit
public import Rhone.MarkovChain.HouseOfCards.StationaryWeightedSurvival

/-! # Finite-window survival bounds for the stationary two-type genealogy -/

@[expose] public section

noncomputable section

namespace Rhone.MarkovChain.TwoTypeAugmented

open Finset Matrix MeasureTheory ProbabilityTheory Rhone.Coalescent
open scoped ENNReal

variable {N : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
local notation "Z" => TwoTypeLineageState N α
local notation "Parts" => Finpartition (univ : Finset α)

private theorem countFibre_survival_le (hN : 1 < N) (w ρ ε : ℝ) (hw : 0 ≤ w)
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (C : FinChain (Fin (N + 1))) {p : ℝ}
    (hp : p ≤ (highParentGivenLow N w ρ ε 1) ^ Fintype.card α)
    (x : Z) (j : Fin (N + 1)) :
    (∑ y ∈ (twoTypeAbsorbedStates (N := N) (α := α))ᶜ with y.count = j,
      (chain (show 0 < N by omega) w ρ ε hw hρ hε C).P x y) ≤
        C.P x.count j * (if j = 1 ∧ x.count = 0 then 1 - p else 1) := by
  classical
  let hN₀ : 0 < N := by omega
  let D := chain (α := α) hN₀ w ρ ε hw hρ hε C
  let I := (twoTypeAbsorbedStates (N := N) (α := α))ᶜ.filter (fun y => y.count = j)
  let μ := conditionalRow hN₀ w ρ ε hw hρ hε j x
  have ht (y : Z) (hy : y ∈ I) :
      D.P x y = C.P x.count j * μ.real {y} := by
    change C.P x.count y.count * (conditionalRow _ w ρ ε hw hρ hε y.count x).real {y} = _
    rw [(mem_filter.mp hy).2]
  change (∑ y ∈ I, D.P x y) ≤ _
  rw [sum_congr rfl ht, ← mul_sum, sum_measureReal_singleton]
  apply mul_le_mul_of_nonneg_left _ (C.nonneg _ _)
  by_cases h : j = 1 ∧ x.count = 0
  · rw [ite_eq_left h]
    let B : Set Z := {y | y.partition = ⊤}
    have hsub : (↑I : Set Z) ⊆ Bᶜ := by
      intro y hy hB
      exact (mem_compl.mp (mem_filter.mp hy).1) (mem_filter.mpr ⟨mem_univ _, hB⟩)
    have hj : j.val = 1 := by
      rw [h.1]
      change 1 % (N + 1) = 1
      exact Nat.mod_eq_of_lt (by omega)
    have hmerge : p ≤ μ.real B := hp.trans
      (conditionalRow_absorbed_ge_singleFounder hN₀ j hj hN w ρ ε hw hρ hε x h.2)
    refine (measureReal_mono hsub).trans ?_
    rw [probReal_compl_eq_one_sub MeasurableSet.of_discrete]
    exact sub_le_sub_left hmerge 1
  · rw [ite_eq_right h]
    exact measureReal_le_one

private theorem law_real_eval_notMem {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] (D : FinChain S)
    (μ : Measure S) [IsProbabilityMeasure μ] (dead : Finset S) (m : ℕ) :
    (D.toProcess.law μ).real {ω | ω m ∉ dead} =
      ∑ x, μ.real {x} * D.survival dead m x := by
  let E : Set (ℕ → S) := {ω | ω m ∉ dead}
  have hEval : Measurable (fun ω : ℕ → S => ω m) := measurable_pi_apply m
  have hE : MeasurableSet E := hEval
    (MeasurableSet.of_discrete (s := {x : S | x ∉ dead}))
  let K := D.toProcess.traj
  change ((μ.bind K) E).toReal = _
  rw [Measure.bind_apply hE K.aemeasurable, ← integral_toReal
    (K.measurable_coe hE).aemeasurable
    (Filter.Eventually.of_forall fun x => measure_lt_top (K x) _)]
  rw [integral_fintype Integrable.of_finite]
  apply sum_congr rfl
  intro x _
  change μ.real {x} * (D.pathLaw x).real E = _
  rw [D.pathLaw_real_eval_notMem]

theorem augmented_law_survival_le_three_step_pow (hN : 1 < N)
    (w ρ ε : ℝ) (hw : 0 ≤ w) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (π : Fin (N + 1) → ℝ) (hπ₀ : ∀ j, 0 ≤ π j) (hπsum : ∑ j, π j = 1)
    (hπ : π ᵥ* (twoTypeCountChain N w ρ ε hw hρ hε).P = π)
    (μ : Measure Z) [IsProbabilityMeasure μ] (hμ : ∀ j, μ.real {x | x.count = j} = π j)
    {p b : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hfounder : p ≤ (highParentGivenLow N w ρ ε 1) ^ Fintype.card α)
    (hword : ∀ x, b ≤ (twoTypeCountChain N w ρ ε hw hρ hε).P x 0 *
      (twoTypeCountChain N w ρ ε hw hρ hε).P 0 1 *
      (twoTypeCountChain N w ρ ε hw hρ hε).P 1 0) (m : ℕ) :
    let C := twoTypeCountChain N w ρ ε hw hρ hε
    let D := chain (α := α) (show 0 < N by omega) w ρ ε hw hρ hε
      (C.stationaryReverse π hπ₀ hπ)
    (D.toProcess.law μ).real {ω | (ω m).partition ≠ ⊤} ≤ (1 - p * b) ^ (m / 3) := by
  intro C D
  have heq : {ω : ℕ → Z | (ω m).partition ≠ ⊤} =
      {ω | ω m ∉ twoTypeAbsorbedStates} := by
    ext ω
    simp [twoTypeAbsorbedStates]
  rw [heq, law_real_eval_notMem]
  apply FinChain.stationary_survival_le_three_step_pow D twoTypeAbsorbedStates
    (twoTypeAbsorbedStates_closed (by omega) w ρ ε hw hρ hε _) C TwoTypeLineageState.count
    hπ₀ hπ hπsum 1 0 hp hb hword (fun x => μ.real {x}) (fun _ => measureReal_nonneg) _ _ m
  · intro j
    rw [sum_measureReal_singleton]
    have he : (↑(univ.filter (fun x : Z => x.count = j)) : Set Z) = {x | x.count = j} := by
      ext x
      simp
    rw [he, hμ]
  · intro x _ j
    exact countFibre_survival_le hN w ρ ε hw hρ hε _ hfounder x j

end Rhone.MarkovChain.TwoTypeAugmented

namespace Rhone.Coalescent

open Finset Filter Matrix MeasureTheory ProbabilityTheory Rhone.MarkovChain TwoTypeAugmented
open scoped ENNReal Topology

variable {α : Type*} [Fintype α] [DecidableEq α]
local notation "Parts" => Finpartition (univ : Finset α)

variable (w ρ ε : ℕ → ℝ) (hw : ∀ N, 0 ≤ w N)
  (hρ : ∀ N, ρ N ∈ Set.Icc (0 : ℝ) 1) (hε : ∀ N, ε N ∈ Set.Icc (0 : ℝ) 1)
  (π : ∀ N, Fin (N + 1) → ℝ) (hπ₀ : ∀ N j, 0 ≤ π N j)
  (hπsum : ∀ N, ∑ j, π N j = 1)
  (hπ : ∀ N, π N ᵥ* (twoTypeCountChain N (w N) (ρ N) (ε N)
    (hw N) (hρ N) (hε N)).P = π N)

local notation "P" => twoTypeStationaryPhysicalPartitionLaw (α := α) w ρ ε hw hρ hε π hπ₀ hπsum hπ
local notation "C" N => twoTypeCountChain N (w N) (ρ N) (ε N) (hw N) (hρ N) (hε N)

theorem twoTypeStationaryPhysicalPartitionLaw_survival_le_three_step_pow
    (N : ℕ) (hN : 1 < N) (hadm : 0 < N ∧ Fintype.card α ≤ N ∧
      0 < w N ∧ 0 < ε N ∧ ε N < 1 ∧ ρ N < 1)
    {p b : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hfounder : p ≤ (highParentGivenLow N (w N) (ρ N) (ε N) 1) ^ Fintype.card α)
    (hword : ∀ x, b ≤ (C N).P x 0 * (C N).P 0 1 * (C N).P 1 0) (m : ℕ) :
    (P N).real {ω : ℕ → Parts | ω m ≠ ⊤} ≤ (1 - p * b) ^ (m / 3) := by
  let ρN : unitInterval := ⟨ρ N, hρ N⟩
  let εN : unitInterval := ⟨ε N, hε N⟩
  let I : Measure (PhysicalState N α) := stationaryPhysicalInitialLaw hadm.2.1
    (π N) (hπ₀ N) (hπsum N)
  let f (x : PhysicalState N α) := projectPhysicalLineages x.1 x.2
  let μ := I.map f
  have hpos := twoTypeStationaryCountWeight_pos (w N) (hw N) ρN εN (π N)
    (hπ₀ N) (hπsum N) (hπ N) hadm.2.2.2.1 hadm.2.2.2.2.1 hadm.2.2.2.2.2
  let D := chain (α := α) hadm.1 (w N) (ρ N) (ε N) (hw N) (hρ N) (hε N)
    ((C N).stationaryReverse (π N) (hπ₀ N) (hπ N))
  have hpath := stationaryPhysical_pathLaw_map_lineages hadm.1 hadm.2.1 (w N) (hw N) ρN εN
    (π N) hpos (hπsum N) (hπ N)
  dsimp at hpath
  let F := fun (ω : ℕ → PhysicalState N α) t => f (ω t)
  let G := fun (ω : ℕ → TwoTypeLineageState N α) t => (ω t).partition
  have hf : Measurable f := Measurable.of_discrete
  have hF : Measurable F := Measurable.of_eval (fun i => hf.comp (measurable_pi_apply i))
  have hG : Measurable G := Measurable.of_eval fun i =>
    (Measurable.of_discrete (f := TwoTypeLineageState.partition)).comp (measurable_pi_apply i)
  let E : Set (ℕ → Parts) := {ω | ω m ≠ ⊤}
  have hE : MeasurableSet E := (measurable_pi_apply m) (measurableSet_singleton _).compl
  have heq : (P N).real E = (D.toProcess.law μ).real {ω | (ω m).partition ≠ ⊤} := by
    rw [twoTypeStationaryPhysicalPartitionLaw, dite_eq_left hadm]
    change (Measure.map (G ∘ F) _).real E = _
    rw [← Measure.map_map hG hF, hpath, map_measureReal_apply hG hE]
    rfl
  rw [heq]
  let : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have hμ (j : Fin (N + 1)) : μ.real {x | x.count = j} = π N j := by
    rw [map_measureReal_apply hf MeasurableSet.of_discrete]
    let H : Set (Fin N → Bool) := {r | twoTypeRosterCountIndex r = j}
    have hpre : f ⁻¹' {x | x.count = j} = H ×ˢ (Set.univ : Set (α → Fin N)) := by
      ext x
      simp [f, H]
    rw [hpre, measureReal_def]
    change (((twoTypeStationaryRosterLaw (π N) (hπ₀ N) (hπsum N)).prod
      (uniformInjectiveSample hadm.2.1)) (H ×ˢ Set.univ)).toReal = _
    rw [Measure.prod_prod, measure_univ, mul_one, twoTypeStationaryRosterLaw_count,
      ENNReal.toReal_ofReal (hπ₀ N j)]
  exact augmented_law_survival_le_three_step_pow hN (w N) (ρ N) (ε N) (hw N) (hρ N) (hε N)
    (π N) (hπ₀ N) (hπsum N) (hπ N) μ hμ hp hb hfounder hword m

end Rhone.Coalescent
