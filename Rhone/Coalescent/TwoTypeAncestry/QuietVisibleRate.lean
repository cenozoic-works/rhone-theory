/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.TwoTypeAncestry.Augmented.Limit
public import Rhone.Coalescent.TwoTypeAncestry.QuietReturn
public import Rhone.MarkovChain.JumpProcesses.QuietSingletonVisibleChanges

/-! # Uniform rate for quiet departures and partition changes -/

@[expose] public section

namespace Rhone.Coalescent

open Finset Filter MeasureTheory Matrix Rhone.MarkovChain TwoTypeLineageState TwoTypeAugmented
open scoped Topology

variable {α : Type*} [Fintype α] [DecidableEq α]
local notation "Parts" => Finpartition (univ : Finset α)

private theorem tendsto_neutralReturnBound_mul_pop :
    ∃ d : ℝ, Tendsto (fun N : ℕ => (N : ℝ) * neutralReturnBound α N) atTop (𝓝 d) := by
  let d := ∑ π : Parts, ∑ σ ∈ univ.erase π, partitionQ π σ
  refine ⟨d, ?_⟩
  have h (π σ : Parts) (hπσ : π ≠ σ) :
      Tendsto (fun N : ℕ => (N : ℝ) * wfIndependentParentEntry N π σ)
        atTop (𝓝 (partitionQ π σ)) := by
    refine (tendsto_wfModel_ancestralMatrix_mul_pop hπσ).congr' ?_
    filter_upwards [eventually_ge_atTop (max 1 π.parts.card)] with N hN
    rw [wfIndependentParentEntry_eq_ancestralMatrix ((le_max_left _ _).trans hN) π σ
      ((le_max_right _ _).trans hN)]
  have ht := tendsto_finsetSum (univ : Finset Parts) fun π _ =>
    tendsto_finsetSum (univ.erase π) fun σ hσ => h π σ (ne_of_mem_erase hσ).symm
  exact ht.congr fun N => by unfold neutralReturnBound; simp only [mul_sum]

private theorem chain_quietVisibleChange_le {N : ℕ} (hN : 0 < N)
    (w ρ ε : ℝ) (hw : 0 ≤ w) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (R : FinChain (Fin (N + 1))) (x : TwoTypeLineageState N α) :
    ((chain hN w ρ ε hw hρ hε R).kernel x).real
      {y | FinChain.quietVisibleChange count 0 (fun z => (count z, partition z)) x y} ≤
      (1 - R.P 0 0) + neutralReturnBound α N := by
  let A : FinChain (TwoTypeLineageState N α) := chain hN w ρ ε hw hρ hε R
  let D := {y : TwoTypeLineageState N α | y.count = 0}ᶜ
  let E := {y : TwoTypeLineageState N α | y.count = 0 ∧ x.partition ≠ y.partition}
  have hR : R.P 0 0 ≤ 1 :=
    (single_le_sum (fun y _ => R.nonneg 0 y) (mem_univ 0)).trans_eq (R.row_sum 0)
  by_cases hq : x.count = 0
  · have hD : (A.kernel x).real D = 1 - R.P 0 0 := by
      unfold D
      rw [probReal_compl_eq_one_sub MeasurableSet.of_discrete,
        (chain_lumps_count hN w ρ ε hw hρ hε R).kernel_real_fibre, hq]
    have hsub : {y | FinChain.quietVisibleChange count 0
        (fun z => (count z, partition z)) x y} ⊆ D ∪ E := by
      rintro y ⟨_, hy⟩
      by_cases hz : y.count = 0
      · exact Or.inr ⟨hz, fun hp => hy (Prod.ext (hq.trans hz.symm) hp)⟩
      · exact Or.inl hz
    calc
      _ ≤ (A.kernel x).real (D ∪ E) := measureReal_mono hsub
      _ ≤ (A.kernel x).real D + (A.kernel x).real E := measureReal_union_le _ _
      _ ≤ _ := by
        rw [hD]
        exact add_le_add le_rfl (chain_quietReturn_change_le hN w ρ ε hw hρ hε R x)
  · have hE : {y | FinChain.quietVisibleChange count 0
        (fun z => (count z, partition z)) x y} = ∅ := by
      ext y
      simp [FinChain.quietVisibleChange, hq]
    rw [hE, measureReal_empty]
    exact add_nonneg (sub_nonneg.2 hR) (neutralReturnBound_nonneg N)

variable (w ρ ε : ℕ → ℝ) (hw : ∀ N, 0 ≤ w N)
  (hρ : ∀ N, ρ N ∈ Set.Icc (0 : ℝ) 1) (hε : ∀ N, ε N ∈ Set.Icc (0 : ℝ) 1)
  (u : ∀ N, Fin (N + 1) → ℝ) (hu₀ : ∀ N i, 0 ≤ u N i)
  (hu : ∀ N, u N ᵥ* (twoTypeCountChain N (w N) (ρ N) (ε N) (hw N) (hρ N) (hε N)).P = u N)

local notation "A" => twoTypeAugmentedChain (α := α) w ρ ε hw hρ hε u hu₀ hu
local notation "c" => fun N : ℕ => (N : ℝ) * ε N

theorem eventually_twoType_quietCountOrPartitionChange_le_clock {η : ℝ}
    (hc : Tendsto c atTop (𝓝 0)) (hεpos : ∀ᶠ N in atTop, 0 < ε N)
    (hη : Tendsto (fun N : ℕ => 1 / ((N : ℝ) * c N)) atTop (𝓝 η)) :
    ∃ B > 0, ∀ᶠ N in atTop, ∀ x : TwoTypeLineageState N α,
      ((A N).kernel x).real {y | FinChain.quietVisibleChange count 0
        (fun z => (count z, partition z)) x y} ≤ B * c N := by
  obtain ⟨d, hd⟩ := tendsto_neutralReturnBound_mul_pop (α := α)
  have hδ : Tendsto (fun N => neutralReturnBound α N / c N) atTop (𝓝 (d * η)) := by
    refine (hd.mul hη).congr' ?_
    filter_upwards [eventually_ge_atTop 1, hεpos] with N hN he
    have hNz : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    field_simp [hNz, he.ne']
  have he : ∀ᶠ N in atTop, ε N ∈ Set.Ioc (0 : ℝ) 1 :=
    hεpos.mono fun N hN => ⟨hN, (hε N).2⟩
  have hexit := tendsto_twoType_exit_div he hc
  have hb : Tendsto (fun N => (1 - (1 - ε N) ^ N + neutralReturnBound α N) / c N)
      atTop (𝓝 (1 + d * η)) := by
    simpa only [add_div] using hexit.add hδ
  let B := |1 + d * η| + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have hB' : 1 + d * η < B := (le_abs_self _).trans_lt (lt_add_one _)
  refine ⟨B, hB, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hεpos, hb.eventually_lt_const hB'] with N hN hεN hbound
  intro x
  have hN' : 0 < N := hN
  have hcN : 0 < c N := mul_pos (by exact_mod_cast hN') hεN
  let F := twoTypeCountChain N (w N) (ρ N) (ε N) (hw N) (hρ N) (hε N)
  let R := F.stationaryReverse (u N) (hu₀ N) (hu N)
  have h := chain_quietVisibleChange_le hN' (w N) (ρ N) (ε N)
    (hw N) (hρ N) (hε N) R x
  have hdiag : R.P 0 0 = (1 - ε N) ^ N := by
    change (F.stationaryReverse _ _ _).P 0 0 = _
    rw [FinChain.stationaryReverse_diag, twoTypeCountChain_quiet_entry]
  rw [hdiag] at h
  rw [twoTypeAugmentedChain, chainForAll, dite_eq_left hN']
  exact h.trans (le_of_lt ((div_lt_iff₀ hcN).1 hbound))

theorem eventually_twoType_quietVisibleChange_le_clock {η : ℝ}
    (hc : Tendsto c atTop (𝓝 0)) (hεpos : ∀ᶠ N in atTop, 0 < ε N)
    (hη : Tendsto (fun N : ℕ => 1 / ((N : ℝ) * c N)) atTop (𝓝 η)) :
    ∃ B > 0, ∀ᶠ N in atTop, ∀ x : TwoTypeLineageState N α,
      ((A N).kernel x).real {y | FinChain.quietVisibleChange count 0 partition x y} ≤ B * c N := by
  obtain ⟨B, hB, hrate⟩ := eventually_twoType_quietCountOrPartitionChange_le_clock (α := α)
    w ρ ε hw hρ hε u hu₀ hu hc hεpos hη
  refine ⟨B, hB, hrate.mono fun N hN x => ?_⟩
  apply (measureReal_mono (s₂ := {y | FinChain.quietVisibleChange count 0
    (fun z => (count z, partition z)) x y}) ?_).trans (hN x)
  exact fun y hy => ⟨hy.1, fun h => hy.2 (congrArg Prod.snd h)⟩

end Rhone.Coalescent
