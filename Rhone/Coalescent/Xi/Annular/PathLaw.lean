/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.Annular.MeshFiniteLaw
public import Rhone.Coalescent.Xi.Annular.Cadlag
public import Rhone.Coalescent.Xi.Annular.GenealogyTransfer
public import Rhone.Coalescent.Xi.SharedClock.MeshDyadic

/-! # Xi law of the common annular graphical process -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent.ExchangeablePartition

open Filter MeasureTheory Rhone.MarkovChain Set Topology
open scoped NNReal ENNReal

attribute [local instance] xiPartitionMeasurableSpace xiPartitionDiscreteMeasurableSpace
local instance (M n : ℕ) : MeasurableSpace (XiAnnularMeshSource M n) := ⊤

private def zeroPaintMass : RankedMass := ⟨PMF.pure 0, fun a b _ => by simp [PMF.pure_apply]⟩

private theorem zeroPaintMass_collision : paintboxCollisionMass zeroPaintMass = 0 :=
  (paintboxCollisionMass_eq_zero_iff _).mpr fun n => by simp [zeroPaintMass, PMF.pure_apply]

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiTruncatedAnnularGraphicalPrefix_hasFDD_of_painting (Ξ : Measure RankedMass)
    [IsFiniteMeasure Ξ] (m n : ℕ)
    (h₀ : xiEventIntensityMeasure (xiRetainedPaintbox Ξ (xiPaintingThreshold m)) univ ≠ 0) :
    (xiPartitionChain (α := Fin n) (xiPaintingTruncation Ξ (xiPaintingThreshold m))).HasFDD ⊥
      (xiAnnularGraphicalInputLaw Ξ (xiKingmanRate Ξ))
      (fun t u => xiTruncatedAnnularGraphicalPrefix u n (m + 1) t) := by
  let κ := xiKingmanRate Ξ
  let P := xiAnnularGraphicalInputLaw Ξ κ
  let Q := xiAnnularMergedDriver Ξ κ m n
  let R := xiHybridRate (xiRetainedPaintbox Ξ (xiPaintingThreshold m)) κ n
  let _ : IsProbabilityMeasure Q := xiAnnularMergedDriver_probability Ξ κ m n h₀
  have hQ := xiAnnularMergedDriver_hasFDD Ξ m n h₀ zeroPaintMass_collision
  refine ⟨fun s => measurable_xiTruncatedAnnularGraphicalPrefix n (m + 1) s, fun k t ht => ?_⟩
  rw [← hQ.map_fdd k t ht]
  let T := ((∑ i, t i) : ℝ≥0)
  have hT : 0 ≤ (T : ℝ) := T.property
  let s (i : Fin k) : Icc (0 : ℝ) (T : ℝ) :=
    ⟨t i, (t i).property, NNReal.coe_le_coe.mpr
      (Finset.single_le_sum (f := t) (fun j _ => (zero_le : 0 ≤ t j)) (Finset.mem_univ i))⟩
  let z (v : Icc (0 : ℝ) (T : ℝ)) : ℝ≥0 := ⟨v.val, v.property.1⟩
  let X (v : Icc (0 : ℝ) (T : ℝ)) (u : XiAnnularGraphicalInput) :=
    xiTruncatedAnnularGraphicalPrefix u n (m + 1) (z v)
  let Y (v : Icc (0 : ℝ) (T : ℝ)) (u : XiAnnularTaggedInput (m + 1) n) :=
    xiGenerationPrefix n (fun j => xiAnnularTaggedRender (u.2 j))
      (poissonClockRightContinuous u.1 (z v))
  have hX (v) : Measurable (X v) := measurable_xiTruncatedAnnularGraphicalPrefix n (m + 1) (z v)
  have hY (v) : Measurable (Y v) := hQ.measurable (z v)
  have hXr (v) : ∀ᵐ u ∂P, ∀ᶠ j in atTop,
      X (dyadicGridTime hT j (dyadicTimeIndex j v)) u = X v u := by
    apply Eventually.of_forall
    intro u
    obtain ⟨b, hb, hlocal⟩ := xiTruncatedAnnularGraphicalPrefix_const_right u n (m + 1) (z v)
    exact (xiDyadicClockGrid_eventually_Ico hT v hb).mono fun _ h => hlocal _ h
  have hYr (v) : ∀ᵐ u ∂Q, ∀ᶠ j in atTop,
      Y (dyadicGridTime hT j (dyadicTimeIndex j v)) u = Y v u := by
    apply Eventually.of_forall
    intro u
    obtain ⟨b, hb, hlocal⟩ := poissonClockRightContinuous_const_right u.1 (z v)
    exact (xiDyadicClockGrid_eventually_Ico hT v hb).mono fun _ h =>
      congrArg (xiGenerationPrefix n (fun l => xiAnnularTaggedRender (u.2 l))) (hlocal _ h)
  let ε (j : ℕ) : ℝ := ((R : ℝ) ^ 2 * (T : ℝ)) * (1 / 2 : ℝ) ^ j
  have hε : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε, mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ))
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul ((R : ℝ) ^ 2 * (T : ℝ))
  change P.map (fun u i => X (s i) u) = Q.map (fun u i => Y (s i) u)
  apply map_observations_eq_of_dyadic_mesh_bound P Q hT X Y hX hY hXr hYr ε hε _ s
  intro j A
  refine (xiAnnularGraphical_mesh_compare Ξ m n h₀ zeroPaintMass_collision
    (xiDyadicClockGrid hT j) (xiDyadicClockGrid_mono hT j) A).trans ?_
  dsimp only [ε]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (xiDyadicClockGrid_sq_sum_le hT j) (sq_nonneg _)

private theorem eventually_retainedPaintbox_intensity_ne_zero (Ξ : Measure RankedMass)
    (hΞ : Ξ {p | 0 < paintboxCollisionMass p} ≠ 0) :
    ∀ᶠ m in atTop,
      xiEventIntensityMeasure (xiRetainedPaintbox Ξ (xiPaintingThreshold m)) univ ≠ 0 := by
  have hex : ∃ j, Ξ (xiPaintingAnnulus j) ≠ 0 := by
    by_contra! h
    exact hΞ (by rw [← tsum_xiPaintingAnnulus_mass]; simp_rw [h, tsum_zero])
  obtain ⟨j, hj⟩ := hex
  refine (eventually_ge_atTop j).mono fun m hm hzero => ?_
  have hsub : xiPaintingAnnulus j ⊆ xiRetainedPaintingSet m := by
    intro p hp
    rw [← iUnion_fin_xiPaintingAnnulus]
    exact mem_iUnion.mpr ⟨⟨j, Nat.lt_succ_of_le hm⟩, hp⟩
  have hbound : Ξ (xiRetainedPaintingSet m) ≤
      xiEventIntensityMeasure (xiRetainedPaintbox Ξ (xiPaintingThreshold m)) univ := by
    let A := xiRetainedPaintingSet m
    rw [xiEventIntensityMeasure_total]
    change Ξ A ≤ ∫⁻ p : RankedMass in A, (paintboxCollisionMass p)⁻¹ ∂Ξ
    calc
      Ξ A = ∫⁻ _p : RankedMass in A, (1 : ℝ≥0∞) ∂Ξ := by simp
      _ ≤ _ := lintegral_mono fun p => ENNReal.one_le_inv.mpr (paintboxCollisionMass_le_one p)
  exact hj (bot_unique ((measure_mono hsub).trans (hbound.trans_eq hzero)))

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiAnnularGraphicalPrefix_hasFDD_of_painting (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (n : ℕ) (hΞ : Ξ {p | 0 < paintboxCollisionMass p} ≠ 0) :
    (xiPartitionChain (α := Fin n) Ξ).HasFDD ⊥
      (xiAnnularGraphicalInputLaw Ξ (xiKingmanRate Ξ))
      (fun t u => xiAnnularGraphicalPrefix u n t) := by
  apply xiAnnularGraphicalPrefix_hasFDD_of_truncations
  filter_upwards [eventually_retainedPaintbox_intensity_ne_zero Ξ hΞ] with m hm
  exact xiTruncatedAnnularGraphicalPrefix_hasFDD_of_painting Ξ m n hm

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiAnnularGraphicalPath_map_eq_xiProcessLaw_of_painting
    (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] (hΞ : Ξ {p | 0 < paintboxCollisionMass p} ≠ 0) :
    (xiAnnularGraphicalInputLaw Ξ (xiKingmanRate Ξ)).map xiAnnularGraphicalPath =
      xiProcessLaw Ξ := by
  apply xiAnnularGraphicalPath_map_eq_xiProcessLaw_of_truncations
  intro n
  filter_upwards [eventually_retainedPaintbox_intensity_ne_zero Ξ hΞ] with m hm
  exact xiTruncatedAnnularGraphicalPrefix_hasFDD_of_painting Ξ m n hm

end Rhone.Coalescent.ExchangeablePartition
