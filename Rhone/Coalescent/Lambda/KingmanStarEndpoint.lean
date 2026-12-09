/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.ScalingLimits.KingmanHalfSampleObservation
public import Rhone.Coalescent.Lambda.KingmanStarMixtureRows
public import Rhone.Coalescent.Xi.InfinitePath

/-! # Early finite-sample endpoint tests for Kingman and the star mixture -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open Finset MeasureTheory Rhone.Probability Rhone.Coalescent Rhone.MarkovChain
open Rhone.MarkovChain.External.RandomTrees.Skorokhod
open scoped NNReal ENNReal

attribute [local instance] xiPartitionMeasurableSpace xiPartitionDiscreteMeasurableSpace

private theorem scaled_partition_kernel_count_eq {β : Type*} [Fintype β] [DecidableEq β]
    (b : ℕ) (c : ℝ) (hc : 0 < c) (t : ℝ) (ht : 0 ≤ t) :
    ((((partitionChain β).scaled c hc).semigroupChain t ht).kernel ⊥).real
      {π | π.parts.card ≤ b} =
      (((blockChainAtRate (Fintype.card β) c hc).semigroupChain t ht).kernel
        (Fin.last (Fintype.card β))).real {y : Fin (Fintype.card β + 1) | y.val ≤ b} := by
  let A := (partitionChain β).scaled c hc
  let B := blockChainAtRate (Fintype.card β) c hc
  have hL : A.Lumps blockCount B := by
    intro π j
    change (∑ σ with blockCount σ = j, c * (partitionChain β).Q π σ) =
      c * (blockChain (Fintype.card β)).Q (blockCount π) j
    rw [← mul_sum]
    congr 1
    exact partitionChain_lumps π j
  have hx : blockCount (⊥ : Finpartition (univ : Finset β)) = Fin.last (Fintype.card β) := by
    apply Fin.ext
    simp [coe_blockCount]
  have h := hL.map_semigroupChain_kernel t ht ⊥
  rw [hx] at h
  have hpre : (blockCount : Finpartition (univ : Finset β) → Fin (Fintype.card β + 1)) ⁻¹'
      {y : Fin (Fintype.card β + 1) | y.val ≤ b} = {π | π.parts.card ≤ b} := by
    ext π
    simp [coe_blockCount]
  rw [← hpre, ← map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete, h]

theorem kingmanPartition_scaled_half_event_eq (b : ℕ) (hb : 0 < b) (c : ℝ) (hc : 0 < c)
    (t : ℝ) (ht : 0 ≤ t) :
    ((((partitionChain (Fin (2 * b))).scaled c hc).semigroupChain t ht).kernel ⊥).real
      {π | π.parts.card ≤ b} = clockLaw.real {e | kingmanHalfClock b e ≤ (b : ℝ) * c * t} := by
  rw [scaled_partition_kernel_count_eq, Fintype.card_fin]
  exact blockChainAtRate_kernel_half_event_eq b hb c hc t ht

private theorem path_eval_terminal_eq_kernel {S : Type*} [Fintype S] [DecidableEq S]
    [MetricSpace S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (A : RateChain S) (x : S) {T : ℝ} (hT : 0 < T)
    [MeasurableSpace (D T S)] [BorelSpace (D T S)] :
    ((A.pathProbabilityMeasure x hT).toMeasure.map
      (fun p => p ⟨T, hT.le, le_rfl⟩)) = (A.semigroupChain T hT.le).kernel x := by
  apply MeasureTheory.ext_iff_measureReal_singleton.mpr
  intro y
  let t : Set.Icc (0 : ℝ) T := ⟨T, hT.le, le_rfl⟩
  rw [map_measureReal_apply (measurable_skorokhod_eval_finite t) (measurableSet_singleton y),
    measureReal_def, measureReal_def, FinChain.kernel_apply_singleton]
  change _ = (ENNReal.ofReal (A.semigroup T x y)).toReal
  rw [ENNReal.toReal_ofReal (A.semigroup_nonneg hT.le x y)]
  have hc := A.pathProbabilityMeasure_real_cylinder x hT
    (fun _ : Fin 1 => t) (fun _ _ _ => le_rfl) (fun _ => y)
  change ((A.pathProbabilityMeasure x hT).toMeasure {p | p t = y}).toReal = _
  simpa [t, RateChain.fddMass_one, measureReal_def] using hc

variable {α : Type} [Fintype α] [DecidableEq α]
local notation "Parts" => Finpartition (univ : Finset α)

theorem kingmanStarXi_kernel_eventTV_le [MetricSpace Parts] (c e : ℝ≥0)
    (hc : 0 < (c : ℝ)) (π : Parts) {T : ℝ} (hT : 0 < T)
    [MeasurableSpace (D T Parts)] [BorelSpace (D T Parts)]
    [MeasurableSpace (D T (Parts × Parts))] [BorelSpace (D T (Parts × Parts))] :
    eventTV (((xiPartitionChain (kingmanStarXi c e)).semigroupChain T hT.le).kernel π)
      ((((partitionChain α).scaled c hc).semigroupChain T hT.le).kernel π) ≤
        ENNReal.ofReal (1 - Real.exp (-(e : ℝ) * T)) := by
  let A := xiPartitionChain (α := α) (kingmanStarXi c e)
  let B := (partitionChain α).scaled c hc
  let f (p : D T Parts) := p ⟨T, hT.le, le_rfl⟩
  have hA : (A.pathProbabilityMeasure π hT).toMeasure.map f =
      (A.semigroupChain T hT.le).kernel π :=
    path_eval_terminal_eq_kernel A π hT
  have hB : (B.pathProbabilityMeasure π hT).toMeasure.map f =
      (B.semigroupChain T hT.le).kernel π :=
    path_eval_terminal_eq_kernel B π hT
  change eventTV ((A.semigroupChain T hT.le).kernel π) ((B.semigroupChain T hT.le).kernel π) ≤ _
  rw [← hA, ← hB]
  exact (data_processing _ _ f (measurable_skorokhod_eval_finite _)).trans
    (kingmanStarXi_path_eventTV_le c e hc π hT)

private theorem clock_half_measurable (b : ℕ) : Measurable (kingmanHalfClock b) :=
  Finset.measurable_sum _ fun j _ => measurable_const.mul (measurable_pi_apply j)

private theorem clock_half_small (b : ℕ) (hb : 0 < b) {r : ℝ} (hr : r < 1) :
    clockLaw.real {x | kingmanHalfClock b x ≤ r} ≤ 4 / ((b : ℝ) * (1 - r) ^ 2) := by
  have hs : {x | kingmanHalfClock b x ≤ r} ⊆ {x | 1 - r ≤ |kingmanHalfClock b x - 1|} := by
    intro x hx
    change kingmanHalfClock b x ≤ r at hx
    change 1 - r ≤ |kingmanHalfClock b x - 1|
    exact (by linarith : 1 - r ≤ -(kingmanHalfClock b x - 1)).trans (neg_le_abs _)
  have h := (measure_mono (μ := clockLaw) hs).trans (kingmanHalfClock_deviation b hb (sub_pos.2 hr))
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

private theorem clock_half_large (b : ℕ) (hb : 0 < b) {r : ℝ} (hr : 1 < r) :
    1 - 4 / ((b : ℝ) * (r - 1) ^ 2) ≤ clockLaw.real {x | kingmanHalfClock b x ≤ r} := by
  let E := {x | kingmanHalfClock b x ≤ r}
  have hE : MeasurableSet E := measurableSet_le (clock_half_measurable b) measurable_const
  have hs : Eᶜ ⊆ {x | r - 1 ≤ |kingmanHalfClock b x - 1|} := by
    intro x hx
    have hx' : r < kingmanHalfClock b x := lt_of_not_ge hx
    change r - 1 ≤ |kingmanHalfClock b x - 1|
    exact (by linarith : r - 1 ≤ kingmanHalfClock b x - 1).trans (le_abs_self _)
  have h := (measure_mono (μ := clockLaw) hs).trans (kingmanHalfClock_deviation b hb (sub_pos.2 hr))
  have hv := (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
    (ENNReal.toReal_ofReal (by positivity))
  have hs := measureReal_add_measureReal_compl (μ := clockLaw) hE
  rw [probReal_univ] at hs
  change clockLaw.real Eᶜ ≤ _ at hv
  linarith

theorem kingmanStar_fast_kernel_half_event_lb (b : ℕ) (hb : 0 < b) (c e : ℝ≥0)
    (hc : 0 < (c : ℝ)) (t : ℝ) (ht : 0 ≤ t) (hGap : 1 < (b : ℝ) * (c + e : ℝ≥0) * t) :
    1 - 4 / ((b : ℝ) * ((b : ℝ) * (c + e : ℝ≥0) * t - 1) ^ 2) ≤
      (((xiPartitionChain (α := Fin (2 * b)) (kingmanStarXi (c + e) 0)).semigroupChain
        t ht).kernel ⊥).real {π | π.parts.card ≤ b} := by
  have hce : 0 < ((c + e : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_add]
    exact add_pos_of_pos_of_nonneg hc e.coe_nonneg
  have he := kingmanStarXi_zero_Q (α := Fin (2 * b)) (c + e) hce
  have hChain : ((xiPartitionChain (α := Fin (2 * b)) (kingmanStarXi (c + e) 0)).semigroupChain
      t ht).kernel ⊥ = (RateChain.semigroupChain
        ((partitionChain (Fin (2 * b))).scaled (c + e : ℝ≥0) hce) t ht).kernel ⊥ := by
    apply Measure.ext_of_singleton
    intro y
    rw [FinChain.kernel_apply_singleton, FinChain.kernel_apply_singleton]
    change ENNReal.ofReal ((xiPartitionChain (kingmanStarXi (c + e) 0)).semigroup t ⊥ y) =
      ENNReal.ofReal (((partitionChain (Fin (2 * b))).scaled (c + e : ℝ≥0) hce).semigroup t ⊥ y)
    simp only [RateChain.semigroup, he]
  rw [hChain, kingmanPartition_scaled_half_event_eq b hb _ hce t ht]
  exact clock_half_large b hb hGap

theorem kingmanStar_mixed_kernel_half_event_ub (b : ℕ) (hb : 0 < b) (c e : ℝ≥0)
    (hc : 0 < (c : ℝ)) {t : ℝ} (ht : 0 < t) (hGap : (b : ℝ) * c * t < 1)
    [MetricSpace (XiPrefixState (2 * b))]
    [MeasurableSpace (D t (XiPrefixState (2 * b)))] [BorelSpace (D t (XiPrefixState (2 * b)))]
    [MeasurableSpace (D t (XiPrefixState (2 * b) × XiPrefixState (2 * b)))]
    [BorelSpace (D t (XiPrefixState (2 * b) × XiPrefixState (2 * b)))] :
    (((xiPartitionChain (α := Fin (2 * b)) (kingmanStarXi c e)).semigroupChain
      t ht.le).kernel ⊥).real {π | π.parts.card ≤ b} ≤
        4 / ((b : ℝ) * (1 - (b : ℝ) * c * t) ^ 2) + (1 - Real.exp (-(e : ℝ) * t)) := by
  let M := ((xiPartitionChain (α := Fin (2 * b)) (kingmanStarXi c e)).semigroupChain
      t ht.le).kernel ⊥
  let N := (((partitionChain (Fin (2 * b))).scaled c hc).semigroupChain t ht.le).kernel ⊥
  let E := {π : XiPrefixState (2 * b) | π.parts.card ≤ b}
  have htv : eventTV M N ≤ ENNReal.ofReal (1 - Real.exp (-(e : ℝ) * t)) :=
    kingmanStarXi_kernel_eventTV_le c e hc ⊥ ht
  have hab := (eventTV_le_iff _ _ _).1 htv E MeasurableSet.of_discrete
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hab
  have hε : 0 ≤ 1 - Real.exp (-(e : ℝ) * t) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr e.coe_nonneg) ht.le))
  rw [ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_ofReal hε] at h
  have hN : N.real E ≤ 4 / ((b : ℝ) * (1 - (b : ℝ) * c * t) ^ 2) := by
    rw [show N.real E = _ from kingmanPartition_scaled_half_event_eq b hb c hc t ht.le]
    exact clock_half_small b hb hGap
  change M.real E ≤ _
  linarith [((le_abs_self (M.real E - N.real E)).trans h)]

end Rhone.Coalescent.ExchangeablePartition
