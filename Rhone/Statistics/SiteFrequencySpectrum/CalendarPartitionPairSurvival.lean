/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.SiteFrequencySpectrum.CalendarPartitionSpectrum

/-! # Calendar survival of a partition bounded by its two-tip restrictions -/

@[expose] public section

namespace Rhone.Statistics.CalendarPartitionSpectrum

open MeasureTheory Coalescent Coalescent.ExchangeablePartition Rhone.MarkovChain Finset
open MarkedPartitionPairwise BolthausenSznitmanSpectrum PartitionPairExposure
open scoped ENNReal NNReal ExchangeablePartition

attribute [local instance] observationFiniteStateMeasurableSpace
  observationFiniteStateDiscreteMeasurableSpace

def calendarSeparatedReward {n : ℕ} (e : Fin 2 ↪ Fin n) (π : Parts n) : ℝ≥0∞ :=
  if restrictAlong e π = (⊥ : Parts 2) then 1 else 0

private theorem partition_top_part {n : ℕ} (a : Fin n) : (⊤ : Parts n).part a = univ :=
  mem_singleton.mp (Finpartition.parts_top_subset _ ((⊤ : Parts n).part_mem.mpr (mem_univ a)))

private theorem exists_separated_restriction {n : ℕ} {π : Parts n} (hπ : π ≠ ⊤) :
    ∃ e : Fin 2 ↪ Fin n, restrictAlong e π = (⊥ : Parts 2) := by
  by_contra! h
  apply hπ
  have hmem : ∀ a b : Fin n, b ∈ π.part a := by
    intro a b
    by_contra hnot
    have hab : a ≠ b := fun he => hnot (he ▸ π.mem_part (mem_univ a))
    exact h (pairEmbedding a b hab) ((restricted_bot_iff _ π).mpr hnot)
  apply finpartition_eq_of_mem_part_iff
  intro a b
  rw [partition_top_part]
  simp [hmem]

theorem calendarLiveReward_le_sum_separated {n : ℕ} (π : Parts n) :
    calendarLiveReward π ≤ ∑ e : Fin 2 ↪ Fin n, calendarSeparatedReward e π := by
  classical
  by_cases ht : π = ⊤
  · simp [calendarLiveReward, ht]
  · obtain ⟨e, he⟩ := exists_separated_restriction ht
    calc
      _ = calendarSeparatedReward e π := by simp [calendarLiveReward, calendarSeparatedReward, ht, he]
      _ ≤ _ := Finset.single_le_sum
        (f := fun e' : Fin 2 ↪ Fin n => calendarSeparatedReward e' π)
        (fun _ _ => zero_le) (Finset.mem_univ e)

theorem separated_semigroup_expectation (F : PartitionRateFamily) {n : ℕ}
    (e : Fin 2 ↪ Fin n) {t : ℝ} (ht : 0 ≤ t) :
    (∑ π : Parts n, calendarSeparatedReward e π * ENNReal.ofReal ((F.chains n).semigroup t ⊥ π)) =
      ENNReal.ofReal ((F.chains 2).semigroup t ⊥ ⊥) := by
  classical
  simp only [calendarSeparatedReward, ite_mul, one_mul, zero_mul, ← sum_filter]
  rw [← ENNReal.ofReal_sum_of_nonneg
    (fun π _ => (F.chains n).semigroup_nonneg ht ⊥ π)]
  rw [(F.sampling e).sum_semigroup_fibre t ⊥ ⊥, restrictAlong_bot e.injective]

theorem live_semigroup_expectation_le_two_tip (F : PartitionRateFamily) (n : ℕ)
    {t : ℝ} (ht : 0 ≤ t) :
    (∑ π : Parts n, calendarLiveReward π * ENNReal.ofReal ((F.chains n).semigroup t ⊥ π)) ≤
      (Fintype.card (Fin 2 ↪ Fin n) : ℝ≥0∞) * ENNReal.ofReal ((F.chains 2).semigroup t ⊥ ⊥) := by
  classical
  calc
    _ ≤ ∑ π : Parts n, (∑ e : Fin 2 ↪ Fin n, calendarSeparatedReward e π) *
        ENNReal.ofReal ((F.chains n).semigroup t ⊥ π) :=
      sum_le_sum fun π _ => mul_le_mul_of_nonneg_right (calendarLiveReward_le_sum_separated π) zero_le
    _ = ∑ e : Fin 2 ↪ Fin n, ∑ π : Parts n,
        calendarSeparatedReward e π * ENNReal.ofReal ((F.chains n).semigroup t ⊥ π) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
    _ = _ := by
      simp_rw [separated_semigroup_expectation F _ ht]
      simp [nsmul_eq_mul]

noncomputable def twoTipCalendarSurvivalIntegral (F : PartitionRateFamily)
    (clock : ℝ → ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ t in Set.Ioi 0, ENNReal.ofReal ((F.chains 2).semigroup (clock t : ℝ) ⊥ ⊥)

theorem calendarLiveTime_le_two_tip (F : PartitionRateFamily) (n : ℕ)
    (clock : ℝ → ℝ≥0) (hc : Measurable clock) :
    (∫⁻ p, (F.chains n).timeChangedCost clock calendarLiveReward p ∂(F.chains n).jumpHoldLaw ⊥) ≤
      (Fintype.card (Fin 2 ↪ Fin n) : ℝ≥0∞) * twoTipCalendarSurvivalIntegral F clock := by
  let : TopologicalSpace (Parts n) := ⊥
  let : DiscreteTopology (Parts n) := ⟨rfl⟩
  rw [(F.chains n).lintegral_timeChangedCost ⊥ clock hc calendarLiveReward]
  calc
    _ ≤ ∫⁻ t in Set.Ioi 0, (Fintype.card (Fin 2 ↪ Fin n) : ℝ≥0∞) *
        ENNReal.ofReal ((F.chains 2).semigroup (clock t : ℝ) ⊥ ⊥) :=
      lintegral_mono fun t => live_semigroup_expectation_le_two_tip F n (clock t).coe_nonneg
    _ = _ := lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)

private theorem two_partitions (π : Parts 2) : π = ⊥ ∨ π = ⊤ := by
  let e : Fin 2 ↪ Fin 2 := Function.Embedding.refl _
  by_cases h : (1 : Fin 2) ∈ π.part (0 : Fin 2)
  · right
    have hp : π.part (0 : Fin 2) = univ := by
      ext j
      fin_cases j <;> simp [h, π.mem_part (mem_univ (0 : Fin 2))]
    apply le_antisymm le_top
    intro B hB
    have hBu := mem_singleton.mp (Finpartition.parts_top_subset _ hB)
    subst B
    exact ⟨π.part 0, π.part_mem.mpr (mem_univ _), hp.ge⟩
  · left
    have he := (restricted_bot_iff e π).mpr h
    change restrictAlong id π = ⊥ at he
    rwa [restrictAlong_id] at he

private theorem two_partition_bot_ne_top : (⊥ : Parts 2) ≠ ⊤ := by
  intro h
  have he : (1 : Fin 2) ∈ (⊤ : Parts 2).part (0 : Fin 2) := by
    rw [partition_top_part]
    simp
  rw [← h, part_bot] at he
  simp at he

theorem twoTipCalendarSurvivalIntegral_eq_live (F : PartitionRateFamily)
    (clock : ℝ → ℝ≥0) (hc : Measurable clock) :
    (∫⁻ p, (F.chains 2).timeChangedCost clock calendarLiveReward p ∂(F.chains 2).jumpHoldLaw ⊥) =
      twoTipCalendarSurvivalIntegral F clock := by
  classical
  let : TopologicalSpace (Parts 2) := ⊥
  let : DiscreteTopology (Parts 2) := ⟨rfl⟩
  rw [(F.chains 2).lintegral_timeChangedCost ⊥ clock hc calendarLiveReward]
  unfold twoTipCalendarSurvivalIntegral
  apply lintegral_congr
  intro t
  calc
    _ = calendarLiveReward (⊥ : Parts 2) * ENNReal.ofReal ((F.chains 2).semigroup (clock t : ℝ) ⊥ ⊥) :=
      sum_eq_single (⊥ : Parts 2)
        (fun π _ hπ => by
          have ht := (two_partitions π).resolve_left hπ
          simp [calendarLiveReward, ht]) (fun hb => (hb (mem_univ _)).elim)
    _ = _ := by simp [calendarLiveReward, two_partition_bot_ne_top]

/-- Source: spence_kamm_song2016, Thm. 2.1, pp. 3–4. -/
theorem xi_calendar_marked_spectrum_mean_of_finite_pair
    (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] {n : ℕ} {ν : ℝ → ℝ}
    (hν : IsSizeFunction ν) (θ : ℝ≥0) (i : ℕ)
    (hPair : twoTipCalendarSurvivalIntegral (xiPartitionFamily Ξ) (blockCalendarClock ν) < ⊤) :
    let R := (xiPartitionFamily Ξ).chains n
    (∫ z : Observation n, spectrumCount i z.2
        ∂calendarMarkedLaw R (blockCalendarClock ν) hν.blockCalendarClock_measurable θ) =
      (θ : ℝ) / 2 *
        (∫⁻ t in Set.Ioi 0, ∑ π : Parts n, calendarBinReward i π *
          ENNReal.ofReal (R.semigroup (blockCalendarClock ν t : ℝ) ⊥ π)).toReal := by
  refine xi_calendar_marked_spectrum_mean Ξ hν θ i ?_
  exact (calendarLiveTime_le_two_tip (xiPartitionFamily Ξ) n
    (blockCalendarClock ν) hν.blockCalendarClock_measurable).trans_lt
      (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hPair)

end Rhone.Statistics.CalendarPartitionSpectrum
