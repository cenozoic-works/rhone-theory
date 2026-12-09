/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.SiteFrequencySpectrum.CalendarPartitionPairSurvival
public import Mathlib.Data.Nat.Choose.Sum

/-! # Calendar spectrum bins and fresh-subsample MRCA means -/

@[expose] public section

namespace Rhone.Statistics.CalendarPartitionSpectrum

open Coalescent Coalescent.ExchangeablePartition Finset MeasureTheory
open Rhone.MarkovChain PartitionPairExposure
open scoped ENNReal NNReal

abbrev CalendarSubsample (n k : ℕ) :=
  ↥((univ : Finset (Fin n)).powersetCard k)

def calendarSubsampleEmbedding {n k : ℕ} (S : CalendarSubsample n k) : Fin k ↪ Fin n :=
  (S.val.orderEmbOfFin (mem_powersetCard.mp S.property).2).toEmbedding

private theorem mem_calendarSubsample_range {n k : ℕ} (S : CalendarSubsample n k) (x : Fin n) :
    x ∈ Set.range (calendarSubsampleEmbedding S) ↔ x ∈ S.val := by
  rw [calendarSubsampleEmbedding, RelEmbedding.coe_toEmbedding, range_orderEmbOfFin]
  rfl

private theorem part_top_eq_univ {n : ℕ} (x : Fin n) :
    (⊤ : Parts n).part x = univ :=
  mem_singleton.mp (Finpartition.parts_top_subset _ ((⊤ : Parts n).part_mem.mpr (mem_univ x)))

private theorem restrict_top {n k : ℕ} (e : Fin k ↪ Fin n) :
    restrictAlong e (⊤ : Parts n) = (⊤ : Parts k) := by
  apply finpartition_eq_of_mem_part_iff
  intro x y
  rw [part_restrictAlong, part_top_eq_univ, part_top_eq_univ, mem_pullBlock]
  simp

theorem calendarSubsample_restrict_top_iff {n k : ℕ} (hk : 0 < k)
    (S : CalendarSubsample n k) (π : Parts n) :
    restrictAlong (calendarSubsampleEmbedding S) π = (⊤ : Parts k) ↔
      ∃ B ∈ π.parts, S.val ⊆ B := by
  let e := calendarSubsampleEmbedding S
  change restrictAlong e π = ⊤ ↔ _
  constructor
  · intro h
    let z : Fin k := ⟨0, hk⟩
    refine ⟨π.part (e z), π.part_mem.mpr (mem_univ _), ?_⟩
    intro x hx
    obtain ⟨y, rfl⟩ := (mem_calendarSubsample_range S x).mpr hx
    have hy : y ∈ (restrictAlong e π).part z := by rw [h, part_top_eq_univ]; simp
    rwa [part_restrictAlong, mem_pullBlock] at hy
  · rintro ⟨B, hB, hS⟩
    have hm (x : Fin k) : e x ∈ B :=
      hS ((mem_calendarSubsample_range S (e x)).mp ⟨x, rfl⟩)
    apply finpartition_eq_of_mem_part_iff
    intro x y
    rw [part_restrictAlong, mem_pullBlock, π.part_eq_of_mem hB (hm x), part_top_eq_univ]
    simp [hm]

private theorem contained_subsamples_count {n k : ℕ} (B : Finset (Fin n)) :
    (∑ S : CalendarSubsample n k, if S.val ⊆ B then (1 : ℕ) else 0) = B.card.choose k := by
  classical
  let U := (univ : Finset (Fin n)).powersetCard k
  change (∑ S ∈ U.attach, if S.val ⊆ B then (1 : ℕ) else 0) = _
  rw [sum_attach U (fun S : Finset (Fin n) => if S ⊆ B then (1 : ℕ) else 0)]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have h : U.filter (fun S => S ⊆ B) = B.powersetCard k := by
    ext S
    simp [U, mem_powersetCard]
    exact and_comm
  rw [h, card_powersetCard]
  rfl

/-- A nonempty subsample has reached its MRCA precisely when it lies in one block. -/
theorem sum_calendarSubsample_absorbed {n k : ℕ} (hk : 0 < k) (π : Parts n) :
    (∑ S : CalendarSubsample n k,
      if restrictAlong (calendarSubsampleEmbedding S) π = ⊤ then (1 : ℕ) else 0) =
      ∑ B ∈ π.parts, B.card.choose k := by
  classical
  simp_rw [calendarSubsample_restrict_top_iff hk]
  calc
    _ = ∑ S : CalendarSubsample n k, ∑ B ∈ π.parts, if S.val ⊆ B then (1 : ℕ) else 0 := by
      apply sum_congr rfl
      intro S _
      by_cases h : ∃ B ∈ π.parts, S.val ⊆ B
      · obtain ⟨B, hB, hs⟩ := h
        rw [ite_eq_left ⟨B, hB, hs⟩, sum_eq_single_of_mem B hB]
        · rw [ite_eq_left hs]
        · intro C hC hne
          apply ite_eq_right
          intro hc
          obtain ⟨x, hx⟩ : S.val.Nonempty :=
            card_pos.mp (by rw [(mem_powersetCard.mp S.property).2]; exact hk)
          exact hne (π.eq_of_mem_parts hC hB (hc hx) (hs hx))
      · rw [ite_eq_right h]
        exact (sum_eq_zero fun B hB => ite_eq_right (fun hs => h ⟨B, hB, hs⟩)).symm
    _ = _ := by rw [sum_comm]; simp_rw [contained_subsamples_count]

private theorem card_block_lt_of_live {n : ℕ} {π : Parts n} (hπ : π ≠ ⊤)
    {B : Finset (Fin n)} (hB : B ∈ π.parts) : B.card < n := by
  have hle : B.card ≤ n := by simpa using card_le_univ B
  by_contra! hn
  have hcard : B.card = Fintype.card (Fin n) := by simpa using le_antisymm hle hn
  have hu : B = univ := eq_of_subset_of_card_le (subset_univ B) (by simpa using hcard.symm.le)
  apply hπ
  apply finpartition_eq_of_mem_part_iff
  intro x y
  rw [π.part_eq_of_mem hB (by rw [hu]; simp), hu, part_top_eq_univ]

/-- The binomially weighted live spectrum reward counts absorbed proper subsamples. -/
theorem calendarBinReward_choose_sum {n : ℕ} (k : ℕ) {π : Parts n} (hπ : π ≠ ⊤) :
    (∑ j ∈ range n, (j.choose k : ℝ≥0∞) * calendarBinReward j π) =
      ∑ B ∈ π.parts, (B.card.choose k : ℝ≥0∞) := by
  classical
  simp_rw [calendarBinReward_eq_card, ite_eq_right hπ]
  rw [← sum_fiberwise_of_maps_to (fun B hB => mem_range.mpr (card_block_lt_of_live hπ hB))
    (fun B => (B.card.choose k : ℝ≥0∞))]
  apply sum_congr rfl
  intro j hj
  rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
  apply sum_congr rfl
  intro B hB
  rw [(mem_filter.mp hB).2]

/-- Hypergeometric incidence at a fixed partition, before any integration. -/
theorem calendarSubsample_live_bin_identity {n k : ℕ} (hk : 0 < k) (π : Parts n) :
    (∑ S : CalendarSubsample n k, calendarLiveReward
        (restrictAlong (calendarSubsampleEmbedding S) π)) +
      (∑ j ∈ range n, (j.choose k : ℝ≥0∞) * calendarBinReward j π) =
      (n.choose k : ℝ≥0∞) * calendarLiveReward π := by
  classical
  by_cases hπ : π = ⊤
  · subst π
    simp [restrict_top, calendarLiveReward, calendarBinReward_eq_card]
  · rw [calendarBinReward_choose_sum k hπ, calendarLiveReward, ite_eq_right hπ, mul_one]
    have hc := congrArg (fun a : ℕ => (a : ℝ≥0∞)) (sum_calendarSubsample_absorbed hk π)
    push_cast at hc
    rw [← hc, ← sum_add_distrib]
    calc
      _ = ∑ _S : CalendarSubsample n k, (1 : ℝ≥0∞) := by
        apply sum_congr rfl
        intro S _
        by_cases hs : restrictAlong (calendarSubsampleEmbedding S) π = ⊤ <;>
          simp [calendarLiveReward, hs]
      _ = _ := by simp [sum_const, card_powersetCard]

/-- The expected reward of the finite partition chain from all singletons. -/
noncomputable def calendarPartitionRewardAt (F : PartitionRateFamily) {n : ℕ}
    (r : Parts n → ℝ≥0∞) (t : ℝ) : ℝ≥0∞ :=
  ∑ π, r π * ENNReal.ofReal ((F.chains n).semigroup t ⊥ π)

private theorem rewardAt_add (F : PartitionRateFamily) {n : ℕ}
    (f g : Parts n → ℝ≥0∞) (t : ℝ) :
    calendarPartitionRewardAt F (fun π => f π + g π) t =
      calendarPartitionRewardAt F f t + calendarPartitionRewardAt F g t := by
  simp only [calendarPartitionRewardAt, add_mul, sum_add_distrib]

private theorem rewardAt_const_mul (F : PartitionRateFamily) {n : ℕ}
    (c : ℝ≥0∞) (f : Parts n → ℝ≥0∞) (t : ℝ) :
    calendarPartitionRewardAt F (fun π => c * f π) t =
      c * calendarPartitionRewardAt F f t := by
  simp only [calendarPartitionRewardAt, mul_assoc, mul_sum]

private theorem rewardAt_sum (F : PartitionRateFamily) {n : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → Parts n → ℝ≥0∞) (t : ℝ) :
    calendarPartitionRewardAt F (fun π => ∑ j ∈ s, f j π) t =
      ∑ j ∈ s, calendarPartitionRewardAt F (f j) t := by
  simp only [calendarPartitionRewardAt, sum_mul]
  exact sum_comm

theorem calendarPartitionRewardAt_restrict (F : PartitionRateFamily) {n k : ℕ}
    (e : Fin k ↪ Fin n) (r : Parts k → ℝ≥0∞) {t : ℝ} (ht : 0 ≤ t) :
    calendarPartitionRewardAt F (fun π => r (restrictAlong e π)) t =
      calendarPartitionRewardAt F r t := by
  classical
  let f := restrictAlong e
  let P := (F.chains n).semigroup t ⊥
  change (∑ π, r (f π) * ENNReal.ofReal (P π)) =
    ∑ σ, r σ * ENNReal.ofReal ((F.chains k).semigroup t ⊥ σ)
  rw [← sum_fiberwise univ f]
  refine sum_congr rfl fun σ _ => ?_
  calc
    _ = ∑ π with f π = σ, r σ * ENNReal.ofReal (P π) := by
      exact sum_congr rfl fun π hπ => by rw [(mem_filter.mp hπ).2]
    _ = _ := by
      rw [← mul_sum, ← ENNReal.ofReal_sum_of_nonneg (fun π _ =>
        (F.chains n).semigroup_nonneg ht ⊥ π)]
      simp only [f, (F.sampling e).sum_semigroup_fibre t ⊥ σ,
        restrictAlong_bot e.injective]

/-- Restriction turns the live reward of every fixed subsample into the
live reward of a fresh chain of the same size. -/
theorem calendarSubsample_live_bin_semigroup (F : PartitionRateFamily)
    {n k : ℕ} (hk : 0 < k) {t : ℝ} (ht : 0 ≤ t) :
    (n.choose k : ℝ≥0∞) * calendarPartitionRewardAt F (calendarLiveReward (n := n)) t =
      (n.choose k : ℝ≥0∞) * calendarPartitionRewardAt F (calendarLiveReward (n := k)) t +
      ∑ j ∈ range n, (j.choose k : ℝ≥0∞) *
        calendarPartitionRewardAt F (calendarBinReward (n := n) j) t := by
  have heq := congrArg (fun r : Parts n → ℝ≥0∞ => calendarPartitionRewardAt F r t)
    (funext (calendarSubsample_live_bin_identity hk (n := n)))
  simp only [rewardAt_add, rewardAt_sum, rewardAt_const_mul,
    calendarPartitionRewardAt_restrict F _ _ ht, sum_const, nsmul_eq_mul,
    Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin] at heq
  exact heq.symm

private theorem measurable_calendarPartitionRewardAt (F : PartitionRateFamily) {n : ℕ}
    (r : Parts n → ℝ≥0∞) (clock : ℝ → ℝ≥0) (hc : Measurable clock) :
    Measurable (fun t => calendarPartitionRewardAt F r (clock t : ℝ)) := by
  unfold calendarPartitionRewardAt
  apply Finset.measurable_sum
  intro π _
  have hP : Continuous (fun u : ℝ => (F.chains n).semigroup u ⊥ π) :=
    continuous_iff_continuousAt.mpr (fun u => ((F.chains n).hasDerivAt_semigroup u ⊥ π).continuousAt)
  exact measurable_const.mul
    ((hP.measurable.comp (NNReal.continuous_coe.measurable.comp hc)).ennreal_ofReal)

/-- The fresh sample's calendar mean of the live indicator. -/
noncomputable def calendarMrcaMean (F : PartitionRateFamily) (clock : ℝ → ℝ≥0)
    (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ t in Set.Ioi 0, calendarPartitionRewardAt F (calendarLiveReward (n := n)) (clock t : ℝ)

/-- Calendar branch exposure in the indicated frequency bin. -/
noncomputable def calendarBinMean (F : PartitionRateFamily) (clock : ℝ → ℝ≥0)
    (n i : ℕ) : ℝ≥0∞ :=
  ∫⁻ t in Set.Ioi 0, calendarPartitionRewardAt F (calendarBinReward (n := n) i) (clock t : ℝ)

/-- The incidence relation integrated in extended nonnegative reals. The
identity remains valid before any assumption of finite calendar means. -/
theorem calendarMrcaMean_eq_subsample_add_bins (F : PartitionRateFamily)
    (clock : ℝ → ℝ≥0) (hc : Measurable clock) {n k : ℕ} (hk : 0 < k) :
    (n.choose k : ℝ≥0∞) * calendarMrcaMean F clock n =
      (n.choose k : ℝ≥0∞) * calendarMrcaMean F clock k +
        ∑ j ∈ range n, (j.choose k : ℝ≥0∞) * calendarBinMean F clock n j := by
  have h := congrArg (fun f : ℝ → ℝ≥0∞ => ∫⁻ t in Set.Ioi 0, f t)
    (funext fun t => calendarSubsample_live_bin_semigroup F (n := n) hk (clock t).coe_nonneg)
  have hm {m : ℕ} (c : ℝ≥0∞) (r : Parts m → ℝ≥0∞) :
      Measurable (fun t => c * calendarPartitionRewardAt F r (clock t : ℝ)) :=
    measurable_const.mul (measurable_calendarPartitionRewardAt F r clock hc)
  rw [lintegral_add_left (hm _ _), lintegral_finsetSum _ (fun j _ => hm _ _)] at h
  simp_rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)] at h
  exact h

attribute [local instance] observationFiniteStateMeasurableSpace
  observationFiniteStateDiscreteMeasurableSpace

theorem calendarMrcaMean_lt_top_of_finite_pair (F : PartitionRateFamily)
    (clock : ℝ → ℝ≥0) (hc : Measurable clock)
    (hPair : twoTipCalendarSurvivalIntegral F clock < ⊤) (n : ℕ) :
    calendarMrcaMean F clock n < ⊤ := by
  let : TopologicalSpace (Parts n) := ⊥
  let : DiscreteTopology (Parts n) := ⟨rfl⟩
  unfold calendarMrcaMean calendarPartitionRewardAt
  rw [← (F.chains n).lintegral_timeChangedCost ⊥ clock hc calendarLiveReward]
  exact (calendarLiveTime_le_two_tip F n clock hc).trans_lt
    (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hPair)

private theorem binReward_le_card_mul_live {n : ℕ} (i : ℕ) (π : Parts n) :
    calendarBinReward i π ≤ (n : ℝ≥0∞) * calendarLiveReward π := by
  rw [calendarBinReward_eq_card, calendarLiveReward]
  by_cases ht : π = ⊤
  · simp [ht]
  · simp [ht]
    exact (card_filter_le _ _).trans (by simpa using π.card_parts_le_card)

theorem calendarBinMean_lt_top_of_finite_pair (F : PartitionRateFamily)
    (clock : ℝ → ℝ≥0) (hc : Measurable clock)
    (hPair : twoTipCalendarSurvivalIntegral F clock < ⊤) (n i : ℕ) :
    calendarBinMean F clock n i < ⊤ := by
  have hle : calendarBinMean F clock n i ≤ (n : ℝ≥0∞) * calendarMrcaMean F clock n := by
    unfold calendarBinMean calendarMrcaMean
    rw [← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
    apply lintegral_mono
    intro t
    change calendarPartitionRewardAt F (calendarBinReward (n := n) i) (clock t : ℝ) ≤
      (n : ℝ≥0∞) * calendarPartitionRewardAt F (calendarLiveReward (n := n)) (clock t : ℝ)
    rw [← rewardAt_const_mul]
    unfold calendarPartitionRewardAt
    exact sum_le_sum fun π _ => mul_le_mul_of_nonneg_right (binReward_le_card_mul_live i π) zero_le
  exact hle.trans_lt (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _)
    (calendarMrcaMean_lt_top_of_finite_pair F clock hc hPair n))

private theorem alternating_choose (m : ℕ) :
    (∑ k ∈ range (m + 1), (-1 : ℝ) ^ k * (m.choose k : ℝ)) =
      if m = 0 then 1 else 0 := by
  have h := add_pow (-1 : ℝ) 1 m
  simp only [neg_add_cancel, one_pow, mul_one] at h
  rw [← h]
  by_cases hm : m = 0 <;> simp [hm]

private theorem choose_kernel (n i j : ℕ) (hj : j < n) :
    (∑ k ∈ range n, (-1 : ℝ) ^ (k - i) * (k.choose i : ℝ) * (j.choose k : ℝ)) =
      if j = i then 1 else 0 := by
  by_cases hij : i ≤ j
  · have hsub : Ico i (j + 1) ⊆ range n := by
      intro k hk
      exact mem_range.mpr ((mem_Ico.mp hk).2.trans_le (Nat.succ_le_of_lt hj))
    have hzero (k : ℕ) (_ : k ∈ range n) (hk : k ∉ Ico i (j + 1)) :
        (-1 : ℝ) ^ (k - i) * (k.choose i : ℝ) * (j.choose k : ℝ) = 0 := by
      by_cases hki : k < i
      · simp [Nat.choose_eq_zero_of_lt hki]
      · have hjk : j < k := by
          rw [mem_Ico] at hk
          omega
        simp [Nat.choose_eq_zero_of_lt hjk]
    rw [← sum_subset hsub hzero]
    have heq (k : ℕ) (hk : k ∈ Ico i (j + 1)) :
        (-1 : ℝ) ^ (k - i) * (k.choose i : ℝ) * (j.choose k : ℝ) =
          (j.choose i : ℝ) * ((-1 : ℝ) ^ (k - i) * ((j-i).choose (k-i) : ℝ)) := by
      have h : (k.choose i : ℝ) * (j.choose k : ℝ) =
          (j.choose i : ℝ) * ((j-i).choose (k-i) : ℝ) := by
        exact_mod_cast (Nat.mul_comm _ _).trans (Nat.choose_mul (mem_Ico.mp hk).1)
      rw [mul_assoc, h]
      ring
    rw [sum_congr rfl heq, ← mul_sum, sum_Ico_eq_sum_range]
    simp only [show j + 1 - i = (j - i) + 1 by omega, Nat.add_sub_cancel_left,
      alternating_choose]
    by_cases hji : j = i
    · simp [hji]
    · have hne : j - i ≠ 0 := by omega
      simp [hji, hne]
  · have hji : j < i := Nat.lt_of_not_ge hij
    rw [ite_eq_right (ne_of_lt hji)]
    apply sum_eq_zero
    intro k _
    by_cases hk : k < i
    · simp [Nat.choose_eq_zero_of_lt hk]
    · simp [Nat.choose_eq_zero_of_lt (hji.trans_le (Nat.le_of_not_gt hk))]

/-- Finite upper-triangular binomial inversion on the proper size bins. -/
theorem calendar_binomial_inverse (n i : ℕ) (hi : i < n) (b : ℕ → ℝ) :
    (∑ k ∈ range n, (-1 : ℝ) ^ (k - i) * (k.choose i : ℝ) *
      (∑ j ∈ range n, (j.choose k : ℝ) * b j)) = b i := by
  calc
    _ = ∑ j ∈ range n,
        (∑ k ∈ range n, (-1 : ℝ) ^ (k - i) * (k.choose i : ℝ) * (j.choose k : ℝ)) *
          b j := by
      simp_rw [mul_sum, sum_mul, mul_assoc]
      exact sum_comm
    _ = _ := by
      have h (j : ℕ) (hj : j ∈ range n) :
          (∑ k ∈ range n, (-1 : ℝ) ^ (k - i) * (k.choose i : ℝ) * (j.choose k : ℝ)) *
              b j = if j = i then b i else 0 := by
        rw [choose_kernel n i j (mem_range.mp hj)]
        split_ifs with hji <;> simp [hji]
      rw [sum_congr rfl h]
      simp [mem_range.mpr hi]

theorem calendarMrcaMean_subsample_real (F : PartitionRateFamily)
    (clock : ℝ → ℝ≥0) (hc : Measurable clock)
    (hPair : twoTipCalendarSurvivalIntegral F clock < ⊤) {n k : ℕ} (hk : 0 < k) :
    (n.choose k : ℝ) * ((calendarMrcaMean F clock n).toReal - (calendarMrcaMean F clock k).toReal) =
      ∑ j ∈ range n, (j.choose k : ℝ) * (calendarBinMean F clock n j).toReal := by
  have hfin (j : ℕ) (_ : j ∈ range n) :
      (j.choose k : ℝ≥0∞) * calendarBinMean F clock n j ≠ ⊤ :=
    (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _)
      (calendarBinMean_lt_top_of_finite_pair F clock hc hPair n j)).ne
  have h := congrArg ENNReal.toReal (calendarMrcaMean_eq_subsample_add_bins F clock hc (n := n) hk)
  rw [ENNReal.toReal_add (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _)
    (calendarMrcaMean_lt_top_of_finite_pair F clock hc hPair k)).ne (ENNReal.sum_ne_top.mpr hfin),
    ENNReal.toReal_sum hfin] at h
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h
  rw [mul_sub, h, add_sub_cancel_left]

/-- The proper bin exposure is the universal signed binomial transform of
the finite fresh-subsample MRCA means. -/
theorem calendarBinMean_eq_mrca_transform (F : PartitionRateFamily)
    (clock : ℝ → ℝ≥0) (hc : Measurable clock)
    (hPair : twoTipCalendarSurvivalIntegral F clock < ⊤) {n i : ℕ}
    (hi : 0 < i) (hin : i < n) :
    (calendarBinMean F clock n i).toReal =
      ∑ k ∈ range n, (-1 : ℝ) ^ (k - i) * (k.choose i : ℝ) * (n.choose k : ℝ) *
        ((calendarMrcaMean F clock n).toReal - (calendarMrcaMean F clock k).toReal) := by
  rw [← calendar_binomial_inverse n i hin (fun j => (calendarBinMean F clock n j).toReal)]
  apply sum_congr rfl
  intro k _
  by_cases hk : 0 < k
  · rw [← calendarMrcaMean_subsample_real F clock hc hPair hk]
    ring
  · have hk0 : k = 0 := Nat.eq_zero_of_not_pos hk
    simp [Nat.choose_eq_zero_of_lt (hk0 ▸ hi)]

/-- Expanded coefficient of the universal matrix on the fresh MRCA means.
The source matrix starts at sample size two, since the size-one mean is zero. -/
noncomputable def spenceMrcaCoefficient (n i k : ℕ) : ℝ :=
  if i ≤ k then (-1 : ℝ) ^ (k - i + 1) * (n.choose i : ℝ) * ((n - i).choose (k - i) : ℝ)
  else 0

private theorem spenceMrcaCoefficient_eq_neg_choose (n i k : ℕ) :
    spenceMrcaCoefficient n i k =
      -((-1 : ℝ) ^ (k - i) * (k.choose i : ℝ) * (n.choose k : ℝ)) := by
  by_cases hik : i ≤ k
  · rw [spenceMrcaCoefficient, ite_eq_left hik, pow_succ]
    have h : (k.choose i : ℝ) * (n.choose k : ℝ) =
        (n.choose i : ℝ) * ((n - i).choose (k - i) : ℝ) := by
      exact_mod_cast (Nat.mul_comm _ _).trans (Nat.choose_mul hik)
    calc
      _ = -((-1 : ℝ) ^ (k - i) * ((n.choose i : ℝ) * ((n - i).choose (k - i) : ℝ))) := by ring
      _ = _ := by rw [← h]; ring
  · simp [spenceMrcaCoefficient, hik, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hik)]

/-- The source antisingleton-to-bin coefficient, with proper-bin indices. -/
noncomputable def spenceAntisingletonCoefficient (n i j : ℕ) : ℝ :=
  if i ≤ j ∧ j < n then
    (-1 : ℝ) ^ (j - i) * (n.choose i : ℝ) *
      ((n - i - 1).choose (j - i) : ℝ) / ((j : ℝ) + 1)
  else 0

private theorem spenceAntisingletonCoefficient_scale (n i j : ℕ) :
    ((j : ℝ) + 1) * spenceAntisingletonCoefficient n i j =
      if i ≤ j ∧ j < n then
        (-1 : ℝ) ^ (j - i) * (n.choose i : ℝ) * ((n - i - 1).choose (j - i) : ℝ)
      else 0 := by
  by_cases h : i ≤ j ∧ j < n
  · simp only [spenceAntisingletonCoefficient, ite_eq_left h]
    have hn : (j : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  · simp [spenceAntisingletonCoefficient, h]

/-- Column `k` of the source product `B C` has the expanded MRCA coefficient.
The two terms are the diagonal and subdiagonal entries of `C`. -/
theorem spenceMrcaCoefficient_eq_source_BC (n i k : ℕ)
    (hin : i < n) (hk : 2 ≤ k) (hkn : k ≤ n) :
    spenceMrcaCoefficient n i k =
      (k : ℝ) * spenceAntisingletonCoefficient n i (k - 1) -
        ((k : ℝ) + 1) * spenceAntisingletonCoefficient n i k := by
  have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel (show 1 ≤ k by omega)
  have hprev := spenceAntisingletonCoefficient_scale n i (k - 1)
  rw [hcast] at hprev
  rw [hprev, spenceAntisingletonCoefficient_scale]
  by_cases hik : i ≤ k
  · rw [spenceMrcaCoefficient, ite_eq_left hik]
    by_cases hki : k = i
    · subst k
      simp [hin, show ¬ i ≤ i - 1 by omega]
    · have hip : i ≤ k - 1 := by omega
      have hpn : k - 1 < n := by omega
      have hsign : (-1 : ℝ) ^ (k - 1 - i) = (-1 : ℝ) ^ (k - i + 1) := by
        rw [show k - i + 1 = (k - 1 - i) + 2 by omega, pow_add]
        norm_num
      have hneg : (-1 : ℝ) ^ (k - i + 1) = -((-1 : ℝ) ^ (k - i)) := by
        rw [pow_succ]
        ring
      rw [ite_eq_left ⟨hip, hpn⟩, hsign]
      by_cases hlt : k < n
      · rw [ite_eq_left ⟨hik, hlt⟩]
        have hpas : (n - i).choose (k - i) =
            (n - i - 1).choose (k - 1 - i) + (n - i - 1).choose (k - i) := by
          calc
            _ = (n - i - 1 + 1).choose (k - 1 - i + 1) := by congr 1 <;> omega
            _ = (n - i - 1).choose (k - 1 - i) +
                (n - i - 1).choose (k - 1 - i + 1) := Nat.choose_succ_succ' _ _
            _ = _ := by rw [show k - 1 - i + 1 = k - i by omega]
        rw [hpas, Nat.cast_add, hneg]
        ring
      · have hknEq : k = n := by omega
        subst k
        simp [show n - 1 - i = n - i - 1 by omega]
  · simp [spenceMrcaCoefficient, hik, show ¬ i ≤ k - 1 by omega]

theorem calendarMrcaMean_one (F : PartitionRateFamily) (clock : ℝ → ℝ≥0) :
    calendarMrcaMean F clock 1 = 0 := by
  have htop (π : Parts 1) : π = ⊤ := by
    apply finpartition_eq_of_mem_part_iff
    intro x y
    have hy : y = x := Subsingleton.elim _ _
    subst y
    exact iff_of_true (π.mem_part (mem_univ x)) ((⊤ : Parts 1).mem_part (mem_univ x))
  simp [calendarMrcaMean, calendarPartitionRewardAt, calendarLiveReward, htop]

private theorem calendarBinMean_eq_spence_matrix_with_boundary (F : PartitionRateFamily)
    (clock : ℝ → ℝ≥0) (hc : Measurable clock)
    (hPair : twoTipCalendarSurvivalIntegral F clock < ⊤) {n i : ℕ}
    (hi : 0 < i) (hin : i < n) :
    (calendarBinMean F clock n i).toReal =
      ∑ k ∈ range (n + 1), spenceMrcaCoefficient n i k * (calendarMrcaMean F clock k).toReal := by
  let a (k : ℕ) := (calendarMrcaMean F clock k).toReal
  let c (k : ℕ) := (-1 : ℝ) ^ (k - i) * (k.choose i : ℝ) * (n.choose k : ℝ)
  have hc0 : ∑ k ∈ range (n + 1), c k = 0 := by
    simpa [c, ne_of_gt hin] using choose_kernel (n + 1) i n (Nat.lt_succ_self n)
  rw [calendarBinMean_eq_mrca_transform F clock hc hPair hi hin]
  change (∑ k ∈ range n, c k * (a n - a k)) = _
  calc
    _ = ∑ k ∈ range (n + 1), c k * (a n - a k) := by
      rw [sum_range_succ, sub_self, mul_zero, add_zero]
    _ = ∑ k ∈ range (n + 1), spenceMrcaCoefficient n i k * a k := by
      simp_rw [mul_sub, spenceMrcaCoefficient_eq_neg_choose]
      change (∑ k ∈ range (n + 1), (c k * a n - c k * a k)) =
        ∑ k ∈ range (n + 1), -c k * a k
      rw [sum_sub_distrib, ← sum_mul, hc0, zero_mul, zero_sub, ← sum_neg_distrib]
      exact sum_congr rfl fun k _ => by ring

/-- A source matrix row uses fresh samples of sizes two through the full size. -/
theorem calendarBinMean_eq_spence_matrix (F : PartitionRateFamily)
    (clock : ℝ → ℝ≥0) (hc : Measurable clock)
    (hPair : twoTipCalendarSurvivalIntegral F clock < ⊤) {n i : ℕ}
    (hi : 0 < i) (hin : i < n) :
    (calendarBinMean F clock n i).toReal =
      ∑ k ∈ Icc 2 n, spenceMrcaCoefficient n i k * (calendarMrcaMean F clock k).toReal := by
  rw [calendarBinMean_eq_spence_matrix_with_boundary F clock hc hPair hi hin]
  symm
  apply sum_subset (fun k hk => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hk).2))
  intro k hk houtside
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hsmall : k = 0 ∨ k = 1 := by
    simp only [mem_Icc, hkn, and_true] at houtside
    omega
  rcases hsmall with rfl | rfl
  · simp [spenceMrcaCoefficient, Nat.not_le_of_gt hi]
  · simp [calendarMrcaMean_one]

/-- In the Xi calendar marking law, each proper expected frequency bin is
the corresponding universal matrix row applied to the fresh MRCA means. -/
theorem xi_calendar_marked_spectrum_mean_spence_matrix
    (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] {n i : ℕ} {ν : ℝ → ℝ}
    (hν : IsSizeFunction ν) (θ : ℝ≥0)
    (hPair : twoTipCalendarSurvivalIntegral (xiPartitionFamily Ξ) (blockCalendarClock ν) < ⊤)
    (hi : 0 < i) (hin : i < n) :
    let F := xiPartitionFamily Ξ
    let clock := blockCalendarClock ν
    (∫ z : MarkedPartitionPairwise.Observation n,
        BolthausenSznitmanSpectrum.spectrumCount i z.2
        ∂calendarMarkedLaw (F.chains n) clock hν.blockCalendarClock_measurable θ) =
      (θ : ℝ) / 2 *
        ∑ k ∈ Icc 2 n, spenceMrcaCoefficient n i k * (calendarMrcaMean F clock k).toReal := by
  dsimp only
  rw [xi_calendar_marked_spectrum_mean_of_finite_pair Ξ hν θ i hPair]
  change (θ : ℝ) / 2 * (calendarBinMean (xiPartitionFamily Ξ) (blockCalendarClock ν) n i).toReal = _
  rw [calendarBinMean_eq_spence_matrix _ _ hν.blockCalendarClock_measurable hPair hi hin]

end Rhone.Statistics.CalendarPartitionSpectrum
