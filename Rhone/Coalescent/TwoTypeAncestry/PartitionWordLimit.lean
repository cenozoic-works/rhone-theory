/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.TwoTypeAncestry.ExcursionAggregation
public import Rhone.Coalescent.TwoTypeAncestry.PartitionWord

/-! # Conditional partition transition limit for each backward excursion word -/

@[expose] public section

namespace Rhone.Coalescent

open Filter Finset MeasureTheory Rhone.MarkovChain TwoTypeCapture
open scoped Topology

variable {α : Type*} [Fintype α] [DecidableEq α]

noncomputable def twoTypePartitionWordEntry (N : ℕ) (w ρ ε : ℝ)
    (hw : 0 ≤ w) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (π σ : Finpartition (univ : Finset α)) (v : ExcursionWord) : ℝ :=
  if hv : ∀ i : Fin v.length, (v.2 i).val < N then
    (fixedWordChoiceLaw N w ρ ε hw hρ hε (m := v.1) (b := π.parts.card)
      (fun i => (v.2 i).val) (fun i => Nat.pos_of_ne_zero (v.2 i).property) hv).real
        {ω | excursionOutputPartition π ω = σ}
  else 0

theorem twoTypePartitionWordEntry_mem_Icc (N : ℕ) (w ρ ε : ℝ)
    (hw : 0 ≤ w) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (π σ : Finpartition (univ : Finset α)) (v : ExcursionWord) :
    twoTypePartitionWordEntry N w ρ ε hw hρ hε π σ v ∈ Set.Icc (0 : ℝ) 1 := by
  unfold twoTypePartitionWordEntry
  split_ifs with h
  · unfold fixedWordChoiceLaw
    exact ⟨measureReal_nonneg, measureReal_le_one⟩
  · exact ⟨le_rfl, zero_le_one⟩

theorem tendsto_twoType_partitionWordEntry (w ρ ε : ℕ → ℝ)
    (hw : ∀ N, 0 ≤ w N) (hρ : ∀ N, ρ N ∈ Set.Icc (0 : ℝ) 1)
    (hε : ∀ N, ε N ∈ Set.Icc (0 : ℝ) 1)
    {φ r : ℝ} (hφ : 0 < φ)
    (hwlim : Tendsto (fun N : ℕ => w N / N) atTop (𝓝 φ))
    (hρlim : Tendsto (fun N : ℕ => (N : ℝ) * ρ N) atTop (𝓝 r))
    (hc : Tendsto (fun N : ℕ => (N : ℝ) * ε N) atTop (𝓝 0))
    (π σ : Finpartition (univ : Finset α)) (hσ : σ ≠ π) (v : ExcursionWord)
    (hFounder : (v.2 (Fin.last v.1)).val = 1) (hret : 0 < r ∨ v.1 = 0) :
    Tendsto (fun N : ℕ => twoTypePartitionWordEntry N (w N) (ρ N) (ε N)
      (hw N) (hρ N) (hε N) π σ v) atTop (𝓝 (wordMergerEntry φ π σ v)) := by
  let j (i : Fin v.length) := (v.2 i).val
  let a (N : ℕ) (t : Fin v.length) := highParentGivenLow N (w N) (ρ N) (ε N) (j t)
  let b (N : ℕ) (t : Fin v.length) := highParentGivenHigh N (w N) (ρ N) (ε N) (j t)
  let X (N : ℕ) := 1 - ∏ t, (1 - a N t)
  let R (N : ℕ) := twoTypePartitionWordEntry N (w N) (ρ N) (ε N) (hw N) (hρ N) (hε N) π σ v
  let I (N : ℕ) := capturePartitionEntry π (X N) σ
  let q := ((π.parts.card : ℝ) ^ 2)
  let err (N : ℕ) := (∑ t : Fin v.length, q * ((N - j t : ℕ) : ℝ)⁻¹) +
    (∑ t : Fin v.length, if t.val = 0 then 0 else (π.parts.card : ℝ) * (1 - b N t)) +
    q * (N : ℝ)⁻¹
  have hX : Tendsto X atTop (𝓝 (wordCaptureFraction φ v)) := by
    simpa [X, a, j, wordCaptureFraction] using
      tendsto_twoType_path_capture_prob hφ hwlim hρlim hc j
  have hI : Tendsto I atTop (𝓝 (wordMergerEntry φ π σ v)) := by
    unfold I capturePartitionEntry wordMergerEntry
    refine tendsto_finsetSum _ fun s _ => ?_
    by_cases hs : mergeBlocks π s = σ
    · simpa only [ite_eq_left hs] using
        (hX.pow s.card).mul (((tendsto_const_nhds (x := (1 : ℝ))).sub hX).pow _)
    · simp [hs]
  have hL (t : Fin v.length) : Tendsto (fun N => (N - j t : ℕ)) atTop atTop := by
    apply tendsto_atTop.2
    intro h
    filter_upwards [eventually_ge_atTop (h + j t)] with N hN
    omega
  have he₁ : Tendsto (fun N => ∑ t : Fin v.length, q * ((N - j t : ℕ) : ℝ)⁻¹)
      atTop (𝓝 0) := by
    simpa using tendsto_finsetSum univ (fun t _ =>
      ((tendsto_natCast_atTop_atTop.comp (hL t)).inv_tendsto_atTop).const_mul q)
  have he₂a (t : Fin v.length) : Tendsto (fun N =>
      if t.val = 0 then 0 else (π.parts.card : ℝ) * (1 - b N t)) atTop (𝓝 (0 : ℝ)) := by
    by_cases ht : t.val = 0
    · simp [ht]
    rcases hret with hr | hv
    · have hh := tendsto_highParentGivenHigh hφ hr hwlim hρlim hc
        (Nat.pos_of_ne_zero (v.2 t).property)
      have hh' := ((tendsto_const_nhds (x := (1 : ℝ))).sub hh).const_mul (π.parts.card : ℝ)
      simpa only [b, j, ite_eq_right ht, sub_self, mul_zero] using hh'
    · have htl := t.isLt
      change t.val < v.1 + 1 at htl
      omega
  have he₂ : Tendsto (fun N => ∑ t : Fin v.length,
      if t.val = 0 then 0 else (π.parts.card : ℝ) * (1 - b N t)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum univ (fun t _ => he₂a t)
  have he₀ : Tendsto (fun N : ℕ => q * (N : ℝ)⁻¹) atTop (𝓝 0) := by
    have ht : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    simpa using ht.inv_tendsto_atTop.const_mul q
  have he : Tendsto err atTop (𝓝 0) := by
    simpa [err] using (he₁.add he₂).add he₀
  have hbound : ∀ᶠ N in atTop, |R N - I N| ≤ err N := by
    have hvalid : ∀ᶠ N in atTop, ∀ t : Fin v.length, j t < N :=
      eventually_all.2 fun t => (eventually_ge_atTop (j t + 1)).mono fun _ h => h
    filter_upwards [hvalid] with N hN
    unfold R twoTypePartitionWordEntry
    rw [dite_eq_left hN]
    unfold fixedWordChoiceLaw
    exact choiceLaw_partition_diff_le π
      (Nat.zero_lt_of_lt (hN (Fin.last v.1))) (fun t => Nat.sub_pos_of_lt (hN t))
      (fun t => Nat.pos_of_ne_zero (v.2 t).property)
      (fun t => ⟨a N t, highParentGivenLow_mem_unitInterval (hN t).le (hw N) (hρ N) (hε N)⟩)
      (fun t => ⟨b N t, highParentGivenHigh_mem_unitInterval (hN t).le (hw N) (hρ N) (hε N)⟩)
      hFounder σ hσ
  have habs : Tendsto (fun N => |R N - I N|) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) hbound he
  have hd : Tendsto (fun N => R N - I N) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using habs)
  simpa only [zero_add, sub_add_cancel, R] using hd.add hI

theorem founderWord_reverse_last_eq_one (φ r : ℝ) (hφ : 0 < φ) (hr : 0 ≤ r)
    (v : ExcursionWord)
    (hv : 0 < (ExcursionWord.law ((twoTypePoissonProcess φ r hφ hr).pathLaw 1)).real {v}) :
    (v.reverse.2 (Fin.last v.1)).val = 1 := by
  rw [measureReal_def, ExcursionWord.law_apply_singleton, ← measureReal_def,
    ExcursionWord.event, DiscreteProcess.pathLaw_real_cylinder] at hv
  have ha : v.trajectory 0 = 1 := by
    by_contra h
    rw [ite_eq_right (Ne.symm h), zero_mul] at hv
    exact (lt_irrefl 0) hv
  have hvlen : 0 < v.length := Nat.succ_pos _
  rw [ExcursionWord.trajectory, dite_eq_left hvlen] at ha
  change (v.2 (Fin.last v.1).rev).val = 1
  rw [Fin.rev_last]
  exact ha

theorem tendsto_twoType_partitionWord_mixture
    (w ρ ε : ℕ → ℝ) (hw : ∀ N, 0 ≤ w N) (hρ : ∀ N, ρ N ∈ Set.Icc (0 : ℝ) 1)
    (hε : ∀ N, ε N ∈ Set.Icc (0 : ℝ) 1)
    {φ r : ℝ} (hφ : 0 < φ) (hr : 0 ≤ r)
    (hwlim : Tendsto (fun N : ℕ => w N / N) atTop (𝓝 φ))
    (hρlim : Tendsto (fun N : ℕ => (N : ℝ) * ρ N) atTop (𝓝 r))
    (hc : Tendsto (fun N : ℕ => (N : ℝ) * ε N) atTop (𝓝 0))
    (hεpos : ∀ᶠ N in atTop, 0 < ε N)
    (π σ : Finpartition (univ : Finset α)) (hσ : σ ≠ π)
    (J : ℕ → ℝ)
    (hmix : ∀ᶠ N in atTop, J N =
      ∫ v, twoTypePartitionWordEntry N (w N) (ρ N) (ε N) (hw N) (hρ N) (hε N) π σ v.reverse
        ∂((twoTypeCountProcess N (w N) (ρ N) (ε N) (hw N) (hρ N) (hε N)).departureWordLaw)) :
    Tendsto J atTop (𝓝 (excursionPartitionEntry (founderCaptureLaw φ r hφ hr) π σ)) := by
  apply tendsto_twoType_excursion_entry_of_word_mixture w ρ ε hw hρ hε
    hφ hr hwlim hρlim hc hεpos π σ J
    (fun N => twoTypePartitionWordEntry N (w N) (ρ N) (ε N) (hw N) (hρ N) (hε N) π σ)
    (fun N => twoTypePartitionWordEntry_mem_Icc N (w N) (ρ N) (ε N) (hw N) (hρ N) (hε N) π σ)
    hmix
  intro v hv
  apply tendsto_twoType_partitionWordEntry w ρ ε hw hρ hε hφ hwlim hρlim hc π σ hσ v.reverse
    (founderWord_reverse_last_eq_one φ r hφ hr v hv)
  rcases hr.lt_or_eq with hpos | he
  · exact Or.inl hpos
  · right
    subst r
    rw [twoTypePoisson_founderWordLaw_zero_real_singleton] at hv
    split_ifs at hv with hvlen
    · have h : v.length = 1 := hvlen.1
      change v.1 + 1 = 1 at h
      change v.1 = 0
      omega
    · exact (lt_irrefl 0 hv).elim

end Rhone.Coalescent
