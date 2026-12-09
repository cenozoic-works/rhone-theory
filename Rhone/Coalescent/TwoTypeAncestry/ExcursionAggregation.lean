/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.Lambda.ExcursionPartitionGenerator
public import Rhone.Coalescent.TwoTypeAncestry.FounderCapture
public import Rhone.MarkovChain.TwoTypeAncestry.CountWordReversal

/-! # Averaging the fixed-word mark law into the excursion merger rates -/

@[expose] public section

namespace Rhone.Coalescent

open Filter Finset MeasureTheory Rhone.MarkovChain
open scoped Topology

variable {α : Type*} [Fintype α] [DecidableEq α]

noncomputable def wordMergerEntry (φ : ℝ) (π σ : Finpartition (univ : Finset α))
    (v : ExcursionWord) : ℝ :=
  ∑ s ∈ mergeSets π, if mergeBlocks π s = σ then
    wordCaptureFraction φ v ^ s.card * (1 - wordCaptureFraction φ v) ^ (π.parts.card - s.card)
    else 0

theorem wordMergerEntry_reverse (φ : ℝ) (π σ : Finpartition (univ : Finset α)) (v : ExcursionWord) :
    wordMergerEntry φ π σ v.reverse = wordMergerEntry φ π σ v := by
  simp only [wordMergerEntry, wordCaptureFraction_reverse]

theorem wordMergerEntry_mem_Icc {φ : ℝ} (hφ : 0 ≤ φ)
    (π σ : Finpartition (univ : Finset α)) (v : ExcursionWord) :
    wordMergerEntry φ π σ v ∈ Set.Icc (0 : ℝ) 1 := by
  let x := wordCaptureFraction φ v
  have hx := wordCaptureFraction_mem_Icc hφ v
  have hx₀ : 0 ≤ x := hx.1
  have hx₁ : 0 ≤ 1 - x := sub_nonneg.2 hx.2
  constructor
  · unfold wordMergerEntry
    apply sum_nonneg
    intro s _
    split_ifs
    · exact mul_nonneg (pow_nonneg hx₀ _) (pow_nonneg hx₁ _)
    · exact le_rfl
  have hsub : Icc 2 π.parts.card ⊆ range (π.parts.card + 1) := fun k hk =>
    mem_range.2 (Nat.lt_succ_of_le (mem_Icc.1 hk).2)
  calc
    _ ≤ ∑ s ∈ mergeSets π, x ^ s.card * (1 - x) ^ (π.parts.card - s.card) := by
      unfold wordMergerEntry
      apply sum_le_sum
      intro s _
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (pow_nonneg hx₀ _) (pow_nonneg hx₁ _)
    _ = ∑ k ∈ Icc 2 π.parts.card, binomRow π.parts.card x k := by
      rw [sum_mergeSets_card π (fun k => x ^ k * (1 - x) ^ (π.parts.card - k))]
      simp only [binomRow, mul_assoc]
    _ ≤ ∑ k ∈ range (π.parts.card + 1), binomRow π.parts.card x k :=
      sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => binomRow_nonneg hx.1 hx.2 k
    _ = 1 := sum_binomRow _ _

theorem integral_wordMergerEntry (φ r : ℝ) (hφ : 0 < φ) (hr : 0 ≤ r)
    (π σ : Finpartition (univ : Finset α)) :
    (∫ v, wordMergerEntry φ π σ v ∂
      (ExcursionWord.law ((twoTypePoissonProcess φ r hφ hr).pathLaw 1))) =
        excursionPartitionEntry (founderCaptureLaw φ r hφ hr) π σ := by
  let μ := ExcursionWord.law ((twoTypePoissonProcess φ r hφ hr).pathLaw 1)
  have : IsProbabilityMeasure μ := twoTypePoisson_founderWordLaw_isProbabilityMeasure φ r hφ hr
  let f (s : Finset (Finset α)) (v : ExcursionWord) := if mergeBlocks π s = σ then
    wordCaptureFraction φ v ^ s.card * (1 - wordCaptureFraction φ v) ^ (π.parts.card - s.card)
    else 0
  have hf (s : Finset (Finset α)) : Integrable (f s) μ := by
    refine Integrable.of_bound (measurable_of_countable (f s)).aestronglyMeasurable 1 ?_
    refine Filter.Eventually.of_forall fun v => ?_
    obtain ⟨hx₀, hx₁⟩ := wordCaptureFraction_mem_Icc hφ.le v
    have h1 : 0 ≤ 1 - wordCaptureFraction φ v := sub_nonneg.2 hx₁
    have h2 : 1 - wordCaptureFraction φ v ≤ 1 := sub_le_self _ hx₀
    unfold f
    split_ifs
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hx₀ _) (pow_nonneg h1 _))]
      exact (mul_le_of_le_one_left (pow_nonneg h1 _) (pow_le_one₀ hx₀ hx₁)).trans
        (pow_le_one₀ h1 h2)
    · simp
  change (∫ v, ∑ s ∈ mergeSets π, f s v ∂μ) = _
  rw [integral_finsetSum _ (fun s _ => hf s), excursionPartitionEntry]
  apply sum_congr rfl
  intro s _
  unfold f
  split_ifs
  · exact (integral_founderCaptureLaw φ r hφ hr π.parts.card s.card).symm
  · simp

theorem tendsto_twoType_excursion_entry_of_word_mixture
    (w ρ ε : ℕ → ℝ) (hw : ∀ N, 0 ≤ w N)
    (hρ : ∀ N, ρ N ∈ Set.Icc (0 : ℝ) 1) (hε : ∀ N, ε N ∈ Set.Icc (0 : ℝ) 1)
    {φ r : ℝ} (hφ : 0 < φ) (hr : 0 ≤ r)
    (hwlim : Tendsto (fun N : ℕ => w N / N) atTop (𝓝 φ))
    (hρlim : Tendsto (fun N : ℕ => (N : ℝ) * ρ N) atTop (𝓝 r))
    (hc : Tendsto (fun N : ℕ => (N : ℝ) * ε N) atTop (𝓝 0))
    (hεpos : ∀ᶠ N in atTop, 0 < ε N) (π σ : Finpartition (univ : Finset α))
    (J : ℕ → ℝ) (f : ℕ → ExcursionWord → ℝ)
    (hf : ∀ N v, f N v ∈ Set.Icc 0 1)
    (hmix : ∀ᶠ N in atTop, J N = ∫ v, f N v.reverse ∂
      ((twoTypeCountProcess N (w N) (ρ N) (ε N) (hw N) (hρ N) (hε N)).departureWordLaw))
    (hpath : ∀ v, 0 < (ExcursionWord.law ((twoTypePoissonProcess φ r hφ hr).pathLaw 1)).real {v} →
      Tendsto (fun N => f N v.reverse) atTop (𝓝 (wordMergerEntry φ π σ v.reverse))) :
    Tendsto J atTop (𝓝 (excursionPartitionEntry (founderCaptureLaw φ r hφ hr) π σ)) := by
  have ht := tendsto_twoType_excursionLaw_integral w ρ ε hw hρ hε hφ hr hwlim hρlim hc hεpos
    (fun N v => f N v.reverse) (wordMergerEntry φ π σ)
    (fun N v => hf N v.reverse) (wordMergerEntry_mem_Icc hφ.le π σ) (by
      intro v hv
      rw [← wordMergerEntry_reverse φ π σ v]
      exact hpath v hv)
  rw [integral_wordMergerEntry φ r hφ hr π σ] at ht
  exact ht.congr' (hmix.mono fun _ hN => hN.symm)

open DiscreteProcess Matrix in
theorem tendsto_twoType_quietExcursionProb_of_fixed_word
    {S : ℕ → Type*} [∀ N, Fintype (S N)] [∀ N, MeasurableSpace (S N)]
    [∀ N, DiscreteMeasurableSpace (S N)] {A : ∀ N, FinChain (S N)}
    {count : ∀ N, S N → Fin (N + 1)}
    [∀ N, DecidableEq {s : S N // count N s = 0}]
    (x y : ∀ N, {s : S N // count N s = 0})
    (w ρ ε : ℕ → ℝ) (hw : ∀ N, 0 ≤ w N)
    (hρ : ∀ N, ρ N ∈ Set.Icc (0 : ℝ) 1) (hε : ∀ N, ε N ∈ Set.Icc (0 : ℝ) 1)
    (π₀ : ∀ N, Fin (N + 1) → ℝ) (hπ₀ : ∀ N j, 0 ≤ π₀ N j)
    (hπsum : ∀ N, ∑ j, π₀ N j = 1)
    (hπ : ∀ N, π₀ N ᵥ* (twoTypeCountChain N (w N) (ρ N) (ε N)
      (hw N) (hρ N) (hε N)).P = π₀ N)
    (hL : ∀ N, (A N).Lumps (count N)
      ((twoTypeCountChain N (w N) (ρ N) (ε N) (hw N) (hρ N) (hε N)).stationaryReverse
        (π₀ N) (hπ₀ N) (hπ N)))
    {φ r : ℝ} (hφ : 0 < φ) (hr : 0 ≤ r)
    (hwlim : Tendsto (fun N : ℕ => w N / N) atTop (𝓝 φ))
    (hρlim : Tendsto (fun N : ℕ => (N : ℝ) * ρ N) atTop (𝓝 r))
    (hc : Tendsto (fun N : ℕ => (N : ℝ) * ε N) atTop (𝓝 0))
    (hεpos : ∀ᶠ N in atTop, 0 < ε N) (π σ : Finpartition (univ : Finset α))
    (hpath : ∀ v, 0 < (ExcursionWord.law ((twoTypePoissonProcess φ r hφ hr).pathLaw 1)).real {v} →
      Tendsto (fun N => excursionWordEntry ((A N).pathLaw (x N))
        (fun s => (count N s).val) (y N) v.reverse) atTop (𝓝 (wordMergerEntry φ π σ v.reverse))) :
    Tendsto (fun N => (A N).toProcess.quietExcursionProb {s | count N s = 0} (x N) (y N))
      atTop (𝓝 (excursionPartitionEntry (founderCaptureLaw φ r hφ hr) π σ)) := by
  let f (N : ℕ) := excursionWordEntry ((A N).pathLaw (x N)) (fun s => (count N s).val) (y N)
  refine tendsto_twoType_excursion_entry_of_word_mixture w ρ ε hw hρ hε
    hφ hr hwlim hρlim hc hεpos π σ _ f (fun N v => excursionWordEntry_mem_Icc _ _ _ _) ?_ hpath
  have hπlim := tendsto_twoTypeCountChain_stationary_nonquiet w ρ ε hw hρ hε π₀ hπ₀ hπ
    hr hπsum hρlim hc
  have hπpos : ∀ᶠ N : ℕ in atTop, π₀ N 0 ≠ 0 := by
    filter_upwards [hπlim.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with N hN
    have hN' : 1 - π₀ N 0 < 1 := hN
    exact ne_of_gt (by linarith)
  filter_upwards [hπpos, eventually_ge_atTop 1, hεpos] with N hπN hN hεN
  have hQ : MeasurableSet ({s | count N s = 0} : Set (S N)) := MeasurableSet.of_discrete
  have hexit : ((A N).kernel (x N)).real ({s | count N s = 0} : Set (S N))ᶜ ≠ 0 := by
    rw [probReal_compl_eq_one_sub hQ, (hL N).kernel_real_fibre (x N) 0, (x N).property,
      FinChain.stationaryReverse_diag, twoTypeCountChain_quiet_entry]
    exact ne_of_gt (sub_pos.mpr (pow_lt_one₀ (sub_nonneg.mpr (hε N).2) (by linarith) (by omega)))
  exact twoTypeQuietExcursionProb_fin_eq_forwardWordIntegral (w N) (ρ N) (ε N)
    (hw N) (hρ N) (hε N) (π₀ N) (hπ₀ N) (hπ N) hπN (hL N) (x N) (y N) hexit

end Rhone.Coalescent
