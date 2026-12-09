/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Computation.Samplers.SamplerLimitProof
public import Mathlib.MeasureTheory.Measure.Continuity

/-! # Bernoulli law and almost sure termination under ideal fair bits -/

@[expose] public section
open MeasureTheory Filter Finset
open scoped Topology
namespace Rhone.Computation.FairPrefix

structure Source (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) where
  ticket : ℕ → Ω → ℕ
  bounded : ∀ n ω, ticket n ω < 2 ^ n
  lower : ∀ n ω, 2 * ticket n ω ≤ ticket (n + 1) ω
  upper : ∀ n ω, ticket (n + 1) ω ≤ 2 * ticket n ω + 1
  uniform : ∀ n (s : Finset ℕ), s ⊆ range (2 ^ n) →
    μ {ω | ticket n ω ∈ s} = ENNReal.ofReal ((s.card : ℝ) / (2 : ℝ) ^ n)

noncomputable def successAt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (source : Source Ω μ) (p : ℝ) (n : ℕ) : Set Ω :=
  {ω | source.ticket n ω ∈ SamplerLimit.trueTickets n p}

theorem successAt_monotone {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (source : Source Ω μ) (p : ℝ) : Monotone (successAt source p) := by
  apply monotone_nat_of_le_succ
  intro n ω hω
  change source.ticket n ω ∈ SamplerLimit.trueTickets n p at hω
  have ht := (mem_filter.mp hω).2
  change source.ticket (n + 1) ω ∈ SamplerLimit.trueTickets (n + 1) p
  apply mem_filter.mpr
  refine ⟨mem_range.mpr (source.bounded (n + 1) ω), ?_⟩
  have hupper : (source.ticket (n + 1) ω : ℝ) ≤ 2 * source.ticket n ω + 1 := by
    exact_mod_cast source.upper n ω
  rw [pow_succ]
  nlinarith

theorem successAt_mass {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (source : Source Ω μ) (p : ℝ) (n : ℕ) :
    μ (successAt source p n) =
      ENNReal.ofReal (((SamplerLimit.trueTickets n p).card : ℝ) / (2 : ℝ) ^ n) := by
  apply source.uniform n _
  exact filter_subset _ _

theorem eventual_success_mass {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (source : Source Ω μ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    μ (⋃ n, successAt source p n) = ENNReal.ofReal p := by
  have hfinite := (ENNReal.continuous_ofReal.tendsto p).comp
    (SamplerLimit.true_ticket_mass_tendsto hp0 hp1)
  have hmass : Tendsto (fun n => μ (successAt source p n)) atTop
      (𝓝 (ENNReal.ofReal p)) := by
    simpa only [successAt_mass, Function.comp_def] using hfinite
  exact tendsto_nhds_unique (tendsto_measure_iUnion_atTop (successAt_monotone source p)) hmass

noncomputable def ambiguousTickets (bits : ℕ) (p : ℝ) : Finset ℕ :=
  (range (2 ^ bits)).filter
    (fun ticket => (ticket : ℝ) < p * (2 : ℝ) ^ bits ∧
      p * (2 : ℝ) ^ bits < ticket + 1)

theorem ambiguousTickets_card_le_one (bits : ℕ) (p : ℝ) :
    (ambiguousTickets bits p).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  have ha' := (mem_filter.mp ha).2
  have hb' := (mem_filter.mp hb).2
  by_contra hab
  rcases lt_or_gt_of_ne hab with h | h
  · have hcast : (a : ℝ) + 1 ≤ b := by exact_mod_cast Nat.succ_le_of_lt h
    linarith [ha'.2, hb'.1]
  · have hcast : (b : ℝ) + 1 ≤ a := by exact_mod_cast Nat.succ_le_of_lt h
    linarith [hb'.2, ha'.1]

noncomputable def failureAt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (source : Source Ω μ) (p : ℝ) (n : ℕ) : Set Ω :=
  {ω | p * (2 : ℝ) ^ n ≤ source.ticket n ω}

theorem never_decides_null {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (source : Source Ω μ) (p : ℝ) :
    μ {ω | ∀ n, ω ∉ successAt source p n ∧ ω ∉ failureAt source p n} = 0 := by
  let never := {ω | ∀ n, ω ∉ successAt source p n ∧ ω ∉ failureAt source p n}
  have hle (n : ℕ) : μ never ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
    have hs : never ⊆ {ω | source.ticket n ω ∈ ambiguousTickets n p} := by
      intro ω hω
      change source.ticket n ω ∈ ambiguousTickets n p
      apply mem_filter.mpr
      refine ⟨mem_range.mpr (source.bounded n ω), ?_⟩
      have hlow : (source.ticket n ω : ℝ) < p * (2 : ℝ) ^ n := by
        exact lt_of_not_ge (hω n).2
      have hhigh : p * (2 : ℝ) ^ n < source.ticket n ω + 1 := by
        have hnot := (hω n).1
        change source.ticket n ω ∉ SamplerLimit.trueTickets n p at hnot
        simp only [SamplerLimit.trueTickets, mem_filter, mem_range] at hnot
        exact lt_of_not_ge (fun h => hnot ⟨source.bounded n ω, h⟩)
      exact ⟨hlow, hhigh⟩
    calc
      μ never ≤ μ {ω | source.ticket n ω ∈ ambiguousTickets n p} := measure_mono hs
      _ = ENNReal.ofReal (((ambiguousTickets n p).card : ℝ) / (2 : ℝ) ^ n) :=
        source.uniform n _ (filter_subset _ _)
      _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
        apply ENNReal.ofReal_le_ofReal
        have hc : ((ambiguousTickets n p).card : ℝ) ≤ 1 := by
          exact_mod_cast ambiguousTickets_card_le_one n p
        calc
          _ ≤ 1 / (2 : ℝ) ^ n := div_le_div_of_nonneg_right hc (by positivity)
          _ = _ := by rw [div_pow]; simp
  have hgeo := (ENNReal.continuous_ofReal.tendsto 0).comp
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1))
  have hzero : μ never ≤ 0 := by
    simpa only [ENNReal.ofReal_zero] using ge_of_tendsto hgeo (Filter.Eventually.of_forall hle)
  exact le_antisymm hzero (zero_le)

def binaryTicket (bits : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 2 * binaryTicket bits n + if bits n then 1 else 0

theorem binaryTicket_bounded (bits : ℕ → Bool) (n : ℕ) :
    binaryTicket bits n < 2 ^ n := by
  induction n with
  | zero => simp [binaryTicket]
  | succ n ih =>
    simp only [binaryTicket, pow_succ]
    split <;> omega

def bitsSource (μ : Measure (ℕ → Bool))
    (hfair : ∀ n (s : Finset ℕ), s ⊆ range (2 ^ n) →
      μ {bits | binaryTicket bits n ∈ s} =
        ENNReal.ofReal ((s.card : ℝ) / (2 : ℝ) ^ n)) : Source (ℕ → Bool) μ where
  ticket := fun n bits => binaryTicket bits n
  bounded := fun n bits => binaryTicket_bounded bits n
  lower := by intro n bits; simp only [binaryTicket]; split <;> omega
  upper := by intro n bits; simp only [binaryTicket]; split <;> omega
  uniform := hfair

theorem fair_bits_bernoulli {μ : Measure (ℕ → Bool)}
    (hfair : ∀ n (s : Finset ℕ), s ⊆ range (2 ^ n) →
      μ {bits | binaryTicket bits n ∈ s} =
        ENNReal.ofReal ((s.card : ℝ) / (2 : ℝ) ^ n))
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    μ (⋃ n, successAt (bitsSource μ hfair) p n) = ENNReal.ofReal p :=
  eventual_success_mass (bitsSource μ hfair) hp0 hp1

theorem fair_bits_bernoulli_terminates {μ : Measure (ℕ → Bool)}
    (hfair : ∀ n (s : Finset ℕ), s ⊆ range (2 ^ n) →
      μ {bits | binaryTicket bits n ∈ s} =
        ENNReal.ofReal ((s.card : ℝ) / (2 : ℝ) ^ n)) (p : ℝ) :
    μ {bits | ∀ n, bits ∉ successAt (bitsSource μ hfair) p n ∧
      bits ∉ failureAt (bitsSource μ hfair) p n} = 0 :=
  never_decides_null (bitsSource μ hfair) p

end Rhone.Computation.FairPrefix
