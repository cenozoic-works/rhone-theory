/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Computation.Samplers.FairBitBernoulliProof
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # Expected bit cost of ideal fair-bit Bernoulli comparisons -/

@[expose] public section
open MeasureTheory Filter Finset
open scoped Topology

namespace Rhone.Computation.FairPrefix

noncomputable def unresolvedAt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (source : Source Ω μ) (p : ℝ) (n : ℕ) : Set Ω :=
  {ω | source.ticket n ω ∈ ambiguousTickets n p}

theorem unresolved_mass_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (source : Source Ω μ) (p : ℝ) (n : ℕ) :
    μ (unresolvedAt source p n) ≤ (2⁻¹ : ENNReal) ^ n := by
  rw [unresolvedAt, source.uniform n (ambiguousTickets n p) (filter_subset _ _)]
  have hbound : ((ambiguousTickets n p).card : ℝ) / (2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ n := by
    have hc : ((ambiguousTickets n p).card : ℝ) ≤ 1 := by
      exact_mod_cast ambiguousTickets_card_le_one n p
    calc
      _ ≤ 1 / (2 : ℝ) ^ n := div_le_div_of_nonneg_right hc (by positivity)
      _ = _ := by rw [div_pow]; simp
  calc
    _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := ENNReal.ofReal_le_ofReal hbound
    _ = _ := by
      rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      congr 1
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
      simp only [ENNReal.ofReal_one, ENNReal.ofReal_ofNat, one_div]

theorem survival_cost_le_two {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (source : Source Ω μ) (p : ℝ) :
    ∑' n, μ (unresolvedAt source p n) ≤ 2 := by
  calc
    _ ≤ ∑' n, (2⁻¹ : ENNReal) ^ n := ENNReal.tsum_le_tsum (unresolved_mass_le source p)
    _ = 2 := ENNReal.tsum_geometric_two

noncomputable def bitCost {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (source : Source Ω μ) (p : ℝ) (ω : Ω) : ENNReal :=
  ∑' n, (unresolvedAt source p n).indicator (fun _ => 1) ω

theorem expected_bitCost_le_two {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (source : Source Ω μ) (p : ℝ)
    (hm : ∀ n, MeasurableSet (unresolvedAt source p n)) :
    ∫⁻ ω, bitCost source p ω ∂μ ≤ 2 := by
  unfold bitCost
  rw [lintegral_tsum (fun n => (measurable_const.indicator (hm n)).aemeasurable)]
  simp_rw [lintegral_indicator_const (hm _), one_mul]
  exact survival_cost_le_two source p

theorem measurable_binaryTicket (n : ℕ) :
    Measurable (fun bits : ℕ → Bool => binaryTicket bits n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hbit : Measurable (fun bits : ℕ → Bool => if bits n then (1 : ℕ) else 0) :=
      (measurable_of_countable (fun b : Bool => if b then (1 : ℕ) else 0)).comp
        (measurable_pi_apply n)
    exact (measurable_const.mul ih).add hbit

theorem fair_bits_expected_cost {μ : Measure (ℕ → Bool)}
    (hfair : ∀ n (s : Finset ℕ), s ⊆ range (2 ^ n) →
      μ {bits | binaryTicket bits n ∈ s} =
        ENNReal.ofReal ((s.card : ℝ) / (2 : ℝ) ^ n)) (p : ℝ) :
    ∫⁻ bits, bitCost (bitsSource μ hfair) p bits ∂μ ≤ 2 := by
  apply expected_bitCost_le_two
  intro n
  exact (ambiguousTickets n p).measurableSet.preimage (measurable_binaryTicket n)

end Rhone.Computation.FairPrefix
