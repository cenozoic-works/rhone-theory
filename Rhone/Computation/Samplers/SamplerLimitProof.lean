/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Computation.Samplers.SamplersProof
public import Mathlib.Algebra.Order.Floor.Semiring

/-! # Convergence of finite uniform-prefix Bernoulli success masses -/

@[expose] public section
open Filter Finset
open scoped Topology
namespace Rhone.Computation.SamplerLimit

noncomputable def finiteTrueMass (bits : ℕ) (p : ℝ) : ℝ :=
  (⌊p * (2 : ℝ) ^ bits⌋₊ : ℝ) / (2 : ℝ) ^ bits

theorem finiteTrueMass_le (bits : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    finiteTrueMass bits p ≤ p := by
  have hden : (0 : ℝ) < 2 ^ bits := by positivity
  unfold finiteTrueMass
  apply (div_le_iff₀ hden).2
  exact Nat.floor_le (by positivity)

theorem finiteTrueMass_gap (bits : ℕ) (p : ℝ) :
    p - finiteTrueMass bits p < (1 / 2 : ℝ) ^ bits := by
  have hden : (0 : ℝ) < 2 ^ bits := by positivity
  have hfloor := Nat.lt_floor_add_one (p * (2 : ℝ) ^ bits)
  have hmul : finiteTrueMass bits p * (2 : ℝ) ^ bits = ⌊p * (2 : ℝ) ^ bits⌋₊ := by
    simp [finiteTrueMass, ne_of_gt hden]
  have hpow : (1 / 2 : ℝ) ^ bits = 1 / (2 : ℝ) ^ bits := by rw [div_pow]; simp
  rw [hpow]
  apply (lt_div_iff₀ hden).2
  nlinarith

theorem finiteTrueMass_tendsto {p : ℝ} (hp : 0 ≤ p) :
    Tendsto (fun bits => finiteTrueMass bits p) atTop (𝓝 p) := by
  have hgeo : Tendsto (fun bits : ℕ => (1 / 2 : ℝ) ^ bits) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hgap : Tendsto (fun bits => p - finiteTrueMass bits p) atTop (𝓝 0) :=
    squeeze_zero (fun bits => sub_nonneg.mpr (finiteTrueMass_le bits hp))
      (fun bits => (finiteTrueMass_gap bits p).le) hgeo
  have hresult := (tendsto_const_nhds : Tendsto (fun _ : ℕ => p) atTop (𝓝 p)).sub hgap
  simpa using hresult

noncomputable def trueTickets (bits : ℕ) (p : ℝ) : Finset ℕ :=
  (range (2 ^ bits)).filter (fun ticket => (ticket : ℝ) + 1 ≤ p * (2 : ℝ) ^ bits)

theorem trueTickets_eq_range (bits : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    trueTickets bits p = range ⌊p * (2 : ℝ) ^ bits⌋₊ := by
  have hden : (0 : ℝ) < 2 ^ bits := by positivity
  have hprod : 0 ≤ p * (2 : ℝ) ^ bits := by positivity
  have hbound : p * (2 : ℝ) ^ bits ≤ ((2 ^ bits : ℕ) : ℝ) := by
    push_cast
    nlinarith
  have hfloor : ⌊p * (2 : ℝ) ^ bits⌋₊ ≤ 2 ^ bits := Nat.floor_le_of_le hbound
  ext ticket
  simp only [trueTickets, mem_filter, mem_range]
  constructor
  · intro h
    apply Nat.lt_of_succ_le
    apply (Nat.le_floor_iff hprod).2
    exact_mod_cast h.2
  · intro h
    refine ⟨lt_of_lt_of_le h hfloor, ?_⟩
    have hc := (Nat.le_floor_iff hprod).1 (Nat.succ_le_of_lt h)
    exact_mod_cast hc

theorem true_ticket_mass_tendsto {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Tendsto (fun bits => ((trueTickets bits p).card : ℝ) / (2 : ℝ) ^ bits) atTop (𝓝 p) := by
  have heq : (fun bits => ((trueTickets bits p).card : ℝ) / (2 : ℝ) ^ bits) =
      (fun bits => finiteTrueMass bits p) := by
    funext bits
    rw [trueTickets_eq_range bits hp0 hp1, card_range]
    rfl
  rw [heq]
  exact finiteTrueMass_tendsto hp0

end Rhone.Computation.SamplerLimit
