/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.WrightFisher.FiniteMutationStationary
public import Rhone.MarkovChain.WrightFisher.Information
public import Rhone.Dynamics.DiploidSelection

/-! # Atomic equilibrium after finite Wright–Fisher selection and mutation -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain.WrightFisherFiniteMutation

open Finset Matrix MeasureTheory Rhone.Dynamics
open scoped ENNReal

variable {N : ℕ}

def selectedChain (selection : Fin (N + 1) → ℝ) (hs : ∀ i, selection i ∈ Set.Icc 0 1)
    (u v : ℝ) (hu : 0 < u) (hu' : u < 1) (hv : 0 < v) (hv' : v < 1) :
    FinChain (Fin (N + 1)) where
  P i j := binomRow N (offspringProbability u v (selection i)) j.val
  nonneg i j := by
    obtain ⟨h0,h1⟩ := offspringProbability_pos_lt_one hu hu' hv hv' (hs i)
    exact binomRow_nonneg h0.le h1.le _
  row_sum i := by
    rw [Fin.sum_univ_eq_sum_range (f := binomRow N (offspringProbability u v (selection i)))]
    exact sum_binomRow N _

theorem selectedChain_atoms (hN : 0 < N)
    (selection : Fin (N + 1) → ℝ) (hs : ∀ i, selection i ∈ Set.Icc 0 1)
    (u v : ℝ) (hu : 0 < u) (hu' : u < 1) (hv : 0 < v) (hv' : v < 1) :
    let C := selectedChain selection hs u v hu hu' hv hv'
    ∃! π : Fin (N + 1) → ℝ, (∀ j, 0 < π j) ∧ (∑ j, π j = 1) ∧ π ᵥ* C.P = π ∧
      0 < frequencyLaw π {0} ∧ 0 < frequencyLaw π {1} ∧ ¬ frequencyLaw π ≪ volume := by
  intro C
  have hP (i j : Fin (N + 1)) : 0 < C.P i j := by
    obtain ⟨h0,h1⟩ := offspringProbability_pos_lt_one hu hu' hv hv' (hs i)
    change 0 < binomRow N (offspringProbability u v (selection i)) j.val
    unfold binomRow
    have hc : (0 : ℝ) < N.choose j.val := by exact_mod_cast Nat.choose_pos (Fin.is_le j)
    positivity
  obtain ⟨π, hp, hz, he⟩ := C.exists_stationary_probability
  have hlaw (r : Fin (N + 1) → ℝ) (hr : ∀ j, 0 ≤ r j) (hn : ∑ j, r j = 1)
      (h : r ᵥ* C.P = r) : IsPositiveMatrixEigenlaw C.P 1 r := by
    apply isPositiveMatrixEigenlaw_of_nonneg hP hr hn
    intro j
    simpa only [vecMul, dotProduct, one_mul] using congrFun h j
  have hp' := hlaw π hp hz he
  have hends := frequencyLaw_endpoints hN π hp'.2.1
  refine ⟨π, ⟨hp'.2.1, hz, he, hends.1, hends.2, ?_⟩, ?_⟩
  · intro hac
    exact hends.1.ne' (hac (show volume ({0} : Set ℝ) = 0 from measure_singleton _))
  · intro q hq
    exact (isPositiveMatrixEigenlaw_unique hP
      (hlaw q (fun j => (hq.1 j).le) hq.2.1 hq.2.2.1) hp').2

private theorem stationary_component_ge (C : FinChain (Fin (N + 1)))
    (π : Fin (N + 1) → ℝ) (hπ : ∀ j, 0 ≤ π j) (hs : ∑ j, π j = 1)
    (he : π ᵥ* C.P = π) (j : Fin (N + 1)) (a : ℝ) (ha : ∀ i, a ≤ C.P i j) :
    a ≤ π j := by
  calc
    a = ∑ i, π i * a := by rw [← sum_mul, hs, one_mul]
    _ ≤ ∑ i, π i * C.P i j :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ha i) (hπ i)
    _ = π j := congrFun he j

theorem selectedChain_stationary_endpoint_bounds
    (selection : Fin (N + 1) → ℝ) (hs : ∀ i, selection i ∈ Set.Icc 0 1)
    (u v : ℝ) (hu : 0 < u) (hu' : u < 1) (hv : 0 < v) (hv' : v < 1)
    (π : Fin (N + 1) → ℝ) (hπ : ∀ j, 0 ≤ π j) (hπsum : ∑ j, π j = 1)
    (he : π ᵥ* (selectedChain selection hs u v hu hu' hv hv').P = π) :
    min (1 - u) v ^ N ≤ π 0 ∧ min u (1 - v) ^ N ≤ π (Fin.last N) := by
  let C := selectedChain selection hs u v hu hu' hv hv'
  have hmix (a b x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
      min a b ≤ a * (1 - x) + b * x := by
    have h1 := mul_le_mul_of_nonneg_right (min_le_left a b) (sub_nonneg.mpr hx.2)
    have h2 := mul_le_mul_of_nonneg_right (min_le_right a b) hx.1
    linarith
  constructor
  · apply stationary_component_ge C π hπ hπsum he
    intro i
    have h : min (1 - u) v ≤ 1 - offspringProbability u v (selection i) := by
      have hh := hmix (1-u) v (selection i) (hs i)
      unfold offspringProbability
      linarith
    change min (1-u) v ^ N ≤ binomRow N (offspringProbability u v (selection i)) 0
    simpa only [binomRow, Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero] using
      pow_le_pow_left₀ (le_min (by linarith) hv.le) h N
  · apply stationary_component_ge C π hπ hπsum he
    intro i
    have h : min u (1-v) ≤ offspringProbability u v (selection i) :=
      hmix u (1-v) (selection i) (hs i)
    change min u (1-v) ^ N ≤ binomRow N (offspringProbability u v (selection i)) N
    simpa only [binomRow, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one] using
      pow_le_pow_left₀ (le_min hu.le (by linarith)) h N

theorem haploidSelected_frequency_not_density (hN : 0 < N) (s u v : ℝ)
    (hu : 0 < u) (hu' : u < 1) (hv : 0 < v) (hv' : v < 1) :
    let C := selectedChain (fun i => wfSelectedFrequency s (frequency i))
      (fun i => wfSelectedFrequency_mem s (frequency_mem hN i)) u v hu hu' hv hv'
    ∃! π : Fin (N + 1) → ℝ, (∀ j, 0 < π j) ∧ (∑ j, π j = 1) ∧ π ᵥ* C.P = π ∧
      0 < frequencyLaw π {0} ∧ 0 < frequencyLaw π {1} ∧ ¬ frequencyLaw π ≪ volume :=
  selectedChain_atoms hN _ _ u v hu hu' hv hv'

theorem diploid_viability_probability {a b c x : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) : selStep a b c x ∈ Set.Icc (0 : ℝ) 1 := by
  have hden := meanFit_pos ha hb hc hx.1 hx.2
  have hA := mul_nonneg (sq_nonneg x) ha.le
  have hB := mul_nonneg (mul_nonneg hx.1 (sub_nonneg.mpr hx.2)) hb.le
  have hC := mul_nonneg (sq_nonneg (1 - x)) hc.le
  unfold selStep
  refine ⟨div_nonneg (add_nonneg hA hB) hden.le, (div_le_one hden).2 ?_⟩
  unfold meanFit
  linarith

theorem diploidSelected_frequency_not_density {adults : ℕ} (hD : 0 < adults) (a b c u v : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hu : 0 < u) (hu' : u < 1) (hv : 0 < v) (hv' : v < 1) :
    let C := selectedChain (N := 2 * adults) (fun i => selStep a b c (frequency i))
      (fun i => diploid_viability_probability ha hb hc (frequency_mem (by omega) i)) u v hu hu' hv hv'
    ∃! π : Fin (2 * adults + 1) → ℝ, (∀ j, 0 < π j) ∧ (∑ j, π j = 1) ∧ π ᵥ* C.P = π ∧
      0 < frequencyLaw π {0} ∧ 0 < frequencyLaw π {1} ∧ ¬ frequencyLaw π ≪ volume :=
  selectedChain_atoms (by omega) _ _ u v hu hu' hv hv'

end Rhone.MarkovChain.WrightFisherFiniteMutation
