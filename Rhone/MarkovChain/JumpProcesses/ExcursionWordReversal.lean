/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.JumpProcesses.ExcursionDepartureLaw

/-! # Reversal of the full positive excursion word -/

@[expose] public section

namespace Rhone.MarkovChain

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace ExcursionWord

def reverse (v : ExcursionWord) : ExcursionWord := ⟨v.1, fun i => v.2 i.rev⟩

theorem reverse_involutive : Function.Involutive reverse := by
  intro v
  obtain ⟨k, f⟩ := v
  change (⟨k, fun i => f i.rev.rev⟩ : ExcursionWord) = ⟨k, f⟩
  congr 1
  funext i
  rw [Fin.rev_rev]

def journey (v : ExcursionWord) : ℕ → ℕ
  | 0 => 0
  | i + 1 => v.trajectory i

theorem journey_end (v : ExcursionWord) : v.journey (v.length + 1) = 0 := by
  change v.trajectory v.length = 0
  rw [trajectory, dite_eq_right (lt_irrefl _)]

theorem journey_reverse (v : ExcursionWord) (i : ℕ) (hi : i ≤ v.length + 1) :
    v.reverse.journey i = v.journey (v.length + 1 - i) := by
  cases i with
  | zero =>
    rw [Nat.sub_zero]
    exact (journey_end v).symm
  | succ i =>
    have hlen : v.reverse.length = v.length := rfl
    by_cases h : i = v.length
    · subst i
      rw [← hlen, journey_end]
      simp [journey]
    have hlt : i < v.length := by omega
    have hsub : v.length + 1 - (i + 1) = (v.length - 1 - i) + 1 := by omega
    rw [hsub]
    change v.reverse.trajectory i = v.trajectory (v.length - 1 - i)
    have hlt' : v.length - 1 - i < v.length := by omega
    have hh : i < v.reverse.length := hlt
    rw [trajectory, dite_eq_left hh, trajectory, dite_eq_left hlt']
    change (v.2 (⟨i, hlt⟩ : Fin v.length).rev).val =
      (v.2 ⟨v.length - 1 - i, hlt'⟩).val
    apply congrArg (fun k : Fin v.length => (v.2 k).val)
    apply Fin.ext
    simp [Fin.val_rev, Nat.sub_sub, Nat.add_comm]

end ExcursionWord

namespace DiscreteProcess

private theorem weighted_reverse_path {w : ℕ → ℝ} {F B : ℕ → ℕ → ℝ}
    (h : ∀ x y, w x * B x y = w y * F y x) (z : ℕ → ℕ) (n : ℕ) :
    w (z 0) * ∏ i ∈ range n, B (z i) (z (i + 1)) =
      w (z n) * ∏ i ∈ range n, F (z (i + 1)) (z i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, prod_range_succ, ← mul_assoc, ih]
    rw [mul_right_comm, h]
    ac_rfl

variable (P B : DiscreteProcess ℕ) (w : ℕ → ℝ)
  (h : ∀ x y, w x * (B.step x).real {y} = w y * (P.step y).real {x})

include h

theorem departureWordLaw_reverse_real_singleton (h₀ : w 0 ≠ 0) (v : ExcursionWord) :
    B.departureWordLaw.real {v} = P.departureWordLaw.real {v.reverse} := by
  have heq0 : (B.step 0).real {0} = (P.step 0).real {0} :=
    mul_left_cancel₀ h₀ (h 0 0)
  have hExit : (B.step 0).real {j | j ≠ 0} = (P.step 0).real {j | j ≠ 0} := by
    change (B.step 0).real ({0} : Set ℕ)ᶜ = (P.step 0).real ({0} : Set ℕ)ᶜ
    rw [probReal_compl_eq_one_sub (measurableSet_singleton _),
      probReal_compl_eq_one_sub (measurableSet_singleton _), heq0]
  have hmass := weighted_reverse_path h v.journey (v.length + 1)
  rw [ExcursionWord.journey_end] at hmass
  change w 0 * (∏ i ∈ range (v.length + 1), (B.step (v.journey i)).real {v.journey (i + 1)}) =
    w 0 * (∏ i ∈ range (v.length + 1), (P.step (v.journey (i + 1))).real {v.journey i}) at hmass
  have he : (∏ i ∈ range (v.length + 1), (P.step (v.journey (i + 1))).real {v.journey i}) =
      ∏ i ∈ range (v.length + 1), (P.step (v.reverse.journey i)).real
        {v.reverse.journey (i + 1)} := by
    calc
      _ = ∏ i ∈ range (v.length + 1),
          (P.step (v.journey ((v.length + 1) - 1 - i + 1))).real
            {v.journey ((v.length + 1) - 1 - i)} := (prod_range_reflect _ _).symm
      _ = _ := by
        refine prod_congr rfl fun i hi => ?_
        have hil := mem_range.1 hi
        rw [ExcursionWord.journey_reverse v i (by omega),
          ExcursionWord.journey_reverse v (i + 1) (by omega)]
        congr 3 <;> omega
  have hprod := (mul_left_cancel₀ h₀ hmass).trans he
  rw [prod_range_succ', prod_range_succ'] at hprod
  have hlen : v.reverse.length = v.length := rfl
  simp only [ExcursionWord.journey] at hprod
  rw [departureWordLaw_real_singleton, departureWordLaw_real_singleton, hExit]
  rw [hlen, div_mul_eq_mul_div, div_mul_eq_mul_div]
  congr 1
  simpa only [mul_comm] using hprod

theorem map_departureWordLaw_reverse (h₀ : w 0 ≠ 0)
    [IsFiniteMeasure B.departureWordLaw] [IsFiniteMeasure P.departureWordLaw] :
    B.departureWordLaw.map ExcursionWord.reverse = P.departureWordLaw := by
  apply Measure.ext_of_singleton
  intro v
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  have he : ExcursionWord.reverse ⁻¹' ({v} : Set ExcursionWord) = {v.reverse} := by
    ext u
    change u.reverse = v ↔ u = v.reverse
    constructor
    · intro h'
      rw [← h', ExcursionWord.reverse_involutive u]
    · intro h'
      rw [h', ExcursionWord.reverse_involutive v]
  rw [he]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1
  have hm := departureWordLaw_reverse_real_singleton P B w h h₀ v.reverse
  simpa only [measureReal_def, ExcursionWord.reverse_involutive v] using hm

end DiscreteProcess

end Rhone.MarkovChain
