/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.Lambda.SchweinsbergBound
public import Rhone.Coalescent.LambdaPartitionChain
public import Rhone.MarkovChain.Semigroup
public import Rhone.Coalescent.Lambda.StarCoalescent

/-! # The zero-rate counterexample to a real reciprocal CDI predicate -/

@[expose] public section

namespace Rhone.Coalescent
open MeasureTheory ExchangeablePartition
open scoped ExchangeablePartition ENNReal

/-- Source: berestycki2009, sec. 3.1.3, Thm 3.1, eq. (53), p. 66. -/
theorem lambdaRate_zero_measure (b k : ℕ) : lambdaRate (0 : Measure ℝ) b k = 0 := by
  simp [lambdaRate]

/-- Source: sauers2026_descent, “Descent/Coalescent/DecreaseRate.lean: decreaseRate”. -/
theorem decreaseRate_zero_measure (b : ℕ) :
    decreaseRate (lambdaRate (0 : Measure ℝ)) b = 0 := by
  simp [decreaseRate, lambdaRate_zero_measure]

/--
Source: sauers2026_descent, “Descent/Coalescent/ComingDownCriterion.lean: comesDownFromInfinity”. -/
theorem real_reciprocal_criterion_zero_measure :
    comesDownFromInfinity (decreaseRate (lambdaRate (0 : Measure ℝ))) := by
  simp [comesDownFromInfinity, decreaseRate_zero_measure]

/-- Source: berestycki2009, sec. 3.1.3, Thm 3.1, eq. (53), p. 66. -/
@[instance_reducible]
def zeroPartition (_time : ℝ) : EInf := ⊥

/-- Source: berestycki2009, sec. 3.1.5, Thm 3.7, eq. (71), p. 77. -/
theorem zeroPartition_not_comesDown :
    ¬ (∀ time : ℝ, 0 < time → Finite (Quotient (zeroPartition time))) := by
  intro h
  exact not_finite_quotient_bot_partition (h 1 (by norm_num))

/--
Source: sauers2026_descent, “Descent/Coalescent/ComingDownCriterion.lean: comesDownFromInfinity”;
berestycki2009, sec. 3.1.5, Thm 3.7, eq. (71), p. 77. -/
theorem zero_measure_counterexample_to_real_criterion :
    comesDownFromInfinity (decreaseRate (lambdaRate (0 : Measure ℝ))) ∧
      ¬ (∀ time : ℝ, 0 < time → Finite (Quotient (zeroPartition time))) :=
  ⟨real_reciprocal_criterion_zero_measure, zeroPartition_not_comesDown⟩

/-- Source: berestycki2009, sec. 3.1.5, Thm 3.7, eq. (71), p. 77. -/
theorem extended_reciprocal_criterion_zero_measure :
    (∑' b : ℕ, (ENNReal.ofReal
      (decreaseRate (lambdaRate (0 : Measure ℝ)) (b + 2)))⁻¹) = ⊤ := by
  simp [decreaseRate_zero_measure]

/-- Source: berestycki2009, sec. 3.1.3, Thm 3.1, eq. (53), p. 66. -/
theorem lambdaPartitionQ_zero_measure (α : Type*) [Fintype α] [DecidableEq α] :
    lambdaPartitionQ (α := α) (0 : Measure ℝ) = 0 := by
  ext π σ
  simp [lambdaPartitionQ, lambdaPartitionRate, lambdaRate_zero_measure]

/-- Source: berestycki2009, sec. 3.1.3, Thm 3.1, eq. (53), p. 66. -/
theorem lambdaPartitionChain_zero_semigroup (α : Type*) [Fintype α] [DecidableEq α]
    (time : ℝ) : (lambdaPartitionChain α (0 : Measure ℝ)).semigroup time = 1 := by
  rw [Rhone.MarkovChain.RateChain.semigroup, lambdaPartitionChain_Q,
    lambdaPartitionQ_zero_measure]
  simp

/-- Source: berestycki2009, sec. 3.1.3, Thm 3.1, eq. (53), p. 66. -/
theorem zeroPartition_restrict (n : ℕ) (time : ℝ) :
    restrictInf n (zeroPartition time) = (⊥ : Setoid (Fin n)) := by
  apply Setoid.ext
  intro i j
  change (i : ℕ) = (j : ℕ) ↔ i = j
  exact Fin.val_injective.eq_iff

end Rhone.Coalescent
