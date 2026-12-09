/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module
public import Rhone.Probability.Fisher.DataProcessing
public import Rhone.Probability.FiniteDivergence.DataProcessing
/-! # Exact Fisher information loss under finite deterministic observations -/

@[expose] public section
namespace Rhone.Probability.Fisher.DeterministicGap
open Rhone.Probability.FiniteDivergence
open scoped BigOperators
noncomputable def parameterScore {α : Type*} [Fintype α]
    (p : ℝ → FiniteLaw α) (θ : ℝ) (a : α) : ℝ :=
  deriv (fun s => (p s).mass a) θ / (p θ).mass a
noncomputable def observedScore {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (T : α → β) (p : ℝ → FiniteLaw α) (θ : ℝ) (b : β) : ℝ :=
  channelScore (p θ)
    (fun a => { mass := fun y => if T a = y then 1 else 0
                nonneg := fun y => by split <;> norm_num
                total := by simp })
    (parameterScore p θ) b
noncomputable def conditionalScoreLoss {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] (T : α → β) (p : ℝ → FiniteLaw α) (θ : ℝ) : ℝ :=
  ∑ a, (p θ).mass a * (parameterScore p θ a - observedScore T p θ (T a)) ^ 2

theorem hasDerivAt_log_push_mass
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (T : α → β) (p : ℝ → FiniteLaw α) (θ : ℝ)
    (hd : ∀ a, DifferentiableAt ℝ (fun s => (p s).mass a) θ)
    (y : β) (hy : 0 < (push T (p θ)).mass y) :
    HasDerivAt (fun s => Real.log ((push T (p s)).mass y))
      (observedScore T p θ y) θ := by
  classical
  have hout : HasDerivAt (fun s => (push T (p s)).mass y)
      (∑ a, if T a = y then deriv (fun s => (p s).mass a) θ else 0) θ := by
    apply HasDerivAt.fun_sum
    intro a _
    by_cases ha : T a = y
    · simpa only [ha, ite_true] using (hd a).hasDerivAt
    · simp only [ha, ite_false]
      exact hasDerivAt_const θ 0
  have hrow (a : α) : (p θ).mass a * parameterScore p θ a =
      deriv (fun s => (p s).mass a) θ := by
    by_cases ha : (p θ).mass a = 0
    · have hm : IsLocalMin (fun s => (p s).mass a) θ :=
        Filter.Eventually.of_forall fun s => by simpa [ha] using (p s).nonneg a
      simp [parameterScore, ha, hm.deriv_eq_zero]
    · dsimp [parameterScore]
      field_simp [ha]
  convert! hout.log hy.ne' using 1
  unfold observedScore channelScore mixture
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  change (∑ a, if T a = y then (p θ).mass a * parameterScore p θ a else 0) /
    (push T (p θ)).mass y = _
  simp_rw [hrow]

theorem fisherScore_eq_push_add_loss
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (T : α → β) (p : ℝ → FiniteLaw α) (θ : ℝ)
    (hd : ∀ a, DifferentiableAt ℝ (fun s => (p s).mass a) θ) :
    fisherScore (fun s a => (p s).mass a) θ =
      fisherScore (fun s y => (push T (p s)).mass y) θ + conditionalScoreLoss T p θ := by
  classical
  have ho (b : β) : observedScore T p θ b =
      (∑ a, if T a = b then (p θ).mass a * parameterScore p θ a else 0) /
        (push T (p θ)).mass b := by
    simp only [observedScore, channelScore, mixture, push, mul_ite, mul_one,
      mul_zero, ite_mul, zero_mul]
  have hm (b : β) : (∑ a, if T a = b then (p θ).mass a * parameterScore p θ a else 0) =
      (push T (p θ)).mass b * observedScore T p θ b := by
    rw [ho]
    by_cases hb : (push T (p θ)).mass b = 0
    · have hz (a : α) (ha : T a = b) : (p θ).mass a = 0 := by
        have hle : (if T a = b then (p θ).mass a else 0) ≤ (push T (p θ)).mass b := by
          change _ ≤ ∑ z, if T z = b then (p θ).mass z else 0
          exact Finset.single_le_sum (f := fun z => if T z = b then (p θ).mass z else 0)
            (fun a _ => by
              split
              · exact (p θ).nonneg a
              · exact le_rfl)
            (Finset.mem_univ a)
        exact le_antisymm (by simpa only [ha, ite_true, hb] using hle) ((p θ).nonneg a)
      rw [hb, zero_mul]
      exact Finset.sum_eq_zero fun a _ => by split <;> simp_all
    · field_simp [hb]
  have hg (f : α → ℝ) :
      (∑ b : β, ∑ a : α, if T a = b then f a else 0) = ∑ a, f a := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => by simp
  have hquad (b : β) :
      (∑ a, if T a = b then (p θ).mass a *
        (parameterScore p θ a - observedScore T p θ b) ^ 2 else 0) =
      (∑ a, if T a = b then (p θ).mass a * (parameterScore p θ a) ^ 2 else 0) -
        (push T (p θ)).mass b * (observedScore T p θ b) ^ 2 := by
    have he (a : α) :
        (if T a = b then (p θ).mass a *
          (parameterScore p θ a - observedScore T p θ b) ^ 2 else 0) =
        (if T a = b then (p θ).mass a * (parameterScore p θ a) ^ 2 else 0) -
          (2 * observedScore T p θ b) *
            (if T a = b then (p θ).mass a * parameterScore p θ a else 0) +
          (observedScore T p θ b) ^ 2 * (if T a = b then (p θ).mass a else 0) := by
      split <;> ring
    simp_rw [he]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hm]
    change _ - 2 * observedScore T p θ b *
      ((push T (p θ)).mass b * observedScore T p θ b) +
      observedScore T p θ b ^ 2 * (push T (p θ)).mass b = _
    ring
  have hL := congrArg (fun f : β → ℝ => ∑ b, f b) (funext hquad)
  simp only [Finset.sum_sub_distrib] at hL
  rw [hg] at hL
  have hres : (∑ b : β, ∑ a : α, if T a = b then
      (p θ).mass a * (parameterScore p θ a - observedScore T p θ b) ^ 2 else 0) =
      conditionalScoreLoss T p θ := by
    rw [Finset.sum_comm]
    unfold conditionalScoreLoss
    exact Finset.sum_congr rfl fun a _ => by simp
  rw [hres] at hL
  have hin : fisherScore (fun s a => (p s).mass a) θ =
      ∑ a, (p θ).mass a * (parameterScore p θ a) ^ 2 := by
    unfold fisherScore parameterScore
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : (p θ).mass a = 0
    · simp [ha]
    · field_simp [ha]
  have hout : fisherScore (fun s b => (push T (p s)).mass b) θ =
      ∑ b, (push T (p θ)).mass b * (observedScore T p θ b) ^ 2 := by
    unfold fisherScore
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : (push T (p θ)).mass b = 0
    · simp [hb]
    have hp : 0 < (push T (p θ)).mass b :=
      lt_of_le_of_ne ((push T (p θ)).nonneg b) (Ne.symm hb)
    have hdout : HasDerivAt (fun s => (push T (p s)).mass b)
        (∑ a, if T a = b then deriv (fun s => (p s).mass a) θ else 0) θ := by
      apply HasDerivAt.fun_sum
      intro a _
      by_cases ha : T a = b
      · simpa only [ha, ite_true] using (hd a).hasDerivAt
      · simp only [ha, ite_false]
        exact hasDerivAt_const θ 0
    have hscore : observedScore T p θ b =
        deriv (fun s => (push T (p s)).mass b) θ / (push T (p θ)).mass b := by
      rw [← (hasDerivAt_log_push_mass T p θ hd b hp).deriv,
        (hdout.log hb).deriv, hdout.deriv]
    rw [hscore]
    field_simp [hb]
  rw [hin, hout]
  linarith

theorem fisherScore_push_eq_iff
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (T : α → β) (p : ℝ → FiniteLaw α) (θ : ℝ)
    (hd : ∀ a, DifferentiableAt ℝ (fun s => (p s).mass a) θ) :
    (fisherScore (fun s y => (push T (p s)).mass y) θ =
      fisherScore (fun s a => (p s).mass a) θ) ↔
      ∀ a a', 0 < (p θ).mass a → 0 < (p θ).mass a' → T a = T a' →
        parameterScore p θ a = parameterScore p θ a' := by
  classical
  have hgap := fisherScore_eq_push_add_loss T p θ hd
  constructor
  · intro heq
    have hzero : conditionalScoreLoss T p θ = 0 := by linarith
    have haScore (a : α) (ha : 0 < (p θ).mass a) :
        parameterScore p θ a = observedScore T p θ (T a) := by
      have hle : (p θ).mass a * (parameterScore p θ a - observedScore T p θ (T a)) ^ 2 ≤
          conditionalScoreLoss T p θ :=
        Finset.single_le_sum
          (f := fun b => (p θ).mass b *
            (parameterScore p θ b - observedScore T p θ (T b)) ^ 2)
          (fun b _ => mul_nonneg ((p θ).nonneg b) (sq_nonneg _)) (Finset.mem_univ a)
      rw [hzero] at hle
      have hz := le_antisymm hle (mul_nonneg ((p θ).nonneg a) (sq_nonneg _))
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left ha.ne'))
    intro a a' ha ha' hT
    rw [haScore a ha, haScore a' ha', hT]
  · intro hc
    have ho (b : β) : observedScore T p θ b =
        (∑ a, if T a = b then (p θ).mass a * parameterScore p θ a else 0) /
          (push T (p θ)).mass b := by
      simp only [observedScore, channelScore, mixture, push, mul_ite, mul_one,
        mul_zero, ite_mul, zero_mul]
    have haScore (a : α) (ha : 0 < (p θ).mass a) :
        observedScore T p θ (T a) = parameterScore p θ a := by
      have hle : (p θ).mass a ≤ (push T (p θ)).mass (T a) := by
        change _ ≤ ∑ z, if T z = T a then (p θ).mass z else 0
        simpa only [ite_true] using
          (Finset.single_le_sum (f := fun z => if T z = T a then (p θ).mass z else 0)
            (fun z _ => by
              split
              · exact (p θ).nonneg z
              · exact le_rfl) (Finset.mem_univ a))
      have hp := ha.trans_le hle
      rw [ho]
      have hn : (∑ b, if T b = T a then (p θ).mass b * parameterScore p θ b else 0) =
          (push T (p θ)).mass (T a) * parameterScore p θ a := by
        change _ = (∑ b, if T b = T a then (p θ).mass b else 0) * parameterScore p θ a
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hT : T b = T a
        · by_cases hb : (p θ).mass b = 0
          · simp [hT, hb]
          · have hbp : 0 < (p θ).mass b := lt_of_le_of_ne ((p θ).nonneg b) (Ne.symm hb)
            simp only [hT, ite_true, hc b a hbp ha hT]
        · simp [hT]
      rw [hn, mul_div_cancel_left₀ _ hp.ne']
    have hzero : conditionalScoreLoss T p θ = 0 := by
      unfold conditionalScoreLoss
      refine Finset.sum_eq_zero fun a _ => ?_
      by_cases ha : (p θ).mass a = 0
      · simp [ha]
      · rw [haScore a (lt_of_le_of_ne ((p θ).nonneg a) (Ne.symm ha))]
        simp
    linarith

theorem fisherScore_push_lt_of_same_fiber
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (T : α → β) (p : ℝ → FiniteLaw α) (θ : ℝ)
    (hd : ∀ a, DifferentiableAt ℝ (fun s => (p s).mass a) θ) (a a' : α)
    (ha : 0 < (p θ).mass a) (ha' : 0 < (p θ).mass a')
    (hT : T a = T a') (hscore : parameterScore p θ a ≠ parameterScore p θ a') :
    fisherScore (fun s y => (push T (p s)).mass y) θ <
      fisherScore (fun s a => (p s).mass a) θ := by
  have hgap := fisherScore_eq_push_add_loss T p θ hd
  have hn : 0 ≤ conditionalScoreLoss T p θ :=
    Finset.sum_nonneg fun b _ => mul_nonneg ((p θ).nonneg b) (sq_nonneg _)
  have hle : fisherScore (fun s y => (push T (p s)).mass y) θ ≤
      fisherScore (fun s a => (p s).mass a) θ := by linarith
  by_contra hnot
  have heq := le_antisymm hle (le_of_not_gt hnot)
  exact hscore ((fisherScore_push_eq_iff T p θ hd).mp heq a a' ha ha' hT)

end Rhone.Probability.Fisher.DeterministicGap
