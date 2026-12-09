/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Probability.Fisher.ChainRule
public import Rhone.Probability.Fisher.DeterministicGap
public import Rhone.Probability.FiniteDivergence.Chain

/-! # Exact Fisher information loss under a finite fixed observation kernel -/

@[expose] public section

namespace Rhone.Probability.Fisher

open Rhone.Probability.FiniteDivergence
open scoped BigOperators
open DeterministicGap (parameterScore)

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Source: pollard2012_insufficiency_arxiv. -/
noncomputable def kernelScoreLoss
    (p : FiniteLaw α) (K : α → FiniteLaw β) (score : α → ℝ) : ℝ :=
  ∑ z : α × β, (jointLaw p K).mass z * (score z.1 - channelScore p K score z.2) ^ 2

theorem kernelScoreLoss_nonneg (p : FiniteLaw α) (K : α → FiniteLaw β)
    (score : α → ℝ) : 0 ≤ kernelScoreLoss p K score :=
  Finset.sum_nonneg fun z _ => mul_nonneg ((jointLaw p K).nonneg z) (sq_nonneg _)

private theorem parameterScore_jointLaw_of_kernel_ne_zero
    (p : ℝ → FiniteLaw α) (K : α → FiniteLaw β) (θ : ℝ)
    (hd : ∀ a, DifferentiableAt ℝ (fun t => (p t).mass a) θ)
    (a : α) (b : β) (hk : (K a).mass b ≠ 0) :
    parameterScore (fun t => jointLaw (p t) K) θ (a, b) = parameterScore p θ a := by
  change deriv (fun t => (p t).mass a * (K a).mass b) θ /
    ((p θ).mass a * (K a).mass b) = _
  rw [((hd a).hasDerivAt.mul_const _).deriv, mul_div_mul_right _ _ hk]
  rfl

private theorem fisherScore_jointLaw_fixed (p : ℝ → FiniteLaw α)
    (K : α → FiniteLaw β) (θ : ℝ)
    (hd : ∀ a, DifferentiableAt ℝ (fun t => (p t).mass a) θ) :
    fisherScore (fun t z => (jointLaw (p t) K).mass z) θ =
      fisherScore (fun t a => (p t).mass a) θ := by
  simpa [fisherScore] using
    (fisherScore_jointLaw p (fun _ => K) θ hd (fun _ _ => differentiableAt_const _))

variable [DecidableEq β]

private theorem push_snd_jointLaw_eq_pushK (p : FiniteLaw α) (K : α → FiniteLaw β) :
    push Prod.snd (jointLaw p K) = pushK p K := by
  apply finiteLaw_ext
  intro b
  rw [pushK_mass]
  change (∑ z : α × β, if z.2 = b then p.mass z.1 * (K z.1).mass z.2 else 0) = _
  rw [Fintype.sum_prod_type]
  simp

private theorem observedScore_jointLaw_eq_channelScore
    (p : ℝ → FiniteLaw α) (K : α → FiniteLaw β) (θ : ℝ)
    (hd : ∀ a, DifferentiableAt ℝ (fun t => (p t).mass a) θ) (b : β) :
    DeterministicGap.observedScore Prod.snd (fun t => jointLaw (p t) K) θ b =
      channelScore (p θ) K (parameterScore p θ) b := by
  unfold DeterministicGap.observedScore channelScore
  simp only [mixture, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  change (∑ a, (p θ).mass a * (K a).mass b *
    parameterScore (fun t => jointLaw (p t) K) θ (a, b)) / _ = _
  congr 1
  exact Finset.sum_congr rfl fun a _ => by
    by_cases hk : (K a).mass b = 0
    · simp [hk]
    · rw [parameterScore_jointLaw_of_kernel_ne_zero p K θ hd a b hk]

/-- Source: pollard2012_insufficiency_arxiv, Thm 7. -/
theorem hasDerivAt_log_pushK_mass (p : ℝ → FiniteLaw α)
    (K : α → FiniteLaw β) (θ : ℝ)
    (hd : ∀ a, DifferentiableAt ℝ (fun t => (p t).mass a) θ)
    (b : β) (hb : 0 < (pushK (p θ) K).mass b) :
    HasDerivAt (fun t => Real.log ((pushK (p t) K).mass b))
      (channelScore (p θ) K (parameterScore p θ) b) θ := by
  have hq (z : α × β) :
      DifferentiableAt ℝ (fun t => (jointLaw (p t) K).mass z) θ :=
    (hd z.1).mul_const ((K z.1).mass z.2)
  have h := DeterministicGap.hasDerivAt_log_push_mass Prod.snd
    (fun t => jointLaw (p t) K) θ hq b (by simpa only [push_snd_jointLaw_eq_pushK] using hb)
  simpa only [push_snd_jointLaw_eq_pushK, observedScore_jointLaw_eq_channelScore p K θ hd]
    using h

/-- Source: pollard2012_insufficiency_arxiv. -/
theorem fisherScore_eq_pushK_add_loss (p : ℝ → FiniteLaw α)
    (K : α → FiniteLaw β) (θ : ℝ)
    (hd : ∀ a, DifferentiableAt ℝ (fun t => (p t).mass a) θ) :
    fisherScore (fun t a => (p t).mass a) θ =
      fisherScore (fun t b => (pushK (p t) K).mass b) θ +
        kernelScoreLoss (p θ) K (parameterScore p θ) := by
  let q : ℝ → FiniteLaw (α × β) := fun t => jointLaw (p t) K
  have hq : ∀ z, DifferentiableAt ℝ (fun t => (q t).mass z) θ := fun z =>
    (hd z.1).mul_const ((K z.1).mass z.2)
  have hj : fisherScore (fun t z => (q t).mass z) θ =
      fisherScore (fun t a => (p t).mass a) θ :=
    fisherScore_jointLaw_fixed p K θ hd
  have hl : DeterministicGap.conditionalScoreLoss Prod.snd q θ =
      kernelScoreLoss (p θ) K (parameterScore p θ) := by
    unfold DeterministicGap.conditionalScoreLoss kernelScoreLoss
    refine Finset.sum_congr rfl fun z _ => ?_
    obtain ⟨a, b⟩ := z
    rw [observedScore_jointLaw_eq_channelScore p K θ hd b]
    by_cases hk : (K a).mass b = 0
    · simp [q, jointLaw, hk]
    · rw [parameterScore_jointLaw_of_kernel_ne_zero p K θ hd a b hk]
  rw [← hj]
  have hgap := DeterministicGap.fisherScore_eq_push_add_loss Prod.snd q θ hq
  rw [hl] at hgap
  simpa only [q, push_snd_jointLaw_eq_pushK] using hgap

/-- Source: pollard2012_insufficiency_arxiv, Thm 7. -/
theorem fisherScore_pushK_eq_iff (p : ℝ → FiniteLaw α)
    (K : α → FiniteLaw β) (θ : ℝ)
    (hd : ∀ a, DifferentiableAt ℝ (fun t => (p t).mass a) θ) :
    (fisherScore (fun t b => (pushK (p t) K).mass b) θ =
      fisherScore (fun t a => (p t).mass a) θ) ↔
      ∀ a a' b, 0 < (jointLaw (p θ) K).mass (a, b) →
        0 < (jointLaw (p θ) K).mass (a', b) →
        parameterScore p θ a = parameterScore p θ a' := by
  let q : ℝ → FiniteLaw (α × β) := fun t => jointLaw (p t) K
  have hq : ∀ z, DifferentiableAt ℝ (fun t => (q t).mass z) θ := fun z =>
    (hd z.1).mul_const ((K z.1).mass z.2)
  have hj : fisherScore (fun t z => (q t).mass z) θ =
      fisherScore (fun t a => (p t).mass a) θ :=
    fisherScore_jointLaw_fixed p K θ hd
  have hproj := DeterministicGap.fisherScore_push_eq_iff Prod.snd q θ hq
  have hk (a : α) (b : β) (hp : 0 < (q θ).mass (a, b)) :
      (K a).mass b ≠ 0 := by
    intro h
    change 0 < (p θ).mass a * (K a).mass b at hp
    simp [h] at hp
  have hout : (fun t b => (pushK (p t) K).mass b) =
      (fun t b => (push Prod.snd (q t)).mass b) := by
    funext t b
    simp only [q, push_snd_jointLaw_eq_pushK]
  rw [hout, ← hj, hproj]
  constructor
  · intro he a a' b ha ha'
    have hs := he (a, b) (a', b) ha ha' rfl
    rw [parameterScore_jointLaw_of_kernel_ne_zero p K θ hd a b (hk a b ha),
      parameterScore_jointLaw_of_kernel_ne_zero p K θ hd a' b (hk a' b ha')] at hs
    exact hs
  · rintro he ⟨a, b⟩ ⟨a', b'⟩ ha ha' hb
    change b = b' at hb
    subst b'
    rw [parameterScore_jointLaw_of_kernel_ne_zero p K θ hd a b (hk a b ha),
      parameterScore_jointLaw_of_kernel_ne_zero p K θ hd a' b (hk a' b ha')]
    exact he a a' b ha ha'

/-- Source: zamir1998_fisher_dpi, Section I eq. (6). -/
theorem fisherScore_pushK_le (p : ℝ → FiniteLaw α) (K : α → FiniteLaw β) (θ : ℝ)
    (hd : ∀ a, DifferentiableAt ℝ (fun t => (p t).mass a) θ) :
    fisherScore (fun t b => (pushK (p t) K).mass b) θ ≤
      fisherScore (fun t a => (p t).mass a) θ := by
  rw [fisherScore_eq_pushK_add_loss p K θ hd]
  exact le_add_of_nonneg_right (kernelScoreLoss_nonneg _ _ _)

end Rhone.Probability.Fisher
