/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Probability.FiniteDivergence.Basic
public import Rhone.Probability.FiniteDivergence.DataProcessing

/-! # KL chain rule and contraction under finite stochastic kernels -/

@[expose] public section

namespace Rhone.Probability.FiniteDivergence

open Finset

theorem kl_chain_prod {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (Q P : FiniteLaw (α × β)) (hac : AbsCont Q P) :
    kl Q P = kl (push Prod.fst Q) (push Prod.fst P) + fiberCondKL Prod.fst Q P :=
  kl_eq_push_add_fiberCondKL Prod.fst Q P hac

noncomputable def joinK {X Z : Type*} [Fintype X] [Fintype Z]
    (p : FiniteLaw X) (K : X → FiniteLaw Z) : FiniteLaw (Z × X) where
  mass := fun zx => p.mass zx.2 * (K zx.2).mass zx.1
  nonneg := fun zx => mul_nonneg (p.nonneg zx.2) ((K zx.2).nonneg zx.1)
  total := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have h : ∀ x, (∑ z, p.mass x * (K x).mass z) = p.mass x := by
      intro x
      rw [← Finset.mul_sum, (K x).total, mul_one]
    simp_rw [h]
    exact p.total

theorem joinK_marginal_snd {X Z : Type*} [Fintype X] [Fintype Z] [DecidableEq X]
    (p : FiniteLaw X) (K : X → FiniteLaw Z) :
    push Prod.snd (joinK p K) = p := by
  apply finiteLaw_ext
  intro x
  change (∑ zx : Z × X, if zx.2 = x then (joinK p K).mass zx else 0) = p.mass x
  rw [Fintype.sum_prod_type]
  have hinner : ∀ z : Z, (∑ x' : X, if (z, x').2 = x then (joinK p K).mass (z, x') else 0)
      = p.mass x * (K x).mass z := by
    intro z
    have heq : (∑ x' : X, if (z, x').2 = x then (joinK p K).mass (z, x') else 0)
        = ∑ x' : X, if x' = x then p.mass x' * (K x').mass z else 0 :=
      Finset.sum_congr rfl (fun x' _ => rfl)
    rw [heq, Finset.sum_ite_eq' Finset.univ x (fun x' => p.mass x' * (K x').mass z)]
    simp
  simp_rw [hinner]
  rw [← Finset.mul_sum, (K x).total, mul_one]

theorem kl_joinK_chain_swap {X Z : Type*} [Fintype X] [Fintype Z] [DecidableEq X] [DecidableEq Z]
    (Q : FiniteLaw (Z × X)) (p : FiniteLaw X) (K : X → FiniteLaw Z)
    (hac : AbsCont Q (joinK p K)) :
    kl (push Prod.snd Q) p
      = kl (push Prod.fst Q) (push Prod.fst (joinK p K))
        + fiberCondKL Prod.fst Q (joinK p K)
        - fiberCondKL Prod.snd Q (joinK p K) := by
  have h1 := kl_eq_push_add_fiberCondKL Prod.fst Q (joinK p K) hac
  have h2 := kl_eq_push_add_fiberCondKL Prod.snd Q (joinK p K) hac
  rw [joinK_marginal_snd] at h2
  linarith [h1, h2]

section Kernel

variable {X Z : Type*} [Fintype X] [Fintype Z]

theorem kl_joinK (q p : FiniteLaw X) (K : X → FiniteLaw Z) :
    kl (joinK q K) (joinK p K) = kl q p := by
  unfold kl
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  have h : ∀ z, (joinK q K).mass (z, x) *
      Real.log ((joinK q K).mass (z, x) / (joinK p K).mass (z, x)) =
        (K x).mass z * (q.mass x * Real.log (q.mass x / p.mass x)) := by
    intro z
    change q.mass x * (K x).mass z *
        Real.log (q.mass x * (K x).mass z / (p.mass x * (K x).mass z)) = _
    by_cases hk : (K x).mass z = 0
    · simp [hk]
    · rw [mul_div_mul_right _ _ hk]
      ring
  simp_rw [h]
  rw [← Finset.sum_mul, (K x).total, one_mul]

theorem absCont_joinK {q p : FiniteLaw X} (hac : AbsCont q p) (K : X → FiniteLaw Z) :
    AbsCont (joinK q K) (joinK p K) := by
  intro zx h
  change p.mass zx.2 * (K zx.2).mass zx.1 = 0 at h
  change q.mass zx.2 * (K zx.2).mass zx.1 = 0
  rcases mul_eq_zero.mp h with h | h
  · rw [hac _ h, zero_mul]
  · rw [h, mul_zero]

variable [DecidableEq Z]

noncomputable def pushK (p : FiniteLaw X) (K : X → FiniteLaw Z) : FiniteLaw Z :=
  push Prod.fst (joinK p K)

theorem pushK_mass (p : FiniteLaw X) (K : X → FiniteLaw Z) (z : Z) :
    (pushK p K).mass z = ∑ x, p.mass x * (K x).mass z := by
  change (∑ zx : Z × X, if zx.1 = z then p.mass zx.2 * (K zx.2).mass zx.1 else 0) = _
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro x _
  simp

theorem absCont_pushK {q p : FiniteLaw X} (hac : AbsCont q p) (K : X → FiniteLaw Z) :
    AbsCont (pushK q K) (pushK p K) :=
  push_absCont (absCont_joinK hac K)

theorem kl_pushK_le (q p : FiniteLaw X) (K : X → FiniteLaw Z) (hac : AbsCont q p) :
    kl (pushK q K) (pushK p K) ≤ kl q p := by
  rw [← kl_joinK q p K]
  exact kl_push_le Prod.fst (joinK q K) (joinK p K) (absCont_joinK hac K)

end Kernel

section Invariant

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem kl_pushK_le_of_invariant (q π : FiniteLaw X) (K : X → FiniteLaw X)
    (hac : AbsCont q π) (hπ : pushK π K = π) :
    kl (pushK q K) π ≤ kl q π := by
  simpa only [hπ] using kl_pushK_le q π K hac

theorem antitone_kl_iterate_pushK_of_invariant (q π : FiniteLaw X) (K : X → FiniteLaw X)
    (hac : AbsCont q π) (hπ : pushK π K = π) :
    Antitone (fun n : ℕ => kl (((fun μ => pushK μ K)^[n]) q) π) := by
  have hAC (n : ℕ) : AbsCont (((fun μ => pushK μ K)^[n]) q) π := by
    induction n with
    | zero => exact hac
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      simpa only [hπ] using absCont_pushK ih K
  apply antitone_nat_of_succ_le
  intro n
  rw [Function.iterate_succ_apply']
  exact kl_pushK_le_of_invariant _ π K (hAC n) hπ

end Invariant

end Rhone.Probability.FiniteDivergence
