/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.JumpProcesses.ExcursionRestart
public import Rhone.MarkovChain.RateChain

/-! # Finite jump bounds for monotone ancestral chains -/

@[expose] public section

namespace Rhone.MarkovChain

open MeasureTheory ProbabilityTheory Filter

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
theorem FinChain.ae_pathLaw_step_ne_zero {S : Type*} [Fintype S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] (C : FinChain S) (x : S) :
    ∀ᵐ w ∂C.pathLaw x, ∀ k, C.P (w k) (w (k + 1)) ≠ 0 := by
  classical
  have hcell (k : ℕ) (a b : S) :
      ∀ᵐ w ∂C.pathLaw x, C.P a b = 0 → ¬ (w k = a ∧ w (k + 1) = b) := by
    by_cases h : C.P a b = 0
    · simp only [h, true_implies]
      rw [ae_iff]
      let B : Set (ℕ → S) := {w | w k = a}
      have hB : MeasurableSet[Filtration.piLE (X := fun _ : ℕ => S) k] B :=
        DiscreteProcess.measurable_eval_piLE k (measurableSet_singleton a)
      apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
      simp only [not_not]
      change (C.toProcess.pathLaw x).real (B ∩ (fun w : ℕ → S => w (k + 1)) ⁻¹' {b}) = 0
      rw [C.toProcess.pathLaw_real_inter_eval_succ_of_state x k hB a (fun _ hw => hw)
        (measurableSet_singleton b)]
      change (C.toProcess.pathLaw x).real B * (C.kernel a).real {b} = 0
      rw [C.kernel_real_singleton, h, mul_zero]
    · simp only [h, false_implies, eventually_true]
  filter_upwards [ae_all_iff.mpr (fun k => ae_all_iff.mpr fun a =>
    ae_all_iff.mpr (hcell k a))] with w hw k h
  exact hw k (w k) (w (k + 1)) h ⟨rfl, rfl⟩

namespace RateChain

variable {S : Type*} [Fintype S] [DecidableEq S] (R : RateChain S)

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
theorem const_after_zero_rate {s : ℕ → S} (hs : ∀ i, R.jumpChain.P (s i) (s (i + 1)) ≠ 0)
    {n : ℕ} (hn : R.rate (s n) = 0) :
    ∀ m, n ≤ m → s m = s n := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    by_contra h
    have hne : s k ≠ s (k + 1) := by
      intro heq
      exact h (heq.symm.trans ih)
    exact hs k (by rw [(R.jumpChain_isAbsorbing (ih ▸ hn)).P_apply, ite_eq_right hne])

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
theorem exists_zero_rate_of_strict_jump_labels {A : Type*} [PartialOrder A]
    (label : S → A) (hQ : ∀ a b, a ≠ b → R.Q a b ≠ 0 → label a < label b)
    (s : ℕ → S) (hs : ∀ i, R.jumpChain.P (s i) (s (i + 1)) ≠ 0) :
    ∃ n < Fintype.card S, R.rate (s n) = 0 := by
  by_contra! h
  let f (i : Fin (Fintype.card S + 1)) := s i.val
  have hf : StrictMono (label ∘ f) := by
    refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
    change label (s i.val) < label (s (i.val + 1))
    have hn := h i.val i.isLt
    have hne : s i.val ≠ s (i.val + 1) := by
      intro hh
      apply hs i.val
      simp [← hh, jumpChain_P, jumpMatrix, hn]
    have hq : R.Q (s i.val) (s (i.val + 1)) ≠ 0 := by
      intro hz
      exact hs i.val (by rw [R.jumpChain_P_of_ne hn hne, hz, zero_div])
    exact hQ _ _ hne hq
  have hi : Function.Injective f := fun _ _ h => hf.injective (congrArg label h)
  have hcard := Fintype.card_le_of_injective f hi
  rw [Fintype.card_fin] at hcard
  omega

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
theorem exists_zero_rate_of_coarsening_jumps [PartialOrder S]
    (hQ : ∀ a b, a ≠ b → R.Q a b ≠ 0 → a ≤ b)
    (s : ℕ → S) (hs : ∀ i, R.jumpChain.P (s i) (s (i + 1)) ≠ 0) :
    ∃ n < Fintype.card S, R.rate (s n) = 0 :=
  R.exists_zero_rate_of_strict_jump_labels id (fun a b hn h => lt_of_le_of_ne (hQ a b hn h) hn) s hs

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
theorem ae_jumpChain_absorbed_by_card [PartialOrder S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] (hQ : ∀ a b, a ≠ b → R.Q a b ≠ 0 → a ≤ b) (x : S) :
    ∀ᵐ s ∂R.jumpChain.pathLaw x, ∃ n < Fintype.card S, R.rate (s n) = 0 ∧
      ∀ m, n ≤ m → s m = s n := by
  filter_upwards [R.jumpChain.ae_pathLaw_step_ne_zero x] with s hs
  obtain ⟨n, hn, hr⟩ := R.exists_zero_rate_of_coarsening_jumps hQ s hs
  exact ⟨n, hn, hr, R.const_after_zero_rate hs hr⟩

end RateChain

end Rhone.MarkovChain
