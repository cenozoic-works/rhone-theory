/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.TwoLocus.MoranRecombiningCoupling

/-! # A finite shared-update trace for neutral Moran mutation and recombination -/

@[expose] public section

namespace Rhone.Diffusion

open Finset MarkovChain

variable {N KA KB : ℕ}

private theorem moranRecombining_agreesA (x : MoranPopulation N KA KB)
    (e : MoranRecombiningLabel N KA KB) (j : Fin N) :
    (moranRecombiningUpdate x e j).1 =
      (moranSharedUpdate x (moranRecombiningProjectA e).1 (moranRecombiningProjectA e).2.1
        (moranRecombiningProjectA e).2.2 j).1 := by
  rcases e with ⟨k, l, m⟩ | ⟨k, l, r⟩
  · rfl
  · by_cases h : j = k
    · subst j
      simp [moranRecombiningUpdate, moranRecombiningProjectA, moranSharedUpdate, moranMutate]
    · simp [moranRecombiningUpdate, moranRecombiningProjectA, moranSharedUpdate, h]

private theorem moranRecombining_agreesB (x : MoranPopulation N KA KB)
    (e : MoranRecombiningLabel N KA KB) (j : Fin N) :
    (moranRecombiningUpdate x e j).2 =
      (moranSharedUpdate x (moranRecombiningProjectB e).1 (moranRecombiningProjectB e).2.1
        (moranRecombiningProjectB e).2.2 j).2 := by
  rcases e with ⟨k, l, m⟩ | ⟨k, l, r⟩
  · rfl
  · by_cases h : j = k
    · subst j
      simp [moranRecombiningUpdate, moranRecombiningProjectB, moranSharedUpdate, moranMutate]
    · simp [moranRecombiningUpdate, moranRecombiningProjectB, moranSharedUpdate, h]

def moranRecombiningTracePrepend (a : MoranAncestryTrace N KA KB)
    (e : MoranRecombiningLabel N KA KB) : MoranAncestryTrace N KA KB where
  output := fun x => a.output (moranRecombiningUpdate x e)
  activeA := (moranTracePrepend a (moranRecombiningProjectA e)).activeA
  activeB := (moranTracePrepend a (moranRecombiningProjectB e)).activeB
  isDetermined := by
    intro x y ha hb
    apply a.isDetermined
    · intro j hj
      rw [moranRecombining_agreesA, moranRecombining_agreesA]
      exact (moranSharedUpdate_agrees_on ha (sB := ∅) (by
        simp [moranPredecessors])).1 j hj
    · intro j hj
      rw [moranRecombining_agreesB, moranRecombining_agreesB]
      exact (moranSharedUpdate_agrees_on (sA := ∅) (by
        simp [moranPredecessors]) hb).2 j hj

variable (hN : 0 < N) {θA θB ρ : ℝ} (hθA : 0 ≤ θA) (hθB : 0 ≤ θB) (hρ : 0 ≤ ρ)
variable (hθN : θA + θB + ρ ≤ N)
variable {πA : Fin KA → ℝ} {πB : Fin KB → ℝ} (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
variable (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1)

noncomputable def moranRecombiningTraceChain : FinChain (MoranAncestryTrace N KA KB) :=
  FinChain.ofWeightedUpdate (moranRecombiningWeight N θA θB ρ πA πB)
    (moranRecombiningWeight_nonneg hN hθA hθB hρ hθN hπA0 hπB0)
    (sum_moranRecombiningWeight hN θA θB ρ hπA hπB) moranRecombiningTracePrepend

theorem moranRecombiningTraceChain_expectN_activeA (m : ℕ) (f : Finset (Fin N) → ℝ)
    (a : MoranAncestryTrace N KA KB) :
    (moranRecombiningTraceChain hN hθA hθB hρ hθN hπA0 hπB0 hπA hπB).expectN m
      (fun b => f b.activeA) a =
    (moranDependencyChain hN hθA hθB ((le_add_of_nonneg_right hρ).trans hθN) hπA0 hπB0 hπA hπB
      (fun mark => (moranMutationA mark).isSome)).expectN m f a.activeA := by
  apply congrFun (FinChain.expectN_comp_of_expect_comp _ _ MoranAncestryTrace.activeA ?_ m f) a
  intro F
  funext b
  simp only [Function.comp_apply]
  rw [moranRecombiningTraceChain, moranDependencyChain, FinChain.expect_ofWeightedUpdate,
    FinChain.expect_ofWeightedUpdate]
  exact sum_moranRecombiningWeight_projectA hN θA θB ρ πA πB
    (fun e => F (moranPredecessors b.activeA e.1 e.2.1 (moranMutationA e.2.2).isSome))

theorem moranRecombiningTraceChain_expectN_activeB (m : ℕ) (f : Finset (Fin N) → ℝ)
    (a : MoranAncestryTrace N KA KB) :
    (moranRecombiningTraceChain hN hθA hθB hρ hθN hπA0 hπB0 hπA hπB).expectN m
      (fun b => f b.activeB) a =
    (moranDependencyChain hN hθA hθB ((le_add_of_nonneg_right hρ).trans hθN) hπA0 hπB0 hπA hπB
      (fun mark => (moranMutationB mark).isSome)).expectN m f a.activeB := by
  apply congrFun (FinChain.expectN_comp_of_expect_comp _ _ MoranAncestryTrace.activeB ?_ m f) a
  intro F
  funext b
  simp only [Function.comp_apply]
  rw [moranRecombiningTraceChain, moranDependencyChain, FinChain.expect_ofWeightedUpdate,
    FinChain.expect_ofWeightedUpdate]
  exact sum_moranRecombiningWeight_projectB hN θA θB ρ πA πB
    (fun e => F (moranPredecessors b.activeB e.1 e.2.1 (moranMutationB e.2.2).isSome))

theorem moranRecombiningTraceChain_expectN_output {i₀ : Fin KA} (n : ℕ)
    (m : ℕ) (f : MoranPopulation (n + moranOffset θA θB ρ 0) KA KB → ℝ)
    (x : MoranPopulation (n + moranOffset θA θB ρ 0) KA KB) :
    let N := n + moranOffset θA θB ρ 0
    let hN0 : 0 < N := moranOffset_pos θA θB ρ 0 n
    let hNθ : θA + θB + ρ ≤ (N : ℝ) := by
      change θA + θB + ρ ≤ ((n + moranOffset θA θB ρ 0 : ℕ) : ℝ)
      simpa only [add_zero, abs_zero] using le_moranOffset θA θB ρ 0 n
    (moranRecombiningTraceChain hN0 hθA hθB hρ hNθ hπA0 hπB0 hπA hπB).expectN m
      (fun a => f (a.output x)) moranTraceInitial =
    (moranChain hθA hθB hρ hπA0 hπB0 hπA hπB i₀ 0 n).expectN m f x := by
  intro N hN0 hNθ
  let T := moranRecombiningTraceChain hN0 hθA hθB hρ hNθ hπA0 hπB0 hπA hπB
  let C := moranChain hθA hθB hρ hπA0 hπB0 hπA hπB i₀ 0 n
  change T.expectN m (fun a => f (a.output x)) moranTraceInitial = C.expectN m f x
  induction m generalizing x with
  | zero => simp [FinChain.expectN_zero, moranTraceInitial]
  | succ m ih =>
      have h (a : MoranAncestryTrace N KA KB) :
          T.expect (fun b => f (b.output x)) a =
            ∑ e, moranRecombiningWeight N θA θB ρ πA πB e *
              f (a.output (moranRecombiningUpdate x e)) :=
        FinChain.expect_ofWeightedUpdate _ _ _ _ _ _
      have h' (g : MoranPopulation N KA KB → ℝ) : C.expect g x =
          ∑ e : MoranRecombiningLabel N KA KB, moranRecombiningWeight N θA θB ρ πA πB e *
            g (moranRecombiningUpdate x e) :=
        moranChain_expect_recombiningUpdate hθA hθB hρ hπA0 hπB0 hπA hπB i₀ n g x
      rw [T.expectN_succ', show T.expect (fun a => f (a.output x)) = _ from funext h,
        T.expectN_sum_mul]
      calc
        _ = ∑ e : MoranRecombiningLabel N KA KB, moranRecombiningWeight N θA θB ρ πA πB e *
            C.expectN m f (moranRecombiningUpdate x e) := by
          apply Finset.sum_congr rfl
          intro e _
          exact congrArg (_ * ·) (ih (moranRecombiningUpdate x e))
        _ = _ := by rw [C.expectN_succ, h']

end Rhone.Diffusion
