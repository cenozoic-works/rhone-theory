/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.TwoLocus.MoranAncestryPotential

/-! # A finite shared-update trace for neutral two-locus Moran mutation -/

@[expose] public section

namespace Rhone.Diffusion

open Finset MarkovChain

abbrev MoranPopulation (N KA KB : ℕ) := Fin N → Fin KA × Fin KB

structure MoranAncestryTrace (N KA KB : ℕ) where
  output : MoranPopulation N KA KB → MoranPopulation N KA KB
  activeA : Finset (Fin N)
  activeB : Finset (Fin N)
  isDetermined : ∀ (x y : MoranPopulation N KA KB),
    (∀ j ∈ activeA, (x j).1 = (y j).1) → (∀ j ∈ activeB, (x j).2 = (y j).2) → output x = output y

variable {N KA KB : ℕ}

noncomputable instance : Fintype (MoranAncestryTrace N KA KB) := by
  letI : Finite (MoranAncestryTrace N KA KB) := Finite.of_injective
    (fun a => (a.output, a.activeA, a.activeB)) (by
      intro a b h
      obtain ⟨fa, sa, ta, ha⟩ := a
      obtain ⟨fb, sb, tb, hb⟩ := b
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rfl)
  exact Fintype.ofFinite _

noncomputable instance : DecidableEq (MoranAncestryTrace N KA KB) := Classical.decEq _

def moranTraceInitial : MoranAncestryTrace N KA KB where
  output := id
  activeA := Finset.univ
  activeB := Finset.univ
  isDetermined := by
    intro x y ha hb
    funext j
    exact Prod.ext (ha j (mem_univ j)) (hb j (mem_univ j))

def moranTracePrepend (a : MoranAncestryTrace N KA KB) (e : MoranUpdateLabel N KA KB) :
    MoranAncestryTrace N KA KB where
  output := fun x => a.output (moranSharedUpdate x e.1 e.2.1 e.2.2)
  activeA := moranPredecessors a.activeA e.1 e.2.1 (moranMutationA e.2.2).isSome
  activeB := moranPredecessors a.activeB e.1 e.2.1 (moranMutationB e.2.2).isSome
  isDetermined := by
    intro x y ha hb
    have ⟨hA, hB⟩ := moranSharedUpdate_agrees_on ha hb
    exact a.isDetermined _ _ hA hB

theorem moranTrace_output_eq_of_empty {a : MoranAncestryTrace N KA KB}
    (ha : a.activeA = ∅) (hb : a.activeB = ∅) (x y : MoranPopulation N KA KB) :
    a.output x = a.output y := by
  apply a.isDetermined
  · rw [ha]
    simp
  · rw [hb]
    simp

variable (hN : 0 < N) {θA θB : ℝ} (hθA : 0 ≤ θA) (hθB : 0 ≤ θB) (hθN : θA + θB ≤ N)
variable {πA : Fin KA → ℝ} {πB : Fin KB → ℝ} (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
variable (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1)

noncomputable def moranTraceChain : FinChain (MoranAncestryTrace N KA KB) :=
  FinChain.ofWeightedUpdate (moranUpdateLabelWeight N θA θB πA πB)
    (moranUpdateLabelWeight_nonneg hN hθA hθB hθN hπA0 hπB0)
    (sum_moranUpdateLabelWeight hN θA θB hπA hπB) moranTracePrepend

theorem moranTraceChain_expectN_activeA (m : ℕ) (f : Finset (Fin N) → ℝ)
    (a : MoranAncestryTrace N KA KB) :
    (moranTraceChain hN hθA hθB hθN hπA0 hπB0 hπA hπB).expectN m
      (fun b => f b.activeA) a =
    (moranDependencyChain hN hθA hθB hθN hπA0 hπB0 hπA hπB
      (fun mark => (moranMutationA mark).isSome)).expectN m f a.activeA := by
  apply congrFun (FinChain.expectN_comp_of_expect_comp _ _ MoranAncestryTrace.activeA ?_ m f) a
  intro F
  funext b
  simp only [Function.comp_apply]
  rw [moranTraceChain, moranDependencyChain, FinChain.expect_ofWeightedUpdate,
    FinChain.expect_ofWeightedUpdate]
  rfl

theorem moranTraceChain_expectN_activeB (m : ℕ) (f : Finset (Fin N) → ℝ)
    (a : MoranAncestryTrace N KA KB) :
    (moranTraceChain hN hθA hθB hθN hπA0 hπB0 hπA hπB).expectN m
      (fun b => f b.activeB) a =
    (moranDependencyChain hN hθA hθB hθN hπA0 hπB0 hπA hπB
      (fun mark => (moranMutationB mark).isSome)).expectN m f a.activeB := by
  apply congrFun (FinChain.expectN_comp_of_expect_comp _ _ MoranAncestryTrace.activeB ?_ m f) a
  intro F
  funext b
  simp only [Function.comp_apply]
  rw [moranTraceChain, moranDependencyChain, FinChain.expect_ofWeightedUpdate,
    FinChain.expect_ofWeightedUpdate]
  rfl

theorem moranTraceChain_expectN_output {i₀ : Fin KA} (n : ℕ)
    (m : ℕ) (f : MoranPopulation (n + moranOffset θA θB 0 0) KA KB → ℝ)
    (x : MoranPopulation (n + moranOffset θA θB 0 0) KA KB) :
    let N := n + moranOffset θA θB 0 0
    let hN0 : 0 < N := moranOffset_pos θA θB 0 0 n
    let hNθ : θA + θB ≤ (N : ℝ) := by
      change θA + θB ≤ ((n + moranOffset θA θB 0 0 : ℕ) : ℝ)
      simpa only [add_zero, abs_zero] using le_moranOffset θA θB 0 0 n
    (moranTraceChain hN0 hθA hθB hNθ hπA0 hπB0 hπA hπB).expectN m
      (fun a => f (a.output x)) moranTraceInitial =
    (moranChain hθA hθB (show 0 ≤ (0 : ℝ) from le_rfl) hπA0 hπB0 hπA hπB i₀ 0 n).expectN m f x := by
  intro N hN0 hNθ
  let T := moranTraceChain hN0 hθA hθB hNθ hπA0 hπB0 hπA hπB
  let C := moranChain hθA hθB (show 0 ≤ (0 : ℝ) from le_rfl) hπA0 hπB0 hπA hπB i₀ 0 n
  change T.expectN m (fun a => f (a.output x)) moranTraceInitial = C.expectN m f x
  induction m generalizing x with
  | zero => simp [FinChain.expectN_zero, moranTraceInitial]
  | succ m ih =>
      have h (a : MoranAncestryTrace N KA KB) :
          T.expect (fun b => f (b.output x)) a =
            ∑ e, moranUpdateLabelWeight N θA θB πA πB e *
              f (a.output (moranSharedUpdate x e.1 e.2.1 e.2.2)) :=
        FinChain.expect_ofWeightedUpdate _ _ _ _ _ _
      have h' (g : MoranPopulation N KA KB → ℝ) : C.expect g x =
          ∑ e : MoranUpdateLabel N KA KB, moranUpdateLabelWeight N θA θB πA πB e *
            g (moranSharedUpdate x e.1 e.2.1 e.2.2) := by
        simpa only [moranUpdateLabelWeight, Fintype.sum_prod_type] using
          moranChain_expect_sharedUpdate hθA hθB hπA0 hπB0 hπA hπB i₀ n g x
      rw [T.expectN_succ', show T.expect (fun a => f (a.output x)) = _ from funext h,
        T.expectN_sum_mul]
      calc
        _ = ∑ e : MoranUpdateLabel N KA KB, moranUpdateLabelWeight N θA θB πA πB e *
            C.expectN m f (moranSharedUpdate x e.1 e.2.1 e.2.2) := by
          apply Finset.sum_congr rfl
          intro e _
          exact congrArg (_ * ·) (ih (moranSharedUpdate x e.1 e.2.1 e.2.2))
        _ = _ := by rw [C.expectN_succ, h']

end Rhone.Diffusion
