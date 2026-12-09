/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.JumpProcesses.RareTransitionSpacing
public import Rhone.MarkovChain.PathConvergence.IntegerGridPath

/-! # Probability bounds for short gaps between marked transitions on a grid -/

@[expose] public section

namespace Rhone.MarkovChain.FinChain

open MeasureTheory Finset

variable {S : Type*} [Fintype S] [MeasurableSpace S] [DiscreteMeasurableSpace S]

def gridTransitionSpacingFailure (J : S → S → Prop) (T c δ : ℝ) : Set (ℕ → S) :=
  {ω | (∃ i < ⌊T / c⌋₊, ((i + 1 : ℕ) : ℝ) * c < δ ∧ ω ∈ transitionEvent J i) ∨
    (∃ i < ⌊T / c⌋₊, T - ((i + 1 : ℕ) : ℝ) * c < δ ∧ ω ∈ transitionEvent J i) ∨
    (∃ i j : ℕ, i < j ∧ j < ⌊T / c⌋₊ ∧ ((j - i : ℕ) : ℝ) * c < δ ∧
      ω ∈ transitionEvent J i ∧ ω ∈ transitionEvent J j)}

theorem pathLaw_real_gridTransitionSpacingFailure_le (A : FinChain S) (x : S)
    (J : S → S → Prop) (p : ℝ) (hp₀ : 0 ≤ p) (hp : ∀ s, (A.kernel s).real {t | J s t} ≤ p)
    {T c δ : ℝ} (hT : 0 ≤ T) (hc : 0 < c) :
    (A.pathLaw x).real (gridTransitionSpacingFailure J T c δ) ≤
      ((⌊δ / c⌋₊ : ℝ) * p + ((⌊δ / c⌋₊ + 1 : ℕ) : ℝ) * p) +
      (⌊T / c⌋₊ : ℝ) * (⌊δ / c⌋₊ : ℝ) * p ^ 2 := by
  let m := ⌊T / c⌋₊
  let d := ⌊δ / c⌋₊
  let U := ⋃ i : Fin d, transitionEvent J i.val
  let V := ⋃ i : Fin (d + 1), transitionEvent J (m - 1 - i.val)
  let W := ⋃ i : Fin m, ⋃ k : Fin d,
    transitionEvent J i.val ∩ transitionEvent J (i.val + k.val + 1)
  have hm : (m : ℝ) * c ≤ T := (le_div_iff₀ hc).1 (Nat.floor_le (div_nonneg hT hc.le))
  have hn (i : ℕ) (hi : (i : ℝ) * c < δ) : i ≤ d :=
    Nat.le_floor ((le_div_iff₀ hc).2 hi.le)
  have hsub : gridTransitionSpacingFailure J T c δ ⊆ (U ∪ V) ∪ W := by
    intro ω hω
    rcases hω with ⟨i, _, hi, hω⟩ | ⟨i, him, hi, hω⟩ | ⟨i, j, hij, hjm, hgap, hω, hω'⟩
    · exact Or.inl (Or.inl (Set.mem_iUnion.2 ⟨⟨i, Nat.lt_of_succ_le (hn _ hi)⟩, hω⟩))
    · have hle : i + 1 ≤ m := Nat.succ_le_of_lt him
      have hsub : ((m - (i + 1) : ℕ) : ℝ) * c < δ := by
        rw [Nat.cast_sub hle, sub_mul]
        linarith
      let k : Fin (d + 1) := ⟨m - (i + 1), Nat.lt_succ_of_le (hn _ hsub)⟩
      have hk : m - 1 - k.val = i := by dsimp [k]; omega
      exact Or.inl (Or.inr (Set.mem_iUnion.2 ⟨k, hk.symm ▸ hω⟩))
    · let a : Fin m := ⟨i, hij.trans hjm⟩
      let k : Fin d := ⟨j - i - 1, by have h := hn _ hgap; omega⟩
      have hk : a.val + k.val + 1 = j := by dsimp [a, k]; omega
      exact Or.inr (Set.mem_iUnion.2 ⟨a, Set.mem_iUnion.2 ⟨k, hω, hk.symm ▸ hω'⟩⟩)
  have hU : (A.pathLaw x).real U ≤ (d : ℝ) * p := by
    simpa only [Fintype.card_fin] using
      A.pathLaw_real_iUnion_transitionEvent_le x J p hp (fun i : Fin d => i.val)
  have hV : (A.pathLaw x).real V ≤ ((d + 1 : ℕ) : ℝ) * p := by
    simpa only [Fintype.card_fin] using
      A.pathLaw_real_iUnion_transitionEvent_le x J p hp (fun i : Fin (d + 1) => m - 1 - i.val)
  have hW := A.pathLaw_real_iUnion_close_transitionEvents_le x J p hp₀ hp m d
  calc
    _ ≤ (A.pathLaw x).real ((U ∪ V) ∪ W) := measureReal_mono hsub
    _ ≤ (A.pathLaw x).real (U ∪ V) + (A.pathLaw x).real W := measureReal_union_le _ _
    _ ≤ ((A.pathLaw x).real U + (A.pathLaw x).real V) + (A.pathLaw x).real W :=
      add_le_add (measureReal_union_le _ _) le_rfl
    _ ≤ _ := add_le_add (add_le_add hU hV) hW

theorem pathLaw_real_gridTransitionSpacingFailure_clock_le (A : FinChain S) (x : S)
    (J : S → S → Prop) (B : ℝ) (hB : 0 ≤ B)
    {T c δ : ℝ} (hT : 0 ≤ T) (hc : 0 < c) (hδ : 0 ≤ δ)
    (hp : ∀ s, (A.kernel s).real {t | J s t} ≤ B * c) :
    (A.pathLaw x).real (gridTransitionSpacingFailure J T c δ) ≤
      (2 * B + T * B ^ 2) * δ + B * c := by
  have h := A.pathLaw_real_gridTransitionSpacingFailure_le x J (B * c) (δ := δ)
    (mul_nonneg hB hc.le) hp hT hc
  apply h.trans
  let m := (⌊T / c⌋₊ : ℝ)
  let d := (⌊δ / c⌋₊ : ℝ)
  have hm : m * c ≤ T := (le_div_iff₀ hc).1 (Nat.floor_le (div_nonneg hT hc.le))
  have hd : d * c ≤ δ := (le_div_iff₀ hc).1 (Nat.floor_le (div_nonneg hδ hc.le))
  have hmc : 0 ≤ m * c := mul_nonneg (Nat.cast_nonneg _) hc.le
  have hdc : 0 ≤ d * c := mul_nonneg (Nat.cast_nonneg _) hc.le
  push_cast
  change d * (B * c) + (d + 1) * (B * c) + m * d * (B * c) ^ 2 ≤ _
  have h1 := mul_le_mul_of_nonneg_left hd hB
  have h2 := mul_le_mul_of_nonneg_left (mul_le_mul hm hd hdc hT) (sq_nonneg B)
  linarith

end Rhone.MarkovChain.FinChain
