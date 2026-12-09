/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Matrix.Mul
public import Rhone.Statistics.SelectionInference.TwoTimeTests
public import Rhone.Statistics.ObservationChannel.BlackwellOrder

/-! # Four-Leaf Coalescent CTMCs: Exchangeable Xi-Coalescents, Island Model, and Seed Bank -/

@[expose] public section
noncomputable section

namespace Rhone.Statistics.FourLineageCoalescentChains

open Finset
open scoped Matrix
open Rhone.Statistics.SelectionInference.TwoTimeTests
open Rhone.Statistics.DependenceBudget

def permPair4 (σ : Equiv.Perm (Fin 4)) (e : Pair4) : Pair4 :=
  ⟨e.1.map σ.toEmbedding, by simp [e.2]⟩

lemma rem_card (e : Pair4) : (Finset.univ \ e.1).card = 2 := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ e.1), Finset.card_univ,
    Fintype.card_fin, e.2]

lemma rem_nonempty (e : Pair4) : (Finset.univ \ e.1).Nonempty :=
  Finset.card_pos.mp (by rw [rem_card e]; omega)

def level3Blocks (o : TwoStepBinary) : Fin 3 × Fin 3 :=
  match o.1.2 with
  | none => (1, 2)
  | some k =>
    if k = (Finset.univ \ o.1.1.1).min' (rem_nonempty o.1.1) then (0, 1) else (0, 2)

lemma level3Blocks_ne (o : TwoStepBinary) : (level3Blocks o).1 ≠ (level3Blocks o).2 := by
  unfold level3Blocks
  cases o.1.2 with
  | none => simp
  | some k =>
    dsimp only
    split_ifs <;> simp

lemma level3Blocks_inj_on_fiber {o₁ o₂ : TwoStepBinary}
    (he : o₁.1.1 = o₂.1.1) (hb : level3Blocks o₁ = level3Blocks o₂) : o₁ = o₂ := by
  have hmem_pair : ∀ (e : Pair4) (k₁ k₂ : Fin 4),
      k₁ ∉ e.1 → k₂ ∉ e.1 →
      k₁ ≠ (Finset.univ \ e.1).min' (rem_nonempty e) →
      k₂ ≠ (Finset.univ \ e.1).min' (rem_nonempty e) → k₁ = k₂ := by
    intro e k₁ k₂ hk₁ hk₂ hne₁ hne₂
    set rem := Finset.univ \ e.1
    set u := rem.min' (rem_nonempty e)
    have hu : u ∈ rem := Finset.min'_mem rem (rem_nonempty e)
    have hcard : (rem.erase u).card = 1 := by
      rw [Finset.card_erase_of_mem hu, rem_card e]
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcard
    have hk₁' : k₁ ∈ rem.erase u :=
      Finset.mem_erase.mpr ⟨hne₁, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hk₁⟩⟩
    have hk₂' : k₂ ∈ rem.erase u :=
      Finset.mem_erase.mpr ⟨hne₂, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hk₂⟩⟩
    rw [hv, Finset.mem_singleton] at hk₁' hk₂'
    exact hk₁'.trans hk₂'.symm
  cases h₁ : o₁.1.2 with
  | none =>
    cases h₂ : o₂.1.2 with
    | none => exact Subtype.ext (Prod.ext he (h₁.trans h₂.symm))
    | some k₂ =>
      simp only [level3Blocks, h₁, h₂] at hb
      split_ifs at hb <;> cases hb
  | some k₁ =>
    cases h₂ : o₂.1.2 with
    | none =>
      simp only [level3Blocks, h₁, h₂] at hb
      split_ifs at hb <;> cases hb
    | some k₂ =>
      simp only [level3Blocks, h₁, h₂, he] at hb
      have hk₁ : k₁ ∉ o₂.1.1.1 := he ▸ o₁.2 k₁ h₁
      have hk₂ : k₂ ∉ o₂.1.1.1 := o₂.2 k₂ h₂
      split_ifs at hb with c₁ c₂ c₂
      · exact Subtype.ext (Prod.ext he (by rw [h₁, h₂, c₁, c₂]))
      · cases hb
      · cases hb
      · have hk : k₁ = k₂ := hmem_pair o₂.1.1 k₁ k₂ hk₁ hk₂ c₁ c₂
        exact Subtype.ext (Prod.ext he (by rw [h₁, h₂, hk]))

structure ExchangeableCoalescentGen where
  q4 : Pair4 → ℝ
  q4_nonneg : ∀ e, 0 ≤ q4 e
  q4_inv : ∀ (σ : Equiv.Perm (Fin 4)) (e : Pair4), q4 (permPair4 σ e) = q4 e
  r4 : ℝ
  r4_pos : 0 < r4
  q4_sum_le : ∑ e : Pair4, q4 e ≤ r4
  q3 : Fin 3 → Fin 3 → ℝ
  q3_nonneg : ∀ i j, 0 ≤ q3 i j
  q3_diag : ∀ i, q3 i i = 0
  q3_inv : ∀ (τ : Equiv.Perm (Fin 3)) (i j : Fin 3), q3 (τ i) (τ j) = q3 i j
  r3 : ℝ
  r3_pos : 0 < r3
  q3_sum_le : q3 0 1 + q3 0 2 + q3 1 2 ≤ r3

def q3OfSecond (G : ExchangeableCoalescentGen) (o : TwoStepBinary) : ℝ :=
  let b := level3Blocks o
  G.q3 b.1 b.2

def twoStepJumpProb (G : ExchangeableCoalescentGen) (o : TwoStepBinary) : ℝ :=
  (G.q4 o.1.1 / G.r4) * (q3OfSecond G o / G.r3)

lemma q3_offDiag_eq (G : ExchangeableCoalescentGen) {i j : Fin 3} (hne : i ≠ j) :
    G.q3 i j = G.q3 1 2 := by
  have h01 : G.q3 0 1 = G.q3 1 2 := by
    have h := G.q3_inv (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2) 0 1
    simpa [Equiv.Perm.mul_apply, Equiv.swap_apply_def] using h.symm
  have h02 : G.q3 0 2 = G.q3 1 2 := by
    have h := G.q3_inv (Equiv.swap (0 : Fin 3) 1) 0 2
    simpa [Equiv.swap_apply_def] using h.symm
  have hsymm : ∀ a b : Fin 3, G.q3 a b = G.q3 b a := by
    intro a b
    have h := G.q3_inv (Equiv.swap a b) a b
    simpa [Equiv.swap_apply_left, Equiv.swap_apply_right] using h.symm
  fin_cases i <;> fin_cases j
  · exact absurd rfl hne
  · exact h01
  · exact h02
  · rw [hsymm]; exact h01
  · exact absurd rfl hne
  · rfl
  · rw [hsymm]; exact h02
  · rw [hsymm]; rfl
  · exact absurd rfl hne

lemma q3OfSecond_eq (G : ExchangeableCoalescentGen) (o : TwoStepBinary) :
    q3OfSecond G o = G.q3 1 2 :=
  q3_offDiag_eq G (level3Blocks_ne o)

lemma q4_const (G : ExchangeableCoalescentGen) (e₁ e₂ : Pair4) :
    G.q4 e₁ = G.q4 e₂ := by
  have htrans : ∀ a b : Pair4, ∃ σ : Equiv.Perm (Fin 4), permPair4 σ a = b := by decide
  obtain ⟨σ, rfl⟩ := htrans e₁ e₂
  exact (G.q4_inv σ e₁).symm

lemma twoStepJumpProb_nonneg (G : ExchangeableCoalescentGen) (o : TwoStepBinary) :
    0 ≤ twoStepJumpProb G o := by
  unfold twoStepJumpProb q3OfSecond
  have hr4 := G.r4_pos
  have hr3 := G.r3_pos
  have hq4 := G.q4_nonneg o.1.1
  have hq3 := G.q3_nonneg (level3Blocks o).1 (level3Blocks o).2
  positivity

lemma twoStepJumpProb_s4_inv (G : ExchangeableCoalescentGen)
    (σ : Equiv.Perm (Fin 4)) (o : TwoStepBinary) :
    twoStepJumpProb G (permAct σ o) = twoStepJumpProb G o := by
  unfold twoStepJumpProb
  rw [q3OfSecond_eq G (permAct σ o), q3OfSecond_eq G o]
  have hpair : (permAct σ o).1.1 = permPair4 σ o.1.1 := rfl
  rw [hpair, G.q4_inv σ o.1.1]

theorem twoStepJumpProb_second_step_eq (G : ExchangeableCoalescentGen)
    (e : Pair4) (k : Fin 4) (hk : k ∉ e.1) :
    twoStepJumpProb G ⟨(e, some k), fun k' hk' => by cases hk'; exact hk⟩ =
    twoStepJumpProb G ⟨(e, none), fun _ hk' => by cases hk'⟩ := by
  unfold twoStepJumpProb
  rw [q3OfSecond_eq G _, q3OfSecond_eq G _]

lemma totalBinaryProb_eq_three_mul_balancedProb (G : ExchangeableCoalescentGen) :
    3 * balancedProb (twoStepJumpProb G) = totalBinaryProb (twoStepJumpProb G) := by
  have hbal : balancedProb (twoStepJumpProb G) =
      ∑ e : Pair4, twoStepJumpProb G ⟨(e, none), fun _ hk => by cases hk⟩ := by
    unfold balancedProb
    rw [← sum_fiberwise (g := fun o : TwoStepBinary => o.1.1)]
    refine sum_congr rfl fun e _ => ?_
    let o0 : TwoStepBinary := ⟨(e, none), fun _ hk => by cases hk⟩
    rw [sum_eq_single o0]
    · simp [o0, isBalanced]
    · intro o ho hne
      have he : o.1.1 = e := (mem_filter.mp ho).2
      cases h2 : o.1.2 with
      | none => exact absurd (Subtype.ext (Prod.ext he h2)) hne
      | some k => simp [isBalanced, h2]
    · intro hmem
      simp [o0] at hmem
  have htot : totalBinaryProb (twoStepJumpProb G) =
      3 * ∑ e : Pair4, twoStepJumpProb G ⟨(e, none), fun _ hk => by cases hk⟩ := by
    unfold totalBinaryProb
    rw [← sum_fiberwise (g := fun o : TwoStepBinary => o.1.1), mul_sum]
    refine sum_congr rfl fun e _ => ?_
    let o0 : TwoStepBinary := ⟨(e, none), fun _ hk => by cases hk⟩
    have hconst : ∀ o ∈ univ.filter (fun o : TwoStepBinary => o.1.1 = e),
        twoStepJumpProb G o = twoStepJumpProb G o0 := by
      intro o ho
      have he : o.1.1 = e := (mem_filter.mp ho).2
      cases h2 : o.1.2 with
      | none =>
        have : o = o0 := Subtype.ext (Prod.ext he h2)
        rw [this]
      | some k =>
        have hk : k ∉ e.1 := he ▸ o.2 k h2
        have : o = ⟨(e, some k), fun k' hk' => by cases hk'; exact hk⟩ :=
          Subtype.ext (Prod.ext he h2)
        rw [this]
        exact twoStepJumpProb_second_step_eq G e k hk
    rw [sum_congr rfl hconst, sum_const]
    have hcard : ∀ e' : Pair4,
        (univ.filter (fun o : TwoStepBinary => o.1.1 = e')).card = 3 := by decide
    rw [hcard e, nsmul_eq_mul]
    norm_num
    rfl
  rw [hbal, htot]

lemma totalBinaryProb_twoStepJumpProb_le_one (G : ExchangeableCoalescentGen) :
    totalBinaryProb (twoStepJumpProb G) ≤ 1 := by
  rw [← totalBinaryProb_eq_three_mul_balancedProb]
  have hbal : balancedProb (twoStepJumpProb G) =
      (∑ e : Pair4, G.q4 e) / G.r4 * (G.q3 1 2 / G.r3) := by
    unfold balancedProb
    rw [← sum_fiberwise (g := fun o : TwoStepBinary => o.1.1)]
    have hfib : ∀ e : Pair4,
        (∑ o ∈ univ.filter (fun o : TwoStepBinary => o.1.1 = e),
          if isBalanced o then twoStepJumpProb G o else 0) =
        (G.q4 e / G.r4) * (G.q3 1 2 / G.r3) := by
      intro e
      let o0 : TwoStepBinary := ⟨(e, none), fun _ hk => by cases hk⟩
      rw [sum_eq_single o0]
      · simp [o0, isBalanced, twoStepJumpProb, q3OfSecond_eq]
      · intro o ho hne
        have he : o.1.1 = e := (mem_filter.mp ho).2
        cases h2 : o.1.2 with
        | none => exact absurd (Subtype.ext (Prod.ext he h2)) hne
        | some k => simp [isBalanced, h2]
      · intro hmem
        simp [o0] at hmem
    simp_rw [hfib, ← sum_mul, div_eq_mul_inv, ← sum_mul]
  rw [hbal]
  have hq4_le : (∑ e : Pair4, G.q4 e) / G.r4 ≤ 1 := (div_le_one G.r4_pos).mpr G.q4_sum_le
  have hq4_nn : 0 ≤ (∑ e : Pair4, G.q4 e) / G.r4 :=
    div_nonneg (sum_nonneg fun e _ => G.q4_nonneg e) G.r4_pos.le
  have h3q3 : 3 * G.q3 1 2 ≤ G.r3 := by
    have h01 : G.q3 0 1 = G.q3 1 2 := q3_offDiag_eq G (by decide)
    have h02 : G.q3 0 2 = G.q3 1 2 := q3_offDiag_eq G (by decide)
    linarith [G.q3_sum_le]
  have hq3_le : 3 * (G.q3 1 2 / G.r3) ≤ 1 := by
    rw [← mul_div_assoc]
    exact (div_le_one G.r3_pos).mpr h3q3
  have hq3_nn : 0 ≤ 3 * (G.q3 1 2 / G.r3) := by
    have hnn := G.q3_nonneg 1 2
    have hr3 := G.r3_pos
    positivity
  calc
    3 * ((∑ e : Pair4, G.q4 e) / G.r4 * (G.q3 1 2 / G.r3))
      = ((∑ e : Pair4, G.q4 e) / G.r4) * (3 * (G.q3 1 2 / G.r3)) := by ring
    _ ≤ 1 * 1 := mul_le_mul hq4_le hq3_le hq3_nn zero_le_one
    _ = 1 := one_mul 1

lemma totalBinaryProb_twoStepJumpProb_pos (G : ExchangeableCoalescentGen)
    (hq4 : ∃ e : Pair4, 0 < G.q4 e) (hq3 : ∃ i j : Fin 3, i ≠ j ∧ 0 < G.q3 i j) :
    0 < totalBinaryProb (twoStepJumpProb G) := by
  rcases hq4 with ⟨e0, he0⟩
  rcases hq3 with ⟨i0, j0, hij0, hq3pos⟩
  have hq3_12 : 0 < G.q3 1 2 := by rwa [← q3_offDiag_eq G hij0]
  let o0 : TwoStepBinary := ⟨(e0, none), fun _ hk => by cases hk⟩
  have ho0_pos : 0 < twoStepJumpProb G o0 := by
    unfold twoStepJumpProb
    rw [q3OfSecond_eq G o0]
    have hr4 := G.r4_pos
    have hr3 := G.r3_pos
    change 0 < (G.q4 e0 / G.r4) * (G.q3 1 2 / G.r3)
    positivity
  unfold totalBinaryProb
  exact sum_pos' (fun o _ => twoStepJumpProb_nonneg G o) ⟨o0, mem_univ o0, ho0_pos⟩

theorem xiCoalescent_balanced_prob_eq_one_third (G : ExchangeableCoalescentGen)
    (hq4 : ∃ e : Pair4, 0 < G.q4 e) (hq3 : ∃ i j : Fin 3, i ≠ j ∧ 0 < G.q3 i j) :
    balancedProb (twoStepJumpProb G) / totalBinaryProb (twoStepJumpProb G) = 1 / 3 :=
  exchangeable_balanced_prob_eq_one_third (twoStepJumpProb G)
    (twoStepJumpProb_second_step_eq G) (totalBinaryProb_twoStepJumpProb_pos G hq4 hq3)

theorem xiCoalescent_timeInhomogeneous_mixture_one_third {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (G : ι → ExchangeableCoalescentGen)
    (hw : ∀ r, 0 ≤ w r)
    (hpos : ∃ r, 0 < w r ∧ (∃ e : Pair4, 0 < (G r).q4 e) ∧
      (∃ i j : Fin 3, i ≠ j ∧ 0 < (G r).q3 i j)) :
    balancedProb (fun o => ∑ r, w r * twoStepJumpProb (G r) o) /
    totalBinaryProb (fun o => ∑ r, w r * twoStepJumpProb (G r) o) = 1 / 3 := by
  have htot_pos : 0 < totalBinaryProb (fun o => ∑ r, w r * twoStepJumpProb (G r) o) := by
    rcases hpos with ⟨r0, hwr0, hq4, hq3⟩
    unfold totalBinaryProb
    rw [sum_comm]
    have hterm_nn : ∀ r ∈ (univ : Finset ι),
        0 ≤ ∑ o : TwoStepBinary, w r * twoStepJumpProb (G r) o := fun r _ =>
      sum_nonneg fun o _ => mul_nonneg (hw r) (twoStepJumpProb_nonneg (G r) o)
    have hr0_pos : 0 < ∑ o : TwoStepBinary, w r0 * twoStepJumpProb (G r0) o := by
      rw [← mul_sum]
      exact mul_pos hwr0 (totalBinaryProb_twoStepJumpProb_pos (G r0) hq4 hq3)
    exact sum_pos' hterm_nn ⟨r0, mem_univ r0, hr0_pos⟩
  exact exchangeable_mixture_balanced_prob_eq_one_third w (fun r => twoStepJumpProb (G r))
    (fun r => totalBinaryProb_eq_three_mul_balancedProb (G r)) htot_pos

def bernoulliLaw (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : Law Bool where
  mass := fun b => if b then p else 1 - p
  nonneg := fun b => by cases b <;> dsimp <;> linarith
  total := by simp

def xiTreeShapeLaw : Law Bool :=
  bernoulliLaw (1 / 3) (by norm_num) (by norm_num)

inductive IslandCTMCState
  | s4_40
  | s4_31
  | s4_22
  | s3_30
  | s3_21_in
  | s3_21_out
  | absBal
  | absCat
  deriving DecidableEq

instance : Fintype IslandCTMCState where
  elems := {.s4_40, .s4_31, .s4_22, .s3_30, .s3_21_in, .s3_21_out, .absBal, .absCat}
  complete := fun s => by cases s <;> simp

lemma IslandCTMCState.sum_univ (f : IslandCTMCState → ℝ) :
    ∑ s : IslandCTMCState, f s =
    f .s4_40 + f .s4_31 + f .s4_22 + f .s3_30 +
    f .s3_21_in + f .s3_21_out + f .absBal + f .absCat := by
  change ∑ s ∈ ({.s4_40, .s4_31, .s4_22, .s3_30, .s3_21_in, .s3_21_out, .absBal, .absCat} :
    Finset IslandCTMCState), f s = _
  simp [Finset.sum_insert, add_assoc]

def islandGenerator (M : ℝ) : Matrix IslandCTMCState IslandCTMCState ℝ
  | .s4_40, .s4_40 => -(4 * M + 6)
  | .s4_40, .s4_31 => 4 * M
  | .s4_40, .s3_30 => 6
  | .s4_31, .s4_31 => -(4 * M + 3)
  | .s4_31, .s4_22 => 3 * M
  | .s4_31, .s4_40 => M
  | .s4_31, .s3_21_in => 3
  | .s4_22, .s4_22 => -(4 * M + 2)
  | .s4_22, .s4_31 => 4 * M
  | .s4_22, .s3_21_out => 2
  | .s3_30, .s3_30 => -(3 * M + 3)
  | .s3_30, .s3_21_out => M
  | .s3_30, .s3_21_in => 2 * M
  | .s3_30, .absBal => 1
  | .s3_30, .absCat => 2
  | .s3_21_in, .s3_21_in => -(2 * M + 1)
  | .s3_21_in, .s3_21_out => M
  | .s3_21_in, .s3_30 => M
  | .s3_21_in, .absCat => 1
  | .s3_21_out, .s3_21_out => -(3 * M + 1)
  | .s3_21_out, .s3_30 => M
  | .s3_21_out, .s3_21_in => 2 * M
  | .s3_21_out, .absBal => 1
  | _, _ => 0

theorem islandGenerator_isQMatrix {M : ℝ} (hM : 0 < M) :
    (∀ s s' : IslandCTMCState, s ≠ s' → 0 ≤ islandGenerator M s s') ∧
    (∀ s : IslandCTMCState, ∑ s' : IslandCTMCState, islandGenerator M s s' = 0) := by
  constructor
  · intro s s' hne
    cases s <;> cases s' <;> simp [islandGenerator] at hne ⊢ <;> linarith
  · intro s
    rw [IslandCTMCState.sum_univ]
    cases s <;> simp [islandGenerator] <;> ring

lemma islandGenerator_mulVec_apply (M : ℝ) (h : IslandCTMCState → ℝ) (s : IslandCTMCState) :
    (islandGenerator M *ᵥ h) s =
    ∑ s' : IslandCTMCState, islandGenerator M s s' * h s' := rfl

lemma islandGenerator_harmonic_s3_30 {M : ℝ} (hM : 0 < M) {h : IslandCTMCState → ℝ}
    (hharm : islandGenerator M *ᵥ h = 0) (hbal : h .absBal = 1) (hcat : h .absCat = 0) :
    h .s3_30 = 1 / 3 := by
  have e1 : (islandGenerator M *ᵥ h) .s3_30 = 0 := congrFun hharm .s3_30
  have e2 : (islandGenerator M *ᵥ h) .s3_21_in = 0 := congrFun hharm .s3_21_in
  have e3 : (islandGenerator M *ᵥ h) .s3_21_out = 0 := congrFun hharm .s3_21_out
  simp only [islandGenerator_mulVec_apply, IslandCTMCState.sum_univ, islandGenerator,
    hbal, hcat, zero_mul, add_zero, zero_add, mul_one, mul_zero] at e1 e2 e3
  have hcomb : (2 * M + 1) * (3 * h .s3_30 - 1) = 0 := by
    linear_combination -(M + 1) * e1 - 2 * M * e2 - M * e3
  have hpos : (2 * M + 1 : ℝ) ≠ 0 := by linarith
  have h3 : 3 * h .s3_30 - 1 = 0 := (mul_eq_zero.mp hcomb).resolve_left hpos
  linarith

def islandSolOfHarmonic {M : ℝ} (hM : 0 < M) {h : IslandCTMCState → ℝ}
    (hharm : islandGenerator M *ᵥ h = 0) (hbal : h .absBal = 1) (hcat : h .absCat = 0) :
    IslandBalanceSol M where
  a := h .s3_21_in
  c := h .s3_21_out
  V4 := h .s4_40
  V3 := h .s4_31
  V2 := h .s4_22
  eq_a := by
    have h30 := islandGenerator_harmonic_s3_30 hM hharm hbal hcat
    have e : (islandGenerator M *ᵥ h) .s3_21_in = 0 := congrFun hharm .s3_21_in
    simp only [islandGenerator_mulVec_apply, IslandCTMCState.sum_univ, islandGenerator] at e
    rw [h30] at e
    linarith
  eq_c := by
    have h30 := islandGenerator_harmonic_s3_30 hM hharm hbal hcat
    have e : (islandGenerator M *ᵥ h) .s3_21_out = 0 := congrFun hharm .s3_21_out
    simp only [islandGenerator_mulVec_apply, IslandCTMCState.sum_univ, islandGenerator] at e
    rw [h30] at e
    linarith
  eq_V4 := by
    have h30 := islandGenerator_harmonic_s3_30 hM hharm hbal hcat
    have e : (islandGenerator M *ᵥ h) .s4_40 = 0 := congrFun hharm .s4_40
    simp only [islandGenerator_mulVec_apply, IslandCTMCState.sum_univ, islandGenerator] at e
    linarith
  eq_V3 := by
    have e : (islandGenerator M *ᵥ h) .s4_31 = 0 := congrFun hharm .s4_31
    simp only [islandGenerator_mulVec_apply, IslandCTMCState.sum_univ, islandGenerator] at e
    linarith
  eq_V2 := by
    have e : (islandGenerator M *ᵥ h) .s4_22 = 0 := congrFun hharm .s4_22
    simp only [islandGenerator_mulVec_apply, IslandCTMCState.sum_univ, islandGenerator] at e
    linarith

theorem islandGenerator_harmonic_implies_sol {M : ℝ} (hM : 0 < M) {h : IslandCTMCState → ℝ}
    (hharm : islandGenerator M *ᵥ h = 0) (hbal : h .absBal = 1) (hcat : h .absCat = 0) :
    h .s3_30 = 1 / 3 ∧
    ∃ sol : IslandBalanceSol M,
      sol.a = h .s3_21_in ∧ sol.c = h .s3_21_out ∧
      sol.V4 = h .s4_40 ∧ sol.V3 = h .s4_31 ∧ sol.V2 = h .s4_22 :=
  ⟨islandGenerator_harmonic_s3_30 hM hharm hbal hcat,
    islandSolOfHarmonic hM hharm hbal hcat, rfl, rfl, rfl, rfl, rfl⟩

def islandHittingProb (M : ℝ) : IslandCTMCState → ℝ
  | .s4_40 => 1 / 3 - 2 * M / (3 * islandQ M)
  | .s4_31 => 1 / 3 - (2 * M + 3) / (3 * islandQ M)
  | .s4_22 => 1 / 3 + 2 * (M + 1) / islandQ M
  | .s3_30 => 1 / 3
  | .s3_21_in => 4 * M / (3 * (4 * M + 1))
  | .s3_21_out => (4 * M + 3) / (3 * (4 * M + 1))
  | .absBal => 1
  | .absCat => 0

lemma islandHittingProb_harmonic {M : ℝ} (hM : 0 < M) :
    islandGenerator M *ᵥ islandHittingProb M = 0 := by
  funext s
  have h1 : (4 * M + 1 : ℝ) ≠ 0 := by linarith
  have h2 : (8 * M ^ 2 + 12 * M + 3 : ℝ) ≠ 0 := by nlinarith
  simp only [islandGenerator_mulVec_apply, IslandCTMCState.sum_univ, islandGenerator,
    islandHittingProb, islandQ, Pi.zero_apply]
  cases s <;> field_simp [h1, h2] <;> ring

lemma islandHittingProb_bounds {M : ℝ} (hM : 0 < M) (s : IslandCTMCState) :
    0 ≤ islandHittingProb M s ∧ islandHittingProb M s ≤ 1 := by
  have hQ : 0 < islandQ M := islandQ_pos hM
  have hQ_exp : islandQ M = 32 * M ^ 3 + 56 * M ^ 2 + 24 * M + 3 := by
    unfold islandQ; ring
  have h4M1 : 0 < 4 * M + 1 := by linarith
  cases s with
  | s4_40 =>
    simp only [islandHittingProb]
    have h1 : 2 * M ≤ islandQ M := by rw [hQ_exp]; nlinarith [sq_nonneg M]
    have h2 : 2 * M / (3 * islandQ M) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have h3 : 0 ≤ 2 * M / (3 * islandQ M) := by positivity
    constructor <;> linarith
  | s4_31 =>
    simp only [islandHittingProb]
    have h1 : 2 * M + 3 ≤ islandQ M := by rw [hQ_exp]; nlinarith [sq_nonneg M]
    have h2 : (2 * M + 3) / (3 * islandQ M) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have h3 : 0 ≤ (2 * M + 3) / (3 * islandQ M) := by positivity
    constructor <;> linarith
  | s4_22 =>
    simp only [islandHittingProb]
    have h1 : 3 * (M + 1) ≤ islandQ M := by rw [hQ_exp]; nlinarith [sq_nonneg M]
    have h2 : 2 * (M + 1) / islandQ M ≤ 2 / 3 := by
      rw [div_le_div_iff₀ hQ (by norm_num)]
      linarith
    have h3 : 0 ≤ 2 * (M + 1) / islandQ M := by positivity
    constructor <;> linarith
  | s3_30 =>
    simp only [islandHittingProb]
    constructor <;> norm_num
  | s3_21_in =>
    simp only [islandHittingProb]
    constructor
    · positivity
    · rw [div_le_one (by positivity)]; linarith
  | s3_21_out =>
    simp only [islandHittingProb]
    constructor
    · positivity
    · rw [div_le_one (by positivity)]; linarith
  | absBal =>
    simp only [islandHittingProb]
    constructor <;> norm_num
  | absCat =>
    simp only [islandHittingProb]
    constructor <;> norm_num

theorem islandCTMC_hittingProb_unique {M : ℝ} (hM : 0 < M) :
    ∃! h : IslandCTMCState → ℝ,
      islandGenerator M *ᵥ h = 0 ∧ h .absBal = 1 ∧ h .absCat = 0 := by
  refine ⟨islandHittingProb M, ⟨islandHittingProb_harmonic hM, rfl, rfl⟩, ?_⟩
  rintro h ⟨hharm, hbal, hcat⟩
  have h30 := islandGenerator_harmonic_s3_30 hM hharm hbal hcat
  let hsol := islandSolOfHarmonic hM hharm hbal hcat
  rcases island_balance_unique hM hsol with ⟨ha, hc, hV4, hV3, hV2⟩
  funext s
  cases s with
  | s4_40 => exact hV4
  | s4_31 => exact hV3
  | s4_22 => exact hV2
  | s3_30 => exact h30
  | s3_21_in => exact ha
  | s3_21_out => exact hc
  | absBal => exact hbal
  | absCat => exact hcat

theorem islandCTMC_hittingProb_properties {M : ℝ} (hM : 0 < M) {h : IslandCTMCState → ℝ}
    (hharm : islandGenerator M *ᵥ h = 0) (hbal : h .absBal = 1) (hcat : h .absCat = 0) :
    (∀ s : IslandCTMCState, 0 ≤ h s ∧ h s ≤ 1) ∧
    (h .s4_40 - 1 / 3 = -(2 * M) / (3 * islandQ M) ∧ h .s4_40 < 1 / 3) ∧
    ((h .s4_40 + 4 * h .s4_31 + 6 * h .s4_22 + 4 * h .s4_31 + h .s4_40) / 16 - 1 / 3 =
      (4 * M + 3) / (12 * islandQ M) ∧
      0 < (4 * M + 3) / (12 * islandQ M)) := by
  have heq : h = islandHittingProb M := by
    have hu := (islandCTMC_hittingProb_unique hM).unique
      ⟨hharm, hbal, hcat⟩ ⟨islandHittingProb_harmonic hM, rfl, rfl⟩
    exact hu
  let hsol := islandSolOfHarmonic hM hharm hbal hcat
  have hone := symmetric_island_pbal_one_deme hM hsol
  have hstat := symmetric_island_pbal_stationary hM hsol
  have hQ : 0 < islandQ M := islandQ_pos hM
  refine ⟨fun s => heq ▸ islandHittingProb_bounds hM s, hone, hstat.1, by positivity⟩

def islandTreeShapeLaw (M : ℝ) (hM : 0 < M) (s : IslandCTMCState) : Law Bool :=
  bernoulliLaw (islandHittingProb M s)
    (islandHittingProb_bounds hM s).1 (islandHittingProb_bounds hM s).2

lemma islandTreeShapeLaw_mass_true (M : ℝ) (hM : 0 < M) (s : IslandCTMCState) :
    (islandTreeShapeLaw M hM s).mass true = islandHittingProb M s := rfl

lemma islandTreeShapeLaw_mass_false (M : ℝ) (hM : 0 < M) (s : IslandCTMCState) :
    (islandTreeShapeLaw M hM s).mass false = 1 - islandHittingProb M s := rfl

def islandStationaryBalancedProb (M : ℝ) : ℝ :=
  (islandHittingProb M .s4_40 + 4 * islandHittingProb M .s4_31 +
    6 * islandHittingProb M .s4_22 + 4 * islandHittingProb M .s4_31 +
    islandHittingProb M .s4_40) / 16

lemma islandStationaryBalancedProb_bounds {M : ℝ} (hM : 0 < M) :
    0 ≤ islandStationaryBalancedProb M ∧ islandStationaryBalancedProb M ≤ 1 := by
  have h40 := islandHittingProb_bounds hM .s4_40
  have h31 := islandHittingProb_bounds hM .s4_31
  have h22 := islandHittingProb_bounds hM .s4_22
  unfold islandStationaryBalancedProb
  constructor <;> linarith

def islandStationaryTreeShapeLaw (M : ℝ) (hM : 0 < M) : Law Bool :=
  bernoulliLaw (islandStationaryBalancedProb M)
    (islandStationaryBalancedProb_bounds hM).1 (islandStationaryBalancedProb_bounds hM).2

inductive SeedBankCTMCState
  | x0
  | x1
  | x2
  | x3
  | x4
  | a0
  | a1
  | a2
  | d0
  | d1
  | d2
  | absBal
  | absCat
  deriving DecidableEq

instance : Fintype SeedBankCTMCState where
  elems := {.x0, .x1, .x2, .x3, .x4, .a0, .a1, .a2, .d0, .d1, .d2, .absBal, .absCat}
  complete := fun s => by cases s <;> simp

lemma SeedBankCTMCState.sum_univ (f : SeedBankCTMCState → ℝ) :
    ∑ s : SeedBankCTMCState, f s =
    f .x0 + f .x1 + f .x2 + f .x3 + f .x4 +
    f .a0 + f .a1 + f .a2 + f .d0 + f .d1 + f .d2 + f .absBal + f .absCat := by
  change ∑ s ∈ ({.x0, .x1, .x2, .x3, .x4, .a0, .a1, .a2, .d0, .d1, .d2, .absBal, .absCat} :
    Finset SeedBankCTMCState), f s = _
  simp [Finset.sum_insert, add_assoc]

def seedBankGenerator : Matrix SeedBankCTMCState SeedBankCTMCState ℝ
  | .x0, .x0 => -4
  | .x0, .x1 => 4
  | .x1, .x1 => -4
  | .x1, .x0 => 1
  | .x1, .x2 => 3
  | .x2, .x2 => -5
  | .x2, .x1 => 2
  | .x2, .x3 => 2
  | .x2, .a0 => 1
  | .x3, .x3 => -7
  | .x3, .x2 => 3
  | .x3, .x4 => 1
  | .x3, .a1 => 3
  | .x4, .x4 => -10
  | .x4, .x3 => 4
  | .x4, .a2 => 6
  | .a0, .a0 => -3
  | .a0, .d0 => 1
  | .a0, .a1 => 2
  | .a1, .a1 => -4
  | .a1, .d1 => 1
  | .a1, .a0 => 1
  | .a1, .a2 => 1
  | .a1, .absCat => 1
  | .a2, .a2 => -6
  | .a2, .d2 => 1
  | .a2, .a1 => 2
  | .a2, .absBal => 1
  | .a2, .absCat => 2
  | .d0, .d0 => -3
  | .d0, .a0 => 1
  | .d0, .d1 => 2
  | .d1, .d1 => -3
  | .d1, .a1 => 1
  | .d1, .d0 => 1
  | .d1, .d2 => 1
  | .d2, .d2 => -4
  | .d2, .a2 => 1
  | .d2, .d1 => 2
  | .d2, .absBal => 1
  | _, _ => 0

theorem seedBankGenerator_isQMatrix :
    (∀ s s' : SeedBankCTMCState, s ≠ s' → 0 ≤ seedBankGenerator s s') ∧
    (∀ s : SeedBankCTMCState, ∑ s' : SeedBankCTMCState, seedBankGenerator s s' = 0) := by
  constructor
  · intro s s' hne
    cases s <;> cases s' <;> simp [seedBankGenerator] at hne ⊢
  · intro s
    rw [SeedBankCTMCState.sum_univ]
    cases s <;> simp [seedBankGenerator] <;> norm_num

lemma seedBankGenerator_mulVec_apply (h : SeedBankCTMCState → ℝ) (s : SeedBankCTMCState) :
    (seedBankGenerator *ᵥ h) s =
    ∑ s' : SeedBankCTMCState, seedBankGenerator s s' * h s' := rfl

def seedBankSolOfHarmonic {h : SeedBankCTMCState → ℝ}
    (hharm : seedBankGenerator *ᵥ h = 0) (hbal : h .absBal = 1) (hcat : h .absCat = 0) :
    SeedBankBalanceSol where
  a0 := h .a0
  a1 := h .a1
  a2 := h .a2
  d0 := h .d0
  d1 := h .d1
  d2 := h .d2
  x0 := h .x0
  x1 := h .x1
  x2 := h .x2
  x3 := h .x3
  x4 := h .x4
  eq_a0 := by
    have e : (seedBankGenerator *ᵥ h) .a0 = 0 := congrFun hharm .a0
    simp only [seedBankGenerator_mulVec_apply, SeedBankCTMCState.sum_univ, seedBankGenerator] at e
    linarith
  eq_a1 := by
    have e : (seedBankGenerator *ᵥ h) .a1 = 0 := congrFun hharm .a1
    simp only [seedBankGenerator_mulVec_apply, SeedBankCTMCState.sum_univ, seedBankGenerator] at e
    linarith
  eq_a2 := by
    have e : (seedBankGenerator *ᵥ h) .a2 = 0 := congrFun hharm .a2
    simp only [seedBankGenerator_mulVec_apply, SeedBankCTMCState.sum_univ, seedBankGenerator] at e
    linarith
  eq_d0 := by
    have e : (seedBankGenerator *ᵥ h) .d0 = 0 := congrFun hharm .d0
    simp only [seedBankGenerator_mulVec_apply, SeedBankCTMCState.sum_univ, seedBankGenerator] at e
    linarith
  eq_d1 := by
    have e : (seedBankGenerator *ᵥ h) .d1 = 0 := congrFun hharm .d1
    simp only [seedBankGenerator_mulVec_apply, SeedBankCTMCState.sum_univ, seedBankGenerator] at e
    linarith
  eq_d2 := by
    have e : (seedBankGenerator *ᵥ h) .d2 = 0 := congrFun hharm .d2
    simp only [seedBankGenerator_mulVec_apply, SeedBankCTMCState.sum_univ, seedBankGenerator] at e
    linarith
  eq_x0 := by
    have e : (seedBankGenerator *ᵥ h) .x0 = 0 := congrFun hharm .x0
    simp only [seedBankGenerator_mulVec_apply, SeedBankCTMCState.sum_univ, seedBankGenerator] at e
    linarith
  eq_x1 := by
    have e : (seedBankGenerator *ᵥ h) .x1 = 0 := congrFun hharm .x1
    simp only [seedBankGenerator_mulVec_apply, SeedBankCTMCState.sum_univ, seedBankGenerator] at e
    linarith
  eq_x2 := by
    have e : (seedBankGenerator *ᵥ h) .x2 = 0 := congrFun hharm .x2
    simp only [seedBankGenerator_mulVec_apply, SeedBankCTMCState.sum_univ, seedBankGenerator] at e
    linarith
  eq_x3 := by
    have e : (seedBankGenerator *ᵥ h) .x3 = 0 := congrFun hharm .x3
    simp only [seedBankGenerator_mulVec_apply, SeedBankCTMCState.sum_univ, seedBankGenerator] at e
    linarith
  eq_x4 := by
    have e : (seedBankGenerator *ᵥ h) .x4 = 0 := congrFun hharm .x4
    simp only [seedBankGenerator_mulVec_apply, SeedBankCTMCState.sum_univ, seedBankGenerator] at e
    linarith

theorem seedBankGenerator_harmonic_implies_sol {h : SeedBankCTMCState → ℝ}
    (hharm : seedBankGenerator *ᵥ h = 0) (hbal : h .absBal = 1) (hcat : h .absCat = 0) :
    ∃ sol : SeedBankBalanceSol,
      sol.a0 = h .a0 ∧ sol.a1 = h .a1 ∧ sol.a2 = h .a2 ∧
      sol.d0 = h .d0 ∧ sol.d1 = h .d1 ∧ sol.d2 = h .d2 ∧
      sol.x0 = h .x0 ∧ sol.x1 = h .x1 ∧ sol.x2 = h .x2 ∧
      sol.x3 = h .x3 ∧ sol.x4 = h .x4 :=
  ⟨seedBankSolOfHarmonic hharm hbal hcat,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def seedBankHittingProb : SeedBankCTMCState → ℝ
  | .x0 => 67 / 253
  | .x1 => 67 / 253
  | .x2 => 67 / 253
  | .x3 => 6 / 23
  | .x4 => 7 / 23
  | .a0 => 3 / 11
  | .a1 => 8 / 33
  | .a2 => 1 / 3
  | .d0 => 1 / 3
  | .d1 => 4 / 11
  | .d2 => 17 / 33
  | .absBal => 1
  | .absCat => 0

lemma seedBankHittingProb_harmonic :
    seedBankGenerator *ᵥ seedBankHittingProb = 0 := by
  funext s
  simp only [seedBankGenerator_mulVec_apply, SeedBankCTMCState.sum_univ, seedBankGenerator,
    seedBankHittingProb, Pi.zero_apply]
  cases s <;> norm_num

lemma seedBankHittingProb_bounds (s : SeedBankCTMCState) :
    0 ≤ seedBankHittingProb s ∧ seedBankHittingProb s ≤ 1 := by
  cases s <;> simp only [seedBankHittingProb] <;> constructor <;> norm_num

theorem seedBankCTMC_hittingProb_unique :
    ∃! h : SeedBankCTMCState → ℝ,
      seedBankGenerator *ᵥ h = 0 ∧ h .absBal = 1 ∧ h .absCat = 0 := by
  refine ⟨seedBankHittingProb, ⟨seedBankHittingProb_harmonic, rfl, rfl⟩, ?_⟩
  rintro h ⟨hharm, hbal, hcat⟩
  let hsol := seedBankSolOfHarmonic hharm hbal hcat
  rcases seed_bank_balance_unique hsol with
    ⟨ha0, ha1, ha2, hd0, hd1, hd2, hx0, hx1, hx2, hx3, hx4⟩
  funext s
  cases s with
  | x0 => exact hx0
  | x1 => exact hx1
  | x2 => exact hx2
  | x3 => exact hx3
  | x4 => exact hx4
  | a0 => exact ha0
  | a1 => exact ha1
  | a2 => exact ha2
  | d0 => exact hd0
  | d1 => exact hd1
  | d2 => exact hd2
  | absBal => exact hbal
  | absCat => exact hcat

theorem seedBankCTMC_hittingProb_properties {h : SeedBankCTMCState → ℝ}
    (hharm : seedBankGenerator *ᵥ h = 0) (hbal : h .absBal = 1) (hcat : h .absCat = 0) :
    (∀ s : SeedBankCTMCState, 0 ≤ h s ∧ h s ≤ 1) ∧
    (h .x4 = 7 / 23 ∧ h .x4 ≠ 1 / 3) ∧
    ((h .x0 + 4 * h .x1 + 6 * h .x2 + 4 * h .x3 + h .x4) / 16 = 49 / 184 ∧
      (h .x0 + 4 * h .x1 + 6 * h .x2 + 4 * h .x3 + h .x4) / 16 ≠ 1 / 3) := by
  have heq : h = seedBankHittingProb :=
    seedBankCTMC_hittingProb_unique.unique
      ⟨hharm, hbal, hcat⟩ ⟨seedBankHittingProb_harmonic, rfl, rfl⟩
  let hsol := seedBankSolOfHarmonic hharm hbal hcat
  have hact := seed_bank_pbal_active hsol
  have hstat := seed_bank_pbal_stationary hsol
  have hne := seed_bank_pbal_ne_one_third hsol
  exact ⟨fun s => heq ▸ seedBankHittingProb_bounds s, ⟨hact, hne.1⟩, ⟨hstat, hne.2⟩⟩

def seedBankTreeShapeLaw (s : SeedBankCTMCState) : Law Bool :=
  bernoulliLaw (seedBankHittingProb s)
    (seedBankHittingProb_bounds s).1 (seedBankHittingProb_bounds s).2

lemma seedBankTreeShapeLaw_mass_true (s : SeedBankCTMCState) :
    (seedBankTreeShapeLaw s).mass true = seedBankHittingProb s := rfl

lemma seedBankTreeShapeLaw_mass_false (s : SeedBankCTMCState) :
    (seedBankTreeShapeLaw s).mass false = 1 - seedBankHittingProb s := rfl

def seedBankStationaryTreeShapeLaw : Law Bool :=
  bernoulliLaw (49 / 184) (by norm_num) (by norm_num)

end Rhone.Statistics.FourLineageCoalescentChains
