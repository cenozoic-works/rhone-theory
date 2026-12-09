/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.TwoLocus.MoranMutationCoupling
public import Rhone.MarkovChain.JumpProcesses.WeightedUpdates

/-! # A bounded ancestral potential for neutral Moran mutation -/

@[expose] public section

namespace Rhone.Diffusion

open Finset MarkovChain

variable {N KA KB : ℕ}

noncomputable def moranAncestryPotential (θ : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else θ⁻¹ + 1 - (k : ℝ)⁻¹

theorem moranAncestryPotential_bounds {θ : ℝ} (hθ : 0 < θ) (k : ℕ) :
    0 ≤ moranAncestryPotential θ k ∧ moranAncestryPotential θ k ≤ θ⁻¹ + 1 := by
  by_cases hk : k = 0
  · simp only [moranAncestryPotential, hk, ↓reduceIte, le_refl, true_and]
    positivity
  · simp only [moranAncestryPotential, hk, ↓reduceIte]
    have h1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
    have h2 := one_div_le_one_div_of_le zero_lt_one h1
    have h3 : 0 ≤ (k : ℝ)⁻¹ := by positivity
    constructor
    · simp only [one_div, inv_one] at h2
      linarith [inv_nonneg.mpr hθ.le]
    · linarith

theorem monotone_moranAncestryPotential {θ : ℝ} (hθ : 0 < θ) :
    Monotone (moranAncestryPotential θ) := by
  intro k l hkl
  by_cases hk : k = 0
  · simpa only [moranAncestryPotential, hk, ↓reduceIte] using (moranAncestryPotential_bounds hθ l).1
  have hl : l ≠ 0 := by omega
  have hkn : 0 < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  have hkl' : (k : ℝ) ≤ l := by exact_mod_cast hkl
  have h := one_div_le_one_div_of_le hkn hkl'
  simp only [one_div] at h
  simp only [moranAncestryPotential, hk, hl, ↓reduceIte]
  linarith

private theorem moranAncestryPotential_succ_sub (θ : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    moranAncestryPotential θ (k + 1) - moranAncestryPotential θ k =
      1 / (((k + 1 : ℕ) : ℝ) * k) := by
  have h1 : 0 < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkn : k ≠ 0 := by omega
  simp only [moranAncestryPotential, Nat.add_one_ne_zero, hkn, ↓reduceIte]
  push_cast
  have h2' : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp [h1.ne', h2']
  ring

private theorem sum_moranPredecessors_merge_potential (θ : ℝ)
    (hN : 0 < N) (θA θB : ℝ) {πA : Fin KA → ℝ} {πB : Fin KB → ℝ}
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1)
    (s : Finset (Fin N)) (hs : 2 ≤ s.card) (reset : MoranMutation KA KB → Bool) :
    ∑ k ∈ s, ∑ l ∈ s.erase k, ∑ m,
      ((N : ℝ)⁻¹ * (N : ℝ)⁻¹ * moranMutationWeight N θA θB πA πB m) *
        (moranAncestryPotential θ s.card -
          moranAncestryPotential θ (moranPredecessors s k l (reset m)).card) = 1 / (N : ℝ) ^ 2 := by
  let d := 1 / ((s.card : ℝ) * ((s.card - 1 : ℕ) : ℝ))
  have hDiff {k l : Fin N} (hk : k ∈ s) (hl : l ∈ s.erase k) (m : MoranMutation KA KB) :
      moranAncestryPotential θ s.card -
        moranAncestryPotential θ (moranPredecessors s k l (reset m)).card = d := by
    have h := card_moranPredecessors_merge hk hl (reset m)
    have hk' : (moranPredecessors s k l (reset m)).card = s.card - 1 := by omega
    rw [hk']
    simpa only [d, Nat.sub_add_cancel (show 1 ≤ s.card by omega)] using
      moranAncestryPotential_succ_sub θ (k := s.card - 1) (by omega)
  calc
    _ = (∑ k ∈ s, ∑ _l ∈ s.erase k, ∑ m,
        (N : ℝ)⁻¹ * (N : ℝ)⁻¹ * moranMutationWeight N θA θB πA πB m) * d := by
      simp only [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun l hl =>
        Finset.sum_congr rfl fun m _ => congrArg (_ * ·) (hDiff hk hl m)
    _ = _ := by
      rw [sum_moranSharedUpdate_merge_weights θA θB hπA hπB s]
      have hs1 : 0 < ((s.card : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hs2 : 0 < (((s.card - 1 : ℕ) : ℝ)) := Nat.cast_pos.mpr (by omega)
      have hN' : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
      dsimp only [d]
      field_simp [hN'.ne', hs1.ne', hs2.ne']

private theorem moranAncestryPotential_decrease_of_reset (hN : 0 < N)
    {θA θB θ : ℝ} (hθA : 0 ≤ θA) (hθB : 0 ≤ θB) (hθN : θA + θB ≤ N) (hθ : 0 < θ)
    {πA : Fin KA → ℝ} {πB : Fin KB → ℝ}
    (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1)
    (s : Finset (Fin N)) (hs : s.Nonempty) (reset : MoranMutation KA KB → Bool)
    (I : Finset (MoranMutation KA KB)) (hI : ∀ m ∈ I, reset m = true)
    (hMass : (∑ _k ∈ s, ∑ _l : Fin N, ∑ m ∈ I,
      (N : ℝ)⁻¹ * (N : ℝ)⁻¹ * moranMutationWeight N θA θB πA πB m) =
        (s.card : ℝ) * θ / (N : ℝ) ^ 2) :
    1 / (N : ℝ) ^ 2 ≤ ∑ k : Fin N, ∑ l : Fin N, ∑ m,
      ((N : ℝ)⁻¹ * (N : ℝ)⁻¹ * moranMutationWeight N θA θB πA πB m) *
        (moranAncestryPotential θ s.card -
          moranAncestryPotential θ (moranPredecessors s k l (reset m)).card) := by
  let W (m : MoranMutation KA KB) :=
    (N : ℝ)⁻¹ * (N : ℝ)⁻¹ * moranMutationWeight N θA θB πA πB m
  let D (k l : Fin N) (m : MoranMutation KA KB) := W m *
    (moranAncestryPotential θ s.card -
      moranAncestryPotential θ (moranPredecessors s k l (reset m)).card)
  have hD (k l : Fin N) (m : MoranMutation KA KB) : 0 ≤ D k l m := by
    apply mul_nonneg
    · have h := moranMutationWeight_nonneg hN hθA hθB hθN hπA0 hπB0 m
      unfold W
      positivity
    · exact sub_nonneg.mpr
        (monotone_moranAncestryPotential hθ (card_moranPredecessors_le s k l (reset m)))
  change 1 / (N : ℝ) ^ 2 ≤ ∑ k, ∑ l, ∑ m, D k l m
  have hAll : (∑ k ∈ s, ∑ l, ∑ m, D k l m) ≤ ∑ k, ∑ l, ∑ m, D k l m :=
    Finset.sum_le_sum_of_subset_of_nonneg (subset_univ s)
      (fun k _ _ => sum_nonneg fun l _ => sum_nonneg fun m _ => hD k l m)
  apply le_trans _ hAll
  by_cases hMany : 2 ≤ s.card
  · rw [← sum_moranPredecessors_merge_potential θ hN θA θB hπA hπB s hMany reset]
    exact Finset.sum_le_sum fun k _ =>
      Finset.sum_le_sum_of_subset_of_nonneg (subset_univ (s.erase k))
        (fun l _ _ => sum_nonneg fun m _ => hD k l m)
  · have hs1 : s.card = 1 := by have := Finset.card_pos.mpr hs; omega
    have hSelected : (∑ k ∈ s, ∑ l, ∑ m ∈ I, D k l m) ≤ ∑ k ∈ s, ∑ l, ∑ m, D k l m :=
      Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ =>
        Finset.sum_le_sum_of_subset_of_nonneg (subset_univ I) (fun m _ _ => hD k l m)
    apply le_trans _ hSelected
    have hDiff {k l : Fin N} {m : MoranMutation KA KB} (hk : k ∈ s) (hm : m ∈ I) :
        D k l m = W m * θ⁻¹ := by
      have hn := card_moranPredecessors_reset hk l
      have hz : (moranPredecessors s k l true).card = 0 := by omega
      simp only [D, hI m hm, hz, hs1, moranAncestryPotential, one_ne_zero, ↓reduceIte,
        Nat.cast_one, inv_one, add_sub_cancel_right, sub_zero]
    have hR : (∑ k ∈ s, ∑ l, ∑ m ∈ I, D k l m) =
        (∑ _k ∈ s, ∑ _l : Fin N, ∑ m ∈ I, W m) * θ⁻¹ := by
      simp only [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun l _ =>
        Finset.sum_congr rfl fun m hm => hDiff hk hm
    rw [hR, show (∑ _k ∈ s, ∑ _l : Fin N, ∑ m ∈ I, W m) = _ from hMass,
      hs1, Nat.cast_one, one_mul]
    have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    field_simp [hNr, hθ.ne']
    exact le_rfl

theorem moranAncestryPotential_A_expected_decrease (hN : 0 < N) {θA θB : ℝ}
    (hθA : 0 < θA) (hθB : 0 ≤ θB) (hθN : θA + θB ≤ N)
    {πA : Fin KA → ℝ} {πB : Fin KB → ℝ}
    (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1)
    (s : Finset (Fin N)) (hs : s.Nonempty) :
    1 / (N : ℝ) ^ 2 ≤ ∑ k : Fin N, ∑ l : Fin N, ∑ m,
      ((N : ℝ)⁻¹ * (N : ℝ)⁻¹ * moranMutationWeight N θA θB πA πB m) *
        (moranAncestryPotential θA s.card -
          moranAncestryPotential θA (moranPredecessors s k l (moranMutationA m).isSome).card) := by
  let f (i : Fin KA) : MoranMutation KA KB := some (.inl i)
  let I := univ.image f
  have hfi : Function.Injective f := fun _ _ h => Sum.inl.inj (Option.some.inj h)
  apply moranAncestryPotential_decrease_of_reset hN hθA.le hθB hθN hθA hπA0 hπB0 hπA hπB
    s hs (fun m => (moranMutationA m).isSome) I
  · intro m hm
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hm
    rfl
  · simp only [I, Finset.sum_image (fun i _ j _ h => hfi h), f]
    exact sum_moranSharedUpdate_resetA_weights hN θA θB πB hπA s

theorem moranAncestryPotential_B_expected_decrease (hN : 0 < N) {θA θB : ℝ}
    (hθA : 0 ≤ θA) (hθB : 0 < θB) (hθN : θA + θB ≤ N)
    {πA : Fin KA → ℝ} {πB : Fin KB → ℝ}
    (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1)
    (s : Finset (Fin N)) (hs : s.Nonempty) :
    1 / (N : ℝ) ^ 2 ≤ ∑ k : Fin N, ∑ l : Fin N, ∑ m,
      ((N : ℝ)⁻¹ * (N : ℝ)⁻¹ * moranMutationWeight N θA θB πA πB m) *
        (moranAncestryPotential θB s.card -
          moranAncestryPotential θB (moranPredecessors s k l (moranMutationB m).isSome).card) := by
  let f (j : Fin KB) : MoranMutation KA KB := some (.inr j)
  let I := univ.image f
  have hfi : Function.Injective f := fun _ _ h => Sum.inr.inj (Option.some.inj h)
  apply moranAncestryPotential_decrease_of_reset hN hθA hθB.le hθN hθB hπA0 hπB0 hπA hπB
    s hs (fun m => (moranMutationB m).isSome) I
  · intro m hm
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hm
    rfl
  · simp only [I, Finset.sum_image (fun i _ j _ h => hfi h), f]
    exact sum_moranSharedUpdate_resetB_weights hN θA θB πA hπB s

abbrev MoranUpdateLabel (N KA KB : ℕ) := Fin N × Fin N × MoranMutation KA KB

noncomputable def moranUpdateLabelWeight (N : ℕ) (θA θB : ℝ) (πA : Fin KA → ℝ)
    (πB : Fin KB → ℝ) (e : MoranUpdateLabel N KA KB) : ℝ :=
  (N : ℝ)⁻¹ * (N : ℝ)⁻¹ * moranMutationWeight N θA θB πA πB e.2.2

theorem moranUpdateLabelWeight_nonneg (hN : 0 < N) {θA θB : ℝ}
    (hθA : 0 ≤ θA) (hθB : 0 ≤ θB) (hθN : θA + θB ≤ N)
    {πA : Fin KA → ℝ} {πB : Fin KB → ℝ}
    (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j) (e : MoranUpdateLabel N KA KB) :
    0 ≤ moranUpdateLabelWeight N θA θB πA πB e := by
  have h := moranMutationWeight_nonneg hN hθA hθB hθN hπA0 hπB0 e.2.2
  unfold moranUpdateLabelWeight
  positivity

theorem sum_moranUpdateLabelWeight (hN : 0 < N) (θA θB : ℝ)
    {πA : Fin KA → ℝ} {πB : Fin KB → ℝ}
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1) :
    ∑ e, moranUpdateLabelWeight N θA θB πA πB e = 1 := by
  simp only [Fintype.sum_prod_type, moranUpdateLabelWeight, ← Finset.mul_sum,
    sum_moranMutationWeight N θA θB hπA hπB, mul_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  field_simp

noncomputable def moranDependencyChain (hN : 0 < N) {θA θB : ℝ}
    (hθA : 0 ≤ θA) (hθB : 0 ≤ θB) (hθN : θA + θB ≤ N)
    {πA : Fin KA → ℝ} {πB : Fin KB → ℝ}
    (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1)
    (reset : MoranMutation KA KB → Bool) : FinChain (Finset (Fin N)) :=
  FinChain.ofWeightedUpdate (moranUpdateLabelWeight N θA θB πA πB)
    (moranUpdateLabelWeight_nonneg hN hθA hθB hθN hπA0 hπB0)
    (sum_moranUpdateLabelWeight hN θA θB hπA hπB)
    (fun s e => moranPredecessors s e.1 e.2.1 (reset e.2.2))

private theorem moranDependencyChain_expected_nonempty_le_of_decrease (hN : 0 < N)
    {θA θB θ : ℝ} (hθA : 0 ≤ θA) (hθB : 0 ≤ θB) (hθN : θA + θB ≤ N) (hθ : 0 < θ)
    {πA : Fin KA → ℝ} {πB : Fin KB → ℝ}
    (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1)
    (reset : MoranMutation KA KB → Bool)
    (hDecrease : ∀ s : Finset (Fin N), s.Nonempty →
      1 / (N : ℝ) ^ 2 ≤ ∑ e : MoranUpdateLabel N KA KB, moranUpdateLabelWeight N θA θB πA πB e *
        (moranAncestryPotential θ s.card -
          moranAncestryPotential θ (moranPredecessors s e.1 e.2.1 (reset e.2.2)).card))
    (m : ℕ) (s : Finset (Fin N)) :
    (m : ℝ) * (1 / (N : ℝ) ^ 2) *
      (moranDependencyChain hN hθA hθB hθN hπA0 hπB0 hπA hπB reset).expectN m
        (fun u => if u.Nonempty then 1 else 0) s ≤ θ⁻¹ + 1 := by
  let C := moranDependencyChain hN hθA hθB hθN hπA0 hπB0 hπA hπB reset
  let V (s : Finset (Fin N)) := moranAncestryPotential θ s.card
  let I (s : Finset (Fin N)) : ℝ := if s.Nonempty then 1 else 0
  let W := moranUpdateLabelWeight N θA θB πA πB
  let step (s : Finset (Fin N)) (e : MoranUpdateLabel N KA KB) :=
    moranPredecessors s e.1 e.2.1 (reset e.2.2)
  have hExp (f : Finset (Fin N) → ℝ) (x : Finset (Fin N)) :
      C.expect f x = ∑ e, W e * f (step x e) :=
    FinChain.expect_ofWeightedUpdate _ _ _ _ _ _
  have hW : ∑ e, W e = 1 := sum_moranUpdateLabelWeight hN θA θB hπA hπB
  have hW0 : ∀ e, 0 ≤ W e := moranUpdateLabelWeight_nonneg hN hθA hθB hθN hπA0 hπB0
  have hEmpty (e : MoranUpdateLabel N KA KB) : step ∅ e = ∅ := by
    simp [step, moranPredecessors]
  have hI (x : Finset (Fin N)) : C.expect I x ≤ I x := by
    rw [hExp, ← one_mul (I x), ← hW, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro e _
    apply mul_le_mul_of_nonneg_left _ (hW0 e)
    by_cases hx : x.Nonempty
    · unfold I
      rw [ite_eq_left hx]
      split_ifs <;> norm_num
    · rw [Finset.not_nonempty_iff_eq_empty.mp hx, hEmpty]
  have hV (x : Finset (Fin N)) : C.expect V x + (1 / (N : ℝ) ^ 2) * I x ≤ V x := by
    by_cases hx : x.Nonempty
    · have h := hDecrease x hx
      change 1 / (N : ℝ) ^ 2 ≤ ∑ e, W e * (V x - V (step x e)) at h
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hW, one_mul] at h
      rw [hExp, show I x = 1 from ite_eq_left hx, mul_one]
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hx, hExp]
      simp only [hEmpty, V, card_empty, moranAncestryPotential, ↓reduceIte,
        mul_zero, sum_const_zero,
        I, Finset.not_nonempty_empty, zero_add, le_refl]
  exact (C.mul_expectN_le_of_subinvariant_potential V I (by positivity)
    (fun x => (moranAncestryPotential_bounds hθ x.card).1) hI hV s m).trans
      (moranAncestryPotential_bounds hθ s.card).2

theorem moranDependencyChain_A_expected_nonempty_le (hN : 0 < N) {θA θB : ℝ}
    (hθA : 0 < θA) (hθB : 0 ≤ θB) (hθN : θA + θB ≤ N)
    {πA : Fin KA → ℝ} {πB : Fin KB → ℝ}
    (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1)
    (m : ℕ) (s : Finset (Fin N)) :
    (m : ℝ) * (1 / (N : ℝ) ^ 2) *
      (moranDependencyChain hN hθA.le hθB hθN hπA0 hπB0 hπA hπB
        (fun a => (moranMutationA a).isSome)).expectN m
        (fun u => if u.Nonempty then 1 else 0) s ≤ θA⁻¹ + 1 := by
  apply moranDependencyChain_expected_nonempty_le_of_decrease hN hθA.le hθB hθN hθA
    hπA0 hπB0 hπA hπB
  intro u hu
  simp only [Fintype.sum_prod_type, moranUpdateLabelWeight]
  exact moranAncestryPotential_A_expected_decrease hN hθA hθB hθN hπA0 hπB0 hπA hπB u hu

theorem moranDependencyChain_B_expected_nonempty_le (hN : 0 < N) {θA θB : ℝ}
    (hθA : 0 ≤ θA) (hθB : 0 < θB) (hθN : θA + θB ≤ N)
    {πA : Fin KA → ℝ} {πB : Fin KB → ℝ}
    (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1)
    (m : ℕ) (s : Finset (Fin N)) :
    (m : ℝ) * (1 / (N : ℝ) ^ 2) *
      (moranDependencyChain hN hθA hθB.le hθN hπA0 hπB0 hπA hπB
        (fun a => (moranMutationB a).isSome)).expectN m
        (fun u => if u.Nonempty then 1 else 0) s ≤ θB⁻¹ + 1 := by
  apply moranDependencyChain_expected_nonempty_le_of_decrease hN hθA hθB.le hθN hθB
    hπA0 hπB0 hπA hπB
  intro u hu
  simp only [Fintype.sum_prod_type, moranUpdateLabelWeight]
  exact moranAncestryPotential_B_expected_decrease hN hθA hθB hθN hπA0 hπB0 hπA hπB u hu

end Rhone.Diffusion
