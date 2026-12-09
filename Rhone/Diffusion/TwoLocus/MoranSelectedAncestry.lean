/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.TwoLocus.MoranSelectedTrace
public import Rhone.MarkovChain.BoundedBranchingDrift

/-! # Ancestral birth and collapse estimates for selected Moran updates -/

@[expose] public section

namespace Rhone.Diffusion

open Finset MarkovChain

variable {N KA KB : ℕ}

def moranAncestrySize (a : MoranAncestryTrace N KA KB) : ℕ := a.activeA.card + a.activeB.card

theorem moranAncestrySize_recombiningTracePrepend_le (a : MoranAncestryTrace N KA KB)
    (e : MoranRecombiningLabel N KA KB) :
    moranAncestrySize (moranRecombiningTracePrepend a e) ≤ moranAncestrySize a := by
  exact add_le_add (card_moranPredecessors_le _ _ _ _) (card_moranPredecessors_le _ _ _ _)

theorem moranAncestrySize_selectedTracePrepend_of_inactive (i₀ : Fin KA) (σ : ℝ)
    (a : MoranAncestryTrace N KA KB) {k : Fin N} (l r : Fin N)
    (hk : k ∉ a.activeA ∪ a.activeB) :
    moranAncestrySize (moranSelectedTracePrepend i₀ σ a k l r) = moranAncestrySize a := by
  have hB : k ∉ a.activeB := fun hf => hk (mem_union_right _ hf)
  simp only [moranAncestrySize, moranSelectedTracePrepend, moranSelectedPredecessorsA,
    moranSelectedPredecessorsB, ite_eq_right hk, ite_eq_right hB]

theorem moranAncestrySize_selectedLabelTrace_le (i₀ : Fin KA) (σ : ℝ)
    (a : MoranAncestryTrace N KA KB) (e : MoranSelectedLabel N KA KB) :
    moranAncestrySize (moranSelectedLabelTrace i₀ σ a e) ≤ moranAncestrySize a + 3 := by
  rcases e with e | ⟨k, l, r⟩
  · exact (moranAncestrySize_recombiningTracePrepend_le a e).trans (Nat.le_add_right _ _)
  · exact moranSelectedPredecessors_card_add_le a.activeA a.activeB k l r

theorem moranAncestrySize_selectedLabelTrace_zero (i₀ : Fin KA) (σ : ℝ)
    {a : MoranAncestryTrace N KA KB} (ha : moranAncestrySize a = 0)
    (e : MoranSelectedLabel N KA KB) :
    moranAncestrySize (moranSelectedLabelTrace i₀ σ a e) = 0 := by
  rcases e with e | ⟨k, l, r⟩
  · exact Nat.eq_zero_of_le_zero ((moranAncestrySize_recombiningTracePrepend_le a e).trans_eq ha)
  · have hA : a.activeA = ∅ := card_eq_zero.mp (by
      change a.activeA.card + a.activeB.card = 0 at ha
      omega)
    have hB : a.activeB = ∅ := card_eq_zero.mp (by
      change a.activeA.card + a.activeB.card = 0 at ha
      omega)
    exact (moranAncestrySize_selectedTracePrepend_of_inactive i₀ σ a l r
      (by simp [hA, hB])).trans ha

variable (hN : 0 < N) {θA θB ρ : ℝ} (σ : ℝ)
variable (hθA : 0 ≤ θA) (hθB : 0 ≤ θB) (hρ : 0 ≤ ρ) (hNθ : θA + θB + ρ + |σ| ≤ N)
variable {πA : Fin KA → ℝ} {πB : Fin KB → ℝ}
variable (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
variable (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1) (i₀ : Fin KA)

theorem moranSelectedTraceChain_birth_probability_le (a : MoranAncestryTrace N KA KB) :
    (moranSelectedTraceChain hN σ hθA hθB hρ hNθ hπA0 hπB0 hπA hπB i₀).expect
      (fun b => if moranAncestrySize a < moranAncestrySize b then 1 else 0) a ≤
        ((N : ℝ)^2)⁻¹ * (|σ| * (moranAncestrySize a : ℝ)) := by
  classical
  let w := moranSelectedLabelWeight N θA θB ρ σ πA πB
  let S := a.activeA ∪ a.activeB
  rw [moranSelectedTraceChain, FinChain.expect_ofWeightedUpdate, Fintype.sum_sum_type]
  have hn (e : MoranRecombiningLabel N KA KB) :
      w (.inl e) * (if moranAncestrySize a <
        moranAncestrySize (moranSelectedLabelTrace i₀ σ a (.inl e)) then 1 else 0) = 0 := by
    exact mul_eq_zero_of_right _ (ite_eq_right (not_lt_of_ge
      (moranAncestrySize_recombiningTracePrepend_le a e)))
  change (∑ e : MoranRecombiningLabel N KA KB, w (.inl e) * (if moranAncestrySize a <
    moranAncestrySize (moranSelectedLabelTrace i₀ σ a (.inl e)) then 1 else 0)) + _ ≤ _
  simp only [hn, sum_const_zero, zero_add]
  calc
    _ ≤ ∑ e : Fin N × Fin N × Fin N, moranSelectedBranchWeight N σ *
          (if e.1 ∈ S then 1 else 0) := by
      apply sum_le_sum
      rintro ⟨k, l, r⟩ _
      have hw : 0 ≤ moranSelectedBranchWeight N σ := by
        unfold moranSelectedBranchWeight
        positivity
      apply mul_le_mul_of_nonneg_left _ hw
      by_cases hk : k ∈ S
      · simp only [ite_eq_left hk]
        split_ifs <;> norm_num
      · simp only [ite_eq_right hk, moranSelectedLabelTrace,
          moranAncestrySize_selectedTracePrepend_of_inactive i₀ σ a l r hk, lt_self_iff_false,
          ↓reduceIte, le_refl]
    _ = ∑ k : Fin N, (N : ℝ)⁻¹ * (|σ| / N) * (if k ∈ S then 1 else 0) := by
      simpa only [Fintype.sum_prod_type] using
        sum_moranSelectedBranchWeight_death hN σ (fun k => if k ∈ S then 1 else 0)
    _ = ((N : ℝ)^2)⁻¹ * (|σ| * (S.card : ℝ)) := by
      simp only [mul_ite, mul_one, mul_zero, ← sum_filter, filter_mem_eq_inter, univ_inter,
        sum_const, nsmul_eq_mul, div_eq_mul_inv, pow_two, mul_inv]
      ring
    _ ≤ _ := by
      have hk : (S.card : ℝ) ≤ (moranAncestrySize a : ℝ) := by
        exact_mod_cast card_union_le (s := a.activeA) (t := a.activeB)
      gcongr

noncomputable def moranMergeCredit (s : Finset (Fin N)) (k l : Fin N) : ℝ :=
  if k ∈ s ∧ l ∈ s.erase k then 1 / 2 else 0

noncomputable def moranNeutralCollapseCredit (a : MoranAncestryTrace N KA KB) :
    MoranRecombiningLabel N KA KB → ℝ
  | .inl (k, l, none) => moranMergeCredit a.activeA k l + moranMergeCredit a.activeB k l
  | .inl (k, _, some (.inl _)) => if k ∈ a.activeA then 1 else 0
  | .inl (k, _, some (.inr _)) => if k ∈ a.activeB then 1 else 0
  | .inr _ => 0

theorem moranNeutralCollapseCredit_le (a : MoranAncestryTrace N KA KB)
    (e : MoranRecombiningLabel N KA KB) :
    moranNeutralCollapseCredit a e ≤
      if moranAncestrySize (moranRecombiningTracePrepend a e) < moranAncestrySize a
      then 1 else 0 := by
  rcases e with (⟨k, l, _ | (i | j)⟩ | ⟨k, l, r⟩)
  · have hA := card_moranPredecessors_le a.activeA k l false
    have hB := card_moranPredecessors_le a.activeB k l false
    change moranMergeCredit a.activeA k l + moranMergeCredit a.activeB k l ≤
      if (moranPredecessors a.activeA k l false).card +
        (moranPredecessors a.activeB k l false).card < a.activeA.card + a.activeB.card
      then 1 else 0
    have hmergeA (h : k ∈ a.activeA ∧ l ∈ a.activeA.erase k) :
        (moranPredecessors a.activeA k l false).card +
          (moranPredecessors a.activeB k l false).card < a.activeA.card + a.activeB.card := by
      have hh := card_moranPredecessors_merge h.1 h.2 false
      omega
    have hmergeB (h : k ∈ a.activeB ∧ l ∈ a.activeB.erase k) :
        (moranPredecessors a.activeA k l false).card +
          (moranPredecessors a.activeB k l false).card < a.activeA.card + a.activeB.card := by
      have hh := card_moranPredecessors_merge h.1 h.2 false
      omega
    by_cases ha : k ∈ a.activeA ∧ l ∈ a.activeA.erase k <;>
      by_cases hb : k ∈ a.activeB ∧ l ∈ a.activeB.erase k
    · simp only [moranMergeCredit, ite_eq_left ha, ite_eq_left hb, ite_eq_left (hmergeA ha)]
      norm_num
    · simp only [moranMergeCredit, ite_eq_left ha, ite_eq_right hb, ite_eq_left (hmergeA ha)]
      norm_num
    · simp only [moranMergeCredit, ite_eq_right ha, ite_eq_left hb, ite_eq_left (hmergeB hb)]
      norm_num
    · simp only [moranMergeCredit, ite_eq_right ha, ite_eq_right hb, add_zero]
      split_ifs <;> norm_num
  · change (if k ∈ a.activeA then 1 else 0) ≤
      if (moranPredecessors a.activeA k l true).card +
        (moranPredecessors a.activeB k l false).card < a.activeA.card + a.activeB.card
      then 1 else 0
    by_cases hk : k ∈ a.activeA
    · have hA := card_moranPredecessors_reset hk l
      have hB := card_moranPredecessors_le a.activeB k l false
      rw [ite_eq_left hk, ite_eq_left (by omega)]
    · simp only [ite_eq_right hk]
      split_ifs <;> norm_num
  · change (if k ∈ a.activeB then 1 else 0) ≤
      if (moranPredecessors a.activeA k l false).card +
        (moranPredecessors a.activeB k l true).card < a.activeA.card + a.activeB.card
      then 1 else 0
    by_cases hk : k ∈ a.activeB
    · have hA := card_moranPredecessors_le a.activeA k l false
      have hB := card_moranPredecessors_reset hk l
      rw [ite_eq_left hk, ite_eq_left (by omega)]
    · simp only [ite_eq_right hk]
      split_ifs <;> norm_num
  · change (0 : ℝ) ≤ if _ then 1 else 0
    split_ifs <;> norm_num

private theorem sum_moranMergeCredit (s : Finset (Fin N)) (v : ℝ) :
    (∑ k : Fin N, ∑ l : Fin N, v * moranMergeCredit s k l) =
      (s.card : ℝ) * ((s.card - 1 : ℕ) : ℝ) * (v / 2) := by
  have h (k : Fin N) : (∑ l : Fin N, v * moranMergeCredit s k l) =
      if k ∈ s then ((s.card - 1 : ℕ) : ℝ) * (v / 2) else 0 := by
    by_cases hk : k ∈ s
    · simp only [moranMergeCredit, hk, true_and, ↓reduceIte, mul_ite, mul_zero, ← sum_filter,
        filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, card_erase_of_mem hk]
      ring
    · simp [moranMergeCredit, hk]
  simp only [h, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
  ring

theorem moranSelected_copyWeight (θA θB ρ σ : ℝ) (πA : Fin KA → ℝ) (πB : Fin KB → ℝ)
    (k l : Fin N) :
    moranSelectedLabelWeight N θA θB ρ σ πA πB (.inl (.inl (k, l, none))) =
      ((N : ℝ)^2)⁻¹ * (1 - (θA + θB + ρ + |σ|) / (N : ℝ)) := by
  simp only [moranSelectedLabelWeight, moranOrdinaryCopy, moranRecombiningWeight,
    moranMutationWeight, ↓reduceIte, div_eq_mul_inv, pow_two, mul_inv]
  ring

theorem sum_moranSelected_collapseCredit (hN : 0 < N) (θA θB ρ σ : ℝ)
    {πA : Fin KA → ℝ} {πB : Fin KB → ℝ}
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1) (a : MoranAncestryTrace N KA KB) :
    let q := 1 - (θA + θB + ρ + |σ|) / (N : ℝ)
    let kA := a.activeA.card
    let kB := a.activeB.card
    (∑ e, moranSelectedLabelWeight N θA θB ρ σ πA πB (.inl e) * moranNeutralCollapseCredit a e) =
      ((N : ℝ)^2)⁻¹ * ((kA : ℝ) * θA + (kB : ℝ) * θB +
        q / 2 * ((kA : ℝ) * ((kA - 1 : ℕ) : ℝ) + (kB : ℝ) * ((kB - 1 : ℕ) : ℝ))) := by
  intro q kA kB
  let W := moranSelectedLabelWeight N θA θB ρ σ πA πB
  let M := moranMutationWeight N θA θB πA πB
  have hC (k l : Fin N) : W (.inl (.inl (k, l, none))) = ((N : ℝ)^2)⁻¹ * q :=
    moranSelected_copyWeight θA θB ρ σ πA πB k l
  have hR (k l : Fin N) (j : Fin KA ⊕ Fin KB) :
      W (.inl (.inl (k, l, some j))) = (N : ℝ)⁻¹ * (N : ℝ)⁻¹ * M (some j) := by
    simp only [W, moranSelectedLabelWeight, moranOrdinaryCopy, moranRecombiningWeight,
      Bool.false_eq_true, Option.some_ne_none, ↓reduceIte, sub_zero, M]
  have hRA : (∑ k : Fin N, ∑ l : Fin N, ∑ i : Fin KA,
      (N : ℝ)⁻¹ * (N : ℝ)⁻¹ * M (some (.inl i)) * (if k ∈ a.activeA then 1 else 0)) =
      (kA : ℝ) * θA / (N : ℝ)^2 := by
    simp only [mul_ite, mul_one, mul_zero, sum_ite_irrel, sum_const_zero, ← sum_filter,
      filter_mem_eq_inter, univ_inter]
    exact sum_moranSharedUpdate_resetA_weights hN θA θB πB hπA _
  have hRB : (∑ k : Fin N, ∑ l : Fin N, ∑ j : Fin KB,
      (N : ℝ)⁻¹ * (N : ℝ)⁻¹ * M (some (.inr j)) * (if k ∈ a.activeB then 1 else 0)) =
      (kB : ℝ) * θB / (N : ℝ)^2 := by
    simp only [mul_ite, mul_one, mul_zero, sum_ite_irrel, sum_const_zero, ← sum_filter,
      filter_mem_eq_inter, univ_inter]
    exact sum_moranSharedUpdate_resetB_weights hN θA θB πA hπB _
  change (∑ e, W (.inl e) * moranNeutralCollapseCredit a e) = _
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_option,
    moranNeutralCollapseCredit, mul_zero, sum_const_zero, add_zero, hC, hR, mul_add,
    sum_add_distrib]
  rw [hRA, hRB, sum_moranMergeCredit, sum_moranMergeCredit]
  dsimp only [kA, kB]
  ring

private theorem cast_mul_pred (k : ℕ) :
    (k : ℝ) * ((k - 1 : ℕ) : ℝ) = (k : ℝ)^2 - (k : ℝ) := by
  by_cases hk : k = 0
  · simp [hk]
  · rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hk)]
    push_cast
    ring

theorem moranSelectedTraceChain_death_probability_ge
    (hNlarge : 2 * (θA + θB + ρ + |σ|) ≤ (N : ℝ)) (a : MoranAncestryTrace N KA KB) :
    ((N : ℝ)^2)⁻¹ * ancestryDeathBound (min θA θB) (moranAncestrySize a) ≤
      (moranSelectedTraceChain hN σ hθA hθB hρ hNθ hπA0 hπB0 hπA hπB i₀).expect
        (fun b => if moranAncestrySize b < moranAncestrySize a then 1 else 0) a := by
  classical
  let q := 1 - (θA + θB + ρ + |σ|) / (N : ℝ)
  let kA := a.activeA.card
  let kB := a.activeB.card
  let M := (kA : ℝ) * ((kA - 1 : ℕ) : ℝ) + (kB : ℝ) * ((kB - 1 : ℕ) : ℝ)
  have hq : 1 / 2 ≤ q := by
    have hD : (θA + θB + ρ + |σ|) / (N : ℝ) ≤ 1 / 2 := by
      apply (div_le_iff₀ (show (0 : ℝ) < N by exact_mod_cast hN)).2
      linarith
    dsimp only [q]
    linarith
  have hM0 : 0 ≤ M := by dsimp only [M]; positivity
  have hM : max 0 (((moranAncestrySize a : ℕ) : ℝ)^2 / 2 - (moranAncestrySize a : ℝ)) ≤ M := by
    apply max_le hM0
    change (((kA + kB : ℕ) : ℝ)^2 / 2 - ((kA + kB : ℕ) : ℝ)) ≤ M
    unfold M
    rw [cast_mul_pred, cast_mul_pred]
    push_cast
    nlinarith [sq_nonneg ((kA : ℝ) - (kB : ℝ))]
  have hmut : min θA θB * (moranAncestrySize a : ℝ) ≤ (kA : ℝ) * θA + (kB : ℝ) * θB := by
    have hA := mul_le_mul_of_nonneg_right (min_le_left θA θB) (show (0 : ℝ) ≤ kA by positivity)
    have hB := mul_le_mul_of_nonneg_right (min_le_right θA θB) (show (0 : ℝ) ≤ kB by positivity)
    change min θA θB * ((kA + kB : ℕ) : ℝ) ≤ _
    push_cast
    linarith
  have hco :
      max 0 (((moranAncestrySize a : ℕ) : ℝ)^2 / 2 - (moranAncestrySize a : ℝ)) / 4 ≤ q / 2 * M :=
    calc
      _ ≤ M / 4 := div_le_div_of_nonneg_right hM (by norm_num)
      _ ≤ _ := by
        have hh : (1 / 4 : ℝ) ≤ q / 2 := by linarith
        have h := mul_le_mul_of_nonneg_right hh hM0
        linarith
  have hCred := sum_moranSelected_collapseCredit hN θA θB ρ σ hπA hπB a
  rw [moranSelectedTraceChain, FinChain.expect_ofWeightedUpdate, Fintype.sum_sum_type]
  calc
    _ ≤ ((N : ℝ)^2)⁻¹ * ((kA : ℝ) * θA + (kB : ℝ) * θB + q / 2 * M) :=
      mul_le_mul_of_nonneg_left (add_le_add hmut hco) (by positivity)
    _ = ∑ e, moranSelectedLabelWeight N θA θB ρ σ πA πB (.inl e) *
        moranNeutralCollapseCredit a e := hCred.symm
    _ ≤ _ := by
      apply le_add_of_le_of_nonneg
      · apply sum_le_sum
        intro e _
        exact mul_le_mul_of_nonneg_left (moranNeutralCollapseCredit_le a e)
          (moranSelectedLabelWeight_nonneg hN hθA hθB hρ hNθ hπA0 hπB0 _)
      · apply sum_nonneg
        intro e _
        exact mul_nonneg (moranSelectedLabelWeight_nonneg hN hθA hθB hρ hNθ hπA0 hπB0 _)
          (by split_ifs <;> norm_num)

noncomputable def moranSelectedAncestryBound (θA θB σ : ℝ) : ℝ :=
  let θ := min θA θB
  let K := max 4 ⌈192 * |σ|⌉₊
  max 64 (2 * (K : ℝ) / θ) * max 1 (6 * |σ| / θ) ^ K

theorem moranSelectedAncestryBound_pos (θA θB σ : ℝ) :
    0 < moranSelectedAncestryBound θA θB σ := by
  unfold moranSelectedAncestryBound
  positivity

theorem moranSelectedTraceChain_ancestry_bound
    {θA θB ρ : ℝ} (hA : 0 < θA) (hB : 0 < θB) (hρ : 0 ≤ ρ) (σ : ℝ)
    {πA : Fin KA → ℝ} {πB : Fin KB → ℝ}
    (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1) (i₀ : Fin KA) :
    ∀ {N : ℕ} (hN : 0 < N)
      (hNθ : θA + θB + ρ + |σ| ≤ (N : ℝ)),
      2 * (θA + θB + ρ + |σ|) ≤ (N : ℝ) → ∀ (m : ℕ) (a : MoranAncestryTrace N KA KB),
      (m : ℝ) * ((N : ℝ)^2)⁻¹ *
        (moranSelectedTraceChain hN σ hA.le hB.le hρ hNθ hπA0 hπB0 hπA hπB i₀).expectN m
          (fun b => if 0 < moranAncestrySize b then 1 else 0) a ≤
        moranSelectedAncestryBound θA θB σ := by
  classical
  let θ := min θA θB
  have hθ : 0 < θ := lt_min hA hB
  let K := max 4 ⌈192 * |σ|⌉₊
  have hK : 4 ≤ K := le_max_left _ _
  have hKσ : 192 * |σ| ≤ (K : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 4 ⌈192 * |σ|⌉₊)
  let A := max 64 (2 * (K : ℝ) / θ)
  have hA64 : 64 ≤ A := le_max_left _ _
  let B := max 1 (6 * |σ| / θ)
  have hB1 : 1 ≤ B := le_max_left _ _
  intro N hN hNθ hNlarge m a
  let T := moranSelectedTraceChain hN σ hA.le hB.le hρ hNθ hπA0 hπB0 hπA hπB i₀
  have hAθ : 2 * (K : ℝ) ≤ θ * A := by
    calc
      _ ≤ A * θ := (div_le_iff₀ hθ).1 (le_max_right _ _)
      _ = _ := mul_comm _ _
  have hBθ : 6 * |σ| ≤ θ * B := by
    calc
      _ ≤ B * θ := (div_le_iff₀ hθ).1 (le_max_right _ _)
      _ = _ := mul_comm _ _
  have hsupp (a b : MoranAncestryTrace N KA KB) (h : 0 < T.P a b) :
      ∃ e : MoranSelectedLabel N KA KB, moranSelectedLabelTrace i₀ σ a e = b := by
    by_contra! hn
    change 0 < ∑ e : MoranSelectedLabel N KA KB, moranSelectedLabelWeight N θA θB ρ σ πA πB e *
      if moranSelectedLabelTrace i₀ σ a e = b then 1 else 0 at h
    simp [hn] at h
  have h0 (a b : MoranAncestryTrace N KA KB) (h : 0 < T.P a b)
      (hz : moranAncestrySize a = 0) : moranAncestrySize b = 0 := by
    obtain ⟨e, rfl⟩ := hsupp a b h
    exact moranAncestrySize_selectedLabelTrace_zero i₀ σ hz e
  have hjump (a b : MoranAncestryTrace N KA KB) (h : 0 < T.P a b) :
      moranAncestrySize b ≤ moranAncestrySize a + 3 := by
    obtain ⟨e, rfl⟩ := hsupp a b h
    exact moranAncestrySize_selectedLabelTrace_le i₀ σ a e
  have hN2 : 0 < (N : ℝ)^2 := by
    have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    positivity
  change _ ≤ A * B ^ K
  exact T.mul_expectN_le_of_ancestry_transitions moranAncestrySize hθ (abs_nonneg σ) hN2
    hK hKσ hA64 hAθ hB1 hBθ h0 hjump
    (fun a _ => moranSelectedTraceChain_death_probability_ge
      hN σ hA.le hB.le hρ hNθ hπA0 hπB0 hπA hπB i₀ hNlarge a)
    (fun a _ => moranSelectedTraceChain_birth_probability_le
      hN σ hA.le hB.le hρ hNθ hπA0 hπB0 hπA hπB i₀ a) m a

theorem exists_moranSelectedTraceChain_ancestry_bound
    {θA θB ρ : ℝ} (hA : 0 < θA) (hB : 0 < θB) (hρ : 0 ≤ ρ) (σ : ℝ)
    {πA : Fin KA → ℝ} {πB : Fin KB → ℝ}
    (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1) (i₀ : Fin KA) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} (hN : 0 < N)
      (hNθ : θA + θB + ρ + |σ| ≤ (N : ℝ)),
      2 * (θA + θB + ρ + |σ|) ≤ (N : ℝ) → ∀ (m : ℕ) (a : MoranAncestryTrace N KA KB),
      (m : ℝ) * ((N : ℝ)^2)⁻¹ *
        (moranSelectedTraceChain hN σ hA.le hB.le hρ hNθ hπA0 hπB0 hπA hπB i₀).expectN m
          (fun b => if 0 < moranAncestrySize b then 1 else 0) a ≤ C := by
  exact ⟨_, moranSelectedAncestryBound_pos θA θB σ,
    moranSelectedTraceChain_ancestry_bound hA hB hρ σ hπA0 hπB0 hπA hπB i₀⟩

end Rhone.Diffusion
