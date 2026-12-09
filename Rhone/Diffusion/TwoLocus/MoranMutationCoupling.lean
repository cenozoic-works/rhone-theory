/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.TwoLocusMoran

/-! # Shared update randomness for the neutral two-locus Moran chain -/

@[expose] public section

namespace Rhone.Diffusion

open MvPolynomial Finset MarkovChain

variable {N KA KB : ℕ}

abbrev MoranMutation (KA KB : ℕ) := Option (Fin KA ⊕ Fin KB)

def moranMutate (g : Fin KA × Fin KB) : MoranMutation KA KB → Fin KA × Fin KB
  | none => g
  | some (.inl i) => (i, g.2)
  | some (.inr j) => (g.1, j)

noncomputable def moranMutationWeight (N : ℕ) (θA θB : ℝ) (πA : Fin KA → ℝ)
    (πB : Fin KB → ℝ) : MoranMutation KA KB → ℝ
  | none => 1 - θA / N - θB / N
  | some (.inl i) => (θA / N) * πA i
  | some (.inr j) => (θB / N) * πB j

def moranSharedUpdate (ω : Fin N → Fin KA × Fin KB) (k l : Fin N)
    (mutation : MoranMutation KA KB) : Fin N → Fin KA × Fin KB :=
  Function.update ω k (moranMutate (ω l) mutation)

theorem moranMutationWeight_nonneg {θA θB : ℝ} {πA : Fin KA → ℝ} {πB : Fin KB → ℝ}
    (hN : 0 < N) (hθA : 0 ≤ θA) (hθB : 0 ≤ θB) (hθ : θA + θB ≤ N)
    (hπA : ∀ i, 0 ≤ πA i) (hπB : ∀ j, 0 ≤ πB j) (m : MoranMutation KA KB) :
    0 ≤ moranMutationWeight N θA θB πA πB m := by
  have hNr : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  rcases m with _ | (i | j)
  · simp only [moranMutationWeight]
    rw [sub_sub, ← add_div, sub_nonneg]
    exact (div_le_iff₀ hNr).mpr (by simpa using hθ)
  · exact mul_nonneg (div_nonneg hθA hNr.le) (hπA i)
  · exact mul_nonneg (div_nonneg hθB hNr.le) (hπB j)

theorem sum_moranMutationWeight (N : ℕ) (θA θB : ℝ) {πA : Fin KA → ℝ} {πB : Fin KB → ℝ}
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1) :
    ∑ m, moranMutationWeight N θA θB πA πB m = 1 := by
  simp only [Fintype.sum_option, Fintype.sum_sum_type, moranMutationWeight, ← Finset.mul_sum,
    hπA, hπB, mul_one]
  ring

private theorem sum_moranRate_neutral_mul (N : ℕ) (θA θB : ℝ) (πA : Fin KA → ℝ)
    (πB : Fin KB → ℝ) (i₀ : Fin KA) (x H : Fin KA × Fin KB → ℝ) :
    ∑ g, moranRate θA θB 0 πA πB i₀ 0 N x g * H g =
      ∑ g, x g * ∑ m, moranMutationWeight N θA θB πA πB m * H (moranMutate g m) := by
  let a := θA / (N : ℝ)
  let b := θB / (N : ℝ)
  let q := 1 - a - b
  have hRate (i : Fin KA) (j : Fin KB) : moranRate θA θB 0 πA πB i₀ 0 N x (i, j) =
      q * x (i, j) + a * (πA i * ∑ k, x (k, j)) + b * (πB j * ∑ l, x (i, l)) := by
    simp only [moranRate, twoLocusDrift, map_add, map_mul, eval_C, zero_mul, add_zero,
      eval_neutralDrift, margA, margB, map_sum, eval_X]
    dsimp only [q, a, b]
    ring
  have hMut (g : Fin KA × Fin KB) :
      (∑ m, moranMutationWeight N θA θB πA πB m * H (moranMutate g m)) =
        q * H g + a * (∑ i, πA i * H (i, g.2)) + b * (∑ j, πB j * H (g.1, j)) := by
    simp only [Fintype.sum_option, Fintype.sum_sum_type, moranMutationWeight, moranMutate,
      mul_assoc, ← Finset.mul_sum, q, a, b]
    ring
  simp_rw [hMut, Fintype.sum_prod_type, hRate]
  simp only [mul_add, add_mul, Finset.sum_add_distrib]
  congr 1
  · congr 1
    · apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    · rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro k _
      ring
  · apply Finset.sum_congr rfl
    intro i _
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro l _
    ring

theorem moranChain_expect_sharedUpdate {θA θB : ℝ} (hθA : 0 ≤ θA) (hθB : 0 ≤ θB)
    {πA : Fin KA → ℝ} {πB : Fin KB → ℝ} (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1) (i₀ : Fin KA) (n : ℕ)
    (F : (Fin (n + moranOffset θA θB 0 0) → Fin KA × Fin KB) → ℝ)
    (ω : Fin (n + moranOffset θA θB 0 0) → Fin KA × Fin KB) :
    let N := n + moranOffset θA θB 0 0
    (moranChain hθA hθB (show 0 ≤ (0 : ℝ) from le_rfl) hπA0 hπB0 hπA hπB i₀ 0 n).expect F ω =
      ∑ k, ∑ l, ∑ m, (N : ℝ)⁻¹ * (N : ℝ)⁻¹ * moranMutationWeight N θA θB πA πB m *
        F (moranSharedUpdate ω k l m) := by
  intro N
  rw [moranChain_expect]
  apply Finset.sum_congr rfl
  intro k _
  let T (g : Fin KA × Fin KB) : ℝ := F (Function.update ω k g)
  calc
    _ = (N : ℝ)⁻¹ * ∑ g, moranRate θA θB 0 πA πB i₀ 0 N (moranFreq N ω) g * T g := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro g _
      simp only [T, N, mul_assoc]
    _ = (N : ℝ)⁻¹ * ∑ l, (N : ℝ)⁻¹ *
        ∑ m, moranMutationWeight N θA θB πA πB m * T (moranMutate (ω l) m) := by
      rw [sum_moranRate_neutral_mul]
      congr 1
      exact (sum_inv_mul_comp_eq_sum_moranFreq ω
        (fun g => ∑ m, moranMutationWeight N θA θB πA πB m * T (moranMutate g m))).symm
    _ = _ := by
      simp only [Finset.mul_sum, T, moranSharedUpdate, mul_assoc]

def moranMutationA : MoranMutation KA KB → Option (Fin KA)
  | some (.inl i) => some i
  | _ => none

def moranMutationB : MoranMutation KA KB → Option (Fin KB)
  | some (.inr j) => some j
  | _ => none

def moranPredecessors (s : Finset (Fin N)) (k l : Fin N) (reset : Bool) : Finset (Fin N) :=
  if k ∈ s then if reset then s.erase k else insert l (s.erase k) else s

theorem card_moranPredecessors_le (s : Finset (Fin N)) (k l : Fin N) (reset : Bool) :
    (moranPredecessors s k l reset).card ≤ s.card := by
  by_cases hk : k ∈ s
  · cases reset with
    | false =>
        simpa [moranPredecessors, hk] using
          (Finset.card_insert_le l (s.erase k)).trans (Finset.card_erase_add_one hk).le
    | true =>
        simp only [moranPredecessors, ite_eq_left hk, ↓reduceIte]
        exact Finset.card_erase_le
  · simp only [moranPredecessors, ite_eq_right hk, le_refl]

theorem card_moranPredecessors_reset {s : Finset (Fin N)} {k : Fin N} (hk : k ∈ s)
    (l : Fin N) : (moranPredecessors s k l true).card + 1 = s.card := by
  simpa only [moranPredecessors, ite_eq_left hk, ↓reduceIte] using
    Finset.card_erase_add_one hk

theorem card_moranPredecessors_merge {s : Finset (Fin N)} {k l : Fin N} (hk : k ∈ s)
    (hl : l ∈ s.erase k) (reset : Bool) :
    (moranPredecessors s k l reset).card + 1 = s.card := by
  cases reset with
  | false => simpa only [moranPredecessors, ite_eq_left hk, Bool.false_eq_true, ↓reduceIte,
      Finset.insert_eq_of_mem hl] using Finset.card_erase_add_one hk
  | true => exact card_moranPredecessors_reset hk l

private theorem moran_update_agrees_on {A : Type*} {x y : Fin N → A}
    {s : Finset (Fin N)} {k l : Fin N} {m : Option A}
    (h : ∀ j ∈ moranPredecessors s k l m.isSome, x j = y j) :
    ∀ j ∈ s, Function.update x k (m.getD (x l)) j = Function.update y k (m.getD (y l)) j := by
  intro j hj
  by_cases he : j = k
  · subst j
    simp only [Function.update_self]
    cases m with
    | none =>
        exact h l (by simp [moranPredecessors, hj])
    | some value => simp
  · simp only [Function.update_of_ne he]
    apply h j
    by_cases hk : k ∈ s
    · have hj' : j ∈ s.erase k := Finset.mem_erase.mpr ⟨he, hj⟩
      cases m <;> simp [moranPredecessors, hk, hj']
    · simpa only [moranPredecessors, ite_eq_right hk] using hj

theorem moranSharedUpdate_agrees_on {x y : Fin N → Fin KA × Fin KB}
    {sA sB : Finset (Fin N)} {k l : Fin N} {m : MoranMutation KA KB}
    (hA : ∀ j ∈ moranPredecessors sA k l (moranMutationA m).isSome, (x j).1 = (y j).1)
    (hB : ∀ j ∈ moranPredecessors sB k l (moranMutationB m).isSome, (x j).2 = (y j).2) :
    (∀ j ∈ sA, (moranSharedUpdate x k l m j).1 = (moranSharedUpdate y k l m j).1) ∧
      (∀ j ∈ sB, (moranSharedUpdate x k l m j).2 = (moranSharedUpdate y k l m j).2) := by
  have hProjA (z : Fin N → Fin KA × Fin KB) (j : Fin N) :
      (moranSharedUpdate z k l m j).1 =
        Function.update (fun i => (z i).1) k ((moranMutationA m).getD (z l).1) j := by
    by_cases h : j = k
    · subst j
      rcases m with _ | (i | i) <;> simp [moranSharedUpdate, moranMutationA, moranMutate]
    · simp only [moranSharedUpdate, Function.update_of_ne h]
  have hProjB (z : Fin N → Fin KA × Fin KB) (j : Fin N) :
      (moranSharedUpdate z k l m j).2 =
        Function.update (fun i => (z i).2) k ((moranMutationB m).getD (z l).2) j := by
    by_cases h : j = k
    · subst j
      rcases m with _ | (i | i) <;> simp [moranSharedUpdate, moranMutationB, moranMutate]
    · simp only [moranSharedUpdate, Function.update_of_ne h]
  constructor
  · intro j hj
    rw [hProjA, hProjA]
    exact moran_update_agrees_on hA j hj
  · intro j hj
    rw [hProjB, hProjB]
    exact moran_update_agrees_on hB j hj

theorem moranSharedUpdate_two_self_resets {x y : Fin N → Fin KA × Fin KB}
    (k : Fin N) (i : Fin KA) (j : Fin KB) :
    moranSharedUpdate (moranSharedUpdate x k k (some (.inl i))) k k (some (.inr j)) k =
      moranSharedUpdate (moranSharedUpdate y k k (some (.inl i))) k k (some (.inr j)) k := by
  simp only [moranSharedUpdate, Function.update_self, moranMutate]

theorem sum_moranSharedUpdate_resetA_weights (hN : 0 < N) (θA θB : ℝ)
    {πA : Fin KA → ℝ} (πB : Fin KB → ℝ) (hπA : ∑ i, πA i = 1)
    (s : Finset (Fin N)) :
    ∑ _k ∈ s, ∑ _l : Fin N, ∑ i : Fin KA,
      (N : ℝ)⁻¹ * (N : ℝ)⁻¹ * moranMutationWeight N θA θB πA πB (some (.inl i)) =
        (s.card : ℝ) * θA / (N : ℝ)^2 := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp only [moranMutationWeight, mul_assoc, ← Finset.mul_sum, hπA, mul_one,
    Finset.sum_const, Fintype.card_fin, Finset.card_univ, nsmul_eq_mul]
  field_simp

theorem sum_moranSharedUpdate_resetB_weights (hN : 0 < N) (θA θB : ℝ)
    (πA : Fin KA → ℝ) {πB : Fin KB → ℝ} (hπB : ∑ j, πB j = 1)
    (s : Finset (Fin N)) :
    ∑ _k ∈ s, ∑ _l : Fin N, ∑ j : Fin KB,
      (N : ℝ)⁻¹ * (N : ℝ)⁻¹ * moranMutationWeight N θA θB πA πB (some (.inr j)) =
        (s.card : ℝ) * θB / (N : ℝ)^2 := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp only [moranMutationWeight, mul_assoc, ← Finset.mul_sum, hπB, mul_one,
    Finset.sum_const, Fintype.card_fin, Finset.card_univ, nsmul_eq_mul]
  field_simp

theorem sum_moranSharedUpdate_merge_weights (θA θB : ℝ) {πA : Fin KA → ℝ} {πB : Fin KB → ℝ}
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1) (s : Finset (Fin N)) :
    ∑ k ∈ s, ∑ _l ∈ s.erase k, ∑ m,
      (N : ℝ)⁻¹ * (N : ℝ)⁻¹ * moranMutationWeight N θA θB πA πB m =
        (s.card : ℝ) * ((s.card - 1 : ℕ) : ℝ) / (N : ℝ)^2 := by
  simp only [mul_assoc, ← Finset.mul_sum, sum_moranMutationWeight N θA θB hπA hπB, mul_one,
    Finset.sum_const, nsmul_eq_mul]
  calc
    _ = ∑ _k ∈ s, ((s.card - 1 : ℕ) : ℝ) * ((N : ℝ)⁻¹ * (N : ℝ)⁻¹) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.card_erase_of_mem hk]
      ring
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv, pow_two, mul_inv]
      ring

end Rhone.Diffusion
