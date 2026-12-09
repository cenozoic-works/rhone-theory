/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.Duality.WrightFisherMutationFunctionDuality
public import Rhone.MarkovChain.Duality
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Tactic.Linarith

/-!
# Function-valued duality for the Moran model with mutation on a finite type space

Source: etheridge2009_orsay, 2, Definition 1.11, pp. 9–10. -/

@[expose] public section

namespace Rhone.Coalescent

open Finset

variable {E : Type*} [Fintype E] [DecidableEq E]

private theorem insertNth_injective {m M : ℕ} (k : Fin (m + 1)) (x : Fin M) (b : Fin m → Fin M)
    (hb : Function.Injective b) (hx : x ∉ Set.range b) :
    Function.Injective (Fin.insertNth (α := fun _ => Fin M) k x b) := by
  intro i j hij
  rcases Fin.eq_self_or_eq_succAbove k i with hi | ⟨i', hi⟩ <;>
  rcases Fin.eq_self_or_eq_succAbove k j with hj | ⟨j', hj⟩ <;> rw [hi, hj] at hij ⊢
  · rw [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at hij
    exact absurd ⟨j', hij.symm⟩ hx
  · rw [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at hij
    exact absurd ⟨i', hij⟩ hx
  · rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove] at hij
    rw [hb hij]

private theorem sum_emb_insert {m M : ℕ} (k : Fin (m + 1)) (F : (Fin (m + 1) → Fin M) → ℝ) :
    ∑ b : Fin (m + 1) ↪ Fin M, F b =
      ∑ b' : Fin m ↪ Fin M, ∑ x ∈ univ.filter (fun x => x ∉ Set.range b'),
        F (Fin.insertNth k x b') := by
  classical
  rw [Finset.sum_sigma']
  refine Finset.sum_bij'
    (fun b _ => (⟨⟨fun i => b (k.succAbove i), b.injective.comp (Fin.succAbove_right_injective)⟩,
        b k⟩ : (_ : Fin m ↪ Fin M) × Fin M))
    (fun p hp => ⟨Fin.insertNth k p.2 p.1,
      insertNth_injective k p.2 p.1 p.1.injective (by simpa using hp)⟩) ?_ ?_ ?_ ?_ ?_
  · intro b _
    simp only [mem_sigma, mem_univ, mem_filter, true_and, Set.mem_range, not_exists]
    intro i hi
    exact Fin.succAbove_ne k i (b.injective hi)
  · intro p hp
    simp only [mem_univ]
  · intro b _
    have h0 : (Fin.insertNth k (b k) (fun i => b (k.succAbove i)) : Fin (m + 1) → Fin M) = ⇑b :=
      Fin.insertNth_self_removeNth k (fun i => b i)
    refine DFunLike.ext _ _ fun i => ?_
    exact congrFun h0 i
  · intro p hp
    obtain ⟨b', x⟩ := p
    simp only [Sigma.mk.injEq, heq_eq_eq]
    refine ⟨?_, ?_⟩
    · refine DFunLike.ext _ _ fun i => ?_
      simp [Fin.insertNth_apply_succAbove]
    · simp [Fin.insertNth_apply_same]
  · intro b _
    have h0 : (Fin.insertNth k (b k) (fun i => b (k.succAbove i)) : Fin (m + 1) → Fin M) = ⇑b :=
      Fin.insertNth_self_removeNth k (fun i => b i)
    exact congrArg F h0.symm

private theorem sum_split_range {m M : ℕ} (b : Fin m ↪ Fin M) (F : Fin M → ℝ)
    (hF : ∀ i, i ∉ Set.range b → F i = 0) : ∑ i, F i = ∑ k, F (b k) := by
  classical
  rw [← Finset.sum_image (f := F) (g := b) (fun x _ y _ h => b.injective h)]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hF i ?_
  rintro ⟨k, rfl⟩
  exact hi (Finset.mem_image_of_mem _ (Finset.mem_univ k))

omit [DecidableEq E] in
private theorem mut_sampleInj (B : Matrix E E ℝ) (hB0 : ∀ x, ∑ y, B x y = 0) (M m : ℕ)
    (g : (Fin m → E) → ℝ) (z : Fin M → E) :
    ∑ i, ∑ y, B (z i) y * sampleInj M m g (Function.update z i y) =
      sampleInj M m (fun w => ∑ k, ∑ y, B (w k) y * g (Function.update w k y)) z := by
  classical
  have key : ∀ b : Fin m ↪ Fin M, ∑ i, ∑ y, B (z i) y * g (fun k => Function.update z i y (b k)) =
      ∑ k, ∑ y, B (z (b k)) y * g (Function.update (fun j => z (b j)) k y) := by
    intro b
    rw [sum_split_range b]
    · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun y _ => ?_
      rw [show (fun j => Function.update z (b k) y (b j)) = Function.update (fun j => z (b j)) k y
        from Function.update_comp_eq_of_injective z b.injective k y]
    · intro i hi
      have hne : ∀ j, b j ≠ i := fun j hj => hi ⟨j, hj⟩
      have : ∀ y, (fun k => Function.update z i y (b k)) = fun k => z (b k) := fun y =>
        Function.update_comp_eq_of_forall_ne z y hne
      simp only [this, ← Finset.sum_mul, hB0, zero_mul]
  unfold sampleInj
  have h1 : ∀ i y, B (z i) y * (((M.descFactorial m : ℝ))⁻¹ *
      ∑ b : Fin m ↪ Fin M, g (fun k => Function.update z i y (b k))) =
      ((M.descFactorial m : ℝ))⁻¹ *
        ∑ b : Fin m ↪ Fin M, B (z i) y * g (fun k => Function.update z i y (b k)) := by
    intro i y
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun y _ => h1 i y]
  have hc : ∀ i : Fin M, ∑ y : E, ∑ b : Fin m ↪ Fin M,
      B (z i) y * g (fun k => Function.update z i y (b k)) =
      ∑ b : Fin m ↪ Fin M, ∑ y : E, B (z i) y * g (fun k => Function.update z i y (b k)) :=
    fun i => Finset.sum_comm
  calc ∑ i, ∑ y, ((M.descFactorial m : ℝ))⁻¹ *
        ∑ b : Fin m ↪ Fin M, B (z i) y * g (fun k => Function.update z i y (b k))
      = ((M.descFactorial m : ℝ))⁻¹ * ∑ i, ∑ y, ∑ b : Fin m ↪ Fin M,
        B (z i) y * g (fun k => Function.update z i y (b k)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
    _ = _ := by
        congr 1
        rw [Finset.sum_congr rfl fun i _ => hc i, Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ => key b

private theorem card_not_range {m M : ℕ} (b : Fin m ↪ Fin M) :
    (univ.filter (fun x => x ∉ Set.range b)).card = M - m := by
  classical
  have : univ.filter (fun x => x ∉ Set.range b) = (univ.image b)ᶜ := by
    ext x
    simp [Set.mem_range]
  rw [this, Finset.card_compl, Finset.card_image_of_injective _ b.injective]
  simp

private theorem update_insertNth_same {m M : ℕ} (k : Fin (m + 1)) (x i : Fin M)
    (b : Fin m → Fin M) :
    Function.update (Fin.insertNth (α := fun _ => Fin M) k x b) k i = Fin.insertNth k i b := by
  funext j
  rcases Fin.eq_self_or_eq_succAbove k j with hj | ⟨j', hj⟩
  · rw [hj, Function.update_self, Fin.insertNth_apply_same]
  · rw [hj, Function.update_of_ne (Fin.succAbove_ne k j'), Fin.insertNth_apply_succAbove,
      Fin.insertNth_apply_succAbove]

private theorem sum_emb_swap {m M : ℕ} (k k' : Fin m) (G : (Fin m → Fin M) → ℝ) :
    ∑ b : Fin m ↪ Fin M, G (Function.update b k (b k')) =
      ∑ b : Fin m ↪ Fin M, G (Function.update b k' (b k)) := by
  classical
  let e : (Fin m ↪ Fin M) ≃ (Fin m ↪ Fin M) :=
    { toFun := fun b => (Equiv.swap k k').toEmbedding.trans b
      invFun := fun b => (Equiv.swap k k').toEmbedding.trans b
      left_inv := fun b => by ext i; simp
      right_inv := fun b => by ext i; simp }
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  funext i
  by_cases hk : i = k
  · subst hk
    by_cases h : i = k'
    · subst h; simp [e]
    · simp [e, Function.update_self, Function.update_of_ne h]
  · by_cases h : i = k'
    · subst h
      simp [e, Equiv.swap_apply_right, Function.update_of_ne hk]
    · simp [e, Function.update_of_ne hk, Function.update_of_ne h, Equiv.swap_apply_of_ne_of_ne hk h]

private theorem mem_range_insertNth {m M : ℕ} (k : Fin (m + 1)) (x i : Fin M) (b : Fin m → Fin M) :
    i ∈ Set.range (Fin.insertNth (α := fun _ => Fin M) k x b) ↔ i = x ∨ i ∈ Set.range b := by
  constructor
  · rintro ⟨j, rfl⟩
    rcases Fin.eq_self_or_eq_succAbove k j with hj | ⟨j', hj⟩
    · rw [hj, Fin.insertNth_apply_same]; exact Or.inl rfl
    · rw [hj, Fin.insertNth_apply_succAbove]; exact Or.inr ⟨j', rfl⟩
  · rintro (rfl | ⟨j, rfl⟩)
    · exact ⟨k, Fin.insertNth_apply_same _ _ _⟩
    · exact ⟨k.succAbove j, Fin.insertNth_apply_succAbove _ _ _ _⟩

private theorem sum_out {m M : ℕ} (hM : m + 1 ≤ M) (k : Fin (m + 1))
    (G : (Fin (m + 1) → Fin M) → ℝ) :
    ∑ b : Fin (m + 1) ↪ Fin M, ∑ i ∈ univ.filter (fun i => i ∉ Set.range b),
        G (Function.update b k i) =
      ((M : ℝ) - m - 1) * ∑ b : Fin (m + 1) ↪ Fin M, G b := by
  classical
  rw [sum_emb_insert k (fun b => ∑ i ∈ univ.filter (fun i => i ∉ Set.range b),
        G (Function.update b k i))]
  rw [sum_emb_insert k G, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b' _ => ?_
  have h1 : ∀ x ∈ univ.filter (fun x => x ∉ Set.range b'),
      ∑ i ∈ univ.filter (fun i => i ∉ Set.range (Fin.insertNth (α := fun _ => Fin M) k x b')),
        G (Function.update (Fin.insertNth (α := fun _ => Fin M) k x b') k i) =
      ∑ i ∈ univ.filter (fun i => i ∉ Set.range b'),
        if i = x then 0 else G (Fin.insertNth k i b') := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [update_insertNth_same, mem_range_insertNth, not_or]
    by_cases hix : i = x <;> by_cases hi : i ∈ Set.range b' <;> simp [hix, hi]
  rw [Finset.sum_congr rfl h1]
  have hcard := card_not_range b'
  set O := univ.filter (fun x => x ∉ Set.range b') with hO
  have h2 : ∀ x ∈ O, ∑ i ∈ O, (if i = x then (0 : ℝ) else G (Fin.insertNth k i b')) =
      ∑ i ∈ O, G (Fin.insertNth k i b') - G (Fin.insertNth k x b') := by
    intro x hx
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
    have : O.filter (fun i => ¬ i = x) = O.erase x := by
      ext i; simp [Finset.mem_erase, and_comm]
    rw [this, Finset.sum_erase_eq_sub hx]
  rw [Finset.sum_congr rfl h2, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [hcard]
  have hMm : (((M - (m : ℕ)) : ℕ) : ℝ) = (M : ℝ) - m := by
    rw [Nat.cast_sub (by omega)]
  rw [hMm]
  ring

private theorem sum_in {m M : ℕ} (hM : m + 1 ≤ M) (k : Fin (m + 1)) (s : Fin m)
    (hs : s.castSucc < k)
    (G : (Fin (m + 1) → Fin M) → ℝ) :
    ∑ b : Fin (m + 1) ↪ Fin M, G (Function.update b k (b s.castSucc)) =
      ((M : ℝ) - m) * ∑ b' : Fin m ↪ Fin M, G (Fin.insertNth k (b' s) b') := by
  classical
  rw [sum_emb_insert k (fun b => G (Function.update b k (b s.castSucc))), Finset.mul_sum]
  refine Finset.sum_congr rfl fun b' _ => ?_
  have h1 : ∀ x ∈ univ.filter (fun x => x ∉ Set.range b'),
      G (Function.update (Fin.insertNth (α := fun _ => Fin M) k x b') k
        ((Fin.insertNth (α := fun _ => Fin M) k x b') s.castSucc)) =
      G (Fin.insertNth k (b' s) b') := by
    intro x _
    rw [← Fin.succAbove_of_castSucc_lt k s hs, Fin.insertNth_apply_succAbove,
      update_insertNth_same]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, card_not_range]
  rw [Nat.cast_sub (by omega)]

private theorem sum_split_range' {m M : ℕ} (b : Fin m ↪ Fin M) (F : Fin M → ℝ) :
    ∑ i, F i = ∑ k, F (b k) + ∑ i ∈ univ.filter (fun i => i ∉ Set.range b), F i := by
  classical
  have h1 : (∑ k, F (b k)) = ∑ i ∈ univ.image b, F i :=
    (Finset.sum_image (f := F) (g := b) (fun x _ y _ h => b.injective h)).symm
  have h2 : univ.filter (fun i => i ∉ Set.range b) = (univ.image b)ᶜ := by
    ext x; simp [Set.mem_range]
  rw [h1, h2, Finset.sum_add_sum_compl]

private theorem total_sum {m M : ℕ} (hM : m + 1 ≤ M) (G : (Fin (m + 1) → Fin M) → ℝ) :
    ∑ b : Fin (m + 1) ↪ Fin M, ∑ k, ∑ i, (if i = b k then 0 else G (Function.update b k i) - G b) =
      2 * ((M : ℝ) - m) * ∑ b' : Fin m ↪ Fin M, ∑ l : Fin (m + 1), ∑ s : Fin m,
        (if s.castSucc < l then G (Fin.insertNth l (b' s) b') else 0) -
      ((m : ℝ) + 1) * m * ∑ b : Fin (m + 1) ↪ Fin M, G b := by
  classical
  set SG : ℝ := ∑ b : Fin (m + 1) ↪ Fin M, G b with hSG
  have hper : ∀ (b : Fin (m + 1) ↪ Fin M) (k : Fin (m + 1)),
      ∑ i, (if i = b k then 0 else G (Function.update b k i) - G b) =
        ∑ k' : Fin (m + 1), (if k' = k then 0 else G (Function.update b k (b k')) - G b) +
        ∑ i ∈ univ.filter (fun i => i ∉ Set.range b), (G (Function.update b k i) - G b) := by
    intro b k
    rw [sum_split_range' b]
    congr 1
    · refine Finset.sum_congr rfl fun k' _ => ?_
      simp only [b.injective.eq_iff]
    · refine Finset.sum_congr rfl fun i hi => ?_
      simp only [mem_filter, mem_univ, true_and] at hi
      have hne : ¬ i = b k := fun h => hi ⟨k, h.symm⟩
      simp [hne]
  have hcardout : ∀ b : Fin (m + 1) ↪ Fin M,
      ((univ.filter (fun i => i ∉ Set.range b)).card : ℝ) = (M : ℝ) - m - 1 := by
    intro b
    rw [card_not_range, Nat.cast_sub (by omega)]
    push_cast
    ring
  have hpart2 : ∑ b : Fin (m + 1) ↪ Fin M, ∑ k : Fin (m + 1),
      ∑ i ∈ univ.filter (fun i => i ∉ Set.range b), (G (Function.update b k i) - G b) = 0 := by
    have e1 : ∀ (b : Fin (m + 1) ↪ Fin M) (k : Fin (m + 1)),
        ∑ i ∈ univ.filter (fun i => i ∉ Set.range b), (G (Function.update b k i) - G b) =
        ∑ i ∈ univ.filter (fun i => i ∉ Set.range b), G (Function.update b k i) -
          ((M : ℝ) - m - 1) * G b := by
      intro b k
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcardout]
    simp_rw [e1]
    simp_rw [Finset.sum_sub_distrib]
    rw [Finset.sum_comm (s := (univ : Finset (Fin (m + 1) ↪ Fin M)))
      (t := (univ : Finset (Fin (m + 1))))]
    simp_rw [sum_out hM]
    simp [Finset.sum_const, Finset.card_univ, ← Finset.mul_sum]
  have hne : ∀ (k : Fin (m + 1)) (c : ℝ), ∑ k' : Fin (m + 1), (if k' = k then (0 : ℝ) else c) =
      (m : ℝ) * c := by
    intro k c
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
    have : (univ.filter (fun k' : Fin (m + 1) => ¬ k' = k)) = univ.erase k := by
      ext i; simp
    rw [this, Finset.card_erase_of_mem (mem_univ k)]
    simp
  set INs : ℝ := ∑ b : Fin (m + 1) ↪ Fin M, ∑ k : Fin (m + 1), ∑ k' : Fin (m + 1),
      (if k' = k then 0 else G (Function.update b k (b k'))) with hINs
  have hpart1 : ∑ b : Fin (m + 1) ↪ Fin M, ∑ k : Fin (m + 1), ∑ k' : Fin (m + 1),
      (if k' = k then 0 else G (Function.update b k (b k')) - G b) =
        INs - ((m : ℝ) + 1) * m * SG := by
    have p1 : ∀ (b : Fin (m + 1) ↪ Fin M) (k k' : Fin (m + 1)),
        (if k' = k then 0 else G (Function.update b k (b k')) - G b) =
        (if k' = k then 0 else G (Function.update b k (b k'))) - (if k' = k then 0 else G b) := by
      intro b k k'
      split_ifs <;> simp
    simp_rw [p1, Finset.sum_sub_distrib, hne]
    simp only [hINs, hSG, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum]
    push_cast
    ring
  have hIN : INs = 2 * ((M : ℝ) - m) * ∑ b' : Fin m ↪ Fin M, ∑ l : Fin (m + 1), ∑ s : Fin m,
        (if s.castSucc < l then G (Fin.insertNth l (b' s) b') else 0) := by
    set A : Fin (m + 1) → Fin (m + 1) → ℝ :=
      fun k k' => ∑ b : Fin (m + 1) ↪ Fin M, G (Function.update b k (b k')) with hA
    have hAsymm : ∀ k k', A k k' = A k' k := fun k k' => sum_emb_swap k k' G
    have h1 : INs = ∑ k : Fin (m + 1), ∑ k' : Fin (m + 1), (if k' = k then 0 else A k k') := by
      simp only [hINs, hA]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k' _ => ?_
      by_cases h : k' = k <;> simp [h]
    have h2 : ∀ k k' : Fin (m + 1), (if k' = k then 0 else A k k') =
        (if k' < k then A k k' else 0) + (if k < k' then A k' k else 0) := by
      intro k k'
      rcases lt_trichotomy k' k with h | h | h
      · simp [h, not_lt_of_gt h, h.ne]
      · simp [h]
      · simp [h, not_lt_of_gt h, h.ne', hAsymm]
    have h3 : INs = 2 * ∑ k : Fin (m + 1), ∑ k' : Fin (m + 1), (if k' < k then A k k' else 0) := by
      rw [h1]
      simp_rw [h2, Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun k k' => if k < k' then A k' k else 0)]
      ring
    have h4 : ∀ k : Fin (m + 1), ∑ k' : Fin (m + 1), (if k' < k then A k k' else 0) =
        ∑ s : Fin m, (if s.castSucc < k then ((M : ℝ) - m) *
          ∑ b' : Fin m ↪ Fin M, G (Fin.insertNth k (b' s) b') else 0) := by
      intro k
      rw [Fin.sum_univ_castSucc]
      have : ¬ (Fin.last m < k) := not_lt.2 (Fin.le_last k)
      simp only [this, ite_false, add_zero]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hs : s.castSucc < k
      · simp only [hs, ite_true]
        exact sum_in hM k s hs G
      · simp [hs]
    rw [h3]
    simp_rw [h4]
    have h5 : ∀ (k : Fin (m + 1)) (s : Fin m),
        (if s.castSucc < k then ((M : ℝ) - m) *
          ∑ b' : Fin m ↪ Fin M, G (Fin.insertNth k (b' s) b') else 0) =
        ((M : ℝ) - m) * ∑ b' : Fin m ↪ Fin M,
          (if s.castSucc < k then G (Fin.insertNth k (b' s) b') else 0) := by
      intro k s
      by_cases hs : s.castSucc < k <;> simp [hs]
    simp_rw [h5]
    simp_rw [← Finset.mul_sum]
    have h6 : ∀ k : Fin (m + 1), ∑ s : Fin m, ∑ b' : Fin m ↪ Fin M,
        (if s.castSucc < k then G (Fin.insertNth k (b' s) b') else 0) =
        ∑ b' : Fin m ↪ Fin M, ∑ s : Fin m,
          (if s.castSucc < k then G (Fin.insertNth k (b' s) b') else 0) :=
      fun k => Finset.sum_comm
    simp_rw [h6]
    rw [Finset.sum_comm (s := (univ : Finset (Fin (m + 1))))]
    ring
  calc _ = ∑ b : Fin (m + 1) ↪ Fin M, ∑ k : Fin (m + 1), (∑ k' : Fin (m + 1),
          (if k' = k then 0 else G (Function.update b k (b k')) - G b) +
        ∑ i ∈ univ.filter (fun i => i ∉ Set.range b), (G (Function.update b k i) - G b)) := by
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => hper b k
    _ = _ := by
        simp_rw [Finset.sum_add_distrib]
        rw [hpart2, hpart1, hIN]
        ring

private theorem comp_insertNth {m M : ℕ} {E : Type*} (z : Fin M → E) (l : Fin (m + 1)) (x : Fin M)
    (b : Fin m → Fin M) :
    (fun r => z (Fin.insertNth (α := fun _ => Fin M) l x b r)) =
      Fin.insertNth (α := fun _ => E) l (z x) (fun r => z (b r)) := by
  funext r
  rcases Fin.eq_self_or_eq_succAbove l r with hr | ⟨r', hr⟩
  · rw [hr, Fin.insertNth_apply_same, Fin.insertNth_apply_same]
  · rw [hr, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]

omit [Fintype E] [DecidableEq E] in
private theorem rep_sampleInj (M m : ℕ) (hM : m + 1 ≤ M) (g : (Fin (m + 1) → E) → ℝ)
    (z : Fin M → E) :
    ∑ i, ∑ j, (if i = j then 0 else
        sampleInj M (m + 1) g (Function.update z j (z i)) - sampleInj M (m + 1) g z) =
      -(((m : ℝ) + 1) * m) * sampleInj M (m + 1) g z +
        2 * sampleInj M m (fun w => ∑ l : Fin (m + 1), ∑ s : Fin m,
          (if s.castSucc < l then g (Fin.insertNth l (w s) w) else 0)) z := by
  classical
  set G : (Fin (m + 1) → Fin M) → ℝ := fun c => g (fun r => z (c r)) with hG
  have hb : ∀ b : Fin (m + 1) ↪ Fin M, ∑ i, ∑ j, (if i = j then 0 else
      g (fun r => Function.update z j (z i) (b r)) - g (fun r => z (b r))) =
      ∑ k, ∑ i, (if i = b k then 0 else G (Function.update b k i) - G b) := by
    intro b
    rw [Finset.sum_comm, sum_split_range b]
    · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
      have : (fun r => Function.update z (b k) (z i) (b r)) =
          fun r => z (Function.update (⇑b) k i r) := by
        funext r
        by_cases hr : r = k
        · subst hr; simp [Function.update_self]
        · simp [Function.update_of_ne hr, Function.update_of_ne (b.injective.ne hr)]
      simp only [hG, this]
    · intro j hj
      have hne : ∀ r, b r ≠ j := fun r hr => hj ⟨r, hr⟩
      refine Finset.sum_eq_zero fun i _ => ?_
      have : (fun r => Function.update z j (z i) (b r)) = fun r => z (b r) :=
        Function.update_comp_eq_of_forall_ne z (z i) hne
      simp [this]
  have hd : (M.descFactorial (m + 1) : ℝ) = ((M : ℝ) - m) * M.descFactorial m := by
    rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub (by omega)]
  have hdm : (M.descFactorial m : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.2 (by omega : m ≤ M)).ne'
  have hMm : ((M : ℝ) - m) ≠ 0 := by
    have : (m : ℝ) + 1 ≤ M := by exact_mod_cast hM
    linarith
  unfold sampleInj
  have h1 : ∀ i j : Fin M, (if i = j then 0 else
      ((M.descFactorial (m + 1) : ℝ))⁻¹ * ∑ b : Fin (m + 1) ↪ Fin M,
        g (fun r => Function.update z j (z i) (b r)) -
      ((M.descFactorial (m + 1) : ℝ))⁻¹ * ∑ b : Fin (m + 1) ↪ Fin M, g (fun r => z (b r))) =
      ((M.descFactorial (m + 1) : ℝ))⁻¹ * ∑ b : Fin (m + 1) ↪ Fin M, (if i = j then 0 else
        g (fun r => Function.update z j (z i) (b r)) - g (fun r => z (b r))) := by
    intro i j
    by_cases h : i = j
    · simp [h]
    · simp only [h, ite_false]
      rw [← mul_sub, Finset.sum_sub_distrib]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h1 i j]
  have h2 : ∑ i : Fin M, ∑ j : Fin M, ((M.descFactorial (m + 1) : ℝ))⁻¹ *
      ∑ b : Fin (m + 1) ↪ Fin M, (if i = j then 0 else
        g (fun r => Function.update z j (z i) (b r)) - g (fun r => z (b r))) =
      ((M.descFactorial (m + 1) : ℝ))⁻¹ * ∑ b : Fin (m + 1) ↪ Fin M,
        ∑ i : Fin M, ∑ j : Fin M, (if i = j then 0 else
          g (fun r => Function.update z j (z i) (b r)) - g (fun r => z (b r))) := by
    calc _ = ((M.descFactorial (m + 1) : ℝ))⁻¹ * ∑ i : Fin M, ∑ j : Fin M,
          ∑ b : Fin (m + 1) ↪ Fin M, (if i = j then 0 else
            g (fun r => Function.update z j (z i) (b r)) - g (fun r => z (b r))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
      _ = _ := by
          congr 1
          rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
  rw [h2, Finset.sum_congr rfl fun b _ => hb b, total_sum hM G]
  have hT : ∀ b' : Fin m ↪ Fin M, ∑ l : Fin (m + 1), ∑ s : Fin m,
      (if s.castSucc < l then g (Fin.insertNth l ((fun k => z (b' k)) s) (fun k => z (b' k)))
        else 0) =
      ∑ l : Fin (m + 1), ∑ s : Fin m,
        (if s.castSucc < l then G (Fin.insertNth l (b' s) b') else 0) := by
    intro b'
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun s _ => ?_
    simp only [hG, comp_insertNth]
  simp_rw [hT]
  rw [hd]
  field_simp
  ring

/--
Source: etheridge2009_orsay, 2, Definition 1.11, pp. 9–10; birkner_blath_mohle_steinrucken_tams2009,
sec. 5.2, eq. (5.4)–(5.5), p. 27. -/
noncomputable def moranMutQ (B : Matrix E E ℝ) (M : ℕ) : Matrix (Fin M → E) (Fin M → E) ℝ :=
  fun z z' =>
    (∑ i, ∑ y, B (z i) y * (if z' = Function.update z i y then 1 else 0)) +
      (1 / (M : ℝ)) * ∑ i, ∑ j, (if i = j then 0 else
        ((if z' = Function.update z j (z i) then 1 else 0) - (if z' = z then 1 else 0)))

private theorem moranMutQ_mulVec (B : Matrix E E ℝ) (M : ℕ) (h : (Fin M → E) → ℝ) (z : Fin M → E) :
    (moranMutQ B M).mulVec h z = ∑ i, ∑ y, B (z i) y * h (Function.update z i y) +
      (1 / (M : ℝ)) * ∑ i, ∑ j, (if i = j then 0 else h (Function.update z j (z i)) - h z) := by
  classical
  simp only [Matrix.mulVec, dotProduct, moranMutQ, add_mul, Finset.sum_add_distrib]
  congr 1
  · simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single (Function.update z i y)]
    · simp
    · intro x _ hx
      simp [hx]
    · intro h
      exact absurd (mem_univ _) h
  · have hs : ∀ y : Fin M → E, ∑ x : Fin M → E, (if x = y then (1 : ℝ) else 0) * h x = h y := by
      intro y; simp [ite_mul]
    calc ∑ x : Fin M → E, (1 / (M : ℝ) * ∑ i, ∑ j, (if i = j then (0 : ℝ) else
          (if x = Function.update z j (z i) then 1 else 0) - (if x = z then 1 else 0))) * h x
        = 1 / (M : ℝ) * ∑ x : Fin M → E, (∑ i, ∑ j, (if i = j then (0 : ℝ) else
          (if x = Function.update z j (z i) then 1 else 0) - (if x = z then 1 else 0))) * h x := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => by ring
      _ = _ := by
          congr 1
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases h' : i = j
          · simp [h']
          · simp only [h', ite_false, sub_mul, Finset.sum_sub_distrib, hs]

private noncomputable def mutG (B : Matrix E E ℝ) {m : ℕ} (g : (Fin m → E) → ℝ)
    (w : Fin m → E) : ℝ :=
  ∑ k, ∑ y, B (w k) y * g (Function.update w k y)

private noncomputable def mergeG {m : ℕ} (g : (Fin (m + 1) → E) → ℝ) (w : Fin m → E) : ℝ :=
  ∑ l : Fin (m + 1), ∑ s : Fin m, if s.castSucc < l then g (Fin.insertNth l (w s) w) else 0

omit [Fintype E] [DecidableEq E] in
private theorem sampleInj_dim_zero (M : ℕ) (g : (Fin 0 → E) → ℝ) (z z' : Fin M → E) :
    sampleInj M 0 g z = sampleInj M 0 g z' := by
  unfold sampleInj
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  funext i
  exact i.elim0

private theorem Q_sampleInj_zero (B : Matrix E E ℝ) (hB0 : ∀ x, ∑ y, B x y = 0) (M : ℕ)
    (g : (Fin 0 → E) → ℝ) (z : Fin M → E) :
    (moranMutQ B M).mulVec (sampleInj M 0 g) z = 0 := by
  rw [moranMutQ_mulVec]
  have h1 : ∀ i y, sampleInj M 0 g (Function.update z i y) = sampleInj M 0 g z :=
    fun i y => sampleInj_dim_zero M g _ _
  simp only [h1, sub_self, ite_self, Finset.sum_const_zero, mul_zero, add_zero]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← Finset.sum_mul, hB0, zero_mul]

private theorem Q_sampleInj_succ (B : Matrix E E ℝ) (hB0 : ∀ x, ∑ y, B x y = 0) (M m : ℕ)
    (hM : m + 1 ≤ M) (g : (Fin (m + 1) → E) → ℝ) (z : Fin M → E) :
    (moranMutQ B M).mulVec (sampleInj M (m + 1) g) z =
      sampleInj M (m + 1) (mutG B g) z - (((m : ℝ) + 1) * m / M) * sampleInj M (m + 1) g z +
        (2 / (M : ℝ)) * sampleInj M m (mergeG g) z := by
  rw [moranMutQ_mulVec, mut_sampleInj B hB0, rep_sampleInj M m hM g z]
  have hMr : (M : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
    linarith
  unfold mutG mergeG
  field_simp
  ring

omit [Fintype E] [DecidableEq E] in
private theorem sampleInj_const_mul (M n : ℕ) (a : ℝ) (f : (Fin n → E) → ℝ) (z : Fin M → E) :
    sampleInj M n (fun w => a * f w) z = a * sampleInj M n f z := by
  unfold sampleInj
  simp only [← Finset.mul_sum]
  ring

omit [Fintype E] [DecidableEq E] in
private theorem sampleInj_zero_fun (M n : ℕ) (z : Fin M → E) :
    sampleInj M n (fun _ => (0 : ℝ)) z = 0 := by
  simp [sampleInj]

omit [Fintype E] [DecidableEq E] in
private theorem sampleInj_lin (M n : ℕ) (f h k : (Fin n → E) → ℝ) (c : ℝ) (z : Fin M → E) :
    sampleInj M n (fun w => f w - c * h w + k w) z =
      sampleInj M n f z - c * sampleInj M n h z + sampleInj M n k z := by
  unfold sampleInj
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

private noncomputable def pairHF (M : ℕ) (u : ∀ m : ℕ, (Fin m → E) → ℝ) (z : Fin M → E) : ℝ :=
  ∑ m ∈ range (M + 1), sampleInj M m (u m) z

private noncomputable def dualGenF (B : Matrix E E ℝ) (M : ℕ) (u : ∀ m : ℕ, (Fin m → E) → ℝ) (m : ℕ)
    (w : Fin m → E) : ℝ :=
  mutG B (u m) w - ((m : ℝ) * ((m : ℝ) - 1) / M) * u m w +
    (if m + 1 ≤ M then (2 / (M : ℝ)) * mergeG (u (m + 1)) w else 0)

private theorem moran_intertwine_family (B : Matrix E E ℝ) (hB0 : ∀ x, ∑ y, B x y = 0) (M : ℕ)
    (u : ∀ m : ℕ, (Fin m → E) → ℝ) (z : Fin M → E) :
    (moranMutQ B M).mulVec (pairHF M u) z = pairHF M (dualGenF B M u) z := by
  classical
  have hlin : (moranMutQ B M).mulVec (pairHF M u) z =
      ∑ m ∈ range (M + 1), (moranMutQ B M).mulVec (sampleInj M m (u m)) z := by
    simp only [Matrix.mulVec, dotProduct, pairHF, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hlin]
  unfold pairHF
  rw [Finset.sum_range_succ' (fun m => (moranMutQ B M).mulVec (sampleInj M m (u m)) z) M]
  have hsucc : ∀ m ∈ range M, (moranMutQ B M).mulVec (sampleInj M (m + 1) (u (m + 1))) z =
      sampleInj M (m + 1) (mutG B (u (m + 1))) z -
        (((m : ℝ) + 1) * m / M) * sampleInj M (m + 1) (u (m + 1)) z +
        (2 / (M : ℝ)) * sampleInj M m (mergeG (u (m + 1))) z := by
    intro m hm
    exact Q_sampleInj_succ B hB0 M m (by have := Finset.mem_range.1 hm; omega) (u (m + 1)) z
  rw [Finset.sum_congr rfl hsucc, Q_sampleInj_zero B hB0 M (u 0) z, add_zero]
  have hexp : ∀ m ∈ range (M + 1), sampleInj M m (dualGenF B M u m) z =
      sampleInj M m (mutG B (u m)) z - ((m : ℝ) * ((m : ℝ) - 1) / M) * sampleInj M m (u m) z +
        (if m + 1 ≤ M then (2 / (M : ℝ)) * sampleInj M m (mergeG (u (m + 1))) z else 0) := by
    intro m _
    unfold dualGenF
    rw [sampleInj_lin]
    congr 1
    by_cases h : m + 1 ≤ M
    · simp only [h, ite_true]
      exact sampleInj_const_mul M m _ _ z
    · simp only [h, ite_false]
      exact sampleInj_zero_fun M m z
  rw [Finset.sum_congr rfl hexp]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h0 : sampleInj M 0 (mutG B (u 0)) z = 0 := by
    simp [sampleInj, mutG]
  have hX : ∑ m ∈ range (M + 1), sampleInj M m (mutG B (u m)) z =
      ∑ m ∈ range M, sampleInj M (m + 1) (mutG B (u (m + 1))) z := by
    rw [Finset.sum_range_succ', h0, add_zero]
  have hY : ∑ m ∈ range (M + 1), ((m : ℝ) * ((m : ℝ) - 1) / M) * sampleInj M m (u m) z =
      ∑ m ∈ range M, (((m : ℝ) + 1) * m / M) * sampleInj M (m + 1) (u (m + 1)) z := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, zero_div, add_zero, Nat.cast_add, Nat.cast_one,
      add_sub_cancel_right]
  have hZ : ∑ m ∈ range (M + 1),
      (if m + 1 ≤ M then (2 / (M : ℝ)) * sampleInj M m (mergeG (u (m + 1))) z else 0) =
      ∑ m ∈ range M, (2 / (M : ℝ)) * sampleInj M m (mergeG (u (m + 1))) z := by
    rw [Finset.sum_range_succ]
    simp only [show ¬ (M + 1 ≤ M) from by omega, ↓reduceIte, add_zero]
    refine Finset.sum_congr rfl fun m hm => ?_
    simp only [show m + 1 ≤ M from by have := Finset.mem_range.1 hm; omega, ↓reduceIte]
  rw [hX, hY, hZ]

/--
Source: etheridge2009_orsay, 2, Definition 1.11, pp. 9–10; birkner_blath_mohle_steinrucken_tams2009,
sec. 5.2, eq. (5.4)–(5.5), p. 27. -/
abbrev DualIdx (E : Type*) (M : ℕ) := Σ m : Fin (M + 1), (Fin m → E)

/--
Source: etheridge2009_orsay, 2, Definition 1.11, pp. 9–10; birkner_blath_mohle_steinrucken_tams2009,
sec. 5.2, eq. (5.4)–(5.5), p. 27. -/
noncomputable def moranMutDualGen (B : Matrix E E ℝ) (M : ℕ) (u : DualIdx E M → ℝ) :
    DualIdx E M → ℝ := fun a =>
  (∑ k : Fin a.1, ∑ y, B (a.2 k) y * u ⟨a.1, Function.update a.2 k y⟩)
    - ((a.1 : ℝ) * ((a.1 : ℝ) - 1) / M) * u a
    + (if h : (a.1 : ℕ) + 1 ≤ M then
        (2 / (M : ℝ)) * ∑ l : Fin ((a.1 : ℕ) + 1), ∑ k : Fin a.1,
          (if (k : ℕ) < l then
            u ⟨⟨(a.1 : ℕ) + 1, by omega⟩, Fin.insertNth (α := fun _ => E) l (a.2 k) a.2⟩
          else 0)
      else 0)

/--
Source: etheridge2009_orsay, 2, Definition 1.11, pp. 9–10; birkner_blath_mohle_steinrucken_tams2009,
sec. 5.2, eq. (5.4)–(5.5), p. 27. -/
noncomputable def pairH (M : ℕ) (u : DualIdx E M → ℝ) (z : Fin M → E) : ℝ :=
  ∑ m : Fin (M + 1), sampleInj M m (fun w => u ⟨m, w⟩) z

private noncomputable def dualVecFam (M : ℕ) (u : DualIdx E M → ℝ) (m : ℕ) (w : Fin m → E) : ℝ :=
  if h : m ≤ M then u ⟨⟨m, Nat.lt_succ_of_le h⟩, w⟩ else 0

omit [Fintype E] [DecidableEq E] in
private theorem pairH_eq_family (M : ℕ) (u : DualIdx E M → ℝ) (z : Fin M → E) :
    pairH M u z = pairHF M (dualVecFam M u) z := by
  unfold pairH pairHF
  rw [← Fin.sum_univ_eq_sum_range (fun m => sampleInj M m (dualVecFam M u m) z) (M + 1)]
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  funext w
  simp [dualVecFam, Nat.lt_succ_iff.1 m.isLt]

omit [DecidableEq E] in
private theorem dualVecFam_gen (B : Matrix E E ℝ) (M : ℕ) (u : DualIdx E M → ℝ) (m : ℕ) (hm : m ≤ M)
    (w : Fin m → E) :
    dualVecFam M (moranMutDualGen B M u) m w = dualGenF B M (dualVecFam M u) m w := by
  simp only [dualVecFam, dualGenF, moranMutDualGen, mutG, mergeG, hm, dite_true]
  by_cases h : m + 1 ≤ M
  · simp only [h, ↓reduceDIte, ↓reduceIte]
    rfl
  · simp only [h, ↓reduceDIte, ↓reduceIte]

theorem moran_intertwine (B : Matrix E E ℝ) (hB0 : ∀ x, ∑ y, B x y = 0) (M : ℕ)
    (u : DualIdx E M → ℝ) (z : Fin M → E) :
    (moranMutQ B M).mulVec (pairH M u) z = pairH M (moranMutDualGen B M u) z := by
  have h1 : pairH M u = pairHF M (dualVecFam M u) := funext fun z => pairH_eq_family M u z
  rw [h1, moran_intertwine_family B hB0 M, pairH_eq_family]
  unfold pairHF
  refine Finset.sum_congr rfl fun m hm => ?_
  congr 1
  funext w
  exact (dualVecFam_gen B M u m (by have := Finset.mem_range.1 hm; omega) w).symm

/--
Source: etheridge2009_orsay, 2, Definition 1.11, pp. 9–10; birkner_blath_mohle_steinrucken_tams2009,
sec. 5.2, eq. (5.4)–(5.5), p. 27. -/
noncomputable def dualGenLin (B : Matrix E E ℝ) (M : ℕ) :
    (DualIdx E M → ℝ) →ₗ[ℝ] (DualIdx E M → ℝ) where
  toFun := moranMutDualGen B M
  map_add' u v := by
    funext a
    simp only [moranMutDualGen, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    by_cases h : (a.1 : ℕ) + 1 ≤ M
    · simp only [h, ↓reduceDIte, mul_add, Finset.sum_add_distrib, ite_add_zero]
      ring
    · simp only [h, ↓reduceDIte]
      ring
  map_smul' c u := by
    funext a
    simp only [moranMutDualGen, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    have e1 : ∀ x y, B (a.snd x) y * (c * u ⟨a.fst, Function.update a.snd x y⟩) =
        c * (B (a.snd x) y * u ⟨a.fst, Function.update a.snd x y⟩) := fun _ _ => by ring
    by_cases h : (a.1 : ℕ) + 1 ≤ M
    · simp only [h, ↓reduceDIte, mul_ite, mul_zero, Finset.mul_sum, mul_add, mul_sub, e1]
      have e2 : ∀ (x : Fin ((a.1 : ℕ) + 1)) (y : Fin a.1),
          (if (y : ℕ) < x then 2 / (M : ℝ) * (c * u ⟨⟨(a.1 : ℕ) + 1, by omega⟩,
            Fin.insertNth (α := fun _ => E) x (a.2 y) a.2⟩) else 0) =
          (if (y : ℕ) < x then c * (2 / (M : ℝ) * u ⟨⟨(a.1 : ℕ) + 1, by omega⟩,
            Fin.insertNth (α := fun _ => E) x (a.2 y) a.2⟩) else 0) := by
        intro x y; split_ifs <;> ring
      simp only [e2]
      ring
    · simp only [h, ↓reduceDIte, Finset.mul_sum, mul_add, mul_sub, e1]
      ring

private noncomputable def sampleMat (M : ℕ) : Matrix (Fin M → E) (DualIdx E M) ℝ := fun z a =>
  ((M.descFactorial a.1 : ℝ))⁻¹ *
    ∑ b : Fin a.1 ↪ Fin M, (if (fun i => z (b i)) = a.2 then (1 : ℝ) else 0)

private theorem pairH_eq_mulVec (M : ℕ) (u : DualIdx E M → ℝ) :
    pairH M u = (sampleMat M).mulVec u := by
  funext z
  simp only [pairH, Matrix.mulVec, dotProduct, sampleMat]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold sampleInj
  symm
  have h1 : ∀ w : Fin m → E, (((M.descFactorial m : ℝ))⁻¹ *
      ∑ b : Fin m ↪ Fin M, (if (fun i => z (b i)) = w then (1 : ℝ) else 0)) * u ⟨m, w⟩ =
      ((M.descFactorial m : ℝ))⁻¹ * ∑ b : Fin m ↪ Fin M,
        ((if (fun i => z (b i)) = w then (1 : ℝ) else 0) * u ⟨m, w⟩) := fun w => by
    rw [mul_assoc, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun w _ => h1 w, ← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  simp [ite_mul]

/--
Source: etheridge2009_orsay, 2, Definition 1.11, pp. 9–10; birkner_blath_mohle_steinrucken_tams2009,
sec. 5.2, eq. (5.4)–(5.5), p. 27. -/
noncomputable def dualGenMatrix (B : Matrix E E ℝ) (M : ℕ) : Matrix (DualIdx E M) (DualIdx E M) ℝ :=
  LinearMap.toMatrix' (dualGenLin B M)

private theorem dualGenMatrix_mulVec (B : Matrix E E ℝ) (M : ℕ) (u : DualIdx E M → ℝ) :
    (dualGenMatrix B M).mulVec u = moranMutDualGen B M u := by
  have := Matrix.toLin'_toMatrix' (dualGenLin B M)
  rw [dualGenMatrix, ← Matrix.toLin'_apply, this]
  rfl

private theorem moran_intertwine_matrix (B : Matrix E E ℝ) (hB0 : ∀ x, ∑ y, B x y = 0) (M : ℕ) :
    moranMutQ B M * sampleMat M = sampleMat M * dualGenMatrix B M := by
  ext z a'
  have h1 : (fun z' => sampleMat M z' a') = pairH M (Pi.single a' 1) := by
    rw [pairH_eq_mulVec]
    funext z'
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have h2 : (moranMutQ B M * sampleMat M : Matrix (Fin M → E) (DualIdx E M) ℝ) z a' =
      (moranMutQ B M).mulVec (fun z' => sampleMat M z' a') z := by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [h2, h1, moran_intertwine B hB0, pairH_eq_mulVec]
  have h3 : moranMutDualGen B M (Pi.single a' 1) = fun a => dualGenMatrix B M a a' := by
    rw [← dualGenMatrix_mulVec]
    funext a
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [h3]
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

/--
Source: etheridge2009_orsay, 2, Definition 1.11, pp. 9–10; birkner_blath_mohle_steinrucken_tams2009,
sec. 5.2, eq. (5.4)–(5.5), p. 27. -/
noncomputable def moranMutRateChain (B : Matrix E E ℝ) (hB : ∀ x y, x ≠ y → 0 ≤ B x y)
    (hB0 : ∀ x, ∑ y, B x y = 0) (M : ℕ) : Rhone.MarkovChain.RateChain (Fin M → E) where
  Q := moranMutQ B M
  off_diag_nonneg z z' hne := by
    have hne' : z' ≠ z := fun h => hne h.symm
    unfold moranMutQ
    refine add_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun y _ => ?_)
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_))
    · by_cases h : z' = Function.update z i y
      · have hy : y ≠ z i := by
          rintro rfl
          exact hne' (by rw [h, Function.update_eq_self])
        simp only [h, ite_true, mul_one]
        exact hB _ _ hy.symm
      · simp [h]
    · by_cases h : i = j
      · simp [h]
      · simp only [h, hne', ite_false, sub_zero]
        exact ite_nonneg zero_le_one le_rfl
  row_sum z := by
    have := moranMutQ_mulVec B M (fun _ => (1 : ℝ)) z
    simp only [mul_one, sub_self, ite_self, Finset.sum_const_zero, mul_zero, add_zero,
      hB0] at this
    simpa [Matrix.mulVec, dotProduct] using this

open NormedSpace in
/--
Source: etheridge2009_orsay, 2, Definition 1.11, pp. 9–10; birkner_blath_mohle_steinrucken_tams2009,
sec. 5.2, eq. (5.4)–(5.5), p. 27. -/
theorem moran_mutation_function_duality (B : Matrix E E ℝ) (hB : ∀ x y, x ≠ y → 0 ≤ B x y)
    (hB0 : ∀ x, ∑ y, B x y = 0) (M : ℕ) (t : ℝ) (u0 : DualIdx E M → ℝ) (z : Fin M → E) :
    ((moranMutRateChain B hB hB0 M).semigroup t).mulVec (pairH M u0) z =
      pairH M ((exp (t • dualGenMatrix B M)).mulVec u0) z := by
  have h := Rhone.MarkovChain.RateChain.exp_mul_eq_mul_exp
    (A := t • moranMutQ B M) (B := t • dualGenMatrix B M) (H := sampleMat M)
    (by rw [Matrix.smul_mul, Matrix.mul_smul, moran_intertwine_matrix B hB0 M])
  rw [pairH_eq_mulVec, pairH_eq_mulVec, Matrix.mulVec_mulVec]
  unfold Rhone.MarkovChain.RateChain.semigroup
  rw [show (moranMutRateChain B hB hB0 M).Q = moranMutQ B M from rfl, h, ← Matrix.mulVec_mulVec]

/-- Source: etheridge2009_orsay, 2, Definition 1.11, pp. 9–10. -/
noncomputable def moranTestVec (M n : ℕ) (f : (Fin n → E) → ℝ) : DualIdx E M → ℝ := fun a =>
  if h : (a.1 : ℕ) = n then f (fun i => a.2 (Fin.cast h.symm i)) else 0

omit [Fintype E] [DecidableEq E] in
private theorem pairH_testVec (M n : ℕ) (hn : n ≤ M) (f : (Fin n → E) → ℝ) (z : Fin M → E) :
    pairH M (moranTestVec M n f) z = sampleInj M n f z := by
  classical
  unfold pairH
  rw [Finset.sum_eq_single (⟨n, Nat.lt_succ_of_le hn⟩ : Fin (M + 1))]
  · congr 1
    funext w
    simp [moranTestVec]
  · intro m _ hm
    have : (fun w : Fin (m : ℕ) → E => moranTestVec M n f ⟨m, w⟩) = fun _ => 0 := by
      funext w
      have hmn : (m : ℕ) ≠ n := fun h => hm (Fin.ext h)
      simp [moranTestVec, hmn]
    rw [this]
    exact sampleInj_zero_fun M m z
  · intro h
    exact absurd (mem_univ _) h

open NormedSpace in
/--
Source: etheridge2009_orsay, 2, Definition 1.11, pp. 9–10; birkner_blath_mohle_steinrucken_tams2009,
sec. 5.2, eq. (5.4)–(5.5), p. 27. -/
theorem moran_mutation_function_duality_sample (B : Matrix E E ℝ)
    (hB : ∀ x y, x ≠ y → 0 ≤ B x y) (hB0 : ∀ x, ∑ y, B x y = 0) (M n : ℕ) (hn : n ≤ M)
    (f : (Fin n → E) → ℝ) (t : ℝ) (z : Fin M → E) :
    ∑ z' : Fin M → E, (moranMutRateChain B hB hB0 M).semigroup t z z' * sampleInj M n f z' =
      pairH M ((exp (t • dualGenMatrix B M)).mulVec (moranTestVec M n f)) z := by
  have h := moran_mutation_function_duality B hB hB0 M t (moranTestVec M n f) z
  have h1 : pairH M (moranTestVec M n f) = fun z' => sampleInj M n f z' :=
    funext fun z' => pairH_testVec M n hn f z'
  rw [h1] at h
  simpa [Matrix.mulVec, dotProduct] using h

open NormedSpace in
/--
Source: etheridge2009_orsay, 2, Definition 1.11, pp. 9–10; birkner_blath_mohle_steinrucken_tams2009,
sec. 5.2, eq. (5.4)–(5.5), p. 27. -/
theorem cannings_mutation_function_duality (B : Matrix E E ℝ)
    (hB : ∀ x y, x ≠ y → 0 ≤ B x y) (hB0 : ∀ x, ∑ y, B x y = 0) (M : ℕ) (t : ℝ)
    (u0 : DualIdx E M → ℝ) (z : Fin M → E) :
    ((moranMutRateChain B hB hB0 M).semigroup t).mulVec (pairH M u0) z =
      pairH M ((exp (t • dualGenMatrix B M)).mulVec u0) z :=
  moran_mutation_function_duality B hB hB0 M t u0 z

end Rhone.Coalescent
