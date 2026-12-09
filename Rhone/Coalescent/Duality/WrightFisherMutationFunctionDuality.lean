/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Function-valued duality for the Wright–Fisher model with mutation on a finite type space

Source: etheridge2009_orsay, 2, Definition 1.11, pp. 9–10. -/

@[expose] public section

namespace Rhone.Coalescent

open Finset

variable {E : Type*} [Fintype E]

/-- Source: etheridge2009_orsay, 2, Definition 1.11, pp. 9–10. -/
noncomputable def rk {n M : ℕ} (a : Fin n → Fin M) (i : Fin n) : Fin (univ.image a).card :=
  (univ.image a).equivFin ⟨a i, mem_image_of_mem a (mem_univ i)⟩

private theorem rk_eq_iff {n M : ℕ} (a : Fin n → Fin M) (i j : Fin n) :
    rk a i = rk a j ↔ a i = a j := by
  unfold rk
  rw [Equiv.apply_eq_iff_eq]
  simp

private theorem rk_surjective {n M : ℕ} (a : Fin n → Fin M) : Function.Surjective (rk a) := by
  intro k
  obtain ⟨i, -, hi⟩ := mem_image.1 ((univ.image a).equivFin.symm k).2
  refine ⟨i, ?_⟩
  unfold rk
  have : (⟨a i, mem_image_of_mem a (mem_univ i)⟩ : (univ.image a)) =
      (univ.image a).equivFin.symm k := Subtype.ext hi
  rw [this, Equiv.apply_symm_apply]

private theorem exists_emb_of_ker {n M : ℕ} (a c : Fin n → Fin M)
    (h : ∀ i j, a i = a j ↔ c i = c j) :
    ∃ b : Fin (univ.image a).card ↪ Fin M, (fun i => b (rk a i)) = c := by
  choose g hg using rk_surjective a
  refine ⟨⟨fun k => c (g k), ?_⟩, ?_⟩
  · intro k k' hkk
    have h1 : a (g k) = a (g k') := (h _ _).2 hkk
    rw [← hg k, ← hg k']
    exact (rk_eq_iff a _ _).2 h1
  · funext i
    change c (g (rk a i)) = c i
    have : a (g (rk a i)) = a i := (rk_eq_iff a _ _).1 (hg _)
    exact ((h _ _).1 this)

private theorem sum_emb_eq {n M : ℕ} (a : Fin n → Fin M) (G : (Fin n → Fin M) → ℝ) :
    ∑ b : Fin (univ.image a).card ↪ Fin M, G (fun i => b (rk a i)) =
      ∑ c ∈ univ.filter (fun c : Fin n → Fin M => ∀ i j, a i = a j ↔ c i = c j), G c := by
  refine Finset.sum_bij (fun b _ => fun i => b (rk a i)) ?_ ?_ ?_ ?_
  · intro b _
    simp only [mem_filter, mem_univ, true_and]
    intro i j
    rw [← rk_eq_iff, b.injective.eq_iff]
  · intro b _ b' _ h
    refine DFunLike.ext _ _ fun k => ?_
    obtain ⟨i, rfl⟩ := rk_surjective a k
    exact congrFun h i
  · intro c hc
    simp only [mem_filter, mem_univ, true_and] at hc
    obtain ⟨b, hb⟩ := exists_emb_of_ker a c hc
    exact ⟨b, mem_univ _, hb⟩
  · intro b _
    rfl

private theorem card_image_eq_of_ker {n M : ℕ} (a c : Fin n → Fin M)
    (h : ∀ i j, a i = a j ↔ c i = c j) :
    (univ.image c).card = (univ.image a).card := by
  obtain ⟨b, rfl⟩ := exists_emb_of_ker a c h
  have : univ.image (fun i => b (rk a i)) = univ.image b := by
    ext x
    simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨_, hi⟩
    · rintro ⟨k, hk⟩
      obtain ⟨i, rfl⟩ := rk_surjective a k
      exact ⟨i, hk⟩
  rw [this, card_image_of_injective _ b.injective]
  simp

private theorem card_ker {n M : ℕ} (a : Fin n → Fin M) :
    (univ.filter (fun c : Fin n → Fin M => ∀ i j, a i = a j ↔ c i = c j)).card =
      M.descFactorial (univ.image a).card := by
  have h := sum_emb_eq a (fun _ => (1 : ℝ))
  simp only [sum_const, nsmul_eq_mul, mul_one, card_univ, Fintype.card_embedding_eq,
    Fintype.card_fin] at h
  exact_mod_cast h.symm

private theorem sum_ker_normalised {n M : ℕ} (G : (Fin n → Fin M) → ℝ) :
    ∑ a : Fin n → Fin M, ((M.descFactorial (univ.image a).card : ℝ))⁻¹ *
      ∑ b : Fin (univ.image a).card ↪ Fin M, G (fun i => b (rk a i)) = ∑ c, G c := by
  simp_rw [sum_emb_eq, Finset.sum_filter, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hpos : (M.descFactorial (univ.image c).card : ℝ) ≠ 0 := by
    have : (univ.image c).card ≤ M := by simpa using Finset.card_le_univ (univ.image c)
    exact_mod_cast (Nat.descFactorial_pos.2 this).ne'
  have h1 : ∀ a : Fin n → Fin M,
      ((M.descFactorial (univ.image a).card : ℝ))⁻¹ *
          (if ∀ i j, a i = a j ↔ c i = c j then G c else 0) =
        if ∀ i j, a i = a j ↔ c i = c j then
          ((M.descFactorial (univ.image c).card : ℝ))⁻¹ * G c
          else 0 := by
    intro a
    split_ifs with h
    · rw [card_image_eq_of_ker a c h]
    · simp
  simp_rw [h1]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hc : (univ.filter (fun a : Fin n → Fin M => ∀ i j, a i = a j ↔ c i = c j)).card =
      M.descFactorial (univ.image c).card := by
    rw [← card_ker c]
    congr 1
    refine Finset.filter_congr fun a _ => ?_
    exact ⟨fun h i j => (h i j).symm, fun h i j => (h i j).symm⟩
  rw [hc]
  field_simp

private theorem sum_prod_marginal {n M : ℕ} (b : Fin n ↪ Fin M) (q : E → ℝ)
    (hq : ∑ x, q x = 1)
    (g : (Fin n → E) → ℝ) :
    ∑ z : Fin M → E, (∏ i, q (z i)) * g (fun k => z (b k)) =
      ∑ y : Fin n → E, (∏ k, q (y k)) * g y := by
  classical
  let p : Fin M → Prop := fun i => i ∈ Set.range b
  let e1 : Fin n ≃ {i // p i} := Equiv.ofInjective b b.injective
  let Φ : (Fin n → E) × ({i // ¬ p i} → E) ≃ (Fin M → E) :=
    ((Equiv.prodCongr (Equiv.arrowCongr e1 (Equiv.refl E)) (Equiv.refl _)).trans
      (Equiv.piEquivPiSubtypeProd p (fun _ => E)).symm)
  have hzp : ∀ (y : Fin n → E) (v : {i // ¬ p i} → E) (i : {i // p i}),
      Φ (y, v) i = y (e1.symm i) := by
    intro y v i
    simp only [Φ, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map,
      Equiv.piEquivPiSubtypeProd_symm_apply,
      Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id_eq]
    simp [i.2]
  have hzn : ∀ (y : Fin n → E) (v : {i // ¬ p i} → E) (j : {i // ¬ p i}),
      Φ (y, v) j = v j := by
    intro y v j
    simp only [Φ, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map,
      Equiv.piEquivPiSubtypeProd_symm_apply,
      Equiv.coe_refl, id_eq]
    simp [j.2]
  have hz1 : ∀ (y : Fin n → E) (v : {i // ¬ p i} → E) (k : Fin n),
      Φ (y, v) (b k) = y k := by
    intro y v k
    have := hzp y v ⟨b k, ⟨k, rfl⟩⟩
    rw [this]
    congr 1
    exact (Equiv.ofInjective_symm_apply b.injective k).symm ▸ rfl
  have hprod : ∀ (y : Fin n → E) (v : {i // ¬ p i} → E),
      ∏ i, q (Φ (y, v) i) = (∏ k, q (y k)) * ∏ j : {i // ¬ p i}, q (v j) := by
    intro y v
    have h1 : ∏ i : {i // p i}, q (Φ (y, v) i) = ∏ k, q (y k) := by
      simp_rw [hzp]
      exact Fintype.prod_equiv e1.symm (fun i => q (y (e1.symm i))) (fun k => q (y k))
        (fun i => rfl)
    have h2 : ∏ j : {i // ¬ p i}, q (Φ (y, v) j) = ∏ j : {i // ¬ p i}, q (v j) := by
      simp_rw [hzn]
    rw [← Fintype.prod_subtype_mul_prod_subtype p (fun i => q (Φ (y, v) i))]
    convert congrArg₂ (· * ·) h1 h2 using 2
    all_goals first | rfl | congr!
  rw [← Equiv.sum_comp Φ, Fintype.sum_prod_type]
  have hv : ∑ v : {i // ¬ p i} → E, ∏ j : {i // ¬ p i}, q (v j) = 1 := by
    rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum]
    simp [hq]
  simp_rw [hprod, hz1]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum, hv, mul_one]

/--
Source: etheridge2009_orsay, 2, Definition 1.11, pp. 9–10; birkner_blath_mohle_steinrucken_tams2009,
sec. 5.2, eq. (5.4)–(5.5), p. 27. -/
noncomputable def sampleInj (M n : ℕ) (f : (Fin n → E) → ℝ) (z : Fin M → E) : ℝ :=
  ((M.descFactorial n : ℝ))⁻¹ * ∑ b : Fin n ↪ Fin M, f fun i => z (b i)

/--
Source: etheridge2009_orsay, 2, Definition 1.11, pp. 9–10; birkner_blath_mohle_steinrucken_tams2009,
sec. 5.2, eq. (5.4)–(5.5), p. 27. -/
noncomputable def wfMutKernel (K : Matrix E E ℝ) (M : ℕ) (z z' : Fin M → E) : ℝ :=
  ∏ i, ((M : ℝ)⁻¹ * ∑ j, K (z j) (z' i))

/--
Source: etheridge2009_orsay, 2, Definition 1.11, pp. 9–10; birkner_blath_mohle_steinrucken_tams2009,
sec. 5.2, eq. (5.4)–(5.5), p. 27. -/
noncomputable def mutDualTest (K : Matrix E E ℝ) {n M : ℕ} (f : (Fin n → E) → ℝ)
    (a : Fin n → Fin M) : (Fin (Finset.univ.image a).card → E) → ℝ :=
  fun w => ∑ y : Fin n → E, (∏ i, K (w (rk a i)) (y i)) * f y

/--
Source: etheridge2009_orsay, 2, Definition 1.11, pp. 9–10; birkner_blath_mohle_steinrucken_tams2009,
sec. 5.2, eq. (5.4)–(5.5), p. 27. -/
noncomputable def mutDualExp (K : Matrix E E ℝ) (M : ℕ) :
    ℕ → (n : ℕ) → ((Fin n → E) → ℝ) → (Fin M → E) → ℝ
  | 0, n, f, z => sampleInj M n f z
  | t + 1, n, f, z =>
      ((M : ℝ) ^ n)⁻¹ * ∑ a : Fin n → Fin M,
        mutDualExp K M t (Finset.univ.image a).card (mutDualTest K f a) z

/--
Source: etheridge2009_orsay, 2, Definition 1.11, pp. 9–10; birkner_blath_mohle_steinrucken_tams2009,
sec. 5.2, eq. (5.4)–(5.5), p. 27. -/
theorem wfMutKernel_sampleInj_step (K : Matrix E E ℝ) (hK1 : ∀ x, ∑ y, K x y = 1) (M n : ℕ)
    (hn : n ≤ M)
    (f : (Fin n → E) → ℝ) (z : Fin M → E) :
    ∑ z' : Fin M → E, wfMutKernel K M z z' * sampleInj M n f z' =
      ((M : ℝ) ^ n)⁻¹ * ∑ a : Fin n → Fin M,
        sampleInj M (Finset.univ.image a).card (mutDualTest K f a) z := by
  classical
  rcases Nat.eq_zero_or_pos M with hM | hM
  · subst hM
    obtain rfl : n = 0 := by omega
    simp [wfMutKernel, sampleInj, mutDualTest]
    congr 1
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  let q : E → ℝ := fun x => (M : ℝ)⁻¹ * ∑ j, K (z j) x
  have hq : ∑ x, q x = 1 := by
    simp only [q, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    simp [hK1]
    field_simp
  have hdF : (M.descFactorial n : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.2 hn).ne'
  have hcard : (Fintype.card (Fin n ↪ Fin M) : ℝ) = M.descFactorial n := by
    rw [Fintype.card_embedding_eq]; simp
  set ψ : ℝ := ∑ y : Fin n → E, (∏ k, q (y k)) * f y with hψ
  have hL : ∑ z' : Fin M → E, wfMutKernel K M z z' * sampleInj M n f z' = ψ := by
    unfold sampleInj
    have h1 : ∀ z' : Fin M → E, wfMutKernel K M z z' *
        (((M.descFactorial n : ℝ))⁻¹ * ∑ b : Fin n ↪ Fin M, f fun i => z' (b i)) =
        ((M.descFactorial n : ℝ))⁻¹ *
          ∑ b : Fin n ↪ Fin M, (∏ i, q (z' i)) * f fun i => z' (b i) := by
      intro z'
      have hP : wfMutKernel K M z z' = ∏ i, q (z' i) := rfl
      rw [hP, mul_left_comm]
      congr 1
      rw [Finset.mul_sum]
    simp_rw [h1]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [sum_prod_marginal _ q hq f]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    field_simp
    rfl
  have hR : ((M : ℝ) ^ n)⁻¹ * ∑ a : Fin n → Fin M,
        sampleInj M (Finset.univ.image a).card (mutDualTest K f a) z = ψ := by
    let G : (Fin n → Fin M) → ℝ := fun c =>
      ∑ y : Fin n → E, (∏ i, K (z (c i)) (y i)) * f y
    have h2 := sum_ker_normalised G
    have h3 : ∀ a : Fin n → Fin M,
        sampleInj M (Finset.univ.image a).card (mutDualTest K f a) z =
        ((M.descFactorial (univ.image a).card : ℝ))⁻¹ *
          ∑ b : Fin (univ.image a).card ↪ Fin M, G (fun i => b (rk a i)) := fun a => rfl
    simp_rw [h3, h2]
    simp only [G]
    rw [Finset.sum_comm]
    have h4 : ∀ y : Fin n → E, ∑ c : Fin n → Fin M, (∏ i, K (z (c i)) (y i)) * f y =
        (∏ i, ∑ j, K (z j) (y i)) * f y := by
      intro y
      rw [← Finset.sum_mul]
      congr 1
      rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    simp_rw [h4]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [q, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [inv_pow]
    ring
  rw [hL, hR]

variable [DecidableEq E]

/--
Source: etheridge2009_orsay, 2, Definition 1.11, pp. 9–10; birkner_blath_mohle_steinrucken_tams2009,
sec. 5.2, eq. (5.4)–(5.5), p. 27. -/
theorem wfMutation_function_duality (K : Matrix E E ℝ) (hK1 : ∀ x, ∑ y, K x y = 1)
    (M t : ℕ) : ∀ (n : ℕ), n ≤ M → ∀ (f : (Fin n → E) → ℝ) (z : Fin M → E),
    ∑ z' : Fin M → E,
        ((Matrix.of (wfMutKernel K M) : Matrix (Fin M → E) (Fin M → E) ℝ) ^ t) z z' *
        sampleInj M n f z' = mutDualExp K M t n f z := by
  induction t with
  | zero =>
    intro n hn f z
    simp [mutDualExp, Matrix.one_apply]
  | succ t ih =>
    intro n hn f z
    simp only [pow_succ, Matrix.mul_apply, mutDualExp]
    have h2 : ∑ x : Fin M → E, (∑ j : Fin M → E,
        ((Matrix.of (wfMutKernel K M) : Matrix (Fin M → E) (Fin M → E) ℝ) ^ t) z j *
          (Matrix.of (wfMutKernel K M) : Matrix (Fin M → E) (Fin M → E) ℝ) j x) *
            sampleInj M n f x =
        ∑ j : Fin M → E,
          ((Matrix.of (wfMutKernel K M) : Matrix (Fin M → E) (Fin M → E) ℝ) ^ t) z j *
            ∑ x : Fin M → E, wfMutKernel K M j x * sampleInj M n f x := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by simp only [Matrix.of_apply]; ring
    rw [h2]
    simp_rw [wfMutKernel_sampleInj_step K hK1 M n hn f]
    have h3 : ∀ j : Fin M → E,
        ((Matrix.of (wfMutKernel K M) : Matrix (Fin M → E) (Fin M → E) ℝ) ^ t) z j *
          (((M : ℝ) ^ n)⁻¹ * ∑ a : Fin n → Fin M,
            sampleInj M (Finset.univ.image a).card (mutDualTest K f a) j) =
        ((M : ℝ) ^ n)⁻¹ * ∑ a : Fin n → Fin M,
          ((Matrix.of (wfMutKernel K M) : Matrix (Fin M → E) (Fin M → E) ℝ) ^ t) z j *
            sampleInj M (Finset.univ.image a).card (mutDualTest K f a) j := fun j => by
      rw [mul_left_comm, Finset.mul_sum]
    simp_rw [h3]
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    have hr : (Finset.univ.image a).card ≤ M := by
      have := Finset.card_image_le (s := (Finset.univ : Finset (Fin n))) (f := a)
      simp at this
      omega
    exact ih _ hr _ z

/--
Source: etheridge2009_orsay, 2, Definition 1.11, pp. 9–10; birkner_blath_mohle_steinrucken_tams2009,
sec. 5.2, eq. (5.4)–(5.5), p. 27. -/
theorem wf_haploid_mutation_function_duality (K : Matrix E E ℝ) (hK1 : ∀ x, ∑ y, K x y = 1)
    (N n t : ℕ) (hn : n ≤ N) (f : (Fin n → E) → ℝ) (z : Fin N → E) :
    ∑ z' : Fin N → E,
        ((Matrix.of (wfMutKernel K N) : Matrix (Fin N → E) (Fin N → E) ℝ) ^ t) z z' *
        sampleInj N n f z' = mutDualExp K N t n f z :=
  wfMutation_function_duality K hK1 N t n hn f z

/--
Source: etheridge2009_orsay, 2, Definition 1.11, pp. 9–10; birkner_blath_mohle_steinrucken_tams2009,
sec. 5.2, eq. (5.4)–(5.5), p. 27. -/
theorem wf_diploid_mutation_function_duality (K : Matrix E E ℝ) (hK1 : ∀ x, ∑ y, K x y = 1)
    (N n t : ℕ) (hn : n ≤ 2 * N) (f : (Fin n → E) → ℝ) (z : Fin (2 * N) → E) :
    ∑ z' : Fin (2 * N) → E,
        ((Matrix.of (wfMutKernel K (2 * N)) :
          Matrix (Fin (2 * N) → E) (Fin (2 * N) → E) ℝ) ^ t)
          z z' * sampleInj (2 * N) n f z' = mutDualExp K (2 * N) t n f z :=
  wfMutation_function_duality K hK1 (2 * N) t n hn f z

end Rhone.Coalescent
