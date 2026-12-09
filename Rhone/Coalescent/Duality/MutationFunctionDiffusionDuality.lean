/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Diffusion.WeakSelectionGenerator
public import Rhone.Coalescent.Duality.WrightFisherWeylMutationProcess
public import Rhone.Diffusion.WrightFisher.Selection.MutationLaw
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Fin.VecNotation

/-!
# Function-valued mutation-coalescence duality for finite-type Wright–Fisher diffusions

Source: birkner_blath_mohle_steinrucken_tams2009, sec. 5.2, eqs. (5.4)–(5.5), p. 27. -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent

open Finset MvPolynomial MeasureTheory Rhone.Diffusion Rhone.MarkovChain
open scoped NNReal

section MultiType

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Polynomial pairing `⟨ρ, z^n⟩ = ∑_y ρ(y) ∏_k z_{y_k}` on a finite type space `E`.
Source: birkner_blath_mohle_steinrucken_tams2009, sec. 5.2, eqs. (5.4)–(5.5), p. 27. -/
def typePairing {n : ℕ} (ρ : (Fin n → E) → ℝ) : MvPolynomial E ℝ :=
  ∑ y : Fin n → E, C (ρ y) * ∏ k : Fin n, X (y k)

/-- Forward generator of the finite-type Wright–Fisher / Kingman Fleming–Viot diffusion with
pair rate `c0` and mutation rate matrix `B` (`(z B)_i = ∑_j z_j B_{ji}`).
Source: birkner_blath_mohle_steinrucken_tams2009, sec. 5.2, eqs. (5.4)–(5.5), p. 27. -/
def wfMutFVGen (c0 : ℝ) (B : E → E → ℝ) (f : MvPolynomial E ℝ) : MvPolynomial E ℝ :=
  C (c0 / 2) *
      (∑ i : E, ∑ j : E, X i * (C (if i = j then (1 : ℝ) else 0) - X j) *
        pderiv i (pderiv j f)) +
    ∑ i : E, (∑ j : E, C (B j i) * X j) * pderiv i f

/-- Dual mutation action `(B_k ρ)(y) = ∑_v B(y_k, v) ρ(y[k ↦ v])` on coordinate `k`.
Source: birkner_blath_mohle_steinrucken_tams2009, sec. 5.2, eqs. (5.4)–(5.5), p. 27. -/
def mutCoordOp (B : E → E → ℝ) {n : ℕ} (k : Fin n) (ρ : (Fin n → E) → ℝ) :
    (Fin n → E) → ℝ :=
  fun y => ∑ v : E, B (y k) v * ρ (Function.update y k v)

/-- Coalescence merger term `⟨Φ_{kl} ρ, z^{n-1}⟩ - ⟨ρ, z^n⟩` for lineages `k` and `l`.
Source: birkner_blath_mohle_steinrucken_tams2009, sec. 5.2, eqs. (5.4)–(5.5), p. 27. -/
def mergePairTerm {n : ℕ} (k l : Fin n) (ρ : (Fin n → E) → ℝ) : MvPolynomial E ℝ :=
  ∑ y : Fin n → E, C (ρ y) *
    ((if y k = y l then X (y k) else 0) - X (y k) * X (y l)) *
    ∏ m ∈ (univ.erase k).erase l, X (y m)

/-- Dual generator on `⟨ρ, z^n⟩` combining per-coordinate mutation and pairwise mergers.
Source: birkner_blath_mohle_steinrucken_tams2009, sec. 5.2, eqs. (5.4)–(5.5), p. 27. -/
def mutDualPolyGen (c0 : ℝ) (B : E → E → ℝ) {n : ℕ} (ρ : (Fin n → E) → ℝ) :
    MvPolynomial E ℝ :=
  (∑ k : Fin n, typePairing (mutCoordOp B k ρ)) +
    C (c0 / 2) * ∑ k : Fin n, ∑ l ∈ univ.erase k, mergePairTerm k l ρ

omit [Fintype E] [DecidableEq E] in
private theorem pderiv_C_mul_poly (i : E) (a : ℝ) (f : MvPolynomial E ℝ) :
    pderiv i (C a * f) = C a * pderiv i f := by
  rw [Derivation.leibniz, pderiv_C, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]

omit [Fintype E] in
private theorem pderiv_prod_X {n : ℕ} (i : E) (y : Fin n → E) :
    pderiv i (∏ k : Fin n, (X (y k) : MvPolynomial E ℝ)) =
      ∑ k : Fin n, (if y k = i then (1 : MvPolynomial E ℝ) else 0) *
        ∏ m ∈ univ.erase k, X (y m) := by
  rw [Rhone.Diffusion.derivation_prod]
  refine sum_congr rfl fun k _ => ?_
  by_cases h : y k = i
  · simp [pderiv_X, h]
  · simp [pderiv_X, h]

omit [Fintype E] in
private theorem pderiv_pderiv_prod_X {n : ℕ} (i j : E) (y : Fin n → E) :
    pderiv i (pderiv j (∏ k : Fin n, (X (y k) : MvPolynomial E ℝ))) =
      ∑ k : Fin n, ∑ l ∈ univ.erase k,
        (if y k = j then (1 : MvPolynomial E ℝ) else 0) *
        (if y l = i then (1 : MvPolynomial E ℝ) else 0) *
        ∏ m ∈ (univ.erase k).erase l, X (y m) := by
  rw [pderiv_prod_X, map_sum]
  refine sum_congr rfl fun k _ => ?_
  by_cases hkj : y k = j
  · simp only [hkj, ↓reduceIte, one_mul]
    rw [Rhone.Diffusion.derivation_prod]
    refine sum_congr rfl fun l _ => ?_
    by_cases hli : y l = i
    · simp [pderiv_X, hli]
    · simp [pderiv_X, hli]
  · simp [hkj]

private theorem wfMutFVGen_diff_monomial {n : ℕ} (y : Fin n → E) :
    (∑ i : E, ∑ j : E, X i * (C (if i = j then (1 : ℝ) else 0) - X j) *
      pderiv i (pderiv j (∏ k : Fin n, (X (y k) : MvPolynomial E ℝ)))) =
      ∑ k : Fin n, ∑ l ∈ univ.erase k,
        ((if y k = y l then X (y k) else 0) - X (y k) * X (y l)) *
        ∏ m ∈ (univ.erase k).erase l, X (y m) := by
  simp only [pderiv_pderiv_prod_X, mul_sum]
  conv_lhs => arg 2; ext i; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  conv_lhs => arg 2; ext i; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_eq_single (y l)]
  · rw [sum_eq_single (y k)]
    · by_cases h : y k = y l
      · rw [h]
        simp only [↓reduceIte, map_one, one_mul]
        ring
      · simp only [h, Ne.symm h, ↓reduceIte, map_zero, one_mul]
        ring
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  · intro i _ hi
    exact sum_eq_zero fun j _ => by simp [Ne.symm hi]
  · simp

private def updateSwapEquiv {n : ℕ} (k : Fin n) :
    ((Fin n → E) × E) ≃ ((Fin n → E) × E) where
  toFun p := (Function.update p.1 k p.2, p.1 k)
  invFun p := (Function.update p.1 k p.2, p.1 k)
  left_inv p := by
    ext : 1
    · simp [Function.update_idem, Function.update_eq_self]
    · simp
  right_inv p := by
    ext : 1
    · simp [Function.update_idem, Function.update_eq_self]
    · simp

omit [Fintype E] [DecidableEq E] in
private theorem prod_X_update {n : ℕ} (y : Fin n → E) (k : Fin n) (v : E) :
    X v * (∏ m ∈ univ.erase k, (X (y m) : MvPolynomial E ℝ)) =
      ∏ m : Fin n, X (Function.update y k v m) := by
  rw [← mul_prod_erase univ (fun m => (X (Function.update y k v m) : MvPolynomial E ℝ))
    (mem_univ k), Function.update_self]
  congr 1
  refine prod_congr rfl fun m hm => ?_
  rw [Function.update_of_ne (ne_of_mem_erase hm)]

omit [DecidableEq E] in
private theorem wfMutFVGen_drift_pairing (B : E → E → ℝ) {n : ℕ} (ρ : (Fin n → E) → ℝ) :
    (∑ i : E, (∑ j : E, C (B j i) * X j) * pderiv i (typePairing ρ)) =
      ∑ k : Fin n, typePairing (mutCoordOp B k ρ) := by
  classical
  have hp : ∀ i : E, pderiv i (typePairing ρ) =
      ∑ y : Fin n → E, C (ρ y) * ∑ k : Fin n,
        (if y k = i then (1 : MvPolynomial E ℝ) else 0) * ∏ m ∈ univ.erase k, X (y m) := by
    intro i
    simp only [typePairing, map_sum, pderiv_C_mul_poly, pderiv_prod_X]
  simp only [hp, mul_sum]
  conv_lhs => arg 2; ext i; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  have hcollapse :
      (∑ i : E, ∑ y : Fin n → E, (∑ j : E, C (B j i) * X j) *
        (C (ρ y) * ((if y k = i then (1 : MvPolynomial E ℝ) else 0) *
          ∏ m ∈ univ.erase k, X (y m)))) =
      ∑ p : (Fin n → E) × E,
        C (B p.2 (p.1 k) * ρ p.1) * ∏ m : Fin n, X (Function.update p.1 k p.2 m) := by
    rw [sum_comm, Fintype.sum_prod_type]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_eq_single (y k)]
    · simp only [↓reduceIte, one_mul, sum_mul]
      refine sum_congr rfl fun j _ => ?_
      rw [← prod_X_update y k j, map_mul]
      ring
    · intro i _ hi
      simp [Ne.symm hi]
    · simp
  rw [hcollapse]
  rw [Fintype.sum_equiv (updateSwapEquiv k) _
    (fun p => C (B (p.1 k) p.2 * ρ (Function.update p.1 k p.2)) * ∏ m : Fin n, X (p.1 m))]
  · rw [Fintype.sum_prod_type]
    simp only [typePairing, mutCoordOp, map_sum, sum_mul]
  · intro p
    simp [updateSwapEquiv, Function.update_idem, Function.update_eq_self]

/-- Exact generator duality on `MvPolynomial E ℝ` for arbitrary finite type space `E`,
lineage count `n`, pair rate `c0`, mutation matrix `B`, and test function `ρ`.
Source: birkner_blath_mohle_steinrucken_tams2009, sec. 5.2, eqs. (5.4)–(5.5), p. 27. -/
theorem wfMutFVGen_typePairing (c0 : ℝ) (B : E → E → ℝ) {n : ℕ} (ρ : (Fin n → E) → ℝ) :
    wfMutFVGen c0 B (typePairing ρ) = mutDualPolyGen c0 B ρ := by
  unfold wfMutFVGen mutDualPolyGen
  rw [wfMutFVGen_drift_pairing, add_comm]
  congr 2
  have hpp : ∀ i j : E, pderiv i (pderiv j (typePairing ρ)) =
      ∑ y : Fin n → E, C (ρ y) *
        pderiv i (pderiv j (∏ k : Fin n, (X (y k) : MvPolynomial E ℝ))) := by
    intro i j
    simp only [typePairing, map_sum, pderiv_C_mul_poly]
  simp only [hpp, mul_sum]
  conv_lhs => arg 2; ext i; rw [sum_comm]
  rw [sum_comm]
  have hre : (∑ y : Fin n → E, ∑ i : E, ∑ j : E,
      X i * (C (if i = j then (1 : ℝ) else 0) - X j) *
        (C (ρ y) * pderiv i (pderiv j (∏ k : Fin n, (X (y k) : MvPolynomial E ℝ))))) =
      ∑ y : Fin n → E, C (ρ y) *
        (∑ i : E, ∑ j : E, X i * (C (if i = j then (1 : ℝ) else 0) - X j) *
          pderiv i (pderiv j (∏ k : Fin n, (X (y k) : MvPolynomial E ℝ)))) := by
    refine sum_congr rfl fun y _ => ?_
    simp only [mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [hre]
  simp only [wfMutFVGen_diff_monomial, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  simp only [mergePairTerm]
  refine sum_congr rfl fun y _ => by ring

theorem mergePairTerm_symm {n : ℕ} (k l : Fin n) (ρ : (Fin n → E) → ℝ) :
    mergePairTerm k l ρ = mergePairTerm l k ρ := by
  unfold mergePairTerm
  refine sum_congr rfl fun y _ => ?_
  rw [erase_right_comm]
  by_cases h : y k = y l
  · rw [h]
  · simp only [h, Ne.symm h, ↓reduceIte]
    ring

/-- Unordered-pair (`k < l`) Kingman (`c0 = 1`) form of the mutation-coalescence generator duality.
Source: birkner_blath_mohle_steinrucken_tams2009, sec. 5.2, eqs. (5.4)–(5.5), p. 27. -/
theorem wfMutFVGen_typePairing_kingman (B : E → E → ℝ) {n : ℕ} (ρ : (Fin n → E) → ℝ) :
    wfMutFVGen 1 B (typePairing ρ) =
      (∑ k : Fin n, typePairing (mutCoordOp B k ρ)) +
        ∑ k : Fin n, ∑ l ∈ univ.filter (fun l => k < l), mergePairTerm k l ρ := by
  rw [wfMutFVGen_typePairing, mutDualPolyGen]
  congr 1
  have hsplit : ∀ k : Fin n,
      ∑ l ∈ univ.erase k, mergePairTerm k l ρ =
        (∑ l ∈ univ.filter (fun l => k < l), mergePairTerm k l ρ) +
        (∑ l ∈ univ.filter (fun l => l < k), mergePairTerm k l ρ) := by
    intro k
    rw [← sum_union]
    · refine sum_congr ?_ fun _ _ => rfl
      ext l
      simp only [mem_erase, mem_univ, and_true, mem_union, mem_filter, true_and]
      rcases lt_trichotomy k l with h | rfl | h
      · simp [h, ne_of_gt h]
      · simp
      · simp [h, ne_of_lt h]
    · rw [disjoint_filter]
      intro l _ h1 h2
      exact lt_asymm h1 h2
  simp only [hsplit, sum_add_distrib]
  have hswap : (∑ k : Fin n, ∑ l ∈ univ.filter (fun l => l < k), mergePairTerm k l ρ) =
      ∑ k : Fin n, ∑ l ∈ univ.filter (fun l => k < l), mergePairTerm k l ρ := by
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun l _ => sum_congr rfl fun k _ => ?_
    rw [mergePairTerm_symm]
  rw [hswap, mul_add, ← add_mul, ← map_add,
    show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, map_one, one_mul]

/-- Transposing `B` on the test function breaks generator duality for asymmetric mutation rates.
Source: birkner_blath_mohle_steinrucken_tams2009, sec. 5.2, eqs. (5.4)–(5.5), p. 27. -/
theorem wfMutFVGen_transposed_B_false :
    ∃ (B : Fin 2 → Fin 2 → ℝ) (ρ : (Fin 1 → Fin 2) → ℝ) (z : Fin 2 → ℝ),
      eval z (wfMutFVGen 1 B (typePairing ρ)) ≠
        eval z (mutDualPolyGen 1 (fun i j => B j i) ρ) := by
  let B : Fin 2 → Fin 2 → ℝ := ![![-1 / 2, 1 / 2], ![1 / 3, -1 / 3]]
  let ρ : (Fin 1 → Fin 2) → ℝ := fun y => if y 0 = 0 then 1 else 0
  let z : Fin 2 → ℝ := ![0, 1]
  refine ⟨B, ρ, z, ?_⟩
  rw [wfMutFVGen_typePairing]
  have herase : (univ : Finset (Fin 1)).erase 0 = ∅ := by
    ext x
    simp [Subsingleton.elim x 0]
  unfold mutDualPolyGen typePairing mutCoordOp
  simp only [Fin.sum_univ_one, Fin.sum_univ_two, herase, sum_empty, mul_zero, add_zero,
    map_sum, map_mul, eval_C, eval_X, Fin.prod_univ_one]
  have hsum : ∀ f : (Fin 1 → Fin 2) → ℝ,
      (∑ y : Fin 1 → Fin 2, f y) = f (fun _ => 0) + f (fun _ => 1) := by
    intro f
    let e : (Fin 1 → Fin 2) ≃ Fin 2 :=
      ⟨fun y => y 0, fun a _ => a, fun y => funext fun i => by rw [Subsingleton.elim i 0],
        fun _ => rfl⟩
    rw [Fintype.sum_equiv e _ (fun a => f (fun _ => a))]
    · simp [Fin.sum_univ_two]
    · intro y
      congr 1
      funext i
      rw [Subsingleton.elim i 0]
      rfl
  rw [hsum, hsum]
  norm_num [B, ρ, z, Function.update]

end MultiType

section TwoAllelePathLaw

/-- Full continuous-time path-law existence, uniqueness, and moment duality for the two-allele
Wright–Fisher diffusion with parent-independent mutation (`θ₁, θ₂ ≥ 0`), via the Weyl mutation
moment semigroup.
Source: birkner_blath_mohle_steinrucken_tams2009, sec. 5.2, eqs. (5.4)–(5.5), p. 27. -/
theorem duality_pairs_wf_diffusion_mutation_twoAllele
    {θ₁ θ₂ x : ℝ} (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 ≤ θ₂) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∃! P : Measure C(ℝ≥0, ℝ),
      IsWrightFisherSelectionMutationDiffusionLaw 0 θ₁ θ₂ x P ∧
      ∀ (K : ℕ) (n : Fin (K + 1)) (t : ℝ≥0),
        (∫ w, w t ^ n.val ∂P) =
          ∑ j, (wfTruncatedDualChain 0 θ₁ θ₂ le_rfl hθ₁ hθ₂ K).semigroup t (some n) j *
            wfTruncatedDualMonomial K x j := by
  obtain ⟨P, hP, huniq⟩ :=
    wrightFisherSelectionMutationDiffusionLaw_existsUnique 0 hθ₁ hθ₂ hx
  refine ⟨P, ⟨hP, fun K n t => integral_pow_eq_wfMutationWeyl_semigroup hθ₁ hθ₂ hP K n t⟩, ?_⟩
  rintro Q ⟨hQ, -⟩
  exact huniq Q hQ

/-- Kingman mutation-coalescence alias of the two-allele path-law moment duality.
Source: birkner_blath_mohle_steinrucken_tams2009, sec. 5.2, eqs. (5.4)–(5.5), p. 27. -/
theorem duality_pairs_kingman_mutation_twoAllele
    {θ₁ θ₂ x : ℝ} (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 ≤ θ₂) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∃! P : Measure C(ℝ≥0, ℝ),
      IsWrightFisherSelectionMutationDiffusionLaw 0 θ₁ θ₂ x P ∧
      ∀ (K : ℕ) (n : Fin (K + 1)) (t : ℝ≥0),
        (∫ w, w t ^ n.val ∂P) =
          ∑ j, (wfTruncatedDualChain 0 θ₁ θ₂ le_rfl hθ₁ hθ₂ K).semigroup t (some n) j *
            wfTruncatedDualMonomial K x j :=
  duality_pairs_wf_diffusion_mutation_twoAllele hθ₁ hθ₂ hx

end TwoAllelePathLaw

end Rhone.Coalescent

end
