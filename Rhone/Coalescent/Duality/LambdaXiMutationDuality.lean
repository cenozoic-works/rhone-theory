/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Diffusion.WeakSelectionGenerator
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# Function-valued generator duality for multitype Λ- and Ξ-Fleming–Viot with mutation

On an arbitrary finite type space `E`:
1. Exact algebraic generator intertwining on the simplex `∑ i : E, z i = 1` for Kingman diffusion
   `c0`, mutation rate matrix `B` (acting on the test function `ρ`), arbitrary finite families of
   Λ-atoms `(a, y)` (`y ≠ 0`), and arbitrary finite families of Ξ-atoms `(w, ζ)`.
2. Explicit negative control showing that acting with `Bᵀ` on the test function fails for
   asymmetric `B`.

Source: birkner_blath_mohle_steinrucken_tams2009, sec. 5.2, eqs. (5.4)–(5.5), p. 27. -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent

open Finset MvPolynomial Rhone.Diffusion

section MultitypeFV

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Polynomial duality pairing `⟨ρ, z^n⟩ = ∑_y ρ(y) ∏_k X_{y_k}` in `MvPolynomial E ℝ`. -/
def fvPairingPoly (n : ℕ) (ρ : (Fin n → E) → ℝ) : MvPolynomial E ℝ :=
  ∑ y : Fin n → E, C (ρ y) * ∏ k : Fin n, X (y k)

/-- Real-valued duality pairing `⟨ρ, z^n⟩ = ∑_y ρ(y) ∏_k z(y_k)`. -/
def fvPairing (n : ℕ) (ρ : (Fin n → E) → ℝ) (z : E → ℝ) : ℝ :=
  ∑ y : Fin n → E, ρ y * ∏ k : Fin n, z (y k)

omit [DecidableEq E] in
theorem eval_fvPairingPoly (n : ℕ) (ρ : (Fin n → E) → ℝ) (z : E → ℝ) :
    eval z (fvPairingPoly n ρ) = fvPairing n ρ z := by
  simp [fvPairingPoly, fvPairing]

/-- Forward Kingman diffusion generator `(c0 / 2) ∑_{i,j} X_i (δ_{ij} - X_j) ∂_i ∂_j f`. -/
def kingmanFVGen (c0 : ℝ) (f : MvPolynomial E ℝ) : MvPolynomial E ℝ :=
  C (c0 / 2) * ∑ i : E, ∑ j : E,
    X i * (C (if i = j then (1 : ℝ) else 0) - X j) * pderiv i (pderiv j f)

/-- Forward mutation drift generator `∑_i (∑_j B_{ji} X_j) ∂_i f`. -/
def mutFVGen (B : Matrix E E ℝ) (f : MvPolynomial E ℝ) : MvPolynomial E ℝ :=
  ∑ i : E, (∑ j : E, C (B j i) * X j) * pderiv i f

/-- Dual mutation action `(B_k ρ)(y) = ∑_v B(y_k, v) ρ(y[k ↦ v])` on coordinate `k`. -/
def mutCoordDual {n : ℕ} (B : Matrix E E ℝ) (k : Fin n)
    (ρ : (Fin n → E) → ℝ) (y : Fin n → E) : ℝ :=
  ∑ v : E, B (y k) v * ρ (Function.update y k v)

/-- Dual pair-merger pairing `⟨Φ_{k,l} ρ, z^{n-1}⟩` identifying coordinates `k` and `l`. -/
def pairMergePairing {n : ℕ} (k l : Fin n) (ρ : (Fin n → E) → ℝ) (z : E → ℝ) : ℝ :=
  ∑ y : Fin n → E, if y l = y k then ρ y * ∏ r ∈ univ.erase l, z (y r) else 0

theorem pairMergePairing_symm {n : ℕ} {k l : Fin n} (ρ : (Fin n → E) → ℝ) (z : E → ℝ) :
    pairMergePairing k l ρ z = pairMergePairing l k ρ z := by
  unfold pairMergePairing
  refine sum_congr rfl fun y _ => ?_
  by_cases h : y l = y k
  · have h' : y k = y l := h.symm
    rw [ite_eq_left h, ite_eq_left h']
    congr 1
    by_cases hkl : k = l
    · subst hkl; rfl
    · have hk : k ∈ univ.erase l := mem_erase.mpr ⟨hkl, mem_univ k⟩
      have hl : l ∈ univ.erase k := mem_erase.mpr ⟨Ne.symm hkl, mem_univ l⟩
      rw [← mul_prod_erase (univ.erase l) (fun r => z (y r)) hk,
        ← mul_prod_erase (univ.erase k) (fun r => z (y r)) hl, h, Finset.erase_right_comm]
  · have h' : y k ≠ y l := Ne.symm h
    rw [ite_eq_right h, ite_eq_right h']

omit [Fintype E] in
private theorem pderiv_prod_X {n : ℕ} (y : Fin n → E) (j : E) :
    pderiv j (∏ r : Fin n, (X (y r) : MvPolynomial E ℝ)) =
      ∑ l : Fin n, (if y l = j then (1 : MvPolynomial E ℝ) else 0) *
        ∏ r ∈ univ.erase l, X (y r) := by
  rw [derivation_prod]
  refine sum_congr rfl fun l _ => ?_
  rw [pderiv_X]
  simp only [Pi.single_apply, eq_comm]

omit [Fintype E] in
private theorem pderiv_pderiv_prod_X {n : ℕ} (y : Fin n → E) (i j : E) :
    pderiv i (pderiv j (∏ r : Fin n, (X (y r) : MvPolynomial E ℝ))) =
      ∑ l : Fin n, ∑ k ∈ univ.erase l,
        (if y l = j then (1 : MvPolynomial E ℝ) else 0) *
        (if y k = i then (1 : MvPolynomial E ℝ) else 0) *
        ∏ r ∈ (univ.erase l).erase k, X (y r) := by
  rw [pderiv_prod_X, map_sum]
  refine sum_congr rfl fun l _ => ?_
  by_cases hlj : y l = j
  · simp only [hlj, ite_true, one_mul, derivation_prod, pderiv_X, Pi.single_apply, eq_comm]
  · simp [hlj]

omit [DecidableEq E] in
/-- Exact algebraic intertwining for the multitype mutation drift operator.
Source: birkner_blath_mohle_steinrucken_tams2009, sec. 5.2, eq. (5.4). -/
theorem eval_mutFVGen_fvPairingPoly (n : ℕ) (B : Matrix E E ℝ)
    (ρ : (Fin n → E) → ℝ) (z : E → ℝ) :
    eval z (mutFVGen B (fvPairingPoly n ρ)) =
      ∑ k : Fin n, fvPairing n (mutCoordDual B k ρ) z := by
  classical
  unfold mutFVGen fvPairingPoly
  simp only [map_sum, map_mul, eval_C, eval_X, pderiv_C_mul]
  have hterm : ∀ y : Fin n → E,
      ∑ i : E, (∑ j : E, B j i * z j) * (ρ y * eval z (pderiv i (∏ r : Fin n, X (y r)))) =
        ∑ k : Fin n, ∑ j : E, B j (y k) * ρ y * (z j * ∏ r ∈ univ.erase k, z (y r)) := by
    intro y
    have hite : ∀ P [Decidable P],
        eval z (if P then (1 : MvPolynomial E ℝ) else 0) = if P then 1 else 0 :=
      fun P _ => by split_ifs <;> simp
    simp only [pderiv_prod_X, map_sum, map_mul, hite, map_prod, eval_X, mul_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single (y k)]
    · simp only [ite_true, one_mul, sum_mul]
      refine sum_congr rfl fun j _ => by ring
    · intro i _ hi
      simp [Ne.symm hi]
    · intro h
      exact absurd (mem_univ _) h
  have h1 :
      ∑ i : E, (∑ j : E, B j i * z j) *
        ∑ y : Fin n → E, ρ y * eval z (pderiv i (∏ r : Fin n, X (y r))) =
      ∑ y : Fin n → E, ∑ k : Fin n, ∑ j : E,
        B j (y k) * ρ y * (z j * ∏ r ∈ univ.erase k, z (y r)) := by
    simp_rw [mul_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun y _ => hterm y
  rw [h1, Finset.sum_comm]
  refine sum_congr rfl fun k _ => ?_
  unfold fvPairing mutCoordDual
  simp_rw [sum_mul]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  refine Finset.sum_nbij'
    (fun p : (Fin n → E) × E => (Function.update p.1 k p.2, p.1 k))
    (fun p : (Fin n → E) × E => (Function.update p.1 k p.2, p.1 k))
    (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) ?_ ?_ ?_
  · rintro ⟨y, j⟩ _
    apply Prod.ext <;> simp
  · rintro ⟨y, j⟩ _
    apply Prod.ext <;> simp
  · rintro ⟨y, j⟩ _
    simp only [Function.update_self, Function.update_idem, Function.update_eq_self]
    have hprod : z j * ∏ r ∈ univ.erase k, z (y r) = ∏ r : Fin n, z (Function.update y k j r) := by
      rw [← mul_prod_erase univ (fun r => z (Function.update y k j r)) (mem_univ k),
        Function.update_self]
      congr 1
      refine prod_congr rfl fun r hr => ?_
      rw [Function.update_of_ne (ne_of_mem_erase hr)]
    rw [hprod]

/-- Exact algebraic intertwining for the multitype Kingman diffusion operator.
Source: birkner_blath_mohle_steinrucken_tams2009, sec. 5.2, eq. (5.4). -/
theorem eval_kingmanFVGen_fvPairingPoly (n : ℕ) (c0 : ℝ)
    (ρ : (Fin n → E) → ℝ) (z : E → ℝ) :
    eval z (kingmanFVGen c0 (fvPairingPoly n ρ)) =
      c0 * ∑ k : Fin n, ∑ l ∈ univ.filter (fun l : Fin n => k < l),
        (pairMergePairing k l ρ z - fvPairing n ρ z) := by
  unfold kingmanFVGen fvPairingPoly
  simp only [map_mul, eval_C, map_sum, map_sub, eval_X, pderiv_C_mul]
  have hinner : ∀ y : Fin n → E,
      ∑ i : E, ∑ j : E, z i * ((if i = j then (1 : ℝ) else 0) - z j) *
          (ρ y * eval z (pderiv i (pderiv j (∏ r : Fin n, X (y r))))) =
        ∑ l : Fin n, ∑ k ∈ univ.erase l,
          ((if y l = y k then ρ y * ∏ r ∈ univ.erase l, z (y r) else 0) -
            ρ y * ∏ r : Fin n, z (y r)) := by
    intro y
    have hite : ∀ P [Decidable P],
        eval z (if P then (1 : MvPolynomial E ℝ) else 0) = if P then 1 else 0 :=
      fun P _ => by split_ifs <;> simp
    simp only [pderiv_pderiv_prod_X, map_sum, map_mul, hite, map_prod, eval_X, mul_sum]
    calc
      ∑ i : E, ∑ j : E, ∑ l : Fin n, ∑ k ∈ univ.erase l,
          z i * ((if i = j then (1 : ℝ) else 0) - z j) *
            (ρ y * ((if y l = j then (1 : ℝ) else 0) * (if y k = i then 1 else 0) *
              ∏ r ∈ (univ.erase l).erase k, z (y r)))
        = ∑ l : Fin n, ∑ k ∈ univ.erase l, ∑ i : E, ∑ j : E,
          z i * ((if i = j then (1 : ℝ) else 0) - z j) *
            (ρ y * ((if y l = j then (1 : ℝ) else 0) * (if y k = i then 1 else 0) *
              ∏ r ∈ (univ.erase l).erase k, z (y r))) := by
            rw [Finset.sum_comm]
            trans ∑ j : E, ∑ l : Fin n, ∑ k ∈ univ.erase l, ∑ i : E,
              z i * ((if i = j then (1 : ℝ) else 0) - z j) *
                (ρ y * ((if y l = j then (1 : ℝ) else 0) * (if y k = i then 1 else 0) *
                  ∏ r ∈ (univ.erase l).erase k, z (y r)))
            · refine sum_congr rfl fun j _ => ?_
              rw [Finset.sum_comm]
              refine sum_congr rfl fun l _ => Finset.sum_comm
            · rw [Finset.sum_comm]
              refine sum_congr rfl fun l _ => ?_
              rw [Finset.sum_comm]
              refine sum_congr rfl fun k _ => Finset.sum_comm
      _ = ∑ l : Fin n, ∑ k ∈ univ.erase l,
          ((if y l = y k then ρ y * ∏ r ∈ univ.erase l, z (y r) else 0) -
            ρ y * ∏ r : Fin n, z (y r)) := by
            refine sum_congr rfl fun l _ => sum_congr rfl fun k hk => ?_
            rw [Finset.sum_eq_single (y k)]
            · rw [Finset.sum_eq_single (y l)]
              · simp only [ite_true, mul_one, one_mul]
                have hpk : z (y k) * ∏ r ∈ (univ.erase l).erase k, z (y r) =
                    ∏ r ∈ univ.erase l, z (y r) :=
                  mul_prod_erase (univ.erase l) (fun r => z (y r)) hk
                have hpl : z (y l) * ∏ r ∈ univ.erase l, z (y r) = ∏ r : Fin n, z (y r) :=
                  mul_prod_erase univ (fun r => z (y r)) (mem_univ l)
                by_cases hlk : y l = y k
                · rw [hlk] at hpl ⊢
                  simp only [ite_true]
                  linear_combination (ρ y) * hpk - (ρ y) * hpl - (ρ y * z (y k)) * hpk
                · have hkl : y k ≠ y l := Ne.symm hlk
                  rw [ite_eq_right hkl, ite_eq_right hlk]
                  linear_combination -(ρ y) * hpl - (ρ y * z (y l)) * hpk
              · intro j _ hj
                simp [Ne.symm hj]
              · intro h; exact absurd (mem_univ _) h
            · intro i _ hi
              refine sum_eq_zero fun j _ => ?_
              simp [Ne.symm hi]
            · intro h; exact absurd (mem_univ _) h
  have h2 :
      (∑ i : E, ∑ j : E, z i * ((if i = j then (1 : ℝ) else 0) - z j) *
        ∑ y : Fin n → E, ρ y * eval z (pderiv i (pderiv j (∏ r : Fin n, X (y r))))) =
      ∑ l : Fin n, ∑ k ∈ univ.erase l, (pairMergePairing k l ρ z - fvPairing n ρ z) := by
    calc
      _ = ∑ y : Fin n → E, ∑ i : E, ∑ j : E, z i * ((if i = j then (1 : ℝ) else 0) - z j) *
            (ρ y * eval z (pderiv i (pderiv j (∏ r : Fin n, X (y r))))) := by
            simp_rw [mul_sum]
            trans ∑ i : E, ∑ y : Fin n → E, ∑ j : E,
              z i * ((if i = j then (1 : ℝ) else 0) - z j) *
                (ρ y * eval z (pderiv i (pderiv j (∏ r : Fin n, X (y r)))))
            · refine sum_congr rfl fun i _ => Finset.sum_comm
            · exact Finset.sum_comm
      _ = ∑ y : Fin n → E, ∑ l : Fin n, ∑ k ∈ univ.erase l,
            ((if y l = y k then ρ y * ∏ r ∈ univ.erase l, z (y r) else 0) -
              ρ y * ∏ r : Fin n, z (y r)) := sum_congr rfl fun y _ => hinner y
      _ = ∑ l : Fin n, ∑ k ∈ univ.erase l, (pairMergePairing k l ρ z - fvPairing n ρ z) := by
            rw [Finset.sum_comm]
            refine sum_congr rfl fun l _ => ?_
            rw [Finset.sum_comm]
            refine sum_congr rfl fun k _ => ?_
            rw [sum_sub_distrib]
            rfl
  rw [h2]
  have hsym :
      ∑ l : Fin n, ∑ k ∈ univ.erase l, (pairMergePairing k l ρ z - fvPairing n ρ z) =
        2 * ∑ k : Fin n, ∑ l ∈ univ.filter (fun l : Fin n => k < l),
          (pairMergePairing k l ρ z - fvPairing n ρ z) := by
    let F (k l : Fin n) : ℝ := pairMergePairing k l ρ z - fvPairing n ρ z
    have hFsym : ∀ k l : Fin n, F k l = F l k := fun k l => by
      simp [F, pairMergePairing_symm]
    have hsplit : ∀ l : Fin n,
        ∑ k ∈ univ.erase l, F k l =
          (∑ k ∈ univ.filter (fun k : Fin n => k < l), F k l) +
          (∑ k ∈ univ.filter (fun k : Fin n => l < k), F k l) := by
      intro l
      rw [← sum_union]
      · refine sum_congr ?_ fun _ _ => rfl
        ext k
        simp only [mem_erase, mem_univ, and_true, mem_union, mem_filter, true_and]
        exact ne_iff_lt_or_gt
      · rw [disjoint_left]
        intro k hk1 hk2
        exact lt_asymm (mem_filter.mp hk1).2 (mem_filter.mp hk2).2
    change ∑ l : Fin n, ∑ k ∈ univ.erase l, F k l =
      2 * ∑ k : Fin n, ∑ l ∈ univ.filter (fun l : Fin n => k < l), F k l
    simp_rw [hsplit, sum_add_distrib]
    have h1 : (∑ l : Fin n, ∑ k ∈ univ.filter (fun k : Fin n => k < l), F k l) =
        ∑ k : Fin n, ∑ l ∈ univ.filter (fun l : Fin n => k < l), F k l := by
      simp_rw [sum_filter]
      exact Finset.sum_comm
    have h2' : (∑ l : Fin n, ∑ k ∈ univ.filter (fun k : Fin n => l < k), F k l) =
        ∑ k : Fin n, ∑ l ∈ univ.filter (fun l : Fin n => k < l), F k l := by
      refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => hFsym l k
    rw [h1, h2']
    ring
  rw [hsym]
  ring

/-! ### Multitype Ξ-atom and Λ-atom jump operators on the simplex -/

/-- Forward jump generator of a single multitype Ξ-atom `(w, ζ)` on `f : (E → ℝ) → ℝ`. -/
def xiMultiJump (w : ℝ) {m : ℕ} (ζ : Fin m → ℝ) (f : (E → ℝ) → ℝ) (z : E → ℝ) : ℝ :=
  w * (∑ κ : Fin m → E, (∏ r : Fin m, z (κ r)) *
      f (fun i => (1 - ∑ r : Fin m, ζ r) * z i + ∑ r : Fin m, if κ r = i then ζ r else 0) - f z)

/-- Forward jump generator of a single multitype Λ-atom `(a, y)` (`y ≠ 0`) on `f : (E → ℝ) → ℝ`. -/
def lambdaMultiJump (a y : ℝ) (f : (E → ℝ) → ℝ) (z : E → ℝ) : ℝ :=
  (a / y ^ 2) * (∑ κ : E, z κ *
      f (fun i => (1 - y) * z i + if κ = i then y else 0) - f z)

/-- Weight of a lineage-to-class assignment `lab : Fin n → Option (Fin m)`. -/
def xiMutLabWeight {m n : ℕ} (ζ : Fin m → ℝ) (lab : Fin n → Option (Fin m)) : ℝ :=
  ∏ k : Fin n, match lab k with
    | none => 1 - ∑ i : Fin m, ζ i
    | some i => ζ i

theorem sum_xiMutLabWeight {m n : ℕ} (ζ : Fin m → ℝ) :
    ∑ lab : Fin n → Option (Fin m), xiMutLabWeight ζ lab = 1 := by
  let wt (o : Option (Fin m)) : ℝ := match o with
    | none => 1 - ∑ i : Fin m, ζ i
    | some i => ζ i
  change ∑ lab : Fin n → Option (Fin m), ∏ k : Fin n, wt (lab k) = 1
  rw [← Fintype.prod_sum (fun (_ : Fin n) => wt)]
  refine prod_eq_one fun _ _ => ?_
  rw [Fintype.sum_option]
  simp only [wt]
  ring

/-- Merged block index set induced by `lab : Fin n → Option (Fin m)`:
singletons (`none`) plus nonempty classes (`some r`). -/
abbrev XiBlockIdx {m n : ℕ} (lab : Fin n → Option (Fin m)) :=
  {k : Fin n // lab k = none} ⊕ {r : Fin m // ∃ k : Fin n, lab k = some r}

/-- Map each original coordinate `k : Fin n` to its merged block in `XiBlockIdx lab`. -/
def xiBlockOf {m n : ℕ} (lab : Fin n → Option (Fin m)) (k : Fin n) : XiBlockIdx lab :=
  match h : lab k with
  | none => Sum.inl ⟨k, h⟩
  | some r => Sum.inr ⟨r, ⟨k, h⟩⟩

theorem xiBlockOf_none {m n : ℕ} {lab : Fin n → Option (Fin m)} {k : Fin n}
    (h : lab k = none) : xiBlockOf lab k = Sum.inl ⟨k, h⟩ := by
  unfold xiBlockOf
  split
  · rfl
  · rename_i r' h'
    rw [h] at h'
    cases h'

theorem xiBlockOf_some {m n : ℕ} {lab : Fin n → Option (Fin m)} {k : Fin n} {r : Fin m}
    (h : lab k = some r) : xiBlockOf lab k = Sum.inr ⟨r, ⟨k, h⟩⟩ := by
  unfold xiBlockOf
  split
  · rename_i h'
    rw [h] at h'
    cases h'
  · rename_i r' h'
    rw [h] at h'
    cases h'
    rfl

/-- Merged test-function pairing `⟨Φ_{lab} ρ, z^{|blocks(lab)|}⟩`. -/
def xiMergedPairing {m n : ℕ} (ρ : (Fin n → E) → ℝ)
    (lab : Fin n → Option (Fin m)) (z : E → ℝ) : ℝ :=
  ∑ u : XiBlockIdx lab → E, ρ (fun k => u (xiBlockOf lab k)) * ∏ b : XiBlockIdx lab, z (u b)

/-- Exact simplex polynomial identity for a multitype Ξ-atom `(w, ζ)`.
Source: birkner_blath_mohle_steinrucken_tams2009, sec. 5.2, eqs. (5.4)–(5.5). -/
theorem xiMultiJump_fvPairing (w : ℝ) {m n : ℕ} (ζ : Fin m → ℝ)
    (ρ : (Fin n → E) → ℝ) {z : E → ℝ} (hz : ∑ i : E, z i = 1) :
    xiMultiJump w ζ (fvPairing n ρ) z =
      ∑ lab : Fin n → Option (Fin m), w * xiMutLabWeight ζ lab *
        (xiMergedPairing ρ lab z - fvPairing n ρ z) := by
  classical
  let s : ℝ := ∑ r : Fin m, ζ r
  let term (κ : Fin m → E) (y : Fin n → E) (k : Fin n) (o : Option (Fin m)) : ℝ :=
    match o with
    | none => (1 - s) * z (y k)
    | some r => if κ r = y k then ζ r else 0
  have hexpand : ∀ κ : Fin m → E,
      fvPairing n ρ (fun i => (1 - s) * z i + ∑ r : Fin m, if κ r = i then ζ r else 0) =
        ∑ lab : Fin n → Option (Fin m), xiMutLabWeight ζ lab *
          ∑ y : Fin n → E, ρ y * ∏ k : Fin n,
            match lab k with
            | none => z (y k)
            | some r => if κ r = y k then (1 : ℝ) else 0 := by
    intro κ
    unfold fvPairing
    have hprod : ∀ y : Fin n → E,
        (∏ k : Fin n, ((1 - s) * z (y k) + ∑ r : Fin m, if κ r = y k then ζ r else 0)) =
          ∑ lab : Fin n → Option (Fin m), xiMutLabWeight ζ lab * ∏ k : Fin n,
            match lab k with
            | none => z (y k)
            | some r => if κ r = y k then (1 : ℝ) else 0 := by
      intro y
      have h1 : ∀ k : Fin n,
          ((1 - s) * z (y k) + ∑ r : Fin m, if κ r = y k then ζ r else 0) =
            ∑ o : Option (Fin m), term κ y k o := fun k => by
        rw [Fintype.sum_option]
      simp_rw [h1]
      rw [Fintype.prod_sum (fun k => term κ y k)]
      refine sum_congr rfl fun lab _ => ?_
      unfold xiMutLabWeight
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun k _ => ?_
      cases lab k with
      | none => rfl
      | some r =>
        simp only [term]
        split_ifs <;> ring
    simp_rw [hprod, mul_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun lab _ => sum_congr rfl fun y _ => by ring
  have hmain : ∀ lab : Fin n → Option (Fin m),
      (∑ κ : Fin m → E, (∏ r : Fin m, z (κ r)) *
        ∑ y : Fin n → E, ρ y * ∏ k : Fin n,
          match lab k with
          | none => z (y k)
          | some r => if κ r = y k then (1 : ℝ) else 0) =
      xiMergedPairing ρ lab z := by
    intro lab
    let S := {k : Fin n // lab k = none}
    let H := {r : Fin m // ∃ k : Fin n, lab k = some r}
    let Hc := {r : Fin m // ¬∃ k : Fin n, lab k = some r}
    let extY (κ : Fin m → E) (yS : S → E) (k : Fin n) : E :=
      match h : lab k with
      | none => yS ⟨k, h⟩
      | some r => κ r
    have hextY_none : ∀ (κ : Fin m → E) (yS : S → E) (k : Fin n) (h : lab k = none),
        extY κ yS k = yS ⟨k, h⟩ := by
      intro κ yS k h
      dsimp only [extY]
      split
      · rfl
      · rename_i r' h'; rw [h] at h'; cases h'
    have hextY_some : ∀ (κ : Fin m → E) (yS : S → E) (k : Fin n) (r : Fin m)
        (h : lab k = some r), extY κ yS k = κ r := by
      intro κ yS k r h
      dsimp only [extY]
      split
      · rename_i h'; rw [h] at h'; cases h'
      · rename_i r' h'; rw [h] at h'; cases h'; rfl
    have hinnerY : ∀ κ : Fin m → E,
        (∑ y : Fin n → E, ρ y * ∏ k : Fin n,
          match lab k with
          | none => z (y k)
          | some r => if κ r = y k then (1 : ℝ) else 0) =
        ∑ yS : S → E, ρ (extY κ yS) * ∏ a : S, z (yS a) := by
      intro κ
      let good := univ.filter (fun y : Fin n → E => ∀ k r, lab k = some r → y k = κ r)
      have hsub :
          (∑ y : Fin n → E, ρ y * ∏ k : Fin n,
            match lab k with
            | none => z (y k)
            | some r => if κ r = y k then (1 : ℝ) else 0) =
          ∑ y ∈ good, ρ y * ∏ k : Fin n,
            match lab k with
            | none => z (y k)
            | some r => if κ r = y k then (1 : ℝ) else 0 := by
        symm
        refine sum_subset (subset_univ good) fun y _ hy => ?_
        simp only [good, mem_filter, mem_univ, true_and] at hy
        push Not at hy
        obtain ⟨k₀, r₀, hk₀, hne⟩ := hy
        have hz0 : (∏ k : Fin n, match lab k with
            | none => z (y k)
            | some r => if κ r = y k then (1 : ℝ) else 0) = 0 := by
          refine prod_eq_zero (mem_univ k₀) ?_
          simp [hk₀, Ne.symm hne]
        rw [hz0, mul_zero]
      rw [hsub]
      symm
      refine sum_bij (fun yS _ => extY κ yS) ?_ ?_ ?_ ?_
      · intro yS _
        simp only [good, mem_filter, mem_univ, true_and]
        intro k r hkr
        exact hextY_some κ yS k r hkr
      · intro y1 _ y2 _ heq
        funext a
        have h := congrFun heq a.val
        rw [hextY_none κ y1 a.val a.property, hextY_none κ y2 a.val a.property] at h
        exact h
      · intro y hy
        simp only [good, mem_filter, mem_univ, true_and] at hy
        refine ⟨fun a => y a.val, mem_univ _, ?_⟩
        funext k
        cases hk : lab k with
        | none => exact hextY_none κ (fun a => y a.val) k hk
        | some r => rw [hextY_some κ (fun a => y a.val) k r hk, hy k r hk]
      · intro yS _
        congr 1
        rw [← Finset.prod_filter_mul_prod_filter_not univ (fun k : Fin n => lab k = none)]
        have h1 : (∏ k ∈ univ.filter (fun k : Fin n => lab k = none),
            match lab k with
            | none => z (extY κ yS k)
            | some r => if κ r = extY κ yS k then (1 : ℝ) else 0) = ∏ a : S, z (yS a) := by
          symm
          refine prod_bij (fun a _ => a.val)
            (fun a _ => mem_filter.mpr ⟨mem_univ a.val, a.property⟩)
            (fun a1 _ a2 _ h => Subtype.ext h)
            (fun k hk => ⟨⟨k, (mem_filter.mp hk).2⟩, mem_univ _, rfl⟩) ?_
          intro a _
          simp only [a.property, hextY_none κ yS a.val a.property]
          rfl
        have h2 : (∏ k ∈ univ.filter (fun k : Fin n => ¬lab k = none),
            match lab k with
            | none => z (extY κ yS k)
            | some r => if κ r = extY κ yS k then (1 : ℝ) else 0) = 1 := by
          refine prod_eq_one fun k hk => ?_
          cases hlk : lab k with
          | none => exact absurd hlk (mem_filter.mp hk).2
          | some r => simp only [hextY_some κ yS k r hlk, ite_true]
        rw [h1, h2, mul_one]
    simp_rw [hinnerY]
    let splitK : (Fin m → E) ≃ (H → E) × (Hc → E) :=
      { toFun := fun κ => (fun r => κ r.val, fun r => κ r.val)
        invFun := fun p r => if h : ∃ k, lab k = some r then p.1 ⟨r, h⟩ else p.2 ⟨r, h⟩
        left_inv := fun κ => by funext r; by_cases h : ∃ k, lab k = some r <;> simp [h]
        right_inv := fun ⟨a, b⟩ => by
          ext r
          · simp [r.property]
          · simp [r.property] }
    rw [← splitK.symm.sum_comp, Fintype.sum_prod_type]
    have hsplitProd : ∀ (κH : H → E) (κHc : Hc → E),
        (∏ r : Fin m, z (splitK.symm (κH, κHc) r)) =
          (∏ r : H, z (κH r)) * (∏ r : Hc, z (κHc r)) := by
      intro κH κHc
      rw [← Finset.prod_filter_mul_prod_filter_not univ
        (fun r : Fin m => ∃ k : Fin n, lab k = some r)]
      congr 1
      · symm
        refine prod_bij (fun r _ => r.val)
          (fun r _ => mem_filter.mpr ⟨mem_univ r.val, r.property⟩)
          (fun r1 _ r2 _ h => Subtype.ext h)
          (fun r hr => ⟨⟨r, (mem_filter.mp hr).2⟩, mem_univ _, rfl⟩) ?_
        intro r _
        simp [splitK, r.property]
      · symm
        refine prod_bij (fun r _ => r.val)
          (fun r _ => mem_filter.mpr ⟨mem_univ r.val, r.property⟩)
          (fun r1 _ r2 _ h => Subtype.ext h)
          (fun r hr => ⟨⟨r, (mem_filter.mp hr).2⟩, mem_univ _, rfl⟩) ?_
        intro r _
        simp [splitK, r.property]
    have hextEq : ∀ (κH : H → E) (κHc : Hc → E) (yS : S → E),
        extY (splitK.symm (κH, κHc)) yS =
          fun k => (Equiv.sumArrowEquivProdArrow S H E).symm (yS, κH) (xiBlockOf lab k) := by
      intro κH κHc yS
      funext k
      cases hk : lab k with
      | none =>
        rw [hextY_none _ yS k hk, xiBlockOf_none hk]
        rfl
      | some r =>
        have hr : ∃ k', lab k' = some r := ⟨k, hk⟩
        rw [hextY_some _ yS k r hk, xiBlockOf_some hk]
        simp [splitK, hr]
    have hHcSum : (∑ κHc : Hc → E, ∏ r : Hc, z (κHc r)) = 1 := by
      rw [← Fintype.prod_sum (fun (_ : Hc) => z)]
      exact prod_eq_one fun _ _ => hz
    simp_rw [hsplitProd, hextEq]
    have hpull : ∀ κH : H → E,
        (∑ κHc : Hc → E, (∏ r : H, z (κH r)) * (∏ r : Hc, z (κHc r)) *
          ∑ yS : S → E,
            ρ (fun k => (Equiv.sumArrowEquivProdArrow S H E).symm (yS, κH) (xiBlockOf lab k)) *
              ∏ a : S, z (yS a)) =
        ∑ yS : S → E,
          ρ (fun k => (Equiv.sumArrowEquivProdArrow S H E).symm (yS, κH) (xiBlockOf lab k)) *
            ((∏ a : S, z (yS a)) * (∏ r : H, z (κH r))) := by
      intro κH
      calc
        _ = (∑ κHc : Hc → E, ∏ r : Hc, z (κHc r)) * ((∏ r : H, z (κH r)) *
            ∑ yS : S → E,
              ρ (fun k => (Equiv.sumArrowEquivProdArrow S H E).symm (yS, κH) (xiBlockOf lab k)) *
                ∏ a : S, z (yS a)) := by
              rw [sum_mul]
              refine sum_congr rfl fun κHc _ => by ring
        _ = _ := by
              rw [hHcSum, one_mul, mul_sum]
              refine sum_congr rfl fun yS _ => by ring
    simp_rw [hpull]
    rw [Finset.sum_comm]
    let G (p : (S → E) × (H → E)) : ℝ :=
      ρ (fun k => (Equiv.sumArrowEquivProdArrow S H E).symm p (xiBlockOf lab k)) *
        ((∏ a : S, z (p.1 a)) * (∏ r : H, z (p.2 r)))
    change ∑ yS : S → E, ∑ κH : H → E, G (yS, κH) = xiMergedPairing ρ lab z
    rw [← Fintype.sum_prod_type G]
    unfold xiMergedPairing
    rw [← (Equiv.sumArrowEquivProdArrow S H E).symm.sum_comp]
    refine sum_congr rfl fun p _ => ?_
    dsimp only [G]
    congr 1
    rw [Fintype.prod_sum_type]
    rfl
  have hexp2 :
      (∑ κ : Fin m → E, (∏ r : Fin m, z (κ r)) *
        fvPairing n ρ (fun i => (1 - s) * z i + ∑ r : Fin m, if κ r = i then ζ r else 0)) =
      ∑ lab : Fin n → Option (Fin m), xiMutLabWeight ζ lab * xiMergedPairing ρ lab z := by
    trans ∑ κ : Fin m → E, ∑ lab : Fin n → Option (Fin m),
        (∏ r : Fin m, z (κ r)) * (xiMutLabWeight ζ lab *
          ∑ y : Fin n → E, ρ y * ∏ k : Fin n,
            match lab k with
            | none => z (y k)
            | some r => if κ r = y k then (1 : ℝ) else 0)
    · refine sum_congr rfl fun κ _ => ?_
      rw [hexpand κ, mul_sum]
    · rw [Finset.sum_comm]
      refine sum_congr rfl fun lab _ => ?_
      rw [← hmain lab, mul_sum]
      refine sum_congr rfl fun κ _ => by ring
  unfold xiMultiJump
  change w * ((∑ κ : Fin m → E, (∏ r : Fin m, z (κ r)) *
      fvPairing n ρ (fun i => (1 - s) * z i + ∑ r : Fin m, if κ r = i then ζ r else 0)) -
      fvPairing n ρ z) = _
  rw [hexp2]
  have h1 : fvPairing n ρ z =
      (∑ lab : Fin n → Option (Fin m), xiMutLabWeight ζ lab) * fvPairing n ρ z := by
    rw [sum_xiMutLabWeight, one_mul]
  conv_lhs => rw [h1, sum_mul, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun lab _ => by ring

/-- Merged test-function pairing `⟨Φ_S ρ, z^{n - |S| + 1}⟩` for a single Λ-merger subset `S`. -/
def lambdaMergedPairing {n : ℕ} (ρ : (Fin n → E) → ℝ) (S : Finset (Fin n)) (z : E → ℝ) : ℝ :=
  xiMergedPairing ρ (fun k => if k ∈ S then some (0 : Fin 1) else none) z

/-- Exact simplex polynomial identity for a multitype Λ-atom `(a, y)` (`y ≠ 0`).
Source: birkner_blath_mohle_steinrucken_tams2009, sec. 5.2, eqs. (5.4)–(5.5). -/
theorem lambdaMultiJump_fvPairing (a y : ℝ) (hy : y ≠ 0) (n : ℕ)
    (ρ : (Fin n → E) → ℝ) {z : E → ℝ} (hz : ∑ i : E, z i = 1) :
    lambdaMultiJump a y (fvPairing n ρ) z =
      ∑ S ∈ (univ : Finset (Fin n)).powerset.filter (fun S => 2 ≤ S.card),
        a * y ^ (S.card - 2) * (1 - y) ^ (n - S.card) *
          (lambdaMergedPairing ρ S z - fvPairing n ρ z) := by
  classical
  have hxi := xiMultiJump_fvPairing (a / y ^ 2) (m := 1) (n := n) (fun _ => y) ρ hz
  have hlhs : lambdaMultiJump a y (fvPairing n ρ) z =
      xiMultiJump (a / y ^ 2) (fun _ : Fin 1 => y) (fvPairing n ρ) z := by
    unfold lambdaMultiJump xiMultiJump
    congr 1
    congr 1
    rw [← (Equiv.funUnique (Fin 1) E).symm.sum_comp]
    refine sum_congr rfl fun κ _ => ?_
    simp
  rw [hlhs, hxi]
  let toLab (S : Finset (Fin n)) : Fin n → Option (Fin 1) :=
    fun k => if k ∈ S then some 0 else none
  have hbij :
      (∑ lab : Fin n → Option (Fin 1), (a / y ^ 2) * xiMutLabWeight (fun _ => y) lab *
        (xiMergedPairing ρ lab z - fvPairing n ρ z)) =
      ∑ S : Finset (Fin n), (a / y ^ 2) * xiMutLabWeight (fun _ => y) (toLab S) *
        (lambdaMergedPairing ρ S z - fvPairing n ρ z) := by
    symm
    refine sum_bij (fun S _ => toLab S) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · intro S1 _ S2 _ h
      ext k
      have hk := congrFun h k
      by_cases h1 : k ∈ S1 <;> by_cases h2 : k ∈ S2 <;> simp [toLab, h1, h2] at hk ⊢
    · intro lab _
      refine ⟨univ.filter (fun k => lab k = some 0), mem_univ _, ?_⟩
      funext k
      cases hlk : lab k with
      | none => simp [toLab, hlk]
      | some r =>
        have hr : r = 0 := Fin.ext (Nat.lt_one_iff.mp r.isLt)
        subst hr
        simp [toLab, hlk]
  rw [hbij]
  have hzero : ∀ S : Finset (Fin n), S.card ≤ 1 →
      lambdaMergedPairing ρ S z = fvPairing n ρ z := by
    intro S hS
    unfold lambdaMergedPairing xiMergedPairing fvPairing
    let lab := toLab S
    have hbijBlock : Function.Bijective (xiBlockOf lab) := by
      constructor
      · intro k1 k2 heq
        cases h1 : lab k1 with
        | none =>
          cases h2 : lab k2 with
          | none =>
            rw [xiBlockOf_none h1, xiBlockOf_none h2] at heq
            exact congrArg Subtype.val (Sum.inl.inj heq)
          | some r2 =>
            rw [xiBlockOf_none h1, xiBlockOf_some h2] at heq
            cases heq
        | some r1 =>
          cases h2 : lab k2 with
          | none =>
            rw [xiBlockOf_some h1, xiBlockOf_none h2] at heq
            cases heq
          | some r2 =>
            have hk1 : k1 ∈ S := by
              by_contra h
              simp [lab, toLab, h] at h1
            have hk2 : k2 ∈ S := by
              by_contra h
              simp [lab, toLab, h] at h2
            exact Finset.card_le_one.mp hS k1 hk1 k2 hk2
      · rintro (⟨k, hk⟩ | ⟨r, ⟨k, hk⟩⟩)
        · exact ⟨k, xiBlockOf_none hk⟩
        · exact ⟨k, xiBlockOf_some hk⟩
    let eBlock : Fin n ≃ XiBlockIdx lab := Equiv.ofBijective (xiBlockOf lab) hbijBlock
    let eMap : (XiBlockIdx lab → E) ≃ (Fin n → E) := Equiv.arrowCongr eBlock.symm (Equiv.refl E)
    rw [← eMap.sum_comp]
    refine sum_congr rfl fun u _ => ?_
    have he1 : (fun k => u (xiBlockOf lab k)) = eMap u := by
      funext k
      simp [eMap, eBlock]
    rw [he1]
    congr 1
    rw [← eBlock.prod_comp]
    rfl
  have hwt : ∀ S : Finset (Fin n), 2 ≤ S.card →
      (a / y ^ 2) * xiMutLabWeight (fun _ => y) (toLab S) =
        a * y ^ (S.card - 2) * (1 - y) ^ (n - S.card) := by
    intro S hS
    have hprod : xiMutLabWeight (fun _ : Fin 1 => y) (toLab S) =
        y ^ S.card * (1 - y) ^ (n - S.card) := by
      unfold xiMutLabWeight
      simp only [Fin.sum_univ_one]
      rw [← Finset.prod_filter_mul_prod_filter_not univ (fun k : Fin n => k ∈ S)]
      congr 1
      · have hf : univ.filter (fun k : Fin n => k ∈ S) = S := by ext k; simp
        rw [hf]
        calc
          _ = ∏ _k ∈ S, y := prod_congr rfl fun k hk => by simp [toLab, hk]
          _ = y ^ S.card := prod_const y
      · have hc : (univ.filter (fun k : Fin n => k ∉ S)).card = n - S.card := by
          have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
            (p := fun k => k ∈ S)
          have hf : univ.filter (fun k : Fin n => k ∈ S) = S := by ext k; simp
          rw [hf, card_univ, Fintype.card_fin] at this
          omega
        calc
          _ = ∏ _k ∈ univ.filter (fun k : Fin n => k ∉ S), (1 - y) :=
            prod_congr rfl fun k hk => by simp [toLab, (mem_filter.mp hk).2]
          _ = (1 - y) ^ (n - S.card) := by rw [prod_const, hc]
    rw [hprod]
    have hpow : y ^ S.card = y ^ 2 * y ^ (S.card - 2) := by
      rw [← pow_add, Nat.add_sub_cancel' hS]
    rw [hpow]
    have hy2 : y ^ 2 ≠ 0 := pow_ne_zero 2 hy
    field_simp
  symm
  rw [← sum_subset (subset_univ _)]
  · refine sum_congr rfl fun S hS => ?_
    have h2 : 2 ≤ S.card := (mem_filter.mp hS).2
    rw [hwt S h2]
  · intro S _ hS
    have hle : S.card ≤ 1 := by
      simp only [mem_filter, mem_powerset, subset_univ, true_and, not_le] at hS
      omega
    rw [hzero S hle, sub_self, mul_zero]

/-! ### Full generator duality theorems for Λ-FV and Ξ-FV with mutation -/

/-- Exact generator intertwining for Λ-Fleming–Viot with mutation:
Kingman `c0`, mutation rate matrix `B` acting on test function `ρ`, and finite Λ-atoms `(a_r, y_r)`.
Source: birkner_blath_mohle_steinrucken_tams2009, sec. 5.2, eqs. (5.4)–(5.5), p. 27. -/
theorem lambda_mutation_fv_duality {ι : Type*} [Fintype ι]
    (c0 : ℝ) (B : Matrix E E ℝ) (a y : ι → ℝ) (hy : ∀ r, y r ≠ 0)
    (n : ℕ) (ρ : (Fin n → E) → ℝ) {z : E → ℝ} (hz : ∑ i : E, z i = 1) :
    eval z (kingmanFVGen c0 (fvPairingPoly n ρ)) +
      eval z (mutFVGen B (fvPairingPoly n ρ)) +
      ∑ r : ι, lambdaMultiJump (a r) (y r) (fvPairing n ρ) z =
    (∑ k : Fin n, fvPairing n (mutCoordDual B k ρ) z) +
      c0 * (∑ k : Fin n, ∑ l ∈ univ.filter (fun l : Fin n => k < l),
        (pairMergePairing k l ρ z - fvPairing n ρ z)) +
      ∑ r : ι, ∑ S ∈ (univ : Finset (Fin n)).powerset.filter (fun S => 2 ≤ S.card),
        a r * y r ^ (S.card - 2) * (1 - y r) ^ (n - S.card) *
          (lambdaMergedPairing ρ S z - fvPairing n ρ z) := by
  rw [eval_kingmanFVGen_fvPairingPoly, eval_mutFVGen_fvPairingPoly]
  have hlam : ∀ r : ι, lambdaMultiJump (a r) (y r) (fvPairing n ρ) z =
      ∑ S ∈ (univ : Finset (Fin n)).powerset.filter (fun S => 2 ≤ S.card),
        a r * y r ^ (S.card - 2) * (1 - y r) ^ (n - S.card) *
          (lambdaMergedPairing ρ S z - fvPairing n ρ z) :=
    fun r => lambdaMultiJump_fvPairing (a r) (y r) (hy r) n ρ hz
  simp_rw [hlam]
  ring

/-- Exact generator intertwining for Ξ-Fleming–Viot with mutation:
Kingman `c0`, mutation rate matrix `B` acting on test function `ρ`, and finite Ξ-atoms `(w_r, ζ_r)`.
Source: birkner_blath_mohle_steinrucken_tams2009, sec. 5.2, eqs. (5.4)–(5.5), p. 27. -/
theorem xi_mutation_fv_duality {ι : Type*} [Fintype ι] {m : ι → ℕ}
    (c0 : ℝ) (B : Matrix E E ℝ) (w : ι → ℝ) (ζ : ∀ r : ι, Fin (m r) → ℝ)
    (n : ℕ) (ρ : (Fin n → E) → ℝ) {z : E → ℝ} (hz : ∑ i : E, z i = 1) :
    eval z (kingmanFVGen c0 (fvPairingPoly n ρ)) +
      eval z (mutFVGen B (fvPairingPoly n ρ)) +
      ∑ r : ι, xiMultiJump (w r) (ζ r) (fvPairing n ρ) z =
    (∑ k : Fin n, fvPairing n (mutCoordDual B k ρ) z) +
      c0 * (∑ k : Fin n, ∑ l ∈ univ.filter (fun l : Fin n => k < l),
        (pairMergePairing k l ρ z - fvPairing n ρ z)) +
      ∑ r : ι, ∑ lab : Fin n → Option (Fin (m r)),
        w r * xiMutLabWeight (ζ r) lab *
          (xiMergedPairing ρ lab z - fvPairing n ρ z) := by
  rw [eval_kingmanFVGen_fvPairingPoly, eval_mutFVGen_fvPairingPoly]
  have hxi : ∀ r : ι, xiMultiJump (w r) (ζ r) (fvPairing n ρ) z =
      ∑ lab : Fin n → Option (Fin (m r)), w r * xiMutLabWeight (ζ r) lab *
        (xiMergedPairing ρ lab z - fvPairing n ρ z) :=
    fun r => xiMultiJump_fvPairing (w r) (ζ r) ρ hz
  simp_rw [hxi]
  ring

end MultitypeFV

/-- Replacing `B` by `Bᵀ` on the test function fails for asymmetric `B`
even at `K = 2, n = 1` on the simplex `z = (1/2, 1/2)`. -/
theorem mutation_transposed_B_fails :
    ∃ (B : Matrix (Fin 2) (Fin 2) ℝ) (ρ : (Fin 1 → Fin 2) → ℝ) (z : Fin 2 → ℝ),
      (∀ i, ∑ j, B i j = 0) ∧ (∑ i, z i = 1) ∧
      eval z (mutFVGen B (fvPairingPoly 1 ρ)) ≠
        ∑ k : Fin 1, fvPairing 1 (mutCoordDual (Matrix.transpose B) k ρ) z := by
  let B : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j => if i = 0 then (if j = 0 then -1 else 1) else (if j = 0 then 2 else -2)
  let ρ : (Fin 1 → Fin 2) → ℝ := fun y => if y 0 = 0 then 1 else 0
  let z : Fin 2 → ℝ := fun _ => (1 : ℝ) / 2
  refine ⟨B, ρ, z, ?_, ?_, ?_⟩
  · rw [Fin.forall_fin_two]
    constructor <;> norm_num [B, Fin.sum_univ_two]
  · norm_num [z, Fin.sum_univ_two]
  · rw [eval_mutFVGen_fvPairingPoly]
    have hL : (∑ k : Fin 1, fvPairing 1 (mutCoordDual B k ρ) z) = (1 : ℝ) / 2 := by
      simp only [Fin.sum_univ_one, fvPairing, mutCoordDual, Fin.prod_univ_one]
      rw [← (Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp]
      norm_num [B, ρ, z, Fin.sum_univ_two]
    have hR : (∑ k : Fin 1, fvPairing 1 (mutCoordDual (Matrix.transpose B) k ρ) z) = (0 : ℝ) := by
      simp only [Fin.sum_univ_one, fvPairing, mutCoordDual, Fin.prod_univ_one]
      rw [← (Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp]
      norm_num [B, ρ, z, Fin.sum_univ_two, Matrix.transpose_apply]
    rw [hL, hR]
    norm_num

end Rhone.Coalescent

end
