/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Diffusion.WeakSelectionGenerator
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Interacting Fleming–Viot generator duality on finite sites and finite types

Covers the neutral, mutation, selection, and structure regimes:
- exact polynomial generator duality in `MvPolynomial (S × E) ℝ` for arbitrary finite site set
  `S`, arbitrary finite type space `E`, arbitrary lineage count `n`, pair rate `c0`, migration
  matrix `q`, mutation rate matrix `B`, and genic selection potential `V`;
- exact shift invariance of the replicator selection drift under `V ↦ V + c` on the product of
  simplices, and the shifted non-negative branching-weight form `V' = V - V_max ≤ 0`;
- explicit specializations for all four regimes (`neutral`, `structure`, `mutation`,
  `selection`).

Source: dawson_greven2011_duality, Theorem 2, eq. (2.37), pp. 16–17, and generator eq. (1.24),
p. 7. -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent

open Finset MvPolynomial

variable {S E : Type*} [Fintype S] [DecidableEq S] [Fintype E] [DecidableEq E]

/-- Polynomial pairing `⟨ρ, x^n⟩ = ∑_e ρ(e) ∏_k x_{e_k}` over `S × E`.
Source: dawson_greven2011_duality, Theorem 2, eq. (2.37), pp. 16–17. -/
def ifvPairing {n : ℕ} (ρ : (Fin n → S × E) → ℝ) : MvPolynomial (S × E) ℝ :=
  ∑ e : Fin n → S × E, C (ρ e) * ∏ k : Fin n, X (e k)

/-- Local within-site resampling (Kingman/WF) component of the interacting FV generator. -/
def ifvResampGen (c0 : ℝ) (f : MvPolynomial (S × E) ℝ) : MvPolynomial (S × E) ℝ :=
  C (c0 / 2) *
    ∑ s : S, ∑ i : E, ∑ j : E,
      X (s, i) * (C (if i = j then (1 : ℝ) else 0) - X (s, j)) *
        pderiv (s, i) (pderiv (s, j) f)

/-- Migration drift component (`q s t` = gene flow into site `s` from site `t`). -/
def ifvMigGen (q : S → S → ℝ) (f : MvPolynomial (S × E) ℝ) : MvPolynomial (S × E) ℝ :=
  ∑ s : S, ∑ i : E, (∑ t : S, C (q s t) * (X (t, i) - X (s, i))) * pderiv (s, i) f

/-- Mutation drift component (`(x_s B)_i = ∑_j x_{s,j} B_{ji}`). -/
def ifvMutGen (B : E → E → ℝ) (f : MvPolynomial (S × E) ℝ) : MvPolynomial (S × E) ℝ :=
  ∑ s : S, ∑ i : E, (∑ j : E, C (B j i) * X (s, j)) * pderiv (s, i) f

/-- Replicator / genic selection drift component `x_{s,i} (V_i - ∑_j V_j x_{s,j})`. -/
def ifvSelGen (V : E → ℝ) (f : MvPolynomial (S × E) ℝ) : MvPolynomial (S × E) ℝ :=
  ∑ s : S, ∑ i : E,
    (X (s, i) * (C (V i) - ∑ j : E, C (V j) * X (s, j))) * pderiv (s, i) f

/-- Full interacting Fleming–Viot generator on `MvPolynomial (S × E) ℝ`.
Source: dawson_greven2011_duality, generator eq. (1.24), p. 7. -/
def ifvGen (c0 : ℝ) (q : S → S → ℝ) (B : E → E → ℝ) (V : E → ℝ)
    (f : MvPolynomial (S × E) ℝ) : MvPolynomial (S × E) ℝ :=
  ifvResampGen c0 f + ifvMigGen q f + ifvMutGen B f + ifvSelGen V f

/-- Dual migration operator on coordinate `k` of the test function `ρ`. -/
def ifvMigOp (q : S → S → ℝ) {n : ℕ} (k : Fin n) (ρ : (Fin n → S × E) → ℝ) :
    (Fin n → S × E) → ℝ :=
  fun e => (∑ s' : S, q s' (e k).1 * ρ (Function.update e k (s', (e k).2))) -
    (∑ u : S, q (e k).1 u) * ρ e

/-- Dual mutation operator on coordinate `k` of the test function `ρ`. -/
def ifvMutOp (B : E → E → ℝ) {n : ℕ} (k : Fin n) (ρ : (Fin n → S × E) → ℝ) :
    (Fin n → S × E) → ℝ :=
  fun e => ∑ v : E, B (e k).2 v * ρ (Function.update e k ((e k).1, v))

/-- Dual selection potential weight `V(y_k) ρ(e)` on coordinate `k`. -/
def ifvSelPotOp (V : E → ℝ) {n : ℕ} (k : Fin n) (ρ : (Fin n → S × E) → ℝ) :
    (Fin n → S × E) → ℝ :=
  fun e => V (e k).2 * ρ e

/-- Dual selection branching term `⟨ρ ⊗_k V, x^{n+1}⟩` spawning a lineage at site `(e k).1`. -/
def ifvSelBranchTerm (V : E → ℝ) {n : ℕ} (k : Fin n) (ρ : (Fin n → S × E) → ℝ) :
    MvPolynomial (S × E) ℝ :=
  ∑ e : Fin n → S × E,
    C (ρ e) * (∏ m : Fin n, X (e m)) * ∑ v : E, C (V v) * X ((e k).1, v)

/-- Same-site pairwise coalescence term for lineages `k` and `l`. -/
def ifvCoalPairTerm {n : ℕ} (k l : Fin n) (ρ : (Fin n → S × E) → ℝ) :
    MvPolynomial (S × E) ℝ :=
  ∑ e : Fin n → S × E,
    if (e k).1 = (e l).1 then
      C (ρ e) * ((if (e k).2 = (e l).2 then X (e k) else 0) - X (e k) * X (e l)) *
        ∏ m ∈ (univ.erase k).erase l, X (e m)
    else 0

/-- Full function-valued dual generator for the interacting Fleming–Viot process.
Source: dawson_greven2011_duality, Theorem 2, eq. (2.37), pp. 16–17. -/
def ifvDualGen (c0 : ℝ) (q : S → S → ℝ) (B : E → E → ℝ) (V : E → ℝ) {n : ℕ}
    (ρ : (Fin n → S × E) → ℝ) : MvPolynomial (S × E) ℝ :=
  C (c0 / 2) * (∑ k : Fin n, ∑ l ∈ univ.erase k, ifvCoalPairTerm k l ρ) +
    (∑ k : Fin n, ifvPairing (ifvMigOp q k ρ)) +
    (∑ k : Fin n, ifvPairing (ifvMutOp B k ρ)) +
    ∑ k : Fin n, (ifvPairing (ifvSelPotOp V k ρ) - ifvSelBranchTerm V k ρ)

omit [Fintype S] [DecidableEq S] [Fintype E] [DecidableEq E] in
private theorem pderiv_C_mul_ifv (p : S × E) (a : ℝ) (f : MvPolynomial (S × E) ℝ) :
    pderiv p (C a * f) = C a * pderiv p f := by
  rw [Derivation.leibniz, pderiv_C, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]

omit [Fintype S] [Fintype E] in
private theorem pderiv_prod_ifv {n : ℕ} (p : S × E) (e : Fin n → S × E) :
    pderiv p (∏ k : Fin n, (X (e k) : MvPolynomial (S × E) ℝ)) =
      ∑ k : Fin n, (if e k = p then (1 : MvPolynomial (S × E) ℝ) else 0) *
        ∏ m ∈ univ.erase k, X (e m) := by
  rw [Rhone.Diffusion.derivation_prod]
  refine sum_congr rfl fun k _ => ?_
  by_cases h : e k = p
  · simp [pderiv_X, h]
  · simp [pderiv_X, h]

omit [Fintype S] [Fintype E] in
private theorem pderiv_pderiv_prod_ifv {n : ℕ} (p₁ p₂ : S × E) (e : Fin n → S × E) :
    pderiv p₁ (pderiv p₂ (∏ k : Fin n, (X (e k) : MvPolynomial (S × E) ℝ))) =
      ∑ k : Fin n, ∑ l ∈ univ.erase k,
        (if e k = p₂ then (1 : MvPolynomial (S × E) ℝ) else 0) *
        (if e l = p₁ then (1 : MvPolynomial (S × E) ℝ) else 0) *
        ∏ m ∈ (univ.erase k).erase l, X (e m) := by
  rw [pderiv_prod_ifv, map_sum]
  refine sum_congr rfl fun k _ => ?_
  by_cases hk : e k = p₂
  · simp only [hk, ↓reduceIte, one_mul]
    rw [Rhone.Diffusion.derivation_prod]
    refine sum_congr rfl fun l _ => ?_
    by_cases hl : e l = p₁
    · simp [pderiv_X, hl]
    · simp [pderiv_X, hl]
  · simp [hk]

omit [Fintype S] [DecidableEq S] [Fintype E] [DecidableEq E] in
private theorem prod_X_update_ifv {n : ℕ} (e : Fin n → S × E) (k : Fin n) (p : S × E) :
    X p * (∏ m ∈ univ.erase k, (X (e m) : MvPolynomial (S × E) ℝ)) =
      ∏ m : Fin n, X (Function.update e k p m) := by
  rw [← mul_prod_erase univ (fun m => (X (Function.update e k p m) : MvPolynomial (S × E) ℝ))
    (mem_univ k), Function.update_self]
  congr 1
  refine prod_congr rfl fun m hm => ?_
  rw [Function.update_of_ne (ne_of_mem_erase hm)]

omit [Fintype S] [DecidableEq S] [Fintype E] [DecidableEq E] in
private theorem prod_X_self_ifv {n : ℕ} (e : Fin n → S × E) (k : Fin n) :
    X (e k) * (∏ m ∈ univ.erase k, (X (e m) : MvPolynomial (S × E) ℝ)) =
      ∏ m : Fin n, X (e m) := by
  simpa only [Function.update_eq_self] using prod_X_update_ifv e k (e k)

private theorem ifvResamp_monomial {n : ℕ} (e : Fin n → S × E) :
    (∑ s : S, ∑ i : E, ∑ j : E,
      X (s, i) * (C (if i = j then (1 : ℝ) else 0) - X (s, j)) *
        pderiv (s, i) (pderiv (s, j) (∏ k : Fin n, (X (e k) : MvPolynomial (S × E) ℝ)))) =
      ∑ k : Fin n, ∑ l ∈ univ.erase k,
        if (e k).1 = (e l).1 then
          ((if (e k).2 = (e l).2 then X (e k) else 0) - X (e k) * X (e l)) *
            ∏ m ∈ (univ.erase k).erase l, X (e m)
        else 0 := by
  simp only [pderiv_pderiv_prod_ifv, mul_sum]
  conv_lhs => arg 2; ext s; arg 2; ext i; rw [sum_comm]
  conv_lhs => arg 2; ext s; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  conv_lhs => arg 2; ext s; arg 2; ext i; rw [sum_comm]
  conv_lhs => arg 2; ext s; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_eq_single (e l).1]
  · rw [sum_eq_single (e l).2]
    · by_cases hs : (e k).1 = (e l).1
      · simp only [hs, ↓reduceIte]
        rw [sum_eq_single (e k).2]
        · have hek : e k = ((e l).1, (e k).2) := Prod.ext hs rfl
          have hel : e l = ((e l).1, (e l).2) := Prod.eta (e l) |>.symm
          rw [← hek, ← hel]
          by_cases hy : (e k).2 = (e l).2
          · have hekl : e k = e l := Prod.ext hs hy
            rw [hekl]
            simp only [↓reduceIte, map_one, one_mul]
            ring
          · simp only [hy, Ne.symm hy, ↓reduceIte, map_zero, one_mul]
            ring
        · intro j _ hj
          have hne : e k ≠ ((e l).1, j) := fun h => hj (congrArg Prod.snd h).symm
          simp [hne]
        · simp
      · simp only [hs, ↓reduceIte]
        exact sum_eq_zero fun j _ => by
          have hne : e k ≠ ((e l).1, j) := fun h => hs (by simpa using congrArg Prod.fst h)
          simp [hne]
    · intro i _ hi
      exact sum_eq_zero fun j _ => by
        have hne : e l ≠ ((e l).1, i) := fun h => hi (congrArg Prod.snd h).symm
        simp [hne]
    · simp
  · intro s _ hs
    exact sum_eq_zero fun i _ => sum_eq_zero fun j _ => by
      have hne : e l ≠ (s, i) := fun h => hs (congrArg Prod.fst h).symm
      simp [hne]
  · simp

theorem ifvResampGen_pairing (c0 : ℝ) {n : ℕ} (ρ : (Fin n → S × E) → ℝ) :
    ifvResampGen c0 (ifvPairing ρ) =
      C (c0 / 2) * ∑ k : Fin n, ∑ l ∈ univ.erase k, ifvCoalPairTerm k l ρ := by
  unfold ifvResampGen
  congr 1
  have hpp : ∀ s : S, ∀ i j : E, pderiv (s, i) (pderiv (s, j) (ifvPairing ρ)) =
      ∑ e : Fin n → S × E, C (ρ e) *
        pderiv (s, i) (pderiv (s, j) (∏ k : Fin n, (X (e k) : MvPolynomial (S × E) ℝ))) := by
    intro s i j
    simp only [ifvPairing, map_sum, pderiv_C_mul_ifv]
  simp only [hpp, mul_sum]
  conv_lhs => arg 2; ext s; arg 2; ext i; rw [sum_comm]
  conv_lhs => arg 2; ext s; rw [sum_comm]
  rw [sum_comm]
  have hre :
      (∑ e : Fin n → S × E, ∑ s : S, ∑ i : E, ∑ j : E,
        X (s, i) * (C (if i = j then (1 : ℝ) else 0) - X (s, j)) *
          (C (ρ e) * pderiv (s, i) (pderiv (s, j)
            (∏ k : Fin n, (X (e k) : MvPolynomial (S × E) ℝ))))) =
      ∑ e : Fin n → S × E, C (ρ e) *
        (∑ s : S, ∑ i : E, ∑ j : E,
          X (s, i) * (C (if i = j then (1 : ℝ) else 0) - X (s, j)) *
            pderiv (s, i) (pderiv (s, j)
              (∏ k : Fin n, (X (e k) : MvPolynomial (S × E) ℝ)))) := by
    refine sum_congr rfl fun e _ => ?_
    simp only [mul_sum]
    refine sum_congr rfl fun s _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [hre]
  simp only [ifvResamp_monomial, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  unfold ifvCoalPairTerm
  refine sum_congr rfl fun e _ => ?_
  by_cases hs : (e k).1 = (e l).1
  · simp only [hs, ↓reduceIte]
    ring
  · simp [hs]

omit [DecidableEq S] [DecidableEq E] in
private theorem ifv_drift_collapse {n : ℕ} (D : S → E → MvPolynomial (S × E) ℝ)
    (ρ : (Fin n → S × E) → ℝ) :
    (∑ s : S, ∑ i : E, D s i * pderiv (s, i) (ifvPairing ρ)) =
      ∑ k : Fin n, ∑ e : Fin n → S × E,
        D (e k).1 (e k).2 * (C (ρ e) * ∏ m ∈ univ.erase k, X (e m)) := by
  classical
  have hp : ∀ s : S, ∀ i : E, pderiv (s, i) (ifvPairing ρ) =
      ∑ e : Fin n → S × E, C (ρ e) * ∑ k : Fin n,
        (if e k = (s, i) then (1 : MvPolynomial (S × E) ℝ) else 0) *
          ∏ m ∈ univ.erase k, X (e m) := by
    intro s i
    simp only [ifvPairing, map_sum, pderiv_C_mul_ifv, pderiv_prod_ifv]
  simp only [hp, mul_sum]
  conv_lhs => arg 2; ext s; arg 2; ext i; rw [sum_comm]
  conv_lhs => arg 2; ext s; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  conv_lhs => arg 2; ext s; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_eq_single (e k).1]
  · rw [sum_eq_single (e k).2]
    · simp
    · intro i _ hi
      have hne : e k ≠ ((e k).1, i) := fun h => hi (congrArg Prod.snd h).symm
      simp [hne]
    · simp
  · intro s _ hs
    exact sum_eq_zero fun i _ => by
      have hne : e k ≠ (s, i) := fun h => hs (congrArg Prod.fst h).symm
      simp [hne]
  · simp

private def migSwapEquiv {n : ℕ} (k : Fin n) :
    ((Fin n → S × E) × S) ≃ ((Fin n → S × E) × S) where
  toFun p := (Function.update p.1 k (p.2, (p.1 k).2), (p.1 k).1)
  invFun p := (Function.update p.1 k (p.2, (p.1 k).2), (p.1 k).1)
  left_inv p := by
    ext : 1
    · simp [Function.update_idem, Function.update_eq_self]
    · simp
  right_inv p := by
    ext : 1
    · simp [Function.update_idem, Function.update_eq_self]
    · simp

omit [DecidableEq S] [DecidableEq E] in
theorem ifvMigGen_pairing (q : S → S → ℝ) {n : ℕ} (ρ : (Fin n → S × E) → ℝ) :
    ifvMigGen q (ifvPairing ρ) = ∑ k : Fin n, ifvPairing (ifvMigOp q k ρ) := by
  unfold ifvMigGen
  rw [ifv_drift_collapse]
  refine sum_congr rfl fun k _ => ?_
  have hsplit :
      (∑ e : Fin n → S × E,
        (∑ t : S, C (q (e k).1 t) * (X (t, (e k).2) - X ((e k).1, (e k).2))) *
          (C (ρ e) * ∏ m ∈ univ.erase k, X (e m))) =
      (∑ p : (Fin n → S × E) × S,
        C (q (p.1 k).1 p.2 * ρ p.1) *
          ∏ m : Fin n, X (Function.update p.1 k (p.2, (p.1 k).2) m)) -
      (∑ e : Fin n → S × E,
        C ((∑ u : S, q (e k).1 u) * ρ e) * ∏ m : Fin n, X (e m)) := by
    rw [Fintype.sum_prod_type, ← sum_sub_distrib]
    refine sum_congr rfl fun e _ => ?_
    have h2term : C ((∑ u : S, q (e k).1 u) * ρ e) * ∏ m : Fin n, X (e m) =
        ∑ t : S, C (q (e k).1 t) * C (ρ e) * ∏ m : Fin n, X (e m) := by
      rw [map_mul, map_sum, sum_mul, sum_mul]
    rw [sum_mul, h2term, ← sum_sub_distrib]
    refine sum_congr rfl fun t _ => ?_
    have h1 := prod_X_update_ifv e k (t, (e k).2)
    have h2 := prod_X_self_ifv e k
    have hek : ((e k).1, (e k).2) = e k := Prod.eta (e k)
    rw [hek, ← h1, ← h2, map_mul]
    ring
  rw [hsplit]
  rw [Fintype.sum_equiv (migSwapEquiv k) _
    (fun p => C (q p.2 (p.1 k).1 * ρ (Function.update p.1 k (p.2, (p.1 k).2))) *
      ∏ m : Fin n, X (p.1 m))]
  · rw [Fintype.sum_prod_type, ← sum_sub_distrib]
    unfold ifvPairing ifvMigOp
    refine sum_congr rfl fun e _ => ?_
    simp only [map_sub, map_sum, sub_mul, sum_mul]
  · intro p
    simp [migSwapEquiv, Function.update_idem, Function.update_eq_self]

private def mutSwapEquiv {n : ℕ} (k : Fin n) :
    ((Fin n → S × E) × E) ≃ ((Fin n → S × E) × E) where
  toFun p := (Function.update p.1 k ((p.1 k).1, p.2), (p.1 k).2)
  invFun p := (Function.update p.1 k ((p.1 k).1, p.2), (p.1 k).2)
  left_inv p := by
    ext : 1
    · simp [Function.update_idem, Function.update_eq_self]
    · simp
  right_inv p := by
    ext : 1
    · simp [Function.update_idem, Function.update_eq_self]
    · simp

omit [DecidableEq S] [DecidableEq E] in
theorem ifvMutGen_pairing (B : E → E → ℝ) {n : ℕ} (ρ : (Fin n → S × E) → ℝ) :
    ifvMutGen B (ifvPairing ρ) = ∑ k : Fin n, ifvPairing (ifvMutOp B k ρ) := by
  unfold ifvMutGen
  rw [ifv_drift_collapse]
  refine sum_congr rfl fun k _ => ?_
  have hrew :
      (∑ e : Fin n → S × E,
        (∑ j : E, C (B j (e k).2) * X ((e k).1, j)) *
          (C (ρ e) * ∏ m ∈ univ.erase k, X (e m))) =
      ∑ p : (Fin n → S × E) × E,
        C (B p.2 (p.1 k).2 * ρ p.1) *
          ∏ m : Fin n, X (Function.update p.1 k ((p.1 k).1, p.2) m) := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun e _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [← prod_X_update_ifv e k ((e k).1, j), map_mul]
    ring
  rw [hrew]
  rw [Fintype.sum_equiv (mutSwapEquiv k) _
    (fun p => C (B (p.1 k).2 p.2 * ρ (Function.update p.1 k ((p.1 k).1, p.2))) *
      ∏ m : Fin n, X (p.1 m))]
  · rw [Fintype.sum_prod_type]
    unfold ifvPairing ifvMutOp
    refine sum_congr rfl fun e _ => ?_
    simp only [map_sum, sum_mul]
  · intro p
    simp [mutSwapEquiv, Function.update_idem, Function.update_eq_self]

omit [DecidableEq S] [DecidableEq E] in
theorem ifvSelGen_pairing (V : E → ℝ) {n : ℕ} (ρ : (Fin n → S × E) → ℝ) :
    ifvSelGen V (ifvPairing ρ) =
      ∑ k : Fin n, (ifvPairing (ifvSelPotOp V k ρ) - ifvSelBranchTerm V k ρ) := by
  unfold ifvSelGen
  rw [ifv_drift_collapse]
  refine sum_congr rfl fun k _ => ?_
  unfold ifvPairing ifvSelPotOp ifvSelBranchTerm
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun e _ => ?_
  have hek : ((e k).1, (e k).2) = e k := Prod.eta (e k)
  rw [hek, ← prod_X_self_ifv e k, map_mul]
  ring

/-- Master interacting Fleming–Viot generator duality identity on `MvPolynomial (S × E) ℝ`
for arbitrary finite site set `S`, finite type space `E`, lineage count `n`, pair rate `c0`,
migration `q`, mutation `B`, and selection potential `V`.
Source: dawson_greven2011_duality, Theorem 2, eq. (2.37), pp. 16–17. -/
theorem ifvGen_pairing (c0 : ℝ) (q : S → S → ℝ) (B : E → E → ℝ) (V : E → ℝ) {n : ℕ}
    (ρ : (Fin n → S × E) → ℝ) :
    ifvGen c0 q B V (ifvPairing ρ) = ifvDualGen c0 q B V ρ := by
  unfold ifvGen ifvDualGen
  rw [ifvResampGen_pairing, ifvMigGen_pairing, ifvMutGen_pairing, ifvSelGen_pairing]

omit [DecidableEq S] in
/-- Shift invariance of the interacting Fleming–Viot generator under `V ↦ V + c` on the
product of simplices (`∀ s, ∑ y, x (s, y) = 1`).
Source: dawson_greven2011_duality, Theorem 2, eq. (2.37), pp. 16–17. -/
theorem ifvGen_shift_V_eval (c0 : ℝ) (q : S → S → ℝ) (B : E → E → ℝ) (V : E → ℝ) (c : ℝ)
    {x : S × E → ℝ} (hx : ∀ s : S, ∑ j : E, x (s, j) = 1) (f : MvPolynomial (S × E) ℝ) :
    eval x (ifvGen c0 q B (fun i => V i + c) f) = eval x (ifvGen c0 q B V f) := by
  unfold ifvGen
  simp only [map_add]
  congr 1
  unfold ifvSelGen
  simp only [map_sum, map_mul, map_sub, eval_X, eval_C]
  refine sum_congr rfl fun s _ => sum_congr rfl fun i _ => ?_
  have hbar : (∑ j : E, (V j + c) * x (s, j)) = (∑ j : E, V j * x (s, j)) + c := by
    have h1 : ∀ j : E, (V j + c) * x (s, j) = V j * x (s, j) + c * x (s, j) := fun j => by ring
    simp_rw [h1, sum_add_distrib, ← mul_sum, hx s, mul_one]
  rw [hbar]
  ring

/-- Non-negative branching-weight shift (`V' i = V i - V_max ≤ 0`, hence `-V' i ≥ 0`):
preserves `ifvGen` on the product of simplices while making every dual branching weight
non-negative.
Source: dawson_greven2011_duality, Theorem 2, eq. (2.37), pp. 16–17. -/
theorem ifv_nonneg_branching_shift [Nonempty E] (c0 : ℝ) (q : S → S → ℝ) (B : E → E → ℝ)
    (V : E → ℝ) :
    ∃ V' : E → ℝ, (∀ i : E, 0 ≤ -V' i) ∧
      (∀ (x : S × E → ℝ), (∀ s : S, ∑ j : E, x (s, j) = 1) →
        ∀ f : MvPolynomial (S × E) ℝ, eval x (ifvGen c0 q B V' f) = eval x (ifvGen c0 q B V f)) ∧
      (∀ (n : ℕ) (ρ : (Fin n → S × E) → ℝ),
        ifvGen c0 q B V' (ifvPairing ρ) = ifvDualGen c0 q B V' ρ) := by
  let vmax : ℝ := univ.sup' univ_nonempty V
  let V' : E → ℝ := fun i => V i + (-vmax)
  refine ⟨V', fun i => ?_, fun x hx f => ifvGen_shift_V_eval c0 q B V (-vmax) hx f,
    fun _ ρ => ifvGen_pairing c0 q B V' ρ⟩
  have hle : V i ≤ vmax := le_sup' V (mem_univ i)
  dsimp only [V']
  linarith

/-- Structured neutral duality (`B = 0, V = 0, c0 = 1`).
Source: dawson_greven2011_duality, Theorem 2, eq. (2.37), pp. 16–17. -/
theorem duality_pairs_structured_neutral (q : S → S → ℝ) {n : ℕ}
    (ρ : (Fin n → S × E) → ℝ) :
    ifvGen 1 q (fun _ _ => 0) (fun _ => 0) (ifvPairing ρ) =
      ifvDualGen 1 q (fun _ _ => 0) (fun _ => 0) ρ :=
  ifvGen_pairing 1 q (fun _ _ => 0) (fun _ => 0) ρ

/-- Structured duality with migration only (`B = 0, V = 0, c0 = 1`).
Source: dawson_greven2011_duality, Theorem 2, eq. (2.37), pp. 16–17. -/
theorem duality_pairs_structured_structure (q : S → S → ℝ) {n : ℕ}
    (ρ : (Fin n → S × E) → ℝ) :
    ifvGen 1 q (fun _ _ => 0) (fun _ => 0) (ifvPairing ρ) =
      ifvDualGen 1 q (fun _ _ => 0) (fun _ => 0) ρ :=
  ifvGen_pairing 1 q (fun _ _ => 0) (fun _ => 0) ρ

/-- Structured duality with mutation (`V = 0, c0 = 1`).
Source: dawson_greven2011_duality, Theorem 2, eq. (2.37), pp. 16–17. -/
theorem duality_pairs_structured_mutation (q : S → S → ℝ) (B : E → E → ℝ) {n : ℕ}
    (ρ : (Fin n → S × E) → ℝ) :
    ifvGen 1 q B (fun _ => 0) (ifvPairing ρ) =
      ifvDualGen 1 q B (fun _ => 0) ρ :=
  ifvGen_pairing 1 q B (fun _ => 0) ρ

/-- Structured duality with selection (`c0 = 1`, arbitrary `q, B, V`,
plus non-negative branching-weight shifted form).
Source: dawson_greven2011_duality, Theorem 2, eq. (2.37), pp. 16–17. -/
theorem duality_pairs_structured_selection [Nonempty E] (q : S → S → ℝ) (B : E → E → ℝ)
    (V : E → ℝ) :
    (∀ (n : ℕ) (ρ : (Fin n → S × E) → ℝ),
      ifvGen 1 q B V (ifvPairing ρ) = ifvDualGen 1 q B V ρ) ∧
    ∃ V' : E → ℝ, (∀ i : E, 0 ≤ -V' i) ∧
      (∀ (x : S × E → ℝ), (∀ s : S, ∑ j : E, x (s, j) = 1) →
        ∀ f : MvPolynomial (S × E) ℝ, eval x (ifvGen 1 q B V' f) = eval x (ifvGen 1 q B V f)) ∧
      (∀ (n : ℕ) (ρ : (Fin n → S × E) → ℝ),
        ifvGen 1 q B V' (ifvPairing ρ) = ifvDualGen 1 q B V' ρ) :=
  ⟨fun _ ρ => ifvGen_pairing 1 q B V ρ, ifv_nonneg_branching_shift 1 q B V⟩

end Rhone.Coalescent

end
