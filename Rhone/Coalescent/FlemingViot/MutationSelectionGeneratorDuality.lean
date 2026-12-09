/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Diffusion.WeakSelectionGenerator
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Matrix.Basic

/-!
# Finite-type Fleming–Viot polynomial generator duality (neutral, mutation, genic selection)

Exact `MvPolynomial E ℝ` intertwining identities for a finite type space `E`:
- Kingman coalescence (`fvKingmanOp_fvPair_ordered`),
- general mutation rate matrix `B` (`fvMutDriftOp_fvPair`),
- genic selection fitness vector `V` (`fvSelDriftOp_fvPair`),
- combined Fleming–Viot + mutation (`fvKingmanMutOp_fvPair`) and
  Fleming–Viot + genic selection (`fvKingmanSelOp_fvPair`).

Source: birkner_blath_mohle_steinrucken_tams2009, sec. 5.2 Eqs. (5.4)–(5.5), p. 27;
gonzalez_casanova_spano2018, Prop. 2.9 Eq. (17), Prop. 3.8. -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent.FVGeneratorDuality

open Finset MvPolynomial Rhone.Diffusion

/-- Sampling monomial `∏ m, X (y m)` associated to a tuple of types `y : ι → E`. -/
def fvMonomial {E ι : Type*} [Fintype ι] (y : ι → E) : MvPolynomial E ℝ :=
  ∏ m : ι, X (y m)

/-- Polynomial pairing `⟨ρ, z^ι⟩ = ∑ y, ρ(y) ∏ m, z_{y m}` in `MvPolynomial E ℝ`. -/
def fvPair {E ι : Type*} [Fintype E] [Fintype ι] [DecidableEq ι] (ρ : (ι → E) → ℝ) :
    MvPolynomial E ℝ :=
  ∑ y : ι → E, C (ρ y) * fvMonomial y

open Classical in
/-- Kingman resampling diffusion operator `(c₀ / 2) ∑_{i,j} x_i (δ_{ij} - x_j) ∂_i ∂_j`. -/
def fvKingmanOp {E : Type*} [Fintype E] (c₀ : ℝ) (f : MvPolynomial E ℝ) :
    MvPolynomial E ℝ :=
  C (c₀ / 2) * ∑ i : E, ∑ j : E,
    X i * (C (if i = j then (1 : ℝ) else 0) - X j) * pderiv i (pderiv j f)

/-- Mutation drift operator `∑_i (∑_j B_{ji} x_j) ∂_i`. -/
def fvMutDriftOp {E : Type*} [Fintype E] (B : Matrix E E ℝ) (f : MvPolynomial E ℝ) :
    MvPolynomial E ℝ :=
  ∑ i : E, (∑ j : E, C (B j i) * X j) * pderiv i f

/-- Genic selection drift operator `∑_i x_i (V_i - ∑_j V_j x_j) ∂_i`. -/
def fvSelDriftOp {E : Type*} [Fintype E] (V : E → ℝ) (f : MvPolynomial E ℝ) :
    MvPolynomial E ℝ :=
  ∑ i : E, X i * (C (V i) - ∑ j : E, C (V j) * X j) * pderiv i f

/-- Coordinate identification map merging coordinate `k` onto coordinate `l` (`l ≠ k`). -/
def identCoord {E ι : Type*} [DecidableEq ι] (k l : ι) (hlk : l ≠ k)
    (y : {m : ι // m ≠ k} → E) (m : ι) : E :=
  if h : m = k then y ⟨l, hlk⟩ else y ⟨m, h⟩

/-- Dual pairwise merger operator on test functions `ρ : (ι → E) → ℝ`. -/
def dualMerge {E ι : Type*} [DecidableEq ι] (k l : ι) (hlk : l ≠ k)
    (ρ : (ι → E) → ℝ) (y : {m : ι // m ≠ k} → E) : ℝ :=
  ρ (identCoord k l hlk y)

/-- Dual mutation operator acting on coordinate `k` of a test function `ρ`. -/
def dualMutCoord {E ι : Type*} [Fintype E] [DecidableEq ι] (B : Matrix E E ℝ) (k : ι)
    (ρ : (ι → E) → ℝ) (y : ι → E) : ℝ :=
  ∑ v : E, B (y k) v * ρ (Function.update y k v)

/-- Dual branching test function `ρ ⊗ V` on `Option ι → E`. -/
def dualBranch {E ι : Type*} (V : E → ℝ) (ρ : (ι → E) → ℝ) (y : Option ι → E) : ℝ :=
  ρ (fun m => y (some m)) * V (y none)

theorem pderiv_fvMonomial {E ι : Type*} [DecidableEq E] [Fintype ι] [DecidableEq ι]
    (i : E) (y : ι → E) :
    pderiv i (fvMonomial y) =
      ∑ k : ι, (if y k = i then (1 : MvPolynomial E ℝ) else 0) *
        ∏ m ∈ univ.erase k, X (y m) := by
  unfold fvMonomial
  rw [derivation_prod]
  refine sum_congr rfl fun k _ => ?_
  rw [pderiv_X, Pi.single_apply]

theorem pderiv_pderiv_fvMonomial {E ι : Type*} [DecidableEq E] [Fintype ι] [DecidableEq ι]
    (i j : E) (y : ι → E) :
    pderiv i (pderiv j (fvMonomial y)) =
      ∑ k : ι, ∑ l ∈ univ.erase k,
        (if y k = j then (1 : MvPolynomial E ℝ) else 0) *
        (if y l = i then (1 : MvPolynomial E ℝ) else 0) *
        ∏ m ∈ (univ.erase k).erase l, X (y m) := by
  rw [pderiv_fvMonomial, map_sum]
  refine sum_congr rfl fun k _ => ?_
  by_cases hkj : y k = j
  · simp only [hkj, ite_true, one_mul, derivation_prod]
    refine sum_congr rfl fun l _ => ?_
    rw [pderiv_X, Pi.single_apply]
  · simp [hkj]

open Classical in
private theorem sum_kingman_fvMonomial {E ι : Type*} [Fintype E] [Fintype ι] [DecidableEq ι]
    (y : ι → E) :
    (∑ i : E, ∑ j : E,
      X i * (C (if i = j then (1 : ℝ) else 0) - X j) *
        pderiv i (pderiv j (fvMonomial y))) =
    ∑ k : ι, ∑ l ∈ univ.erase k,
      ((if y l = y k then (1 : MvPolynomial E ℝ) else 0) *
        (∏ m ∈ univ.erase k, X (y m)) - fvMonomial y) := by
  simp_rw [pderiv_pderiv_fvMonomial, mul_sum]
  rw [sum_comm]
  have h1 : ∀ j : E,
      (∑ i : E, ∑ k : ι, ∑ l ∈ univ.erase k,
        X i * (C (if i = j then (1 : ℝ) else 0) - X j) *
          ((if y k = j then (1 : MvPolynomial E ℝ) else 0) *
            (if y l = i then (1 : MvPolynomial E ℝ) else 0) *
            ∏ m ∈ (univ.erase k).erase l, X (y m))) =
      ∑ k : ι, ∑ l ∈ univ.erase k, ∑ i : E,
        X i * (C (if i = j then (1 : ℝ) else 0) - X j) *
          ((if y k = j then (1 : MvPolynomial E ℝ) else 0) *
            (if y l = i then (1 : MvPolynomial E ℝ) else 0) *
            ∏ m ∈ (univ.erase k).erase l, X (y m)) := by
    intro j
    rw [sum_comm]
    refine sum_congr rfl fun k _ => sum_comm
  simp_rw [h1]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun l hl => ?_
  rw [sum_eq_single (y k)]
  · rw [sum_eq_single (y l)]
    · have hmul : (X (y l) : MvPolynomial E ℝ) * ∏ m ∈ (univ.erase k).erase l, X (y m) =
          ∏ m ∈ univ.erase k, X (y m) :=
        Finset.mul_prod_erase (univ.erase k) (fun m => (X (y m) : MvPolynomial E ℝ)) hl
      have hfull : (X (y k) : MvPolynomial E ℝ) * ∏ m ∈ univ.erase k, X (y m) = fvMonomial y :=
        Finset.mul_prod_erase univ (fun m => (X (y m) : MvPolynomial E ℝ)) (mem_univ k)
      by_cases hlk : y l = y k
      · simp only [hlk, ite_true, map_one, one_mul]
        calc
          (X (y k) : MvPolynomial E ℝ) * (1 - X (y k)) *
              ∏ m ∈ (univ.erase k).erase l, X (y m)
              = X (y k) * ∏ m ∈ (univ.erase k).erase l, X (y m) -
                  X (y k) * (X (y k) * ∏ m ∈ (univ.erase k).erase l, X (y m)) := by ring
          _ = ∏ m ∈ univ.erase k, X (y m) - fvMonomial y := by
              rw [← hlk, hmul, hlk, hfull]
      · simp only [hlk, ↓reduceIte, map_zero, zero_sub, mul_neg, one_mul, zero_mul]
        calc
          -((X (y l) : MvPolynomial E ℝ) * X (y k)) *
              ∏ m ∈ (univ.erase k).erase l, X (y m)
              = -(X (y k) * (X (y l) * ∏ m ∈ (univ.erase k).erase l, X (y m))) := by ring
          _ = -fvMonomial y := by rw [hmul, hfull]
    · intro i _ hi; simp [Ne.symm hi]
    · simp
  · intro j _ hj
    refine sum_eq_zero fun i _ => ?_
    simp [Ne.symm hj]
  · simp

open Classical in
private theorem sum_ident_eq_fvPair {E ι : Type*} [Fintype E] [Fintype ι] [DecidableEq ι]
    (ρ : (ι → E) → ℝ) (k l : ι) (hlk : l ≠ k) :
    (∑ y : ι → E, C (ρ y) * ((if y l = y k then (1 : MvPolynomial E ℝ) else 0) *
      ∏ m ∈ univ.erase k, X (y m))) =
    fvPair (dualMerge k l hlk ρ) := by
  have hfilter :
      (∑ y : ι → E, C (ρ y) * ((if y l = y k then (1 : MvPolynomial E ℝ) else 0) *
        ∏ m ∈ univ.erase k, X (y m))) =
      ∑ y ∈ univ.filter (fun y : ι → E => y l = y k),
        C (ρ y) * ∏ m ∈ univ.erase k, X (y m) := by
    rw [sum_filter]
    refine sum_congr rfl fun y _ => ?_
    by_cases h : y l = y k <;> simp [h]
  rw [hfilter, fvPair]
  refine Finset.sum_bij'
    (fun y _ => fun m : {m : ι // m ≠ k} => y m.val)
    (fun y' _ => identCoord k l hlk y') ?_ ?_ ?_ ?_ ?_
  · intro _ _; exact mem_univ _
  · intro y' _
    simp [identCoord, hlk]
  · intro y hy
    have hylk : y l = y k := (mem_filter.mp hy).2
    funext m
    unfold identCoord
    by_cases hmk : m = k
    · subst hmk; simp [hylk]
    · simp [hmk]
  · intro y' _
    funext ⟨m, hm⟩
    simp [identCoord, hm]
  · intro y hy
    have hylk : y l = y k := (mem_filter.mp hy).2
    congr 1
    · congr 1
      unfold dualMerge
      congr 1
      funext m
      unfold identCoord
      by_cases hmk : m = k
      · subst hmk; simp [hylk]
      · simp [hmk]
    · unfold fvMonomial
      exact Finset.prod_subtype (univ.erase k) (p := fun m => m ≠ k)
        (fun m => by simp [mem_erase]) (fun m => (X (y m) : MvPolynomial E ℝ))

/-- Exact Kingman resampling intertwining on `MvPolynomial E ℝ` (ordered pairs). -/
theorem fvKingmanOp_fvPair_ordered {E ι : Type*} [Fintype E] [Fintype ι] [DecidableEq ι]
    (c₀ : ℝ) (ρ : (ι → E) → ℝ) :
    fvKingmanOp c₀ (fvPair ρ) =
      C (c₀ / 2) * ∑ k : ι, ∑ hl : {l : ι // l ≠ k},
        (fvPair (dualMerge k hl.val hl.property ρ) - fvPair ρ) := by
  classical
  unfold fvKingmanOp
  congr 1
  have hlin : ∀ i j : E, pderiv i (pderiv j (fvPair ρ)) =
      ∑ y : ι → E, C (ρ y) * pderiv i (pderiv j (fvMonomial y)) := by
    intro i j
    unfold fvPair
    rw [map_sum, map_sum]
    refine sum_congr rfl fun y _ => by rw [pderiv_C_mul, pderiv_C_mul]
  simp_rw [hlin, mul_sum]
  have hswap1 :
      (∑ i : E, ∑ j : E, ∑ y : ι → E,
        X i * (C (if i = j then (1 : ℝ) else 0) - X j) *
          (C (ρ y) * pderiv i (pderiv j (fvMonomial y)))) =
      ∑ y : ι → E, C (ρ y) * ∑ i : E, ∑ j : E,
        X i * (C (if i = j then (1 : ℝ) else 0) - X j) *
          pderiv i (pderiv j (fvMonomial y)) := by
    rw [sum_comm]
    have hs : ∀ j : E,
        (∑ i : E, ∑ y : ι → E,
          X i * (C (if i = j then (1 : ℝ) else 0) - X j) *
            (C (ρ y) * pderiv i (pderiv j (fvMonomial y)))) =
        ∑ y : ι → E, ∑ i : E,
          X i * (C (if i = j then (1 : ℝ) else 0) - X j) *
            (C (ρ y) * pderiv i (pderiv j (fvMonomial y))) := fun _ => sum_comm
    simp_rw [hs]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => by ring
  rw [hswap1]
  simp_rw [sum_kingman_fvMonomial, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  have hsub :
      (∑ l ∈ univ.erase k, ∑ y : ι → E, C (ρ y) *
        ((if y l = y k then (1 : MvPolynomial E ℝ) else 0) *
          (∏ m ∈ univ.erase k, X (y m)) - fvMonomial y)) =
      ∑ hl : {l : ι // l ≠ k}, ∑ y : ι → E, C (ρ y) *
        ((if y hl.val = y k then (1 : MvPolynomial E ℝ) else 0) *
          (∏ m ∈ univ.erase k, X (y m)) - fvMonomial y) :=
    Finset.sum_subtype (univ.erase k) (p := fun l => l ≠ k) (fun l => by simp [mem_erase]) _
  rw [hsub]
  refine sum_congr rfl fun ⟨l, hlk⟩ _ => ?_
  simp_rw [mul_sub, sum_sub_distrib]
  rw [sum_ident_eq_fvPair ρ k l hlk]
  rfl

/-- Symmetry of pairwise merger pairing under swapping `(k, l)`. -/
theorem fvPair_dualMerge_symm {E ι : Type*} [Fintype E] [Fintype ι] [DecidableEq ι]
    (ρ : (ι → E) → ℝ) (k l : ι) (hlk : l ≠ k) :
    fvPair (dualMerge k l hlk ρ) = fvPair (dualMerge l k hlk.symm ρ) := by
  classical
  rw [← sum_ident_eq_fvPair ρ k l hlk, ← sum_ident_eq_fvPair ρ l k hlk.symm]
  refine sum_congr rfl fun y _ => ?_
  by_cases h : y l = y k
  · rw [ite_eq_left h, ite_eq_left h.symm, one_mul, one_mul]
    congr 1
    have h1 : ∏ m ∈ univ.erase k, (X (y m) : MvPolynomial E ℝ) =
        X (y l) * ∏ m ∈ (univ.erase k).erase l, X (y m) :=
      (Finset.mul_prod_erase (univ.erase k) (fun m => (X (y m) : MvPolynomial E ℝ))
        (mem_erase.mpr ⟨hlk, mem_univ l⟩)).symm
    have h2 : ∏ m ∈ univ.erase l, (X (y m) : MvPolynomial E ℝ) =
        X (y k) * ∏ m ∈ (univ.erase l).erase k, X (y m) :=
      (Finset.mul_prod_erase (univ.erase l) (fun m => (X (y m) : MvPolynomial E ℝ))
        (mem_erase.mpr ⟨hlk.symm, mem_univ k⟩)).symm
    rw [h1, h2, h, erase_right_comm]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), zero_mul, zero_mul]

/-- Exact mutation drift intertwining on `MvPolynomial E ℝ` for any rate matrix `B`. -/
theorem fvMutDriftOp_fvPair {E ι : Type*} [Fintype E] [Fintype ι] [DecidableEq ι]
    (B : Matrix E E ℝ) (ρ : (ι → E) → ℝ) :
    fvMutDriftOp B (fvPair ρ) = ∑ k : ι, fvPair (dualMutCoord B k ρ) := by
  classical
  unfold fvMutDriftOp
  have hlin : ∀ i : E, pderiv i (fvPair ρ) =
      ∑ y : ι → E, C (ρ y) * pderiv i (fvMonomial y) := by
    intro i
    unfold fvPair
    rw [map_sum]
    refine sum_congr rfl fun y _ => pderiv_C_mul
  simp_rw [hlin, pderiv_fvMonomial]
  have h1 : ∀ y : ι → E,
      (∑ i : E, C (ρ y) * ((∑ j : E, C (B j i) * X j) * ∑ k : ι,
        (if y k = i then (1 : MvPolynomial E ℝ) else 0) *
          ∏ m ∈ univ.erase k, X (y m))) =
      ∑ k : ι, ∑ j : E, C (ρ y * B j (y k)) * fvMonomial (Function.update y k j) := by
    intro y
    have hpull :
        (∑ i : E, C (ρ y) * ((∑ j : E, C (B j i) * X j) * ∑ k : ι,
          (if y k = i then (1 : MvPolynomial E ℝ) else 0) *
            ∏ m ∈ univ.erase k, X (y m))) =
        ∑ k : ι, ∑ i : E, C (ρ y) * ((∑ j : E, C (B j i) * X j) *
          ((if y k = i then (1 : MvPolynomial E ℝ) else 0) *
            ∏ m ∈ univ.erase k, X (y m))) := by
      calc
        _ = ∑ i : E, ∑ k : ι, C (ρ y) * ((∑ j : E, C (B j i) * X j) *
              ((if y k = i then (1 : MvPolynomial E ℝ) else 0) *
                ∏ m ∈ univ.erase k, X (y m))) :=
              sum_congr rfl fun i _ => by rw [mul_sum, mul_sum]
        _ = _ := sum_comm
    rw [hpull]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_eq_single (y k)]
    · simp only [ite_true, one_mul, sum_mul, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      have hupd : (X j : MvPolynomial E ℝ) * ∏ m ∈ univ.erase k, X (y m) =
          fvMonomial (Function.update y k j) := by
        unfold fvMonomial
        rw [← Finset.mul_prod_erase univ
          (fun m => (X (Function.update y k j m) : MvPolynomial E ℝ)) (mem_univ k),
          Function.update_self]
        congr 1
        refine prod_congr rfl fun m hm => ?_
        rw [Function.update_of_ne (ne_of_mem_erase hm)]
      rw [← hupd, map_mul]
      ring
    · intro i _ hi; simp [Ne.symm hi]
    · simp
  have hstep :
      (∑ i : E, (∑ j : E, C (B j i) * X j) *
        ∑ y : ι → E, C (ρ y) * ∑ k : ι,
          (if y k = i then (1 : MvPolynomial E ℝ) else 0) *
            ∏ m ∈ univ.erase k, X (y m)) =
      ∑ k : ι, ∑ y : ι → E, ∑ j : E,
        C (ρ y * B j (y k)) * fvMonomial (Function.update y k j) := by
    calc
      _ = ∑ i : E, ∑ y : ι → E, C (ρ y) * ((∑ j : E, C (B j i) * X j) * ∑ k : ι,
            (if y k = i then (1 : MvPolynomial E ℝ) else 0) *
              ∏ m ∈ univ.erase k, X (y m)) := by
            refine sum_congr rfl fun i _ => ?_
            rw [mul_sum]
            refine sum_congr rfl fun y _ => by ring
      _ = ∑ y : ι → E, ∑ i : E, C (ρ y) * ((∑ j : E, C (B j i) * X j) * ∑ k : ι,
            (if y k = i then (1 : MvPolynomial E ℝ) else 0) *
              ∏ m ∈ univ.erase k, X (y m)) := sum_comm
      _ = ∑ y : ι → E, ∑ k : ι, ∑ j : E,
            C (ρ y * B j (y k)) * fvMonomial (Function.update y k j) :=
            sum_congr rfl fun y _ => h1 y
      _ = ∑ k : ι, ∑ y : ι → E, ∑ j : E,
            C (ρ y * B j (y k)) * fvMonomial (Function.update y k j) := sum_comm
  rw [hstep]
  refine sum_congr rfl fun k _ => ?_
  have hrhs : fvPair (dualMutCoord B k ρ) =
      ∑ y' : ι → E, ∑ v : E,
        C (B (y' k) v * ρ (Function.update y' k v)) * fvMonomial y' := by
    unfold fvPair dualMutCoord
    refine sum_congr rfl fun y' _ => by rw [map_sum, sum_mul]
  have hL := (Fintype.sum_prod_type' (fun (y : ι → E) (j : E) =>
    C (ρ y * B j (y k)) * fvMonomial (Function.update y k j))).symm
  have hR' := (Fintype.sum_prod_type' (fun (y' : ι → E) (v : E) =>
    C (B (y' k) v * ρ (Function.update y' k v)) * fvMonomial y')).symm
  rw [hrhs, hL, hR']
  let e : (ι → E) × E ≃ (ι → E) × E :=
    { toFun := fun p => (Function.update p.1 k p.2, p.1 k)
      invFun := fun p => (Function.update p.1 k p.2, p.1 k)
      left_inv := fun ⟨y, j⟩ => by simp
      right_inv := fun ⟨y, j⟩ => by simp }
  refine Fintype.sum_equiv e _ _ fun ⟨y, j⟩ => ?_
  dsimp only [e, Equiv.coe_fn_mk]
  simp only [Function.update_self, Function.update_idem, Function.update_eq_self]
  rw [mul_comm (ρ y) (B j (y k))]

/-- Exact genic selection drift intertwining on `MvPolynomial E ℝ`. -/
theorem fvSelDriftOp_fvPair {E ι : Type*} [Fintype E] [Fintype ι] [DecidableEq ι]
    (V : E → ℝ) (ρ : (ι → E) → ℝ) :
    fvSelDriftOp V (fvPair ρ) =
      (∑ k : ι, fvPair (fun y => V (y k) * ρ y)) -
        C (Fintype.card ι : ℝ) * fvPair (dualBranch V ρ) := by
  classical
  unfold fvSelDriftOp
  have hlin : ∀ i : E, pderiv i (fvPair ρ) =
      ∑ y : ι → E, C (ρ y) * pderiv i (fvMonomial y) := by
    intro i
    unfold fvPair
    rw [map_sum]
    refine sum_congr rfl fun y _ => pderiv_C_mul
  simp_rw [hlin, pderiv_fvMonomial]
  have h1 :
      (∑ i : E, X i * (C (V i) - ∑ j : E, C (V j) * X j) *
        ∑ y : ι → E, C (ρ y) * ∑ k : ι,
          (if y k = i then (1 : MvPolynomial E ℝ) else 0) *
            ∏ m ∈ univ.erase k, X (y m)) =
      ∑ k : ι, ∑ y : ι → E,
        C (ρ y) * (C (V (y k)) - ∑ j : E, C (V j) * X j) * fvMonomial y := by
    have hstep :
        (∑ i : E, X i * (C (V i) - ∑ j : E, C (V j) * X j) *
          ∑ y : ι → E, C (ρ y) * ∑ k : ι,
            (if y k = i then (1 : MvPolynomial E ℝ) else 0) *
              ∏ m ∈ univ.erase k, X (y m)) =
        ∑ y : ι → E, ∑ k : ι, ∑ i : E,
          C (ρ y) * (C (V i) - ∑ j : E, C (V j) * X j) *
            ((if y k = i then (1 : MvPolynomial E ℝ) else 0) *
              (X i * ∏ m ∈ univ.erase k, X (y m))) := by
      simp_rw [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => by ring
    rw [hstep, sum_comm]
    refine sum_congr rfl fun k _ => sum_congr rfl fun y _ => ?_
    rw [sum_eq_single (y k)]
    · have hfull : (X (y k) : MvPolynomial E ℝ) * ∏ m ∈ univ.erase k, X (y m) = fvMonomial y :=
        Finset.mul_prod_erase univ (fun m => (X (y m) : MvPolynomial E ℝ)) (mem_univ k)
      simp only [ite_true, one_mul, hfull]
    · intro i _ hi; simp [Ne.symm hi]
    · simp
  rw [h1]
  have hbranch :
      (∑ y : ι → E, C (ρ y) * (∑ j : E, C (V j) * X j) * fvMonomial y) =
      fvPair (dualBranch V ρ) := by
    let e : (Option ι → E) ≃ (ι → E) × E :=
      { toFun := fun f => (fun m => f (some m), f none)
        invFun := fun p o => match o with | none => p.2 | some m => p.1 m
        left_inv := fun f => by funext o; cases o <;> rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    unfold fvPair dualBranch
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun y _ => ?_
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    have hm : fvMonomial (e.symm (y, j)) = X j * fvMonomial y := by
      unfold fvMonomial
      rw [Fintype.prod_option]
      rfl
    change _ = C (ρ y * V j) * fvMonomial (e.symm (y, j))
    rw [hm, map_mul]
    ring
  have hsplit : ∀ k : ι,
      (∑ y : ι → E, C (ρ y) * (C (V (y k)) - ∑ j : E, C (V j) * X j) * fvMonomial y) =
      fvPair (fun y => V (y k) * ρ y) - fvPair (dualBranch V ρ) := by
    intro k
    rw [← hbranch]
    unfold fvPair
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun y _ => ?_
    simp only [map_mul]
    ring
  simp_rw [hsplit, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, map_natCast]

/-- Combined Kingman Fleming–Viot + mutation generator intertwining (finite `E`). -/
theorem fvKingmanMutOp_fvPair {E ι : Type*} [Fintype E] [Fintype ι] [DecidableEq ι]
    (c₀ : ℝ) (B : Matrix E E ℝ) (ρ : (ι → E) → ℝ) :
    fvKingmanOp c₀ (fvPair ρ) + fvMutDriftOp B (fvPair ρ) =
      (∑ k : ι, fvPair (dualMutCoord B k ρ)) +
        C (c₀ / 2) * ∑ k : ι, ∑ hl : {l : ι // l ≠ k},
          (fvPair (dualMerge k hl.val hl.property ρ) - fvPair ρ) := by
  rw [fvKingmanOp_fvPair_ordered, fvMutDriftOp_fvPair, add_comm]

/-- Combined Kingman Fleming–Viot + genic selection generator intertwining
(finite `E`). -/
theorem fvKingmanSelOp_fvPair {E ι : Type*} [Fintype E] [Fintype ι] [DecidableEq ι]
    (c₀ : ℝ) (V : E → ℝ) (ρ : (ι → E) → ℝ) :
    fvKingmanOp c₀ (fvPair ρ) + fvSelDriftOp V (fvPair ρ) =
      (∑ k : ι, fvPair (fun y => V (y k) * ρ y)) -
        C (Fintype.card ι : ℝ) * fvPair (dualBranch V ρ) +
        C (c₀ / 2) * ∑ k : ι, ∑ hl : {l : ι // l ≠ k},
          (fvPair (dualMerge k hl.val hl.property ρ) - fvPair ρ) := by
  rw [fvKingmanOp_fvPair_ordered, fvSelDriftOp_fvPair, add_comm]

end Rhone.Coalescent.FVGeneratorDuality

end
