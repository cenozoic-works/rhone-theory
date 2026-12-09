/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Diffusion.WeakSelectionGenerator
public import Rhone.Coalescent.LambdaPartitionChain
public import Rhone.Coalescent.Xi.BlockCountTreeMoments
public import Rhone.Coalescent.Xi.MoranBridge
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# Spatial generator duality for interacting Wright–Fisher, Λ-FV, and Ξ-FV systems

Structured duality for Λ- and Ξ-Fleming–Viot processes:
1. Kingman-parameter interacting WF diffusion: exact polynomial generator
   intertwining between
     `L f = ∑_i ((c0 / 2) x_i (1 - x_i) ∂_i^2 f + ∑_j q_{ij} (x_j - x_i) ∂_i f)`
   and the spatial Kingman coalescent (pair in deme `i` coalesces at rate `c0`, lineage in deme
   `i` migrates to deme `j` at rate `q_{ij}`), specialized to `c0 = 1` from `Λ = Measure.dirac 0`
   and `Ξ = Measure.dirac kingmanMass`.
2. Generalization: exact generator intertwining for within-deme Λ-FV (arbitrary
   finite `Λ` on `[0, 1]`) plus migration, and within-deme Ξ-FV (Kingman `c0` + finite Ξ-atoms)
   plus migration.
3. Formal refutation of using the transposed migration matrix `qᵀ` in the dual for asymmetric `q`.

General cross-deme spatial Λ/Ξ-FV models are not considered.

Source: berestycki2009, sec. 5.1.4, eq. (143), pp. 144–145. -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent

open Finset MvPolynomial MeasureTheory Rhone.Diffusion
open Rhone.Coalescent.ExchangeablePartition Rhone.Coalescent.MohleSagitov.XiExpansion

section SpatialDuality

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Product monomial `∏_l X_l^{n_l}` in `MvPolynomial ι ℝ`. -/
def siteMonomial (n : ι → ℕ) : MvPolynomial ι ℝ :=
  ∏ l : ι, X l ^ n l

/-- Real product monomial `∏_l x_l^{n_l}`. -/
def siteProd (n : ι → ℕ) (x : ι → ℝ) : ℝ :=
  ∏ l : ι, x l ^ n l

omit [DecidableEq ι] in
theorem eval_siteMonomial (n : ι → ℕ) (x : ι → ℝ) :
    eval x (siteMonomial n) = siteProd n x := by
  simp [siteMonomial, siteProd]

theorem siteProd_update (n : ι → ℕ) (x : ι → ℝ) (i : ι) (v : ℕ) :
    siteProd (Function.update n i v) x = x i ^ v * ∏ l ∈ univ.erase i, x l ^ n l := by
  unfold siteProd
  rw [← mul_prod_erase univ (fun l => x l ^ Function.update n i v l) (mem_univ i),
    Function.update_self]
  congr 1
  refine prod_congr rfl fun l hl => ?_
  rw [Function.update_of_ne (ne_of_mem_erase hl)]

theorem siteProd_eq (n : ι → ℕ) (x : ι → ℝ) (i : ι) :
    siteProd n x = x i ^ n i * ∏ l ∈ univ.erase i, x l ^ n l := by
  have h := siteProd_update n x i (n i)
  rwa [Function.update_eq_self] at h

private theorem pderiv_siteMonomial (n : ι → ℕ) (i : ι) :
    pderiv i (siteMonomial n) =
      C (n i : ℝ) * X i ^ (n i - 1) * ∏ l ∈ univ.erase i, X l ^ n l := by
  unfold siteMonomial
  rw [derivation_prod, Finset.sum_eq_single i]
  · rw [Derivation.leibniz_pow, pderiv_X_self, smul_eq_mul, nsmul_eq_mul, mul_one]
    simp only [map_natCast]
  · intro l _ hli
    rw [Derivation.leibniz_pow, pderiv_X, Pi.single_eq_of_ne hli,
      smul_eq_mul, mul_zero, smul_zero, zero_mul]
  · intro h; exact absurd (mem_univ i) h

private theorem pderiv_pderiv_siteMonomial (n : ι → ℕ) (i : ι) :
    pderiv i (pderiv i (siteMonomial n)) =
      C ((n i : ℝ) * ((n i - 1 : ℕ) : ℝ)) * X i ^ (n i - 1 - 1) *
        ∏ l ∈ univ.erase i, X l ^ n l := by
  rw [pderiv_siteMonomial, mul_assoc, pderiv_C_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have hprod : pderiv i (∏ l ∈ univ.erase i, (X l : MvPolynomial ι ℝ) ^ n l) = 0 := by
    rw [derivation_prod]
    refine sum_eq_zero fun l hl => ?_
    have hli : l ≠ i := ne_of_mem_erase hl
    rw [Derivation.leibniz_pow, pderiv_X, Pi.single_eq_of_ne hli,
      smul_eq_mul, mul_zero, smul_zero, zero_mul]
  rw [hprod, mul_zero, zero_add, Derivation.leibniz_pow, pderiv_X_self, smul_eq_mul,
    nsmul_eq_mul, mul_one, map_mul]
  simp only [map_natCast]
  ring

/-- Forward migration drift operator `∑_i ∑_j q_{ij} (X_j - X_i) ∂_i f`. -/
def migrationDriftGen (q : ι → ι → ℝ) (f : MvPolynomial ι ℝ) : MvPolynomial ι ℝ :=
  ∑ i : ι, ∑ j : ι, C (q i j) * (X j - X i) * pderiv i f

/-- Forward interacting Kingman diffusion generator.
Source: berestycki2009, sec. 5.1.4, eq. (143), pp. 144–145. -/
def interactingKingmanGen (c0 : ℝ) (q : ι → ι → ℝ) (f : MvPolynomial ι ℝ) : MvPolynomial ι ℝ :=
  (∑ i : ι, C (c0 / 2) * X i * (1 - X i) * pderiv i (pderiv i f)) + migrationDriftGen q f

/-- Dual migration generator: a lineage in deme `i` jumps to deme `j ≠ i` at rate `q i j`. -/
def migrationDual (q : ι → ι → ℝ) (u : (ι → ℕ) → ℝ) (n : ι → ℕ) : ℝ :=
  ∑ i : ι, ∑ j : ι, if j = i then 0 else
    (n i : ℝ) * q i j * (u (Function.update (Function.update n i (n i - 1)) j (n j + 1)) - u n)

/-- Dual spatial Kingman generator.
Source: berestycki2009, sec. 5.1.4, eq. (143), pp. 144–145. -/
def spatialKingmanDual (c0 : ℝ) (q : ι → ι → ℝ) (u : (ι → ℕ) → ℝ) (n : ι → ℕ) : ℝ :=
  (∑ i : ι, c0 * ((n i).choose 2 : ℝ) * (u (Function.update n i (n i - 1)) - u n)) +
    migrationDual q u n

theorem eval_migrationDriftGen_siteMonomial (q : ι → ι → ℝ) (n : ι → ℕ) (x : ι → ℝ) :
    eval x (migrationDriftGen q (siteMonomial n)) =
      migrationDual q (fun m => siteProd m x) n := by
  unfold migrationDriftGen migrationDual
  simp only [map_sum, map_mul, eval_C, map_sub, eval_X, pderiv_siteMonomial, map_pow, map_prod]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases hji : j = i
  · subst hji
    simp
  · simp only [hji, ite_false]
    rcases hn : n i with _ | m
    · simp
    · simp only [Nat.add_sub_cancel]
      have h1 : x i * (x i ^ m * ∏ l ∈ univ.erase i, x l ^ n l) = siteProd n x := by
        rw [siteProd_eq n x i, hn, pow_succ]
        ring
      have h2 : x j * (x i ^ m * ∏ l ∈ univ.erase i, x l ^ n l) =
          siteProd (Function.update (Function.update n i m) j (n j + 1)) x := by
        rw [siteProd_update]
        have hj : j ∈ univ.erase i := mem_erase.mpr ⟨hji, mem_univ j⟩
        have hprod : ∏ l ∈ univ.erase j, x l ^ Function.update n i m l =
            x i ^ m * ∏ l ∈ (univ.erase i).erase j, x l ^ n l := by
          have hi : i ∈ univ.erase j := mem_erase.mpr ⟨Ne.symm hji, mem_univ i⟩
          rw [← mul_prod_erase (univ.erase j) (fun l => x l ^ Function.update n i m l) hi,
            Function.update_self, Finset.erase_right_comm]
          congr 1
          refine prod_congr rfl fun l hl => ?_
          rw [Function.update_of_ne (ne_of_mem_erase (mem_of_mem_erase hl))]
        rw [hprod, ← mul_prod_erase (univ.erase i) (fun l => x l ^ n l) hj, pow_succ]
        ring
      rw [← h1, ← h2]
      ring

private theorem kingman_coord_term (c0 : ℝ) (n : ι → ℕ) (x : ι → ℝ) (i : ι) :
    eval x (C (c0 / 2) * X i * (1 - X i) * pderiv i (pderiv i (siteMonomial n))) =
      c0 * ((n i).choose 2 : ℝ) * (siteProd (Function.update n i (n i - 1)) x - siteProd n x) := by
  simp only [pderiv_pderiv_siteMonomial, map_mul, map_sub, map_one, map_pow, map_prod, eval_C,
    eval_X]
  rw [siteProd_update, siteProd_eq n x i]
  rcases hn : n i with _ | _ | k
  · simp [Nat.choose]
  · simp [Nat.choose]
  · simp only [Nat.add_sub_cancel]
    have hch : (((k + 2).choose 2 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) / 2 := by
      rw [Nat.cast_choose_two]
      push_cast
      ring
    rw [hch]
    simp only [pow_succ]
    push_cast
    ring

/-- Exact generator intertwining for interacting WF diffusions and the spatial Kingman coalescent.
Source: berestycki2009, sec. 5.1.4, eq. (143), pp. 144–145. -/
theorem interactingKingman_spatial_duality (c0 : ℝ) (q : ι → ι → ℝ) (n : ι → ℕ) (x : ι → ℝ) :
    eval x (interactingKingmanGen c0 q (siteMonomial n)) =
      spatialKingmanDual c0 q (fun m => siteProd m x) n := by
  unfold interactingKingmanGen spatialKingmanDual
  rw [map_add, map_sum, eval_migrationDriftGen_siteMonomial]
  congr 1
  exact sum_congr rfl fun i _ => kingman_coord_term c0 n x i

/-- Structured Λ-Fleming–Viot duality at the Kingman parameter `Λ = δ_0`.
Source: berestycki2009, sec. 5.1.4, eq. (143), pp. 144–145. -/
theorem lambda_structure_kingman_duality (q : ι → ι → ℝ) (n : ι → ℕ) (x : ι → ℝ) :
    lambdaRate (Measure.dirac 0) 2 2 = 1 ∧
      eval x (interactingKingmanGen (lambdaRate (Measure.dirac 0) 2 2) q (siteMonomial n)) =
        spatialKingmanDual (lambdaRate (Measure.dirac 0) 2 2) q (fun m => siteProd m x) n :=
  ⟨lambdaRate_dirac_zero_two 2, interactingKingman_spatial_duality _ q n x⟩

/-- Structured Ξ-Fleming–Viot duality at the Kingman parameter `Ξ = δ_{kingmanMass}`.
Source: berestycki2009, sec. 5.1.4, eq. (143), pp. 144–145. -/
theorem xi_structure_kingman_duality (q : ι → ι → ℝ) (n : ι → ℕ) (x : ι → ℝ) :
    (xiBlockChain (Measure.dirac kingmanMass) 2).rate (Fin.last 2) = 1 ∧
      eval x (interactingKingmanGen
          ((xiBlockChain (Measure.dirac kingmanMass) 2).rate (Fin.last 2)) q (siteMonomial n)) =
        spatialKingmanDual ((xiBlockChain (Measure.dirac kingmanMass) 2).rate (Fin.last 2))
          q (fun m => siteProd m x) n :=
  ⟨by rw [xiBlockChain_pair_rate (Fin.last 2) rfl]; simp,
    interactingKingman_spatial_duality _ q n x⟩

/-! ## Section 2: Within-deme Λ-FV and Ξ-FV + migration -/

def structLambdaEvent (x : ℝ) (k : ℕ) (y : ℝ) : ℝ :=
  ∑ r ∈ Icc 2 k, (k.choose r : ℝ) * (y ^ (r - 2) * (1 - y) ^ (k - r)) *
    (x ^ (k - r + 1) - x ^ k)

/-- Forward within-deme Λ-FV + migration generator action on `siteProd n`. -/
def interactingLambdaAction (Λ : Measure ℝ) (q : ι → ι → ℝ) (n : ι → ℕ) (x : ι → ℝ) : ℝ :=
  (∑ i : ι, (∫ y in Set.Icc (0 : ℝ) 1, structLambdaEvent (x i) (n i) y ∂Λ) *
      ∏ l ∈ univ.erase i, x l ^ n l) +
    eval x (migrationDriftGen q (siteMonomial n))

/-- Dual within-deme Λ-coalescent + migration generator on `u : (ι → ℕ) → ℝ`. -/
def spatialLambdaDual (Λ : Measure ℝ) (q : ι → ι → ℝ) (u : (ι → ℕ) → ℝ) (n : ι → ℕ) : ℝ :=
  (∑ i : ι, ∑ r ∈ Icc 2 (n i), (n i |>.choose r : ℝ) * lambdaRate Λ (n i) r *
      (u (Function.update n i (n i - r + 1)) - u n)) +
    migrationDual q u n

/-- Within-deme Λ-FV (arbitrary
finite `Λ` on `[0, 1]`) plus migration intertwines with within-deme Λ mergers plus migration. -/
theorem lambda_structure_withinDeme_duality {Λ : Measure ℝ} (hΛ : Λ (Set.Icc 0 1) ≠ ⊤)
    (q : ι → ι → ℝ) (n : ι → ℕ) (x : ι → ℝ) :
    interactingLambdaAction Λ q n x = spatialLambdaDual Λ q (fun m => siteProd m x) n := by
  unfold interactingLambdaAction spatialLambdaDual
  rw [eval_migrationDriftGen_siteMonomial]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  unfold structLambdaEvent
  rw [integral_finsetSum _ (fun r _ =>
    ((integrableOn_lambdaIntegrand hΛ (r - 2) (n i - r)).const_mul
      ((n i).choose r : ℝ)).mul_const (x i ^ (n i - r + 1) - x i ^ n i)), sum_mul]
  refine sum_congr rfl fun r _ => ?_
  rw [integral_mul_const, integral_const_mul, lambdaRate]
  dsimp only
  rw [siteProd_update, siteProd_eq n x i]
  ring

def structBern (x : ℝ) (b : Bool) : ℝ := if b then x else 1 - x

/-- Forward single-deme Ξ-atom jump on coordinate `i` applied to `f : (ι → ℝ) → ℝ`. -/
def demeXiAtomJump (i : ι) (w : ℝ) {m : ℕ} (ζ : Fin m → ℝ) (f : (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ :=
  w * (∑ ξ : Fin m → Bool, (∏ r : Fin m, structBern (x i) (ξ r)) *
      f (Function.update x i ((1 - ∑ r : Fin m, ζ r) * x i +
        ∑ r : Fin m, if ξ r then ζ r else 0)) - f x)

/-- Lineage-assignment weight for a single-deme Ξ-atom. -/
def structXiWeight {m k : ℕ} (ζ : Fin m → ℝ) (lab : Fin k → Option (Fin m)) : ℝ :=
  ∏ a : Fin k, match lab a with
    | none => 1 - ∑ r : Fin m, ζ r
    | some r => ζ r

/-- Resulting block count for a single-deme Ξ-atom assignment. -/
def structXiBlocks {m k : ℕ} (lab : Fin k → Option (Fin m)) : ℕ :=
  (univ.filter (fun a : Fin k => lab a = none)).card +
    (univ.filter (fun r : Fin m => ∃ a : Fin k, lab a = some r)).card

private theorem sum_structXiWeight {m k : ℕ} (ζ : Fin m → ℝ) :
    ∑ lab : Fin k → Option (Fin m), structXiWeight ζ lab = 1 := by
  let wt : Option (Fin m) → ℝ := fun o =>
    match o with
    | none => 1 - ∑ r : Fin m, ζ r
    | some r => ζ r
  change ∑ lab : Fin k → Option (Fin m), ∏ a : Fin k, wt (lab a) = 1
  rw [← Fintype.prod_sum (fun (_ : Fin k) => wt)]
  refine prod_eq_one fun _ _ => ?_
  rw [Fintype.sum_option]
  dsimp [wt]
  ring

private theorem demeXiAtomJump_siteProd (i : ι) (w : ℝ) {m : ℕ} (ζ : Fin m → ℝ)
    (n : ι → ℕ) (x : ι → ℝ) :
    demeXiAtomJump i w ζ (siteProd n) x =
      ∑ lab : Fin (n i) → Option (Fin m), w * structXiWeight ζ lab *
        (siteProd (Function.update n i (structXiBlocks lab)) x - siteProd n x) := by
  classical
  let s : ℝ := ∑ r : Fin m, ζ r
  let Crest : ℝ := ∏ l ∈ univ.erase i, x l ^ n l
  have hupd : ∀ t : ℝ, siteProd n (Function.update x i t) = t ^ n i * Crest := fun t => by
    rw [siteProd_eq n _ i, Function.update_self]
    congr 1
    refine prod_congr rfl fun l hl => ?_
    rw [Function.update_of_ne (ne_of_mem_erase hl)]
  have h1d :
      w * (∑ ξ : Fin m → Bool, (∏ r : Fin m, structBern (x i) (ξ r)) *
          ((1 - s) * x i + ∑ r : Fin m, if ξ r then ζ r else 0) ^ n i - x i ^ n i) =
      ∑ lab : Fin (n i) → Option (Fin m), w * structXiWeight ζ lab *
        (x i ^ structXiBlocks lab - x i ^ n i) := by
    let term (ξ : Fin m → Bool) (o : Option (Fin m)) : ℝ :=
      match o with
      | none => (1 - s) * x i
      | some r => if ξ r then ζ r else 0
    have hpow : ∀ ξ : Fin m → Bool,
        ((1 - s) * x i + ∑ r : Fin m, if ξ r then ζ r else 0) ^ n i =
          ∑ lab : Fin (n i) → Option (Fin m), ∏ a : Fin (n i), term ξ (lab a) := by
      intro ξ
      have hsum : ((1 - s) * x i + ∑ r : Fin m, if ξ r then ζ r else 0) =
          ∑ o : Option (Fin m), term ξ o := by
        rw [Fintype.sum_option]
      rw [hsum]
      conv_lhs => rw [show n i = (univ : Finset (Fin (n i))).card by simp, ← Finset.prod_const]
      exact Fintype.prod_sum (fun (_ : Fin (n i)) => term ξ)
    have hswap :
        (∑ ξ : Fin m → Bool, (∏ r : Fin m, structBern (x i) (ξ r)) *
          ((1 - s) * x i + ∑ r : Fin m, if ξ r then ζ r else 0) ^ n i) =
        ∑ lab : Fin (n i) → Option (Fin m), structXiWeight ζ lab * x i ^ structXiBlocks lab := by
      simp_rw [hpow, mul_sum]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun lab _ => ?_
      let S := univ.filter (fun a : Fin (n i) => lab a = none)
      let H := univ.filter (fun r : Fin m => ∃ a : Fin (n i), lab a = some r)
      have hfac : ∀ ξ : Fin m → Bool,
          (∏ a : Fin (n i), term ξ (lab a)) =
            structXiWeight ζ lab * x i ^ S.card *
              ∏ r : Fin m, if r ∈ H then (if ξ r then (1 : ℝ) else 0) else 1 := by
        intro ξ
        have ha1 : (∏ a : Fin (n i), term ξ (lab a)) =
            (∏ a : Fin (n i), match lab a with | none => 1 - s | some r => ζ r) *
            (∏ a : Fin (n i), match lab a with
              | none => x i | some r => if ξ r then (1 : ℝ) else 0) := by
          rw [← prod_mul_distrib]
          refine prod_congr rfl fun a _ => ?_
          cases lab a with
          | none => rfl
          | some r => simp only [term]; split_ifs <;> ring
        rw [ha1]
        have ha2 : (∏ a : Fin (n i), match lab a with
              | none => x i | some r => if ξ r then (1 : ℝ) else 0) =
            x i ^ S.card * (∏ r : Fin m, if r ∈ H then (if ξ r then (1 : ℝ) else 0) else 1) := by
          have hsp : (∏ a : Fin (n i), match lab a with
                | none => x i | some r => if ξ r then (1 : ℝ) else 0) =
              (∏ _a ∈ S, x i) *
              (∏ a ∈ univ.filter (fun a : Fin (n i) => ¬lab a = none),
                match lab a with | none => x i | some r => if ξ r then (1 : ℝ) else 0) := by
            rw [← Finset.prod_filter_mul_prod_filter_not (s := univ)
              (p := fun a : Fin (n i) => lab a = none)]
            congr 1
            refine prod_congr rfl fun a ha => ?_
            rw [(mem_filter.mp ha).2]
          rw [hsp, prod_const]
          congr 1
          by_cases hall : ∀ r ∈ H, ξ r = true
          · have hL : (∏ a ∈ univ.filter (fun a : Fin (n i) => ¬lab a = none),
                match lab a with | none => x i | some r => if ξ r then (1 : ℝ) else 0) = 1 := by
              refine prod_eq_one fun a ha => ?_
              cases hla : lab a with
              | none => exact absurd hla (mem_filter.mp ha).2
              | some r => simp [hall r (mem_filter.mpr ⟨mem_univ r, ⟨a, hla⟩⟩)]
            have hR : (∏ r : Fin m, if r ∈ H then (if ξ r then (1 : ℝ) else 0) else 1) = 1 := by
              refine prod_eq_one fun r _ => ?_
              by_cases hr : r ∈ H
              · simp [hr, hall r hr]
              · simp [hr]
            rw [hL, hR]
          · push Not at hall
            obtain ⟨r₀, hr₀H, hξ₀⟩ := hall
            obtain ⟨a₀, ha₀⟩ := (mem_filter.mp hr₀H).2
            have hξf : ξ r₀ = false := Bool.eq_false_iff.mpr hξ₀
            have hL : (∏ a ∈ univ.filter (fun a : Fin (n i) => ¬lab a = none),
                match lab a with | none => x i | some r => if ξ r then (1 : ℝ) else 0) = 0 := by
              refine prod_eq_zero (mem_filter.mpr ⟨mem_univ a₀, by simp [ha₀]⟩) ?_
              simp [ha₀, hξf]
            have hR : (∏ r : Fin m, if r ∈ H then (if ξ r then (1 : ℝ) else 0) else 1) = 0 := by
              refine prod_eq_zero (mem_univ r₀) ?_
              simp [hr₀H, hξf]
            rw [hL, hR]
        rw [ha2]
        unfold structXiWeight
        ring
      simp_rw [hfac]
      have hpull : (∑ ξ : Fin m → Bool, (∏ r : Fin m, structBern (x i) (ξ r)) *
          (structXiWeight ζ lab * x i ^ S.card *
            ∏ r : Fin m, if r ∈ H then (if ξ r then (1 : ℝ) else 0) else 1)) =
          structXiWeight ζ lab * x i ^ S.card *
            ∑ ξ : Fin m → Bool, ∏ r : Fin m,
              structBern (x i) (ξ r) * (if r ∈ H then (if ξ r then (1 : ℝ) else 0) else 1) := by
        rw [mul_sum]
        refine sum_congr rfl fun ξ _ => ?_
        rw [prod_mul_distrib]
        ring
      let g (r : Fin m) (b : Bool) : ℝ :=
        structBern (x i) b * (if r ∈ H then (if b then (1 : ℝ) else 0) else 1)
      rw [hpull]
      change structXiWeight ζ lab * x i ^ S.card *
        (∑ ξ : Fin m → Bool, ∏ r : Fin m, g r (ξ r)) = _
      rw [← Fintype.prod_sum g]
      have hH : (∏ r : Fin m, ∑ b : Bool, g r b) = x i ^ H.card := by
        have hterm : ∀ r : Fin m, (∑ b : Bool, g r b) = if r ∈ H then x i else 1 := by
          intro r
          rw [Fintype.sum_bool]
          by_cases hr : r ∈ H
          · simp [g, hr, structBern]
          · simp only [g, hr, ite_false, mul_one, structBern, ite_true, Bool.false_eq_true]
            ring
        simp_rw [hterm, prod_ite, prod_const_one, prod_const, mul_one,
          Finset.filter_mem_eq_inter, univ_inter]
      rw [hH, structXiBlocks, pow_add]
      ring
    rw [hswap]
    have h1 : x i ^ n i =
        (∑ lab : Fin (n i) → Option (Fin m), structXiWeight ζ lab) * x i ^ n i := by
      rw [sum_structXiWeight, one_mul]
    conv_lhs => rw [h1, sum_mul, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun lab _ => by ring
  unfold demeXiAtomJump
  simp_rw [hupd]
  have hbase : siteProd n x = x i ^ n i * Crest := siteProd_eq n x i
  have hlhs :
      w * (∑ ξ : Fin m → Bool, (∏ r : Fin m, structBern (x i) (ξ r)) *
          (((1 - s) * x i + ∑ r : Fin m, if ξ r then ζ r else 0) ^ n i * Crest) -
        siteProd n x) =
      (w * (∑ ξ : Fin m → Bool, (∏ r : Fin m, structBern (x i) (ξ r)) *
          ((1 - s) * x i + ∑ r : Fin m, if ξ r then ζ r else 0) ^ n i - x i ^ n i)) * Crest := by
    have hsumC :
        (∑ ξ : Fin m → Bool, (∏ r : Fin m, structBern (x i) (ξ r)) *
          (((1 - s) * x i + ∑ r : Fin m, if ξ r then ζ r else 0) ^ n i * Crest)) =
        (∑ ξ : Fin m → Bool, (∏ r : Fin m, structBern (x i) (ξ r)) *
          ((1 - s) * x i + ∑ r : Fin m, if ξ r then ζ r else 0) ^ n i) * Crest := by
      rw [sum_mul]
      refine sum_congr rfl fun ξ _ => by ring
    rw [hsumC, hbase]
    ring
  rw [hlhs, h1d, sum_mul]
  refine sum_congr rfl fun lab _ => ?_
  rw [siteProd_update, siteProd_eq n x i]
  change w * structXiWeight ζ lab * (x i ^ structXiBlocks lab - x i ^ n i) * Crest =
    w * structXiWeight ζ lab * (x i ^ structXiBlocks lab * Crest - x i ^ n i * Crest)
  ring

/-- Within-deme Ξ-FV (Kingman `c0`
plus finite Ξ-atoms per deme) plus migration intertwines with within-deme Kingman + Ξ paintbox
mergers plus migration. -/
theorem xi_structure_withinDeme_duality {α : Type*} [Fintype α] {m : α → ℕ}
    (c0 : ℝ) (w : α → ℝ) (ζ : ∀ a : α, Fin (m a) → ℝ)
    (q : ι → ι → ℝ) (n : ι → ℕ) (x : ι → ℝ) :
    eval x (interactingKingmanGen c0 q (siteMonomial n)) +
      (∑ i : ι, ∑ a : α, demeXiAtomJump i (w a) (ζ a) (siteProd n) x) =
    spatialKingmanDual c0 q (fun k => siteProd k x) n +
      ∑ i : ι, ∑ a : α, ∑ lab : Fin (n i) → Option (Fin (m a)),
        w a * structXiWeight (ζ a) lab *
          (siteProd (Function.update n i (structXiBlocks lab)) x - siteProd n x) := by
  rw [interactingKingman_spatial_duality]
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun a _ => ?_
  exact demeXiAtomJump_siteProd i (w a) (ζ a) n x

end SpatialDuality

/-- Formal refutation of using `qᵀ` instead of `q` in the spatial dual: fails for asymmetric `q`
on two demes at `n = (1, 0)`. -/
theorem interactingWF_transposed_q_fails :
    ∃ (q : Fin 2 → Fin 2 → ℝ) (n : Fin 2 → ℕ) (x : Fin 2 → ℝ),
      eval x (interactingKingmanGen 1 q (siteMonomial n)) ≠
        spatialKingmanDual 1 (fun i j => q j i) (fun m => siteProd m x) n := by
  let q : Fin 2 → Fin 2 → ℝ := fun i j =>
    if i = 0 ∧ j = 1 then (1 : ℝ) / 2 else if i = 1 ∧ j = 0 then (2 : ℝ) / 3 else 0
  let n : Fin 2 → ℕ := fun i => if i = 0 then 1 else 0
  let x : Fin 2 → ℝ := fun i => if i = 0 then 0 else 1
  refine ⟨q, n, x, ?_⟩
  rw [interactingKingman_spatial_duality]
  have hL : spatialKingmanDual 1 q (fun m => siteProd m x) n = 1 / 2 := by
    unfold spatialKingmanDual migrationDual siteProd
    norm_num [q, n, x, Fin.sum_univ_two, Fin.prod_univ_two, Nat.choose]
  have hR : spatialKingmanDual 1 (fun i j => q j i) (fun m => siteProd m x) n = 2 / 3 := by
    unfold spatialKingmanDual migrationDual siteProd
    norm_num [q, n, x, Fin.sum_univ_two, Fin.prod_univ_two, Nat.choose]
  rw [hL, hR]
  norm_num

end Rhone.Coalescent

end
