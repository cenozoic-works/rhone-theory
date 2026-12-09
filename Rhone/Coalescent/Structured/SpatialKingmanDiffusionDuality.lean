/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.Structured.StructuredMoranDiffusionProblem
public import Rhone.Probability.StructuredFlemingViotCylinder
public import Rhone.MarkovChain.Structured.StructuredFlemingViotHorizon
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# Interacting Wright–Fisher diffusion and spatial Kingman coalescent duality

Structured duality between interacting Wright–Fisher diffusions and the spatial Kingman
coalescent:
- exact product-monomial generator duality on any finite site set `ι` with migration matrix `q`;
- a witness showing that transposed migration `qᵀ` fails;
- exact bridge to `StructuredFlemingViotCylinder.generator` and full continuous-path-law
  existence, uniqueness, and spatial Kingman moment duality via
  `StructuredMoranDiffusionProblem`.

Source: berestycki2009, sec. 5.1.4, eq. (143), pp. 144–145. -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent

open Finset MeasureTheory Rhone.MarkovChain
open scoped NNReal

section GeneratorDuality

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Product monomial `∏_l x_l^{n_l}` over a finite site set `ι`.
Source: berestycki2009, sec. 5.1.4, eq. (143), pp. 144–145. -/
def prodMonomial (n : ι → ℕ) (x : ι → ℝ) : ℝ := ∏ l, x l ^ n l

/-- Coordinate partial derivative `∂_i f(x)` along site `i`.
Source: berestycki2009, sec. 5.1.4, eq. (143), pp. 144–145. -/
def coordDeriv (f : (ι → ℝ) → ℝ) (i : ι) (x : ι → ℝ) : ℝ :=
  deriv (fun t => f (Function.update x i t)) (x i)

/-- Interacting Wright–Fisher diffusion generator: local drift `(1/2) x_i (1 - x_i) ∂_i^2`
plus migration inflow `∑_j q_{ij} (x_j - x_i) ∂_i`.
Source: berestycki2009, sec. 5.1.4, eq. (143), pp. 144–145. -/
def interactingWFGen (q : ι → ι → ℝ) (f : (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ i, (1 / 2 * x i * (1 - x i) * coordDeriv (coordDeriv f i) i x +
    ∑ j, q i j * (x j - x i) * coordDeriv f i x)

/-- Spatial Kingman coalescent generator: within-deme pair coalescence at rate `1` and
lineage migration from site `i` to site `j` at rate `q_{ij}`.
Source: berestycki2009, sec. 5.1.4, eq. (143), pp. 144–145. -/
def spatialKingmanGen (q : ι → ι → ℝ) (u : (ι → ℕ) → ℝ) (n : ι → ℕ) : ℝ :=
  ∑ i, (((n i).choose 2 : ℕ) : ℝ) * (u (Function.update n i (n i - 1)) - u n) +
    ∑ i, ∑ j, if j = i then 0 else
      (n i : ℝ) * q i j *
        (u (Function.update (Function.update n i (n i - 1)) j (n j + 1)) - u n)

theorem prodMonomial_update (n : ι → ℕ) (x : ι → ℝ) (j : ι) (v : ℕ) :
    prodMonomial (Function.update n j v) x = x j ^ v * ∏ l ∈ univ.erase j, x l ^ n l := by
  unfold prodMonomial
  rw [← Finset.mul_prod_erase univ _ (mem_univ j), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun l hl => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]

theorem prodMonomial_eq (n : ι → ℕ) (x : ι → ℝ) (j : ι) :
    prodMonomial n x = x j ^ n j * ∏ l ∈ univ.erase j, x l ^ n l := by
  have := prodMonomial_update n x j (n j)
  rwa [Function.update_eq_self] at this

theorem prodMonomial_update_succ (n : ι → ℕ) (x : ι → ℝ) (j : ι) :
    prodMonomial (Function.update n j (n j + 1)) x = x j * prodMonomial n x := by
  rw [prodMonomial_update, prodMonomial_eq n x j, pow_succ]
  ring

theorem prodMonomial_coordUpdate (n : ι → ℕ) (x : ι → ℝ) (i : ι) (t : ℝ) :
    prodMonomial n (Function.update x i t) = t ^ n i * ∏ l ∈ univ.erase i, x l ^ n l := by
  rw [prodMonomial_eq n _ i, Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun l hl => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]

private theorem deriv_pow_real (k : ℕ) (a : ℝ) :
    deriv (fun t : ℝ => t ^ k) a = k * a ^ (k - 1) := by
  simp

theorem coordDeriv_prodMonomial (n : ι → ℕ) (i : ι) (y : ι → ℝ) :
    coordDeriv (prodMonomial n) i y =
      (n i : ℝ) * y i ^ (n i - 1) * ∏ l ∈ univ.erase i, y l ^ n l := by
  unfold coordDeriv
  simp only [prodMonomial_coordUpdate]
  rw [deriv_mul_const_field, deriv_pow_real]

theorem coordDeriv_coordDeriv_prodMonomial (n : ι → ℕ) (i : ι) (x : ι → ℝ) :
    coordDeriv (coordDeriv (prodMonomial n) i) i x =
      (n i : ℝ) * (((n i - 1 : ℕ) : ℝ) * x i ^ (n i - 1 - 1)) *
        ∏ l ∈ univ.erase i, x l ^ n l := by
  unfold coordDeriv
  have h : ∀ t : ℝ, coordDeriv (prodMonomial n) i (Function.update x i t) =
      (n i : ℝ) * t ^ (n i - 1) * ∏ l ∈ univ.erase i, x l ^ n l := by
    intro t
    rw [coordDeriv_prodMonomial, Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun l hl => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  simp only [coordDeriv] at h
  simp only [h]
  rw [deriv_mul_const_field, deriv_const_mul_field, deriv_pow_real]

private theorem kernel_second (a : ℕ) (x : ℝ) :
    x * (1 - x) * ((a : ℝ) * (((a - 1 : ℕ) : ℝ) * x ^ (a - 1 - 1))) =
      (a : ℝ) * ((a : ℝ) - 1) * (x ^ (a - 1) - x ^ a) := by
  rcases a with _ | _ | k
  · simp
  · simp
  · simp only [Nat.add_sub_cancel]
    push_cast
    ring

private theorem kernel_first (a : ℕ) (x y c : ℝ) :
    (y - x) * ((a : ℝ) * x ^ (a - 1) * c) = (a : ℝ) * (x ^ (a - 1) * y * c - x ^ a * c) := by
  rcases a with _ | k
  · simp
  · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
    ring

/-- Product-monomial generator duality between the interacting Wright–Fisher diffusion and
the spatial Kingman coalescent on any finite site set `ι`.
Source: berestycki2009, sec. 5.1.4, eq. (143), pp. 144–145. -/
theorem interactingWFGen_prodMonomial (q : ι → ι → ℝ) (n : ι → ℕ) (x : ι → ℝ) :
    interactingWFGen q (prodMonomial n) x =
      spatialKingmanGen q (fun m => prodMonomial m x) n := by
  unfold interactingWFGen spatialKingmanGen
  rw [Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    beta_reduce
    rw [coordDeriv_coordDeriv_prodMonomial, prodMonomial_update, prodMonomial_eq n x i,
      Nat.cast_choose_two]
    have h := kernel_second (n i) (x i)
    set c := ∏ l ∈ univ.erase i, x l ^ n l
    calc 1 / 2 * x i * (1 - x i) * ((n i : ℝ) * (((n i - 1 : ℕ) : ℝ) * x i ^ (n i - 1 - 1)) * c)
        = 1 / 2 * c * (x i * (1 - x i) * ((n i : ℝ) * (((n i - 1 : ℕ) : ℝ) *
            x i ^ (n i - 1 - 1)))) := by ring
      _ = _ := by rw [h]; ring
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hji : j = i
    · subst hji
      simp
    · simp only [hji, ↓reduceIte]
      rw [coordDeriv_prodMonomial]
      have hj : Function.update n i (n i - 1) j + 1 = n j + 1 := by
        rw [Function.update_of_ne hji]
      rw [← hj, prodMonomial_update_succ, prodMonomial_update, prodMonomial_eq n x i]
      have h := kernel_first (n i) (x i) (x j) (∏ l ∈ univ.erase i, x l ^ n l)
      have h' : q i j * (x j - x i) * (↑(n i) * x i ^ (n i - 1) * ∏ l ∈ univ.erase i, x l ^ n l) =
          q i j * ((x j - x i) *
            (↑(n i) * x i ^ (n i - 1) * ∏ l ∈ univ.erase i, x l ^ n l)) := by ring
      rw [h', h]
      ring

/-- Asymmetric 3-deme migration matrix for the transposed-migration refutation.
Source: berestycki2009, sec. 5.1.4, eq. (143), pp. 144–145. -/
def transposeWitnessQ : Fin 3 → Fin 3 → ℝ :=
  ![![0, 1 / 2, 1 / 7], ![2 / 3, 0, 1 / 5], ![1 / 4, 3 / 5, 0]]

/-- Refutation witness: reversing the migration
matrix (`qᵀ`) breaks duality (`1/4 ≠ 1/7` at `n = ![0, 0, 1]`, `x = ![1, 0, 0]`).
Source: berestycki2009, sec. 5.1.4, eq. (143), pp. 144–145. -/
theorem interacting_wf_transposed_q_false :
    ∃ (q : Fin 3 → Fin 3 → ℝ) (n : Fin 3 → ℕ) (x : Fin 3 → ℝ),
      interactingWFGen q (prodMonomial n) x ≠
        spatialKingmanGen (fun i j => q j i) (fun m => prodMonomial m x) n := by
  refine ⟨transposeWitnessQ, ![0, 0, 1], ![1, 0, 0], ?_⟩
  rw [interactingWFGen_prodMonomial]
  unfold spatialKingmanGen prodMonomial
  simp only [Fin.sum_univ_three, Fin.prod_univ_three, Function.update_apply, transposeWitnessQ]
  norm_num [Fin.ext_iff]

end GeneratorDuality

section PathLawDuality

open Rhone.Probability.StructuredMoranDiffusionProblem
open Rhone.Probability.StructuredFlemingViotCylinder
open Rhone.Probability.StructuredFlemingViotHorizon
open Rhone.Probability.StructuredMoranCompactFDD
open Rhone.Probability.StructuredMoranProductProcess

variable {S : Type*} [Fintype S] [DecidableEq S]

private theorem choose_two_eq_mul_pred_div (a : ℕ) :
    ((a.choose 2 : ℕ) : ℝ) = (a : ℝ) * (a - 1 : ℕ) / 2 := by
  rcases a with _ | k
  · simp
  · rw [Nat.cast_choose_two]
    simp

/-- Exact generator bridge identifying `interactingWFGen` on `Cube S` with
`StructuredFlemingViotCylinder.generator` on `cubeState x`.
Source: berestycki2009, sec. 5.1.4, eq. (143), pp. 144–145. -/
theorem interactingWFGen_eq_sfvGenerator (q : S → S → ℝ) (x : Cube S) (n : S → ℕ) :
    interactingWFGen q (prodMonomial n) (fun i => (x i : ℝ)) =
      Rhone.Probability.StructuredFlemingViotCylinder.generator q (cubeState x) n := by
  rw [interactingWFGen_prodMonomial, structured_fleming_viot_duality]
  unfold spatialKingmanGen kingmanLineageGenerator
  have hmono : ∀ m : S → ℕ, monomial (cubeState x).freq m =
      prodMonomial m (fun i => (x i : ℝ)) := fun _ => rfl
  simp only [hmono]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    rw [choose_two_eq_mul_pred_div (n i)]
    rfl
  · refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases hji : j = i
    · subst hji
      simp only [↓reduceIte]
      by_cases hi : n j = 0
      · simp [hi]
      · have hm : move n j j = n := by
          funext l
          by_cases hl : l = j
          · subst hl
            simp only [move, raise, lower, Function.update_self]
            omega
          · simp [move, raise, lower, hl]
        rw [hm, sub_self, mul_zero, mul_zero]
    · simp only [hji, ↓reduceIte]
      have hm : move n i j = Function.update (Function.update n i (n i - 1)) j (n j + 1) := by
        unfold move raise lower
        rw [Function.update_of_ne hji]
      rw [hm]
      ring

/-- Full continuous-path-law existence, uniqueness, and spatial Kingman moment duality
on any finite site set `S`.
Source: berestycki2009, sec. 5.1.4, eq. (143), pp. 144–145. -/
theorem duality_pairs_wf_diffusion_structure (q : S → S → ℝ) (hq : ∀ i j, 0 ≤ q i j)
    (x : Cube S) :
    ∃ (P : ProbabilityMeasure (Path S)) (Y : ℝ≥0 → Path S → Cube S),
      (∀ t, Measurable (Y t)) ∧ (∀ p, Continuous (fun t => Y t p)) ∧
      Y 0 =ᵐ[(P : Measure _)] (fun _ => x) ∧
      HistoryDynkin q hq (P : Measure _) Y ∧
      (∀ (D : ℕ) (n : Counts S D) (t : ℝ≥0),
        (∫ p, prodMonomial n.val (fun i => (Y t p i : ℝ)) ∂(P : Measure _)) =
          ∑ y, (spatialChain D q hq).semigroup (t : ℝ) n y *
            prodMonomial y.val (fun i => (x i : ℝ))) ∧
      (∀ {Ω' : Type*} [MeasurableSpace Ω'] (P' : ProbabilityMeasure Ω')
        (Y' : ℝ≥0 → Ω' → Cube S),
        (∀ t, Measurable (Y' t)) → (∀ p, Continuous (fun t => Y' t p)) →
        HistoryDynkin q hq (P' : Measure _) Y' →
        Y' 0 =ᵐ[(P' : Measure Ω')] (fun _ => x) →
        ∀ {m : ℕ} (v : Fin m → ℝ≥0), Monotone v →
          observationLaw P Y v = observationLaw P' Y' v) := by
  obtain ⟨P, Y, hY, hC, h0, hD, _⟩ := diffusion_identification q hq x
  refine ⟨P, Y, hY, hC, h0, hD, ?_, ?_⟩
  · intro D n t
    have hm := one_date_moment_of_historyDynkin P Y hY hC q hq hD x h0 n t
    have hatom : ∀ z : Cube S, ∀ m : Counts S D,
        atom m z = prodMonomial m.val (fun i => (z i : ℝ)) := fun z m => by
      rw [atom, cubeMonomial_apply, prodMonomial]
    simp only [hatom, lineageOperator, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
      smul_eq_mul] at hm
    exact hm
  · intro Ω' _ P' Y' hY' hC' hD' h0' m v hv
    exact observationLaw_unique P P' Y Y' hY hY' hC hC' q hq hD hD' x h0 h0' v hv

/-- Spatial Kingman coalescent form of the structured diffusion path-law duality.
Source: berestycki2009, sec. 5.1.4, eq. (143), pp. 144–145. -/
theorem duality_pairs_kingman_structure (q : S → S → ℝ) (hq : ∀ i j, 0 ≤ q i j)
    (x : Cube S) :
    ∃ (P : ProbabilityMeasure (Path S)) (Y : ℝ≥0 → Path S → Cube S),
      (∀ t, Measurable (Y t)) ∧ (∀ p, Continuous (fun t => Y t p)) ∧
      Y 0 =ᵐ[(P : Measure _)] (fun _ => x) ∧
      HistoryDynkin q hq (P : Measure _) Y ∧
      (∀ (D : ℕ) (n : Counts S D) (t : ℝ≥0),
        (∫ p, prodMonomial n.val (fun i => (Y t p i : ℝ)) ∂(P : Measure _)) =
          ∑ y, (spatialChain D q hq).semigroup (t : ℝ) n y *
            prodMonomial y.val (fun i => (x i : ℝ))) ∧
      (∀ {Ω' : Type*} [MeasurableSpace Ω'] (P' : ProbabilityMeasure Ω')
        (Y' : ℝ≥0 → Ω' → Cube S),
        (∀ t, Measurable (Y' t)) → (∀ p, Continuous (fun t => Y' t p)) →
        HistoryDynkin q hq (P' : Measure _) Y' →
        Y' 0 =ᵐ[(P' : Measure Ω')] (fun _ => x) →
        ∀ {m : ℕ} (v : Fin m → ℝ≥0), Monotone v →
          observationLaw P Y v = observationLaw P' Y' v) :=
  duality_pairs_wf_diffusion_structure q hq x

end PathLawDuality

end Rhone.Coalescent

end
