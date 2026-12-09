/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.HouseOfCards.CensusPersistence
public import Rhone.MarkovChain.PerronFrobenius.PositiveMatrixEigenlaw

/-! # The quasi-stationary law of finite census rosters retaining the optimum -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain.HouseOfCards

open Finset Matrix Filter
open scoped Topology

variable {A : Type*} [Fintype A] [DecidableEq A] {N : ℕ}

abbrev LiveCensus (N : ℕ) (A : Type*) [Fintype A] [DecidableEq A] :=
  {x : CensusRoster N A // x ∈ (optimumFree N A)ᶜ}

theorem allOptimum_mem_liveCensus (hN : 0 < N) :
    (fun _ : Fin N => (none : Option A)) ∈ (optimumFree N A)ᶜ := by
  apply mem_compl.2
  intro h
  exact ((mem_optimumFree_iff _).1 h ⟨0, hN⟩) rfl

theorem censusFrequency_optimum_pos_of_live (hN : 0 < N) (x : LiveCensus N A) :
    0 < censusFrequency x.val none := by
  have hx := mem_compl.1 x.property
  rw [mem_optimumFree_iff, not_forall] at hx
  obtain ⟨j, hj⟩ := hx
  unfold censusFrequency
  apply div_pos _ (by exact_mod_cast hN)
  have hb : (1 : ℝ) ≤ ∑ i : Fin N, if x.val i = none then 1 else 0 := by
    have h := single_le_sum (f := fun i : Fin N => if x.val i = none then (1 : ℝ) else 0)
      (fun i _ => by split_ifs <;> norm_num) (mem_univ j)
    simpa [not_not.mp hj] using h
  linarith

variable (ν a : A → ℝ) (S u : ℝ) (hN : 0 < N)
  (hν₀ : ∀ i, 0 ≤ ν i) (hν : ∑ i, ν i = 1) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)

local notation "C" => censusChain ν a S u hN hν₀ hν hu₀ hu₁

def censusKilledMatrix : Matrix (LiveCensus N A) (LiveCensus N A) ℝ :=
  fun x y => (C).P x.val y.val

local notation "K" => censusKilledMatrix ν a S u hN hν₀ hν hu₀ hu₁

theorem censusKilledMatrix_pos (hu : 0 < u) (hu' : u < 1) (hνpos : ∀ i, 0 < ν i)
    (x y : LiveCensus N A) : 0 < (K) x y := by
  let p := censusFrequency x.val
  have hm := meanFitness_pos (fitness a S) p (fitness_pos a S)
    (censusFrequency_nonneg x.val) (censusFrequency_sum hN x.val)
  have hchild (j : Option A) : 0 < mutationSelection ν a S u p j := by
    rw [mutationSelection_apply_eq ν a S u p hm.ne']
    cases j with
    | none =>
      simp only [fitness, mul_one, redraw, mul_zero, add_zero]
      exact mul_pos (sub_pos.mpr hu')
        (div_pos (censusFrequency_optimum_pos_of_live hN x) hm)
    | some i =>
      exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hu₁)
        (div_nonneg (mul_nonneg (censusFrequency_nonneg x.val _) (fitness_pos a S _).le) hm.le))
        (mul_pos hu (hνpos i))
  change 0 < ∏ j : Fin N, mutationSelection ν a S u p (y.val j)
  exact prod_pos (fun _ _ => hchild _)

private theorem sum_live_eq (f : CensusRoster N A → ℝ) :
    (∑ y : LiveCensus N A, f y.val) = ∑ y ∈ (optimumFree N A)ᶜ, f y := by
  exact (Finset.sum_subtype (optimumFree N A)ᶜ (fun _ => Iff.rfl) f).symm

theorem censusKilledMatrix_row_sum (x : LiveCensus N A) :
    (∑ y, (K) x y) = (C).survival (optimumFree N A) 1 x.val := by
  change (∑ y : LiveCensus N A, (C).P x.val y.val) = _
  rw [sum_live_eq, FinChain.survival, FinChain.stepN_one]

theorem existsUnique_census_quasiStationary (hu : 0 < u) (hu' : u < 1) (hνpos : ∀ i, 0 < ν i) :
    ∃! z : ℝ × (LiveCensus N A → ℝ), IsPositiveMatrixEigenlaw (K) z.1 z.2 := by
  have : Nonempty (LiveCensus N A) :=
    ⟨⟨fun _ => none, allOptimum_mem_liveCensus hN⟩⟩
  have hk := censusKilledMatrix_pos ν a S u hN hν₀ hν hu₀ hu₁ hu hu' hνpos
  have hrow (x : LiveCensus N A) : ∑ y, (K) x y ≤ 1 := by
    rw [censusKilledMatrix_row_sum]
    exact (C).survival_le_one _ _ _
  obtain ⟨r, p, hp⟩ := exists_isPositiveMatrixEigenlaw (K) hk 1 hrow
  refine ⟨(r, p), hp, ?_⟩
  intro z hz
  obtain ⟨hr, hπ⟩ := isPositiveMatrixEigenlaw_unique hk hz hp
  exact Prod.ext hr hπ

theorem existsUnique_census_conditional_live (hu : 0 < u) (hu' : u < 1)
    (hνpos : ∀ i, 0 < ν i) :
    ∃! p : LiveCensus N A → ℝ, (∀ x, 0 ≤ p x) ∧ (∑ x, p x = 1) ∧
      normalizedPositiveMatrixStep (K) p = p := by
  have : Nonempty (LiveCensus N A) :=
    ⟨⟨fun _ => none, allOptimum_mem_liveCensus hN⟩⟩
  have hk := censusKilledMatrix_pos ν a S u hN hν₀ hν hu₀ hu₁ hu hu' hνpos
  obtain ⟨z, hz, hunique⟩ :=
    existsUnique_census_quasiStationary ν a S u hN hν₀ hν hu₀ hu₁ hu hu' hνpos
  have hz₀ : ∀ x, 0 ≤ z.2 x := fun x => (hz.2.1 x).le
  have hsum := hz.2.2.1
  refine ⟨z.2, ⟨hz₀, hsum, (normalizedPositiveMatrixStep_eq_iff hk z.2 hz₀ hsum).2
    ⟨z.1, hz⟩⟩, ?_⟩
  intro p hp
  obtain ⟨r, hr⟩ := (normalizedPositiveMatrixStep_eq_iff hk p hp.1 hp.2.1).1 hp.2.2
  exact congrArg Prod.snd (hunique (r, p) hr)

theorem census_quasiStationary_survival_eq {r : ℝ} {p : LiveCensus N A → ℝ}
    (hp : IsPositiveMatrixEigenlaw (K) r p) (t : ℕ) :
    (∑ x, p x * (C).survival (optimumFree N A) t x.val) = r ^ t := by
  classical
  let B := optimumFree N A
  have hB := census_optimumFree_closed ν a S u hN hν₀ hν hu₀ hu₁
  induction t with
  | zero =>
    have h (x : LiveCensus N A) : (C).survival B 0 x.val = 1 := by
      unfold FinChain.survival
      rw [FinChain.stepN_zero]
      simp [Matrix.one_apply]
    change (∑ x, p x * (C).survival B 0 x.val) = _
    simp only [h, mul_one, pow_zero]
    exact hp.2.2.1
  | succ t ih =>
    have h (x : LiveCensus N A) :
        (C).survival B (t + 1) x.val = ∑ y : LiveCensus N A,
          (K) x y * (C).survival B t y.val := by
      rw [Nat.add_comm, hB.survival_add, FinChain.stepN_one]
      exact (sum_live_eq (fun y => (C).P x.val y * (C).survival B t y)).symm
    change (∑ x, p x * (C).survival B (t + 1) x.val) = _
    simp only [h, mul_sum]
    rw [sum_comm, pow_succ', ← ih, mul_sum]
    apply sum_congr rfl
    intro y _
    simp_rw [← mul_assoc]
    rw [← sum_mul, hp.2.2.2 y]

theorem census_quasiStationary_rate_le {r : ℝ} {p : LiveCensus N A → ℝ}
    (hp : IsPositiveMatrixEigenlaw (K) r p) : r ≤ 1 - u ^ N := by
  have h := census_quasiStationary_survival_eq ν a S u hN hν₀ hν hu₀ hu₁ hp 1
  rw [pow_one] at h
  calc
    r = ∑ x, p x * (C).survival (optimumFree N A) 1 x.val := h.symm
    _ ≤ ∑ x, p x * (1 - u ^ N) := by
      apply sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (hp.2.1 x).le
      simpa only [pow_one] using
        census_optimum_survival_le_pow ν a S u hN hν₀ hν hu₀ hu₁ 1 x.val
    _ = _ := by rw [← sum_mul, hp.2.2.1, one_mul]

theorem census_quasiStationary_rate_ge_of_optimum_pos {r : ℝ} {p : LiveCensus N A → ℝ}
    (hp : IsPositiveMatrixEigenlaw (K) r p)
    (δ : ℝ) (hδ : 0 ≤ δ) (hS : 0 < S) (ha : ∀ i, a i ≠ 0)
    (hα : 0 < optimumMass ν a S u) :
    max 0 (1 - censusTrapExitBound ν a S u δ N) ≤ r := by
  let b := max 0 (1 - censusTrapExitBound ν a S u δ N)
  let x : LiveCensus N A := ⟨fun _ => none, allOptimum_mem_liveCensus hN⟩
  by_contra hn
  have hrb : r < b := not_le.1 hn
  have hb : 0 < b := hp.1.trans hrb
  have hx : x.val ∈ censusTrap ν a S u δ :=
    census_allOptimum_mem_censusTrap ν a S u δ hν₀ hu₀ hS ha hδ hα
  have ht (t : ℕ) : p x ≤ (r / b) ^ t := by
    rw [div_pow]
    apply (le_div_iff₀ (pow_pos hb t)).2
    calc
      _ ≤ p x * (C).survival (optimumFree N A) t x.val :=
        mul_le_mul_of_nonneg_left
          (census_optimum_survival_ge_of_mem_censusTrap ν a S u δ hN hν₀ hν hu₀ hu₁
            hS ha hδ hα t x.val hx) (hp.2.1 x).le
      _ ≤ ∑ y, p y * (C).survival (optimumFree N A) t y.val :=
        single_le_sum (fun y _ => mul_nonneg (hp.2.1 y).le ((C).survival_nonneg _ _ _))
          (mem_univ x)
      _ = _ := census_quasiStationary_survival_eq ν a S u hN hν₀ hν hu₀ hu₁ hp t
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hp.1.le hb.le)
    ((div_lt_one hb).2 hrb)
  exact (not_le_of_gt (hp.2.1 x)) (ge_of_tendsto' hlim ht)

theorem censusKilledMatrix_ge_pow (hS : 0 < S) (η : ℝ) (hη : 0 ≤ η)
    (hopt : η ≤ (1 - u) / (N : ℝ)) (heffect : ∀ i, η ≤ u * ν i)
    (x y : LiveCensus N A) : η ^ N ≤ (K) x y := by
  let p := censusFrequency x.val
  let m := ∑ j, p j * fitness a S j
  have hm := meanFitness_pos (fitness a S) p (fitness_pos a S)
    (censusFrequency_nonneg x.val) (censusFrequency_sum hN x.val)
  have hm₁ : m ≤ 1 := calc
    m ≤ ∑ j, p j := sum_le_sum fun j _ => mul_le_of_le_one_right
      (censusFrequency_nonneg x.val j) (fitness_le_one a S hS j)
    _ = 1 := censusFrequency_sum hN x.val
  have hfreq : (1 : ℝ) / N ≤ p none := by
    have hx := mem_compl.1 x.property
    rw [mem_optimumFree_iff, not_forall] at hx
    obtain ⟨j, hj⟩ := hx
    unfold p censusFrequency
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
    have h := single_le_sum (f := fun i : Fin N => if x.val i = none then (1 : ℝ) else 0)
      (fun i _ => by split_ifs <;> norm_num) (mem_univ j)
    simpa [not_not.mp hj] using h
  have hchild (j : Option A) : η ≤ mutationSelection ν a S u p j := by
    rw [mutationSelection_apply_eq ν a S u p hm.ne']
    cases j with
    | none =>
      simp only [fitness, mul_one, redraw, mul_zero, add_zero]
      apply hopt.trans _
      rw [show (1 - u) / (N : ℝ) = (1 - u) * (1 / (N : ℝ)) by ring]
      apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hu₁)
      exact hfreq.trans ((le_div_iff₀ hm).2
        (mul_le_of_le_one_right (censusFrequency_nonneg x.val none) hm₁))
    | some i =>
      apply (heffect i).trans
      exact le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hu₁)
        (div_nonneg (mul_nonneg (censusFrequency_nonneg x.val _) (fitness_pos a S _).le) hm.le))
  change η ^ N ≤ ∏ i : Fin N, mutationSelection ν a S u p (y.val i)
  calc
    η ^ N = ∏ _ : Fin N, η := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => hη) fun _ _ => hchild _

theorem census_quasiStationary_survival_mul_le {r : ℝ} {p : LiveCensus N A → ℝ}
    (hp : IsPositiveMatrixEigenlaw (K) r p) (t : ℕ) (x : LiveCensus N A) :
    p x * (C).survival (optimumFree N A) t x.val ≤ r ^ t := by
  rw [← census_quasiStationary_survival_eq ν a S u hN hν₀ hν hu₀ hu₁ hp t]
  exact single_le_sum (fun y _ => mul_nonneg (hp.2.1 y).le ((C).survival_nonneg _ _ _))
    (mem_univ x)

theorem census_quasiStationary_pow_le_survival_succ {r : ℝ} {p : LiveCensus N A → ℝ}
    (hp : IsPositiveMatrixEigenlaw (K) r p) (t : ℕ) (x : LiveCensus N A)
    (d : ℝ) (hd : 0 ≤ d) (hrow : ∀ y, d ≤ (K) x y) :
    d * r ^ t ≤ (C).survival (optimumFree N A) (t + 1) x.val := by
  classical
  let B := optimumFree N A
  have hB := census_optimumFree_closed ν a S u hN hν₀ hν hu₀ hu₁
  have he : (C).survival B (t + 1) x.val = ∑ y : LiveCensus N A,
      (K) x y * (C).survival B t y.val := by
    rw [Nat.add_comm, hB.survival_add, FinChain.stepN_one]
    exact (sum_live_eq (fun y => (C).P x.val y * (C).survival B t y)).symm
  rw [← census_quasiStationary_survival_eq ν a S u hN hν₀ hν hu₀ hu₁ hp t, mul_sum, he]
  apply sum_le_sum
  intro y _
  simp only [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ ((C).survival_nonneg _ _ _)
  have hp1 : p y ≤ 1 :=
    (single_le_sum (fun z _ => (hp.2.1 z).le) (Finset.mem_univ y)).trans_eq hp.2.2.1
  exact (mul_le_of_le_one_right hd hp1).trans (hrow y)

end Rhone.MarkovChain.HouseOfCards
