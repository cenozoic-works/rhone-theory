/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.WrightFisher
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-! # Pooled heterozygosity in two equal Wright–Fisher demes -/

@[expose] public section

namespace Rhone.MarkovChain.StructuredHeterozygosity

open Finset

noncomputable def pooled (p q : ℝ) : ℝ := (p + q) / 2

noncomputable def heterozygosity (p : ℝ) : ℝ := 2 * p * (1 - p)

noncomputable def afterMigration (m p q : ℝ) : ℝ := (1 - m) * p + m * q

noncomputable def row (n : ℕ) (p q : ℝ) (i j : ℕ) : ℝ :=
  binomRow n p i * binomRow n q j

noncomputable def expectation (n : ℕ) (p q : ℝ) : ℝ :=
  ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
    row n p q i j * heterozygosity (pooled ((i : ℝ) / n) ((j : ℝ) / n))

private theorem product_sum (n : ℕ) (p q : ℝ) (f g : ℕ → ℝ) :
    (∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), row n p q i j * f i * g j) =
      (∑ i ∈ range (n + 1), binomRow n p i * f i) *
      (∑ j ∈ range (n + 1), binomRow n q j * g j) := by
  rw [sum_mul]
  simp only [mul_sum, row]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem row_nonnegative {n : ℕ} {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (i j : ℕ) : 0 ≤ row n p q i j :=
  mul_nonneg (binomRow_nonneg hp0 hp1 i) (binomRow_nonneg hq0 hq1 j)

theorem row_normalized (n : ℕ) (p q : ℝ) :
    (∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), row n p q i j) = 1 := by
  simpa [sum_binomRow] using product_sum n p q (fun _ => 1) (fun _ => 1)

theorem expectation_eq {n : ℕ} (hn : 0 < n) (p q : ℝ) :
    expectation n p q =
      heterozygosity (pooled p q) - (p * (1 - p) + q * (1 - q)) / (2 * n) := by
  have h : (n : ℝ) ≠ 0 := by positivity
  unfold expectation
  calc
    _ = (1 / n : ℝ) *
        ((∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), row n p q i j * i * 1) +
          (∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), row n p q i j * 1 * j)) -
        (1 / (2 * (n : ℝ) ^ 2)) *
        ((∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), row n p q i j * ((i : ℝ) * i) * 1) +
          2 * (∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), row n p q i j * i * j) +
          (∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), row n p q i j * 1 * ((j : ℝ) * j))) := by
      simp only [mul_add, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      unfold heterozygosity pooled
      ring
    _ = _ := by
      rw [product_sum n p q (fun i => (i : ℝ)) (fun _ => 1),
        product_sum n p q (fun _ => 1) (fun j => (j : ℝ)),
        product_sum n p q (fun i => (i : ℝ) * i) (fun _ => 1),
        product_sum n p q (fun i => (i : ℝ)) (fun j => (j : ℝ)),
        product_sum n p q (fun _ => 1) (fun j => (j : ℝ) * j)]
      simp only [mul_one, sum_binomRow, sum_binomRow_mul, sum_binomRow_mul_mul,
        heterozygosity, pooled]
      field_simp
      ring

theorem migrate_then_sample {n : ℕ} (hn : 0 < n) (m p q : ℝ) :
    expectation n (afterMigration m p q) (afterMigration m q p) =
      heterozygosity (pooled p q) -
        (afterMigration m p q * (1 - afterMigration m p q) +
          afterMigration m q p * (1 - afterMigration m q p)) / (2 * n) := by
  rw [expectation_eq hn]
  congr 1
  congr 1
  unfold pooled afterMigration
  ring

theorem complete_mixing {n : ℕ} (hn : 0 < n) (p q : ℝ) :
    expectation n (afterMigration (1 / 2) p q) (afterMigration (1 / 2) q p) =
      (1 - 1 / (2 * n)) * heterozygosity (pooled p q) := by
  rw [migrate_then_sample hn]
  unfold heterozygosity pooled afterMigration
  ring

theorem opposite_isolated_fixed {n : ℕ} (hn : 0 < n) :
    expectation n (afterMigration 0 0 1) (afterMigration 0 1 0) = 1 / 2 := by
  rw [migrate_then_sample hn]
  norm_num [afterMigration, heterozygosity, pooled]

theorem opposite_vs_balanced {n : ℕ} (hn : 0 < n) (m : ℝ) :
    expectation n (afterMigration m 0 1) (afterMigration m 1 0) -
        expectation n (afterMigration m (1 / 2) (1 / 2))
          (afterMigration m (1 / 2) (1 / 2)) = (m - 1 / 2) ^ 2 / n := by
  rw [migrate_then_sample hn, migrate_then_sample hn]
  unfold afterMigration pooled heterozygosity
  have h : (n : ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem positive_migration_distinct {n : ℕ} (hn : 0 < n) {m : ℝ} (hm : m < 1 / 2) :
    heterozygosity (pooled 0 1) = heterozygosity (pooled (1 / 2) (1 / 2)) ∧
      expectation n (afterMigration m (1 / 2) (1 / 2))
          (afterMigration m (1 / 2) (1 / 2)) <
        expectation n (afterMigration m 0 1) (afterMigration m 1 0) := by
  refine ⟨by norm_num [pooled, heterozygosity], sub_pos.mp ?_⟩
  rw [opposite_vs_balanced hn]
  exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hm.ne)) (by positivity)

noncomputable def countExpectation {source : ℕ} (target : ℕ) (m : ℝ)
    (i j : Fin (source + 1)) : ℝ :=
  expectation target (afterMigration m ((i : ℝ) / source) ((j : ℝ) / source))
    (afterMigration m ((j : ℝ) / source) ((i : ℝ) / source))

theorem no_pooled_decay_factor {target : ℕ} (hn : 0 < target) {m : ℝ} (hm : m < 1 / 2) :
    ¬ ∃ factor : ℝ, ∀ i j : Fin 3,
      countExpectation target m i j =
        factor * heterozygosity (pooled ((i : ℝ) / 2) ((j : ℝ) / 2)) := by
  rintro ⟨factor, h⟩
  have ho := h 0 2
  have hb := h 1 1
  norm_num [countExpectation] at ho hb
  rw [(positive_migration_distinct hn hm).1] at ho
  exact (positive_migration_distinct hn hm).2.ne (hb.trans ho.symm)

theorem no_fixed_census_pooled_decay_factor {m : ℝ} (hm : m < 1 / 2) :
    ¬ ∃ factor : ℝ, ∀ i j : Fin 3,
      countExpectation 2 m i j =
        factor * heterozygosity (pooled ((i : ℝ) / 2) ((j : ℝ) / 2)) :=
  no_pooled_decay_factor (by decide) hm

theorem no_changed_census_pooled_decay_factor {m : ℝ} (hm : m < 1 / 2) :
    ¬ ∃ factor : ℝ, ∀ i j : Fin 3,
      countExpectation 4 m i j =
        factor * heterozygosity (pooled ((i : ℝ) / 2) ((j : ℝ) / 2)) :=
  no_pooled_decay_factor (by decide) hm

theorem new_allele_gain {n : ℕ} (hn : 0 < n) {u : ℝ} (h0 : 0 < u) (h1 : u < 1) :
    heterozygosity (pooled 0 0) = 0 ∧
      expectation n u u = (1 - 1 / (2 * (n : ℝ))) * (2 * u * (1 - u)) ∧
      0 < expectation n u u := by
  have h := complete_mixing hn u u
  have he : afterMigration (1 / 2) u u = u := by unfold afterMigration; ring
  rw [he] at h
  have hp : pooled u u = u := by unfold pooled; ring
  rw [hp] at h
  refine ⟨by norm_num [heterozygosity, pooled], h, ?_⟩
  rw [h]
  unfold heterozygosity
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hden : (0 : ℝ) < 2 * n := by positivity
  have hf : (1 : ℝ) / (2 * n) < 1 := (div_lt_iff₀ hden).2 (by linarith)
  exact mul_pos (sub_pos.mpr hf) (by positivity)

end Rhone.MarkovChain.StructuredHeterozygosity
