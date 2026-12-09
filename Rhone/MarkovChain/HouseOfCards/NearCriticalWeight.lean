/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.HouseOfCards.CriticalWeight
public import Rhone.MarkovChain.HouseOfCards.EffectFaceAttraction

/-! # Normalized effect Perron weights and the perturbed optimum intensity -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain.HouseOfCards

open Finset

variable {A : Type*} [Fintype A] [DecidableEq A]
variable (ν a : A → ℝ) (S u : ℝ)

local notation "G" => effectFaceMatrix ν a S u
local notation "M" => optimumEffectMatrix (1 - u) (fun j => u * ν j) G

def normalizedEffectRightWeight (r : ℝ) (i : A) : ℝ :=
  r * fitness a S (some i) / (r - (1 - u) * fitness a S (some i))

theorem normalizedEffectRightWeight_properties (hu : 0 < u) (hν : ∀ i, 0 < ν i)
    {r : ℝ} {p : A → ℝ} (hp : IsPositiveMatrixEigenlaw G r p) :
    let e := normalizedEffectRightWeight a S u r
    (∀ i, 0 < r - (1 - u) * fitness a S (some i)) ∧
      (∀ i, 0 < e i) ∧ u * (∑ i, ν i * e i) = r ∧
        ∀ i, (∑ j, G i j * e j) = r * e i := by
  let w (i : A) := fitness a S (some i)
  let c := 1 - u
  let H := ∑ i, p i * w i
  let e := normalizedEffectRightWeight a S u r
  have hw (i : A) : 0 < w i := fitness_pos a S _
  have hne : (univ : Finset A).Nonempty := by
    by_contra hz
    have he := hp.2.2.1
    rw [not_nonempty_iff_eq_empty.mp hz, sum_empty] at he
    norm_num at he
  obtain ⟨i₀, hi₀⟩ := hne
  have hH : 0 < H :=
    sum_pos' (fun i _ => mul_nonneg (hp.2.1 i).le (hw i).le)
      ⟨i₀, hi₀, mul_pos (hp.2.1 i₀) (hw i₀)⟩
  have hleft (j : A) : (r - c * w j) * p j = u * ν j * H := by
    have h := hp.2.2.2 j
    change (∑ i, p i * (w i * (c * (if i = j then 1 else 0) + u * ν j))) = r * p j at h
    have he (i : A) : p i * (w i * (c * (if i = j then 1 else 0) + u * ν j)) =
        (if i = j then c * w i * p i else 0) + u * ν j * (p i * w i) := by
      split_ifs <;> ring
    simp_rw [he, sum_add_distrib, ← mul_sum] at h
    simp at h
    unfold H
    linarith
  have hden (i : A) : 0 < r - c * w i := by
    apply pos_of_mul_pos_right _ (hp.2.1 i).le
    rw [mul_comm, hleft]
    exact mul_pos (mul_pos hu (hν i)) hH
  have he (i : A) : e i = r * w i / (r - c * w i) := rfl
  have hepos (i : A) : 0 < e i := by
    rw [he]
    exact div_pos (mul_pos hp.1 (hw i)) (hden i)
  have hnorm : u * (∑ i, ν i * e i) = r := by
    apply mul_right_cancel₀ hH.ne'
    calc
      _ = ∑ i, (u * ν i * H) * e i := by
        rw [mul_comm (u * _) H, ← mul_assoc, mul_sum]
        apply sum_congr rfl
        intro i _
        ring
      _ = ∑ i, r * (p i * w i) := by
        apply sum_congr rfl
        intro i _
        rw [← hleft, he]
        field_simp [(hden i).ne']
      _ = _ := by rw [← mul_sum]
  refine ⟨hden, hepos, hnorm, fun i => ?_⟩
  have hterm (j : A) : G i j * e j =
      (if i = j then w i * c * e j else 0) + w i * (u * (ν j * e j)) := by
    change w i * (c * (if i = j then 1 else 0) + u * ν j) * e j = _
    split_ifs <;> ring
  change (∑ j, G i j * e j) = r * e i
  simp_rw [hterm, sum_add_distrib, ← mul_sum, hnorm]
  have hdiag : (∑ j, if i = j then w i * c * e j else 0) = w i * c * e i := by
    rw [sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Ne.symm hji]
    · simp
  rw [hdiag]
  have hmul : e i * (r - c * w i) = r * w i := by
    rw [he, div_mul_cancel₀ _ (hden i).ne']
  nlinarith only [hmul]

theorem normalizedEffectRightWeight_full_defect (hu : 0 < u) (hν : ∀ i, 0 < ν i)
    {r : ℝ} {p : A → ℝ} (hp : IsPositiveMatrixEigenlaw G r p) (B : ℝ) :
    let h := Option.elim' B (normalizedEffectRightWeight a S u r)
    ∀ i : Option A, (∑ j, M i j * h j) =
      r * h i + if i = none then r + (1 - u - r) * B else 0 := by
  obtain ⟨_, _, hnorm, hright⟩ :=
    normalizedEffectRightWeight_properties ν a S u hu hν hp
  let e := normalizedEffectRightWeight a S u r
  dsimp only
  intro i
  cases i with
  | none =>
    rw [Fintype.sum_option]
    change (1 - u) * B + ∑ j, (u * ν j) * e j =
      r * B + if none = (none : Option A) then r + (1 - u - r) * B else 0
    simp_rw [mul_assoc, ← mul_sum, ite_true]
    change u * (∑ j, ν j * e j) = r at hnorm
    rw [hnorm]
    ring
  | some i =>
    rw [Fintype.sum_option]
    change 0 * B + ∑ j, G i j * e j = r * e i + if some i = none then _ else 0
    simp only [zero_mul, zero_add, Option.some_ne_none, ite_false, add_zero]
    exact hright i

theorem child_weightedOptimum_defect_exact {N : ℕ} (hN : 0 < N)
    (h : Option A → ℝ) (hh : ∀ j, 0 < h j) (r d : ℝ) (hr : 0 < r) (hd : 0 ≤ d)
    (heig : ∀ i : Option A, (∑ j, M i j * h j) = r * h i + if i = none then d else 0)
    (x : CensusRoster N A) :
    mutationSelection ν a S u (censusFrequency x) none /
      (∑ j, mutationSelection ν a S u (censusFrequency x) j * h j) =
        (((1 - u) / r) * weightedOptimumFrequency h x) /
          (1 + (d / r) * weightedOptimumFrequency h x) := by
  let p := censusFrequency x
  let q := mutationSelection ν a S u p
  let m := ∑ i, p i * fitness a S i
  let H := ∑ j, p j * h j
  have hm := meanFitness_pos (fitness a S) p (fitness_pos a S)
    (censusFrequency_nonneg x) (censusFrequency_sum hN x)
  have hH := meanFitness_pos h p hh (censusFrequency_nonneg x) (censusFrequency_sum hN x)
  change 0 < m at hm
  change 0 < H at hH
  have hq (j : Option A) : q j = ∑ i, (p i / m) * M i j := by
    unfold q mutationSelection
    apply sum_congr rfl
    intro i _
    rw [optimumEffectMatrix_eq_fitness_mul_pim]
    change (p i * fitness a S i / m) * _ = _
    ring
  have hqn : q none = (1 - u) * (p none / m) := by
    rw [hq, Fintype.sum_option]
    change (p none / m) * (1 - u) + ∑ j : A, (p (some j) / m) * 0 = _
    simp only [mul_zero, sum_const_zero, add_zero]
    rw [mul_comm]
  have hqm : (∑ j, q j * h j) = (r * H + d * p none) / m := by
    simp_rw [hq, sum_mul, mul_assoc]
    rw [sum_comm]
    simp_rw [← mul_sum, heig, mul_add, sum_add_distrib]
    change (∑ i, (p i / m) * (r * h i)) + (∑ i : Option A,
      (p i / m) * (if i = none then d else 0)) = _
    have he : (∑ i : Option A, (p i / m) * (r * h i)) = (r * H) / m := by
      unfold H
      rw [mul_sum, sum_div]
      apply sum_congr rfl
      intro i _
      ring
    rw [he]
    simp only [mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
    ring
  have hsum : 0 < r * H + d * p none :=
    add_pos_of_pos_of_nonneg (mul_pos hr hH) (mul_nonneg hd (censusFrequency_nonneg x none))
  have hden : 0 < 1 + (d / r) * (p none / H) :=
    add_pos_of_pos_of_nonneg one_pos
      (mul_nonneg (div_nonneg hd hr.le) (div_nonneg (censusFrequency_nonneg x none) hH.le))
  change q none / (∑ j, q j * h j) = (((1 - u) / r) * (p none / H)) /
    (1 + (d / r) * (p none / H))
  rw [hqn, hqm]
  field_simp [hr.ne', hm.ne', hH.ne', hsum.ne', hden.ne']

end Rhone.MarkovChain.HouseOfCards
