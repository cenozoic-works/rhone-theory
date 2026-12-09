/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.Structured.DirectionalIslandFixation
public import Rhone.MarkovChain.Structured.CanningsIsolatedDemesVariance
public import Rhone.MarkovChain.Martingale

/-! # Structured Cannings fixation with exchange of one offspring between demes -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain.StructuredCanningsAbsorption

open Finset MeasureTheory ProbabilityTheory DirectionalIslandFixation
open IslandFixation (frequency frequency_mem frequency_eq_one)
open scoped Matrix

variable {L R : ℕ} {ΩL ΩR : Type*} [Fintype ΩL] [Fintype ΩR]

def total (x : State L R) : ℕ := x.1.val + x.2.val

def pooled (x : State L R) : ℝ := (total x : ℝ) / ((L : ℝ) + R)

/-- Exchange the nonfocal allele on the left with the focal allele on the right. -/
def moveLeft (x : State L R) : State L R :=
  if h : x.1.val < L ∧ 0 < x.2.val then
    (⟨x.1.val + 1, by omega⟩, ⟨x.2.val - 1, by have := x.2.isLt; omega⟩)
  else x

/-- Exchange the focal allele on the left with the nonfocal allele on the right. -/
def moveRight (x : State L R) : State L R :=
  if h : 0 < x.1.val ∧ x.2.val < R then
    (⟨x.1.val - 1, by have := x.1.isLt; omega⟩, ⟨x.2.val + 1, by omega⟩)
  else x

@[simp] theorem moveLeft_total (x : State L R) : total (moveLeft x) = total x := by
  unfold moveLeft
  split
  · change x.1.val + 1 + (x.2.val - 1) = x.1.val + x.2.val
    omega
  · rfl

@[simp] theorem moveRight_total (x : State L R) : total (moveRight x) = total x := by
  unfold moveRight
  split
  · change x.1.val - 1 + (x.2.val + 1) = x.1.val + x.2.val
    omega
  · rfl

def leftMass (μ : ℝ) (x : State L R) : ℝ :=
  μ * (1 - frequency x.1) * frequency x.2

def rightMass (μ : ℝ) (x : State L R) : ℝ :=
  μ * frequency x.1 * (1 - frequency x.2)

def stayMass (μ : ℝ) (x : State L R) : ℝ :=
  (1 - μ) + μ * frequency x.1 * frequency x.2 +
    μ * (1 - frequency x.1) * (1 - frequency x.2)

theorem swapMass_sum (μ : ℝ) (x : State L R) :
    stayMass μ x + leftMass μ x + rightMass μ x = 1 := by
  unfold stayMass leftMass rightMass
  ring

/-- The count projection of the Bernoulli swap of two uniformly sampled offspring. -/
def swapRow (μ : ℝ) (x y : State L R) : ℝ :=
  (if x = y then stayMass μ x else 0) +
    (if moveLeft x = y then leftMass μ x else 0) +
    (if moveRight x = y then rightMass μ x else 0)

private theorem leftMass_nonneg (hL : 0 < L) (hR : 0 < R) {μ : ℝ} (hm : 0 ≤ μ)
    (x : State L R) : 0 ≤ leftMass μ x :=
  mul_nonneg (mul_nonneg hm (sub_nonneg.mpr (frequency_mem hL x.1).2))
    (frequency_mem hR x.2).1

private theorem rightMass_nonneg (hL : 0 < L) (hR : 0 < R) {μ : ℝ} (hm : 0 ≤ μ)
    (x : State L R) : 0 ≤ rightMass μ x :=
  mul_nonneg (mul_nonneg hm (frequency_mem hL x.1).1)
    (sub_nonneg.mpr (frequency_mem hR x.2).2)

private theorem stayMass_nonneg (hL : 0 < L) (hR : 0 < R) {μ : ℝ} (hm : 0 ≤ μ)
    (hμ : μ ≤ 1) (x : State L R) : 0 ≤ stayMass μ x :=
  add_nonneg (add_nonneg (sub_nonneg.mpr hμ)
    (mul_nonneg (mul_nonneg hm (frequency_mem hL x.1).1) (frequency_mem hR x.2).1))
    (mul_nonneg (mul_nonneg hm (sub_nonneg.mpr (frequency_mem hL x.1).2))
      (sub_nonneg.mpr (frequency_mem hR x.2).2))

def swapChain (hL : 0 < L) (hR : 0 < R) (μ : ℝ) (hm : 0 ≤ μ) (hμ : μ ≤ 1) :
    FinChain (State L R) where
  P := swapRow μ
  nonneg x y := by
    unfold swapRow
    exact add_nonneg (add_nonneg (ite_nonneg (stayMass_nonneg hL hR hm hμ x) le_rfl)
      (ite_nonneg (leftMass_nonneg hL hR hm x) le_rfl))
      (ite_nonneg (rightMass_nonneg hL hR hm x) le_rfl)
  row_sum x := by
    simpa only [swapRow, sum_add_distrib, sum_ite_eq, mem_univ, ite_true] using swapMass_sum μ x

theorem swap_expect (hL : 0 < L) (hR : 0 < R) (μ : ℝ) (hm : 0 ≤ μ) (hμ : μ ≤ 1)
    (x : State L R) (f : State L R → ℝ) :
    (swapChain hL hR μ hm hμ).expect f x =
      stayMass μ x * f x + leftMass μ x * f (moveLeft x) + rightMass μ x * f (moveRight x) := by
  rw [FinChain.expect_apply]
  change (∑ y, swapRow μ x y * f y) = _
  simp [swapRow, add_mul, ite_mul, sum_add_distrib]

theorem swap_pooled_harmonic (hL : 0 < L) (hR : 0 < R) (μ : ℝ)
    (hm : 0 ≤ μ) (hμ : μ ≤ 1) : (swapChain hL hR μ hm hμ).IsHarmonic pooled := by
  funext x
  rw [swap_expect]
  simp only [pooled, moveLeft_total, moveRight_total, ← add_mul, swapMass_sum, one_mul]

def reproduction (A : CanningsModel L ΩL) (B : CanningsModel R ΩR) : FinChain (State L R) where
  P x y := A.countChain.P x.1 y.1 * B.countChain.P x.2 y.2
  nonneg x y := mul_nonneg (A.countChain.nonneg x.1 y.1) (B.countChain.nonneg x.2 y.2)
  row_sum x := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum, FinChain.row_sum, mul_one]

theorem reproduction_pooled_harmonic (A : CanningsModel L ΩL) (B : CanningsModel R ΩR) :
    (reproduction A B).IsHarmonic pooled := by
  funext x
  rw [FinChain.expect_apply, Fintype.sum_prod_type]
  simpa only [reproduction, pooled, total, Nat.cast_add, CanningsModel.countChain_P,
    Rhone.MarkovChain.IsolatedDemes.isolatedCanningsGlobalMean] using Rhone.MarkovChain.IsolatedDemes.isolatedCanningsGlobalMean_eq A B x.1 x.2

variable (A : CanningsModel L ΩL) (B : CanningsModel R ΩR)
  (hL : 0 < L) (hR : 0 < R) (μ : ℝ) (hm : 0 ≤ μ) (hμ : μ ≤ 1)

/-- One generation consists of reproduction within each deme and then the offspring swap. -/
def chain : FinChain (State L R) where
  P := (reproduction A B).P * (swapChain hL hR μ hm hμ).P
  nonneg x y := by
    rw [Matrix.mul_apply]
    exact sum_nonneg fun z _ =>
      mul_nonneg ((reproduction A B).nonneg x z) ((swapChain hL hR μ hm hμ).nonneg z y)
  row_sum x := by
    simp_rw [Matrix.mul_apply]
    rw [sum_comm]
    simp only [← mul_sum, FinChain.row_sum, mul_one]

theorem generation_expect (f : State L R → ℝ) :
    (chain A B hL hR μ hm hμ).expect f =
      (reproduction A B).expect ((swapChain hL hR μ hm hμ).expect f) := by
  simp [chain, FinChain.expect, Matrix.mulVec_mulVec]

theorem frequency_harmonic : (chain A B hL hR μ hm hμ).IsHarmonic pooled := by
  change (chain A B hL hR μ hm hμ).expect pooled = pooled
  have hs : (swapChain hL hR μ hm hμ).expect pooled = pooled :=
    swap_pooled_harmonic hL hR μ hm hμ
  rw [generation_expect, hs]
  exact reproduction_pooled_harmonic A B

theorem frequency_martingale (x : State L R) :
    Martingale (fun t (ω : ℕ → State L R) => pooled (ω t))
      (Filtration.piLE (X := fun _ : ℕ => State L R)) ((chain A B hL hR μ hm hμ).pathLaw x) :=
  (frequency_harmonic A B hL hR μ hm hμ).martingale x

private theorem compose_absorbs {x : State L R} (hr : (reproduction A B).IsAbsorbing x)
    (hs : (swapChain hL hR μ hm hμ).IsAbsorbing x) :
    (chain A B hL hR μ hm hμ).IsAbsorbing x := by
  change ((reproduction A B).P * (swapChain hL hR μ hm hμ).P) x x = 1
  rw [Matrix.mul_apply]
  have hx : (swapChain hL hR μ hm hμ).P x x = 1 := hs
  simp [hr.P_apply, ite_mul, hx]

theorem loss_absorbing : (chain A B hL hR μ hm hμ).IsAbsorbing (loss L R) := by
  apply compose_absorbs
  · change A.countChain.P 0 0 * B.countChain.P 0 0 = 1
    rw [show A.countChain.P 0 0 = 1 from
      isAbsorbing_zero_of_martingale _ A.countChain_expect_count,
      show B.countChain.P 0 0 = 1 from
        isAbsorbing_zero_of_martingale _ B.countChain_expect_count, one_mul]
  · change swapRow μ (loss L R) (loss L R) = 1
    simp [loss, swapRow, stayMass, leftMass, rightMass, IslandFixation.frequency]

theorem fixation_absorbing : (chain A B hL hR μ hm hμ).IsAbsorbing (fixation L R) := by
  apply compose_absorbs
  · change A.countChain.P (Fin.last L) (Fin.last L) *
      B.countChain.P (Fin.last R) (Fin.last R) = 1
    rw [show A.countChain.P (Fin.last L) (Fin.last L) = 1 from
      isAbsorbing_last_of_martingale _ A.countChain_expect_count,
      show B.countChain.P (Fin.last R) (Fin.last R) = 1 from
        isAbsorbing_last_of_martingale _ B.countChain_expect_count, one_mul]
  · change swapRow μ (fixation L R) (fixation L R) = 1
    simp [fixation, swapRow, stayMass, leftMass, rightMass,
      (frequency_eq_one hL _).2 rfl, (frequency_eq_one hR _).2 rfl]

theorem boundary_absorbing :
    (chain A B hL hR μ hm hμ).IsAbsorbingSet (boundary L R) := by
  intro x hx
  rcases mem_insert.mp hx with rfl | hx
  · exact loss_absorbing A B hL hR μ hm hμ
  · rw [mem_singleton.mp hx]
    exact fixation_absorbing A B hL hR μ hm hμ

theorem fixation_spec (hReach : (chain A B hL hR μ hm hμ).Reaches (boundary L R)) :
    FixationProbSpec (chain A B hL hR μ hm hμ) {fixation L R} {loss L R} := by
  apply finchain_fixation_prob
  · intro x hx
    rw [mem_singleton.mp hx]
    exact fixation_absorbing A B hL hR μ hm hμ
  · intro x hx
    rw [mem_singleton.mp hx]
    exact loss_absorbing A B hL hR μ hm hμ
  · rw [disjoint_singleton_left]
    intro hx
    have hv : (fixation L R).1.val = (loss L R).1.val :=
      congrArg (fun y : State L R => y.1.val) (mem_singleton.mp hx)
    exact hL.ne' (by simpa [fixation, loss] using hv)
  · convert hReach using 1
    ext x
    simp [boundary, or_comm]

theorem fixation_probability (hReach : (chain A B hL hR μ hm hμ).Reaches (boundary L R))
    (x : State L R) :
    ((chain A B hL hR μ hm hμ).pathLaw x).real {ω | ∃ t, ω t = fixation L R} = pooled x := by
  apply FinChain.pathLaw_hit_eq_of_isHarmonic
    (boundary_absorbing A B hL hR μ hm hμ) hReach (by simp [boundary])
    (frequency_harmonic A B hL hR μ hm hμ) ?_ ?_ x
  · have hc : 0 < (L : ℝ) + R := add_pos (by exact_mod_cast hL) (by exact_mod_cast hR)
    simpa only [pooled, total, fixation, Fin.val_last, Nat.cast_add] using div_self hc.ne'
  · intro y hy hyf
    rcases mem_insert.mp hy with rfl | hy
    · simp [pooled, total, loss]
    · exact (hyf (mem_singleton.mp hy)).elim

theorem mean_absorption_spec
    (hReach : (chain A B hL hR μ hm hμ).Reaches (boundary L R)) :
    MeanTimeSpec (chain A B hL hR μ hm hμ) (boundary L R) :=
  finchain_mean_time (boundary_absorbing A B hL hR μ hm hμ) hReach

theorem swap_total_of_positive {x y : State L R} {m : ℝ} (hp : 0 < swapRow m x y) :
    total y = total x := by
  by_contra he
  have h0 : x ≠ y := fun e => he (congrArg total e.symm)
  have hl : moveLeft x ≠ y := fun e => he ((congrArg total e.symm).trans (moveLeft_total x))
  have hr : moveRight x ≠ y := fun e => he ((congrArg total e.symm).trans (moveRight_total x))
  simp [swapRow, h0, hl, hr] at hp

private theorem lower_outcome {n : ℕ} {Ω : Type*} [Fintype Ω]
    (M : CanningsModel n Ω) (i : Fin (n + 1)) :
    ∃ j : Fin (n + 1), j.val ≤ i.val ∧ 0 < M.countChain.P i j := by
  by_contra h
  push Not at h
  have hb (j : Fin (n + 1)) :
      M.countChain.P i j * ((i : ℝ) + 1) ≤ M.countChain.P i j * (j : ℝ) := by
    by_cases hp : 0 < M.countChain.P i j
    · have hj : i.val < j.val := lt_of_not_ge (fun he => (not_lt_of_ge (h j he)) hp)
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.succ_le_of_lt hj)
        (M.countChain.nonneg i j)
    · have hz : M.countChain.P i j = 0 :=
        le_antisymm (le_of_not_gt hp) (M.countChain.nonneg i j)
      simp [hz]
  have hsum := Finset.sum_le_sum (s := univ) (fun j _ => hb j)
  rw [← Finset.sum_mul, M.countChain.row_sum, one_mul, ← FinChain.expect_apply,
    M.countChain_expect_count] at hsum
  linarith

private theorem generation_pos {x u y : State L R} (hl : 0 < A.countChain.P x.1 u.1)
    (hr : 0 < B.countChain.P x.2 u.2) (hs : 0 < swapRow μ u y) :
    0 < (chain A B hL hR μ hm hμ).P x y := by
  change 0 < ((reproduction A B).P * (swapChain hL hR μ hm hμ).P) x y
  rw [Matrix.mul_apply]
  have hp : 0 < (reproduction A B).P x u * (swapChain hL hR μ hm hμ).P u y :=
    mul_pos (mul_pos hl hr) hs
  exact hp.trans_le (single_le_sum (fun z _ =>
    mul_nonneg ((reproduction A B).nonneg x z) ((swapChain hL hR μ hm hμ).nonneg z y))
    (mem_univ u))

include hL hR hm hμ in
private theorem left_swap_pos {x : State L R} (hp : 0 < leftMass μ x) :
    0 < swapRow μ x (moveLeft x) := by
  have h0 : 0 ≤ (if x = moveLeft x then stayMass μ x else 0) :=
    ite_nonneg (stayMass_nonneg hL hR hm hμ x) le_rfl
  have h1 : 0 ≤ (if moveRight x = moveLeft x then rightMass μ x else 0) :=
    ite_nonneg (rightMass_nonneg hL hR hm x) le_rfl
  simp only [swapRow, eq_self, ite_true]
  linarith

include hL hR hm hμ in
private theorem right_swap_pos {x : State L R} (hp : 0 < rightMass μ x) :
    0 < swapRow μ x (moveRight x) := by
  have h0 : 0 ≤ (if x = moveRight x then stayMass μ x else 0) :=
    ite_nonneg (stayMass_nonneg hL hR hm hμ x) le_rfl
  have h1 : 0 ≤ (if moveLeft x = moveRight x then leftMass μ x else 0) :=
    ite_nonneg (leftMass_nonneg hL hR hm x) le_rfl
  simp only [swapRow, eq_self, ite_true]
  linarith

private def rank (x : State L R) : ℕ :=
  2 * total x + if 0 < x.1.val ∧ x.1.val < L then 0 else 1

/-- A positive swap probability and one nondegenerate local offspring law suffice for absorption. -/
theorem reaches_of_left_nonDegenerate (hL2 : 2 ≤ L) (hn : A.NonDegenerate) (hmp : 0 < μ) :
    (chain A B hL hR μ hm hμ).Reaches (boundary L R) := by
  apply FinChain.reaches_of_rank _ _ rank
  intro x hx
  have decrease {u : State L R} (hl : 0 < A.countChain.P x.1 u.1)
      (hr : 0 < B.countChain.P x.2 u.2) (ht : total u < total x) :
      ∃ y, 0 < (chain A B hL hR μ hm hμ).P x y ∧ rank y < rank x := by
    have hsum : 0 < ∑ y, (swapChain hL hR μ hm hμ).P u y := by
      rw [FinChain.row_sum]
      norm_num
    obtain ⟨y, hy⟩ := (sum_pos_iff_exists_pos (fun y =>
      (swapChain hL hR μ hm hμ).nonneg u y)).1 hsum
    have ht' := (swap_total_of_positive hy).trans_lt ht
    refine ⟨y, generation_pos A B hL hR μ hm hμ hl hr hy, ?_⟩
    unfold rank
    split_ifs <;> omega
  obtain ⟨j, hj, hjp⟩ := lower_outcome B x.2
  by_cases hmix : 0 < x.1.val ∧ x.1.val < L
  · obtain ⟨i, hi, hip⟩ := A.countChain_exists_lt hn hmix.1 hmix.2
    exact decrease (u := (i, j)) hip hjp (by simp only [total]; omega)
  have hleft : x.1 = 0 ∨ x.1 = Fin.last L := by
    have hxlim := x.1.isLt
    by_cases he : x.1.val = 0
    · exact Or.inl (Fin.ext (by simpa using he))
    · right
      apply Fin.ext
      simp only [Fin.val_last]
      omega
  have hself : 0 < A.countChain.P x.1 x.1 := by
    rcases hleft with he | he
    · rw [he, show A.countChain.P 0 0 = 1 from
        isAbsorbing_zero_of_martingale _ A.countChain_expect_count]
      norm_num
    · rw [he, show A.countChain.P (Fin.last L) (Fin.last L) = 1 from
        isAbsorbing_last_of_martingale _ A.countChain_expect_count]
      norm_num
  by_cases hlt : j.val < x.2.val
  · exact decrease (u := (x.1, j)) hself hjp (by simp only [total]; omega)
  have ej : j = x.2 := Fin.ext (le_antisymm hj (le_of_not_gt hlt))
  rw [ej] at hjp
  rcases hleft with hzero | hlast
  · have hj0 : 0 < x.2.val := by
      by_contra he
      have e0 : x.2 = 0 := Fin.ext (by simpa using Nat.eq_zero_of_not_pos he)
      have ex : x = loss L R := Prod.ext hzero e0
      exact hx (by simp [boundary, ex])
    have hx0 : x.1.val = 0 := by simp [hzero]
    have hp : 0 < leftMass μ x := by
      have hy : 0 < frequency x.2 := div_pos (by exact_mod_cast hj0) (by exact_mod_cast hR)
      simpa [leftMass, hzero, IslandFixation.frequency] using mul_pos hmp hy
    have hpRow := left_swap_pos hL hR μ hm hμ hp
    refine ⟨moveLeft x, generation_pos A B hL hR μ hm hμ hself hjp hpRow, ?_⟩
    have hl : x.1.val < L := by simpa [hx0] using hL
    have hy : 0 < (moveLeft x).1.val ∧ (moveLeft x).1.val < L := by
      rw [moveLeft, dite_eq_left ⟨hl, hj0⟩]
      change 0 < x.1.val + 1 ∧ x.1.val + 1 < L
      omega
    unfold rank
    rw [moveLeft_total, ite_eq_left hy, ite_eq_right hmix]
    omega
  · have hjR : x.2.val < R := by
      have hle := Nat.le_of_lt_succ x.2.isLt
      by_contra he
      have eR : x.2 = Fin.last R := Fin.ext (by simpa using le_antisymm hle (le_of_not_gt he))
      have ex : x = fixation L R := Prod.ext hlast eR
      exact hx (by simp [boundary, ex])
    have hxL : x.1.val = L := by simp [hlast]
    have hp : 0 < rightMass μ x := by
      have hy : frequency x.2 < 1 := by
        refine lt_of_le_of_ne (frequency_mem hR x.2).2 fun he => ?_
        have e := (frequency_eq_one hR x.2).1 he
        rw [e] at hjR
        simp at hjR
      simpa [rightMass, (frequency_eq_one hL x.1).2 hlast] using
        mul_pos hmp (sub_pos.mpr hy)
    have hpRow := right_swap_pos hL hR μ hm hμ hp
    refine ⟨moveRight x, generation_pos A B hL hR μ hm hμ hself hjp hpRow, ?_⟩
    have hl : 0 < x.1.val := by simpa [hxL] using hL
    have hy : 0 < (moveRight x).1.val ∧ (moveRight x).1.val < L := by
      rw [moveRight, dite_eq_left ⟨hl, hjR⟩]
      change 0 < x.1.val - 1 ∧ x.1.val - 1 < L
      omega
    unfold rank
    rw [moveRight_total, ite_eq_left hy, ite_eq_right hmix]
    omega

section Example

/-- A parent and the copy it replaces, weighted according to whether they coincide. -/
def pairMass {n : ℕ} (diag off : ℝ) (pd : Fin n × Fin n) : ℝ :=
  if pd.1 = pd.2 then diag else off

def weightedMoranLocal (n : ℕ) (hn : 0 < n) (diag off : ℝ)
    (hd : 0 ≤ diag) (ho : 0 ≤ off) (hs : ∑ pd : Fin n × Fin n, pairMass diag off pd = 1) :
    CanningsModel n (Fin n × Fin n) where
  w := pairMass diag off
  ν := moranOffspring n
  w_nonneg pd := ite_nonneg hd ho
  sum_w := hs
  sum_ν := (moranModel n hn).sum_ν
  exchangeable σ f := by
    apply Fintype.sum_equiv (σ.symm.prodCongr σ.symm)
    intro pd
    have hν : (fun k => moranOffspring n pd (σ k)) =
        moranOffspring n (σ.symm.prodCongr σ.symm pd) := by
      funext k
      simp only [moranOffspring, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd]
      have h₁ : (σ k = pd.2) ↔ (k = σ.symm pd.2) := by rw [Equiv.eq_symm_apply]
      have h₂ : (σ k = pd.1) ↔ (k = σ.symm pd.1) := by rw [Equiv.eq_symm_apply]
      simp only [h₁, h₂]
    have he : σ.symm pd.1 = σ.symm pd.2 ↔ pd.1 = pd.2 := σ.symm.injective.eq_iff
    have hweight : pairMass diag off (σ.symm.prodCongr σ.symm pd) = pairMass diag off pd := by
      simp only [pairMass, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, he]
    rw [hν, hweight]

theorem pairMass_two_sum : ∑ pd : Fin 2 × Fin 2, pairMass (1 / 4) (1 / 4) pd = 1 := by
  rw [Fintype.sum_prod_type]
  norm_num [pairMass, Fin.sum_univ_succ]

theorem pairMass_three_sum : ∑ pd : Fin 3 × Fin 3, pairMass (1 / 6) (1 / 12) pd = 1 := by
  rw [Fintype.sum_prod_type]
  norm_num [pairMass, Fin.sum_univ_succ]

/-- The two-copy law splits its mass equally between identity and the two off-diagonal updates. -/
def exampleLaw2 : CanningsModel 2 (Fin 2 × Fin 2) :=
  weightedMoranLocal 2 (by decide) (1 / 4) (1 / 4) (by norm_num) (by norm_num) pairMass_two_sum

/-- The three-copy law splits its mass equally between identity and the six off-diagonal updates. -/
def exampleLaw3 : CanningsModel 3 (Fin 3 × Fin 3) :=
  weightedMoranLocal 3 (by decide) (1 / 6) (1 / 12) (by norm_num) (by norm_num) pairMass_three_sum

theorem exampleLaw2_nonDegenerate : exampleLaw2.NonDegenerate := by
  refine ⟨(0, 1), ?_, 0, ?_⟩
  · norm_num [exampleLaw2, weightedMoranLocal, pairMass]
  · norm_num [exampleLaw2, weightedMoranLocal, moranOffspring]

def exampleChain : FinChain (State 2 3) :=
  chain exampleLaw2 exampleLaw3 (by decide) (by decide) (1 / 2) (by norm_num) (by norm_num)

theorem exampleChain_reaches : exampleChain.Reaches (boundary 2 3) :=
  reaches_of_left_nonDegenerate exampleLaw2 exampleLaw3 (by decide) (by decide) (1 / 2)
    (by norm_num) (by norm_num) (by decide) exampleLaw2_nonDegenerate (by norm_num)

theorem exampleChain_fixation_spec : FixationProbSpec exampleChain {fixation 2 3} {loss 2 3} :=
  fixation_spec exampleLaw2 exampleLaw3 (by decide) (by decide) (1 / 2) (by norm_num) (by norm_num)
    exampleChain_reaches

theorem exampleChain_fixation_probability (x : State 2 3) :
    (exampleChain.pathLaw x).real {ω | ∃ t, ω t = fixation 2 3} = (total x : ℝ) / 5 := by
  have hp : (exampleChain.pathLaw x).real {ω | ∃ t, ω t = fixation 2 3} = pooled x :=
    fixation_probability exampleLaw2 exampleLaw3 (by decide) (by decide)
      (1 / 2) (by norm_num) (by norm_num) exampleChain_reaches x
  rw [hp]
  norm_num [pooled]

theorem exampleChain_mean_absorption_spec : MeanTimeSpec exampleChain (boundary 2 3) :=
  mean_absorption_spec exampleLaw2 exampleLaw3 (by decide) (by decide) (1 / 2) (by norm_num) (by norm_num)
    exampleChain_reaches

end Example

end Rhone.MarkovChain.StructuredCanningsAbsorption
