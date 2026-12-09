/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.VariableSize.ChangingCensusCanningsFixation
public import Rhone.MarkovChain.Moran

/-!
# Fixation in the neutral Moran birth–death census model

The model has three equiprobable attempted events: clone one uniform old copy, remove one
uniform old copy, or replace a uniform old copy by an independently drawn old copy.
A demographic attempt blocked by a census bound has no effect. We stop at loss or fixation.
-/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain.ChangingCensusMoranFixation

open Finset MeasureTheory ProbabilityTheory
open ChangingCensusCanningsFixation (State frequency fixed lost boundary)

/-- A rectangular atomic count row and its neutral frequency identity. -/
structure CountMove (N M : ℕ) where
  row : Fin (N + 1) → Fin (M + 1) → ℝ
  nonneg (i j) : 0 ≤ row i j
  sum_row (i) : ∑ j, row i j = 1
  frequency_mean (i) : (∑ j, row i j * ((j : ℝ) / M)) = (i : ℝ) / N

def twoPointRow {M : ℕ} (p : ℝ) (f g : Fin (M + 1)) (j : Fin (M + 1)) : ℝ :=
  (if j = f then p else 0) + (if j = g then 1 - p else 0)

theorem twoPointRow_nonneg {M : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (f g j : Fin (M + 1)) : 0 ≤ twoPointRow p f g j := by
  unfold twoPointRow
  split_ifs <;> linarith

theorem twoPointRow_sum_mul {M : ℕ} (p : ℝ) (f g : Fin (M + 1))
    (v : Fin (M + 1) → ℝ) :
    (∑ j, twoPointRow p f g j * v j) = p * v f + (1 - p) * v g := by
  simp [twoPointRow, add_mul, sum_add_distrib, ite_mul]

theorem frequency_le_one {N : ℕ} (hN : 0 < N) (i : Fin (N + 1)) :
    (i : ℝ) / N ≤ 1 := by
  apply (div_le_one (by exact_mod_cast hN)).2
  exact_mod_cast Nat.le_of_lt_succ i.isLt

/-- An attempted demographic event blocked by the census bound. -/
def hold (N : ℕ) : CountMove N N where
  row i j := if j = i then 1 else 0
  nonneg i j := by split_ifs <;> norm_num
  sum_row i := by simp
  frequency_mean i := by simp [ite_mul]

/-- Clone one uniform old copy, retaining all old copies. -/
def clone (N : ℕ) (hN : 0 < N) : CountMove N (N + 1) where
  row i := twoPointRow ((i : ℝ) / N)
    ⟨i.val + 1, by have := i.isLt; omega⟩ ⟨i.val, by have := i.isLt; omega⟩
  nonneg i j := twoPointRow_nonneg (by positivity) (frequency_le_one hN i) _ _ j
  sum_row i := by
    have h := twoPointRow_sum_mul ((i : ℝ) / N)
        (⟨i.val + 1, by have := i.isLt; omega⟩ : Fin (N + 2))
      ⟨i.val, by have := i.isLt; omega⟩ (fun _ => 1)
    simpa only [mul_one] using h.trans (by ring)
  frequency_mean i := by
    rw [twoPointRow_sum_mul]
    change (i : ℝ) / N * ((↑(i.val + 1) : ℝ) / ↑(N + 1)) +
      (1 - (i : ℝ) / N) * ((i : ℝ) / ↑(N + 1)) = (i : ℝ) / N
    push_cast
    have h : (N : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring

def afterFocalDeath {N : ℕ} (i : Fin (N + 2)) : Fin (N + 1) :=
  ⟨i.val - 1, by have := i.isLt; omega⟩

def afterOtherDeath {N : ℕ} (i : Fin (N + 2)) : Fin (N + 1) :=
  ⟨min i.val N, by omega⟩

/-- Remove one uniformly drawn old copy. The out-of-range branch at fixation has weight zero. -/
def remove (N : ℕ) (hN : 0 < N) : CountMove (N + 1) N where
  row i := twoPointRow ((i : ℝ) / ↑(N + 1)) (afterFocalDeath i) (afterOtherDeath i)
  nonneg i j := twoPointRow_nonneg (by positivity) (frequency_le_one (by omega) i) _ _ j
  sum_row i := by
    have h := twoPointRow_sum_mul ((i : ℝ) / ↑(N + 1)) (afterFocalDeath i) (afterOtherDeath i)
        (fun _ => 1)
    simpa only [mul_one] using h.trans (by ring)
  frequency_mean i := by
    rw [twoPointRow_sum_mul]
    change (i : ℝ) / ↑(N + 1) * ((↑(i.val - 1) : ℝ) / N) +
      (1 - (i : ℝ) / ↑(N + 1)) * ((↑(min i.val N) : ℝ) / N) = (i : ℝ) / ↑(N + 1)
    have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    have hNS : (↑(N + 1) : ℝ) ≠ 0 := by positivity
    by_cases h0 : i.val = 0
    · have hi0 : i = 0 := Fin.ext (by simpa using h0)
      subst i
      simp
    · by_cases htop : i.val = N + 1
      · have hlast : (i : ℝ) = ↑(N + 1) := by exact_mod_cast htop
        have hval : i.val - 1 = N := by omega
        rw [hlast, div_self hNS, hval, div_self hNR]
        ring
      · have hle : i.val ≤ N := by have := i.isLt; omega
        have hpos : 1 ≤ i.val := by omega
        rw [min_eq_left hle, Nat.cast_sub hpos]
        push_cast
        have hNS' : (N : ℝ) + 1 ≠ 0 := by positivity
        field_simp
        ring

/-- Replace a uniformly drawn old copy by an independent uniform old copy, allowing self events. -/
def replace (N : ℕ) : CountMove N N where
  row := moran N 1
  nonneg := (moran_isStochastic (by norm_num) N).1
  sum_row := (moran_isStochastic (by norm_num) N).2
  frequency_mean i := by
    simp_rw [← mul_div_assoc]
    rw [← sum_div]
    congr 1
    exact moran_expect_id_neutral N i

section FiniteCensus

variable (lower width : ℕ)

/-- Census levels from `lower + 1` through `lower + width + 1`. -/
def census (a : Fin (width + 1)) : ℕ := lower + a.val + 1

theorem census_pos (a : Fin (width + 1)) : 0 < census lower width a := by
  simp [census]

abbrev CensusState := State (census lower width)

abbrev PhaseMove (a : Fin (width + 1)) :=
  Σ b, CountMove (census lower width a) (census lower width b)

def grow (a : Fin (width + 1)) : PhaseMove lower width a :=
  if h : a.val < width then
    let b : Fin (width + 1) := ⟨a.val + 1, by omega⟩
    ⟨b, by
      have hb : census lower width b = census lower width a + 1 := by
        simp only [census, b]
        omega
      rw [hb]
      exact clone _ (census_pos lower width a)⟩
  else ⟨a, hold _⟩

def shrink (a : Fin (width + 1)) : PhaseMove lower width a :=
  if h : 0 < a.val then
    let b : Fin (width + 1) := ⟨a.val - 1, by have := a.isLt; omega⟩
    ⟨b, by
      have hb : census lower width a = census lower width b + 1 := by
        simp only [census, b]
        omega
      rw [hb]
      exact remove _ (census_pos lower width b)⟩
  else ⟨a, hold _⟩

/-- Lift one atomic demographic choice to the census-labelled state space. -/
def liftMove {a : Fin (width + 1)} (move : PhaseMove lower width a)
    (i : Fin (census lower width a + 1)) (y : CensusState lower width) : ℝ :=
  if hy : y.1 = move.1 then move.2.row i (hy ▸ y.2) else 0

theorem liftMove_nonneg {a : Fin (width + 1)} (move : PhaseMove lower width a)
    (i : Fin (census lower width a + 1)) (y : CensusState lower width) :
    0 ≤ liftMove lower width move i y := by
  unfold liftMove
  split_ifs <;> first | exact move.2.nonneg _ _ | exact le_rfl

theorem liftMove_sum_mul {a : Fin (width + 1)} (move : PhaseMove lower width a)
    (i : Fin (census lower width a + 1)) (f : CensusState lower width → ℝ) :
    (∑ y, liftMove lower width move i y * f y) =
      ∑ j, move.2.row i j * f ⟨move.1, j⟩ := by
  rw [Fintype.sum_sigma]
  have hs (b : Fin (width + 1)) :
      (∑ j : Fin (census lower width b + 1), liftMove lower width move i ⟨b, j⟩ * f ⟨b, j⟩) =
        if b = move.1 then ∑ j, move.2.row i j * f ⟨move.1, j⟩ else 0 := by
    by_cases h : b = move.1
    · subst b
      simp [liftMove]
    · simp [liftMove, h]
  simp_rw [hs]
  simp

/-- The atomic birth–death census transition, stopped on the two monomorphic boundaries. -/
def transition (x y : CensusState lower width) : ℝ :=
  if x ∈ boundary (census lower width) then
    if y = x then 1 else 0
  else
    (liftMove lower width (grow lower width x.1) x.2 y +
      liftMove lower width (shrink lower width x.1) x.2 y +
      liftMove lower width ⟨x.1, replace _⟩ x.2 y) / 3

theorem sum_transition_off (f : CensusState lower width → ℝ) {x : CensusState lower width}
    (hx : x ∉ boundary (census lower width)) :
    (∑ y, transition lower width x y * f y) =
      ((∑ j, (grow lower width x.1).2.row x.2 j * f ⟨(grow lower width x.1).1, j⟩) +
        (∑ j, (shrink lower width x.1).2.row x.2 j * f ⟨(shrink lower width x.1).1, j⟩) +
        (∑ j, (replace _).row x.2 j * f ⟨x.1, j⟩)) / 3 := by
  simp only [transition, hx, ite_false]
  simp_rw [div_mul_eq_mul_div, add_mul]
  rw [← sum_div, sum_add_distrib, sum_add_distrib]
  rw [liftMove_sum_mul, liftMove_sum_mul, liftMove_sum_mul]

def chain : FinChain (CensusState lower width) where
  P := transition lower width
  nonneg x y := by
    unfold transition
    split_ifs
    · norm_num
    · norm_num
    · exact div_nonneg (add_nonneg (add_nonneg (liftMove_nonneg _ _ _ _ _)
        (liftMove_nonneg _ _ _ _ _)) (liftMove_nonneg _ _ _ _ _)) (by norm_num)
  row_sum x := by
    by_cases hx : x ∈ boundary (census lower width)
    · simp [transition, hx, eq_comm]
    · have h := sum_transition_off lower width (fun _ => 1) hx
      simp only [mul_one, CountMove.sum_row] at h
      norm_num at h
      exact h

theorem boundary_absorbing : (chain lower width).IsAbsorbingSet (boundary (census lower width)) := by
  intro x hx
  change transition lower width x x = 1
  simp [transition, hx]

theorem fixed_absorbing : (chain lower width).IsAbsorbingSet (fixed (census lower width)) :=
  fun x hx => boundary_absorbing lower width x (mem_union_left _ hx)

theorem lost_absorbing : (chain lower width).IsAbsorbingSet (lost (census lower width)) :=
  fun x hx => boundary_absorbing lower width x (mem_union_right _ hx)

theorem frequency_harmonic : (chain lower width).IsHarmonic frequency := by
  funext x
  by_cases hx : x ∈ boundary (census lower width)
  · simpa only [FinChain.expectN_one] using
      (boundary_absorbing lower width x hx).expectN_apply 1 frequency
  · rw [FinChain.expect_apply]
    change (∑ y, transition lower width x y * frequency y) = frequency x
    rw [sum_transition_off lower width frequency hx]
    simp only [frequency, IslandFixation.frequency]
    rw [CountMove.frequency_mean, CountMove.frequency_mean, CountMove.frequency_mean]
    ring

theorem replacement_down_pos {N : ℕ} (i : Fin (N + 1))
    (hi : 0 < i.val) (hlt : i.val < N) :
    0 < (replace N).row i ⟨i.val - 1, by omega⟩ := by
  have hiR : (0 : ℝ) < i := by exact_mod_cast hi
  have hltR : (i : ℝ) < N := by exact_mod_cast hlt
  have hdown : 0 < moranDown N 1 i := by
    rw [moranDown_one]
    have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    exact div_pos (mul_pos hiR (sub_pos.mpr hltR)) (pow_pos hN 2)
  have he : i.val = (i.val - 1) + 1 := by omega
  have hne : i.val - 1 ≠ i.val := by omega
  have hnup : i.val - 1 ≠ i.val + 1 := by omega
  change 0 < moranRow N 1 i.val (i.val - 1)
  simp only [moranRow, hne, hnup, ite_false, zero_add]
  split
  · exact hdown
  · rename_i hn
    exact (hn he).elim

/-- Repeated replacements can decrease the focal count at the current census all the way to loss. -/
theorem reaches_boundary : (chain lower width).Reaches (boundary (census lower width)) := by
  have reach (k : ℕ) (x : CensusState lower width) (hk : x.2.val = k) :
      ∃ t, ∃ y ∈ boundary (census lower width), 0 < (chain lower width).stepN t x y := by
    induction k generalizing x with
    | zero =>
        have hz : x.2 = 0 := Fin.ext (by simpa using hk)
        exact ⟨0, x, mem_union_right _ (by simp [lost, hz]), by simp [FinChain.stepN_zero]⟩
    | succ k ih =>
        by_cases hx : x ∈ boundary (census lower width)
        · exact ⟨0, x, hx, by simp [FinChain.stepN_zero]⟩
        · have hi : 0 < x.2.val := by omega
          have hlt : x.2.val < census lower width x.1 := by
            have hne : x.2.val ≠ census lower width x.1 := by
              intro he
              have hf : x.2 = Fin.last (census lower width x.1) :=
                Fin.ext (by simpa using he)
              exact hx (mem_union_left _ (by simp [fixed, hf]))
            have := x.2.isLt
            omega
          let j : Fin (census lower width x.1 + 1) := ⟨x.2.val - 1, by omega⟩
          let y : CensusState lower width := ⟨x.1, j⟩
          have hp : 0 < (chain lower width).P x y := by
            have hr : 0 < (replace _).row x.2 j := replacement_down_pos x.2 hi hlt
            have hg := liftMove_nonneg lower width (grow lower width x.1) x.2 y
            have hs := liftMove_nonneg lower width (shrink lower width x.1) x.2 y
            change 0 < transition lower width x y
            simp only [transition, hx, ite_false]
            apply div_pos _ (by norm_num)
            have hre : liftMove lower width ⟨x.1, replace _⟩ x.2 y = (replace _).row x.2 j := by
              simp [liftMove, y]
            rw [hre]
            linarith
          have hy : y.2.val = k := by change x.2.val - 1 = k; omega
          obtain ⟨t, z, hz, hstep⟩ := ih y hy
          refine ⟨1 + t, z, hz, ?_⟩
          rw [FinChain.stepN_add_apply, FinChain.stepN_one]
          exact (mul_pos hp hstep).trans_le
            (single_le_sum (fun v _ => mul_nonneg ((chain lower width).nonneg x v)
              ((chain lower width).stepN_nonneg t v z)) (mem_univ y))
  intro x
  exact reach x.2.val x rfl

private theorem fixed_lost_disjoint : Disjoint (fixed (census lower width)) (lost (census lower width)) := by
  rw [disjoint_left]
  intro x hx hy
  have hf : x.2 = Fin.last (census lower width x.1) := (mem_filter.mp hx).2
  have hl : x.2 = 0 := (mem_filter.mp hy).2
  have hv : 0 = census lower width x.1 := by simpa using congrArg Fin.val (hl.symm.trans hf)
  exact (census_pos lower width x.1).ne' hv.symm

theorem fixation_spec : FixationProbSpec (chain lower width)
    (fixed (census lower width)) (lost (census lower width)) :=
  finchain_fixation_prob (fixed_absorbing lower width) (lost_absorbing lower width)
    (fixed_lost_disjoint lower width) (reaches_boundary lower width)

theorem ae_boundary_entrance (x : CensusState lower width) :
    ∀ᵐ ω ∂(chain lower width).pathLaw x, ∃ t, ω t ∈ boundary (census lower width) :=
  FinChain.ae_exists_mem (boundary_absorbing lower width) (reaches_boundary lower width) x

/-- Under the bounded atomic birth–death Moran rule, the chance of fixation is the initial fraction. -/
theorem fixation_probability (x : CensusState lower width) :
    ((chain lower width).pathLaw x).real {ω | ∃ t, ω t ∈ fixed (census lower width)} =
      frequency x := by
  refine FinChain.pathLaw_enter_eq_of_harmonicOff
    (fixed_absorbing lower width).isClosedSet (lost_absorbing lower width).isClosedSet
    (fixed_lost_disjoint lower width) (reaches_boundary lower width)
    (fun y _ => congrFun (frequency_harmonic lower width) y) ?_ ?_ x
  · intro y hy
    exact (IslandFixation.frequency_eq_one (census_pos lower width y.1) y.2).2 (mem_filter.mp hy).2
  · intro y hy
    have hl : y.2 = 0 := (mem_filter.mp hy).2
    simp [frequency, IslandFixation.frequency, hl]

end FiniteCensus

end Rhone.MarkovChain.ChangingCensusMoranFixation
