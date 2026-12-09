/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.VariableSize.ChangingCensusMoranFixation

/-!
# Neutral fixation on a periodic atomic Moran census schedule

Each observed stage first performs one neutral Moran replacement. It then uses uniform
single-copy births or deaths until it reaches the next prescribed positive census.
-/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain.PeriodicAtomicMoranFixation

open Finset MeasureTheory
open ChangingCensusMoranFixation (CountMove hold clone remove replace twoPointRow
  afterFocalDeath afterOtherDeath replacement_down_pos)
open ChangingCensusCanningsFixation (State frequency fixed lost boundary)

/-- Compose two rectangular rows over the intermediate count space. -/
def compose {N M K : ℕ} (A : CountMove N M) (B : CountMove M K) : CountMove N K where
  row i k := ∑ j, A.row i j * B.row j k
  nonneg _ _ := sum_nonneg fun j _ => mul_nonneg (A.nonneg _ j) (B.nonneg j _)
  sum_row i := by
    rw [sum_comm]
    simp_rw [← mul_sum, B.sum_row, mul_one]
    exact A.sum_row i
  frequency_mean i := by
    simp_rw [sum_mul]
    rw [sum_comm]
    simp_rw [mul_assoc, ← mul_sum, B.frequency_mean]
    exact A.frequency_mean i

theorem compose_pos {N M K : ℕ} (A : CountMove N M) (B : CountMove M K)
    {i j k} (ha : 0 < A.row i j) (hb : 0 < B.row j k) :
    0 < (compose A B).row i k :=
  (mul_pos ha hb).trans_le
    (single_le_sum (fun z _ => mul_nonneg (A.nonneg i z) (B.nonneg z k)) (mem_univ j))

/-- There is a positive path that preserves at least one nonfocal copy and increases no focal count. -/
def CanKeepNonfocal {N M : ℕ} (A : CountMove N M) : Prop :=
  ∀ i : Fin (N + 1), i.val < N → ∃ j : Fin (M + 1), j.val ≤ i.val ∧ j.val < M ∧ 0 < A.row i j

theorem keep_hold (N : ℕ) : CanKeepNonfocal (hold N) :=
  fun i hi => ⟨i, le_rfl, hi, by norm_num [hold]⟩

theorem keep_compose {N M K : ℕ} {A : CountMove N M} {B : CountMove M K}
    (ha : CanKeepNonfocal A) (hb : CanKeepNonfocal B) : CanKeepNonfocal (compose A B) := by
  intro i hi
  obtain ⟨j, hji, hj, hA⟩ := ha i hi
  obtain ⟨k, hkj, hk, hB⟩ := hb j hj
  exact ⟨k, hkj.trans hji, hk, compose_pos A B hA hB⟩

theorem keep_clone (N : ℕ) (hN : 0 < N) : CanKeepNonfocal (clone N hN) := by
  intro i hi
  let j : Fin (N + 2) := ⟨i.val, by omega⟩
  refine ⟨j, le_rfl, by change i.val < N + 1; omega, ?_⟩
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hiR : (i : ℝ) < N := by exact_mod_cast hi
  have hp : 0 < 1 - (i : ℝ) / N := sub_pos.mpr ((div_lt_one hNr).2 hiR)
  have hne : j ≠ (⟨i.val + 1, by have := i.isLt; omega⟩ : Fin (N + 2)) := by
    intro he
    have hv := congrArg Fin.val he
    change i.val = i.val + 1 at hv
    omega
  change 0 < twoPointRow ((i : ℝ) / N) _ j j
  simpa [twoPointRow, hne] using hp

theorem keep_remove (N : ℕ) (hN : 0 < N) : CanKeepNonfocal (remove N hN) := by
  intro i hi
  have hn : (0 : ℝ) < ↑(N + 1) := by positivity
  by_cases h0 : i.val = 0
  · refine ⟨0, by simp, by simpa using hN, ?_⟩
    have hi0 : i = 0 := Fin.ext (by simpa using h0)
    subst i
    simp [remove, twoPointRow, afterFocalDeath, afterOtherDeath]
  · refine ⟨afterFocalDeath i, Nat.sub_le _ _, ?_, ?_⟩
    · change i.val - 1 < N
      omega
    · have hir : (0 : ℝ) < i := by exact_mod_cast (Nat.pos_of_ne_zero h0)
      have hle : (i : ℝ) ≤ ↑(N + 1) := by exact_mod_cast Nat.le_of_lt_succ i.isLt
      have hcomp : 0 ≤ 1 - (i : ℝ) / ↑(N + 1) := sub_nonneg.mpr ((div_le_one hn).2 hle)
      simp only [remove, twoPointRow, ite_true]
      split_ifs <;> linarith [div_pos hir hn]

/-- Add a prescribed number of copies one at a time by uniform cloning. -/
def growBy (N : ℕ) (hN : 0 < N) : (d : ℕ) → CountMove N (N + d)
  | 0 => hold N
  | d + 1 => compose (growBy N hN d) (clone (N + d) (by omega))

/-- Remove copies one at a time by uniform death until reaching the lower census. -/
def shrinkBy (N : ℕ) (hN : 0 < N) : (d : ℕ) → CountMove (N + d) N
  | 0 => hold N
  | d + 1 => compose (remove (N + d) (by omega)) (shrinkBy N hN d)

theorem keep_growBy (N : ℕ) (hN : 0 < N) (d : ℕ) : CanKeepNonfocal (growBy N hN d) := by
  induction d with
  | zero => exact keep_hold N
  | succ d ih => exact keep_compose ih (keep_clone (N + d) (by omega))

theorem keep_shrinkBy (N : ℕ) (hN : 0 < N) (d : ℕ) : CanKeepNonfocal (shrinkBy N hN d) := by
  induction d with
  | zero => exact keep_hold N
  | succ d ih => exact keep_compose (keep_remove (N + d) (by omega)) ih

/-- Resize monotonically, with the parental pool updated after each single-copy event. -/
def resize {N M : ℕ} (hN : 0 < N) (hM : 0 < M) : CountMove N M :=
  if h : N ≤ M then
    (show N + (M - N) = M by omega) ▸ growBy N hN (M - N)
  else
    (show M + (N - M) = N by omega) ▸
      shrinkBy M hM (N - M)

theorem keep_cast_to {N A B : ℕ} (e : A = B) {K : CountMove N A}
    (h : CanKeepNonfocal K) : CanKeepNonfocal (e ▸ K) := by
  subst B
  exact h

theorem keep_cast_from {A B M : ℕ} (e : A = B) {K : CountMove A M}
    (h : CanKeepNonfocal K) : CanKeepNonfocal (e ▸ K) := by
  subst B
  exact h

theorem keep_resize {N M : ℕ} (hN : 0 < N) (hM : 0 < M) : CanKeepNonfocal (resize hN hM) := by
  unfold resize
  split
  · exact keep_cast_to _ (keep_growBy _ _ _)
  · exact keep_cast_from _ (keep_shrinkBy _ _ _)

/-- At stage boundaries, one step consists of Moran replacement and the atomic resize. -/
def stage {N M : ℕ} (hN : 0 < N) (hM : 0 < M) : CountMove N M :=
  compose (replace N) (resize hN hM)

theorem stage_decrease {N M : ℕ} (hN : 0 < N) (hM : 0 < M) {i : Fin (N + 1)}
    (hi : 0 < i.val) (hi' : i.val < N) :
    ∃ j : Fin (M + 1), j.val < i.val ∧ j.val < M ∧ 0 < (stage hN hM).row i j := by
  let k : Fin (N + 1) := ⟨i.val - 1, by omega⟩
  have hk : k.val < N := by change i.val - 1 < N; omega
  obtain ⟨j, hji, hj, hp⟩ := keep_resize hN hM k hk
  refine ⟨j, ?_, hj, compose_pos _ _ (replacement_down_pos i hi hi') hp⟩
  change j.val ≤ i.val - 1 at hji
  omega

section Schedule

variable {Phase : Type*} [Fintype Phase] [DecidableEq Phase] {N : Phase → ℕ}
  (hN : ∀ a, 0 < N a) (next : Phase → Phase)

def transition (x y : State N) : ℝ :=
  if x ∈ boundary N then if y = x then 1 else 0
  else if hy : y.1 = next x.1 then
    (stage (hN x.1) (hN (next x.1))).row x.2 (hy ▸ y.2)
  else 0

theorem sum_transition_off (f : State N → ℝ) {x : State N} (hx : x ∉ boundary N) :
    (∑ y, transition hN next x y * f y) =
      ∑ j, (stage (hN x.1) (hN (next x.1))).row x.2 j * f ⟨next x.1, j⟩ := by
  rw [Fintype.sum_sigma]
  have hs (b : Phase) :
      (∑ j : Fin (N b + 1), transition hN next x ⟨b, j⟩ * f ⟨b, j⟩) =
      if b = next x.1 then
        ∑ j, (stage (hN x.1) (hN (next x.1))).row x.2 j * f ⟨next x.1, j⟩
      else 0 := by
    by_cases h : b = next x.1
    · subst b
      simp [transition, hx]
    · simp [transition, hx, h]
  simp_rw [hs]
  simp

def chain : FinChain (State N) where
  P := transition hN next
  nonneg x y := by
    unfold transition
    split_ifs <;> first | positivity | exact CountMove.nonneg _ _ _
  row_sum x := by
    by_cases hx : x ∈ boundary N
    · simp [transition, hx, eq_comm]
    · simpa only [mul_one, CountMove.sum_row] using sum_transition_off hN next (fun _ => 1) hx

theorem boundary_absorbing : (chain hN next).IsAbsorbingSet (boundary N) := by
  intro x hx
  change transition hN next x x = 1
  simp [transition, hx]

theorem frequency_harmonic : (chain hN next).IsHarmonic frequency := by
  funext x
  by_cases hx : x ∈ boundary N
  · simpa only [FinChain.expectN_one] using (boundary_absorbing hN next x hx).expectN_apply 1 frequency
  · rw [FinChain.expect_apply]
    change (∑ y, transition hN next x y * frequency y) = frequency x
    rw [sum_transition_off hN next frequency hx]
    exact CountMove.frequency_mean _ _

theorem reaches_boundary : (chain hN next).Reaches (boundary N) := by
  have hreach (n : ℕ) (x : State N) (hn : x.2.val = n) :
      ∃ t, ∃ z ∈ boundary N, 0 < (chain hN next).stepN t x z := by
    induction n using Nat.strong_induction_on generalizing x with
    | h n ih =>
      by_cases hx : x ∈ boundary N
      · exact ⟨0, x, hx, by simp [FinChain.stepN_zero]⟩
      · have hi' : x.2.val < N x.1 := by
          apply lt_of_le_of_ne (Nat.le_of_lt_succ x.2.isLt)
          intro he
          have hf : x.2 = Fin.last (N x.1) := Fin.ext (by simpa using he)
          exact hx (mem_union_left _ (by simp [fixed, hf]))
        have hi : 0 < x.2.val := by
          apply Nat.pos_of_ne_zero
          intro he
          have hl : x.2 = 0 := Fin.ext (by simpa using he)
          exact hx (mem_union_right _ (by simp [lost, hl]))
        obtain ⟨j, hdec, _, hp⟩ := stage_decrease (hN x.1) (hN (next x.1)) hi hi'
        let y : State N := ⟨next x.1, j⟩
        have hy : 0 < (chain hN next).P x y := by
          simpa [chain, transition, hx, y] using hp
        obtain ⟨t, z, hz, hstep⟩ := ih j.val (hdec.trans_eq hn) y rfl
        refine ⟨1 + t, z, hz, ?_⟩
        rw [FinChain.stepN_add_apply, FinChain.stepN_one]
        exact (mul_pos hy hstep).trans_le
          (single_le_sum (fun w _ => mul_nonneg ((chain hN next).nonneg x w)
            ((chain hN next).stepN_nonneg t w z)) (mem_univ y))
  intro x
  exact hreach x.2.val x rfl

theorem fixed_absorbing : (chain hN next).IsAbsorbingSet (fixed N) :=
  fun y hy => boundary_absorbing hN next y (mem_union_left _ hy)

theorem lost_absorbing : (chain hN next).IsAbsorbingSet (lost N) :=
  fun y hy => boundary_absorbing hN next y (mem_union_right _ hy)

omit [DecidableEq Phase] in
private theorem endpoints_disjoint (hpos : ∀ a, 0 < N a) : Disjoint (fixed N) (lost N) := by
  rw [disjoint_left]
  intro y hy hz
  have hy' : y.2 = Fin.last (N y.1) := (mem_filter.mp hy).2
  have hz' : y.2 = 0 := (mem_filter.mp hz).2
  have hn : 0 = N y.1 := by simpa using congrArg Fin.val (hz'.symm.trans hy')
  exact (hpos y.1).ne' hn.symm

/-- The finite first-step system has a unique solution with the stated boundary values. -/
theorem fixation_spec : FixationProbSpec (chain hN next) (fixed N) (lost N) :=
  finchain_fixation_prob (fixed_absorbing hN next) (lost_absorbing hN next)
    (endpoints_disjoint hN) (reaches_boundary hN next)

/-- Neutral fixation from any phase and count in the finite schedule. -/
theorem fixation_probability (x : State N) :
    ((chain hN next).pathLaw x).real {ω | ∃ t, ω t ∈ fixed N} = frequency x := by
  refine FinChain.pathLaw_enter_eq_of_harmonicOff
    (fixed_absorbing hN next).isClosedSet (lost_absorbing hN next).isClosedSet (endpoints_disjoint hN)
    (reaches_boundary hN next) (fun y _ => congrFun (frequency_harmonic hN next) y) ?_ ?_ x
  · intro y hy
    exact (IslandFixation.frequency_eq_one (hN y.1) y.2).2 (mem_filter.mp hy).2
  · intro y hy
    have hzero : y.2 = 0 := (mem_filter.mp hy).2
    simp [frequency, IslandFixation.frequency, hzero]

end Schedule

/-- The first-step uniqueness statement for a fixed positive periodic census. -/
theorem periodic_fixation_spec {k : ℕ} (N : Fin (k + 1) → ℕ) (hN : ∀ a, 0 < N a) :
    FixationProbSpec (chain hN (fun a => a + 1)) (fixed N) (lost N) :=
  fixation_spec hN (fun a => a + 1)

/-- A fixed positive periodic census, advancing by one phase modulo the cycle length. -/
theorem periodic_fixation_probability {k : ℕ} (N : Fin (k + 1) → ℕ)
    (hN : ∀ a, 0 < N a) (x : State N) :
    ((chain hN (fun a => a + 1)).pathLaw x).real {ω | ∃ t, ω t ∈ fixed N} = frequency x :=
  fixation_probability hN (fun a => a + 1) x

end Rhone.MarkovChain.PeriodicAtomicMoranFixation
