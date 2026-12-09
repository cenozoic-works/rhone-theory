/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.PeriodicMoranCycleSpectrum

/-! # Pair nonidentity along a neutral Moran cycle with Wright–Fisher redraws -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain.PeriodicMoranCycleNonidentity

open Finset EffectiveSpectrum

/-- Probability that two independent samples from a census have different labels. -/
def copyDeficit (M : ℕ) : ℝ := 1 - 1 / (M : ℝ)

private theorem copyDeficit_pos {M : ℕ} (hM : 2 ≤ M) : 0 < copyDeficit M := by
  have hm : (2 : ℝ) ≤ M := by exact_mod_cast hM
  exact sub_pos.mpr ((div_lt_one (by linarith)).2 (by linarith))

def pairScale (distinct : Bool) (M : ℕ) : ℝ :=
  if distinct then 2 * (copyDeficit M)⁻¹ else 2

/-- Pair nonidentity of a biallelic count, with the observation conditioned on distinct labels
when requested. The conditioning is used only at censuses of at least two copies. -/
def pairNonidentity (distinct : Bool) (M i : ℕ) : ℝ :=
  pairScale distinct M * Hfun M i

private theorem distinct_scale_mul_deficit {M : ℕ} (hM : 2 ≤ M) :
    pairScale true M * copyDeficit M = 2 := by
  change (2 * (copyDeficit M)⁻¹) * copyDeficit M = 2
  rw [mul_assoc, inv_mul_cancel₀ (copyDeficit_pos hM).ne', mul_one]

theorem moran_pair_nonidentity (distinct : Bool) (M i : ℕ) (hi : i ≤ M) :
    moranOp M (pairNonidentity distinct M) i =
      (1 - 2 / (M : ℝ) ^ 2) * pairNonidentity distinct M i := by
  unfold pairNonidentity
  rw [(moranOp_good M).smul (pairScale distinct M) (Hfun M) i hi, moranOp_Hfun M i hi]
  ring

theorem redraw_with_replacement {M N i : ℕ} (hN : 0 < N) (hi : i ≤ M) :
    wfOp M N (pairNonidentity false N) i = copyDeficit N * pairNonidentity false M i := by
  unfold pairNonidentity
  rw [(wfOp_good M N).smul (pairScale false N) (Hfun N) i hi, wfOp_Hfun M N hN i hi]
  change 2 * ((1 - 1 / (N : ℝ)) * Hfun M i) =
    (1 - 1 / (N : ℝ)) * (2 * Hfun M i)
  ring

theorem redraw_distinct {M N i : ℕ} (hM : 2 ≤ M) (hN : 2 ≤ N) (hi : i ≤ M) :
    wfOp M N (pairNonidentity true N) i = copyDeficit M * pairNonidentity true M i := by
  unfold pairNonidentity
  rw [(wfOp_good M N).smul (pairScale true N) (Hfun N) i hi,
    wfOp_Hfun M N (by omega) i hi]
  change pairScale true N * (copyDeficit N * Hfun M i) = _
  rw [← mul_assoc, distinct_scale_mul_deficit hN, ← mul_assoc,
    mul_comm (copyDeficit M), distinct_scale_mul_deficit hM]

theorem redraw_two_three :
    wfOp 2 3 (pairNonidentity true 3) 1 = 1 / 2 ∧
      wfOp 2 3 (pairNonidentity false 3) 1 = (2 / 3) * pairNonidentity false 2 1 := by
  rw [redraw_distinct (M := 2) (N := 3) (i := 1) (by decide) (by decide) (by decide),
      redraw_with_replacement (M := 2) (N := 3) (i := 1) (by decide) (by decide)]
  norm_num [copyDeficit, pairNonidentity, pairScale, Hfun]

theorem stage_pair_nonidentity (M k : ℕ → ℕ) (j i : ℕ) (hM : ∀ j, 2 ≤ M j)
    (hi : i ≤ M j) :
    stageOp M k j (pairNonidentity false (M (j + 1))) i =
        ((1 - 2 / (M j : ℝ)^2) ^ k j * copyDeficit (M (j + 1))) *
          pairNonidentity false (M j) i ∧
      stageOp M k j (pairNonidentity true (M (j + 1))) i =
        ((1 - 2 / (M j : ℝ)^2) ^ k j * copyDeficit (M j)) * pairNonidentity true (M j) i := by
  have hp : 0 < M (j + 1) := by have := hM (j + 1); omega
  have hs := stageOp_Hfun M k j hp i hi
  constructor
  · unfold pairNonidentity
    rw [(stageOp_good M k j).smul (pairScale false (M (j + 1))) (Hfun (M (j + 1))) i hi, hs]
    let A := (1 - 2 / (M j : ℝ)^2) ^ k j
    change 2 * ((A * copyDeficit (M (j + 1))) * Hfun (M j) i) =
      (A * copyDeficit (M (j + 1))) * (2 * Hfun (M j) i)
    ring
  · unfold pairNonidentity
    rw [(stageOp_good M k j).smul (pairScale true (M (j + 1))) (Hfun (M (j + 1))) i hi, hs]
    let A := (1 - 2 / (M j : ℝ)^2) ^ k j
    change pairScale true (M (j + 1)) * ((A * copyDeficit (M (j + 1))) * Hfun (M j) i) =
      (A * copyDeficit (M j)) * (pairScale true (M j) * Hfun (M j) i)
    calc
      _ = A * ((pairScale true (M (j + 1)) * copyDeficit (M (j + 1))) * Hfun (M j) i) := by ring
      _ = A * (2 * Hfun (M j) i) := by rw [distinct_scale_mul_deficit (hM (j + 1))]
      _ = A * ((pairScale true (M j) * copyDeficit (M j)) * Hfun (M j) i) := by
        rw [distinct_scale_mul_deficit (hM j)]
      _ = _ := by ring

private theorem endpoint_product (f : ℕ → ℝ) (m : ℕ) :
    (∏ j ∈ range m, f (j + 1)) * f 0 = (∏ j ∈ range m, f j) * f m := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [prod_range_succ]
    calc
      _ = ((∏ j ∈ range m, f (j + 1)) * f 0) * f (m + 1) := by ring
      _ = ((∏ j ∈ range m, f j) * f m) * f (m + 1) := by rw [ih]
      _ = _ := rfl

theorem cycle_parent_product (M k : ℕ → ℕ) (m : ℕ)
    (hM : 2 ≤ M 0) (hclose : M m = M 0) :
    cycleMult M k m =
      ∏ j ∈ range m, (1 - 2 / (M j : ℝ)^2) ^ k j * copyDeficit (M j) := by
  have he := endpoint_product (fun j => copyDeficit (M j)) m
  simp only [hclose] at he
  have hp := mul_right_cancel₀ (copyDeficit_pos hM).ne' he
  unfold cycleMult
  change (∏ j ∈ range m, (1 - 2 / (M j : ℝ)^2) ^ k j * copyDeficit (M (j + 1))) = _
  rw [prod_mul_distrib, prod_mul_distrib, hp]

theorem cycle_pair_nonidentity (distinct : Bool) (M k : ℕ → ℕ) (m i : ℕ)
    (hM : ∀ j, 2 ≤ M j) (hclose : M m = M 0) (hi : i ≤ M 0) :
    cycleOp M k m (pairNonidentity distinct (M m)) i =
      cycleMult M k m * pairNonidentity distinct (M 0) i := by
  have hp (j) : 0 < M j := by have := hM j; omega
  unfold pairNonidentity
  rw [(cycleOp_good M k m).smul (pairScale distinct (M m)) (Hfun (M m)) i hi,
    cycle_Hfun M k hp m i hi, hclose]
  ring

theorem cycle_clock_matching (M k : ℕ → ℕ) {m : ℕ} (hm : 0 < m)
    (hM : ∀ j, 2 ≤ M j) :
    let L := cycleMult M k m
    let T := cycleSteps k m
    0 < cycleNe L T ∧ (1 - 1 / cycleNe L T) ^ T = L ∧
      0 < cycleNe L m ∧ (1 - 1 / cycleNe L m) ^ m = L := by
  intro L T
  obtain ⟨h0, h1⟩ := cycleMult_pos_lt_one M k hm hM
  have hpos (n : ℕ) (hn : 0 < n) : 0 < cycleNe L n := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    exact one_div_pos.mpr (sub_pos.mpr (Real.rpow_lt_one h0.le h1 (one_div_pos.mpr hn')))
  have hT : T ≠ 0 := cycleSteps_pos k hm
  exact ⟨hpos T (Nat.pos_of_ne_zero hT), cycleNe_spec h0.le hT,
    hpos m hm, cycleNe_spec h0.le hm.ne'⟩

theorem cannings_moran_pair_nonidentity (distinct : Bool) {N : ℕ} (hN : 0 < N)
    (i : Fin (N + 1)) :
    (moranModel N hN).countKernel.expect (fun j => pairNonidentity distinct N j.val) i =
      (1 - 2 / (N : ℝ)^2) * pairNonidentity distinct N i.val := by
  rw [← moran_redraw_cannings_event_expectation N hN _ i]
  exact moran_pair_nonidentity distinct N i.val (Nat.le_of_lt_succ i.isLt)

end Rhone.MarkovChain.PeriodicMoranCycleNonidentity
