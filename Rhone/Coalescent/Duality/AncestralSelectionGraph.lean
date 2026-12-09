/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.Structured.IslandWrightFisherFactorialDuality
public import Rhone.Coalescent.Structured.IslandMoranFactorialDuality
public import Rhone.Coalescent.WrightFisherMomentDuality
public import Rhone.Diffusion.GeneratorC2
public import Rhone.Diffusion.WrightFisher.Selection.MutationDuality
public import Rhone.MarkovChain.Duality
public import Rhone.MarkovChain.RateChain

/-! # Finite and generator selection dualities (tournament WF, Moran ASG, diffusion ASG) -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent

open Finset Matrix MarkovChain

def ffH (M : ℕ) : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ := fun b n => hh M b n

/-! ## Finite potential-parent (tournament) Wright–Fisher selection -/

def wfTournProb (M : ℕ) (s : ℝ) (b : Fin (M + 1)) : ℝ :=
  (1 - s) * (((b : ℕ) : ℝ) / (M : ℝ)) + s * (((b : ℕ) : ℝ) / (M : ℝ)) ^ 2

theorem wfTournProb_bounds {M : ℕ} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (b : Fin (M + 1)) :
    0 ≤ wfTournProb M s b ∧ wfTournProb M s b ≤ 1 := by
  set x : ℝ := ((b : ℕ) : ℝ) / (M : ℝ)
  have hx0 : 0 ≤ x := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hx1 : x ≤ 1 := by
    by_cases hM : M = 0
    · subst hM; simp [x]
    · exact div_le_one_of_le₀ (by exact_mod_cast Nat.lt_succ_iff.mp b.2) (Nat.cast_nonneg _)
  have hsq : x ^ 2 ≤ x := by nlinarith
  have hsq0 : 0 ≤ x ^ 2 := sq_nonneg x
  constructor
  · change 0 ≤ (1 - s) * x + s * x ^ 2
    nlinarith
  · change (1 - s) * x + s * x ^ 2 ≤ 1
    nlinarith

def wfTournP (M : ℕ) (s : ℝ) : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ :=
  fun b j => binomPmf M (wfTournProb M s b) j

def wfTournQ (M : ℕ) (s : ℝ) : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ :=
  fun n k => ∑ j ∈ range ((n : ℕ) + 1), binomPmf n s j * stirlingCoal M ((n : ℕ) + j) k

theorem binomPmf_nonneg {N : ℕ} {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (r : ℕ) :
    0 ≤ binomPmf N y r :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hy0 _))
    (pow_nonneg (sub_nonneg.mpr hy1) _)

theorem sum_range_binomPmf (N : ℕ) (y : ℝ) :
    ∑ r ∈ range (N + 1), binomPmf N y r = 1 := by
  have h := (add_pow y (1 - y) N).symm
  simp only [add_sub_cancel, one_pow] at h
  exact (Finset.sum_congr rfl fun r _ => by unfold binomPmf; ring).trans h

theorem stirlingCoal_nonneg (M d r : ℕ) : 0 ≤ stirlingCoal M d r :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (pow_nonneg (Nat.cast_nonneg _) _)

theorem sum_stirlingCoal_eq_one {M : ℕ} (hM : 0 < M) (d : ℕ) :
    ∑ r : Fin (M + 1), stirlingCoal M d r = 1 := by
  have h1 : ∀ r : Fin (M + 1), stirlingCoal M d r = stirlingCoal M d r * hh M M r := by
    intro r
    have hNr : (M.descFactorial r : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.descFactorial_pos.mpr (Nat.lt_succ_iff.mp r.2)).ne'
    simp [hh, div_self hNr]
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [Finset.sum_congr rfl fun r _ => h1 r, deme_identity M d M le_rfl, div_self hM0, one_pow]

def wfTournChain (M : ℕ) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : FinChain (Fin (M + 1)) where
  P := wfTournP M s
  nonneg b j := binomPmf_nonneg (wfTournProb_bounds hs0 hs1 b).1
    (wfTournProb_bounds hs0 hs1 b).2 j
  row_sum b := by
    simp only [wfTournP]
    rw [Fin.sum_univ_eq_sum_range (fun j => binomPmf M (wfTournProb M s b) j) (M + 1)]
    exact sum_range_binomPmf M (wfTournProb M s b)

def wfTournDualChain (M : ℕ) (hM : 0 < M) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    FinChain (Fin (M + 1)) where
  P := wfTournQ M s
  nonneg n k := Finset.sum_nonneg fun j _ =>
    mul_nonneg (binomPmf_nonneg hs0 hs1 j) (stirlingCoal_nonneg M _ k)
  row_sum n := by
    simp only [wfTournQ]
    rw [Finset.sum_comm]
    have h1 : ∀ j ∈ range ((n : ℕ) + 1),
        ∑ k : Fin (M + 1), binomPmf n s j * stirlingCoal M ((n : ℕ) + j) k =
          binomPmf n s j := fun j _ => by
      rw [← Finset.mul_sum, sum_stirlingCoal_eq_one hM, mul_one]
    rw [Finset.sum_congr rfl h1]
    exact sum_range_binomPmf n s

theorem wfTourn_step_duality (M : ℕ) (s : ℝ) :
    wfTournP M s * ffH M = ffH M * (wfTournQ M s).transpose := by
  ext b n
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hL : ∑ j : Fin (M + 1), wfTournP M s b j * ffH M j n = wfTournProb M s b ^ (n : ℕ) :=
    fwd_deme M n (wfTournProb M s b) (Nat.lt_succ_iff.mp n.2)
  have hR : ∑ k : Fin (M + 1), ffH M b k * (wfTournQ M s).transpose k n =
      wfTournProb M s b ^ (n : ℕ) := by
    simp only [Matrix.transpose_apply, ffH, wfTournQ, Finset.mul_sum]
    rw [Finset.sum_comm]
    have h1 : ∀ j ∈ range ((n : ℕ) + 1),
        ∑ k : Fin (M + 1), hh M b k * (binomPmf n s j * stirlingCoal M ((n : ℕ) + j) k) =
          binomPmf n s j * (((b : ℕ) : ℝ) / (M : ℝ)) ^ ((n : ℕ) + j) := by
      intro j _
      have hpull : (∑ k : Fin (M + 1),
          hh M b k * (binomPmf n s j * stirlingCoal M ((n : ℕ) + j) k)) =
          binomPmf n s j * ∑ k : Fin (M + 1), stirlingCoal M ((n : ℕ) + j) k * hh M b k := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [hpull, deme_identity M ((n : ℕ) + j) b (Nat.lt_succ_iff.mp b.2)]
    rw [Finset.sum_congr rfl h1]
    unfold wfTournProb
    rw [add_comm ((1 - s) * _), add_pow]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjn : j ≤ (n : ℕ) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    unfold binomPmf
    rw [mul_pow, mul_pow, ← pow_mul]
    have hexp : (((b : ℕ) : ℝ) / (M : ℝ)) ^ ((n : ℕ) + j) =
        (((b : ℕ) : ℝ) / (M : ℝ)) ^ (2 * j) * (((b : ℕ) : ℝ) / (M : ℝ)) ^ ((n : ℕ) - j) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hexp]
    ring
  rw [hL, hR]

theorem wfTourn_momentDuality (M : ℕ) (hM : 0 < M) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (wfTournChain M s hs0 hs1).MomentDuality (wfTournDualChain M hM s hs0 hs1) (ffH M) :=
  FinChain.MomentDuality.of_step (wfTourn_step_duality M s)

/-- Source: gonzalez_casanova_spano2018, Prop. 2.9, eq. (17), p. 15. -/
theorem duality_pairs_wf_haploid_selection_discrete (M : ℕ) (hM : 0 < M) (s : ℝ)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (t : ℕ) (b n : Fin (M + 1)) :
    (wfTournChain M s hs0 hs1).expectN t (fun j => hh M j n) b =
      (wfTournDualChain M hM s hs0 hs1).expectN t (fun k => hh M b k) n :=
  (wfTourn_momentDuality M hM s hs0 hs1).expectN_eq t b n

/-- Source: gonzalez_casanova_spano2018, Prop. 2.9, eq. (17), p. 15. -/
theorem duality_pairs_wf_diploid_selection_discrete (N : ℕ) (hN : 0 < N) (s : ℝ)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (t : ℕ) (b n : Fin (2 * N + 1)) :
    (wfTournChain (2 * N) s hs0 hs1).expectN t (fun j => hh (2 * N) j n) b =
      (wfTournDualChain (2 * N) (by omega) s hs0 hs1).expectN t (fun k => hh (2 * N) b k) n :=
  (wfTourn_momentDuality (2 * N) (by omega) s hs0 hs1).expectN_eq t b n

/-- Source: gonzalez_casanova_spano2018, Prop. 2.9, eq. (17), p. 15. -/
theorem duality_pairs_cannings_selection_discrete (M : ℕ) (hM : 0 < M) (s : ℝ)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (t : ℕ) (b n : Fin (M + 1)) :
    (wfTournChain M s hs0 hs1).expectN t (fun j => hh M j n) b =
      (wfTournDualChain M hM s hs0 hs1).expectN t (fun k => hh M b k) n :=
  duality_pairs_wf_haploid_selection_discrete M hM s hs0 hs1 t b n

theorem wfTournQ_3_half_row1 :
    wfTournQ 3 (1 / 2) (1 : Fin 4) (0 : Fin 4) = 0 ∧
    wfTournQ 3 (1 / 2) (1 : Fin 4) (1 : Fin 4) = 2 / 3 ∧
    wfTournQ 3 (1 / 2) (1 : Fin 4) (2 : Fin 4) = 1 / 3 ∧
    wfTournQ 3 (1 / 2) (1 : Fin 4) (3 : Fin 4) = 0 := by
  have hs10 : Nat.stirlingSecond 1 0 = 0 := rfl
  have hs11 : Nat.stirlingSecond 1 1 = 1 := rfl
  have hs12 : Nat.stirlingSecond 1 2 = 0 := rfl
  have hs13 : Nat.stirlingSecond 1 3 = 0 := rfl
  have hs20 : Nat.stirlingSecond 2 0 = 0 := rfl
  have hs21 : Nat.stirlingSecond 2 1 = 1 := rfl
  have hs22 : Nat.stirlingSecond 2 2 = 1 := rfl
  have hs23 : Nat.stirlingSecond 2 3 = 0 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · change ∑ j ∈ range 2, binomPmf 1 (1 / 2) j * stirlingCoal 3 (1 + j) 0 = 0
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    unfold binomPmf stirlingCoal
    rw [hs10, hs20]
    norm_num [Nat.choose, Nat.descFactorial]
  · change ∑ j ∈ range 2, binomPmf 1 (1 / 2) j * stirlingCoal 3 (1 + j) 1 = 2 / 3
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    unfold binomPmf stirlingCoal
    rw [hs11, hs21]
    norm_num [Nat.choose, Nat.descFactorial]
  · change ∑ j ∈ range 2, binomPmf 1 (1 / 2) j * stirlingCoal 3 (1 + j) 2 = 1 / 3
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    unfold binomPmf stirlingCoal
    rw [hs12, hs22]
    norm_num [Nat.choose, Nat.descFactorial]
  · change ∑ j ∈ range 2, binomPmf 1 (1 / 2) j * stirlingCoal 3 (1 + j) 3 = 0
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    unfold binomPmf stirlingCoal
    rw [hs13, hs23]
    norm_num [Nat.choose, Nat.descFactorial]

/-- Witness: M = 3, s = 1/2, b = 1, n = 1 gives 2/9 ≠ 7/27. -/
theorem tournament_power_form_false :
    ¬ (wfTournP 3 (1 / 2) * powerDual 3 =
      powerDual 3 * (wfTournQ 3 (1 / 2)).transpose) := by
  intro h
  have h1 := congrFun (congrFun h (1 : Fin 4)) (1 : Fin 4)
  have hL : (wfTournP 3 (1 / 2) * powerDual 3) (1 : Fin 4) (1 : Fin 4) = 2 / 9 := by
    rw [Matrix.mul_apply]
    have hp : ∀ j : Fin 4, powerDual 3 j (1 : Fin 4) = hh 3 j 1 := fun j => by
      simp [powerDual, hh]
    simp only [wfTournP, hp]
    rw [fwd_deme 3 1 (wfTournProb 3 (1 / 2) (1 : Fin 4)) (by omega)]
    change ((1 - 1 / 2 : ℝ) * ((1 : ℕ) / (3 : ℝ)) +
      (1 / 2 : ℝ) * ((1 : ℕ) / (3 : ℝ)) ^ 2) ^ 1 = 2 / 9
    norm_num
  have hR : (powerDual 3 * (wfTournQ 3 (1 / 2)).transpose) (1 : Fin 4) (1 : Fin 4) = 7 / 27 := by
    obtain ⟨q0, q1, q2, q3⟩ := wfTournQ_3_half_row1
    rw [Matrix.mul_apply]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.transpose_apply]
    change powerDual 3 (1 : Fin 4) (0 : Fin 4) * wfTournQ 3 (1 / 2) (1 : Fin 4) (0 : Fin 4) +
      (powerDual 3 (1 : Fin 4) (1 : Fin 4) * wfTournQ 3 (1 / 2) (1 : Fin 4) (1 : Fin 4) +
      (powerDual 3 (1 : Fin 4) (2 : Fin 4) * wfTournQ 3 (1 / 2) (1 : Fin 4) (2 : Fin 4) +
      (powerDual 3 (1 : Fin 4) (3 : Fin 4) * wfTournQ 3 (1 / 2) (1 : Fin 4) (3 : Fin 4) + 0))) =
      7 / 27
    rw [q0, q1, q2, q3]
    norm_num [powerDual]
  rw [hL, hR] at h1
  norm_num at h1

def wfTournFavP (M : ℕ) (s : ℝ) : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ :=
  fun a a' => wfTournP M s ⟨M - (a : ℕ), by omega⟩ ⟨M - (a' : ℕ), by omega⟩

/-- Witness: M = 3, s = 1/2, a = 1, n = 1 gives 4/9 ≠ 2/9. -/
theorem tournament_favoured_count_false :
    ¬ (wfTournFavP 3 (1 / 2) * ffH 3 = ffH 3 * (wfTournQ 3 (1 / 2)).transpose) := by
  intro h
  have h1 := congrFun (congrFun h (1 : Fin 4)) (1 : Fin 4)
  have hL : (wfTournFavP 3 (1 / 2) * ffH 3) (1 : Fin 4) (1 : Fin 4) = 4 / 9 := by
    rw [Matrix.mul_apply]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    change binomPmf 3 (wfTournProb 3 (1 / 2) (2 : Fin 4)) 3 * hh 3 0 1 +
      (binomPmf 3 (wfTournProb 3 (1 / 2) (2 : Fin 4)) 2 * hh 3 1 1 +
      (binomPmf 3 (wfTournProb 3 (1 / 2) (2 : Fin 4)) 1 * hh 3 2 1 +
      (binomPmf 3 (wfTournProb 3 (1 / 2) (2 : Fin 4)) 0 * hh 3 3 1 + 0))) = 4 / 9
    have hp : wfTournProb 3 (1 / 2) (2 : Fin 4) = 5 / 9 := by
      change (1 - 1 / 2 : ℝ) * ((2 : ℕ) / (3 : ℝ)) +
        (1 / 2 : ℝ) * ((2 : ℕ) / (3 : ℝ)) ^ 2 = 5 / 9
      norm_num
    rw [hp]
    unfold binomPmf hh
    norm_num [Nat.choose, Nat.descFactorial]
  have hR : (ffH 3 * (wfTournQ 3 (1 / 2)).transpose) (1 : Fin 4) (1 : Fin 4) = 2 / 9 := by
    obtain ⟨q0, q1, q2, q3⟩ := wfTournQ_3_half_row1
    rw [Matrix.mul_apply]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.transpose_apply]
    change ffH 3 (1 : Fin 4) (0 : Fin 4) * wfTournQ 3 (1 / 2) (1 : Fin 4) (0 : Fin 4) +
      (ffH 3 (1 : Fin 4) (1 : Fin 4) * wfTournQ 3 (1 / 2) (1 : Fin 4) (1 : Fin 4) +
      (ffH 3 (1 : Fin 4) (2 : Fin 4) * wfTournQ 3 (1 / 2) (1 : Fin 4) (2 : Fin 4) +
      (ffH 3 (1 : Fin 4) (3 : Fin 4) * wfTournQ 3 (1 / 2) (1 : Fin 4) (3 : Fin 4) + 0))) =
      2 / 9
    rw [q0, q1, q2, q3]
    norm_num [ffH, hh, Nat.descFactorial]
  rw [hL, hR] at h1
  norm_num at h1

/-! ## Finite Moran ancestral selection graph (ASG) duality -/

def stepUp (M : ℕ) (x : Fin (M + 1)) : Fin (M + 1) := ⟨min ((x : ℕ) + 1) M, by omega⟩

def stepDn (M : ℕ) (x : Fin (M + 1)) : Fin (M + 1) := ⟨(x : ℕ) - 1, by omega⟩

def moranSelShift (M : ℕ) : Bool → Fin (M + 1) → Fin (M + 1)
  | true => stepUp M
  | false => stepDn M

def moranSelRate (M : ℕ) (s : ℝ) : Bool → Fin (M + 1) → ℝ
  | true => fun b => ((b : ℕ) : ℝ) * ((M : ℝ) - (b : ℕ)) / (M : ℝ)
  | false => fun b => (1 + s) * (((b : ℕ) : ℝ) * ((M : ℝ) - (b : ℕ)) / (M : ℝ))

def moranSelDualRate (M : ℕ) (s : ℝ) : Bool → Fin (M + 1) → ℝ
  | true => fun k => s * (((k : ℕ) : ℝ) * ((M : ℝ) - (k : ℕ)) / (M : ℝ))
  | false => fun k => ((k : ℕ) : ℝ) * (((k : ℕ) : ℝ) - 1) / (M : ℝ)

theorem moranSelRate_nonneg (M : ℕ) (s : ℝ) (hs : 0 ≤ s) (e : Bool) (b : Fin (M + 1)) :
    0 ≤ moranSelRate M s e b := by
  have hb : (0 : ℝ) ≤ (M : ℝ) - (b : ℕ) := by
    have : ((b : ℕ) : ℝ) ≤ M := by exact_mod_cast Nat.lt_succ_iff.mp b.2
    linarith
  have hbase : 0 ≤ ((b : ℕ) : ℝ) * ((M : ℝ) - (b : ℕ)) / (M : ℝ) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) hb) (Nat.cast_nonneg _)
  cases e with
  | true => exact hbase
  | false => exact mul_nonneg (by linarith) hbase

theorem moranSelDualRate_nonneg (M : ℕ) (s : ℝ) (hs : 0 ≤ s) (e : Bool) (k : Fin (M + 1)) :
    0 ≤ moranSelDualRate M s e k := by
  cases e with
  | true =>
    have hk : (0 : ℝ) ≤ (M : ℝ) - (k : ℕ) := by
      have : ((k : ℕ) : ℝ) ≤ M := by exact_mod_cast Nat.lt_succ_iff.mp k.2
      linarith
    exact mul_nonneg hs (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hk) (Nat.cast_nonneg _))
  | false =>
    refine div_nonneg ?_ (Nat.cast_nonneg _)
    rcases Nat.eq_zero_or_pos (k : ℕ) with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ ((k : ℕ) : ℝ) := by exact_mod_cast h
      exact mul_nonneg (Nat.cast_nonneg _) (by linarith)

def moranSelChain (M : ℕ) (s : ℝ) (hs : 0 ≤ s) : RateChain (Fin (M + 1)) :=
  jumpRateChain (moranSelRate M s) (moranSelShift M) (moranSelRate_nonneg M s hs)

def moranSelDualChain (M : ℕ) (s : ℝ) (hs : 0 ≤ s) : RateChain (Fin (M + 1)) :=
  jumpRateChain (moranSelDualRate M s) (moranSelShift M) (moranSelDualRate_nonneg M s hs)

theorem ffR_sel_diff (x : ℝ) (k : ℕ) :
    x * (ffR (x - 1) k - ffR x k) = -(k : ℝ) * ffR x k := by
  cases k with
  | zero => simp [ffR]
  | succ m =>
    have h1 := ffR_delta' x m
    have h2 := ffR_succ' x m
    have h1' : ffR (x - 1) (m + 1) - ffR x (m + 1) = -(((m : ℝ) + 1) * ffR (x - 1) m) := by
      linarith
    rw [h1', show x * -(((m : ℝ) + 1) * ffR (x - 1) m) =
        -(((m : ℝ) + 1) * (x * ffR (x - 1) m)) by ring, ← h2]
    push_cast
    ring

theorem sel_nat (M b k : ℕ) (hb : b ≤ M) (hk : k ≤ M) :
    ((b : ℝ) * ((M : ℝ) - b) / M) * (hh M (b - 1) k - hh M b k) =
      ((k : ℝ) * ((M : ℝ) - k) / M) * (hh M b (min (k + 1) M) - hh M b k) := by
  have hL : ((b : ℝ) * ((M : ℝ) - b) / M) * (hh M (b - 1) k - hh M b k) =
      -((k : ℝ) * ((M : ℝ) - b) / M) * hh M b k := by
    have e1 : ((b : ℝ) * ((M : ℝ) - b) / M) * (hh M (b - 1) k - hh M b k) =
        ((M : ℝ) - b) / M * ((b : ℝ) * hh M (b - 1) k - (b : ℝ) * hh M b k) := by ring
    rw [e1, sat_dn M b k, hh_eq M b k]
    have e2 : (b : ℝ) * (ffR ((b : ℝ) - 1) k / ffR M k) - (b : ℝ) * (ffR b k / ffR M k) =
        ((b : ℝ) * (ffR ((b : ℝ) - 1) k - ffR b k)) / ffR M k := by ring
    rw [e2, ffR_sel_diff (b : ℝ) k]
    ring
  have hR : ((k : ℝ) * ((M : ℝ) - k) / M) * (hh M b (min (k + 1) M) - hh M b k) =
      -((k : ℝ) * ((M : ℝ) - b) / M) * hh M b k := by
    have e1 : ((k : ℝ) * ((M : ℝ) - k) / M) * (hh M b (min (k + 1) M) - hh M b k) =
        (k : ℝ) / M * (((M : ℝ) - k) * hh M b (min (k + 1) M) - ((M : ℝ) - k) * hh M b k) := by
      ring
    rw [e1, sat_mig M b k hb hk]
    ring
  rw [hL, hR]

theorem moranSel_intertwine (M : ℕ) (s : ℝ) :
    jumpQ (moranSelRate M s) (moranSelShift M) * ffH M =
      ffH M * (jumpQ (moranSelDualRate M s) (moranSelShift M)).transpose := by
  ext b k
  have hL : (jumpQ (moranSelRate M s) (moranSelShift M) * ffH M) b k =
      ∑ e : Bool, moranSelRate M s e b * (hh M (moranSelShift M e b) k - hh M b k) := by
    have hmul := jumpQ_mulVec (moranSelRate M s) (moranSelShift M) (fun b' => ffH M b' k) b
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, ffH] using hmul
  have hR : (ffH M * (jumpQ (moranSelDualRate M s) (moranSelShift M)).transpose) b k =
      ∑ e : Bool, moranSelDualRate M s e k * (hh M b (moranSelShift M e k) - hh M b k) := by
    have hmul := jumpQ_mulVec (moranSelDualRate M s) (moranSelShift M) (fun k' => ffH M b k') k
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, ffH, mul_comm] using hmul
  rw [hL, hR]
  simp only [Fintype.sum_bool, moranSelRate, moranSelDualRate, moranSelShift, stepUp, stepDn]
  have hw := within_nat M b k (Nat.lt_succ_iff.mp b.2) (Nat.lt_succ_iff.mp k.2)
  have hs := sel_nat M b k (Nat.lt_succ_iff.mp b.2) (Nat.lt_succ_iff.mp k.2)
  linear_combination hw + s * hs

theorem moranSel_momentDuality (M : ℕ) (s : ℝ) (hs : 0 ≤ s) :
    (moranSelChain M s hs).MomentDuality (moranSelDualChain M s hs) (ffH M) :=
  RateChain.MomentDuality.of_generator (moranSel_intertwine M s)

/-- Source: gonzalez_casanova_spano2018, Prop. 2.9, eq. (17); krone_neuhauser1997. -/
theorem duality_pairs_moran_selection_continuous (M : ℕ) (s : ℝ) (hs : 0 ≤ s)
    (t : ℝ) (b k : Fin (M + 1)) :
    ∑ b' : Fin (M + 1), (moranSelChain M s hs).semigroup t b b' * hh M b' k =
      ∑ k' : Fin (M + 1), (moranSelDualChain M s hs).semigroup t k k' * hh M b k' :=
  (moranSel_momentDuality M s hs).semigroup_apply t b k

/-- Source: gonzalez_casanova_spano2018, Prop. 2.9, eq. (17); krone_neuhauser1997. -/
theorem duality_pairs_cannings_selection_continuous (M : ℕ) (s : ℝ) (hs : 0 ≤ s)
    (t : ℝ) (b k : Fin (M + 1)) :
    ∑ b' : Fin (M + 1), (moranSelChain M s hs).semigroup t b b' * hh M b' k =
      ∑ k' : Fin (M + 1), (moranSelDualChain M s hs).semigroup t k k' * hh M b k' :=
  duality_pairs_moran_selection_continuous M s hs t b k

def moranSelNaiveRate (M : ℕ) (s : ℝ) : Bool → Fin (M + 1) → ℝ
  | true => fun k => if (k : ℕ) < M then s * ((k : ℕ) : ℝ) else 0
  | false => fun k => ((k : ℕ) : ℝ) * (((k : ℕ) : ℝ) - 1) / (M : ℝ)

theorem moranSelNaiveRate_nonneg (M : ℕ) (s : ℝ) (hs : 0 ≤ s) (e : Bool) (k : Fin (M + 1)) :
    0 ≤ moranSelNaiveRate M s e k := by
  cases e with
  | true =>
    simp only [moranSelNaiveRate]
    split_ifs
    · exact mul_nonneg hs (Nat.cast_nonneg _)
    · exact le_rfl
  | false => exact moranSelDualRate_nonneg M s hs false k

def moranSelNaiveChain (M : ℕ) (s : ℝ) (hs : 0 ≤ s) : RateChain (Fin (M + 1)) :=
  jumpRateChain (moranSelNaiveRate M s) (moranSelShift M) (moranSelNaiveRate_nonneg M s hs)

theorem ffH_mul_transpose_entry (M : ℕ) (r : Bool → Fin (M + 1) → ℝ) (b k : Fin (M + 1)) :
    (ffH M * (jumpQ r (moranSelShift M)).transpose) b k =
      ∑ e : Bool, r e k * (hh M b (moranSelShift M e k) - hh M b k) := by
  have hmul := jumpQ_mulVec r (moranSelShift M) (fun k' => ffH M b k') k
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, ffH, mul_comm] using hmul

/-- Witness: M = 4, s = 1/2, b = 1, k = 1 gives -3/32 ≠ -1/8. -/
theorem moran_sel_naive_branching_generator_false :
    ¬ (jumpQ (moranSelRate 4 (1 / 2)) (moranSelShift 4) * ffH 4 =
      ffH 4 * (jumpQ (moranSelNaiveRate 4 (1 / 2)) (moranSelShift 4)).transpose) := by
  intro h
  rw [moranSel_intertwine] at h
  have h1 := congrFun (congrFun h (1 : Fin 5)) (1 : Fin 5)
  rw [ffH_mul_transpose_entry, ffH_mul_transpose_entry] at h1
  simp only [Fintype.sum_bool] at h1
  change (1 / 2 : ℝ) * (((1 : ℕ) : ℝ) * ((4 : ℝ) - (1 : ℕ)) / (4 : ℝ)) *
        (hh 4 1 2 - hh 4 1 1) +
      (((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) - 1) / (4 : ℝ)) * (hh 4 1 0 - hh 4 1 1) =
    (if (1 : ℕ) < 4 then (1 / 2 : ℝ) * ((1 : ℕ) : ℝ) else 0) * (hh 4 1 2 - hh 4 1 1) +
      (((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) - 1) / (4 : ℝ)) * (hh 4 1 0 - hh 4 1 1) at h1
  unfold hh at h1
  norm_num [Nat.descFactorial] at h1

theorem moran_sel_naive_branching_semigroup_false :
    ¬ ∀ t : ℝ, (moranSelChain 4 (1 / 2) (by norm_num)).semigroup t * ffH 4 =
      ffH 4 * ((moranSelNaiveChain 4 (1 / 2) (by norm_num)).semigroup t).transpose := by
  intro h
  exact moran_sel_naive_branching_generator_false
    (generator_of_semigroup _ _ _ (fun t => h t))

def moranSelFavRate (M : ℕ) (s : ℝ) : Bool → Fin (M + 1) → ℝ
  | true => fun a => (1 + s) * (((a : ℕ) : ℝ) * ((M : ℝ) - (a : ℕ)) / (M : ℝ))
  | false => fun a => ((a : ℕ) : ℝ) * ((M : ℝ) - (a : ℕ)) / (M : ℝ)

theorem moranSelFavRate_nonneg (M : ℕ) (s : ℝ) (hs : 0 ≤ s) (e : Bool) (a : Fin (M + 1)) :
    0 ≤ moranSelFavRate M s e a := by
  cases e with
  | true => exact moranSelRate_nonneg M s hs false a
  | false => exact moranSelRate_nonneg M s hs true a

def moranSelFavChain (M : ℕ) (s : ℝ) (hs : 0 ≤ s) : RateChain (Fin (M + 1)) :=
  jumpRateChain (moranSelFavRate M s) (moranSelShift M) (moranSelFavRate_nonneg M s hs)

/-- Favoured-allele Moran count is not dual to the ASG branching chain: 1/9 ≠ -1/9. -/
theorem moran_sel_favoured_count_generator_false :
    ¬ (jumpQ (moranSelFavRate 3 (1 / 2)) (moranSelShift 3) * ffH 3 =
      ffH 3 * (jumpQ (moranSelDualRate 3 (1 / 2)) (moranSelShift 3)).transpose) := by
  intro h
  have h1 := congrFun (congrFun h (1 : Fin 4)) (1 : Fin 4)
  have hL : (jumpQ (moranSelFavRate 3 (1 / 2)) (moranSelShift 3) * ffH 3)
      (1 : Fin 4) (1 : Fin 4) =
      ∑ e : Bool, moranSelFavRate 3 (1 / 2) e (1 : Fin 4) *
        (hh 3 (moranSelShift 3 e (1 : Fin 4)) (1 : Fin 4) - hh 3 (1 : Fin 4) (1 : Fin 4)) := by
    have hmul := jumpQ_mulVec (moranSelFavRate 3 (1 / 2)) (moranSelShift 3)
      (fun a' => ffH 3 a' (1 : Fin 4)) (1 : Fin 4)
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, ffH] using hmul
  rw [hL, ffH_mul_transpose_entry] at h1
  simp only [Fintype.sum_bool] at h1
  change (1 + 1 / 2 : ℝ) * (((1 : ℕ) : ℝ) * ((3 : ℝ) - (1 : ℕ)) / (3 : ℝ)) *
        (hh 3 2 1 - hh 3 1 1) +
      (((1 : ℕ) : ℝ) * ((3 : ℝ) - (1 : ℕ)) / (3 : ℝ)) * (hh 3 0 1 - hh 3 1 1) =
    (1 / 2 : ℝ) * (((1 : ℕ) : ℝ) * ((3 : ℝ) - (1 : ℕ)) / (3 : ℝ)) *
        (hh 3 1 2 - hh 3 1 1) +
      (((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) - 1) / (3 : ℝ)) * (hh 3 1 0 - hh 3 1 1) at h1
  unfold hh at h1
  norm_num [Nat.descFactorial] at h1

theorem moran_sel_favoured_count_semigroup_false :
    ¬ ∀ t : ℝ, (moranSelFavChain 3 (1 / 2) (by norm_num)).semigroup t * ffH 3 =
      ffH 3 * ((moranSelDualChain 3 (1 / 2) (by norm_num)).semigroup t).transpose := by
  intro h
  exact moran_sel_favoured_count_generator_false
    (generator_of_semigroup _ _ _ (fun t => h t))

/-! ## Diffusion ASG generator duality and favoured-allele sign refutation -/

/-- Source: krone_neuhauser1997; gonzalez_casanova_spano2018, Prop. 2.9. -/
theorem wfDelSelGen_monomial (σ : ℝ) (n : ℕ) (x : ℝ) :
    Diffusion.wfGeneratorSel (-σ) (fun z => z ^ n) x =
      Diffusion.wfMomentRate n * (x ^ (n - 1) - x ^ n) + σ * (n : ℝ) * (x ^ (n + 1) - x ^ n) := by
  have hfn : (fun z : ℝ => z ^ n) = fun z => (Polynomial.X ^ n : Polynomial ℝ).eval z := by
    funext z
    simp
  have hgen : Diffusion.wfGeneratorSel (-σ) (fun z => z ^ n) x =
      Diffusion.wfSelectionMutationGenerator (-σ) 0 0 (fun z => z ^ n) x := by
    simp only [Diffusion.wfGeneratorSel, Diffusion.wfSelectionMutationGenerator]
    ring
  rw [hgen, hfn, Diffusion.wfSelectionMutationGenerator_monomial]
  ring

/-- Witness: favoured drift +σ x(1-x) disagrees with σ(x^2 - x). -/
theorem asg_diffusion_favoured_sign_false (σ : ℝ) (hσ : σ ≠ 0) :
    ¬ ∀ x : ℝ, Diffusion.wfGeneratorSel σ (fun z => z) x = σ * (x ^ 2 - x) := by
  intro h
  have h1 := h (1 / 2)
  rw [Diffusion.wfGeneratorSel_id] at h1
  apply hσ
  linarith

end Rhone.Coalescent
