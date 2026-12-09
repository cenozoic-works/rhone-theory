/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.WrightFisher.PathFisher
public import Rhone.MarkovChain.CoreBridge
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Discrete Wright-Fisher selection likelihood and information -/

@[expose] public section

namespace Rhone.MarkovChain

open Rhone.Probability.Fisher Finset

noncomputable def wfSelectionNormalizer (s x : ℝ) : ℝ := 1 - x + Real.exp s * x

noncomputable def wfSelectedFrequency (s x : ℝ) : ℝ :=
  Real.exp s * x / wfSelectionNormalizer s x

theorem wfSelectionNormalizer_pos (s : ℝ) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    0 < wfSelectionNormalizer s x := by
  have he := mul_nonneg (Real.exp_pos s).le hx.1
  by_cases h : x = 1
  · simp [wfSelectionNormalizer, h, Real.exp_pos]
  · unfold wfSelectionNormalizer
    have hlt : x < 1 := lt_of_le_of_ne hx.2 h
    linarith

theorem wfSelectedFrequency_mem (s : ℝ) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    wfSelectedFrequency s x ∈ Set.Icc 0 1 := by
  have hz := wfSelectionNormalizer_pos s hx
  refine ⟨div_nonneg (mul_nonneg (Real.exp_pos s).le hx.1) hz.le, ?_⟩
  apply (div_le_one hz).2
  unfold wfSelectionNormalizer
  linarith [hx.2]

noncomputable def wfSelectedRow (N : ℕ) (s : ℝ) (i j : Fin (N + 1)) : ℝ :=
  binomRow N (wfSelectedFrequency s ((i : ℝ) / N)) j

theorem wfSelectedRow_nonneg (N : ℕ) (s : ℝ) (i j : Fin (N + 1)) :
    0 ≤ wfSelectedRow N s i j := by
  have hx : (i : ℝ) / N ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    by_cases hN : N = 0
    · simp [hN]
    · exact (div_le_one (by positivity : (0 : ℝ) < N)).2 (by exact_mod_cast Fin.is_le i)
  exact binomRow_nonneg (wfSelectedFrequency_mem s hx).1
    (wfSelectedFrequency_mem s hx).2 j

theorem sum_wfSelectedRow (N : ℕ) (s : ℝ) (i : Fin (N + 1)) :
    (∑ j, wfSelectedRow N s i j) = 1 := by
  unfold wfSelectedRow
  rw [Fin.sum_univ_eq_sum_range]
  exact sum_binomRow _ _

noncomputable def wfSelectedChain (N : ℕ) (s : ℝ) : FinChain (Fin (N + 1)) :=
  { P := wfSelectedRow N s
    nonneg := wfSelectedRow_nonneg N s
    row_sum := sum_wfSelectedRow N s }

theorem wfSelectedRow_zero (N : ℕ) (i j : Fin (N + 1)) :
    wfSelectedRow N 0 i j = wf N i j := by
  simp [wfSelectedRow, wfSelectedFrequency, wfSelectionNormalizer, wf_apply, wfRow]

theorem binomRow_wfSelection_tilt (N : ℕ) (s : ℝ) {x : ℝ} (hx : x ∈ Set.Icc 0 1)
    (j : ℕ) (hj : j ≤ N) :
    binomRow N (wfSelectedFrequency s x) j =
      binomRow N x j * Real.exp (s * j - N * Real.log (wfSelectionNormalizer s x)) := by
  have hz := wfSelectionNormalizer_pos s hx
  have hcomp : 1 - wfSelectedFrequency s x = (1 - x) / wfSelectionNormalizer s x := by
    unfold wfSelectedFrequency
    field_simp [ne_of_gt hz]
    unfold wfSelectionNormalizer
    ring
  have he : Real.exp (s * j - N * Real.log (wfSelectionNormalizer s x)) =
      Real.exp s ^ j / wfSelectionNormalizer s x ^ N := by
    rw [Real.exp_sub, mul_comm s (j : ℝ), Real.exp_nat_mul, Real.exp_nat_mul,
      Real.exp_log hz]
  have hp : wfSelectionNormalizer s x ^ j * wfSelectionNormalizer s x ^ (N - j) =
      wfSelectionNormalizer s x ^ N := by rw [← pow_add, Nat.add_sub_of_le hj]
  unfold binomRow
  rw [hcomp, he]
  unfold wfSelectedFrequency
  calc
    (N.choose j : ℝ) * (Real.exp s * x / wfSelectionNormalizer s x) ^ j *
        ((1 - x) / wfSelectionNormalizer s x) ^ (N - j) =
        ((N.choose j : ℝ) * x ^ j * (1 - x) ^ (N - j)) *
          (Real.exp s ^ j / (wfSelectionNormalizer s x ^ j *
            wfSelectionNormalizer s x ^ (N - j))) := by
      rw [div_pow, mul_pow, div_pow]
      field_simp [ne_of_gt hz]
    _ = _ := by rw [hp]

noncomputable def wfSelectionLogRatio (N : ℕ) (s : ℝ) (i j : Fin (N + 1)) : ℝ :=
  s * j - N * Real.log (wfSelectionNormalizer s ((i : ℝ) / N))

theorem wfSelectedRow_tilt (N : ℕ) (s : ℝ) (i j : Fin (N + 1)) :
    wfSelectedRow N s i j = wf N i j * Real.exp (wfSelectionLogRatio N s i j) := by
  have hx : (i : ℝ) / N ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    by_cases hN : N = 0
    · simp [hN]
    · exact (div_le_one (by positivity : (0 : ℝ) < N)).2 (by exact_mod_cast Fin.is_le i)
  exact binomRow_wfSelection_tilt N s hx j (Fin.is_le j)

theorem hasDerivAt_wfSelectionLogRatio (N : ℕ) (s : ℝ) (i j : Fin (N + 1)) :
    HasDerivAt (fun t => wfSelectionLogRatio N t i j)
      ((j : ℝ) - N * wfSelectedFrequency s ((i : ℝ) / N)) s := by
  have hx : (i : ℝ) / N ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    by_cases hN : N = 0
    · simp [hN]
    · exact (div_le_one (by positivity : (0 : ℝ) < N)).2 (by exact_mod_cast Fin.is_le i)
  have hz : HasDerivAt (fun t => wfSelectionNormalizer t ((i : ℝ) / N))
      (Real.exp s * ((i : ℝ) / N)) s := by
    simpa only [wfSelectionNormalizer] using
      ((Real.hasDerivAt_exp s).mul_const ((i : ℝ) / N)).const_add (1 - (i : ℝ) / N)
  have hl := (hz.log (wfSelectionNormalizer_pos s hx).ne').const_mul (N : ℝ)
  simpa only [wfSelectionLogRatio, wfSelectedFrequency, one_mul] using!
    ((hasDerivAt_id s).mul_const (j : ℝ)).fun_sub hl

theorem hasDerivAt_wfSelectedRow (N : ℕ) (s : ℝ) (i j : Fin (N + 1)) :
    HasDerivAt (fun t => wfSelectedRow N t i j)
      (wfSelectedRow N s i j * ((j : ℝ) - N * wfSelectedFrequency s ((i : ℝ) / N))) s := by
  have he : (fun t => wfSelectedRow N t i j) =
      fun t => wf N i j * Real.exp (wfSelectionLogRatio N t i j) :=
    funext fun t => wfSelectedRow_tilt N t i j
  rw [he]
  convert ((hasDerivAt_wfSelectionLogRatio N s i j).exp.const_mul (wf N i j)) using 1
  rw [wfSelectedRow_tilt]
  ring

theorem fisherScore_wfSelectedRow (N : ℕ) (s : ℝ) (i : Fin (N + 1)) :
    fisherScore (fun t j => wfSelectedRow N t i j) s =
      N * wfSelectedFrequency s ((i : ℝ) / N) * (1 - wfSelectedFrequency s ((i : ℝ) / N)) := by
  classical
  let p := wfSelectedFrequency s ((i : ℝ) / N)
  have he (j : Fin (N + 1)) :
      deriv (fun t => wfSelectedRow N t i j) s ^ 2 / wfSelectedRow N s i j =
        wfSelectedRow N s i j * ((j : ℝ) - N * p) ^ 2 := by
    rw [(hasDerivAt_wfSelectedRow N s i j).deriv]
    by_cases hz : wfSelectedRow N s i j = 0
    · simp [hz]
    · dsimp [p]
      field_simp [hz]
  unfold fisherScore
  simp_rw [he]
  change (∑ j : Fin (N + 1), binomRow N p j * ((j : ℝ) - N * p) ^ 2) = N * p * (1 - p)
  have hre : (∑ j : Fin (N + 1), binomRow N p j * ((j : ℝ) - N * p) ^ 2) =
      ∑ j ∈ range (N + 1), binomRow N p j * ((j : ℝ) - N * p) ^ 2 := by
    simpa only using! Fin.sum_univ_eq_sum_range
      (fun j : ℕ => binomRow N p j * ((j : ℝ) - N * p) ^ 2) (N + 1)
  rw [hre]
  have hp (j : ℕ) : binomRow N p j * ((j : ℝ) - N * p) ^ 2 =
      binomRow N p j * ((j : ℝ) * j) - 2 * (N * p) * (binomRow N p j * j) +
        (N * p) ^ 2 * binomRow N p j := by ring
  simp only [hp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_binomRow_mul_mul, sum_binomRow_mul, sum_binomRow]
  ring

noncomputable def wfPathLogRatio (N : ℕ) (s : ℝ) :
    (n : ℕ) → Fin (N + 1) → (Fin n → Fin (N + 1)) → ℝ
  | 0, _, _ => 0
  | n + 1, i, ω => wfSelectionLogRatio N s i (ω 0) +
      wfPathLogRatio N s n (ω 0) (fun k => ω k.succ)

noncomputable def wfPathSelectionScore (N : ℕ) (s : ℝ) :
    (n : ℕ) → Fin (N + 1) → (Fin n → Fin (N + 1)) → ℝ
  | 0, _, _ => 0
  | n + 1, i, ω => ((ω 0 : ℝ) - N * wfSelectedFrequency s ((i : ℝ) / N)) +
      wfPathSelectionScore N s n (ω 0) (fun k => ω k.succ)

theorem wf_finitePathMass_tilt (N : ℕ) (s : ℝ) (n : ℕ) (i : Fin (N + 1))
    (ω : Fin n → Fin (N + 1)) :
    (wfSelectedChain N s).finitePathMass n i ω =
      (wfChain N).finitePathMass n i ω * Real.exp (wfPathLogRatio N s n i ω) := by
  induction n generalizing i with
  | zero => simp [FinChain.finitePathMass, wfPathLogRatio]
  | succ n ih =>
    simp only [FinChain.finitePathMass, wfPathLogRatio, Real.exp_add]
    rw [ih]
    change wfSelectedRow N s i (ω 0) *
      ((wfChain N).finitePathMass n (ω 0) (fun k => ω k.succ) *
        Real.exp (wfPathLogRatio N s n (ω 0) (fun k => ω k.succ))) =
      wf N i (ω 0) * (wfChain N).finitePathMass n (ω 0) (fun k => ω k.succ) * _
    rw [wfSelectedRow_tilt]
    ring

theorem hasDerivAt_wfPathLogRatio (N : ℕ) (s : ℝ) (n : ℕ) (i : Fin (N + 1))
    (ω : Fin n → Fin (N + 1)) :
    HasDerivAt (fun t => wfPathLogRatio N t n i ω) (wfPathSelectionScore N s n i ω) s := by
  induction n generalizing i with
  | zero => simpa only [wfPathLogRatio, wfPathSelectionScore] using hasDerivAt_const s (0 : ℝ)
  | succ n ih =>
    simpa only [wfPathLogRatio, wfPathSelectionScore] using!
      (hasDerivAt_wfSelectionLogRatio N s i (ω 0)).fun_add (ih (ω 0) (fun k => ω k.succ))

theorem wf_pathFisherInformation (N : ℕ) (s : ℝ) (n : ℕ) (i : Fin (N + 1)) :
    FinChain.pathFisherInformation (wfSelectedChain N) s n i =
      ∑ k ∈ Finset.range n, (wfSelectedChain N s).expectN k
        (fun j => N * wfSelectedFrequency s ((j : ℝ) / N) *
          (1 - wfSelectedFrequency s ((j : ℝ) / N))) i := by
  classical
  have hd (i j : Fin (N + 1)) :
      DifferentiableAt ℝ (fun t => (wfSelectedChain N t).P i j) s :=
    (hasDerivAt_wfSelectedRow N s i j).differentiableAt
  rw [FinChain.pathFisherInformation_eq_sum (wfSelectedChain N) s hd]
  simp only [wfSelectedChain, fisherScore_wfSelectedRow]
end Rhone.MarkovChain
