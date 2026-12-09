/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.JumpProcesses.FiniteChainAbsorptionSpecs
public import Rhone.MarkovChain.Hitting
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # Eventual fixation from established counts in selected Wright-Fisher -/

@[expose] public section

noncomputable section
open Finset MeasureTheory

namespace Rhone.MarkovChain

private theorem selectedFraction_mem {N : ℕ} (hN : 0 < N) (i : Fin (N + 1)) :
    (i : ℝ) / N ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨by positivity, (div_le_one (by exact_mod_cast hN)).2 ?_⟩
  exact_mod_cast Fin.is_le i

theorem wfSelectedChain_expect_inverse_fitness (N : ℕ)
    (s : ℝ) (i : Fin (N + 1)) :
    (wfSelectedChain N s).expect (fun j => Real.exp (-(s * (j : ℝ)))) i =
      Real.exp (-((N : ℝ) * Real.log (wfSelectionNormalizer s ((i : ℝ) / N)))) := by
  change (∑ j, wfSelectedRow N s i j * Real.exp (-(s * (j : ℝ)))) = _
  have hsum (j : Fin (N + 1)) :
      wfSelectedRow N s i j * Real.exp (-(s * (j : ℝ))) =
        wf N i j * Real.exp (-((N : ℝ) * Real.log (wfSelectionNormalizer s ((i : ℝ) / N)))) := by
    rw [wfSelectedRow_tilt, mul_assoc, ← Real.exp_add]
    unfold wfSelectionLogRatio
    congr 2
    ring
  rw [Finset.sum_congr rfl (fun j _ => hsum j), ← Finset.sum_mul, (wf_isStochastic N).2, one_mul]

theorem wfSelectedChain_inverse_fitness_superharmonic {N : ℕ} (hN : 0 < N)
    (s : ℝ) (i : Fin (N + 1)) :
    (wfSelectedChain N s).expect (fun j => Real.exp (-(s * (j : ℝ)))) i ≤
      Real.exp (-(s * (i : ℝ))) := by
  rw [wfSelectedChain_expect_inverse_fitness N]
  apply Real.exp_le_exp.mpr
  let x := (i : ℝ) / N
  have hx : x ∈ Set.Icc (0 : ℝ) 1 := selectedFraction_mem hN i
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ s)
    (sub_nonneg.mpr hx.2) hx.1 (by ring : (1 - x) + x = 1)
  have hmean : Real.exp (x * s) ≤ wfSelectionNormalizer s x := by
    simpa only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one,
      wfSelectionNormalizer, mul_comm x (Real.exp s)] using hconv
  have hlog : x * s ≤ Real.log (wfSelectionNormalizer s x) := by
    simpa using Real.log_le_log (Real.exp_pos _) hmean
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hcount : (N : ℝ) * x = i := by
    dsimp [x]
    field_simp [hNr.ne']
  have hres := mul_le_mul_of_nonneg_left hlog hNr.le
  rw [← mul_assoc, hcount] at hres
  simpa only [mul_comm (i : ℝ) s, neg_le_neg_iff] using hres

theorem wfSelectedChain_eventualFixation_lower {N : ℕ} (hN : 0 < N)
    {s : ℝ} (hs : 0 < s) (i : Fin (N + 1)) :
    (1 - Real.exp (-(s * (i : ℝ)))) / (1 - Real.exp (-(s * (N : ℝ)))) ≤
      (wfSelectedChain N s).absorbProb (Fin.last N) i := by
  let C := wfSelectedChain N s
  let F : Fin (N + 1) → ℝ := fun j => Real.exp (-(s * (j : ℝ)))
  let c := Real.exp (-(s * (N : ℝ)))
  have hc : 0 < 1 - c := by
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hs hNr)))
  have hstep (j : Fin (N + 1)) : C.expect F j ≤ F j :=
    wfSelectedChain_inverse_fitness_superharmonic hN s j
  have hiter (n : ℕ) : C.expectN n F i ≤ F i := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [FinChain.expectN_succ']
      exact (C.expectN_mono n hstep i).trans ih
  have hzero : C.absorbProb 0 i ≤ (F i - c) / (1 - c) := by
    apply ciSup_le
    intro n
    have hmin (j : Fin (N + 1)) :
        c + (1 - c) * (if j = 0 then 1 else 0) ≤ F j := by
      by_cases hj : j = 0
      · subst j
        simp [F]
      · simp only [hj, ite_false, mul_zero, add_zero]
        apply Real.exp_le_exp.mpr
        have hbound : (j : ℝ) ≤ N := by exact_mod_cast Fin.is_le j
        exact neg_le_neg (mul_le_mul_of_nonneg_left hbound hs.le)
    have hsbound := (C.expectN_mono n hmin i).trans (hiter n)
    have heval : C.expectN n (fun j => c + (1 - c) * (if j = 0 then 1 else 0)) i =
        c + (1 - c) * C.stepN n i 0 := by
      rw [FinChain.expectN_apply]
      simp only [mul_add, ← mul_assoc, Finset.sum_add_distrib]
      rw [← Finset.sum_mul, C.stepN_row_sum, one_mul]
      congr 1
      rw [Finset.sum_eq_single 0]
      · simp
        ring
      · intro j _ hj
        simp [hj]
      · simp
    rw [heval] at hsbound
    apply (le_div_iff₀ hc).2
    linarith only [hsbound]
  have hbound := wfSelectedChain_boundary hN s
  have hsum := C.sum_absorbProb hbound.1 hbound.2 i
  have hne : (0 : Fin (N + 1)) ≠ Fin.last N := by
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  change ∑ a ∈ {0, Fin.last N}, C.absorbProb a i = 1 at hsum
  rw [Finset.sum_insert (by simpa using hne), Finset.sum_singleton] at hsum
  change (1 - F i) / (1 - c) ≤ C.absorbProb (Fin.last N) i
  apply (div_le_iff₀ hc).2
  have hz := (le_div_iff₀ hc).1 hzero
  rw [show C.absorbProb (Fin.last N) i = 1 - C.absorbProb 0 i by linarith only [hsum]]
  ring_nf at hz ⊢
  linarith only [hz]

theorem wfSelectedChain_path_eventualFixation_lower {N : ℕ} (hN : 0 < N)
    {s : ℝ} (hs : 0 < s) (i : Fin (N + 1)) :
    (1 - Real.exp (-(s * (i : ℝ)))) / (1 - Real.exp (-(s * (N : ℝ)))) ≤
      ((wfSelectedChain N s).pathLaw i).real {ω | ∃ n, ω n = Fin.last N} := by
  have hlast := (wfSelectedChain_boundary hN s).1 (Fin.last N)
    (mem_fixationBoundary.mpr (Or.inr rfl))
  rw [FinChain.pathLaw_hit_eq_absorbProb hlast]
  exact wfSelectedChain_eventualFixation_lower hN hs i

theorem wfSelectedChain_eventualFixation_from_count {N : ℕ} (hN : 0 < N)
    {s : ℝ} (hs : 0 < s) (i : Fin (N + 1)) (K : ℕ) (hK : K ≤ (i : ℕ)) :
    1 - Real.exp (-(s * (K : ℝ))) ≤
      ((wfSelectedChain N s).pathLaw i).real {ω | ∃ n, ω n = Fin.last N} := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hi : (0 : ℝ) ≤ i := by positivity
  have hk : (K : ℝ) ≤ i := by exact_mod_cast hK
  have hden : 0 < 1 - Real.exp (-(s * (N : ℝ))) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hs hNr)))
  have hnum : 0 ≤ 1 - Real.exp (-(s * (i : ℝ))) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs.le hi)))
  calc
    _ ≤ 1 - Real.exp (-(s * (i : ℝ))) :=
      sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hk hs.le))) _
    _ ≤ _ / (1 - Real.exp (-(s * (N : ℝ)))) := by
      apply (le_div_iff₀ hden).2
      exact mul_le_of_le_one_right hnum (by linarith [Real.exp_pos (-(s * (N : ℝ)))])
    _ ≤ _ := wfSelectedChain_path_eventualFixation_lower hN hs i

end Rhone.MarkovChain
