/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.SelectionInference.WrightFisherWeakSelectionTesting

/-! # The exact optimal full-trajectory power-to-size factor at finite census -/

@[expose] public section
namespace Rhone.Statistics

open MeasureTheory Set Rhone.MarkovChain
open scoped ENNReal

noncomputable def wfFavoredFixation (N : ℕ) (σ : ℝ) : Fin (N+1) :=
  if 0 ≤ σ then Fin.last N else 0

theorem wfWeak_favored_row_tilt {N : ℕ} (hN : 0 < N) (σ : ℝ) (i : Fin (N+1)) :
    wfSelectedRow N (σ/N) i (wfFavoredFixation N σ) =
      wf N i (wfFavoredFixation N σ) * Real.exp (wfWeakMaxLog N σ i) := by
  rw [wfSelectedRow_tilt]
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  unfold wfSelectionLogRatio wfWeakMaxLog wfFavoredFixation wfGridShare
  by_cases h : 0 ≤ σ
  · simp [h,hn]
  · simp [h,max_eq_right (le_of_not_ge h)]

theorem wfWeak_maxFactor_least {N : ℕ} (hN : 0 < N) (σ : ℝ) (i : Fin (N+1))
    (hi : 0 < i.val) (hi' : i.val < N) {c : ℝ} (hc : 0 ≤ c) :
    (wfSelectedChain N (σ/N)).pathLaw i ≤ ENNReal.ofReal c • (wfChain N).pathLaw i ↔
      Real.exp (wfWeakMaxLog N σ i) ≤ c := by
  constructor
  · intro h
    let j := wfFavoredFixation N σ
    let y : ℕ → Fin (N+1) := fun k => if k=0 then i else j
    let A := {ω : ℕ → Fin (N+1) | ∀ k ≤ 1, ω k=y k}
    have he := ENNReal.toReal_mono (b := (ENNReal.ofReal c • (wfChain N).pathLaw i) A)
      (by rw [Measure.smul_apply,smul_eq_mul]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) (h A)
    rw [Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal hc] at he
    change ((wfSelectedChain N (σ/N)).pathLaw i).real A ≤ c*((wfChain N).pathLaw i).real A at he
    unfold A at he
    rw [FinChain.pathLaw_real_cylinder,FinChain.pathLaw_real_cylinder] at he
    have hh : wfSelectedRow N (σ/N) i j ≤ c*wf N i j := by
      simpa [y,wfSelectedChain,wfChain,CountKernel.toFinChain] using he
    rw [wfWeak_favored_row_tilt hN σ i] at hh
    have hp : 0 < wf N i j := by
      have hn : (0:ℝ)<N := Nat.cast_pos.mpr hN
      have hx : 0 < ((i:ℕ):ℝ)/N := div_pos (Nat.cast_pos.mpr hi) hn
      have hx' : ((i:ℕ):ℝ)/N<1 := (div_lt_one hn).mpr (by exact_mod_cast hi')
      change 0 < ((N.choose j:ℕ):ℝ) * (((i:ℕ):ℝ)/N)^(j:ℕ) * (1-((i:ℕ):ℝ)/N)^(N-(j:ℕ))
      have hchoose := Nat.choose_pos (Fin.is_le j)
      have hlow := sub_pos.mpr hx'
      positivity
    exact (le_of_mul_le_mul_left (hh.trans_eq (mul_comm _ _)) hp)
  · intro h
    refine (wfWeak_pathLaw_le_max hN σ i).trans ?_
    intro A
    simp only [Measure.smul_apply,smul_eq_mul]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal h) _

end Rhone.Statistics
