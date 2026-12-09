/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.Diploid.WrightFisherAbsorption

/-! # Fixation with one diploid under dominant and recessive viability selection -/

@[expose] public section

namespace Rhone.MarkovChain

open Rhone.Dynamics

private theorem singleton_diploid_fixation (b : ℝ) (hb : 0 ≤ b) :
    let C := diploidSelectedCountChain 1 2 b 1 (by norm_num) hb (by norm_num)
    let h := C.enterProb {Fin.last 2}
    (1 - C.P 1 1) * h 1 = C.P 1 2 := by
  intro C h
  have spec := (fixation_prob_wf_diploid_selection 1 (by decide) 2 b 1
    (by norm_num) hb (by norm_num)).2.1
  have h0 : h 0 = 0 := spec.2.2 0 (by simp)
  have h2 : h 2 = 1 := spec.2.1 (Fin.last 2) (by simp)
  have step := congrFun spec.1 (1 : Fin 3)
  change (∑ j : Fin 3, C.P 1 j * h j) = h 1 at step
  rw [Fin.sum_univ_three, h0, h2] at step
  linarith

/-- Source: durrett2008, sec. 7.2, 7.7, p. 255; durrett2008, sec. 7.4, pp. 265–266. -/
theorem diploid_haldane_sieve_counterexample :
    let recessive := diploidSelectedCountChain 1 2 1 1 (by norm_num) (by norm_num) (by norm_num)
    let dominant := diploidSelectedCountChain 1 2 2 1 (by norm_num) (by norm_num) (by norm_num)
    recessive.enterProb {Fin.last 2} 1 = 9 / 13 ∧
      dominant.enterProb {Fin.last 2} 1 = 16 / 25 ∧
      dominant.enterProb {Fin.last 2} 1 < recessive.enterProb {Fin.last 2} 1 := by
  intro recessive dominant
  have hr := singleton_diploid_fixation 1 (by norm_num)
  have hd := singleton_diploid_fixation 2 (by norm_num)
  change (1 - recessive.P 1 1) * recessive.enterProb {Fin.last 2} 1 = recessive.P 1 2 at hr
  change (1 - dominant.P 1 1) * dominant.enterProb {Fin.last 2} 1 = dominant.P 1 2 at hd
  have rr : recessive.P 1 1 = 12 / 25 ∧ recessive.P 1 2 = 9 / 25 := by
    norm_num [recessive, diploidSelectedCountChain, binomRow, selStep, meanFit]
  have dr : dominant.P 1 1 = 24 / 49 ∧ dominant.P 1 2 = 16 / 49 := by
    norm_num [dominant, diploidSelectedCountChain, binomRow, selStep, meanFit]
  rw [rr.1, rr.2] at hr
  rw [dr.1, dr.2] at hd
  exact ⟨by linarith, by linarith, by linarith⟩

end Rhone.MarkovChain
