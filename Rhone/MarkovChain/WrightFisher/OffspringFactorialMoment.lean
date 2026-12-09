/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.WrightFisherCanningsBridge
public import Rhone.MarkovChain.WrightFisherSpectrum
public import Rhone.MarkovChain.CanningsHeterozygosity

/-!
# Factorial moments of the Wright–Fisher offspring number

Source: cannings1974, sec. 3.1, pp. 268–269; feller1951, Appendix I, eq. (11.1)–(11.8), p. 244. -/

@[expose] public section

namespace Rhone.MarkovChain

open Finset

/-- Source: cannings1974, sec. 3.1, pp. 268–269; feller1951, Appendix I, eq. (11.1)–(11.8), p. 244.
-/
theorem wfModel_sum_w_descFactorial (N j : ℕ) (k : Fin N) :
    ∑ ω : Fin N → Fin N, (wfModel N).w ω * (((wfModel N).ν ω k).descFactorial j : ℝ) =
      (N.descFactorial j : ℝ) / (N : ℝ) ^ j := by
  classical
  have hN : 0 < N := Fin.pos k
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  let k0 : Fin N := ⟨0, hN⟩
  have hperm : ∑ ω : Fin N → Fin N, (wfModel N).w ω * (((wfModel N).ν ω k).descFactorial j : ℝ) =
      ∑ ω : Fin N → Fin N, (wfModel N).w ω *
        (((wfModel N).ν ω k0).descFactorial j : ℝ) := by
    have h := (wfModel N).exchangeable (Equiv.swap k0 k)
      (fun x => ((x k0).descFactorial j : ℝ))
    simp only [Equiv.swap_apply_left] at h
    exact h
  rw [hperm]
  have hfilter : Finset.univ.filter (fun l : Fin N => l.val < 1) = {k0} := by
    ext l
    rw [Finset.mem_filter, Finset.mem_singleton, Fin.ext_iff]
    exact ⟨fun h => Nat.lt_one_iff.1 h.2, fun h => ⟨Finset.mem_univ l, Nat.lt_one_iff.2 h⟩⟩
  have h1 := (wfModel N).countChain_expect_natFun (fun n => (n.descFactorial j : ℝ))
    ⟨1, Nat.succ_lt_succ hN⟩
  simp only [hfilter, Finset.sum_singleton] at h1
  rw [← h1, wfModel_countChain]
  change (wf N).expect (fun n : Fin (N + 1) => ((n : ℕ).descFactorial j : ℝ))
    ⟨1, Nat.succ_lt_succ hN⟩ = _
  simp only [CountKernel.expect, wf_apply, wfRow]
  rw [Fin.sum_univ_eq_sum_range (fun n => binomRow N (((1 : ℕ) : ℝ) / N) n *
    (n.descFactorial j : ℝ)) _, sum_binomRow_descFactorial]
  rw [Nat.cast_one, div_pow, one_pow]
  ring

end Rhone.MarkovChain
