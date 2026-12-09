/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.SamplingFormulas.GeneDiversityMonomorphic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
public import Mathlib.RingTheory.Polynomial.Vieta

/-! # Finite identification of the unlabeled allele-frequency spectrum -/

@[expose] public section

namespace Rhone.Statistics.NeiGeneDiversity

open Finset Rhone.MarkovChain Rhone.Probability.FiniteDivergence

variable {Z W : Type*} [Fintype Z] [Fintype W]

noncomputable def frequencySpectrum (p : Z → ℝ) : Multiset ℝ := univ.val.map p

private theorem newton_eq (p : Z → ℝ) (k : ℕ) :
    (k : ℝ) * (frequencySpectrum p).esymm k = (-1 : ℝ) ^ (k+1) *
      ∑ a ∈ (antidiagonal k).filter (fun a => a.1 < k),
        (-1 : ℝ)^a.1 * (frequencySpectrum p).esymm a.1 * powerSum p a.2 := by
  have h := congrArg (fun f : MvPolynomial Z ℝ => MvPolynomial.aeval p f)
      (MvPolynomial.mul_esymm_eq_sum Z ℝ k)
  have eval_e (j : ℕ) : MvPolynomial.eval p (MvPolynomial.esymm Z ℝ j) =
      (frequencySpectrum p).esymm j := by
    exact MvPolynomial.aeval_esymm_eq_multiset_esymm Z ℝ j p
  simpa [frequencySpectrum, eval_e,
    MvPolynomial.psum, powerSum] using h

theorem frequencySpectrum_eq_of_powerSums (p : Z → ℝ) (q : W → ℝ)
    (hc : Fintype.card Z = Fintype.card W)
    (h : ∀ k, 1 ≤ k → k ≤ Fintype.card Z → powerSum p k = powerSum q k) :
    frequencySpectrum p = frequencySpectrum q := by
  classical
  let P := frequencySpectrum p
  let Q := frequencySpectrum q
  have hP : P.card = Fintype.card Z := by simp [P, frequencySpectrum]
  have hQ : Q.card = Fintype.card Z := by simp [Q, frequencySpectrum, hc]
  have he (k : ℕ) (hk : k ≤ Fintype.card Z) : P.esymm k = Q.esymm k := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases hz : k = 0
      · simp [hz]
      have e : (k : ℝ)*P.esymm k = (k : ℝ)*Q.esymm k := by
        rw [show (k : ℝ)*P.esymm k = _ from newton_eq p k,
          show (k : ℝ)*Q.esymm k = _ from newton_eq q k]
        congr 1
        apply sum_congr rfl
        intro a ha
        obtain ⟨hs,hl⟩ := mem_filter.mp ha
        have hab : a.1 + a.2 = k := mem_antidiagonal.mp hs
        change _ * P.esymm a.1 * powerSum p a.2 = _ * Q.esymm a.1 * powerSum q a.2
        rw [ih a.1 hl (by omega), h a.2 (by omega) (by omega)]
      exact mul_left_cancel₀ (by exact_mod_cast hz) e
  have hp : (P.map fun r => Polynomial.X - Polynomial.C r).prod =
      (Q.map fun r => Polynomial.X - Polynomial.C r).prod := by
    rw [Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm, hP, hQ]
    apply sum_congr rfl
    intro j hj
    rw [he j (by have := mem_range.mp hj; omega)]
  simpa [Polynomial.roots_multiset_prod_X_sub_C] using congrArg Polynomial.roots hp

private theorem powerSums_eq_of_frequencySpectrum_eq (p : Z → ℝ) (q : W → ℝ)
    (h : frequencySpectrum p = frequencySpectrum q) (k : ℕ) : powerSum p k = powerSum q k := by
  have e := congrArg (fun s : Multiset ℝ => (s.map (fun t => t ^ k)).sum) h
  simp only [frequencySpectrum, Multiset.map_map] at e
  exact e

theorem monomorphic_reports_identify_spectrum [DecidableEq Z] [DecidableEq W]
    (p : FiniteLaw Z) (q : FiniteLaw W) (hc : Fintype.card Z = Fintype.card W) :
    (∀ n, n+2 ≤ Fintype.card Z →
      iidExpect p.mass (fun y : Fin (n+2) → Z => if geneDiversity univ y = 0 then 1 else 0) =
      iidExpect q.mass (fun y : Fin (n+2) → W => if geneDiversity univ y = 0 then 1 else 0)) ↔
    frequencySpectrum p.mass = frequencySpectrum q.mass := by
  simp only [probability_zero_eq_powerSum]
  constructor
  · intro h
    apply frequencySpectrum_eq_of_powerSums p.mass q.mass hc
    intro k hk htop
    cases k with
    | zero => omega
    | succ j =>
      cases j with
      | zero => simp [powerSum, p.total, q.total]
      | succ n => exact h n htop
  · exact fun h n _ => powerSums_eq_of_frequencySpectrum_eq p.mass q.mass h _

end Rhone.Statistics.NeiGeneDiversity
