/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.PerronFrobenius.PositiveMatrixEigenlaw

/-! # Transport for an optimum that injects mass into a closed effect face -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain

open Finset Matrix

variable {A : Type*} [Fintype A] [DecidableEq A]

def optimumEffectMatrix (c : ℝ) (b : A → ℝ) (G : Matrix A A ℝ) :
    Matrix (Option A) (Option A) ℝ
  | none, none => c
  | none, some j => b j
  | some _, none => 0
  | some i, some j => G i j

omit [DecidableEq A] in
private theorem optimumEffect_vecMul_none (c : ℝ) (b : A → ℝ) (G : Matrix A A ℝ)
    (p : Option A → ℝ) : (p ᵥ* optimumEffectMatrix c b G) none = p none * c := by
  rw [vecMul, dotProduct, Fintype.sum_option]
  simp [optimumEffectMatrix]

omit [DecidableEq A] in
private theorem optimumEffect_vecMul_some (c : ℝ) (b : A → ℝ) (G : Matrix A A ℝ)
    (p : Option A → ℝ) (j : A) : (p ᵥ* optimumEffectMatrix c b G) (some j) =
      p none * b j + ((fun i => p (some i)) ᵥ* G) j := by
  rw [vecMul, dotProduct, Fintype.sum_option]
  rfl

theorem optimumEffect_pow_none (c : ℝ) (b : A → ℝ) (G : Matrix A A ℝ)
    (p : Option A → ℝ) (t : ℕ) : (p ᵥ* optimumEffectMatrix c b G ^ t) none = p none * c ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, ← vecMul_vecMul, optimumEffect_vecMul_none, ih, pow_succ, mul_assoc]

private theorem effectCohort_step (c : ℝ) (b : A → ℝ) (G : Matrix A A ℝ) (t : ℕ) (j : A) :
    ((fun i => ∑ k ∈ range t, c ^ (t-1-k) * (b ᵥ* G ^ k) i) ᵥ* G) j =
      ∑ k ∈ range t, c ^ (t-1-k) * (b ᵥ* G ^ (k+1)) j := by
  simp only [vecMul, dotProduct] at *
  have hcomm (i : A) (k : ℕ) : c ^ (t-1-k) *
      (∑ l, b l * (G ^ k) l i) * G i j =
        c ^ (t-1-k) * ((∑ l, b l * (G ^ k) l i) * G i j) := by ring
  simp_rw [sum_mul, hcomm]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [← mul_sum]
  change _ * (((b ᵥ* G ^ k) ᵥ* G) j) = _ * (b ᵥ* G ^ (k+1)) j
  rw [vecMul_vecMul, pow_succ]

theorem optimumEffect_pow_some (c : ℝ) (b : A → ℝ) (G : Matrix A A ℝ)
    (p : Option A → ℝ) (t : ℕ) (j : A) :
    (p ᵥ* optimumEffectMatrix c b G ^ t) (some j) =
      ((fun i => p (some i)) ᵥ* G ^ t) j +
        p none * ∑ k ∈ range t, c ^ (t-1-k) * (b ᵥ* G ^ k) j := by
  induction t generalizing j with
  | zero => simp
  | succ t ih =>
    rw [pow_succ (optimumEffectMatrix _ _ _), ← vecMul_vecMul, optimumEffect_vecMul_some,
      optimumEffect_pow_none]
    let v (i : A) := p (some i)
    let f (i : A) := (v ᵥ* G ^ t) i
    let h (i : A) := ∑ k ∈ range t, c ^ (t-1-k) * (b ᵥ* G ^ k) i
    have hf : (fun i => (p ᵥ* optimumEffectMatrix c b G ^ t) (some i)) =
        f + fun i => p none * h i := funext ih
    have hnext : ((fun i => p none * h i) ᵥ* G) j = p none * (h ᵥ* G) j := by
      simp only [vecMul, dotProduct, mul_assoc, mul_sum]
    rw [hf, add_vecMul, Pi.add_apply, hnext]
    have hcohort := effectCohort_step c b G t j
    change (h ᵥ* G) j = _ at hcohort
    have hmain : (f ᵥ* G) j = (v ᵥ* G ^ (t+1)) j := by
      unfold f
      rw [vecMul_vecMul, pow_succ]
    rw [hcohort, hmain]
    have hsplit : (∑ k ∈ range (t+1), c ^ (t+1-1-k) * (b ᵥ* G ^ k) j) =
        c ^ t * b j + ∑ k ∈ range t, c ^ (t-1-k) * (b ᵥ* G ^ (k+1)) j := by
      rw [sum_range_succ']
      simp only [pow_zero, vecMul_one, Nat.sub_zero, Nat.add_sub_cancel]
      rw [add_comm]
      congr 1
      apply sum_congr rfl
      intro k _
      congr 2
      omega
    rw [hsplit]
    ring

end Rhone.MarkovChain
