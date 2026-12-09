/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Finset.Sort
public import Mathlib.Tactic.LinearCombination

/-! # Distinct-zero bound for exponential sums with double exponent nodes -/

@[expose] public section

namespace Rhone.Statistics.Identifiability

open Finset

private theorem rolle_ordered_zero_samples {n : ℕ} (q : ℕ → ℝ) {f g : ℝ → ℝ}
    (hd : ∀ t, HasDerivAt f (g t) t) (hmono : StrictMonoOn q (Set.Iio (n + 1)))
    (hz : ∀ i < n + 1, f (q i) = 0) :
    ∃ q' : ℕ → ℝ, StrictMonoOn q' (Set.Iio n) ∧ ∀ i < n, g (q' i) = 0 := by
  classical
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hs (i : ℕ) (hi : i < n) : ∃ t ∈ Set.Ioo (q i) (q (i + 1)), g t = 0 := by
    have hlt := hmono (show i < n + 1 by omega) (show i + 1 < n + 1 by omega)
      (Nat.lt_succ_self i)
    exact exists_hasDerivAt_eq_zero hlt hcont.continuousOn
      ((hz i (by omega)).trans (hz (i + 1) (by omega)).symm) (fun t _ => hd t)
  choose t ht hzero using hs
  let q' (i : ℕ) : ℝ := if hi : i < n then t i hi else 0
  have hval (i : ℕ) (hi : i < n) : q' i = t i hi := dite_eq_left hi
  refine ⟨q', ?_, fun i hi => ?_⟩
  · intro i hi j hj hij
    change i < n at hi
    change j < n at hj
    rw [hval i hi, hval j hj]
    have hm := hmono.monotoneOn (show i + 1 < n + 1 by omega)
      (show j < n + 1 by omega) (show i + 1 ≤ j by omega)
    exact ((ht i hi).2.trans_le hm).trans (ht j hj).1
  · rw [hval i hi]
    exact hzero i hi

noncomputable def affineExponentialSum (S : Finset ℝ) (z A : ℝ)
    (C D : ℝ → ℝ) (x : ℝ) : ℝ :=
  A * Real.exp (z * x) + ∑ b ∈ S, (C b + D b * x) * Real.exp (b * x)

private theorem shift_affineExponentialSum (S : Finset ℝ) (a z A : ℝ)
    (C D : ℝ → ℝ) (x : ℝ) :
    A * Real.exp ((z - a) * x) + ∑ b ∈ S, (C b + D b * x) * Real.exp ((b - a) * x) =
      Real.exp (-a * x) * affineExponentialSum S z A C D x := by
  have he (b : ℝ) : Real.exp ((b - a) * x) = Real.exp (-a * x) * Real.exp (b * x) := by
    rw [show (b - a) * x = -a * x + b * x by ring, Real.exp_add]
  unfold affineExponentialSum
  rw [mul_add, mul_sum]
  simp_rw [he]
  congr 1
  · ring
  · apply sum_congr rfl
    intro b _
    ring

private noncomputable def shiftedAffineExponentialSum (S : Finset ℝ) (a z A u v : ℝ)
    (C D : ℝ → ℝ) (x : ℝ) : ℝ :=
  (u + v * x) + (A * Real.exp ((z - a) * x) +
    ∑ b ∈ S, (C b + D b * x) * Real.exp ((b - a) * x))

private theorem hasDerivAt_shiftedAffineExponentialSum (S : Finset ℝ) (a z A u v : ℝ)
    (C D : ℝ → ℝ) (x : ℝ) :
    HasDerivAt (shiftedAffineExponentialSum S a z A u v C D)
      (shiftedAffineExponentialSum S a z (A * (z - a)) v 0
        (fun b => D b + C b * (b - a)) (fun b => D b * (b - a)) x) x := by
  have h₀ (d e : ℝ) : HasDerivAt (fun y : ℝ => d + e * y) e x := by
    simpa only [id, mul_one] using ((hasDerivAt_id x).const_mul e).const_add d
  have h₁ (b : ℝ) : HasDerivAt (fun y => Real.exp ((b - a) * y))
      ((b - a) * Real.exp ((b - a) * x)) x := by
    simpa [id, mul_comm] using ((hasDerivAt_id x).const_mul (b - a)).exp
  have h₂ (b : ℝ) : HasDerivAt (fun y => (C b + D b * y) * Real.exp ((b - a) * y))
      ((D b + C b * (b - a) + D b * (b - a) * x) * Real.exp ((b - a) * x)) x := by
    convert (h₀ (C b) (D b)).mul (h₁ b) using 1
    ring
  have hsum := HasDerivAt.fun_sum (u := S) fun b _ => h₂ b
  convert (h₀ u v).add (((h₁ z).const_mul A).add hsum) using 1
  · rfl
  · simp only [shiftedAffineExponentialSum, zero_mul, add_zero, mul_assoc]

private theorem affineExp_coeff_eq_zero_ordered (S : Finset ℝ) (z : ℝ) (hz : z ∉ S) :
    ∀ (A : ℝ) (C D : ℝ → ℝ) (q : ℕ → ℝ), StrictMonoOn q (Set.Iio (2 * S.card + 1)) →
      (∀ i < 2 * S.card + 1, affineExponentialSum S z A C D (q i) = 0) →
      A = 0 ∧ ∀ b ∈ S, C b = 0 ∧ D b = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro A C D q _ he
    have h := he 0 (by simp)
    simp only [affineExponentialSum, sum_empty, add_zero] at h
    refine ⟨(mul_eq_zero.mp h).resolve_right (Real.exp_ne_zero _), ?_⟩
    exact fun b hb => (notMem_empty b hb).elim
  | @insert a S ha ih =>
    intro A C D q hq hzero
    have hza : z ≠ a := fun he => hz (Finset.mem_insert.mpr (Or.inl he))
    have hzS : z ∉ S := fun h => hz (mem_insert_of_mem h)
    rw [card_insert_of_notMem ha] at hq hzero
    let F := shiftedAffineExponentialSum S a z A (C a) (D a) C D
    let C₁ (b : ℝ) := D b + C b * (b - a)
    let D₁ (b : ℝ) := D b * (b - a)
    let C₂ (b : ℝ) := D₁ b + C₁ b * (b - a)
    let D₂ (b : ℝ) := D₁ b * (b - a)
    let G := shiftedAffineExponentialSum S a z (A * (z - a)) (D a) 0 C₁ D₁
    let H := shiftedAffineExponentialSum S a z (A * (z - a) * (z - a)) 0 0 C₂ D₂
    have hfg (t : ℝ) : HasDerivAt F (G t) t :=
      hasDerivAt_shiftedAffineExponentialSum S a z A (C a) (D a) C D t
    have hgh (t : ℝ) : HasDerivAt G (H t) t :=
      hasDerivAt_shiftedAffineExponentialSum S a z (A * (z - a)) (D a) 0 C₁ D₁ t
    have hfactor (t : ℝ) : F t =
        Real.exp (-a * t) * affineExponentialSum (insert a S) z A C D t := by
      unfold F shiftedAffineExponentialSum
      rw [shift_affineExponentialSum]
      unfold affineExponentialSum
      rw [sum_insert ha, mul_add, mul_add]
      have he : Real.exp (-a * t) * Real.exp (a * t) = 1 := by
        rw [← Real.exp_add, show -a * t + a * t = 0 by ring, Real.exp_zero]
      linear_combination -(C a + D a * t) * he
    have hF (i : ℕ) (hi : i < 2 * (S.card + 1) + 1) : F (q i) = 0 := by
      rw [hfactor, hzero i hi, mul_zero]
    have eq₁ : 2 * (S.card + 1) + 1 = (2 * S.card + 2) + 1 := by omega
    obtain ⟨q₁, hq₁, hG⟩ := rolle_ordered_zero_samples q hfg
      (by rwa [← eq₁]) (by simpa only [eq₁] using hF)
    obtain ⟨q₂, hq₂, hH⟩ := rolle_ordered_zero_samples (n := 2 * S.card + 1)
      q₁ hgh hq₁ hG
    have hshift (t : ℝ) : H t = Real.exp (-a * t) *
        affineExponentialSum S z (A * (z - a) * (z - a)) C₂ D₂ t := by
      unfold H shiftedAffineExponentialSum
      rw [zero_mul, add_zero, zero_add, shift_affineExponentialSum]
    have hzeros (i : ℕ) (hi : i < 2 * S.card + 1) :
        affineExponentialSum S z (A * (z - a) * (z - a)) C₂ D₂ (q₂ i) = 0 := by
      have hx := hH i hi
      rw [hshift] at hx
      exact (mul_eq_zero.mp hx).resolve_left (Real.exp_ne_zero _)
    obtain ⟨hA, hCD⟩ := ih hzS _ C₂ D₂ q₂ hq₂ hzeros
    have hA₀ : A = 0 := by
      have h := sub_ne_zero.mpr hza
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hA).resolve_right h)).resolve_right h
    have hCD₀ (b : ℝ) (hb : b ∈ S) : C b = 0 ∧ D b = 0 := by
      obtain ⟨hC, hD⟩ := hCD b hb
      have hba : b - a ≠ 0 := sub_ne_zero.mpr (fun h => ha (h ▸ hb))
      have hD₀ : D b = 0 := by
        unfold D₂ D₁ at hD
        exact (mul_eq_zero.mp ((mul_eq_zero.mp hD).resolve_right hba)).resolve_right hba
      have hC₀ : C b = 0 := by
        simp only [C₂, D₁, C₁, hD₀, zero_mul, zero_add] at hC
        exact (mul_eq_zero.mp ((mul_eq_zero.mp hC).resolve_right hba)).resolve_right hba
      exact ⟨hC₀, hD₀⟩
    have hleft (i : ℕ) (hi : i < 2 * (S.card + 1) + 1) : C a + D a * q i = 0 := by
      have h := hF i hi
      have hsum : (∑ b ∈ S, (C b + D b * q i) * Real.exp ((b - a) * q i)) = 0 := by
        apply sum_eq_zero
        intro b hb
        rw [(hCD₀ b hb).1, (hCD₀ b hb).2, zero_mul, add_zero, zero_mul]
      simpa only [F, shiftedAffineExponentialSum, hA₀, zero_mul, hsum, add_zero] using h
    have hq₀₁ : q 0 < q 1 := hq (by change 0 < _; omega) (by change 1 < _; omega) (by decide)
    have hD₀ : D a = 0 := by
      have hh : D a * (q 1 - q 0) = 0 := by
        linear_combination hleft 1 (by omega) - hleft 0 (by omega)
      exact (mul_eq_zero.mp hh).resolve_right (sub_pos.mpr hq₀₁).ne'
    have hC₀ : C a = 0 := by simpa only [hD₀, zero_mul, add_zero] using hleft 0 (by omega)
    refine ⟨hA₀, fun b hb => ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact ⟨hC₀, hD₀⟩
    · exact hCD₀ b hb

theorem affineExponentialSum_coeff_eq_zero_of_card (S R : Finset ℝ) (z A : ℝ)
    (C D : ℝ → ℝ) (hz : z ∉ S) (hc : 2 * S.card + 1 ≤ R.card)
    (hzero : ∀ r ∈ R, affineExponentialSum S z A C D r = 0) :
    A = 0 ∧ ∀ b ∈ S, C b = 0 ∧ D b = 0 := by
  let P := R.orderEmbOfFin rfl
  let q (i : ℕ) := if hi : i < R.card then P ⟨i, hi⟩ else 0
  have hval (i : ℕ) (hi : i < 2 * S.card + 1) : q i = P ⟨i, hi.trans_le hc⟩ :=
    dite_eq_left (hi.trans_le hc)
  apply affineExp_coeff_eq_zero_ordered S z hz A C D q
  · intro i hi j hj hij
    change i < 2 * S.card + 1 at hi
    change j < 2 * S.card + 1 at hj
    rw [hval i hi, hval j hj]
    exact P.strictMono (show (⟨i, hi.trans_le hc⟩ : Fin R.card) < ⟨j, hj.trans_le hc⟩ from hij)
  · intro i hi
    rw [hval i hi]
    exact hzero _ (R.orderEmbOfFin_mem rfl _)

end Rhone.Statistics.Identifiability
