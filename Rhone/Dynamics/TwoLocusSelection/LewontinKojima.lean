/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Dynamics.TwoLocusSelection
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # Lewontin kojima -/

@[expose] public section
namespace Rhone.Dynamics.LewontinKojima

open TwoLocusSelection

def fitness (a b c d : ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![a,b,c,d], ![b,a,d,c], ![c,d,a,b], ![d,c,b,a]]

noncomputable def slice (D : ℝ) : Gametes ℝ :=
  ⟨1/4 + D, 1/4 - D, 1/4 - D, 1/4 + D⟩

def interaction (a b c d : ℝ) : ℝ := a-b-c+d

noncomputable def mean (a b c d D : ℝ) : ℝ :=
  (a+b+c+d)/4 + 4*interaction a b c d*D^2

noncomputable def nextD (a b c d r D : ℝ) : ℝ :=
  D*((a+d)/2-r*d)/mean a b c d D

theorem slice_total (D : ℝ) : (slice D).total = 1 := by
  simp [slice, Gametes.total]
  ring

theorem slice_marginals (D : ℝ) : (slice D).pA = 1/2 ∧ (slice D).pB = 1/2 := by
  constructor <;> norm_num [slice, Gametes.pA, Gametes.pB]

theorem slice_ld (D : ℝ) : (slice D).D = D := by
  simp only [slice, Gametes.D]
  ring

theorem eq_slice_of_marginals (g : Gametes ℝ) (ht : g.total = 1)
    (hA : g.pA = 1/2) (hB : g.pB = 1/2) : g = slice g.D := by
  rw [Gametes.D_eq_x11_sub ht, hA, hB]
  cases g
  simp only [slice, Gametes.mk.injEq, Gametes.total, Gametes.pA, Gametes.pB] at *
  (repeat' apply And.intro) <;> linarith

theorem slice_injective : Function.Injective slice := by
  intro D E h
  have hh := congrArg Gametes.D h
  simpa only [slice_ld] using hh

private theorem marginal_zero (a b c d D : ℝ) :
    marginalFit (fitness a b c d) (vector (slice D)) 0 =
      (a+b+c+d)/4+interaction a b c d*D := by
  norm_num [marginalFit, fitness, vector, slice, interaction, Fin.sum_univ_four]
  ring

private theorem marginal_one (a b c d D : ℝ) :
    marginalFit (fitness a b c d) (vector (slice D)) 1 =
      (a+b+c+d)/4-interaction a b c d*D := by
  norm_num [marginalFit, fitness, vector, slice, interaction, Fin.sum_univ_four]
  ring

private theorem marginal_two (a b c d D : ℝ) :
    marginalFit (fitness a b c d) (vector (slice D)) 2 =
      (a+b+c+d)/4-interaction a b c d*D := by
  norm_num [marginalFit, fitness, vector, slice, interaction, Fin.sum_univ_four]
  ring

private theorem marginal_three (a b c d D : ℝ) :
    marginalFit (fitness a b c d) (vector (slice D)) 3 =
      (a+b+c+d)/4+interaction a b c d*D := by
  norm_num [marginalFit, fitness, vector, slice, interaction, Fin.sum_univ_four]
  ring

theorem slice_mean (a b c d D : ℝ) :
    multiMeanFit (fitness a b c d) (vector (slice D)) = mean a b c d D := by
  simp only [multiMeanFit, Fin.sum_univ_four, marginal_zero, marginal_one,
    marginal_two, marginal_three]
  norm_num [vector, slice, mean]
  ring

theorem step_slice (a b c d r D : ℝ) (hmean : mean a b c d D ≠ 0) :
    step (fitness a b c d) r (slice D) = slice (nextD a b c d r D) := by
  simp only [step, fromVector, slice_mean, marginal_zero, marginal_one, marginal_two,
    marginal_three, slice_ld]
  norm_num [Gametes.mk.injEq, slice, nextD, vector, fitness, sign]
  (repeat' apply And.intro) <;> field_simp [hmean] <;> unfold mean interaction <;> ring

theorem slice_fixed_iff (a b c d r D : ℝ) (hmean : mean a b c d D ≠ 0) :
    step (fitness a b c d) r (slice D) = slice D ↔
      D = 0 ∨ interaction a b c d*(1/4-4*D^2)=r*d := by
  rw [step_slice a b c d r D hmean, slice_injective.eq_iff]
  unfold nextD
  rw [div_eq_iff hmean]
  have h : D*((a+d)/2-r*d) - D*mean a b c d D =
      D*(interaction a b c d*(1/4-4*D^2)-r*d) := by
    unfold mean interaction
    ring
  rw [← sub_eq_zero, h, mul_eq_zero, sub_eq_zero]

theorem slice_mean_pos (a b c d D : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (he : 0 < interaction a b c d) : 0 < mean a b c d D := by
  unfold mean
  positivity

theorem exists_nonzero_interior_fixed_iff (a b c d r : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (he : 0 < interaction a b c d) (hr : 0 < r) :
    (∃ D : ℝ, 0 < |D| ∧ |D| < 1/4 ∧
      step (fitness a b c d) r (slice D) = slice D) ↔
      r*d < interaction a b c d / 4 := by
  constructor
  · rintro ⟨D,hD,_,hfix⟩
    have hm := slice_mean_pos a b c d D ha hb hc hd he
    have hw := (slice_fixed_iff a b c d r D hm.ne').1 hfix
    rcases hw with hzero | heq
    · simp [hzero] at hD
    · have hn : D ≠ 0 := fun h => by simp [h] at hD
      nlinarith [mul_pos he (sq_pos_of_ne_zero hn)]
  · intro hlt
    let t := 1/4-r*d/interaction a b c d
    have ht : 0 < t := by
      unfold t
      rw [sub_pos, div_lt_iff₀ he]
      linarith
    have ht4 : t < 1/4 := by
      unfold t
      have := div_pos (mul_pos hr hd) he
      linarith
    let D := Real.sqrt t / 2
    have hDp : 0 < D := div_pos (Real.sqrt_pos.2 ht) (by norm_num)
    have hDsq : 4*D^2 = t := by
      dsimp [D]
      rw [div_pow, Real.sq_sqrt ht.le]
      ring
    have hD4 : D < 1/4 := by
      by_contra! hn
      nlinarith [sq_nonneg (D-1/4)]
    refine ⟨D, by simpa [abs_of_pos hDp] using hDp,
      by simpa [abs_of_pos hDp] using hD4, ?_⟩
    apply (slice_fixed_iff a b c d r D (slice_mean_pos a b c d D ha hb hc hd he).ne').2
    right
    rw [hDsq]
    dsimp [t]
    field_simp [he.ne']
    ring

theorem slice_fixed_neg_iff (a b c d r D : ℝ) (hmean : mean a b c d D ≠ 0) :
    step (fitness a b c d) r (slice (-D)) = slice (-D) ↔
      step (fitness a b c d) r (slice D) = slice D := by
  have hmean' : mean a b c d (-D) ≠ 0 := by simpa [mean, neg_sq] using hmean
  rw [slice_fixed_iff a b c d r (-D) hmean', slice_fixed_iff a b c d r D hmean]
  simp

theorem rational_example :
    step (fitness (9/10) (9/10) (9/10) 1) (3/160) (slice (1/8)) = slice (1/8) ∧
    step (fitness (9/10) (9/10) (9/10) 1) (3/160) (slice (-(1/8))) = slice (-(1/8)) := by
  have hm : mean (9/10) (9/10) (9/10) 1 (1/8) ≠ 0 := by norm_num [mean, interaction]
  have hp := (slice_fixed_iff (9/10) (9/10) (9/10) 1 (3/160) (1/8) hm).2
    (Or.inr (by norm_num [interaction]))
  exact ⟨hp, (slice_fixed_neg_iff (9/10) (9/10) (9/10) 1 (3/160) (1/8) hm).2 hp⟩

end Rhone.Dynamics.LewontinKojima
