/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.Moran.Ibd
public import Rhone.Coalescent.CanningsInbreedingEffective

/-! # Founder identity by descent across neutral Moran census changes -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain.MoranVaryingIbd

open Finset EffectiveSize
open Rhone.Coalescent.EffectiveSize (distinctCopyIbd_eq_sum_sub)

def cloneRoster {N : ℕ} {A : Type*} (g : Fin N → A) (parent : Fin N) : Fin (N + 1) → A :=
  Fin.snoc g (g parent)

def deathRoster {N : ℕ} {A : Type*} (g : Fin (N + 1) → A) (victim : Fin (N + 1)) : Fin N → A :=
  fun i => g (victim.succAbove i)

def cloneDistinctIbd {N : ℕ} {A : Type*} [DecidableEq A] (g : Fin N → A) : ℝ :=
  (∑ j : Fin N, distinctCopyIbd (N + 1) (cloneRoster g j)) / (N : ℝ)

def cloneWithReplIbd {N : ℕ} {A : Type*} [DecidableEq A] (g : Fin N → A) : ℝ :=
  (∑ j : Fin N, offspringCopyIbd (N + 1) (cloneRoster g j)) / (N : ℝ)

def deathDistinctIbd {N : ℕ} {A : Type*} [DecidableEq A] (g : Fin (N + 1) → A) : ℝ :=
  (∑ d : Fin (N + 1), distinctCopyIbd N (deathRoster g d)) / ((N + 1 : ℕ) : ℝ)

def deathWithReplIbd {N : ℕ} {A : Type*} [DecidableEq A] (g : Fin (N + 1) → A) : ℝ :=
  (∑ d : Fin (N + 1), offspringCopyIbd N (deathRoster g d)) / ((N + 1 : ℕ) : ℝ)

def replaceDistinctIbd {N : ℕ} {A : Type*} [DecidableEq A] (g : Fin N → A) : ℝ :=
  (∑ d : Fin N, ∑ p : Fin N, distinctCopyIbd N (MoranIbd.replaceCopy g d p)) / (N : ℝ) ^ 2

def replaceWithReplIbd {N : ℕ} {A : Type*} [DecidableEq A] (g : Fin N → A) : ℝ :=
  (∑ d : Fin N, ∑ p : Fin N, offspringCopyIbd N (MoranIbd.replaceCopy g d p)) / (N : ℝ) ^ 2

private theorem sum_clone_matches {N : ℕ} {A : Type*} [DecidableEq A]
    (g : Fin N → A) (j : Fin N) :
    (∑ x : Fin (N + 1), ∑ y : Fin (N + 1),
        if cloneRoster g j x = cloneRoster g j y then (1 : ℝ) else 0) =
      (∑ x : Fin N, ∑ y : Fin N, if g x = g y then (1 : ℝ) else 0) +
        2 * (∑ x : Fin N, if g x = g j then (1 : ℝ) else 0) + 1 := by
  rw [Fin.sum_univ_castSucc]
  have hcast (x : Fin N) :
      (∑ y : Fin (N + 1),
          if cloneRoster g j x.castSucc = cloneRoster g j y then (1 : ℝ) else 0) =
        (∑ y : Fin N, if g x = g y then (1 : ℝ) else 0) +
          (if g x = g j then (1 : ℝ) else 0) := by
    rw [Fin.sum_univ_castSucc]
    simp only [cloneRoster, Fin.snoc_castSucc, Fin.snoc_last]
  have hlast :
      (∑ y : Fin (N + 1),
          if cloneRoster g j (Fin.last N) = cloneRoster g j y then (1 : ℝ) else 0) =
        (∑ y : Fin N, if g y = g j then (1 : ℝ) else 0) + 1 := by
    rw [Fin.sum_univ_castSucc]
    simp only [cloneRoster, Fin.snoc_castSucc, Fin.snoc_last, ite_true]
    congr 1
    apply sum_congr rfl
    intro y _
    simp only [eq_comm]
  simp_rw [hcast, sum_add_distrib, hlast]
  ring

/-- Source: durrett2008, sec. 1.2, proof of Thm. 1.3, p. 7; sec. 5.2, pp. 165–166. -/
theorem clone_distinct_ibd_affine {N : ℕ} {A : Type*} [DecidableEq A]
    (hN : 2 ≤ N) (g : Fin N → A) :
    cloneDistinctIbd g =
      2 / ((N : ℝ) * ((N : ℝ) + 1)) +
        (1 - 2 / ((N : ℝ) * ((N : ℝ) + 1))) * distinctCopyIbd N g := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
  have hNm1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  have hNm10 : (N : ℝ) - 1 ≠ 0 := by
    have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  set S : ℝ := ∑ x : Fin N, ∑ y : Fin N, if g x = g y then (1 : ℝ) else 0
  have hF : distinctCopyIbd N g = (S - (N : ℝ)) / ((N : ℝ) * ((N : ℝ) - 1)) := by
    rw [distinctCopyIbd_eq_sum_sub, hNm1, mul_one_div]
  have hS : S = (N : ℝ) + (N : ℝ) * ((N : ℝ) - 1) * distinctCopyIbd N g := by
    have h1 := (eq_div_iff (mul_ne_zero hN0 hNm10)).mp hF
    linarith
  have hlhs (j : Fin N) :
      distinctCopyIbd (N + 1) (cloneRoster g j) =
        (S + 2 * (∑ x : Fin N, if g x = g j then (1 : ℝ) else 0) + 1 - ((N : ℝ) + 1)) *
          (1 / (((N : ℝ) + 1) * (N : ℝ))) := by
    rw [distinctCopyIbd_eq_sum_sub, sum_clone_matches]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    rfl
  unfold cloneDistinctIbd
  simp_rw [hlhs]
  rw [← sum_mul]
  have hsum : (∑ j : Fin N,
      (S + 2 * (∑ x : Fin N, if g x = g j then (1 : ℝ) else 0) + 1 - ((N : ℝ) + 1))) =
      (N : ℝ) * (S - (N : ℝ)) + 2 * S := by
    have hpt (j : Fin N) :
        S + 2 * (∑ x : Fin N, if g x = g j then (1 : ℝ) else 0) + 1 - ((N : ℝ) + 1) =
          (S - (N : ℝ)) + 2 * (∑ x : Fin N, if g x = g j then (1 : ℝ) else 0) := by ring
    simp_rw [hpt, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_sum]
    congr 1
    congr 1
    rw [sum_comm]
  rw [hsum, hS]
  field_simp [hN0, hN1]
  ring

theorem clone_distinct_ibd_expanded {N : ℕ} {A : Type*} [DecidableEq A]
    (hN : 2 ≤ N) (g : Fin N → A) :
    cloneDistinctIbd g =
      (1 - 2 / ((N : ℝ) + 1)) * distinctCopyIbd N g +
        (2 / ((N : ℝ) + 1)) * (1 / (N : ℝ) + (1 - 1 / (N : ℝ)) * distinctCopyIbd N g) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
  rw [clone_distinct_ibd_affine hN g]
  field_simp [hN0, hN1]
  ring

theorem clone_withRepl_ibd {N : ℕ} {A : Type*} [DecidableEq A]
    (hN : 2 ≤ N) (g : Fin N → A) :
    1 - cloneWithReplIbd g =
      (1 - 1 / ((N : ℝ) + 1) ^ 2) * (1 - offspringCopyIbd N g) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
  have hw : cloneWithReplIbd g =
      1 / ((N : ℝ) + 1) + (1 - 1 / ((N : ℝ) + 1)) * cloneDistinctIbd g := by
    unfold cloneWithReplIbd cloneDistinctIbd
    simp_rw [offspring_copy_ibd_recursion (N + 1) (by omega), Nat.cast_add, Nat.cast_one]
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum,
      add_div, mul_div_cancel_left₀ _ hN0, mul_div_assoc]
  rw [hw, clone_distinct_ibd_affine hN g, offspring_copy_ibd_recursion N hN g]
  field_simp [hN0, hN1]
  ring

private theorem sum_succAbove_eq_sub {N : ℕ} (d : Fin (N + 1)) (f : Fin (N + 1) → ℝ) :
    (∑ i : Fin N, f (d.succAbove i)) = (∑ x : Fin (N + 1), f x) - f d := by
  linarith [Fin.sum_univ_succAbove f d]

private theorem sum_death_matches {N : ℕ} {A : Type*} [DecidableEq A]
    (g : Fin (N + 1) → A) (d : Fin (N + 1)) :
    (∑ i : Fin N, ∑ j : Fin N,
        if deathRoster g d i = deathRoster g d j then (1 : ℝ) else 0) =
      (∑ x : Fin (N + 1), ∑ y : Fin (N + 1), if g x = g y then (1 : ℝ) else 0) -
        (∑ x : Fin (N + 1), if g x = g d then (1 : ℝ) else 0) -
        (∑ y : Fin (N + 1), if g d = g y then (1 : ℝ) else 0) + 1 := by
  unfold deathRoster
  have hinner (i : Fin N) :
      (∑ j : Fin N, if g (d.succAbove i) = g (d.succAbove j) then (1 : ℝ) else 0) =
        (∑ y : Fin (N + 1), if g (d.succAbove i) = g y then (1 : ℝ) else 0) -
          (if g (d.succAbove i) = g d then (1 : ℝ) else 0) :=
    sum_succAbove_eq_sub d (fun y => if g (d.succAbove i) = g y then (1 : ℝ) else 0)
  simp_rw [hinner, sum_sub_distrib]
  rw [sum_succAbove_eq_sub d (fun x => ∑ y : Fin (N + 1), if g x = g y then (1 : ℝ) else 0),
    sum_succAbove_eq_sub d (fun x => if g x = g d then (1 : ℝ) else 0)]
  simp only [ite_true]
  ring

/-- Source: durrett2008, sec. 1.2, proof of Thm. 1.3, p. 7; sec. 5.2, pp. 165–166. -/
theorem death_distinct_ibd {N : ℕ} {A : Type*} [DecidableEq A]
    (hN : 2 ≤ N) (g : Fin (N + 1) → A) :
    deathDistinctIbd g = distinctCopyIbd (N + 1) g := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
  have hNm1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  have hNm10 : (N : ℝ) - 1 ≠ 0 := by
    have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  set S : ℝ := ∑ x : Fin (N + 1), ∑ y : Fin (N + 1), if g x = g y then (1 : ℝ) else 0
  unfold deathDistinctIbd
  simp_rw [distinctCopyIbd_eq_sum_sub, sum_death_matches]
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, hNm1]
  rw [← sum_mul]
  have hsum : (∑ d : Fin (N + 1),
      (S - (∑ x : Fin (N + 1), if g x = g d then (1 : ℝ) else 0) -
        (∑ y : Fin (N + 1), if g d = g y then (1 : ℝ) else 0) + 1 - (N : ℝ))) =
      ((N : ℝ) - 1) * (S - ((N : ℝ) + 1)) := by
    have hpt (d : Fin (N + 1)) :
        S - (∑ x : Fin (N + 1), if g x = g d then (1 : ℝ) else 0) -
            (∑ y : Fin (N + 1), if g d = g y then (1 : ℝ) else 0) + 1 - (N : ℝ) =
          (S + 1 - (N : ℝ)) -
            (∑ x : Fin (N + 1), if g x = g d then (1 : ℝ) else 0) -
            (∑ y : Fin (N + 1), if g d = g y then (1 : ℝ) else 0) := by ring
    simp_rw [hpt, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one]
    have hswap : (∑ d : Fin (N + 1), ∑ x : Fin (N + 1), if g x = g d then (1 : ℝ) else 0) = S :=
      sum_comm
    rw [hswap]
    change ((N : ℝ) + 1) * (S + 1) - ((N : ℝ) + 1) * (N : ℝ) - S - S = _
    ring
  rw [hsum]
  field_simp [hN0, hN1, hNm10]
  ring

theorem death_withRepl_ibd {N : ℕ} {A : Type*} [DecidableEq A]
    (hN : 2 ≤ N) (g : Fin (N + 1) → A) :
    1 - deathWithReplIbd g =
      (1 - 1 / (N : ℝ) ^ 2) * (1 - offspringCopyIbd (N + 1) g) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
  have hw : deathWithReplIbd g =
      1 / (N : ℝ) + (1 - 1 / (N : ℝ)) * deathDistinctIbd g := by
    unfold deathWithReplIbd deathDistinctIbd
    simp_rw [offspring_copy_ibd_recursion N hN]
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum,
      add_div, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)), mul_div_assoc]
  rw [hw, death_distinct_ibd hN g, offspring_copy_ibd_recursion (N + 1) (by omega) g]
  simp only [Nat.cast_add, Nat.cast_one]
  field_simp [hN0, hN1]
  ring

theorem replace_distinct_ibd_eq_moran {N : ℕ} {A : Type*} [DecidableEq A] (hN : 2 ≤ N)
    (g : Fin N → A) :
    replaceDistinctIbd g = MoranIbd.nextDistinctCopyIbd g (fun _ => 1 / (N : ℝ)) := by
  have hEq (d p : Fin N) :
      distinctCopyIbd N (MoranIbd.replaceCopy g d p) =
        ∑ ab : Fin N × Fin N, distinctCopyPairMass N ab *
          MoranIbd.same (MoranIbd.replaceCopy g d p ab.1)
            (MoranIbd.replaceCopy g d p ab.2) := by
    rw [distinct_copy_ibd_pushforward]
    apply sum_congr rfl
    intro ab _
    by_cases h : MoranIbd.replaceCopy g d p ab.1 = MoranIbd.replaceCopy g d p ab.2 <;>
      simp [MoranIbd.same, h]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold replaceDistinctIbd MoranIbd.nextDistinctCopyIbd MoranIbd.pairIbd
  simp_rw [hEq]
  calc
    _ = (∑ ab : Fin N × Fin N, distinctCopyPairMass N ab *
          (∑ d : Fin N, ∑ p : Fin N,
            MoranIbd.same (MoranIbd.replaceCopy g d p ab.1)
              (MoranIbd.replaceCopy g d p ab.2))) / (N : ℝ) ^ 2 := by
      congr 1
      rw [sum_comm]
      calc
        _ = ∑ p : Fin N, ∑ ab : Fin N × Fin N, ∑ d : Fin N,
              distinctCopyPairMass N ab * MoranIbd.same (MoranIbd.replaceCopy g d p ab.1)
                (MoranIbd.replaceCopy g d p ab.2) := by
          apply sum_congr rfl
          intro p _
          rw [sum_comm]
        _ = ∑ ab : Fin N × Fin N, ∑ d : Fin N, ∑ p : Fin N,
              distinctCopyPairMass N ab * MoranIbd.same (MoranIbd.replaceCopy g d p ab.1)
                (MoranIbd.replaceCopy g d p ab.2) := by
          rw [sum_comm]
          apply sum_congr rfl
          intro ab _
          rw [sum_comm]
        _ = _ := by
          apply sum_congr rfl
          intro ab _
          simp only [mul_sum]
    _ = ∑ ab : Fin N × Fin N, distinctCopyPairMass N ab *
          ((∑ d : Fin N, ∑ p : Fin N,
            (1 / (N : ℝ)) * MoranIbd.same (MoranIbd.replaceCopy g d p ab.1)
              (MoranIbd.replaceCopy g d p ab.2)) / (N : ℝ)) := by
      rw [sum_div]
      apply sum_congr rfl
      intro ab _
      simp only [← mul_sum]
      field_simp [hN0]

theorem replace_distinct_ibd {N : ℕ} {A : Type*} [DecidableEq A] (hN : 2 ≤ N) (g : Fin N → A) :
    replaceDistinctIbd g =
      2 / (N : ℝ) ^ 2 + (1 - 2 / (N : ℝ) ^ 2) * distinctCopyIbd N g := by
  rw [replace_distinct_ibd_eq_moran hN g, MoranIbd.neutral_moran_ibd hN g]

theorem replace_withRepl_ibd {N : ℕ} {A : Type*} [DecidableEq A] (hN : 2 ≤ N) (g : Fin N → A) :
    1 - replaceWithReplIbd g =
      (1 - 2 / (N : ℝ) ^ 2) * (1 - offspringCopyIbd N g) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hw : replaceWithReplIbd g =
      1 / (N : ℝ) + (1 - 1 / (N : ℝ)) * replaceDistinctIbd g := by
    unfold replaceWithReplIbd replaceDistinctIbd
    simp_rw [offspring_copy_ibd_recursion N hN]
    simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
    field_simp [hN0]
  rw [hw, replace_distinct_ibd hN g, offspring_copy_ibd_recursion N hN g]
  field_simp [hN0]
  ring

/-- A weighted parental-map step from census `P` to census `C`. -/
structure RosterMove (P C : ℕ) (Ω : Type*) [Fintype Ω] where
  w : Ω → ℝ
  parent : Ω → Fin C → Fin P
  w_nonneg : ∀ ω, 0 ≤ w ω
  sum_w : ∑ ω, w ω = 1

def RosterMove.expectIbd {P C : ℕ} {Ω A : Type*} [Fintype Ω] [DecidableEq A]
    (M : RosterMove P C Ω) (g : Fin P → A) : ℝ :=
  ∑ ω, M.w ω * distinctCopyIbd C (g ∘ M.parent ω)

def RosterMove.HasNonIbdFactor {P C : ℕ} {Ω : Type*} [Fintype Ω]
    (A : Type*) [DecidableEq A] (M : RosterMove P C Ω) (a : ℝ) : Prop :=
  ∀ g : Fin P → A, 1 - M.expectIbd g = a * (1 - distinctCopyIbd P g)

def RosterMove.compose {P M C : ℕ} {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    (M₁ : RosterMove P M Ω₁) (M₂ : RosterMove M C Ω₂) : RosterMove P C (Ω₁ × Ω₂) where
  w e := M₁.w e.1 * M₂.w e.2
  parent e := M₁.parent e.1 ∘ M₂.parent e.2
  w_nonneg e := mul_nonneg (M₁.w_nonneg e.1) (M₂.w_nonneg e.2)
  sum_w := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum, M₂.sum_w, mul_one, M₁.sum_w]

theorem RosterMove.compose_nonIbdFactor {P M C : ℕ} {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    {A : Type*} [DecidableEq A]
    {M₁ : RosterMove P M Ω₁} {M₂ : RosterMove M C Ω₂} {a b : ℝ}
    (ha : M₁.HasNonIbdFactor A a) (hb : M₂.HasNonIbdFactor A b) :
    (M₁.compose M₂).HasNonIbdFactor A (a * b) := by
  intro g
  have hexp : (M₁.compose M₂).expectIbd g =
      ∑ ω₁, M₁.w ω₁ * M₂.expectIbd (g ∘ M₁.parent ω₁) := by
    unfold RosterMove.expectIbd RosterMove.compose
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro ω₁ _
    rw [mul_sum]
    apply sum_congr rfl
    intro ω₂ _
    rw [mul_assoc]
    rfl
  have h1 : 1 - (M₁.compose M₂).expectIbd g =
      ∑ ω₁, M₁.w ω₁ * (1 - M₂.expectIbd (g ∘ M₁.parent ω₁)) := by
    rw [hexp]
    simp only [mul_sub, mul_one, sum_sub_distrib, M₁.sum_w]
  have hstep (ω₁ : Ω₁) :
      M₁.w ω₁ * (1 - M₂.expectIbd (g ∘ M₁.parent ω₁)) =
        b * (M₁.w ω₁ * (1 - distinctCopyIbd M (g ∘ M₁.parent ω₁))) := by
    rw [hb (g ∘ M₁.parent ω₁)]
    ring
  rw [h1]
  simp_rw [hstep, ← mul_sum]
  have h2 : (∑ ω₁, M₁.w ω₁ * (1 - distinctCopyIbd M (g ∘ M₁.parent ω₁))) =
      1 - M₁.expectIbd g := by
    unfold RosterMove.expectIbd
    simp only [mul_sub, mul_one, sum_sub_distrib, M₁.sum_w]
  rw [h2, ha g]
  ring

def cloneMove (N : ℕ) (hN : 0 < N) : RosterMove N (N + 1) (Fin N) where
  w _ := 1 / (N : ℝ)
  parent j := Fin.snoc id j
  w_nonneg _ := by positivity
  sum_w := by
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    simp [nsmul_eq_mul, hN0]

def deathMove (N : ℕ) : RosterMove (N + 1) N (Fin (N + 1)) where
  w _ := 1 / ((N + 1 : ℕ) : ℝ)
  parent d := d.succAbove
  w_nonneg _ := by positivity
  sum_w := by
    have hN1 : ((N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div_cancel hN1]

def replaceMove (N : ℕ) (hN : 0 < N) : RosterMove N N (Fin N × Fin N) where
  w _ := 1 / (N : ℝ) ^ 2
  parent dp x := if x = dp.1 then dp.2 else x
  w_nonneg _ := by positivity
  sum_w := by
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_mul]
    field_simp [hN0]

theorem cloneMove_nonIbdFactor (A : Type*) [DecidableEq A] (N : ℕ) (hN : 2 ≤ N) :
    (cloneMove N (by omega)).HasNonIbdFactor A (1 - 2 / ((N : ℝ) * ((N : ℝ) + 1))) := by
  intro g
  have he : (cloneMove N (by omega)).expectIbd g = cloneDistinctIbd g := by
    change (∑ j : Fin N, (1 / (N : ℝ)) * distinctCopyIbd (N + 1) (g ∘ Fin.snoc id j)) =
      (∑ j : Fin N, distinctCopyIbd (N + 1) (cloneRoster g j)) / (N : ℝ)
    have hfn (j : Fin N) : g ∘ Fin.snoc (id : Fin N → Fin N) j = cloneRoster g j := by
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simp [cloneRoster]
      · intro k; simp [cloneRoster]
    simp_rw [hfn]
    rw [← mul_sum, one_div, mul_comm, ← div_eq_mul_inv]
  rw [he, clone_distinct_ibd_affine hN g]
  ring

theorem deathMove_nonIbdFactor (A : Type*) [DecidableEq A] (N : ℕ) (hN : 2 ≤ N) :
    (deathMove N).HasNonIbdFactor A 1 := by
  intro g
  have he : (deathMove N).expectIbd g = deathDistinctIbd g := by
    change (∑ d : Fin (N + 1), (1 / ((N + 1 : ℕ) : ℝ)) * distinctCopyIbd N (deathRoster g d)) =
      (∑ d : Fin (N + 1), distinctCopyIbd N (deathRoster g d)) / ((N + 1 : ℕ) : ℝ)
    rw [← mul_sum, one_div, mul_comm, ← div_eq_mul_inv]
  rw [he, death_distinct_ibd hN g, one_mul]

theorem replaceMove_nonIbdFactor (A : Type*) [DecidableEq A] (N : ℕ) (hN : 2 ≤ N) :
    (replaceMove N (by omega)).HasNonIbdFactor A (1 - 2 / (N : ℝ) ^ 2) := by
  intro g
  have he : (replaceMove N (by omega)).expectIbd g = replaceDistinctIbd g := by
    change (∑ dp : Fin N × Fin N,
        (1 / (N : ℝ) ^ 2) * distinctCopyIbd N (g ∘ fun x => if x = dp.1 then dp.2 else x)) =
      (∑ d : Fin N, ∑ p : Fin N, distinctCopyIbd N (MoranIbd.replaceCopy g d p)) / (N : ℝ) ^ 2
    rw [Fintype.sum_prod_type]
    have hfn (d p : Fin N) :
        g ∘ (fun x : Fin N => if x = d then p else x) = MoranIbd.replaceCopy g d p := by
      funext x
      by_cases hx : x = d <;> simp [MoranIbd.replaceCopy, hx]
    simp_rw [hfn, ← mul_sum]
    rw [one_div, mul_comm, ← div_eq_mul_inv]
  rw [he, replace_distinct_ibd hN g]
  ring

def exampleSchedule :=
  (((replaceMove 3 (by decide)).compose (cloneMove 3 (by decide))).compose
    (deathMove 3)).compose (cloneMove 3 (by decide))

theorem exampleSchedule_nonIbdFactor (A : Type*) [DecidableEq A] :
    exampleSchedule.HasNonIbdFactor A (175 / 324) := by
  have h := RosterMove.compose_nonIbdFactor
    (RosterMove.compose_nonIbdFactor
      (RosterMove.compose_nonIbdFactor (replaceMove_nonIbdFactor A 3 (by decide))
        (cloneMove_nonIbdFactor A 3 (by decide)))
      (deathMove_nonIbdFactor A 3 (by decide)))
    (cloneMove_nonIbdFactor A 3 (by decide))
  norm_num at h
  exact h

end Rhone.MarkovChain.MoranVaryingIbd
