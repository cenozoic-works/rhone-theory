/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Computation.Ball.Limbs
public import Rhone.Computation.Ball.FixedLogProof

/-! # Universal limb multiply-accumulate bounds and conservation -/

@[expose] public section
namespace Rhone.Computation.BallLimbs

theorem accumulator_bound {base a b current carry : Nat} (hb : 0 < base)
    (ha : a < base) (hoperand : b < base) (hc : current < base) (hk : carry < base) :
    a * b + current + carry < base * base := by
  let top := base-1
  have he : base = top + 1 := by dsimp [top]; omega
  have ha' : a ≤ top := by omega
  have hb' : b ≤ top := by omega
  have hc' : current ≤ top := by omega
  have hk' : carry ≤ top := by omega
  have hm := Nat.mul_le_mul ha' hb'
  rw [he]
  nlinarith

theorem mac_value (base a b current carry : Nat) :
    (mac base a b current carry).1 + base * (mac base a b current carry).2 =
      a * b + current + carry := by
  exact Nat.mod_add_div _ _

theorem mac_limb_bound (a b current carry : Nat) {base : Nat} (hb : 0 < base) :
    (mac base a b current carry).1 < base := by
  exact Nat.mod_lt _ hb

theorem mac_carry_bound {base a b current carry : Nat} (hb : 0 < base)
    (ha : a < base) (hoperand : b < base) (hc : current < base) (hk : carry < base) :
    (mac base a b current carry).2 < base := by
  exact (Nat.div_lt_iff_lt_mul hb).mpr (accumulator_bound hb ha hoperand hc hk)

theorem row_value {base a carry : Nat} {operands current result : List Nat}
    (success : row base a operands current carry = some result) :
    value base result = a * value base operands + value base current + carry := by
  induction operands generalizing current carry result with
  | nil =>
    cases current with
    | nil =>
      simp only [row,Option.some.injEq] at success
      subst result
      simp [value]
    | cons c cs => simp [row] at success
  | cons b bs ih =>
    cases current with
    | nil => simp [row] at success
    | cons c cs =>
      cases hr : row base a bs cs (mac base a b c carry).2 with
      | none => simp only [row,hr,Option.map_none] at success; contradiction
      | some rest =>
        simp only [row,hr,Option.map_some,Option.some.injEq] at success
        subst result
        have h := ih hr
        have hm := mac_value base a b c carry
        change (mac base a b c carry).1 + base * value base rest =
          a * (b + base * value base bs) + (c + base * value base cs) + carry
        rw [h]
        nlinarith [hm]

theorem row_bounded {base a carry : Nat} {operands current result : List Nat}
    (hb : 0 < base) (ha : a < base) (hk : carry < base)
    (ho : ∀ d ∈ operands, d < base) (hc : ∀ d ∈ current, d < base)
    (success : row base a operands current carry = some result) :
    ∀ d ∈ result, d < base := by
  induction operands generalizing current carry result with
  | nil =>
    cases current with
    | nil =>
      simp only [row,Option.some.injEq] at success
      subst result
      simpa using hk
    | cons c cs => simp [row] at success
  | cons b bs ih =>
    cases current with
    | nil => simp [row] at success
    | cons c cs =>
      have hoperand : b < base := ho b (by simp)
      have hcurrent : c < base := hc c (by simp)
      have hostail : ∀ d ∈ bs, d < base := fun d hd => ho d (by simp [hd])
      have hcstail : ∀ d ∈ cs, d < base := fun d hd => hc d (by simp [hd])
      cases hr : row base a bs cs (mac base a b c carry).2 with
      | none => simp only [row,hr,Option.map_none] at success; contradiction
      | some rest =>
        simp only [row,hr,Option.map_some,Option.some.injEq] at success
        subst result
        have hcarry := mac_carry_bound hb ha hoperand hcurrent hk
        have hrest := ih hcarry hostail hcstail hr
        intro d hd
        rcases List.mem_cons.mp hd with heq | hmem
        · subst d
          exact mac_limb_bound a b c carry hb
        · exact hrest d hmem

theorem row_length {base a carry : Nat} {operands current result : List Nat}
    (success : row base a operands current carry = some result) :
    operands.length = current.length ∧ result.length = operands.length + 1 := by
  induction operands generalizing current carry result with
  | nil =>
    cases current with
    | nil =>
      simp only [row,Option.some.injEq] at success
      subst result
      simp
    | cons c cs => simp [row] at success
  | cons b bs ih =>
    cases current with
    | nil => simp [row] at success
    | cons c cs =>
      cases hr : row base a bs cs (mac base a b c carry).2 with
      | none => simp only [row,hr,Option.map_none] at success; contradiction
      | some rest =>
        simp only [row,hr,Option.map_some,Option.some.injEq] at success
        subst result
        have h := ih hr
        simp only [List.length_cons]
        omega

theorem row_succeeds {base a carry : Nat} {operands current : List Nat}
    (lengths : operands.length = current.length) :
    ∃ result, row base a operands current carry = some result := by
  induction operands generalizing current carry with
  | nil =>
    cases current with
    | nil => exact ⟨[carry],rfl⟩
    | cons c cs => simp at lengths
  | cons b bs ih =>
    cases current with
    | nil => simp at lengths
    | cons c cs =>
      have hlength : bs.length = cs.length := by simpa using lengths
      obtain ⟨rest,hr⟩ := ih (carry := (mac base a b c carry).2) hlength
      refine ⟨(mac base a b c carry).1::rest,?_⟩
      simp only [row,hr,Option.map_some]

end Rhone.Computation.BallLimbs
