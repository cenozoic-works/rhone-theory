/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Computation.Ball.Pow
public import Rhone.Computation.Ball.Proof

/-! # Soundness of dyadic ball binary exponentiation and exponent guards -/

@[expose] public section
namespace Rhone.Computation.BallPow

theorem checkExponentBound_eq_true_iff (e : Int) :
    checkExponentBound e = true ↔ -16384 ≤ e ∧ e ≤ 16384 := by
  unfold checkExponentBound
  exact decide_eq_true_iff

theorem checkBallExponent_eq_true_iff (b : Ball.Dyadic) :
    checkBallExponent b = true ↔ -16384 ≤ b.exponent ∧ b.exponent ≤ 16384 :=
  checkExponentBound_eq_true_iff b.exponent

theorem safeRoundBounds_contains_real {lo hi : Rat} {result : Ball.Dyadic} {x : Real} {e : Int}
    (h : safeRoundBounds lo hi e = some result)
    (hx : (lo : Real) ≤ x ∧ x ≤ (hi : Real)) :
    (result.lower : Real) ≤ x ∧ x ≤ (result.upper : Real) := by
  unfold safeRoundBounds at h
  split_ifs at h with he
  have hres : Ball.roundBounds lo hi e = result := Option.some.inj h
  subst result
  exact Ball.roundBounds_contains_real e hx

theorem safeMul_contains_real {a b result : Ball.Dyadic} {x y : Real} {e : Int}
    (h : safeMul a b e = some result)
    (hx : (a.lower : Real) ≤ x ∧ x ≤ (a.upper : Real))
    (hy : (b.lower : Real) ≤ y ∧ y ≤ (b.upper : Real)) :
    (result.lower : Real) ≤ x * y ∧ x * y ≤ (result.upper : Real) := by
  unfold safeMul at h
  split_ifs at h with he
  have hres : Ball.mul a b e = result := Option.some.inj h
  subst result
  exact Ball.mul_contains_real e hx hy

theorem oneBall_contains_one :
    (oneBall.lower : Real) ≤ 1 ∧ 1 ≤ (oneBall.upper : Real) := by
  have hl : oneBall.lower = 1 := by simp [oneBall, Ball.Dyadic.lower, Ball.unit]
  have hu : oneBall.upper = 1 := by simp [oneBall, Ball.Dyadic.upper, Ball.unit]
  simp [hl, hu]

theorem powNatAux_contains_real {acc base : Ball.Dyadic} {a x : Real} (n : Nat) (e : Int)
    (ha : (acc.lower : Real) ≤ a ∧ a ≤ (acc.upper : Real))
    (hx : (base.lower : Real) ≤ x ∧ x ≤ (base.upper : Real)) :
    ((powNatAux acc base n e).lower : Real) ≤ a * x ^ n ∧
      a * x ^ n ≤ ((powNatAux acc base n e).upper : Real) := by
  induction n using Nat.strong_induction_on generalizing acc base a x with
  | h n ih =>
    cases n with
    | zero =>
      simpa [powNatAux] using ha
    | succ k =>
      have hdiv : (k + 1) / 2 < k + 1 := by omega
      have hsq := Ball.mul_contains_real e hx hx
      rw [powNatAux]
      split_ifs with hmod
      · have hacc := Ball.mul_contains_real e ha hx
        have hrec := ih ((k + 1) / 2) hdiv hacc hsq
        have heq : (a * x) * (x * x) ^ ((k + 1) / 2) = a * x ^ (k + 1) := by
          have hk : 2 * ((k + 1) / 2) + 1 = k + 1 := by omega
          calc
            (a * x) * (x * x) ^ ((k + 1) / 2)
                = a * (x * (x ^ 2) ^ ((k + 1) / 2)) := by rw [pow_two]; ring
            _ = a * (x * x ^ (2 * ((k + 1) / 2))) := by rw [pow_mul]
            _ = a * x ^ (2 * ((k + 1) / 2) + 1) := by rw [pow_succ]; ring
            _ = a * x ^ (k + 1) := by rw [hk]
        simpa only [heq] using hrec
      · have hrec := ih ((k + 1) / 2) hdiv ha hsq
        have heq : a * (x * x) ^ ((k + 1) / 2) = a * x ^ (k + 1) := by
          have hk : 2 * ((k + 1) / 2) = k + 1 := by omega
          calc
            a * (x * x) ^ ((k + 1) / 2)
                = a * (x ^ 2) ^ ((k + 1) / 2) := by rw [pow_two]
            _ = a * x ^ (2 * ((k + 1) / 2)) := by rw [pow_mul]
            _ = a * x ^ (k + 1) := by rw [hk]
        simpa only [heq] using hrec

theorem mem_powNat {b : Ball.Dyadic} {x : Real} (n : Nat) (e : Int)
    (hx : (b.lower : Real) ≤ x ∧ x ≤ (b.upper : Real)) :
    ((powNat b n e).lower : Real) ≤ x ^ n ∧ x ^ n ≤ ((powNat b n e).upper : Real) := by
  simpa [powNat] using powNatAux_contains_real n e oneBall_contains_one hx

theorem mem_powNatSafe {b result : Ball.Dyadic} {x : Real} {n : Nat} {e : Int}
    (h : powNatSafe b n e = some result)
    (hx : (b.lower : Real) ≤ x ∧ x ≤ (b.upper : Real)) :
    (result.lower : Real) ≤ x ^ n ∧ x ^ n ≤ (result.upper : Real) := by
  unfold powNatSafe at h
  split_ifs at h with hguard
  have hres : powNat b n e = result := Option.some.inj h
  subst result
  exact mem_powNat n e hx

theorem mem_powInt {b result : Ball.Dyadic} {x : Real} {z e : Int}
    (h : powInt b z e = some result)
    (hx : (b.lower : Real) ≤ x ∧ x ≤ (b.upper : Real)) :
    (result.lower : Real) ≤ x ^ z ∧ x ^ z ≤ (result.upper : Real) := by
  unfold powInt at h
  split_ifs at h with hz
  · have hres : powNat b z.toNat e = result := Option.some.inj h
    subst result
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hz
    simpa [zpow_natCast] using mem_powNat n e hx
  · cases hr : Ball.reciprocal b e with
    | none =>
      simp [hr] at h
    | some r =>
      simp only [hr, Option.map_some, Option.some.injEq] at h
      subst result
      have hrec := Ball.reciprocal_contains_real e hr hx
      have hpow := mem_powNat (-z).toNat e hrec
      have hneg : 0 ≤ -z := by omega
      obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hneg
      have hzn : z = -(n : Int) := by omega
      have htoNat : (-z).toNat = n := by omega
      have heq : (1 / x) ^ (-z).toNat = x ^ z := by
        rw [htoNat, hzn, one_div, inv_pow, zpow_neg, zpow_natCast]
      simpa only [heq] using hpow

theorem mem_powIntSafe {b result : Ball.Dyadic} {x : Real} {z e : Int}
    (h : powIntSafe b z e = some result)
    (hx : (b.lower : Real) ≤ x ∧ x ≤ (b.upper : Real)) :
    (result.lower : Real) ≤ x ^ z ∧ x ^ z ≤ (result.upper : Real) := by
  unfold powIntSafe at h
  split_ifs at h with hguard
  exact mem_powInt h hx

theorem witness_ball_pow_and_guard :
    checkExponentBound (-64) = true ∧
    checkExponentBound 20000 = false ∧
    (powNat ⟨3, -1, 0⟩ 5 (-10)).lower ≤ (243 / 32 : Rat) ∧
    (243 / 32 : Rat) ≤ (powNat ⟨3, -1, 0⟩ 5 (-10)).upper := by
  decide +kernel

end Rhone.Computation.BallPow
