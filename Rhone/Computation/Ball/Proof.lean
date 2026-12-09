/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Computation.Ball.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Rat.Cast.Lemmas

/-! # Containment of executable integer dyadic rounding -/

@[expose] public section
namespace Rhone.Computation.Ball

theorem unit_eq (e : Int) : unit e = (2 : Rat) ^ e := by
  unfold unit
  split
  · rename_i h
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
    simp [zpow_natCast]
  · rename_i h
    obtain ⟨n, hn⟩ := Int.exists_eq_neg_ofNat (Int.le_of_lt (Int.not_le.mp h))
    subst hn
    simp [zpow_neg, zpow_natCast]

theorem unit_pos (e : Int) : 0 < unit e := by rw [unit_eq]; positivity

theorem lower_le_upper (b : Dyadic) : b.lower ≤ b.upper := by
  unfold Dyadic.lower Dyadic.upper
  apply mul_le_mul_of_nonneg_right _ (unit_pos _).le
  exact_mod_cast (show b.mantissa - (b.radius : Int) ≤ b.mantissa + (b.radius : Int) by omega)

theorem encloseIntegers_bounds (lo hi e : Int) :
    (encloseIntegers lo hi e).mantissa - ((encloseIntegers lo hi e).radius : Int) ≤ lo ∧
    hi ≤ (encloseIntegers lo hi e).mantissa + ((encloseIntegers lo hi e).radius : Int) := by
  dsimp [encloseIntegers]
  have h := Int.self_le_toNat (max ((lo+hi)/2-lo) (hi-(lo+hi)/2))
  have hl := le_max_left ((lo+hi)/2-lo) (hi-(lo+hi)/2)
  have hr := le_max_right ((lo+hi)/2-lo) (hi-(lo+hi)/2)
  omega

theorem floor_eq (x : Rat) : x.floor = ⌊x⌋ := by rw [Rat.floor_def', Rat.floor_def]

theorem roundBounds_bounds (lo hi : Rat) (e : Int) :
    (roundBounds lo hi e).lower ≤ lo ∧ hi ≤ (roundBounds lo hi e).upper := by
  have hq := unit_pos e
  have h := encloseIntegers_bounds (lo/unit e).floor (-(-hi/unit e).floor) e
  have hl : ((lo/unit e).floor : Rat) ≤ lo/unit e := by rw [floor_eq]; exact Int.floor_le _
  have hh : hi/unit e ≤ ((-(-hi/unit e).floor : Int) : Rat) := by
    have hf := Int.floor_le (-hi/unit e)
    rw [← floor_eq] at hf
    have hn := neg_le_neg hf
    simpa only [neg_div, neg_neg, Int.cast_neg] using hn
  have hleft :
      ((((roundBounds lo hi e).mantissa - ((roundBounds lo hi e).radius : Int)) : Int) : Rat) ≤
        ((lo/unit e).floor : Rat) := by exact_mod_cast h.1
  have hright : ((-(-hi/unit e).floor : Int) : Rat) ≤
      ((((roundBounds lo hi e).mantissa + ((roundBounds lo hi e).radius : Int)) : Int) : Rat) := by
    exact_mod_cast h.2
  have he : (roundBounds lo hi e).exponent = e := rfl
  constructor
  · unfold Dyadic.lower
    rw [he]
    have hm := mul_le_mul_of_nonneg_right (hleft.trans hl) hq.le
    simpa [div_mul_cancel₀ _ (ne_of_gt hq)] using hm
  · unfold Dyadic.upper
    rw [he]
    have hm := mul_le_mul_of_nonneg_right (hh.trans hright) hq.le
    simpa [div_mul_cancel₀ _ (ne_of_gt hq)] using hm

theorem roundBounds_point_radius (x : Rat) (e : Int) :
    (roundBounds x x e).radius ≤ 1 := by
  have hc : -(-x / unit e).floor = ⌈x / unit e⌉ := by
    rw [neg_div, floor_eq, ← Int.ceil_neg, neg_neg]
  have hl := Int.floor_le_ceil (x/unit e)
  have hh := Int.ceil_le_floor_add_one (x/unit e)
  simp only [roundBounds, encloseIntegers]
  simp only [hc]
  simp only [floor_eq]
  apply Int.toNat_le.mpr
  have hmidlo : ⌊x/unit e⌋ ≤ (⌊x/unit e⌋+⌈x/unit e⌉)/2 := by omega
  have hmidhi : (⌊x/unit e⌋+⌈x/unit e⌉)/2 ≤ ⌈x/unit e⌉ := by omega
  apply max_le <;> omega

theorem checkBounds_contains {lo hi x : Rat} {result : Dyadic}
    (h : checkBounds lo hi result = true) (hx : lo ≤ x ∧ x ≤ hi) :
    result.lower ≤ x ∧ x ≤ result.upper := by
  simp only [checkBounds, decide_eq_true_eq] at h
  exact ⟨h.2.1.trans hx.1, hx.2.trans h.2.2⟩

theorem add_contains {a b : Dyadic} {x y : Rat} (e : Int)
    (hx : a.lower ≤ x ∧ x ≤ a.upper) (hy : b.lower ≤ y ∧ y ≤ b.upper) :
    (add a b e).lower ≤ x+y ∧ x+y ≤ (add a b e).upper := by
  have h := roundBounds_bounds (a.lower+b.lower) (a.upper+b.upper) e
  exact ⟨h.1.trans (add_le_add hx.1 hy.1), (add_le_add hx.2 hy.2).trans h.2⟩

theorem sub_contains {a b : Dyadic} {x y : Rat} (e : Int)
    (hx : a.lower ≤ x ∧ x ≤ a.upper) (hy : b.lower ≤ y ∧ y ≤ b.upper) :
    (sub a b e).lower ≤ x-y ∧ x-y ≤ (sub a b e).upper := by
  have h := roundBounds_bounds (a.lower-b.upper) (a.upper-b.lower) e
  exact ⟨h.1.trans (sub_le_sub hx.1 hy.2), (sub_le_sub hx.2 hy.1).trans h.2⟩

theorem roundBounds_contains_real {lo hi : Rat} {x : Real} (e : Int)
    (hx : (lo : Real) ≤ x ∧ x ≤ (hi : Real)) :
    ((roundBounds lo hi e).lower : Real) ≤ x ∧
      x ≤ ((roundBounds lo hi e).upper : Real) := by
  have h := roundBounds_bounds lo hi e
  have hl : ((roundBounds lo hi e).lower : Real) ≤ (lo : Real) := by exact_mod_cast h.1
  have hh : (hi : Real) ≤ ((roundBounds lo hi e).upper : Real) := by exact_mod_cast h.2
  exact ⟨hl.trans hx.1, hx.2.trans hh⟩

theorem add_contains_real {a b : Dyadic} {x y : Real} (e : Int)
    (hx : (a.lower : Real) ≤ x ∧ x ≤ (a.upper : Real))
    (hy : (b.lower : Real) ≤ y ∧ y ≤ (b.upper : Real)) :
    ((add a b e).lower : Real) ≤ x+y ∧ x+y ≤ ((add a b e).upper : Real) := by
  apply roundBounds_contains_real
  push_cast
  exact ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

theorem sub_contains_real {a b : Dyadic} {x y : Real} (e : Int)
    (hx : (a.lower : Real) ≤ x ∧ x ≤ (a.upper : Real))
    (hy : (b.lower : Real) ≤ y ∧ y ≤ (b.upper : Real)) :
    ((sub a b e).lower : Real) ≤ x-y ∧ x-y ≤ ((sub a b e).upper : Real) := by
  apply roundBounds_contains_real
  push_cast
  exact ⟨sub_le_sub hx.1 hy.2, sub_le_sub hx.2 hy.1⟩

theorem endpoint_product_contains_real (al ah bl bh : Rat) (x y : Real)
    (hx : (al : Real) ≤ x ∧ x ≤ (ah : Real))
    (hy : (bl : Real) ≤ y ∧ y ≤ (bh : Real)) :
    (endpointProductLower al ah bl bh : Real) ≤ x*y ∧
      x*y ≤ (endpointProductUpper al ah bl bh : Real) := by
  have point_bounds (l h t k : Real) (ht : l ≤ t ∧ t ≤ h) :
      min (l*k) (h*k) ≤ t*k ∧ t*k ≤ max (l*k) (h*k) := by
    rcases le_total 0 k with hk | hk
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right ht.1 hk),
        (mul_le_mul_of_nonneg_right ht.2 hk).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right ht.2 hk),
        (mul_le_mul_of_nonpos_right ht.1 hk).trans (le_max_left _ _)⟩
  have hmain := point_bounds _ _ _ y hx
  have hl := point_bounds _ _ _ (al : Real) hy
  have hh := point_bounds _ _ _ (ah : Real) hy
  simp only [mul_comm y, mul_comm (bl : Real), mul_comm (bh : Real)] at hl hh
  constructor
  · have h1 : (endpointProductLower al ah bl bh : Real) ≤
        min ((al : Real)*(bl : Real)) ((al : Real)*(bh : Real)) := by
      exact_mod_cast (min_le_left (min (al*bl) (al*bh)) (min (ah*bl) (ah*bh)))
    have h2 : (endpointProductLower al ah bl bh : Real) ≤
        min ((ah : Real)*(bl : Real)) ((ah : Real)*(bh : Real)) := by
      exact_mod_cast (min_le_right (min (al*bl) (al*bh)) (min (ah*bl) (ah*bh)))
    exact (le_min (h1.trans hl.1) (h2.trans hh.1)).trans hmain.1
  · have h1 : max ((al : Real)*(bl : Real)) ((al : Real)*(bh : Real)) ≤
        (endpointProductUpper al ah bl bh : Real) := by
      exact_mod_cast (le_max_left (max (al*bl) (al*bh)) (max (ah*bl) (ah*bh)))
    have h2 : max ((ah : Real)*(bl : Real)) ((ah : Real)*(bh : Real)) ≤
        (endpointProductUpper al ah bl bh : Real) := by
      exact_mod_cast (le_max_right (max (al*bl) (al*bh)) (max (ah*bl) (ah*bh)))
    exact hmain.2.trans (max_le (hl.2.trans h1) (hh.2.trans h2))

theorem mul_contains_real {a b : Dyadic} {x y : Real} (e : Int)
    (hx : (a.lower : Real) ≤ x ∧ x ≤ (a.upper : Real))
    (hy : (b.lower : Real) ≤ y ∧ y ≤ (b.upper : Real)) :
    ((mul a b e).lower : Real) ≤ x*y ∧ x*y ≤ ((mul a b e).upper : Real) := by
  exact roundBounds_contains_real e (endpoint_product_contains_real _ _ _ _ x y hx hy)

theorem reciprocal_endpoints_real {b : Dyadic} {y : Real}
    (hz : ¬(b.lower ≤ 0 ∧ 0 ≤ b.upper))
    (hy : (b.lower : Real) ≤ y ∧ y ≤ (b.upper : Real)) :
    ((1/b.upper : Rat) : Real) ≤ 1/y ∧ 1/y ≤ ((1/b.lower : Rat) : Real) := by
  have hcases : 0 < b.lower ∨ b.upper < 0 := by
    by_cases hl : 0 < b.lower
    · exact Or.inl hl
    · exact Or.inr (lt_of_not_ge (fun hu => hz ⟨le_of_not_gt hl, hu⟩))
  push_cast
  rcases hcases with hl | hh
  · have hlr : (0 : Real) < b.lower := by exact_mod_cast hl
    have hyr : 0 < y := lt_of_lt_of_le hlr hy.1
    exact ⟨one_div_le_one_div_of_le hyr hy.2, one_div_le_one_div_of_le hlr hy.1⟩
  · have hhr : (b.upper : Real) < 0 := by exact_mod_cast hh
    have hyr : y < 0 := lt_of_le_of_lt hy.2 hhr
    exact ⟨one_div_le_one_div_of_neg_of_le hhr hy.2, one_div_le_one_div_of_neg_of_le hyr hy.1⟩

theorem reciprocal_contains_real {b result : Dyadic} {y : Real} (e : Int)
    (h : reciprocal b e = some result)
    (hy : (b.lower : Real) ≤ y ∧ y ≤ (b.upper : Real)) :
    (result.lower : Real) ≤ 1/y ∧ 1/y ≤ (result.upper : Real) := by
  unfold reciprocal at h
  split_ifs at h with hz
  have he : result = roundBounds (1/b.upper) (1/b.lower) e := (Option.some.inj h).symm
  subst result
  exact roundBounds_contains_real e (reciprocal_endpoints_real hz hy)

theorem div_contains_real {a b result : Dyadic} {x y : Real} (e : Int)
    (h : div a b e = some result)
    (hx : (a.lower : Real) ≤ x ∧ x ≤ (a.upper : Real))
    (hy : (b.lower : Real) ≤ y ∧ y ≤ (b.upper : Real)) :
    (result.lower : Real) ≤ x/y ∧ x/y ≤ (result.upper : Real) := by
  unfold div at h
  split_ifs at h with hz
  have he := (Option.some.inj h).symm
  subst result
  have hr := reciprocal_endpoints_real hz hy
  have hp := endpoint_product_contains_real a.lower a.upper (1/b.upper) (1/b.lower) x (1/y) hx hr
  simpa only [div_eq_mul_inv, one_mul] using roundBounds_contains_real e hp

end Rhone.Computation.Ball
