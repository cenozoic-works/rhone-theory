/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.Duality
public import Rhone.MarkovChain.RateChain
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # Falling-factorial duality for the finite Moran island -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent

open Finset

def ffR (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => ffR x n * (x - n)

theorem ffR_succ_eq (x : ℝ) (n : ℕ) : ffR x (n + 1) = ffR x n * (x - n) := rfl

theorem ffR_cast (a n : ℕ) : ffR (a : ℝ) n = (a.descFactorial n : ℝ) := by
  induction n with
  | zero => simp [ffR]
  | succ n ih =>
    rw [ffR_succ_eq, ih, Nat.descFactorial_succ]
    by_cases h : n ≤ a
    · push_cast [Nat.cast_sub h]
      ring
    · have : a.descFactorial n = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      simp [this]

theorem ffR_succ' (x : ℝ) (n : ℕ) : ffR x (n + 1) = x * ffR (x - 1) n := by
  induction n generalizing x with
  | zero => simp [ffR]
  | succ n ih =>
    rw [ffR_succ_eq, ih x, ffR_succ_eq (x - 1) n]
    push_cast
    ring

theorem ffR_delta (x : ℝ) (n : ℕ) :
    ffR (x + 1) (n + 1) - ffR x (n + 1) = (n + 1) * ffR x n := by
  rw [ffR_succ', ffR_succ_eq]
  simp only [add_sub_cancel_right]
  ring

theorem ffR_delta' (x : ℝ) (n : ℕ) :
    ffR x (n + 1) - ffR (x - 1) (n + 1) = (n + 1) * ffR (x - 1) n := by
  have := ffR_delta (x - 1) n
  rwa [sub_add_cancel] at this

theorem within_real (A x : ℝ) (m : ℕ) (hA : ffR A (m + 2) ≠ 0) :
    x * (A - x) / A * (ffR (x + 1) (m + 2) / ffR A (m + 2) + ffR (x - 1) (m + 2) / ffR A (m + 2)
        - 2 * (ffR x (m + 2) / ffR A (m + 2))) =
      ((m + 2) * (m + 1)) / A *
        (ffR x (m + 1) / ffR A (m + 1) - ffR x (m + 2) / ffR A (m + 2)) := by
  have hA2 : ffR A (m + 2) = ffR A (m + 1) * (A - (m + 1)) := by
    rw [ffR_succ_eq]; push_cast; ring
  have hg : ffR A (m + 1) ≠ 0 := left_ne_zero_of_mul (hA2 ▸ hA)
  have hA0 : A ≠ 0 := by
    intro h
    apply hg
    rw [ffR_succ', h]
    simp
  have hAm : A - (m + 1) ≠ 0 := right_ne_zero_of_mul (hA2 ▸ hA)
  have h1 := ffR_delta x (m + 1)
  have h2 := ffR_delta' x (m + 1)
  have h3 := ffR_delta' x m
  have h4 := ffR_succ' x m
  have h5 : ffR x (m + 2) = ffR x (m + 1) * (x - (m + 1)) := by
    rw [ffR_succ_eq]; push_cast; ring
  have e1 : ffR (x + 1) (m + 2) = ffR x (m + 2) + (m + 2) * ffR x (m + 1) := by
    push_cast at h1; linarith
  have e2 : ffR (x - 1) (m + 2) = ffR x (m + 2) - (m + 2) * ffR (x - 1) (m + 1) := by
    push_cast at h2; linarith
  have e3 : ffR (x - 1) (m + 1) = (x - (m + 1)) * ffR (x - 1) m := by
    rw [h4] at h3; linarith
  rw [e1, e2, e3, h5, h4, hA2]
  field_simp
  ring

theorem mig_real (A B x z w q hjup : ℝ) (m : ℕ) (hA : ffR A (m + 1) ≠ 0) (hB : B ≠ 0)
    (hj : (B - w) * hjup = (z - w) * q) :
    ((A - x) * z / B) * ((ffR (x + 1) (m + 1) - ffR x (m + 1)) / ffR A (m + 1)) * q +
      (x * (B - z) / B) * ((ffR (x - 1) (m + 1) - ffR x (m + 1)) / ffR A (m + 1)) * q =
    (m + 1) * ((w / B) * (ffR x m / ffR A m - ffR x (m + 1) / ffR A (m + 1)) * q +
      ((B - w) / B) * (ffR x m / ffR A m * hjup - ffR x (m + 1) / ffR A (m + 1) * q)) := by
  have hA2 : ffR A (m + 1) = ffR A m * (A - m) := rfl
  have hg : ffR A m ≠ 0 := left_ne_zero_of_mul (hA2 ▸ hA)
  have hAm : A - m ≠ 0 := right_ne_zero_of_mul (hA2 ▸ hA)
  have h1 := ffR_delta x m
  have h2 := ffR_delta' x m
  have h4 := ffR_succ' x m
  have h5 : ffR x (m + 1) = ffR x m * (x - m) := rfl
  have e1 : ffR (x + 1) (m + 1) - ffR x (m + 1) = (m + 1) * ffR x m := h1
  have e2 : x * (ffR (x - 1) (m + 1) - ffR x (m + 1)) = -((m + 1) * ffR x (m + 1)) := by
    have : ffR (x - 1) (m + 1) - ffR x (m + 1) = -((m + 1) * ffR (x - 1) m) := by linarith
    rw [this, h4]; ring
  have e3 : (x * (B - z) / B) * ((ffR (x - 1) (m + 1) - ffR x (m + 1)) / ffR A (m + 1)) * q =
      ((B - z) / B) * ((x * (ffR (x - 1) (m + 1) - ffR x (m + 1))) / ffR A (m + 1)) * q := by
    ring
  rw [e3, e2, e1]
  have hq : (B - w) / B * (ffR x m / ffR A m * hjup - ffR x (m + 1) / ffR A (m + 1) * q) =
      ffR x m / ffR A m * ((z - w) * q) / B -
        (B - w) / B * (ffR x (m + 1) / ffR A (m + 1) * q) := by
    rw [← hj]; ring
  rw [hq, h5, hA2]
  field_simp
  ring

def hh (M k n : ℕ) : ℝ := (k.descFactorial n : ℝ) / (M.descFactorial n : ℝ)

theorem hh_eq (M k n : ℕ) : hh M k n = ffR k n / ffR M n := by
  rw [hh, ffR_cast, ffR_cast]

theorem ffR_ne_zero {M n : ℕ} (h : n ≤ M) : ffR (M : ℝ) n ≠ 0 := by
  rw [ffR_cast]
  exact_mod_cast (Nat.descFactorial_pos.mpr h).ne'

theorem ffR_lt_zero {z n : ℕ} (h : z < n) : ffR (z : ℝ) n = 0 := by
  rw [ffR_cast, Nat.descFactorial_eq_zero_iff_lt.mpr h]
  simp

theorem within_real_all (A x : ℝ) (n : ℕ) (hA : ffR A n ≠ 0) :
    x * (A - x) / A * (ffR (x + 1) n / ffR A n + ffR (x - 1) n / ffR A n
        - 2 * (ffR x n / ffR A n)) =
      ((n : ℝ) * ((n : ℝ) - 1)) / A * (ffR x (n - 1) / ffR A (n - 1) - ffR x n / ffR A n) := by
  rcases n with _ | _ | m
  · norm_num [ffR]
  · norm_num [ffR]
    right
    ring
  · have h := within_real A x m hA
    have e : ((m + 1 + 1 : ℕ) : ℝ) = (m : ℝ) + 2 := by push_cast; ring
    rw [e, show m + 1 + 1 - 1 = m + 1 from rfl]
    convert h using 3
    ring

theorem sat_up (M k n : ℕ) (hk : k ≤ M) :
    ((M : ℝ) - k) * hh M (min (k + 1) M) n = ((M : ℝ) - k) * (ffR ((k : ℝ) + 1) n / ffR M n) := by
  rcases Nat.lt_or_ge k M with h | h
  · rw [Nat.min_eq_left (by omega), hh_eq]
    push_cast
    rfl
  · have : k = M := le_antisymm hk h
    subst this
    simp

theorem sat_dn (M k n : ℕ) :
    (k : ℝ) * hh M (k - 1) n = (k : ℝ) * (ffR ((k : ℝ) - 1) n / ffR M n) := by
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h; simp
  · rw [hh_eq]
    push_cast [Nat.cast_sub h]
    rfl

theorem sat_mig (B z w : ℕ) (hz : z ≤ B) (hw : w ≤ B) :
    ((B : ℝ) - w) * hh B z (min (w + 1) B) = ((z : ℝ) - w) * hh B z w := by
  rcases Nat.lt_or_ge w B with h | h
  · rw [Nat.min_eq_left (by omega), hh_eq, hh_eq, ffR_succ_eq, ffR_succ_eq, ffR_cast z w]
    have hB : ffR (B : ℝ) w ≠ 0 := ffR_ne_zero hw
    have hBw : (B : ℝ) - w ≠ 0 := by
      have : (w : ℝ) < B := by exact_mod_cast h
      linarith
    rw [← ffR_cast z w]
    field_simp
  · have : w = B := le_antisymm hw h
    subst this
    rcases Nat.lt_or_ge z w with hzw | hzw
    · simp [hh_eq, ffR_lt_zero hzw]
    · have : z = w := le_antisymm hz hzw
      subst this
      simp

theorem within_nat (M k n : ℕ) (hk : k ≤ M) (hn : n ≤ M) :
    ((k : ℝ) * ((M : ℝ) - k) / M) * (hh M (min (k + 1) M) n + hh M (k - 1) n - 2 * hh M k n) =
      ((n : ℝ) * ((n : ℝ) - 1) / M) * (hh M k (n - 1) - hh M k n) := by
  have hw := within_real_all (M : ℝ) (k : ℝ) n (ffR_ne_zero hn)
  have e : ((k : ℝ) * ((M : ℝ) - k) / M) * (hh M (min (k + 1) M) n + hh M (k - 1) n - 2 * hh M k n)
      = (k : ℝ) / M * (((M : ℝ) - k) * hh M (min (k + 1) M) n) +
        ((M : ℝ) - k) / M * ((k : ℝ) * hh M (k - 1) n) -
          ((k : ℝ) * ((M : ℝ) - k) / M) * (2 * hh M k n) := by
    ring
  rw [e, sat_up M k n hk, sat_dn M k n]
  have : (k : ℝ) / M * (((M : ℝ) - k) * (ffR ((k : ℝ) + 1) n / ffR M n)) +
        ((M : ℝ) - k) / M * ((k : ℝ) * (ffR ((k : ℝ) - 1) n / ffR M n)) -
        ((k : ℝ) * ((M : ℝ) - k) / M) * (2 * hh M k n) =
      (k : ℝ) * ((M : ℝ) - k) / M * (ffR ((k : ℝ) + 1) n / ffR M n +
        ffR ((k : ℝ) - 1) n / ffR M n - 2 * (ffR k n / ffR M n)) := by
    rw [hh_eq]; ring
  rw [this, hw, hh_eq, hh_eq]

theorem mig_nat (A B x z y w : ℕ) (hx : x ≤ A) (hz : z ≤ B) (hy : y ≤ A) (hw : w ≤ B) :
    (((A : ℝ) - x) * z / B) * (hh A (min (x + 1) A) y - hh A x y) * hh B z w +
      ((x : ℝ) * ((B : ℝ) - z) / B) * (hh A (x - 1) y - hh A x y) * hh B z w =
    (y : ℝ) * (((w : ℝ) / B) * (hh A x (y - 1) - hh A x y) * hh B z w +
      (((B : ℝ) - w) / B) * (hh A x (y - 1) * hh B z (min (w + 1) B) - hh A x y * hh B z w)) := by
  by_cases hB : (B : ℝ) = 0
  · simp [hB]
  rcases y with _ | m
  · simp [hh]
  · have hA : ffR (A : ℝ) (m + 1) ≠ 0 := ffR_ne_zero hy
    have key := mig_real A B x z w (hh B z w) (hh B z (min (w + 1) B)) m hA hB
      (sat_mig B z w hz hw)
    have hU := sat_up A x (m + 1) hx
    have hD := sat_dn A x (m + 1)
    have e : (((A : ℝ) - x) * z / B) * (hh A (min (x + 1) A) (m + 1) - hh A x (m + 1)) * hh B z w +
        ((x : ℝ) * ((B : ℝ) - z) / B) * (hh A (x - 1) (m + 1) - hh A x (m + 1)) * hh B z w =
        (z : ℝ) / B * hh B z w * (((A : ℝ) - x) * hh A (min (x + 1) A) (m + 1) -
          ((A : ℝ) - x) * hh A x (m + 1)) +
        ((B : ℝ) - z) / B * hh B z w * ((x : ℝ) * hh A (x - 1) (m + 1) -
          (x : ℝ) * hh A x (m + 1)) := by ring
    rw [e, hU, hD]
    simp only [Nat.add_sub_cancel, hh_eq] at key ⊢
    push_cast
    linear_combination key

open Rhone.MarkovChain

section Deriv

open NormedSpace Matrix
open scoped Matrix.Norms.Operator

theorem generator_of_semigroup {S T : Type*} [Fintype S] [Fintype T] [DecidableEq S]
    [DecidableEq T] (A : Matrix S S ℝ) (B : Matrix T T ℝ) (H : Matrix S T ℝ)
    (h : ∀ t : ℝ, exp (t • A) * H = H * (exp (t • B)).transpose) : A * H = H * B.transpose := by
  ext x y
  have hA : HasDerivAt (fun t : ℝ => exp (t • A)) A 0 := by
    have := hasDerivAt_exp_smul_const A (0 : ℝ)
    simp only [zero_smul, exp_zero, one_mul] at this
    exact this
  have hB : HasDerivAt (fun t : ℝ => exp (t • B.transpose)) B.transpose 0 := by
    have := hasDerivAt_exp_smul_const B.transpose (0 : ℝ)
    simp only [zero_smul, exp_zero, one_mul] at this
    exact this
  let L1 : Matrix S S ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M => (M * H) x y
      map_add' := fun M N => by simp [Matrix.add_mul]
      map_smul' := fun c M => by simp [Matrix.smul_mul] }
  let L2 : Matrix T T ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M => (H * M) x y
      map_add' := fun M N => by simp [Matrix.mul_add]
      map_smul' := fun c M => by simp [Matrix.mul_smul] }
  have h1 := (LinearMap.toContinuousLinearMap L1).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hA
  have h2 := (LinearMap.toContinuousLinearMap L2).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hB
  have e : ((LinearMap.toContinuousLinearMap L1) ∘ fun t : ℝ => exp (t • A)) =
      (LinearMap.toContinuousLinearMap L2) ∘ fun t : ℝ => exp (t • B.transpose) := by
    funext t
    have := congrFun (congrFun (h t) x) y
    simp only [Function.comp, LinearMap.coe_toContinuousLinearMap', L1, L2, LinearMap.coe_mk,
      AddHom.coe_mk]
    rw [this, ← Matrix.transpose_smul, Matrix.exp_transpose]
  rw [e] at h1
  exact h1.unique h2

end Deriv

section Jump

variable {S E : Type*} [Fintype S] [DecidableEq S] [Fintype E]

def jumpQ (r : E → S → ℝ) (sh : E → S → S) : Matrix S S ℝ := fun k k' =>
  ∑ e, r e k * ((if sh e k = k' then 1 else 0) - (if k = k' then 1 else 0))

theorem jumpQ_mulVec (r : E → S → ℝ) (sh : E → S → S) (f : S → ℝ) (k : S) :
    (jumpQ r sh).mulVec f k = ∑ e, r e k * (f (sh e k) - f k) := by
  simp only [Matrix.mulVec, dotProduct, jumpQ, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  have : ∀ i : S, r e k * ((if sh e k = i then 1 else 0) - (if k = i then 1 else 0)) * f i =
      r e k * ((if sh e k = i then f i else 0) - (if k = i then f i else 0)) := by
    intro i; split_ifs <;> ring
  simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    ← Finset.mul_sum]

def jumpRateChain (r : E → S → ℝ) (sh : E → S → S) (hr : ∀ e k, 0 ≤ r e k) : RateChain S where
  Q := jumpQ r sh
  off_diag_nonneg k k' hne := by
    unfold jumpQ
    refine Finset.sum_nonneg fun e _ => mul_nonneg (hr e k) ?_
    by_cases h : sh e k = k' <;> simp [hne, h]
  row_sum k := by
    have := jumpQ_mulVec r sh (fun _ => 1) k
    simpa [Matrix.mulVec, dotProduct] using this

end Jump

section Island

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev IslandState (M : ι → ℕ) := ∀ i, Fin (M i + 1)

def cntUp (M : ι → ℕ) (k : IslandState M) (i : ι) : IslandState M :=
  Function.update k i ⟨min (k i + 1) (M i), Nat.lt_succ_of_le (min_le_right _ _)⟩

def cntDn (M : ι → ℕ) (k : IslandState M) (i : ι) : IslandState M :=
  Function.update k i ⟨(k i : ℕ) - 1, by have := (k i).2; omega⟩

def islandH (M : ι → ℕ) : Matrix (IslandState M) (IslandState M) ℝ := fun k n =>
  ∏ l, hh (M l) (k l) (n l)

def resOne (M : ι → ℕ) (k n : IslandState M) (i : ι) : ℝ :=
  ∏ l ∈ univ.erase i, hh (M l) (k l) (n l)

def resTwo (M : ι → ℕ) (k n : IslandState M) (i j : ι) : ℝ :=
  ∏ l ∈ (univ.erase i).erase j, hh (M l) (k l) (n l)

theorem islandH_one (M : ι → ℕ) (k n k' n' : IslandState M) (i : ι)
    (hk : ∀ l, l ≠ i → k' l = k l) (hn : ∀ l, l ≠ i → n' l = n l) :
    islandH M k' n' = hh (M i) (k' i) (n' i) * resOne M k n i := by
  unfold islandH resOne
  rw [← Finset.mul_prod_erase univ _ (mem_univ i)]
  congr 1
  refine Finset.prod_congr rfl fun l hl => ?_
  rw [hk l (Finset.ne_of_mem_erase hl), hn l (Finset.ne_of_mem_erase hl)]

theorem islandH_two (M : ι → ℕ) (k n k' n' : IslandState M) (i j : ι) (hji : j ≠ i)
    (hk : ∀ l, l ≠ i → l ≠ j → k' l = k l) (hn : ∀ l, l ≠ i → l ≠ j → n' l = n l) :
    islandH M k' n' = hh (M i) (k' i) (n' i) * hh (M j) (k' j) (n' j) * resTwo M k n i j := by
  unfold islandH resTwo
  rw [← Finset.mul_prod_erase univ _ (mem_univ i),
    ← Finset.mul_prod_erase (univ.erase i) _ (Finset.mem_erase.mpr ⟨hji, mem_univ j⟩), mul_assoc]
  congr 2
  refine Finset.prod_congr rfl fun l hl => ?_
  have h1 := Finset.ne_of_mem_erase hl
  have h2 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl)
  rw [hk l h2 h1, hn l h2 h1]

omit [Fintype ι] in
theorem cntUp_ne (M : ι → ℕ) (k : IslandState M) {i l : ι} (h : l ≠ i) :
    cntUp M k i l = k l := Function.update_of_ne h _ _

omit [Fintype ι] in
theorem cntDn_ne (M : ι → ℕ) (k : IslandState M) {i l : ι} (h : l ≠ i) :
    cntDn M k i l = k l := Function.update_of_ne h _ _

omit [Fintype ι] in
theorem cntUp_val (M : ι → ℕ) (k : IslandState M) (i : ι) :
    ((cntUp M k i i : Fin _) : ℕ) = min ((k i : ℕ) + 1) (M i) := by
  simp [cntUp]

omit [Fintype ι] in
theorem cntDn_val (M : ι → ℕ) (k : IslandState M) (i : ι) :
    ((cntDn M k i i : Fin _) : ℕ) = (k i : ℕ) - 1 := by
  simp [cntDn]

variable (M : ι → ℕ) (mu : ι → ι → ℝ)

abbrev moranFEvent (ι : Type*) := (ι × Bool) ⊕ (ι × ι × Bool)

abbrev moranDEvent (ι : Type*) := ι ⊕ (ι × ι × Bool)

def moranRate : moranFEvent ι → IslandState M → ℝ
  | Sum.inl (i, _) => fun k => ((k i : ℕ) : ℝ) * ((M i : ℝ) - (k i : ℕ)) / (M i : ℝ)
  | Sum.inr (i, j, b) => fun k =>
      if j = i then 0 else if b then
        mu i j * (((M i : ℝ) - (k i : ℕ)) * ((k j : ℕ) : ℝ) / (M j : ℝ))
      else mu i j * (((k i : ℕ) : ℝ) * ((M j : ℝ) - (k j : ℕ)) / (M j : ℝ))

def moranShift : moranFEvent ι → IslandState M → IslandState M
  | Sum.inl (i, b) => fun k => if b then cntUp M k i else cntDn M k i
  | Sum.inr (i, _, b) => fun k => if b then cntUp M k i else cntDn M k i

def moranDualRate : moranDEvent ι → IslandState M → ℝ
  | Sum.inl i => fun n => ((n i : ℕ) : ℝ) * (((n i : ℕ) : ℝ) - 1) / (M i : ℝ)
  | Sum.inr (i, j, b) => fun n =>
      if j = i then 0 else if b then
        mu i j * (((n i : ℕ) : ℝ) * ((n j : ℕ) : ℝ) / (M j : ℝ))
      else mu i j * (((n i : ℕ) : ℝ) * ((M j : ℝ) - (n j : ℕ)) / (M j : ℝ))

def moranDualShift : moranDEvent ι → IslandState M → IslandState M
  | Sum.inl i => fun n => cntDn M n i
  | Sum.inr (i, j, b) => fun n => if b then cntDn M n i else cntUp M (cntDn M n i) j

theorem moran_island_intertwine :
    jumpQ (moranRate M mu) (moranShift M) * islandH M =
      islandH M * (jumpQ (moranDualRate M mu) (moranDualShift M)).transpose := by
  ext k n
  have L : (jumpQ (moranRate M mu) (moranShift M) * islandH M) k n =
      ∑ e, moranRate M mu e k * (islandH M (moranShift M e k) n - islandH M k n) := by
    rw [← jumpQ_mulVec (moranRate M mu) (moranShift M) (fun k' => islandH M k' n) k]
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have R : (islandH M * (jumpQ (moranDualRate M mu) (moranDualShift M)).transpose) k n =
      ∑ e, moranDualRate M mu e n * (islandH M k (moranDualShift M e n) - islandH M k n) := by
    rw [← jumpQ_mulVec (moranDualRate M mu) (moranDualShift M) (fun n' => islandH M k n') n]
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
  rw [L, R]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool, moranRate,
    moranShift, moranDualRate, moranDualShift, ite_true, Bool.false_eq_true, ite_false]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hk : (k i : ℕ) ≤ M i := Nat.lt_succ_iff.mp (k i).2
    have hn : (n i : ℕ) ≤ M i := Nat.lt_succ_iff.mp (n i).2
    have hU : islandH M (cntUp M k i) n = hh (M i) (min ((k i : ℕ) + 1) (M i)) (n i) *
        resOne M k n i := by
      rw [islandH_one M k n _ _ i (fun l hl => cntUp_ne M k hl) (fun l _ => rfl), cntUp_val]
    have hD : islandH M (cntDn M k i) n = hh (M i) ((k i : ℕ) - 1) (n i) * resOne M k n i := by
      rw [islandH_one M k n _ _ i (fun l hl => cntDn_ne M k hl) (fun l _ => rfl), cntDn_val]
    have hN : islandH M k (cntDn M n i) = hh (M i) (k i) ((n i : ℕ) - 1) * resOne M k n i := by
      rw [islandH_one M k n _ _ i (fun l _ => rfl) (fun l hl => cntDn_ne M n hl), cntDn_val]
    have h0 : islandH M k n = hh (M i) (k i) (n i) * resOne M k n i :=
      islandH_one M k n _ _ i (fun l _ => rfl) (fun l _ => rfl)
    have key := within_nat (M i) (k i) (n i) hk hn
    rw [hU, hD, hN, h0]
    linear_combination (resOne M k n i) * key
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hji : j = i
    · simp [hji]
    · simp only [hji, ite_false]
      have hxk : (k i : ℕ) ≤ M i := Nat.lt_succ_iff.mp (k i).2
      have hzk : (k j : ℕ) ≤ M j := Nat.lt_succ_iff.mp (k j).2
      have hyn : (n i : ℕ) ≤ M i := Nat.lt_succ_iff.mp (n i).2
      have hwn : (n j : ℕ) ≤ M j := Nat.lt_succ_iff.mp (n j).2
      have hU : islandH M (cntUp M k i) n = hh (M i) (min ((k i : ℕ) + 1) (M i)) (n i) *
          hh (M j) (k j) (n j) * resTwo M k n i j := by
        rw [islandH_two M k n _ _ i j hji (fun l hl _ => cntUp_ne M k hl) (fun l _ _ => rfl),
          cntUp_val, cntUp_ne M k hji]
      have hD : islandH M (cntDn M k i) n = hh (M i) ((k i : ℕ) - 1) (n i) *
          hh (M j) (k j) (n j) * resTwo M k n i j := by
        rw [islandH_two M k n _ _ i j hji (fun l hl _ => cntDn_ne M k hl) (fun l _ _ => rfl),
          cntDn_val, cntDn_ne M k hji]
      have hN : islandH M k (cntDn M n i) = hh (M i) (k i) ((n i : ℕ) - 1) *
          hh (M j) (k j) (n j) * resTwo M k n i j := by
        rw [islandH_two M k n _ _ i j hji (fun l _ _ => rfl) (fun l hl _ => cntDn_ne M n hl),
          cntDn_val, cntDn_ne M n hji]
      have hV : islandH M k (cntUp M (cntDn M n i) j) = hh (M i) (k i) ((n i : ℕ) - 1) *
          hh (M j) (k j) (min ((n j : ℕ) + 1) (M j)) * resTwo M k n i j := by
        rw [islandH_two M k n _ _ i j hji (fun l _ _ => rfl)
          (fun l hl hlj => by rw [cntUp_ne M _ hlj, cntDn_ne M n hl]),
          cntUp_val, cntUp_ne M _ (Ne.symm hji), cntDn_val, cntDn_ne M n hji]
      have h0 : islandH M k n = hh (M i) (k i) (n i) * hh (M j) (k j) (n j) *
          resTwo M k n i j :=
        islandH_two M k n _ _ i j hji (fun l _ _ => rfl) (fun l _ _ => rfl)
      have key := mig_nat (M i) (M j) (k i) (k j) (n i) (n j) hxk hzk hyn hwn
      rw [hU, hD, hN, hV, h0]
      linear_combination (mu i j * resTwo M k n i j) * key

omit [Fintype ι] in
theorem moranRate_nonneg (hmu : ∀ i j, 0 ≤ mu i j) (e : moranFEvent ι) (k : IslandState M) :
    0 ≤ moranRate M mu e k := by
  have hk : ∀ i, (0 : ℝ) ≤ (M i : ℝ) - (k i : ℕ) := fun i => by
    have : ((k i : ℕ) : ℝ) ≤ M i := by exact_mod_cast Nat.lt_succ_iff.mp (k i).2
    linarith
  rcases e with ⟨i, b⟩ | ⟨i, j, b⟩
  · exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hk i)) (Nat.cast_nonneg _)
  · simp only [moranRate]
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (hmu i j) (div_nonneg (mul_nonneg (hk i) (Nat.cast_nonneg _))
        (Nat.cast_nonneg _))
    · exact mul_nonneg (hmu i j) (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hk j))
        (Nat.cast_nonneg _))

omit [Fintype ι] in
theorem moranDualRate_nonneg (hmu : ∀ i j, 0 ≤ mu i j) (e : moranDEvent ι) (n : IslandState M) :
    0 ≤ moranDualRate M mu e n := by
  have hk : ∀ i, (0 : ℝ) ≤ (M i : ℝ) - (n i : ℕ) := fun i => by
    have : ((n i : ℕ) : ℝ) ≤ M i := by exact_mod_cast Nat.lt_succ_iff.mp (n i).2
    linarith
  rcases e with i | ⟨i, j, b⟩
  · refine div_nonneg ?_ (Nat.cast_nonneg _)
    rcases Nat.eq_zero_or_pos (n i : ℕ) with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ ((n i : ℕ) : ℝ) := by exact_mod_cast h
      exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  · simp only [moranDualRate]
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (hmu i j) (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (Nat.cast_nonneg _))
    · exact mul_nonneg (hmu i j) (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hk j))
        (Nat.cast_nonneg _))

def moranIslandChain (hmu : ∀ i j, 0 ≤ mu i j) : RateChain (IslandState M) :=
  jumpRateChain (moranRate M mu) (moranShift M) (moranRate_nonneg M mu hmu)

def moranIslandDualChain (hmu : ∀ i j, 0 ≤ mu i j) : RateChain (IslandState M) :=
  jumpRateChain (moranDualRate M mu) (moranDualShift M) (moranDualRate_nonneg M mu hmu)

theorem moranIsland_momentDuality (hmu : ∀ i j, 0 ≤ mu i j) :
    (moranIslandChain M mu hmu).MomentDuality (moranIslandDualChain M mu hmu) (islandH M) :=
  RateChain.MomentDuality.of_generator (moran_island_intertwine M mu)

/-- Source: berestycki2009, sec. 5.1.4, eq. (143), pp. 144–145. -/
theorem duality_pairs_moran_structure_continuous (M : ι → ℕ) (mu : ι → ι → ℝ)
    (hmu : ∀ i j, 0 ≤ mu i j) (t : ℝ) (k n : IslandState M) :
    ∑ k' : IslandState M, (moranIslandChain M mu hmu).semigroup t k k' *
        ∏ l, (((k' l : ℕ).descFactorial (n l) : ℝ) / ((M l).descFactorial (n l) : ℝ)) =
      ∑ n' : IslandState M, (moranIslandDualChain M mu hmu).semigroup t n n' *
        ∏ l, (((k l : ℕ).descFactorial (n' l) : ℝ) / ((M l).descFactorial (n' l) : ℝ)) :=
  (moranIsland_momentDuality M mu hmu).semigroup_apply t k n

/-- Source: berestycki2009, sec. 5.1.4, eq. (143), pp. 144–145. -/
theorem duality_pairs_cannings_structure_continuous (M : ι → ℕ) (mu : ι → ι → ℝ)
    (hmu : ∀ i j, 0 ≤ mu i j) (t : ℝ) (k n : IslandState M) :
    ∑ k' : IslandState M, (moranIslandChain M mu hmu).semigroup t k k' *
        ∏ l, (((k' l : ℕ).descFactorial (n l) : ℝ) / ((M l).descFactorial (n l) : ℝ)) =
      ∑ n' : IslandState M, (moranIslandDualChain M mu hmu).semigroup t n n' *
        ∏ l, (((k l : ℕ).descFactorial (n' l) : ℝ) / ((M l).descFactorial (n' l) : ℝ)) :=
  duality_pairs_moran_structure_continuous M mu hmu t k n

def moranNaiveRate : moranDEvent ι → IslandState M → ℝ
  | Sum.inl i => fun n => ((n i : ℕ) : ℝ) * (((n i : ℕ) : ℝ) - 1) / (M i : ℝ)
  | Sum.inr (i, j, b) => fun n =>
      if j = i then 0 else if b then 0
      else mu i j * (((n i : ℕ) : ℝ) * (if (n j : ℕ) < M j then 1 else 0))

omit [Fintype ι] in
theorem moranNaiveRate_nonneg (hmu : ∀ i j, 0 ≤ mu i j) (e : moranDEvent ι)
    (n : IslandState M) : 0 ≤ moranNaiveRate M mu e n := by
  rcases e with i | ⟨i, j, b⟩
  · have := moranDualRate_nonneg M mu hmu (Sum.inl i) n
    exact this
  · simp only [moranNaiveRate]
    split_ifs
    all_goals first
      | exact le_rfl
      | exact mul_nonneg (hmu i j) (mul_nonneg (Nat.cast_nonneg _) zero_le_one)
      | exact mul_nonneg (hmu i j) (mul_nonneg (Nat.cast_nonneg _) le_rfl)

def moranNaiveChain (hmu : ∀ i j, 0 ≤ mu i j) : RateChain (IslandState M) :=
  jumpRateChain (moranNaiveRate M mu) (moranDualShift M) (moranNaiveRate_nonneg M mu hmu)

theorem islandH_mul_transpose_entry (r : moranDEvent ι → IslandState M → ℝ)
    (sh : moranDEvent ι → IslandState M → IslandState M) (k n : IslandState M) :
    (islandH M * (jumpQ r sh).transpose) k n =
      ∑ e, r e n * (islandH M k (sh e n) - islandH M k n) := by
  rw [← jumpQ_mulVec r sh (fun n' => islandH M k n') n]
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]

def twoDemeM : Fin 2 → ℕ := ![2, 3]

def twoDemeMu : Fin 2 → Fin 2 → ℝ := ![![0, 1 / 3], ![1 / 2, 0]]

def twoDemeOne : IslandState twoDemeM := fun i => ⟨1, by fin_cases i <;> simp [twoDemeM]⟩

theorem twoDemeOne_val (i : Fin 2) : ((twoDemeOne i : Fin _) : ℕ) = 1 := rfl

theorem moran_island_naive_entry_ne :
    (islandH twoDemeM * (jumpQ (moranNaiveRate twoDemeM twoDemeMu)
        (moranDualShift twoDemeM)).transpose) twoDemeOne twoDemeOne ≠
      (islandH twoDemeM * (jumpQ (moranDualRate twoDemeM twoDemeMu)
        (moranDualShift twoDemeM)).transpose) twoDemeOne twoDemeOne := by
  rw [islandH_mul_transpose_entry, islandH_mul_transpose_entry]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_two,
    moranNaiveRate, moranDualRate, moranDualShift, islandH, Fin.prod_univ_two, hh, cntDn, cntUp,
    twoDemeOne, twoDemeM, twoDemeMu]
  simp
  norm_num [Nat.descFactorial, Function.update, twoDemeOne_val]

theorem moran_island_naive_generator_false :
    ¬ (jumpQ (moranRate twoDemeM twoDemeMu) (moranShift twoDemeM) * islandH twoDemeM =
      islandH twoDemeM * (jumpQ (moranNaiveRate twoDemeM twoDemeMu)
        (moranDualShift twoDemeM)).transpose) := by
  intro h
  rw [moran_island_intertwine] at h
  exact moran_island_naive_entry_ne (congrFun (congrFun h twoDemeOne) twoDemeOne).symm

theorem moran_island_naive_semigroup_false :
    ¬ ∀ t : ℝ, (jumpRateChain (moranRate twoDemeM twoDemeMu) (moranShift twoDemeM)
          (moranRate_nonneg twoDemeM twoDemeMu (by
            intro i j; fin_cases i <;> fin_cases j <;> norm_num [twoDemeMu]))).semigroup t *
        islandH twoDemeM =
      islandH twoDemeM * ((jumpRateChain (moranNaiveRate twoDemeM twoDemeMu)
          (moranDualShift twoDemeM) (moranNaiveRate_nonneg twoDemeM twoDemeMu (by
            intro i j; fin_cases i <;> fin_cases j <;>
              norm_num [twoDemeMu]))).semigroup t).transpose := by
  intro h
  exact moran_island_naive_generator_false
    (generator_of_semigroup _ _ _ (fun t => h t))

end Island

section StructureAliases

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Source: berestycki2009, sec. 5.1.4, eq. (143), pp. 144–145. -/
theorem duality_pairs_wf_haploid_structure_continuous (M : ι → ℕ) (mu : ι → ι → ℝ)
    (hmu : ∀ i j, 0 ≤ mu i j) (t : ℝ) (k n : IslandState M) :
    ∑ k' : IslandState M, (moranIslandChain M mu hmu).semigroup t k k' *
        ∏ l, (((k' l : ℕ).descFactorial (n l) : ℝ) / ((M l).descFactorial (n l) : ℝ)) =
      ∑ n' : IslandState M, (moranIslandDualChain M mu hmu).semigroup t n n' *
        ∏ l, (((k l : ℕ).descFactorial (n' l) : ℝ) / ((M l).descFactorial (n' l) : ℝ)) :=
  duality_pairs_moran_structure_continuous M mu hmu t k n

/-- Source: berestycki2009, sec. 5.1.4, eq. (143), pp. 144–145. -/
theorem duality_pairs_wf_diploid_structure_continuous (Nind : ι → ℕ) (mu : ι → ι → ℝ)
    (hmu : ∀ i j, 0 ≤ mu i j) (t : ℝ) (k n : IslandState (fun i => 2 * Nind i)) :
    ∑ k' : IslandState (fun i => 2 * Nind i),
        (moranIslandChain (fun i => 2 * Nind i) mu hmu).semigroup t k k' *
        ∏ l, (((k' l : ℕ).descFactorial (n l) : ℝ) /
          ((2 * Nind l).descFactorial (n l) : ℝ)) =
      ∑ n' : IslandState (fun i => 2 * Nind i),
        (moranIslandDualChain (fun i => 2 * Nind i) mu hmu).semigroup t n n' *
        ∏ l, (((k l : ℕ).descFactorial (n' l) : ℝ) /
          ((2 * Nind l).descFactorial (n' l) : ℝ)) :=
  duality_pairs_moran_structure_continuous (fun i => 2 * Nind i) mu hmu t k n

end StructureAliases

end Rhone.Coalescent
