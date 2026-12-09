/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.MohleSagitov.CanningsDistinctErrorGen

/-! # Centred powers and falling factorial moments for Cannings offspring -/

@[expose] public section

namespace Rhone.MarkovChain.CanningsModel

open Finset Filter Topology

noncomputable section

/-- Source: mohle_sagitov2001, eq. (20), p. 1552. -/
def canonicalCenteredPowerMoment {N r : ℕ} {Ω : Type*} [Fintype Ω]
    (M : CanningsModel N Ω) (k : Fin r → ℕ) : ℝ :=
  if hr : r ≤ N then
    ∑ ω, M.w ω * ∏ i : Fin r, ((M.ν ω (Fin.castLE hr i) : ℝ) - 1) ^ k i
  else 0

/-- Source: mohle_sagitov2001, p. 1557. -/
theorem canonicalCenteredPowerMoment_pair_eq {N : ℕ} {Ω : Type*} [Fintype Ω]
    (M : CanningsModel N Ω) :
    M.canonicalCenteredPowerMoment (fun _ : Fin 1 => 2) =
      M.canonicalFactorialMoment (fun _ : Fin 1 => 2) := by
  by_cases hN : 1 ≤ N
  · rw [canonicalCenteredPowerMoment, canonicalFactorialMoment,
      dite_eq_left hN, dite_eq_left hN]
    simp only [Fin.prod_univ_one, Nat.cast_descFactorial_two]
    let i := Fin.castLE hN (0 : Fin 1)
    have hterm (ω : Ω) :
        M.w ω * ((M.ν ω i : ℝ) - 1) ^ 2 =
          M.w ω * ((M.ν ω i : ℝ) * ((M.ν ω i : ℝ) - 1)) +
            (M.w ω - M.w ω * (M.ν ω i : ℝ)) := by ring
    change (∑ ω, M.w ω * ((M.ν ω i : ℝ) - 1) ^ 2) = _
    have hmean : (∑ ω, M.w ω * (M.ν ω i : ℝ)) = 1 := M.expected_offspring i
    rw [sum_congr rfl (fun ω _ => hterm ω), sum_add_distrib, sum_sub_distrib,
      M.sum_w, hmean, sub_self, add_zero]
  · simp [canonicalCenteredPowerMoment, canonicalFactorialMoment, hN]

private theorem normalizedCentered_abs_le_one {N a : ℕ}
    (hN : 0 < N) (ha : a ≤ N) : |((a : ℝ) - 1) / N| ≤ 1 := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have ha' : (a : ℝ) ≤ N := Nat.cast_le.mpr ha
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  rw [abs_div, abs_of_pos hNr, div_le_one hNr, abs_le]
  constructor <;> linarith

private theorem normalizedFactorial_succ (N a k : ℕ) :
    (a.descFactorial (k + 1) : ℝ) / (N : ℝ) ^ (k + 1) =
      ((a - k : ℕ) : ℝ) / N * ((a.descFactorial k : ℝ) / (N : ℝ) ^ k) := by
  rw [Nat.descFactorial_succ, Nat.cast_mul, pow_succ, div_mul_div_comm, mul_comm ((N : ℝ) ^ k)]

private theorem normalizedFactorial_le_twice_centered_sq {N a k : ℕ}
    (hN : 0 < N) (ha : a ≤ N) (hk : 2 ≤ k) :
    (a.descFactorial k : ℝ) / (N : ℝ) ^ k ≤ 2 * (((a : ℝ) - 1) / N) ^ 2 := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  induction k, hk using Nat.le_induction with
  | base =>
    rw [Nat.cast_descFactorial_two, div_pow, ← mul_div_assoc,
      div_le_div_iff_of_pos_right (pow_pos hNr _)]
    cases a with
    | zero => norm_num
    | succ a =>
      rw [Nat.cast_succ]
      cases a with
      | zero => norm_num
      | succ a =>
        have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
        rw [Nat.cast_succ]
        nlinarith
  | succ k hk ih =>
    rw [normalizedFactorial_succ]
    have hfac : (((a - k : ℕ) : ℝ) / N) ≤ 1 :=
      (div_le_one hNr).mpr (Nat.cast_le.mpr ((Nat.sub_le a k).trans ha))
    exact (mul_le_of_le_one_left (by positivity) hfac).trans ih

private theorem centered_factor_gap (a k : ℕ) (hk : 1 ≤ k) :
    |(a : ℝ) - 1 - ((a - k : ℕ) : ℝ)| ≤ k := by
  rw [abs_le]
  by_cases h : k ≤ a
  · rw [Nat.cast_sub h]
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    constructor <;> linarith
  · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge h), Nat.cast_zero, sub_zero]
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have ha' : (a : ℝ) ≤ k := Nat.cast_le.mpr (Nat.le_of_not_ge h)
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) a]

private theorem centeredFactorialGap_two (N a : ℕ) (hN : 0 < N) :
    (((a : ℝ) - 1) / N) ^ 2 - (a.descFactorial 2 : ℝ) / (N : ℝ) ^ 2 =
      -(((a : ℝ) - 1) / N) / N := by
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [Nat.cast_descFactorial_two, div_pow]
  field_simp
  ring

private theorem centeredFactorialGap_succ {N a k : ℕ} (hN : 0 < N) (ha : a ≤ N)
    (hk : 2 ≤ k) (hprev :
      |(((a : ℝ) - 1) / N) ^ k - (a.descFactorial k : ℝ) / (N : ℝ) ^ k| ≤
        (k : ℝ) ^ 2 * |((a : ℝ) - 1) / N| / N) :
    |(((a : ℝ) - 1) / N) ^ (k + 1) - (a.descFactorial (k + 1) : ℝ) / (N : ℝ) ^ (k + 1)| ≤
      ((k + 1 : ℕ) : ℝ) ^ 2 * (((a : ℝ) - 1) / N) ^ 2 / N := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let x : ℝ := ((a : ℝ) - 1) / N
  let y : ℝ := ((a - k : ℕ) : ℝ) / N
  let f : ℝ := (a.descFactorial k : ℝ) / (N : ℝ) ^ k
  have hf : 0 ≤ f := by positivity
  have hfle : f ≤ 2 * x ^ 2 := normalizedFactorial_le_twice_centered_sq hN ha hk
  have hxy : |x - y| ≤ (k : ℝ) / N := by
    dsimp only [x, y]
    rw [← sub_div, abs_div, abs_of_pos hNr]
    exact div_le_div_of_nonneg_right (centered_factor_gap a k (by omega)) hNr.le
  rw [pow_succ, normalizedFactorial_succ]
  change |x ^ k * x - y * f| ≤ _
  rw [show x ^ k * x - y * f = x * (x ^ k - f) + (x - y) * f by ring]
  calc
    _ ≤ |x| * |x ^ k - f| + |x - y| * f := by
      simpa only [abs_mul, abs_of_nonneg hf] using
        (abs_add_le (x * (x ^ k - f)) ((x - y) * f))
    _ ≤ |x| * ((k : ℝ) ^ 2 * |x| / N) + ((k : ℝ) / N) * (2 * x ^ 2) := by
      gcongr
    _ = ((k : ℝ) ^ 2 + 2 * k) * x ^ 2 / N := by
      rw [show |x| * ((k : ℝ) ^ 2 * |x| / N) = (k : ℝ) ^ 2 * |x| ^ 2 / N by ring,
        sq_abs]
      ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ hNr.le
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg x)
      rw [Nat.cast_succ]
      nlinarith

private theorem centeredFactorialGap {N a k : ℕ} (hN : 0 < N) (ha : a ≤ N) (hk : 2 ≤ k) :
    |(((a : ℝ) - 1) / N) ^ k - (a.descFactorial k : ℝ) / (N : ℝ) ^ k| ≤
      (k : ℝ) ^ 2 * |((a : ℝ) - 1) / N| / N := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  induction k, hk using Nat.le_induction with
  | base =>
    rw [centeredFactorialGap_two N a hN, abs_div, abs_neg, abs_of_pos hNr]
    gcongr
    norm_num
    linarith [abs_nonneg (((a : ℝ) - 1) / N)]
  | succ k hk ih =>
    refine (centeredFactorialGap_succ hN ha hk ih).trans ?_
    gcongr
    rw [← sq_abs, pow_two]
    exact mul_le_of_le_one_right (abs_nonneg _) (normalizedCentered_abs_le_one hN ha)

private theorem centeredFactorialGap_of_three_le {N a k : ℕ}
    (hN : 0 < N) (ha : a ≤ N) (hk : 3 ≤ k) :
    |(((a : ℝ) - 1) / N) ^ k - (a.descFactorial k : ℝ) / (N : ℝ) ^ k| ≤
      (k : ℝ) ^ 2 * (((a : ℝ) - 1) / N) ^ 2 / N := by
  cases k with
  | zero => omega
  | succ k =>
    exact centeredFactorialGap_succ hN ha (by omega) (centeredFactorialGap hN ha (by omega))

private theorem abs_prod_gap_le {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a b u d : ι → ℝ) (ha : ∀ i, |a i| ≤ u i) (hb : ∀ i, |b i| ≤ u i)
    (hd : ∀ i, |a i - b i| ≤ d i) :
    |(∏ i ∈ s, a i) - ∏ i ∈ s, b i| ≤ ∑ j ∈ s, d j * ∏ i ∈ s.erase j, u i := by
  have hu (i : ι) : 0 ≤ u i := (abs_nonneg _).trans (ha i)
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [prod_insert hj, prod_insert hj, sum_insert hj, erase_insert_eq_erase,
      erase_eq_of_notMem hj]
    have hsplit :
        a j * (∏ i ∈ s, a i) - b j * ∏ i ∈ s, b i =
          (a j - b j) * (∏ i ∈ s, a i) + b j * ((∏ i ∈ s, a i) - ∏ i ∈ s, b i) := by ring
    rw [hsplit]
    have hterms :
        (∑ l ∈ s, d l * ∏ i ∈ (insert j s).erase l, u i) =
          u j * ∑ l ∈ s, d l * ∏ i ∈ s.erase l, u i := by
      rw [mul_sum]
      apply sum_congr rfl
      intro l hl
      rw [erase_insert_of_ne (show j ≠ l from fun h => hj (h ▸ hl)),
        prod_insert (fun h => hj (mem_erase.mp h).2)]
      ring
    rw [hterms]
    calc
      _ ≤ |a j - b j| * (∏ i ∈ s, |a i|) +
          |b j| * |(∏ i ∈ s, a i) - ∏ i ∈ s, b i| := by
        simpa only [abs_mul, abs_prod] using
          abs_add_le ((a j - b j) * ∏ i ∈ s, a i)
            (b j * ((∏ i ∈ s, a i) - ∏ i ∈ s, b i))
      _ ≤ _ := by
        apply add_le_add
        · exact mul_le_mul (hd j)
            (prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => ha i))
            (prod_nonneg fun _ _ => abs_nonneg _) ((abs_nonneg _).trans (hd j))
        · exact mul_le_mul (hb j) ih (abs_nonneg _) (hu j)

open Rhone.Coalescent.MohleSagitov.XiExpansion

private theorem injSum_gap_le {ι : Type*} [Fintype ι] {r : ℕ}
    (a b : Fin r → ι → ℝ) (u : ι → ℝ) (d : Fin r → ι → ℝ)
    (ha : ∀ j i, |a j i| ≤ u i) (hb : ∀ j i, |b j i| ≤ u i)
    (hd : ∀ j i, |a j i - b j i| ≤ d j i) :
    |injSum a - injSum b| ≤ ∑ j, (∑ i, d j i) * (∑ i, u i) ^ (r - 1) := by
  classical
  have hd0 (j : Fin r) (i : ι) : 0 ≤ d j i := (abs_nonneg _).trans (hd j i)
  have hprod (c : Fin r → ι) (j : Fin r) :
      d j (c j) * (∏ l ∈ univ.erase j, u (c l)) =
        ∏ l, Function.update (fun _ : Fin r => u) j (d j) l (c l) := by
    rw [← mul_prod_erase univ _ (mem_univ j), Function.update_self]
    congr 1
    apply prod_congr rfl
    intro l hl
    rw [Function.update_of_ne (ne_of_mem_erase hl)]
  unfold injSum
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ c : Fin r → ι, ∑ j, ∏ l,
        Function.update (fun _ : Fin r => u) j (d j) l (c l) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c _ => ?_)
      simp_rw [← hprod]
      by_cases h : Function.Injective c
      · simp only [h, ↓reduceIte]
        exact abs_prod_gap_le univ (fun j => a j (c j)) (fun j => b j (c j))
          (fun j => u (c j)) (fun j => d j (c j)) (fun j => ha j _) (fun j => hb j _)
          (fun j => hd j _)
      · simp only [h, ↓reduceIte, sub_self, abs_zero]
        exact sum_nonneg fun j _ => mul_nonneg (hd0 j _)
          (prod_nonneg fun _ _ => (abs_nonneg _).trans (ha j _))
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [sum_prod_all, ← mul_prod_erase univ _ (mem_univ j), Function.update_self]
      congr 1
      have he : (∏ i ∈ (univ : Finset (Fin r)).erase j,
            ∑ x, Function.update (fun _ : Fin r => u) j (d j) i x) =
          ∏ _i ∈ (univ : Finset (Fin r)).erase j, ∑ x, u x := by
        apply prod_congr rfl
        intro i hi
        rw [Function.update_of_ne (ne_of_mem_erase hi)]
      rw [he, prod_const, card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin]

private theorem sum_w_prod_centered_injective {N r : ℕ} {Ω : Type*} [Fintype Ω]
    (M : CanningsModel N Ω) (hr : r ≤ N) (e : Fin r → Fin N)
    (he : Function.Injective e) (k : Fin r → ℕ) :
    ∑ ω, M.w ω * ∏ t, ((M.ν ω (e t) : ℝ) - 1) ^ k t = M.canonicalCenteredPowerMoment k := by
  classical
  let q : Fin r → Fin N := Fin.castLE hr
  let eq : Set.range q ≃ Set.range e :=
    (Equiv.ofInjective q (Fin.castLE_injective hr)).symm.trans (Equiv.ofInjective e he)
  let σ : Equiv.Perm (Fin N) := Equiv.extendSubtype eq
  have hσ (t : Fin r) : σ (q t) = e t := by
    rw [Equiv.extendSubtype_apply_of_mem eq (q t) (Set.mem_range_self t)]
    simp [eq]
  have h := M.exchangeable σ (fun ν => ∏ t : Fin r, ((ν (q t) : ℝ) - 1) ^ k t)
  simpa only [hσ, canonicalCenteredPowerMoment, dite_eq_left hr] using h

private theorem sum_w_injSum_centered {N r : ℕ} {Ω : Type*} [Fintype Ω]
    (M : CanningsModel N Ω) (hr : r ≤ N) (k : Fin r → ℕ) :
    ∑ ω, M.w ω * injSum (fun (j : Fin r) i => ((M.ν ω i : ℝ) - 1) ^ k j) =
      (N.descFactorial r : ℝ) * M.canonicalCenteredPowerMoment k := by
  classical
  unfold injSum
  have h (c : Fin r → Fin N) : ∑ ω, M.w ω * (if Function.Injective c then
      ∏ j, ((M.ν ω (c j) : ℝ) - 1) ^ k j else 0) =
      if Function.Injective c then M.canonicalCenteredPowerMoment k else 0 := by
    by_cases hc : Function.Injective c
    · simpa only [hc, ↓reduceIte] using sum_w_prod_centered_injective M hr c hc k
    · simp [hc]
  simp only [mul_sum]
  rw [sum_comm, sum_congr rfl (fun c _ => h c), sum_ite, sum_const_zero, add_zero,
    sum_const, nsmul_eq_mul]
  congr 1
  have hc : (univ.filter fun c : Fin r → Fin N => Function.Injective c).card =
      N.descFactorial r := by
    rw [← Fintype.card_subtype,
      Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding (Fin r) (Fin N)),
      Fintype.card_embedding_eq]
    simp
  exact_mod_cast hc

private theorem injSum_centered_div {N r : ℕ} (a : Fin N → ℕ) (k : Fin r → ℕ) :
    injSum (fun (j : Fin r) i => (((a i : ℝ) - 1) / N) ^ k j) =
      injSum (fun (j : Fin r) i => ((a i : ℝ) - 1) ^ k j) / (N : ℝ) ^ (∑ j, k j) := by
  classical
  unfold injSum
  rw [sum_div]
  apply sum_congr rfl
  intro c _
  by_cases hc : Function.Injective c
  · simp only [hc, ↓reduceIte, div_pow, prod_div_distrib, prod_pow_eq_pow_sum]
  · simp [hc]

private theorem canonicalCentered_norm {N r : ℕ} {Ω : Type*} [Fintype Ω]
    (M : CanningsModel N Ω) (hN : 0 < N) (hr : r ≤ N) {c : ℝ} (hc : 0 < c)
    (k : Fin r → ℕ) (hk : ∀ j, 2 ≤ k j) :
    M.canonicalCenteredPowerMoment k / (c * (N : ℝ) ^ ((∑ j, k j) - r)) =
      ∑ ω, (M.w ω / c) * ((N : ℝ) ^ r / (N.descFactorial r : ℝ)) *
        injSum (fun (j : Fin r) i => (((M.ν ω i : ℝ) - 1) / N) ^ k j) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hd : (0 : ℝ) < (N.descFactorial r : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr hr
  have hsk : r ≤ ∑ j, k j := by
    calc r = ∑ _j : Fin r, 1 := by simp
      _ ≤ ∑ j, k j := sum_le_sum fun j _ => by have := hk j; omega
  obtain ⟨m, hm⟩ : ∃ m, ∑ j, k j = m + r := ⟨(∑ j, k j) - r, by omega⟩
  simp only [injSum_centered_div]
  have h (ω : Ω) :
      (M.w ω / c) * ((N : ℝ) ^ r / (N.descFactorial r : ℝ)) *
          (injSum (fun (j : Fin r) i => ((M.ν ω i : ℝ) - 1) ^ k j) / (N : ℝ) ^ (∑ j, k j)) =
        ((N : ℝ) ^ r / (c * (N.descFactorial r : ℝ) * (N : ℝ) ^ (∑ j, k j))) *
          (M.w ω * injSum (fun (j : Fin r) i => ((M.ν ω i : ℝ) - 1) ^ k j)) := by
    field_simp
  rw [sum_congr rfl (fun ω _ => h ω), ← mul_sum, sum_w_injSum_centered M hr k, hm]
  simp only [Nat.add_sub_cancel]
  field_simp
  ring

private theorem sum_centered_abs_le_two {N : ℕ} (a : Fin N → ℕ) (ha : ∑ i, a i = N)
    (hN : 0 < N) :
    (∑ i, |((a i : ℝ) - 1) / N|) ≤ 2 := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hs : ∑ i, (a i : ℝ) = N := by exact_mod_cast ha
  calc
    _ ≤ ∑ i, ((a i : ℝ) + 1) / N := by
      apply sum_le_sum
      intro i _
      rw [abs_div, abs_of_pos hNr]
      apply div_le_div_of_nonneg_right _ hNr.le
      rw [abs_le]
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (a i)]
    _ = _ := by
      rw [← sum_div, sum_add_distrib, hs, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
      norm_num

private theorem sum_centered_sq_eq {N : ℕ} {Ω : Type*} [Fintype Ω]
    (M : CanningsModel N Ω) (hN : 0 < N) (ω : Ω) :
    (∑ i, (((M.ν ω i : ℝ) - 1) / N) ^ 2) =
      (∑ i, offspringProportion M ω i ^ 2) - 1 / (N : ℝ) := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hs : (∑ i, (M.ν ω i : ℝ)) = N := by exact_mod_cast M.sum_ν ω
  have ht (i : Fin N) : (((M.ν ω i : ℝ) - 1) / N) ^ 2 =
      offspringProportion M ω i ^ 2 + (1 - 2 * (M.ν ω i : ℝ)) / (N : ℝ) ^ 2 := by
    unfold offspringProportion
    ring
  rw [sum_congr rfl (fun i _ => ht i), sum_add_distrib, ← sum_div,
    sum_sub_distrib, ← mul_sum, hs, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

private theorem centered_injSum_sub_le {N r : ℕ} (a : Fin N → ℕ) (hs : ∑ i, a i = N)
    (hN : 0 < N) (hr : 2 ≤ r) (k : Fin r → ℕ) (hk : ∀ j, 2 ≤ k j) :
    |injSum (fun (j : Fin r) i => (((a i : ℝ) - 1) / N) ^ k j) -
      injSum (fun (j : Fin r) i => ((a i).descFactorial (k j) : ℝ) / (N : ℝ) ^ k j)| ≤
      ((∑ j, (k j : ℝ) ^ 2) * 4 ^ (r - 1)) / N * ∑ i, (((a i : ℝ) - 1) / N) ^ 2 := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let x (i : Fin N) : ℝ := ((a i : ℝ) - 1) / N
  have ha (i : Fin N) : a i ≤ N :=
    (single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq hs
  have hx (i : Fin N) : |x i| ≤ 1 := normalizedCentered_abs_le_one hN (ha i)
  have hl1 : ∑ i, |x i| ≤ 2 := sum_centered_abs_le_two a hs hN
  have hx2 (i : Fin N) : x i ^ 2 ≤ |x i| := by
    rw [← sq_abs, pow_two]
    exact mul_le_of_le_one_right (abs_nonneg _) (hx i)
  let V := ∑ i, x i ^ 2
  have hV : 0 ≤ V := sum_nonneg fun _ _ => sq_nonneg _
  have hV2 : V ≤ 2 := (sum_le_sum fun i _ => hx2 i).trans hl1
  have hb : (∑ i, 2 * x i ^ 2) ^ (r - 1) ≤ 2 * V * 4 ^ (r - 2) := by
    rw [← mul_sum, show r - 1 = (r - 2) + 1 by omega, pow_succ, mul_comm (2 * V)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have h (j : Fin r) :
      (∑ i, (k j : ℝ) ^ 2 * |x i| / N) ≤ (k j : ℝ) ^ 2 * 2 / N := by
    rw [← sum_div, ← mul_sum]
    gcongr
  refine (injSum_gap_le _ _ (fun i => 2 * x i ^ 2)
    (fun j i => (k j : ℝ) ^ 2 * |x i| / N) ?_ ?_ ?_).trans ?_
  · intro j i
    rw [abs_pow]
    have hpow : |x i| ^ k j ≤ |x i| ^ 2 :=
      pow_le_pow_of_le_one (abs_nonneg _) (hx i) (hk j)
    rw [sq_abs] at hpow
    linarith [sq_nonneg (x i)]
  · intro j i
    rw [abs_of_nonneg (by positivity)]
    exact normalizedFactorial_le_twice_centered_sq hN (ha i) (hk j)
  · intro j i
    exact centeredFactorialGap hN (ha i) (hk j)
  · calc
      _ ≤ ∑ j, ((k j : ℝ) ^ 2 * 2 / N) * (2 * V * 4 ^ (r - 2)) := by
        apply sum_le_sum
        intro j _
        exact mul_le_mul (h j) hb (by positivity) (by positivity)
      _ = _ := by
        change _ = ((∑ j, (k j : ℝ) ^ 2) * 4 ^ (r - 1)) / N * V
        rw [show r - 1 = (r - 2) + 1 by omega, pow_succ, ← sum_mul,
          ← sum_div, ← sum_mul]
        ring

private theorem centered_injSum_sub_le_one {N : ℕ} (a : Fin N → ℕ) (hs : ∑ i, a i = N)
    (hN : 0 < N) (k : Fin 1 → ℕ) (hk : ∀ j, 3 ≤ k j) :
    |injSum (fun (j : Fin 1) i => (((a i : ℝ) - 1) / N) ^ k j) -
      injSum (fun (j : Fin 1) i => ((a i).descFactorial (k j) : ℝ) / (N : ℝ) ^ k j)| ≤
      ((∑ j, (k j : ℝ) ^ 2) * 4 ^ (1 - 1 : ℕ)) / N *
        ∑ i, (((a i : ℝ) - 1) / N) ^ 2 := by
  classical
  have ha (i : Fin N) : a i ≤ N :=
    (single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq hs
  have hi (c : Fin 1 → Fin N) : Function.Injective c := Function.injective_of_subsingleton _
  let e : (Fin 1 → Fin N) ≃ Fin N := Equiv.funUnique (Fin 1) (Fin N)
  unfold injSum
  simp only [hi, ↓reduceIte, Fin.prod_univ_one]
  change |(∑ c : Fin 1 → Fin N, (((a (c 0) : ℝ) - 1) / N) ^ k 0) -
    ∑ c : Fin 1 → Fin N, ((a (c 0)).descFactorial (k 0) : ℝ) / (N : ℝ) ^ k 0| ≤ _
  have hsum (f : Fin N → ℝ) : (∑ c : Fin 1 → Fin N, f (c 0)) = ∑ i, f i := e.sum_comp f
  rw [hsum (fun i => (((a i : ℝ) - 1) / N) ^ k 0),
    hsum (fun i => ((a i).descFactorial (k 0) : ℝ) / (N : ℝ) ^ k 0),
    ← sum_sub_distrib]
  simp only [Nat.sub_self, pow_zero, mul_one, Fin.sum_univ_one]
  rw [mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => by
    simpa only [div_mul_eq_mul_div, mul_comm ((((a i : ℝ) - 1) / N) ^ 2)] using
      centeredFactorialGap_of_three_le hN (ha i) (hk 0))

/-- Source: mohle_sagitov2001, eq. (16), (20), (29)–(30), pp. 1550–1552, 1557. -/
theorem canonicalCenteredPowerMoment_sub_factorial_bound
    {N r : ℕ} {Ω : Type*} [Fintype Ω] (M : CanningsModel N Ω)
    (hr : 0 < r) (hN : 2 * r ≤ N) {c : ℝ} (hc : 0 < c)
    (k : Fin r → ℕ) (hk : ∀ j, 2 ≤ k j) :
    |M.canonicalCenteredPowerMoment k / (c * (N : ℝ) ^ ((∑ j, k j) - r)) -
      M.canonicalFactorialMoment k / (c * (N : ℝ) ^ ((∑ j, k j) - r))| ≤
      (((∑ j, (k j : ℝ) ^ 2) * 4 ^ (r - 1)) * 2 ^ r) / N *
        (M.pairCoalProb / c * (((N : ℝ) - 1) / N)) := by
  have hN0 : 0 < N := by omega
  have hN2 : 2 ≤ N := by omega
  by_cases he : r = 1 ∧ ∀ j, k j = 2
  · obtain ⟨rfl, h⟩ := he
    have hk' : k = fun _ => 2 := funext h
    rw [hk', M.canonicalCenteredPowerMoment_pair_eq, sub_self, abs_zero]
    have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast hN0
    exact mul_nonneg (by positivity) (mul_nonneg
      (div_nonneg M.pairCoalProb_nonneg hc.le) (div_nonneg (sub_nonneg.mpr hn1) (by positivity)))
  have hκ0 : 0 ≤ (N : ℝ) ^ r / (N.descFactorial r : ℝ) := by positivity
  have hκ := (kappa_bounds N r hN).2.1
  let K : ℝ := (∑ j, (k j : ℝ) ^ 2) * 4 ^ (r - 1)
  rw [canonicalCentered_norm M hN0 (by omega) hc k hk,
    canonical_norm_gen M hN0 (by omega) hc k hk, ← sum_sub_distrib]
  have hterm (ω : Ω) :
      |injSum (fun (j : Fin r) i => (((M.ν ω i : ℝ) - 1) / N) ^ k j) -
        injSum (fun (j : Fin r) i => ((M.ν ω i).descFactorial (k j) : ℝ) / (N : ℝ) ^ k j)| ≤
        (K / N) * (∑ i, offspringProportion M ω i ^ 2 - 1 / (N : ℝ)) := by
    rw [← sum_centered_sq_eq M hN0 ω]
    by_cases h : 2 ≤ r
    · exact centered_injSum_sub_le _ (M.sum_ν ω) hN0 h k hk
    · have hr1 : r = 1 := by omega
      subst r
      have hk3 (j : Fin 1) : 3 ≤ k j := by
        have hn : k j ≠ 2 := by
          intro hn
          apply he
          exact ⟨rfl, fun l => (congrArg k (Subsingleton.elim l j)).trans hn⟩
        have hkj := hk j
        omega
      exact centered_injSum_sub_le_one _ (M.sum_ν ω) hN0 k hk3
  have hsum :
      |∑ ω, ((M.w ω / c) * ((N : ℝ) ^ r / (N.descFactorial r : ℝ)) *
          injSum (fun (j : Fin r) i => (((M.ν ω i : ℝ) - 1) / N) ^ k j) -
        (M.w ω / c) * ((N : ℝ) ^ r / (N.descFactorial r : ℝ)) *
          injSum (fun (j : Fin r) i => ((M.ν ω i).descFactorial (k j) : ℝ) / (N : ℝ) ^ k j))| ≤
      (K * 2 ^ r / N) * ((∑ ω, M.w ω *
        ((∑ i, offspringProportion M ω i ^ 2) - 1 / (N : ℝ))) / c) := by
    rw [sum_div, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ω _ => ?_)
    rw [← mul_sub, abs_mul, abs_of_nonneg
      (mul_nonneg (div_nonneg (M.w_nonneg ω) hc.le) hκ0)]
    calc
      _ ≤ (M.w ω / c) * 2 ^ r *
          ((K / N) * ((∑ i, offspringProportion M ω i ^ 2) - 1 / (N : ℝ))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hκ (div_nonneg (M.w_nonneg ω) hc.le))
          (hterm ω) (abs_nonneg _)
          (mul_nonneg (div_nonneg (M.w_nonneg ω) hc.le) (pow_nonneg (by norm_num) _))
      _ = _ := by ring
  rw [sum_w_mul_variance M hN2] at hsum
  refine hsum.trans (le_of_eq ?_)
  dsimp only [K]
  ring

/-- Source: mohle_sagitov2001, p. 1557. -/
theorem tendsto_normalizedCenteredPowerMoment_sub_factorial
    {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)] (M : ∀ N, CanningsModel N (Ω N))
    (c : ℕ → ℝ) (hc : ∀ᶠ N in atTop, 0 < c N) {L : ℝ}
    (hscale : Tendsto (fun N => (M N).pairCoalProb / c N) atTop (𝓝 L))
    {r : ℕ} (hr : 0 < r) (k : Fin r → ℕ) (hk : ∀ j, 2 ≤ k j) :
    Tendsto (fun N =>
      (M N).canonicalCenteredPowerMoment k / (c N * (N : ℝ) ^ ((∑ j, k j) - r)) -
      (M N).canonicalFactorialMoment k / (c N * (N : ℝ) ^ ((∑ j, k j) - r))) atTop (𝓝 0) := by
  let K : ℝ := ((∑ j, (k j : ℝ) ^ 2) * 4 ^ (r - 1)) * 2 ^ r
  have hlim : Tendsto (fun N => K / N * ((M N).pairCoalProb / c N)) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_const_div_atTop_nhds_zero_nat K).mul hscale
  apply squeeze_zero_norm' _ hlim
  filter_upwards [eventually_ge_atTop (2 * r), hc] with N hN hcN
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  rw [Real.norm_eq_abs]
  refine ((M N).canonicalCenteredPowerMoment_sub_factorial_bound hr hN hcN k hk).trans ?_
  have hratio : ((N : ℝ) - 1) / N ≤ 1 := (div_le_one hNr).mpr (by linarith)
  change K / N * ((M N).pairCoalProb / c N * (((N : ℝ) - 1) / N)) ≤
    K / N * ((M N).pairCoalProb / c N)
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (div_nonneg (M N).pairCoalProb_nonneg hcN.le) hratio) (by positivity)

/-- Source: mohle_sagitov2001, eq. (16), (20), pp. 1550–1552, 1557. -/
theorem tendsto_normalizedCenteredPowerMoment_iff_factorial
    {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)] (M : ∀ N, CanningsModel N (Ω N))
    (hc : ∀ᶠ N in atTop, 0 < (M N).pairCoalProb)
    {r : ℕ} (hr : 0 < r) (k : Fin r → ℕ) (hk : ∀ j, 2 ≤ k j) (L : ℝ) :
    Tendsto (fun N => (M N).canonicalCenteredPowerMoment k /
      ((M N).pairCoalProb * (N : ℝ) ^ ((∑ j, k j) - r))) atTop (𝓝 L) ↔
    Tendsto (fun N => (M N).canonicalFactorialMoment k /
      ((M N).pairCoalProb * (N : ℝ) ^ ((∑ j, k j) - r))) atTop (𝓝 L) := by
  have hscale : Tendsto (fun N => (M N).pairCoalProb / (M N).pairCoalProb) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hc] with N hN
    exact (div_self hN.ne').symm
  have hgap := tendsto_normalizedCenteredPowerMoment_sub_factorial M _ hc hscale hr k hk
  constructor
  · intro h
    simpa only [sub_zero, sub_sub_cancel] using h.sub hgap
  · intro h
    simpa only [zero_add, sub_add_cancel] using hgap.add h

/-- Source: mohle_sagitov2001, eq. (16), (20), pp. 1550–1552, 1557. -/
theorem orderedCenteredPowerMomentLimits_iff_orderedFactorialMomentLimits
    {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)] (M : ∀ N, CanningsModel N (Ω N))
    (hc : ∀ᶠ N in atTop, 0 < (M N).pairCoalProb) :
    (∀ (r : ℕ) (k : Fin r → ℕ), 0 < r → (∀ j, 2 ≤ k j) → Antitone k →
      ∃ L : ℝ, Tendsto (fun N => (M N).canonicalCenteredPowerMoment k /
        ((M N).pairCoalProb * (N : ℝ) ^ ((∑ j, k j) - r))) atTop (𝓝 L)) ↔
    (∀ (r : ℕ) (k : Fin r → ℕ), 0 < r → (∀ j, 2 ≤ k j) → Antitone k →
      ∃ L : ℝ, Tendsto (fun N => (M N).canonicalFactorialMoment k /
        ((M N).pairCoalProb * (N : ℝ) ^ ((∑ j, k j) - r))) atTop (𝓝 L)) := by
  constructor
  · intro h r k hr hk horder
    obtain ⟨L, hL⟩ := h r k hr hk horder
    exact ⟨L, (tendsto_normalizedCenteredPowerMoment_iff_factorial M hc hr k hk L).mp hL⟩
  · intro h r k hr hk horder
    obtain ⟨L, hL⟩ := h r k hr hk horder
    exact ⟨L, (tendsto_normalizedCenteredPowerMoment_iff_factorial M hc hr k hk L).mpr hL⟩

end

end Rhone.MarkovChain.CanningsModel
