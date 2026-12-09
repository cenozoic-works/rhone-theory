/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.MohleSagitov.CentralDistinctErrorReal
public import Rhone.Coalescent.MohleSagitov.InjectiveSumBounds

/-! # Falling factorials against powers for r distinct indices -/

@[expose] public section

noncomputable section
namespace Rhone.Coalescent.MohleSagitov.XiExpansion

open Finset

variable {N : ℕ} {ν : Fin N → ℕ} {r : ℕ}

theorem distinct_error_small_gen (hsum : ∑ i, ν i = N) (hr : 2 ≤ r) (hN : 2 * r ≤ N)
    (k : Fin r → ℕ) (hk : ∀ j, 2 ≤ k j) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hall : ∀ i, (ν i : ℝ) / N ≤ τ) :
    |(1 - 1 / ((N : ℝ) * offP ν 2)) *
        injSum (fun (j : Fin r) (i : Fin N) => ((ν i : ℝ) / N) ^ k j) -
      ((N : ℝ) ^ r / (N.descFactorial r : ℝ)) *
        injSum (fun (j : Fin r) (i : Fin N) =>
          ((ν i).descFactorial (k j) : ℝ) / (N : ℝ) ^ k j)| ≤ 2 ^ r * τ * offF ν 2 := by
  have hN0 : 0 < N := by omega
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN0
  have hv : offF ν 2 = offP ν 2 - 1 / N := offF_two hsum hN0
  have hs1 := offP_two_ge hsum hN0
  have hspos : 0 < offP ν 2 := lt_of_lt_of_le (by positivity) hs1
  have hv0 : 0 ≤ offF ν 2 := offF_nonneg ν 2
  have hsτ : offP ν 2 ≤ τ := offP_two_le_tau hall hsum hN0
  have hvs : offF ν 2 ≤ offP ν 2 := by rw [hv]; linarith [one_div_pos.mpr hNpos]
  obtain ⟨hκ1, hκ2, -⟩ := kappa_bounds N r hN
  have hNs : 1 ≤ (N : ℝ) * offP ν 2 := by
    have := mul_le_mul_of_nonneg_left hs1 hNpos.le
    rwa [mul_one_div_cancel hNpos.ne'] at this
  have hρ0 : 0 ≤ 1 - 1 / ((N : ℝ) * offP ν 2) := by
    rw [sub_nonneg, div_le_one (by positivity)]
    exact hNs
  have hρv : 1 - 1 / ((N : ℝ) * offP ν 2) = offF ν 2 / offP ν 2 := by
    rw [hv]; field_simp
  set u : Fin r → Fin N → ℝ := fun j i => ((ν i : ℝ) / N) ^ k j with hu
  set g : Fin r → Fin N → ℝ :=
    fun j i => ((ν i).descFactorial (k j) : ℝ) / (N : ℝ) ^ k j with hg
  have hu0 : ∀ j i, 0 ≤ u j i := fun j i => pow_nonneg (y_nonneg ν i) _
  have hg0 : ∀ j i, 0 ≤ g j i := fun j i => by positivity
  have hgu : ∀ j i, g j i ≤ u j i := fun j i => by
    have := coord_f_le (ν i) (k j) hN0
    rw [hg, hu]
    simpa using this
  have hH0 := injSum_nonneg u hu0
  have hHt0 := injSum_nonneg g hg0
  have hHle := injSum_le_prod_sum u hu0
  have hHtle := injSum_le_prod_sum g hg0
  have hP : ∀ j, ∑ i, u j i ≤ τ ^ (k j - 2) * offP ν 2 := fun j => offP_le_tau hall (hk j)
  have hF : ∀ j, ∑ i, g j i ≤ τ ^ (k j - 2) * offF ν 2 := fun j => offF_le_tau hall hN0 (hk j)
  set g0 : ℝ := ∏ j : Fin r, τ ^ (k j - 2) with hg0def
  have hg0le : g0 ≤ 1 := Finset.prod_le_one₀ (fun j _ => by positivity) fun j _ =>
    pow_le_one₀ hτ0.le hτ1
  have hg0nn : 0 ≤ g0 := Finset.prod_nonneg fun j _ => by positivity
  have hprodP : ∏ j, ∑ i, u j i ≤ g0 * offP ν 2 ^ r := by
    calc ∏ j, ∑ i, u j i ≤ ∏ j : Fin r, (τ ^ (k j - 2) * offP ν 2) :=
          Finset.prod_le_prod₀ (fun j _ => Finset.sum_nonneg fun i _ => hu0 j i)
            fun j _ => hP j
      _ = g0 * offP ν 2 ^ r := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hprodF : ∏ j, ∑ i, g j i ≤ g0 * offF ν 2 ^ r := by
    calc ∏ j, ∑ i, g j i ≤ ∏ j : Fin r, (τ ^ (k j - 2) * offF ν 2) :=
          Finset.prod_le_prod₀ (fun j _ => Finset.sum_nonneg fun i _ => hg0 j i)
            fun j _ => hF j
      _ = g0 * offF ν 2 ^ r := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  obtain ⟨q, rfl⟩ : ∃ q, r = q + 2 := ⟨r - 2, by omega⟩
  have hsq : offP ν 2 ^ (q + 1) ≤ τ := by
    calc offP ν 2 ^ (q + 1) ≤ offP ν 2 := pow_le_of_le_one hspos.le (hsτ.trans hτ1) (by omega)
      _ ≤ τ := hsτ
  have hvq : offF ν 2 ^ (q + 1) ≤ τ := by
    calc offF ν 2 ^ (q + 1) ≤ offF ν 2 :=
          pow_le_of_le_one hv0 ((hvs.trans hsτ).trans hτ1) (by omega)
      _ ≤ τ := hvs.trans hsτ
  have h1 : (1 - 1 / ((N : ℝ) * offP ν 2)) * injSum u ≤ τ * offF ν 2 := by
    rw [hρv]
    calc offF ν 2 / offP ν 2 * injSum u ≤ offF ν 2 / offP ν 2 * (g0 * offP ν 2 ^ (q + 2)) :=
          mul_le_mul_of_nonneg_left (hHle.trans hprodP) (by positivity)
      _ = offF ν 2 * (g0 * offP ν 2 ^ (q + 1)) := by
          field_simp
          ring
      _ ≤ offF ν 2 * (1 * τ) := by
          refine mul_le_mul_of_nonneg_left ?_ hv0
          exact mul_le_mul hg0le hsq (by positivity) zero_le_one
      _ = τ * offF ν 2 := by ring
  have h2 : ((N : ℝ) ^ (q + 2) / (N.descFactorial (q + 2) : ℝ)) * injSum g ≤
      2 ^ (q + 2) * τ * offF ν 2 := by
    calc ((N : ℝ) ^ (q + 2) / (N.descFactorial (q + 2) : ℝ)) * injSum g
        ≤ 2 ^ (q + 2) * (g0 * offF ν 2 ^ (q + 2)) :=
          mul_le_mul hκ2 (hHtle.trans hprodF) hHt0 (by positivity)
      _ = 2 ^ (q + 2) * (offF ν 2 * (g0 * offF ν 2 ^ (q + 1))) := by ring
      _ ≤ 2 ^ (q + 2) * (offF ν 2 * (1 * τ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine mul_le_mul_of_nonneg_left ?_ hv0
          exact mul_le_mul hg0le hvq (by positivity) zero_le_one
      _ = 2 ^ (q + 2) * τ * offF ν 2 := by ring
  have hk0 : 0 ≤ ((N : ℝ) ^ (q + 2) / (N.descFactorial (q + 2) : ℝ)) * injSum g :=
    mul_nonneg (by linarith) hHt0
  have hr0 : 0 ≤ (1 - 1 / ((N : ℝ) * offP ν 2)) * injSum u := mul_nonneg hρ0 hH0
  have h2τ : τ * offF ν 2 ≤ 2 ^ (q + 2) * τ * offF ν 2 := by
    have : (1 : ℝ) ≤ 2 ^ (q + 2) := one_le_pow₀ (by norm_num)
    nlinarith [mul_nonneg hτ0.le hv0]
  rw [abs_sub_le_iff]
  constructor <;> linarith

def errConst (k : Fin r → ℕ) : ℝ :=
  1 + ∑ j, (k j : ℝ) * ((k j : ℝ) - 1) / 2 + (r : ℝ) * 2 ^ r

theorem errConst_nonneg (k : Fin r → ℕ) (hk : ∀ j, 1 ≤ k j) : 0 ≤ errConst k := by
  unfold errConst
  have : 0 ≤ ∑ j, (k j : ℝ) * ((k j : ℝ) - 1) / 2 :=
    Finset.sum_nonneg fun j _ => by
      have : (1 : ℝ) ≤ k j := by exact_mod_cast hk j
      nlinarith
  positivity

theorem sum_error_le (hsum : ∑ i, ν i = N) (hN0 : 0 < N) (k : Fin r → ℕ) (hk : ∀ j, 2 ≤ k j) :
    ∑ j, (offP ν (k j) - offF ν (k j)) ≤ ∑ j, ((k j : ℝ) * ((k j : ℝ) - 1) / 2) / N := by
  refine Finset.sum_le_sum fun j _ => ?_
  obtain ⟨m, hm⟩ : ∃ m, k j = m + 1 := ⟨k j - 1, by have := hk j; omega⟩
  have h := offP_sub_offF_le hsum hN0 (m := m) (by have := hk j; omega)
  rw [hm]
  push_cast
  convert h using 2
  ring

theorem prod_offP_le (hsum : ∑ i, ν i = N) (hN0 : 0 < N) (hr : 1 ≤ r) (k : Fin r → ℕ)
    (hk : ∀ j, 2 ≤ k j) : ∏ j, offP ν (k j) ≤ offP ν 2 := by
  classical
  have j0 : Fin r := ⟨0, by omega⟩
  rw [← Finset.mul_prod_erase Finset.univ (fun j => offP ν (k j)) (Finset.mem_univ j0)]
  have h1 : ∏ j ∈ Finset.univ.erase j0, offP ν (k j) ≤ 1 :=
    Finset.prod_le_one₀ (fun j _ => offP_nonneg ν _) fun j _ =>
      offP_le_one hsum hN0 (by have := hk j; omega)
  have h2 := offP_le_two hsum hN0 (hk j0)
  have h3 := offP_nonneg ν (k j0)
  calc offP ν (k j0) * ∏ j ∈ Finset.univ.erase j0, offP ν (k j) ≤ offP ν 2 * 1 :=
        mul_le_mul h2 h1 (Finset.prod_nonneg fun j _ => offP_nonneg ν _) (offP_nonneg ν 2)
    _ = offP ν 2 := mul_one _

theorem distinct_error_big_gen (hsum : ∑ i, ν i = N) (hr : 2 ≤ r) (hN : 2 * r ≤ N)
    (k : Fin r → ℕ) (hk : ∀ j, 2 ≤ k j) {τ : ℝ} (hτ0 : 0 < τ) (hτN : 2 ≤ τ * N)
    (hbig : ∃ i, τ < (ν i : ℝ) / N) :
    |(1 - 1 / ((N : ℝ) * offP ν 2)) *
        injSum (fun (j : Fin r) (i : Fin N) => ((ν i : ℝ) / N) ^ k j) -
      ((N : ℝ) ^ r / (N.descFactorial r : ℝ)) *
        injSum (fun (j : Fin r) (i : Fin N) =>
          ((ν i).descFactorial (k j) : ℝ) / (N : ℝ) ^ k j)| ≤
      2 * errConst k / ((N : ℝ) * τ ^ 2) * offF ν 2 := by
  obtain ⟨i0, hi0⟩ := hbig
  have hN0 : 0 < N := by omega
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN0
  have hvlow : τ ^ 2 / 2 ≤ offF ν 2 := v_lower hN0 hτ0 hτN i0 hi0
  have hs1 := offP_two_ge hsum hN0
  have hspos : 0 < offP ν 2 := lt_of_lt_of_le (by positivity) hs1
  obtain ⟨hκ1, hκ2, hκ3⟩ := kappa_bounds N r hN
  have hNs : 1 ≤ (N : ℝ) * offP ν 2 := by
    have := mul_le_mul_of_nonneg_left hs1 hNpos.le
    rwa [mul_one_div_cancel hNpos.ne'] at this
  set u : Fin r → Fin N → ℝ := fun j i => ((ν i : ℝ) / N) ^ k j with hu
  set g : Fin r → Fin N → ℝ :=
    fun j i => ((ν i).descFactorial (k j) : ℝ) / (N : ℝ) ^ k j with hg
  have hu0 : ∀ j i, 0 ≤ u j i := fun j i => pow_nonneg (y_nonneg ν i) _
  have hg0 : ∀ j i, 0 ≤ g j i := fun j i => by positivity
  have hgu : ∀ j i, g j i ≤ u j i := fun j i => by
    have := coord_f_le (ν i) (k j) hN0
    rw [hg, hu]
    simpa using this
  obtain ⟨hmono, hdiff⟩ := injSum_sub_le u g hg0 hgu
  have hH0 := injSum_nonneg u hu0
  have hHt0 := injSum_nonneg g hg0
  have hHle := injSum_le_prod_sum u hu0
  have hHtle := injSum_le_prod_sum g hg0
  have hPle : ∀ j, ∑ i, u j i ≤ 1 := fun j => offP_le_one hsum hN0 (by have := hk j; omega)
  have hFP : ∀ j, ∑ i, g j i ≤ ∑ i, u j i := fun j => Finset.sum_le_sum fun i _ => hgu j i
  have hF0 : ∀ j, 0 ≤ ∑ i, g j i := fun j => Finset.sum_nonneg fun i _ => hg0 j i
  have hprodF1 : ∏ j, ∑ i, g j i ≤ 1 :=
    Finset.prod_le_one₀ (fun j _ => hF0 j) fun j _ => (hFP j).trans (hPle j)
  have hprod := prod_sub_prod_le (s := Finset.univ) (fun j => ∑ i, u j i) (fun j => ∑ i, g j i)
    hF0 hFP hPle
  have hsumerr := sum_error_le hsum hN0 k hk
  have hHs : injSum u ≤ offP ν 2 := hHle.trans (prod_offP_le hsum hN0 (by omega) k hk)
  have e1 : (1 / ((N : ℝ) * offP ν 2)) * injSum u ≤ 1 / N := by
    calc (1 / ((N : ℝ) * offP ν 2)) * injSum u ≤ (1 / ((N : ℝ) * offP ν 2)) * offP ν 2 :=
          mul_le_mul_of_nonneg_left hHs (by positivity)
      _ = 1 / N := by field_simp
  have e2 : injSum u - injSum g ≤ (∑ j, ((k j : ℝ) * ((k j : ℝ) - 1) / 2)) / N := by
    have h1 : injSum u - injSum g ≤ ∑ j, (offP ν (k j) - offF ν (k j)) :=
      hdiff.trans hprod
    refine h1.trans (hsumerr.trans ?_)
    rw [Finset.sum_div]
  have e3 : ((N : ℝ) ^ r / (N.descFactorial r : ℝ) - 1) * injSum g ≤ (r : ℝ) * 2 ^ r / N := by
    calc ((N : ℝ) ^ r / (N.descFactorial r : ℝ) - 1) * injSum g ≤
        ((r : ℝ) * 2 ^ r / N) * 1 :=
          mul_le_mul hκ3 (hHtle.trans hprodF1) hHt0 (by positivity)
      _ = _ := mul_one _
  have hconst : (1 / (N : ℝ)) + (∑ j, ((k j : ℝ) * ((k j : ℝ) - 1) / 2)) / N +
      (r : ℝ) * 2 ^ r / N = errConst k / N := by
    unfold errConst; ring
  have hfinal : errConst k / (N : ℝ) ≤ 2 * errConst k / ((N : ℝ) * τ ^ 2) * offF ν 2 := by
    have hc := errConst_nonneg k (fun j => by have := hk j; omega)
    calc errConst k / (N : ℝ) = 2 * errConst k / ((N : ℝ) * τ ^ 2) * (τ ^ 2 / 2) := by
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hvlow (by positivity)
  have hρ0 : 0 ≤ 1 - 1 / ((N : ℝ) * offP ν 2) := by
    rw [sub_nonneg, div_le_one (by positivity)]
    exact hNs
  have hκ0 : (0 : ℝ) ≤ (N : ℝ) ^ r / (N.descFactorial r : ℝ) - 1 := by linarith
  have a0 : 0 ≤ (1 / ((N : ℝ) * offP ν 2)) * injSum u := mul_nonneg (by positivity) hH0
  have a1 : 0 ≤ ((N : ℝ) ^ r / (N.descFactorial r : ℝ) - 1) * injSum g := mul_nonneg hκ0 hHt0
  have hid1 : (1 - 1 / ((N : ℝ) * offP ν 2)) * injSum u -
      (N : ℝ) ^ r / (N.descFactorial r : ℝ) * injSum g =
      -((1 / ((N : ℝ) * offP ν 2)) * injSum u) + (injSum u - injSum g) -
        ((N : ℝ) ^ r / (N.descFactorial r : ℝ) - 1) * injSum g := by ring
  have hid2 : (N : ℝ) ^ r / (N.descFactorial r : ℝ) * injSum g -
      (1 - 1 / ((N : ℝ) * offP ν 2)) * injSum u =
      ((1 / ((N : ℝ) * offP ν 2)) * injSum u) - (injSum u - injSum g) +
        ((N : ℝ) ^ r / (N.descFactorial r : ℝ) - 1) * injSum g := by ring
  rw [abs_sub_le_iff]
  constructor <;> linarith

theorem distinct_error_le_gen (hsum : ∑ i, ν i = N) (hr : 2 ≤ r) (hN : 2 * r ≤ N)
    (k : Fin r → ℕ) (hk : ∀ j, 2 ≤ k j) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hτN : 2 ≤ τ * N) :
    |(1 - 1 / ((N : ℝ) * offP ν 2)) *
        injSum (fun (j : Fin r) (i : Fin N) => ((ν i : ℝ) / N) ^ k j) -
      ((N : ℝ) ^ r / (N.descFactorial r : ℝ)) *
        injSum (fun (j : Fin r) (i : Fin N) =>
          ((ν i).descFactorial (k j) : ℝ) / (N : ℝ) ^ k j)| ≤
      (2 ^ r * τ + 2 * errConst k / ((N : ℝ) * τ ^ 2)) * offF ν 2 := by
  have hv0 : 0 ≤ offF ν 2 := offF_nonneg ν 2
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hextra : 0 ≤ 2 * errConst k / ((N : ℝ) * τ ^ 2) := by
    have := errConst_nonneg k (fun j => by have := hk j; omega)
    positivity
  by_cases hbig : ∃ i, τ < (ν i : ℝ) / N
  · refine (distinct_error_big_gen hsum hr hN k hk hτ0 hτN hbig).trans ?_
    nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2 ^ r) hτ0.le) hv0]
  · push Not at hbig
    refine (distinct_error_small_gen hsum hr hN k hk hτ0 hτ1 hbig).trans ?_
    nlinarith [mul_nonneg hextra hv0]

end Rhone.Coalescent.MohleSagitov.XiExpansion
