/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Rhone.Statistics.EValues.BallEnclosure
public import Rhone.Statistics.EValues.CompositeNullBetting

/-! # Haplotype homozygosity, iHS, XP-EHH, Garud H12, and betting e-processes -/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal MeasureTheory Topology

namespace Rhone.Statistics.SelectionScans.HaplotypeHomozygosity

open Rhone.Statistics.DependenceBudget
open Rhone.Statistics.DependentPairedTest
open Rhone.Statistics.EValues

section ExtendedHaplotypeHomozygosity

noncomputable def ehh {n : ℕ} (H : Fin n → ℕ → Bool) (w : ℕ) : ℝ :=
  ((Finset.univ.filter fun p : Fin n × Fin n =>
    p.1 ≠ p.2 ∧ ∀ k : Fin w, H p.1 k.val = H p.2 k.val).card : ℝ) /
  ((n : ℝ) * ((n : ℝ) - 1))

private lemma mul_sub_one_nonneg (n : ℕ) : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) := by
  rcases n with _ | _ | m
  · simp
  · simp
  · push_cast
    nlinarith

private lemma mul_sub_one_pos {n : ℕ} (hn : 2 ≤ n) : 0 < (n : ℝ) * ((n : ℝ) - 1) := by
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  nlinarith

private lemma card_offDiag_univ_real (n : ℕ) :
    (((Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2).card : ℕ) : ℝ) =
      (n : ℝ) * ((n : ℝ) - 1) := by
  have hset :
      (Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2) =
        (Finset.univ : Finset (Fin n)).offDiag := by
    ext p
    simp [Finset.mem_offDiag]
  rw [hset, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
  rw [Nat.cast_sub (Nat.le_mul_self n), Nat.cast_mul]
  ring

theorem ehh_nonneg {n : ℕ} (H : Fin n → ℕ → Bool) (w : ℕ) : 0 ≤ ehh H w :=
  div_nonneg (Nat.cast_nonneg _) (mul_sub_one_nonneg n)

theorem ehh_le_one {n : ℕ} (H : Fin n → ℕ → Bool) (w : ℕ) (hn : 2 ≤ n) : ehh H w ≤ 1 := by
  unfold ehh
  have hden : 0 < (n : ℝ) * ((n : ℝ) - 1) := mul_sub_one_pos hn
  rw [div_le_one hden, ← card_offDiag_univ_real n]
  exact_mod_cast Finset.card_le_card fun p hp => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact hp.1

theorem ehh_zero_eq_one {n : ℕ} (H : Fin n → ℕ → Bool) (hn : 2 ≤ n) : ehh H 0 = 1 := by
  unfold ehh
  have hden : (n : ℝ) * ((n : ℝ) - 1) ≠ 0 := (mul_sub_one_pos hn).ne'
  have hset :
      (Finset.univ.filter fun p : Fin n × Fin n =>
        p.1 ≠ p.2 ∧ ∀ k : Fin 0, H p.1 k.val = H p.2 k.val) =
      (Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2) := by
    ext p
    simp
  rw [hset, card_offDiag_univ_real n, div_self hden]

theorem ehh_antitone_in_window {n : ℕ} (H : Fin n → ℕ → Bool) {w₁ w₂ : ℕ} (hw : w₁ ≤ w₂) :
    ehh H w₂ ≤ ehh H w₁ := by
  unfold ehh
  refine div_le_div_of_nonneg_right ?_ (mul_sub_one_nonneg n)
  exact_mod_cast Finset.card_le_card fun p hp => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact ⟨hp.1, fun k => hp.2 ⟨k.val, lt_of_lt_of_le k.isLt hw⟩⟩

theorem ehh_eq_one_of_identical {n : ℕ} (H : Fin n → ℕ → Bool) (w : ℕ) (hn : 2 ≤ n)
    (hid : ∀ i j (k : Fin w), H i k.val = H j k.val) : ehh H w = 1 := by
  unfold ehh
  have hden : (n : ℝ) * ((n : ℝ) - 1) ≠ 0 := (mul_sub_one_pos hn).ne'
  have hset :
      (Finset.univ.filter fun p : Fin n × Fin n =>
        p.1 ≠ p.2 ∧ ∀ k : Fin w, H p.1 k.val = H p.2 k.val) =
      (Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
    intro _
    exact hid p.1 p.2
  rw [hset, card_offDiag_univ_real n, div_self hden]

noncomputable def ehhModel (r t x : ℝ) : ℝ :=
  Real.exp (-2 * r * t * x)

noncomputable def ihhModel (r t L : ℝ) : ℝ :=
  (1 - Real.exp (-2 * r * t * L)) / (2 * r * t)

theorem ehhModel_pos (r t x : ℝ) : 0 < ehhModel r t x :=
  Real.exp_pos _

theorem ehhModel_le_one {r t x : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) (hx : 0 ≤ x) :
    ehhModel r t x ≤ 1 := by
  unfold ehhModel
  rw [Real.exp_le_one_iff]
  have hrt : 0 ≤ r * t := mul_nonneg hr ht
  nlinarith

theorem ehhModel_antitone_x {r t x₁ x₂ : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) (hx : x₁ ≤ x₂) :
    ehhModel r t x₂ ≤ ehhModel r t x₁ := by
  unfold ehhModel
  rw [Real.exp_le_exp]
  have hrt : 0 ≤ r * t := mul_nonneg hr ht
  nlinarith

theorem ihhModel_eq_integral {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (L : ℝ) :
    ∫ x in (0 : ℝ)..L, ehhModel r t x = ihhModel r t L := by
  set c : ℝ := 2 * r * t with hc_def
  have hc_pos : 0 < c := by positivity
  have hc_ne : c ≠ 0 := hc_pos.ne'
  let F : ℝ → ℝ := fun x => -Real.exp (-c * x) / c
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) L, HasDerivAt F (ehhModel r t x) x := by
    intro x _
    have hlin : HasDerivAt (fun s : ℝ => -c * s) (-c) x := by
      simpa using (hasDerivAt_id x).const_mul (-c)
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (-c * s)) (Real.exp (-c * x) * (-c)) x :=
      hlin.exp
    have hF : HasDerivAt F (-(Real.exp (-c * x) * (-c)) / c) x :=
      (hexp.neg).div_const c
    have heq : -(Real.exp (-c * x) * (-c)) / c = ehhModel r t x := by
      unfold ehhModel
      rw [hc_def]
      have harg : -(2 * r * t) * x = -2 * r * t * x := by ring
      rw [harg]
      field_simp [hc_ne]
    rwa [heq] at hF
  have hint : IntervalIntegrable (ehhModel r t) volume 0 L := by
    have hcont : Continuous (ehhModel r t) := by
      unfold ehhModel
      fun_prop
    exact hcont.intervalIntegrable 0 L
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  unfold ihhModel
  rw [hc_def]
  have harg : -(2 * r * t) * L = -2 * r * t * L := by ring
  rw [mul_zero, Real.exp_zero, harg]
  ring

theorem ihhModel_pos {r t L : ℝ} (hr : 0 < r) (ht : 0 < t) (hL : 0 < L) :
    0 < ihhModel r t L := by
  unfold ihhModel
  have hden : 0 < 2 * r * t := by positivity
  have harg : -2 * r * t * L < 0 := by nlinarith
  have hexp : Real.exp (-2 * r * t * L) < 1 := Real.exp_lt_one_iff.mpr harg
  exact div_pos (by linarith) hden

theorem ihhModel_strictAnti_t {r L t₁ t₂ : ℝ} (hr : 0 < r) (hL : 0 < L)
    (ht₁ : 0 < t₁) (hlt : t₁ < t₂) :
    ihhModel r t₂ L < ihhModel r t₁ L := by
  have ht₂ : 0 < t₂ := lt_trans ht₁ hlt
  rw [← ihhModel_eq_integral hr ht₂ L, ← ihhModel_eq_integral hr ht₁ L]
  have hcont₂ : ContinuousOn (ehhModel r t₂) (Set.Icc 0 L) := by
    have h : Continuous (ehhModel r t₂) := by unfold ehhModel; fun_prop
    exact h.continuousOn
  have hcont₁ : ContinuousOn (ehhModel r t₁) (Set.Icc 0 L) := by
    have h : Continuous (ehhModel r t₁) := by unfold ehhModel; fun_prop
    exact h.continuousOn
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hL hcont₂ hcont₁
    ?_ ?_
  · intro x hx
    unfold ehhModel
    rw [Real.exp_le_exp]
    have hrx : 0 ≤ r * x := mul_nonneg hr.le hx.1.le
    nlinarith
  · refine ⟨L / 2, ⟨by linarith, by linarith⟩, ?_⟩
    unfold ehhModel
    rw [Real.exp_lt_exp]
    have hrL : 0 < r * (L / 2) := by positivity
    nlinarith

end ExtendedHaplotypeHomozygosity

section IHSAndXPEHH

noncomputable def unstdIHS (ihhA ihhD : ℝ) : ℝ :=
  Real.log (ihhA / ihhD)

noncomputable def unstdXPEHH (ihh1 ihh2 : ℝ) : ℝ :=
  Real.log (ihh1 / ihh2)

theorem xpehh_swap {ihh1 ihh2 : ℝ} (h1 : 0 < ihh1) (h2 : 0 < ihh2) :
    unstdXPEHH ihh1 ihh2 = -unstdXPEHH ihh2 ihh1 := by
  unfold unstdXPEHH
  rw [Real.log_div h1.ne' h2.ne', Real.log_div h2.ne' h1.ne']
  ring

theorem unstdIHS_neg_of_younger_derived {r L tD tA : ℝ} (hr : 0 < r) (hL : 0 < L)
    (htD : 0 < tD) (hlt : tD < tA) :
    unstdIHS (ihhModel r tA L) (ihhModel r tD L) < 0 := by
  unfold unstdIHS
  have htA : 0 < tA := lt_trans htD hlt
  have hA : 0 < ihhModel r tA L := ihhModel_pos hr htA hL
  have hD : 0 < ihhModel r tD L := ihhModel_pos hr htD hL
  have hlt_ihh : ihhModel r tA L < ihhModel r tD L := ihhModel_strictAnti_t hr hL htD hlt
  exact Real.log_neg (div_pos hA hD) ((div_lt_one hD).mpr hlt_ihh)

theorem unstdXPEHH_pos_of_recent_sweep {r L t1 t2 : ℝ} (hr : 0 < r) (hL : 0 < L)
    (ht1 : 0 < t1) (hlt : t1 < t2) :
    0 < unstdXPEHH (ihhModel r t1 L) (ihhModel r t2 L) := by
  unfold unstdXPEHH
  have ht2 : 0 < t2 := lt_trans ht1 hlt
  have h2 : 0 < ihhModel r t2 L := ihhModel_pos hr ht2 hL
  have hlt_ihh : ihhModel r t2 L < ihhModel r t1 L := ihhModel_strictAnti_t hr hL ht1 hlt
  exact Real.log_pos ((one_lt_div h2).mpr hlt_ihh)

end IHSAndXPEHH

section GarudHaplotypeStatistics

def garudH1 {K : ℕ} (p : Fin K → ℝ) : ℝ :=
  ∑ i : Fin K, (p i) ^ 2

def garudH2 {K : ℕ} (hK : 1 ≤ K) (p : Fin K → ℝ) : ℝ :=
  garudH1 p - (p ⟨0, hK⟩) ^ 2

def garudH12 {K : ℕ} (hK : 2 ≤ K) (p : Fin K → ℝ) : ℝ :=
  (p ⟨0, by omega⟩ + p ⟨1, by omega⟩) ^ 2 +
    ∑ i ∈ Finset.univ.filter (fun i : Fin K => 2 ≤ i.val), (p i) ^ 2

noncomputable def garudH2H1 {K : ℕ} (hK : 1 ≤ K) (p : Fin K → ℝ) : ℝ :=
  garudH2 hK p / garudH1 p

private lemma sum_fin_split_two {K : ℕ} (hK : 2 ≤ K) (f : Fin K → ℝ) :
    ∑ i : Fin K, f i =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ +
        ∑ i ∈ Finset.univ.filter (fun i : Fin K => 2 ≤ i.val), f i := by
  let i0 : Fin K := ⟨0, by omega⟩
  let i1 : Fin K := ⟨1, by omega⟩
  let rest : Finset (Fin K) := Finset.univ.filter (fun i : Fin K => 2 ≤ i.val)
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have h0rest : i0 ∉ rest := by simp [i0, rest]
  have h1rest : i1 ∉ rest := by simp [i1, rest]
  have huniv : (Finset.univ : Finset (Fin K)) = insert i0 (insert i1 rest) := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff, i0, i1,
      rest, Fin.ext_iff]
    omega
  conv_lhs => rw [huniv]
  rw [Finset.sum_insert (by simp [h01, h0rest]), Finset.sum_insert h1rest]
  simp only [i0, i1, rest]
  ring

theorem garudH12_eq_H1_add_two_mul {K : ℕ} (hK : 2 ≤ K) (p : Fin K → ℝ) :
    garudH12 hK p = garudH1 p + 2 * p ⟨0, by omega⟩ * p ⟨1, by omega⟩ := by
  unfold garudH12 garudH1
  rw [sum_fin_split_two hK (fun i => (p i) ^ 2)]
  ring

theorem garudH1_ge_inv_card {K : ℕ} (hK : 1 ≤ K) {p : Fin K → ℝ}
    (hp_sum : ∑ i : Fin K, p i = 1) :
    (1 : ℝ) / (K : ℝ) ≤ garudH1 p := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hKne : (K : ℝ) ≠ 0 := hKpos.ne'
  have hnonneg : 0 ≤ ∑ i : Fin K, (p i - 1 / (K : ℝ)) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hexpand :
      ∑ i : Fin K, (p i - 1 / (K : ℝ)) ^ 2 = garudH1 p - 1 / (K : ℝ) := by
    calc
      ∑ i : Fin K, (p i - 1 / (K : ℝ)) ^ 2
        = ∑ i : Fin K, ((p i) ^ 2 - (2 / (K : ℝ)) * p i + (1 / (K : ℝ)) ^ 2) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            ring
      _ = (∑ i : Fin K, (p i) ^ 2) - (2 / (K : ℝ)) * (∑ i : Fin K, p i) +
            ∑ _i : Fin K, (1 / (K : ℝ)) ^ 2 := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = garudH1 p - 2 / (K : ℝ) * 1 + (K : ℝ) * (1 / (K : ℝ)) ^ 2 := by
            rw [hp_sum]
            simp [garudH1]
      _ = garudH1 p - 1 / (K : ℝ) := by
            field_simp [hKne]
            ring
  linarith

theorem garudH1_le_garudH12 {K : ℕ} (hK : 2 ≤ K) {p : Fin K → ℝ}
    (hp_nonneg : ∀ i, 0 ≤ p i) :
    garudH1 p ≤ garudH12 hK p := by
  rw [garudH12_eq_H1_add_two_mul]
  have h0 : 0 ≤ p ⟨0, by omega⟩ := hp_nonneg _
  have h1 : 0 ≤ p ⟨1, by omega⟩ := hp_nonneg _
  nlinarith

theorem garudH12_le_one {K : ℕ} (hK : 2 ≤ K) {p : Fin K → ℝ}
    (hp_nonneg : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin K, p i = 1) :
    garudH12 hK p ≤ 1 := by
  unfold garudH12
  have hsplit := sum_fin_split_two hK p
  rw [hp_sum] at hsplit
  have hrest_nonneg :
      0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin K => 2 ≤ i.val), p i :=
    Finset.sum_nonneg fun i _ => hp_nonneg i
  have htop_nonneg : 0 ≤ p ⟨0, by omega⟩ + p ⟨1, by omega⟩ :=
    add_nonneg (hp_nonneg _) (hp_nonneg _)
  have htop_le_one : p ⟨0, by omega⟩ + p ⟨1, by omega⟩ ≤ 1 := by linarith
  have htop_sq : (p ⟨0, by omega⟩ + p ⟨1, by omega⟩) ^ 2 ≤
      p ⟨0, by omega⟩ + p ⟨1, by omega⟩ := by nlinarith
  have hrest_sq :
      ∑ i ∈ Finset.univ.filter (fun i : Fin K => 2 ≤ i.val), (p i) ^ 2 ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin K => 2 ≤ i.val), p i := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hi0 : 0 ≤ p i := hp_nonneg i
    have hi1 : p i ≤ 1 := by
      rw [← hp_sum]
      exact Finset.single_le_sum (fun j _ => hp_nonneg j) (Finset.mem_univ i)
    nlinarith
  linarith

theorem garudH12_ge_sq_top_two {K : ℕ} (hK : 2 ≤ K) (p : Fin K → ℝ) :
    (p ⟨0, by omega⟩ + p ⟨1, by omega⟩) ^ 2 ≤ garudH12 hK p := by
  unfold garudH12
  have hnonneg :
      0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin K => 2 ≤ i.val), (p i) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg (p i)
  linarith

theorem garudH2H1_bounds {K : ℕ} (hK : 1 ≤ K) {p : Fin K → ℝ}
    (hp_nonneg : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin K, p i = 1) (hp_anti : Antitone p) :
    0 ≤ garudH2H1 hK p ∧ garudH2H1 hK p ≤ 1 - 1 / (K : ℝ) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hH1_ge : 1 / (K : ℝ) ≤ garudH1 p := garudH1_ge_inv_card hK hp_sum
  have hH1_pos : 0 < garudH1 p := lt_of_lt_of_le (by positivity) hH1_ge
  have hH2_nonneg : 0 ≤ garudH2 hK p := by
    unfold garudH2 garudH1
    have hle : (p ⟨0, hK⟩) ^ 2 ≤ ∑ i : Fin K, (p i) ^ 2 :=
      Finset.single_le_sum (fun i _ => sq_nonneg (p i)) (Finset.mem_univ (⟨0, hK⟩ : Fin K))
    linarith
  constructor
  · exact div_nonneg hH2_nonneg hH1_pos.le
  · have hH1_le : garudH1 p ≤ (K : ℝ) * (p ⟨0, hK⟩) ^ 2 := by
      unfold garudH1
      calc
        ∑ i : Fin K, (p i) ^ 2
          ≤ ∑ _i : Fin K, (p ⟨0, hK⟩) ^ 2 := by
              refine Finset.sum_le_sum fun i _ => ?_
              have hle : p i ≤ p ⟨0, hK⟩ := hp_anti (Nat.zero_le i.val)
              exact sq_le_sq' (by linarith [hp_nonneg i, hp_nonneg (⟨0, hK⟩ : Fin K)]) hle
        _ = (K : ℝ) * (p ⟨0, hK⟩) ^ 2 := by simp
    have hfrac : 1 / (K : ℝ) ≤ (p ⟨0, hK⟩) ^ 2 / garudH1 p := by
      rw [div_le_div_iff₀ hKpos hH1_pos]
      linarith
    have heq : garudH2H1 hK p = 1 - (p ⟨0, hK⟩) ^ 2 / garudH1 p := by
      unfold garudH2H1 garudH2
      rw [sub_div, div_self hH1_pos.ne']
    linarith

theorem garud_hard_sweep {K : ℕ} (hK : 2 ≤ K) {p : Fin K → ℝ}
    (h0 : p ⟨0, by omega⟩ = 1) (hrest : ∀ i : Fin K, i.val ≠ 0 → p i = 0) :
    garudH12 hK p = 1 ∧ garudH2H1 (by omega) p = 0 := by
  have h1 : p ⟨1, by omega⟩ = 0 := hrest ⟨1, by omega⟩ (by simp)
  have htail :
      ∑ i ∈ Finset.univ.filter (fun i : Fin K => 2 ≤ i.val), (p i) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi2 : 2 ≤ i.val := (Finset.mem_filter.mp hi).2
    rw [hrest i (by omega)]
    ring
  have hH1 : garudH1 p = 1 := by
    unfold garudH1
    rw [sum_fin_split_two hK (fun i => (p i) ^ 2), h0, h1, htail]
    ring
  constructor
  · unfold garudH12
    rw [h0, h1, htail]
    ring
  · unfold garudH2H1 garudH2
    rw [hH1, h0]
    norm_num

theorem garud_soft_two_haplotype_sweep {K : ℕ} (hK : 2 ≤ K) {p : Fin K → ℝ}
    (h0 : p ⟨0, by omega⟩ = 1 / 2) (h1 : p ⟨1, by omega⟩ = 1 / 2)
    (hrest : ∀ i : Fin K, 2 ≤ i.val → p i = 0) :
    garudH12 hK p = 1 ∧ garudH2H1 (by omega) p = 1 / 2 := by
  have htail :
      ∑ i ∈ Finset.univ.filter (fun i : Fin K => 2 ≤ i.val), (p i) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [hrest i (Finset.mem_filter.mp hi).2]
    ring
  have hH1 : garudH1 p = 1 / 2 := by
    unfold garudH1
    rw [sum_fin_split_two hK (fun i => (p i) ^ 2), h0, h1, htail]
    norm_num
  constructor
  · unfold garudH12
    rw [h0, h1, htail]
    norm_num
  · unfold garudH2H1 garudH2
    rw [hH1, h0]
    norm_num

theorem garud_hard_vs_soft_separation {K : ℕ} (hK : 2 ≤ K) {p : Fin K → ℝ}
    (hsum : p ⟨0, by omega⟩ + p ⟨1, by omega⟩ = 1)
    (h1pos : 0 < p ⟨1, by omega⟩)
    (hord : p ⟨1, by omega⟩ ≤ p ⟨0, by omega⟩)
    (hrest : ∀ i : Fin K, 2 ≤ i.val → p i = 0) :
    garudH12 hK p = 1 ∧
      0 < garudH2H1 (by omega) p ∧
      garudH2H1 (by omega) p ≤ 1 / 2 := by
  have htail :
      ∑ i ∈ Finset.univ.filter (fun i : Fin K => 2 ≤ i.val), (p i) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [hrest i (Finset.mem_filter.mp hi).2]
    ring
  have hH1 : garudH1 p = (p ⟨0, by omega⟩) ^ 2 + (p ⟨1, by omega⟩) ^ 2 := by
    unfold garudH1
    rw [sum_fin_split_two hK (fun i => (p i) ^ 2), htail, add_zero]
  have hH2 : garudH2 (by omega) p = (p ⟨1, by omega⟩) ^ 2 := by
    unfold garudH2
    rw [hH1]
    ring
  have h0pos : 0 < p ⟨0, by omega⟩ := lt_of_lt_of_le h1pos hord
  have hH1_pos : 0 < garudH1 p := by
    rw [hH1]
    positivity
  have hH2_pos : 0 < garudH2 (by omega) p := by
    rw [hH2]
    positivity
  refine ⟨?_, div_pos hH2_pos hH1_pos, ?_⟩
  · unfold garudH12
    rw [hsum, htail]
    ring
  · unfold garudH2H1
    rw [hH2, hH1, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    nlinarith

end GarudHaplotypeStatistics

section XPEHHBettingProcess

noncomputable def xpEhhPairScore (h₁ h₂ : ℝ) : ℝ :=
  if h₂ < h₁ then 1 else if h₁ < h₂ then -1 else 0

def xpEhhPairScoreRat (h₁ h₂ : ℚ) : ℚ :=
  if h₂ < h₁ then 1 else if h₁ < h₂ then -1 else 0

theorem abs_xpEhhPairScore_le_one (h₁ h₂ : ℝ) : |xpEhhPairScore h₁ h₂| ≤ 1 := by
  unfold xpEhhPairScore
  split_ifs <;> norm_num

theorem xpEhhPairScore_swap (h₁ h₂ : ℝ) :
    xpEhhPairScore h₂ h₁ = -xpEhhPairScore h₁ h₂ := by
  unfold xpEhhPairScore
  rcases lt_trichotomy h₁ h₂ with hlt | rfl | hgt
  · have hnot : ¬ h₂ < h₁ := lt_asymm hlt
    simp [hlt, hnot]
  · simp
  · have hnot : ¬ h₁ < h₂ := lt_asymm hgt
    simp [hgt, hnot]

theorem xpEhhPairScore_eq_one_iff_unstdXPEHH_pos {h₁ h₂ : ℝ}
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) :
    xpEhhPairScore h₁ h₂ = 1 ↔ 0 < unstdXPEHH h₁ h₂ := by
  unfold unstdXPEHH
  rw [Real.log_pos_iff (div_pos hh₁ hh₂).le, one_lt_div hh₂]
  unfold xpEhhPairScore
  split_ifs with hgt hlt
  · simp [hgt]
  · simp [hgt]; norm_num
  · simp [hgt]

theorem xpEhhPairScore_eq_neg_one_iff_unstdXPEHH_neg {h₁ h₂ : ℝ}
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) :
    xpEhhPairScore h₁ h₂ = -1 ↔ unstdXPEHH h₁ h₂ < 0 := by
  rw [xpehh_swap hh₁ hh₂, neg_lt_zero, ← xpEhhPairScore_eq_one_iff_unstdXPEHH_pos hh₂ hh₁,
    xpEhhPairScore_swap]
  constructor <;> intro h <;> linarith

theorem xpEhhPairScore_eq_zero_iff_unstdXPEHH_zero {h₁ h₂ : ℝ}
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) :
    xpEhhPairScore h₁ h₂ = 0 ↔ unstdXPEHH h₁ h₂ = 0 := by
  rcases lt_trichotomy h₁ h₂ with hlt | rfl | hgt
  · have hscore : xpEhhPairScore h₁ h₂ = -1 := by
      unfold xpEhhPairScore
      simp [hlt, lt_asymm hlt]
    have hxp : unstdXPEHH h₁ h₂ < 0 :=
      (xpEhhPairScore_eq_neg_one_iff_unstdXPEHH_neg hh₁ hh₂).mp hscore
    rw [hscore]
    exact ⟨by norm_num, fun h => absurd h hxp.ne⟩
  · have hscore : xpEhhPairScore h₁ h₁ = 0 := by simp [xpEhhPairScore]
    have hxp : unstdXPEHH h₁ h₁ = 0 := by
      unfold unstdXPEHH
      rw [div_self hh₁.ne', Real.log_one]
    simp [hscore, hxp]
  · have hscore : xpEhhPairScore h₁ h₂ = 1 := by
      unfold xpEhhPairScore
      simp [hgt]
    have hxp : 0 < unstdXPEHH h₁ h₂ :=
      (xpEhhPairScore_eq_one_iff_unstdXPEHH_pos hh₁ hh₂).mp hscore
    rw [hscore]
    exact ⟨by norm_num, fun h => absurd h hxp.ne'⟩

theorem xpEhhPairScore_recent_sweep {r L t₁ t₂ : ℝ} (hr : 0 < r) (hL : 0 < L)
    (ht₁ : 0 < t₁) (hlt : t₁ < t₂) :
    xpEhhPairScore (ihhModel r t₁ L) (ihhModel r t₂ L) = 1 := by
  have ht₂ : 0 < t₂ := lt_trans ht₁ hlt
  exact (xpEhhPairScore_eq_one_iff_unstdXPEHH_pos (ihhModel_pos hr ht₁ hL)
    (ihhModel_pos hr ht₂ hL)).mpr (unstdXPEHH_pos_of_recent_sweep hr hL ht₁ hlt)

theorem xpEhhPairScoreRat_cast (h₁ h₂ : ℚ) :
    (xpEhhPairScoreRat h₁ h₂ : ℝ) = xpEhhPairScore (h₁ : ℝ) (h₂ : ℝ) := by
  unfold xpEhhPairScoreRat xpEhhPairScore
  by_cases hgt : h₂ < h₁
  · simp [hgt, Rat.cast_lt.mpr hgt]
  · by_cases hlt : h₁ < h₂
    · have hgt' : ¬ (h₂ : ℝ) < (h₁ : ℝ) := by simpa [Rat.cast_lt] using hgt
      simp [hgt, hlt, hgt', Rat.cast_lt.mpr hlt]
    · have hgt' : ¬ (h₂ : ℝ) < (h₁ : ℝ) := by simpa [Rat.cast_lt] using hgt
      have hlt' : ¬ (h₁ : ℝ) < (h₂ : ℝ) := by simpa [Rat.cast_lt] using hlt
      simp [hgt, hlt, hgt', hlt']

noncomputable def xpEhhWindowScore {X : Type*} (ihh : X → ℝ) (ab : X × X) : ℝ :=
  xpEhhPairScore (ihh ab.1) (ihh ab.2)

theorem rejection_xpEhhWindowScore_exchangeable_eq_zero {X : Type*} [Fintype X]
    (Q : Law (X × X)) (hexch : ∀ a b : X, Q.mass (a, b) = Q.mass (b, a)) (ihh : X → ℝ) :
    rejection Q (xpEhhWindowScore ihh) = 0 := by
  unfold rejection xpEhhWindowScore
  have hswap :
      ∑ ab : X × X, Q.mass ab * xpEhhPairScore (ihh ab.1) (ihh ab.2) =
      -(∑ ab : X × X, Q.mass ab * xpEhhPairScore (ihh ab.1) (ihh ab.2)) := by
    calc
      ∑ ab : X × X, Q.mass ab * xpEhhPairScore (ihh ab.1) (ihh ab.2)
        = ∑ ab : X × X,
            Q.mass (Equiv.prodComm X X ab) *
              xpEhhPairScore (ihh (Equiv.prodComm X X ab).1)
                (ihh (Equiv.prodComm X X ab).2) :=
            (Equiv.sum_comp (Equiv.prodComm X X)
              (fun ab : X × X =>
                Q.mass ab * xpEhhPairScore (ihh ab.1) (ihh ab.2))).symm
      _ = ∑ ab : X × X, -(Q.mass ab * xpEhhPairScore (ihh ab.1) (ihh ab.2)) := by
            refine Finset.sum_congr rfl fun ab _ => ?_
            rcases ab with ⟨a, b⟩
            simp only [Equiv.prodComm_apply, Prod.swap_prod_mk]
            rw [hexch b a, xpEhhPairScore_swap]
            ring
      _ = -(∑ ab : X × X, Q.mass ab * xpEhhPairScore (ihh ab.1) (ihh ab.2)) := by
            rw [Finset.sum_neg_distrib]
  linarith

noncomputable def xpEhhBettingProcess {X : Type*} (ihh : X → ℝ) (lam : ℝ) (t : ℕ)
    (ω : ℕ → X × X) : ℝ :=
  bettingProcess (xpEhhWindowScore ihh) lam t ω

noncomputable def xpEhhBettingTestSupermartingale {X : Type*} [Fintype X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (Q : Law (X × X))
    (hexch : ∀ a b : X, Q.mass (a, b) = Q.mass (b, a)) (ihh : X → ℝ)
    {lam : ℝ} (hlam : |lam| ≤ 1) :
    TestSupermartingale (coordFiltration (X × X)) (iidStreamMeasure Q) :=
  bettingProcess_testSupermartingale Q (xpEhhWindowScore ihh) lam
    (fun ab => one_add_mul_nonneg_of_abs_le_one hlam (abs_xpEhhPairScore_le_one _ _))
    (by rw [rejection_xpEhhWindowScore_exchangeable_eq_zero Q hexch ihh, mul_zero])

noncomputable def xpEhhBettingFiniteEValue {X : Type*} [Fintype X] (Q : Law (X × X))
    (hexch : ∀ a b : X, Q.mass (a, b) = Q.mass (b, a)) (ihh : X → ℝ)
    {lam : ℝ} (hlam : |lam| ≤ 1) (L : ℕ) :
    FiniteEValue (iid Q L) :=
  bettingProcess_finiteEValue Q (xpEhhWindowScore ihh) lam L
    (fun ab => one_add_mul_nonneg_of_abs_le_one hlam (abs_xpEhhPairScore_le_one _ _))
    (by rw [rejection_xpEhhWindowScore_exchangeable_eq_zero Q hexch ihh, mul_zero])

theorem xpEhhBetting_exchangeable_null_valid {X : Type*} [Fintype X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (Q : Law (X × X))
    (hexch : ∀ a b : X, Q.mass (a, b) = Q.mass (b, a)) (ihh : X → ℝ)
    {lam : ℝ} (hlam : |lam| ≤ 1) :
    (∀ {α : ℝ}, 0 < α →
      (iidStreamMeasure Q).real
        {ω | ∃ t : ℕ, 1 / α ≤ xpEhhBettingProcess ihh lam t ω} ≤ α) ∧
    (∀ (τ : (ℕ → X × X) → ℕ) {α : ℝ}, 0 < α →
      (iidStreamMeasure Q).real
        {ω | 1 / α ≤ xpEhhBettingProcess ihh lam (τ ω) ω} ≤ α) ∧
    (∀ L : ℕ, rejection (iid Q L) (bettingFiniteVal (xpEhhWindowScore ihh) lam L) = 1) := by
  let M := xpEhhBettingTestSupermartingale Q hexch ihh hlam
  refine ⟨fun {_α} hα => supermartingale_anytime_ville M hα,
    fun τ {_α} hα => supermartingale_anytime_ville_stopped M τ hα, fun L => ?_⟩
  exact bettingProcess_finite_expect_eq_one Q (xpEhhWindowScore ihh) lam L
    (rejection_xpEhhWindowScore_exchangeable_eq_zero Q hexch ihh)

theorem xpEhhBetting_pos_log_growth {X : Type*} [Fintype X] (Q : Law (X × X))
    (ihh : X → ℝ) (hne : rejection Q (xpEhhWindowScore ihh) ≠ 0) :
    let μ := rejection Q (xpEhhWindowScore ihh)
    let lam := μ / 2
    |lam| ≤ 1 ∧
    (∀ ab, 0 < 1 + lam * xpEhhWindowScore ihh ab) ∧
    0 < μ ^ 2 / 4 ∧
    μ ^ 2 / 4 ≤ rejection Q (fun ab => Real.log (1 + lam * xpEhhWindowScore ihh ab)) ∧
    ∀ L : ℕ, (L : ℝ) * (μ ^ 2 / 4) ≤
      rejection (iid Q L)
        (fun ω => Real.log (bettingFiniteVal (xpEhhWindowScore ihh) lam L ω)) := by
  intro μ lam
  have hZ : ∀ ab : X × X, |xpEhhWindowScore ihh ab| ≤ 1 :=
    fun ab => abs_xpEhhPairScore_le_one (ihh ab.1) (ihh ab.2)
  have hkelly := bettingProcess_kelly_log_growth Q hZ hne
  have hμ_abs : |μ| ≤ 1 := abs_rejection_le_one Q hZ
  have hlam : |lam| ≤ 1 := by
    dsimp only [lam]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  exact ⟨hlam, fun ab => (hkelly.1 ab).2, hkelly.2.1, hkelly.2.2.1, hkelly.2.2.2⟩

theorem xpEhhBetting_pos_log_growth_sweep {r L_win t₁ t₂ : ℝ} (hr : 0 < r)
    (hL : 0 < L_win) (ht₁ : 0 < t₁) (hlt : t₁ < t₂)
    (Q : Law (Bool × Bool)) (hbias : Q.mass (false, true) < Q.mass (true, false)) :
    let ihh : Bool → ℝ := fun b => if b then ihhModel r t₁ L_win else ihhModel r t₂ L_win
    let μ := Q.mass (true, false) - Q.mass (false, true)
    let lam := μ / 2
    rejection Q (xpEhhWindowScore ihh) = μ ∧
    (0 < lam ∧ |lam| ≤ 1) ∧
    (∀ ab, 0 < 1 + lam * xpEhhWindowScore ihh ab) ∧
    0 < μ ^ 2 / 4 ∧
    μ ^ 2 / 4 ≤ rejection Q (fun ab => Real.log (1 + lam * xpEhhWindowScore ihh ab)) ∧
    ∀ N : ℕ, (N : ℝ) * (μ ^ 2 / 4) ≤
      rejection (iid Q N)
        (fun ω => Real.log (bettingFiniteVal (xpEhhWindowScore ihh) lam N ω)) := by
  intro ihh μ lam
  have hpos_score : xpEhhPairScore (ihhModel r t₁ L_win) (ihhModel r t₂ L_win) = 1 :=
    xpEhhPairScore_recent_sweep hr hL ht₁ hlt
  have hneg_score : xpEhhPairScore (ihhModel r t₂ L_win) (ihhModel r t₁ L_win) = -1 := by
    rw [xpEhhPairScore_swap, hpos_score]
  have hμ : rejection Q (xpEhhWindowScore ihh) = μ := by
    unfold rejection xpEhhWindowScore
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, ihh, ↓reduceIte, Bool.false_eq_true, hpos_score, hneg_score]
    have hdiag₁ : xpEhhPairScore (ihhModel r t₁ L_win) (ihhModel r t₁ L_win) = 0 := by
      simp [xpEhhPairScore]
    have hdiag₂ : xpEhhPairScore (ihhModel r t₂ L_win) (ihhModel r t₂ L_win) = 0 := by
      simp [xpEhhPairScore]
    rw [hdiag₁, hdiag₂]
    dsimp only [μ]
    ring
  have hμ_pos : 0 < μ := sub_pos.mpr hbias
  have hne : rejection Q (xpEhhWindowScore ihh) ≠ 0 := by
    rw [hμ]
    exact hμ_pos.ne'
  have hgrowth := xpEhhBetting_pos_log_growth Q ihh hne
  dsimp only at hgrowth
  rw [hμ] at hgrowth
  have hlam_pos : 0 < lam := by
    dsimp only [lam]
    linarith
  exact ⟨hμ, ⟨hlam_pos, hgrowth.1⟩, hgrowth.2.1, hgrowth.2.2.1, hgrowth.2.2.2.1, hgrowth.2.2.2.2⟩

def evalXpEhhBettingRat (lam : ℚ) (pairs : List (ℚ × ℚ)) : RatInterval :=
  RatInterval.prodList
    (pairs.map fun p => RatInterval.point (1 + lam * xpEhhPairScoreRat p.1 p.2))

theorem evalXpEhhBettingRat_mem {X : Type*} {L : ℕ} (lam : ℚ) (ihhRat : X → ℚ)
    (ω : Fin L → X × X) :
    (evalXpEhhBettingRat lam (List.ofFn fun t => (ihhRat (ω t).1, ihhRat (ω t).2))).containsReal
      (bettingFiniteVal (xpEhhWindowScore fun x => (ihhRat x : ℝ)) (lam : ℝ) L ω) := by
  unfold evalXpEhhBettingRat bettingFiniteVal xpEhhWindowScore
  rw [List.map_ofFn]
  refine RatInterval.prodList_ofFn_mem
    (fun t => RatInterval.point (1 + lam * xpEhhPairScoreRat (ihhRat (ω t).1) (ihhRat (ω t).2)))
    (fun t => 1 + (lam : ℝ) * xpEhhPairScore (ihhRat (ω t).1 : ℝ) (ihhRat (ω t).2 : ℝ)) ?_
  intro t
  have hmem := RatInterval.point_mem
    (1 + lam * xpEhhPairScoreRat (ihhRat (ω t).1) (ihhRat (ω t).2))
  simpa [xpEhhPairScoreRat_cast, Rat.cast_add, Rat.cast_mul, Rat.cast_one] using hmem

theorem xpEhhBetting_computable_ball_confidence_set_sound {X : Type*} [Fintype X] {L : ℕ}
    (P : Law (Fin L → X × X)) (Q : Law (X × X))
    (hexch : ∀ a b : X, Q.mass (a, b) = Q.mass (b, a))
    (ihhRat : X → ℚ) {lam : ℚ} (hlam : |(lam : ℝ)| ≤ 1)
    {α δ : ℚ} (hα : 0 ≤ α) (hTV : totalVariation P (iid Q L) ≤ (δ : ℝ)) :
    1 - (α : ℝ) ≤
      probability P (fun ω =>
        decideConfidenceSetMembershipRat α δ
          (evalXpEhhBettingRat lam (List.ofFn fun t => (ihhRat (ω t).1, ihhRat (ω t).2))) =
            true) ∧
    probability P (fun ω =>
      decideConfidenceSetRejectionRat α δ
        (evalXpEhhBettingRat lam (List.ofFn fun t => (ihhRat (ω t).1, ihhRat (ω t).2))) =
          true) ≤ (α : ℝ) := by
  let ihh : X → ℝ := fun x => (ihhRat x : ℝ)
  let E : Unit → (Fin L → X × X) → ℝ :=
    fun _ => bettingFiniteVal (xpEhhWindowScore ihh) (lam : ℝ) L
  let B : Unit → (Fin L → X × X) → RatInterval :=
    fun _ ω => evalXpEhhBettingRat lam (List.ofFn fun t => (ihhRat (ω t).1, ihhRat (ω t).2))
  let fev := xpEhhBettingFiniteEValue Q hexch ihh hlam L
  exact computable_ball_confidence_set_sound E B P (iid Q L) (θ := ())
    (fun ω => evalXpEhhBettingRat_mem lam ihhRat ω) fev.nonneg fev.expect_le_one hα hTV

theorem witness_xpEhh_betting_rejects :
    decideConfidenceSetRejectionRat (1 / 20) (1 / 100)
      (evalXpEhhBettingRat (1 / 2)
        [(9 / 4, 5 / 4), (2, 6 / 5), (11 / 5, 13 / 10), (5 / 2, 7 / 5),
         (3 / 2, 3 / 2), (19 / 10, 11 / 10), (23 / 10, 6 / 5), (11 / 10, 7 / 5),
         (12 / 5, 3 / 2), (21 / 10, 5 / 4), (7 / 3, 4 / 3), (13 / 5, 7 / 5),
         (17 / 8, 9 / 8), (5 / 2, 13 / 10)]) = true := by
  decide +kernel

end XPEHHBettingProcess

end Rhone.Statistics.SelectionScans.HaplotypeHomozygosity
