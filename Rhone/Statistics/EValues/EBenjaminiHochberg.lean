/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Statistics.EValues.BallEnclosure
public import Rhone.Statistics.EValues.CompositeNullBetting

/-! # Wang-Ramdas e-BH multiple testing under arbitrary dependence -/

@[expose] public section

open Finset
open Rhone.Statistics.DependenceBudget
open Rhone.Statistics.EValues
open scoped BigOperators

namespace Rhone.Statistics.EValues.EBenjaminiHochberg

section RealEbh

noncomputable def ebhThreshold (M : ℕ) (α : ℝ) (k : ℕ) : ℝ :=
  (M : ℝ) / (α * (k : ℝ))

open Classical in
noncomputable def ebhCountLe (M : ℕ) (α : ℝ) (e : Fin M → ℝ) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin M => ebhThreshold M α k ≤ e i).card

noncomputable def ebhCount (M : ℕ) (α : ℝ) (e : Fin M → ℝ) : ℕ :=
  ((Finset.range (M + 1)).filter fun k => k = 0 ∨ k ≤ ebhCountLe M α e k).max'
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos M), Or.inl rfl⟩⟩

open Classical in
noncomputable def ebhRejectSet (M : ℕ) (α : ℝ) (e : Fin M → ℝ) : Finset (Fin M) :=
  if ebhCount M α e = 0 then ∅
  else Finset.univ.filter fun i : Fin M => ebhThreshold M α (ebhCount M α e) ≤ e i

noncomputable def fdp {M : ℕ} (H₀ R : Finset (Fin M)) : ℝ :=
  if R.card = 0 then 0 else ((H₀ ∩ R).card : ℝ) / (R.card : ℝ)

theorem ebhCount_le_card (M : ℕ) (α : ℝ) (e : Fin M → ℝ) :
    ebhCount M α e ≤ M := by
  have hmem := Finset.max'_mem
    ((Finset.range (M + 1)).filter fun k => k = 0 ∨ k ≤ ebhCountLe M α e k)
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos M), Or.inl rfl⟩⟩
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hmem).1)

theorem ebhCount_spec (M : ℕ) (α : ℝ) (e : Fin M → ℝ) :
    ebhCount M α e = 0 ∨ ebhCount M α e ≤ ebhCountLe M α e (ebhCount M α e) := by
  have hmem := Finset.max'_mem
    ((Finset.range (M + 1)).filter fun k => k = 0 ∨ k ≤ ebhCountLe M α e k)
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos M), Or.inl rfl⟩⟩
  exact (Finset.mem_filter.mp hmem).2

theorem le_ebhCount_of_admissible {M k : ℕ} {α : ℝ} {e : Fin M → ℝ}
    (hkM : k ≤ M) (hadm : k = 0 ∨ k ≤ ebhCountLe M α e k) :
    k ≤ ebhCount M α e := by
  exact Finset.le_max'
    ((Finset.range (M + 1)).filter fun j => j = 0 ∨ j ≤ ebhCountLe M α e j) k
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hkM), hadm⟩)

theorem ebhThreshold_anti {M k₁ k₂ : ℕ} {α : ℝ}
    (hα : 0 < α) (hk₁ : 0 < k₁) (hle : k₁ ≤ k₂) :
    ebhThreshold M α k₂ ≤ ebhThreshold M α k₁ := by
  unfold ebhThreshold
  have hk1_pos : (0 : ℝ) < α * (k₁ : ℝ) := mul_pos hα (Nat.cast_pos.mpr hk₁)
  have hden_le : α * (k₁ : ℝ) ≤ α * (k₂ : ℝ) :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hle) hα.le
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg M) hk1_pos hden_le

theorem ebhCountLe_mono_k {M k₁ k₂ : ℕ} {α : ℝ} {e : Fin M → ℝ}
    (hα : 0 < α) (hk₁ : 0 < k₁) (hle : k₁ ≤ k₂) :
    ebhCountLe M α e k₁ ≤ ebhCountLe M α e k₂ := by
  unfold ebhCountLe
  refine Finset.card_le_card ?_
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact (ebhThreshold_anti hα hk₁ hle).trans hi

theorem ebhCount_eq_card_ebhRejectSet {M : ℕ} {α : ℝ} {e : Fin M → ℝ} (hα : 0 < α) :
    ebhCount M α e = (ebhRejectSet M α e).card := by
  by_cases h0 : ebhCount M α e = 0
  · simp [ebhRejectSet, h0]
  · have hkpos : 0 < ebhCount M α e := Nat.pos_of_ne_zero h0
    have hcard_eq : (ebhRejectSet M α e).card = ebhCountLe M α e (ebhCount M α e) := by
      simp [ebhRejectSet, ebhCountLe, h0]
    have hle : ebhCount M α e ≤ (ebhRejectSet M α e).card := by
      rw [hcard_eq]
      exact (ebhCount_spec M α e).resolve_left h0
    have hrM : (ebhRejectSet M α e).card ≤ M := by
      simpa [Fintype.card_fin] using Finset.card_le_univ (ebhRejectSet M α e)
    have hge : (ebhRejectSet M α e).card ≤ ebhCount M α e := by
      refine le_ebhCount_of_admissible hrM (Or.inr ?_)
      rw [hcard_eq]
      exact ebhCountLe_mono_k hα hkpos (hcard_eq ▸ hle)
    exact le_antisymm hle hge

theorem ebh_rejects_ge_M_div_k_alpha {M : ℕ} {α : ℝ} {e : Fin M → ℝ}
    (hα : 0 < α) (hk : 0 < ebhCount M α e) :
    ebhCount M α e = (ebhRejectSet M α e).card ∧
    ∀ i ∈ ebhRejectSet M α e,
      (M : ℝ) / (α * ((ebhRejectSet M α e).card : ℝ)) ≤ e i := by
  have hcard : ebhCount M α e = (ebhRejectSet M α e).card :=
    ebhCount_eq_card_ebhRejectSet hα
  refine ⟨hcard, fun i hi => ?_⟩
  have h0 : ebhCount M α e ≠ 0 := hk.ne'
  simp only [ebhRejectSet, h0, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  simpa only [ebhThreshold, hcard] using hi

theorem fdp_nonneg {M : ℕ} (H₀ R : Finset (Fin M)) : 0 ≤ fdp H₀ R := by
  unfold fdp
  split_ifs
  · exact le_rfl
  · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem fdp_le_one {M : ℕ} (H₀ R : Finset (Fin M)) : fdp H₀ R ≤ 1 := by
  unfold fdp
  split_ifs with h0
  · norm_num
  · have hpos : (0 : ℝ) < (R.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    rw [div_le_one hpos]
    exact Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)

theorem fdp_mem_unit {M : ℕ} (H₀ R : Finset (Fin M)) :
    0 ≤ fdp H₀ R ∧ fdp H₀ R ≤ 1 :=
  ⟨fdp_nonneg H₀ R, fdp_le_one H₀ R⟩

theorem fdp_le_ebh_sum_of_le {M : ℕ} {α : ℝ} (hM : 0 < M) (hα : 0 < α)
    (H₀ : Finset (Fin M)) {eLo e : Fin M → ℝ}
    (hle : ∀ i ∈ H₀, eLo i ≤ e i) (he : ∀ i ∈ H₀, 0 ≤ e i) :
    fdp H₀ (ebhRejectSet M α eLo) ≤ (α / (M : ℝ)) * ∑ i ∈ H₀, e i := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hratio : 0 ≤ α / (M : ℝ) := div_nonneg hα.le hMpos.le
  by_cases h0 : ebhCount M α eLo = 0
  · simp only [ebhRejectSet, h0, ↓reduceIte, fdp, Finset.card_empty]
    exact mul_nonneg hratio (Finset.sum_nonneg he)
  · have hkpos : 0 < ebhCount M α eLo := Nat.pos_of_ne_zero h0
    obtain ⟨hcard, hthr⟩ := ebh_rejects_ge_M_div_k_alpha hα hkpos
    set R := ebhRejectSet M α eLo
    have hRne : R.card ≠ 0 := by omega
    have hRpos : (0 : ℝ) < (R.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hRne)
    have hterm : ∀ i ∈ H₀ ∩ R, (1 : ℝ) / (R.card : ℝ) ≤ (α / (M : ℝ)) * e i := by
      intro i hi
      have hiH : i ∈ H₀ := (Finset.mem_inter.mp hi).1
      have hiR : i ∈ R := (Finset.mem_inter.mp hi).2
      have h1 : (M : ℝ) / (α * (R.card : ℝ)) ≤ e i := (hthr i hiR).trans (hle i hiH)
      have h2 := mul_le_mul_of_nonneg_left h1 hratio
      have hlhs : (α / (M : ℝ)) * ((M : ℝ) / (α * (R.card : ℝ))) = 1 / (R.card : ℝ) := by
        field_simp [hMpos.ne', hα.ne', hRpos.ne']
      rwa [hlhs] at h2
    calc
      fdp H₀ R = ((H₀ ∩ R).card : ℝ) / (R.card : ℝ) := by simp [fdp, hRne]
      _ = ∑ _i ∈ H₀ ∩ R, (1 : ℝ) / (R.card : ℝ) := by
        simp [div_eq_mul_inv]
      _ ≤ ∑ i ∈ H₀ ∩ R, (α / (M : ℝ)) * e i := Finset.sum_le_sum hterm
      _ = (α / (M : ℝ)) * ∑ i ∈ H₀ ∩ R, e i := (Finset.mul_sum _ _ _).symm
      _ ≤ (α / (M : ℝ)) * ∑ i ∈ H₀, e i :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left fun i hi _ => he i hi)
          hratio

theorem fdp_le_ebh_sum {M : ℕ} {α : ℝ} (hM : 0 < M) (hα : 0 < α)
    (H₀ : Finset (Fin M)) (e : Fin M → ℝ) (he : ∀ i ∈ H₀, 0 ≤ e i) :
    fdp H₀ (ebhRejectSet M α e) ≤ (α / (M : ℝ)) * ∑ i ∈ H₀, e i :=
  fdp_le_ebh_sum_of_le hM hα H₀ (fun _ _ => le_rfl) he

theorem ebh_monotone_in_alpha {M : ℕ} {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα : α₁ ≤ α₂)
    (e : Fin M → ℝ) :
    ebhCount M α₁ e ≤ ebhCount M α₂ e ∧
    ebhRejectSet M α₁ e ⊆ ebhRejectSet M α₂ e := by
  have hα₂ : 0 < α₂ := lt_of_lt_of_le hα₁ hα
  have hthr_le : ∀ {k : ℕ}, 0 < k → ebhThreshold M α₂ k ≤ ebhThreshold M α₁ k := by
    intro k hk
    unfold ebhThreshold
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg M)
      (mul_pos hα₁ (Nat.cast_pos.mpr hk))
      (mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg k))
  have hcnt_le : ∀ {k : ℕ}, 0 < k → ebhCountLe M α₁ e k ≤ ebhCountLe M α₂ e k := by
    intro k hk
    unfold ebhCountLe
    refine Finset.card_le_card fun i hi => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact (hthr_le hk).trans hi
  have hk_le : ebhCount M α₁ e ≤ ebhCount M α₂ e := by
    by_cases h0 : ebhCount M α₁ e = 0
    · simp [h0]
    · have hk1 : 0 < ebhCount M α₁ e := Nat.pos_of_ne_zero h0
      refine le_ebhCount_of_admissible (ebhCount_le_card M α₁ e) (Or.inr ?_)
      exact ((ebhCount_spec M α₁ e).resolve_left h0).trans (hcnt_le hk1)
  refine ⟨hk_le, ?_⟩
  by_cases h0 : ebhCount M α₁ e = 0
  · simp [ebhRejectSet, h0]
  · have hk1 : 0 < ebhCount M α₁ e := Nat.pos_of_ne_zero h0
    have hk2 : 0 < ebhCount M α₂ e := lt_of_lt_of_le hk1 hk_le
    intro i hi
    simp only [ebhRejectSet, h0, hk2.ne', ↓reduceIte, Finset.mem_filter, Finset.mem_univ,
      true_and] at hi ⊢
    exact ((ebhThreshold_anti hα₂ hk1 hk_le).trans (hthr_le hk1)).trans hi

theorem ebh_monotone_in_e {M : ℕ} {α : ℝ} (hα : 0 < α) {e₁ e₂ : Fin M → ℝ}
    (he : ∀ i, e₁ i ≤ e₂ i) :
    ebhCount M α e₁ ≤ ebhCount M α e₂ ∧
    ebhRejectSet M α e₁ ⊆ ebhRejectSet M α e₂ := by
  have hcnt_le : ∀ k : ℕ, ebhCountLe M α e₁ k ≤ ebhCountLe M α e₂ k := by
    intro k
    unfold ebhCountLe
    refine Finset.card_le_card fun i hi => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.trans (he i)
  have hk_le : ebhCount M α e₁ ≤ ebhCount M α e₂ := by
    by_cases h0 : ebhCount M α e₁ = 0
    · simp [h0]
    · refine le_ebhCount_of_admissible (ebhCount_le_card M α e₁) (Or.inr ?_)
      exact ((ebhCount_spec M α e₁).resolve_left h0).trans (hcnt_le _)
  refine ⟨hk_le, ?_⟩
  by_cases h0 : ebhCount M α e₁ = 0
  · simp [ebhRejectSet, h0]
  · have hk1 : 0 < ebhCount M α e₁ := Nat.pos_of_ne_zero h0
    have hk2 : 0 < ebhCount M α e₂ := lt_of_lt_of_le hk1 hk_le
    intro i hi
    simp only [ebhRejectSet, h0, hk2.ne', ↓reduceIte, Finset.mem_filter, Finset.mem_univ,
      true_and] at hi ⊢
    exact ((ebhThreshold_anti hα hk1 hk_le).trans hi).trans (he i)

private lemma rejection_mono {Ω : Type*} [Fintype Ω] (P : Law Ω) {f g : Ω → ℝ}
    (hfg : ∀ ω, f ω ≤ g ω) :
    rejection P f ≤ rejection P g := by
  unfold rejection
  exact Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hfg ω) (P.nonneg ω)

private lemma rejection_const_mul {Ω : Type*} [Fintype Ω] (P : Law Ω) (c : ℝ) (f : Ω → ℝ) :
    rejection P (fun ω => c * f ω) = c * rejection P f := by
  unfold rejection
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  ring

private lemma rejection_sum {Ω ι : Type*} [Fintype Ω] (P : Law Ω) (s : Finset ι)
    (f : ι → Ω → ℝ) :
    rejection P (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, rejection P (f i) := by
  unfold rejection
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

private lemma null_prop_mul_alpha_le_alpha {M : ℕ} {α : ℝ} (hM : 0 < M) (hα : 0 < α)
    (H₀ : Finset (Fin M)) :
    ((H₀.card : ℝ) / (M : ℝ)) * α ≤ α := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hle : (H₀.card : ℝ) / (M : ℝ) ≤ 1 := by
    rw [div_le_one hMpos]
    exact Nat.cast_le.mpr (by simpa [Fintype.card_fin] using Finset.card_le_univ H₀)
  calc
    ((H₀.card : ℝ) / (M : ℝ)) * α ≤ 1 * α := mul_le_mul_of_nonneg_right hle hα.le
    _ = α := one_mul α

theorem ebh_fdr_le_null_prop_mul_alpha {M : ℕ} {Ω : Type*} [Fintype Ω]
    (P : Law Ω) {α : ℝ} (hM : 0 < M) (hα : 0 < α)
    (H₀ : Finset (Fin M)) (E : Fin M → Ω → ℝ)
    (hnonneg : ∀ i ∈ H₀, ∀ ω, 0 ≤ E i ω)
    (heval : ∀ i ∈ H₀, rejection P (E i) ≤ 1) :
    rejection P (fun ω => fdp H₀ (ebhRejectSet M α (fun i => E i ω))) ≤
      ((H₀.card : ℝ) / (M : ℝ)) * α := by
  calc
    rejection P (fun ω => fdp H₀ (ebhRejectSet M α (fun i => E i ω)))
      ≤ rejection P (fun ω => (α / (M : ℝ)) * ∑ i ∈ H₀, E i ω) :=
        rejection_mono P fun ω =>
          fdp_le_ebh_sum hM hα H₀ (fun i => E i ω) fun i hi => hnonneg i hi ω
    _ = (α / (M : ℝ)) * ∑ i ∈ H₀, rejection P (E i) := by
        rw [rejection_const_mul, rejection_sum]
    _ ≤ (α / (M : ℝ)) * ∑ _i ∈ H₀, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => heval i hi)
          (div_nonneg hα.le (Nat.cast_nonneg M))
    _ = ((H₀.card : ℝ) / (M : ℝ)) * α := by
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
        ring

theorem ebh_fdr_le_alpha {M : ℕ} {Ω : Type*} [Fintype Ω]
    (P : Law Ω) {α : ℝ} (hM : 0 < M) (hα : 0 < α)
    (H₀ : Finset (Fin M)) (E : Fin M → Ω → ℝ)
    (hnonneg : ∀ i ∈ H₀, ∀ ω, 0 ≤ E i ω)
    (heval : ∀ i ∈ H₀, rejection P (E i) ≤ 1) :
    rejection P (fun ω => fdp H₀ (ebhRejectSet M α (fun i => E i ω))) ≤ α :=
  (ebh_fdr_le_null_prop_mul_alpha P hM hα H₀ E hnonneg heval).trans
    (null_prop_mul_alpha_le_alpha hM hα H₀)

noncomputable def boostedEbh {M : ℕ} (α : ℝ) (b e : Fin M → ℝ) : Finset (Fin M) :=
  ebhRejectSet M α (fun i => b i * e i)

theorem boostedEbh_fdr_le_null_prop_mul_alpha {M : ℕ} {Ω : Type*} [Fintype Ω]
    (P : Law Ω) {α : ℝ} (hM : 0 < M) (hα : 0 < α)
    (H₀ : Finset (Fin M)) (b : Fin M → ℝ) (E : Fin M → Ω → ℝ)
    (hb : ∀ i ∈ H₀, 0 ≤ b i)
    (hnonneg : ∀ i ∈ H₀, ∀ ω, 0 ≤ E i ω)
    (hboost : ∀ i ∈ H₀, rejection P (fun ω => b i * E i ω) ≤ 1) :
    rejection P (fun ω => fdp H₀ (boostedEbh α b (fun i => E i ω))) ≤
      ((H₀.card : ℝ) / (M : ℝ)) * α :=
  ebh_fdr_le_null_prop_mul_alpha P hM hα H₀ (fun i ω => b i * E i ω)
    (fun i hi ω => mul_nonneg (hb i hi) (hnonneg i hi ω)) hboost

theorem boostedEbh_fdr_le_alpha {M : ℕ} {Ω : Type*} [Fintype Ω]
    (P : Law Ω) {α : ℝ} (hM : 0 < M) (hα : 0 < α)
    (H₀ : Finset (Fin M)) (b : Fin M → ℝ) (E : Fin M → Ω → ℝ)
    (hb : ∀ i ∈ H₀, 0 ≤ b i)
    (hnonneg : ∀ i ∈ H₀, ∀ ω, 0 ≤ E i ω)
    (hboost : ∀ i ∈ H₀, rejection P (fun ω => b i * E i ω) ≤ 1) :
    rejection P (fun ω => fdp H₀ (boostedEbh α b (fun i => E i ω))) ≤ α :=
  (boostedEbh_fdr_le_null_prop_mul_alpha P hM hα H₀ b E hb hnonneg hboost).trans
    (null_prop_mul_alpha_le_alpha hM hα H₀)

theorem ebhRejectSet_subset_boostedEbh {M : ℕ} {α : ℝ} (hα : 0 < α)
    {b e : Fin M → ℝ} (hb : ∀ i, 1 ≤ b i) (he : ∀ i, 0 ≤ e i) :
    ebhCount M α e ≤ ebhCount M α (fun i => b i * e i) ∧
    ebhRejectSet M α e ⊆ boostedEbh α b e := by
  refine ebh_monotone_in_e hα fun i => ?_
  calc
    e i = 1 * e i := (one_mul (e i)).symm
    _ ≤ b i * e i := mul_le_mul_of_nonneg_right (hb i) (he i)

theorem ebh_fdr_tv_robust {M : ℕ} {Ω : Type*} [Fintype Ω]
    (P Q : Law Ω) {α δ : ℝ} (hM : 0 < M) (hα : 0 < α)
    (H₀ : Finset (Fin M)) (E : Fin M → Ω → ℝ)
    (hnonneg : ∀ i ∈ H₀, ∀ ω, 0 ≤ E i ω)
    (heval : ∀ i ∈ H₀, rejection Q (E i) ≤ 1)
    (hTV : totalVariation P Q ≤ δ) :
    rejection P (fun ω => fdp H₀ (ebhRejectSet M α (fun i => E i ω))) ≤
      ((H₀.card : ℝ) / (M : ℝ)) * α + δ ∧
    rejection P (fun ω => fdp H₀ (ebhRejectSet M α (fun i => E i ω))) ≤ α + δ := by
  have hQ := ebh_fdr_le_null_prop_mul_alpha Q hM hα H₀ E hnonneg heval
  have hP := size_transfer P Q (fun ω => fdp H₀ (ebhRejectSet M α (fun i => E i ω)))
    (fun ω => fdp_mem_unit H₀ _) hQ hTV
  exact ⟨hP, by linarith [null_prop_mul_alpha_le_alpha hM hα H₀]⟩

end RealEbh

section ComputableRationalEbh

def ebhCountLeRat (α : ℚ) (es : List ℚ) (k : ℕ) : ℕ :=
  (es.filter fun v => decide ((es.length : ℚ) ≤ α * (k : ℚ) * v)).length

def ebhCountRatAux (α : ℚ) (es : List ℚ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    if k + 1 ≤ ebhCountLeRat α es (k + 1) then k + 1
    else ebhCountRatAux α es k

def ebhCountRat (α : ℚ) (es : List ℚ) : ℕ :=
  ebhCountRatAux α es es.length

def ebhRejectRat (α : ℚ) (es : List ℚ) : List Bool :=
  let k := ebhCountRat α es
  if k = 0 then es.map fun _ => false
  else es.map fun v => decide ((es.length : ℚ) ≤ α * (k : ℚ) * v)

def ebhRejectIntervalsRat (α : ℚ) (Bs : List RatInterval) : List Bool :=
  ebhRejectRat α (Bs.map (·.lo))

theorem ebhCountRatAux_le (α : ℚ) (es : List ℚ) :
    ∀ n : ℕ, ebhCountRatAux α es n ≤ n
  | 0 => le_rfl
  | k + 1 => by
    unfold ebhCountRatAux
    split_ifs
    · exact le_rfl
    · exact (ebhCountRatAux_le α es k).trans (Nat.le_succ k)

theorem ebhCountRatAux_spec (α : ℚ) (es : List ℚ) :
    ∀ n : ℕ, ebhCountRatAux α es n = 0 ∨
      ebhCountRatAux α es n ≤ ebhCountLeRat α es (ebhCountRatAux α es n)
  | 0 => Or.inl rfl
  | k + 1 => by
    unfold ebhCountRatAux
    split_ifs with h
    · exact Or.inr h
    · exact ebhCountRatAux_spec α es k

theorem le_ebhCountRatAux (α : ℚ) (es : List ℚ) :
    ∀ {n k : ℕ}, k ≤ n → (k = 0 ∨ k ≤ ebhCountLeRat α es k) →
      k ≤ ebhCountRatAux α es n
  | 0, k, hkn, _ => by
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hkn
    simp [hk0, ebhCountRatAux]
  | m + 1, k, hkn, hk => by
    unfold ebhCountRatAux
    split_ifs with h
    · exact hkn
    · have hne : k ≠ m + 1 := by
        intro heq
        subst heq
        exact h (hk.resolve_left (Nat.succ_ne_zero m))
      exact le_ebhCountRatAux α es (Nat.le_of_lt_succ (lt_of_le_of_ne hkn hne)) hk

theorem ebhRejectRat_length (α : ℚ) (es : List ℚ) :
    (ebhRejectRat α es).length = es.length := by
  unfold ebhRejectRat
  dsimp only
  split_ifs <;> simp

theorem ebhRejectIntervalsRat_length (α : ℚ) (Bs : List RatInterval) :
    (ebhRejectIntervalsRat α Bs).length = Bs.length := by
  simp [ebhRejectIntervalsRat, ebhRejectRat_length]

private lemma list_ofFn_filter_length_eq_card {α : Type*} :
    ∀ {M : ℕ} (f : Fin M → α) (p : α → Bool),
      ((List.ofFn f).filter p).length = (Finset.univ.filter fun i : Fin M => p (f i) = true).card
  | 0, _, _ => by simp
  | M + 1, f, p => by
    rw [List.ofFn_succ, List.filter_cons, Finset.card_filter, Fin.sum_univ_succ,
      ← Finset.card_filter, ← list_ofFn_filter_length_eq_card (fun i => f i.succ) p]
    cases p (f 0) <;> simp [Nat.add_comm]

private lemma rat_ebh_pred_iff {M k : ℕ} {α : ℚ} (hα : 0 < α) (hk : 0 < k) (q : ℚ) :
    ((M : ℚ) ≤ α * (k : ℚ) * q) ↔ ebhThreshold M (α : ℝ) k ≤ (q : ℝ) := by
  have hαr : (0 : ℝ) < (α : ℝ) := Rat.cast_pos.mpr hα
  have hkr : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hden : (0 : ℝ) < (α : ℝ) * (k : ℝ) := mul_pos hαr hkr
  unfold ebhThreshold
  rw [div_le_iff₀ hden]
  have hcast : ((M : ℚ) ≤ α * (k : ℚ) * q) ↔ (M : ℝ) ≤ (α : ℝ) * (k : ℝ) * (q : ℝ) := by
    simpa [Rat.cast_mul, Rat.cast_natCast] using
      (Rat.cast_le (K := ℝ) (p := (M : ℚ)) (q := α * (k : ℚ) * q)).symm
  rw [hcast]
  constructor <;> intro h <;> linarith

theorem ebhCountLeRat_ofFn_eq {M k : ℕ} {α : ℚ} (hα : 0 < α) (hk : 0 < k)
    (q : Fin M → ℚ) :
    ebhCountLeRat α (List.ofFn q) k = ebhCountLe M (α : ℝ) (fun i => (q i : ℝ)) k := by
  unfold ebhCountLeRat ebhCountLe
  rw [list_ofFn_filter_length_eq_card, List.length_ofFn]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
  exact rat_ebh_pred_iff hα hk (q i)

theorem ebhCountRat_ofFn_eq {M : ℕ} {α : ℚ} (hα : 0 < α) (q : Fin M → ℚ) :
    ebhCountRat α (List.ofFn q) = ebhCount M (α : ℝ) (fun i => (q i : ℝ)) := by
  apply le_antisymm
  · have hleM : ebhCountRat α (List.ofFn q) ≤ M := by
      simpa [ebhCountRat, List.length_ofFn] using ebhCountRatAux_le α (List.ofFn q) M
    have hspec := ebhCountRatAux_spec α (List.ofFn q) (List.ofFn q).length
    change ebhCountRat α (List.ofFn q) = 0 ∨
      ebhCountRat α (List.ofFn q) ≤
        ebhCountLeRat α (List.ofFn q) (ebhCountRat α (List.ofFn q)) at hspec
    rcases hspec with h0 | hpos
    · simp [h0]
    · by_cases hk0 : ebhCountRat α (List.ofFn q) = 0
      · simp [hk0]
      · refine le_ebhCount_of_admissible hleM (Or.inr ?_)
        rwa [← ebhCountLeRat_ofFn_eq hα (Nat.pos_of_ne_zero hk0) q]
  · have hleM : ebhCount M (α : ℝ) (fun i => (q i : ℝ)) ≤ (List.ofFn q).length := by
      simpa [List.length_ofFn] using ebhCount_le_card M (α : ℝ) (fun i => (q i : ℝ))
    rcases ebhCount_spec M (α : ℝ) (fun i => (q i : ℝ)) with h0 | hle
    · simp [h0]
    · by_cases hk0 : ebhCount M (α : ℝ) (fun i => (q i : ℝ)) = 0
      · simp [hk0]
      · refine le_ebhCountRatAux α (List.ofFn q) hleM (Or.inr ?_)
        rwa [ebhCountLeRat_ofFn_eq hα (Nat.pos_of_ne_zero hk0) q]

theorem ebhRejectRat_ofFn_getElem_iff {M : ℕ} {α : ℚ} (hα : 0 < α) (q : Fin M → ℚ)
    (i : Fin M) :
    (ebhRejectRat α (List.ofFn q))[i.val]'(by
      rw [ebhRejectRat_length, List.length_ofFn]; exact i.isLt) = true ↔
      i ∈ ebhRejectSet M (α : ℝ) (fun j => (q j : ℝ)) := by
  have hk_eq : ebhCountRat α (List.ofFn q) = ebhCount M (α : ℝ) (fun j => (q j : ℝ)) :=
    ebhCountRat_ofFn_eq hα q
  by_cases h0 : ebhCountRat α (List.ofFn q) = 0
  · have h0' : ebhCount M (α : ℝ) (fun j => (q j : ℝ)) = 0 := hk_eq ▸ h0
    simp [ebhRejectRat, ebhRejectSet, h0, h0']
  · have hkpos : 0 < ebhCountRat α (List.ofFn q) := Nat.pos_of_ne_zero h0
    simp only [ebhRejectRat, ebhRejectSet, h0, ↓reduceIte, List.getElem_map,
      List.getElem_ofFn, List.length_ofFn, decide_eq_true_eq, Finset.mem_filter,
      Finset.mem_univ, true_and, ← hk_eq]
    exact rat_ebh_pred_iff hα hkpos (q i)

def ebhRejectIntervalsFinset {M : ℕ} (α : ℚ) (B : Fin M → RatInterval) : Finset (Fin M) :=
  Finset.univ.filter fun i : Fin M =>
    (ebhRejectIntervalsRat α (List.ofFn B))[i.val]'(by
      rw [ebhRejectIntervalsRat_length, List.length_ofFn]; exact i.isLt) = true

theorem ebhRejectIntervalsFinset_eq_lo {M : ℕ} {α : ℚ} (hα : 0 < α)
    (B : Fin M → RatInterval) :
    ebhRejectIntervalsFinset α B = ebhRejectSet M (α : ℝ) (fun j => ((B j).lo : ℝ)) := by
  ext i
  simp only [ebhRejectIntervalsFinset, ebhRejectIntervalsRat, List.map_ofFn,
    Finset.mem_filter, Finset.mem_univ, true_and]
  exact ebhRejectRat_ofFn_getElem_iff hα (fun j => (B j).lo) i

theorem ebhRejectRat_sound {M : ℕ} {α : ℚ} (hα : 0 < α)
    (B : Fin M → RatInterval) (e : Fin M → ℝ)
    (hB : ∀ i, (B i).containsReal (e i)) (i : Fin M)
    (hrej : (ebhRejectIntervalsRat α (List.ofFn B))[i.val]'(by
      rw [ebhRejectIntervalsRat_length, List.length_ofFn]; exact i.isLt) = true) :
    i ∈ ebhRejectSet M (α : ℝ) e := by
  have hi_lo : i ∈ ebhRejectIntervalsFinset α B := by
    simp only [ebhRejectIntervalsFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hrej
  rw [ebhRejectIntervalsFinset_eq_lo hα B] at hi_lo
  exact (ebh_monotone_in_e (Rat.cast_pos.mpr hα) fun j => (hB j).1).2 hi_lo

theorem ebhRejectIntervalsRat_fdr_le_alpha {M : ℕ} {Ω : Type*} [Fintype Ω]
    (P : Law Ω) {α : ℚ} (hM : 0 < M) (hα : 0 < α)
    (H₀ : Finset (Fin M)) (B : Fin M → Ω → RatInterval) (E : Fin M → Ω → ℝ)
    (hB : ∀ i ω, (B i ω).containsReal (E i ω))
    (hnonneg : ∀ i ∈ H₀, ∀ ω, 0 ≤ E i ω)
    (heval : ∀ i ∈ H₀, rejection P (E i) ≤ 1) :
    rejection P (fun ω => fdp H₀ (ebhRejectIntervalsFinset α (fun i => B i ω))) ≤
      ((H₀.card : ℝ) / (M : ℝ)) * (α : ℝ) ∧
    rejection P (fun ω => fdp H₀ (ebhRejectIntervalsFinset α (fun i => B i ω))) ≤ (α : ℝ) := by
  have hαr : (0 : ℝ) < (α : ℝ) := Rat.cast_pos.mpr hα
  have hfdp_bound :
      rejection P (fun ω => fdp H₀ (ebhRejectIntervalsFinset α (fun i => B i ω))) ≤
        ((H₀.card : ℝ) / (M : ℝ)) * (α : ℝ) := by
    have hfun : (fun ω => fdp H₀ (ebhRejectIntervalsFinset α (fun i => B i ω))) =
        fun ω => fdp H₀ (ebhRejectSet M (α : ℝ) (fun i => ((B i ω).lo : ℝ))) := by
      funext ω
      rw [ebhRejectIntervalsFinset_eq_lo hα]
    rw [hfun]
    calc
      rejection P (fun ω => fdp H₀ (ebhRejectSet M (α : ℝ) (fun i => ((B i ω).lo : ℝ))))
        ≤ rejection P (fun ω => ((α : ℝ) / (M : ℝ)) * ∑ i ∈ H₀, E i ω) :=
          rejection_mono P fun ω =>
            fdp_le_ebh_sum_of_le hM hαr H₀ (fun i _ => (hB i ω).1) (fun i hi => hnonneg i hi ω)
      _ = ((α : ℝ) / (M : ℝ)) * ∑ i ∈ H₀, rejection P (E i) := by
          rw [rejection_const_mul, rejection_sum]
      _ ≤ ((α : ℝ) / (M : ℝ)) * ∑ _i ∈ H₀, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => heval i hi)
            (div_nonneg hαr.le (Nat.cast_nonneg M))
      _ = ((H₀.card : ℝ) / (M : ℝ)) * (α : ℝ) := by
          simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
          ring
  exact ⟨hfdp_bound, hfdp_bound.trans (null_prop_mul_alpha_le_alpha hM hαr H₀)⟩

def witnessEbhIntervals : List RatInterval :=
  [ ⟨30, 32, by norm_num⟩,
    ⟨28, 30, by norm_num⟩,
    ⟨26, 28, by norm_num⟩,
    ⟨25, 27, by norm_num⟩,
    ⟨10, 12, by norm_num⟩,
    ⟨5, 6, by norm_num⟩,
    ⟨2, 3, by norm_num⟩,
    ⟨1, 2, by norm_num⟩,
    ⟨1 / 2, 1, by norm_num⟩,
    ⟨1 / 4, 1 / 2, by norm_num⟩ ]

theorem witness_ebh_rejects_four_of_ten :
    ebhCountRat (1 / 10) (witnessEbhIntervals.map (·.lo)) = 4 ∧
    (ebhRejectIntervalsRat (1 / 10) witnessEbhIntervals).count true = 4 := by
  decide +kernel

end ComputableRationalEbh

end Rhone.Statistics.EValues.EBenjaminiHochberg
