/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Data.Fintype.Perm
public import Rhone.Statistics.Gwas.LdScoreRegression

/-! # GWAS trend test, meta-analysis, Wakefield ABF, and single-effect fine-mapping -/

@[expose] public section

open Finset MeasureTheory
open Rhone.Statistics.Gwas.LdScore
open Rhone.Statistics.DependenceBudget Rhone.Statistics.DependentPairedTest
open Rhone.Statistics.EValues
open scoped BigOperators

namespace Rhone.Statistics.Gwas.FineMapping

section GwasTrendAndInflation

noncomputable def caTrendScore {n : ℕ} (g y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, g i * (y i - (∑ j : Fin n, y j) / (n : ℝ))

private lemma sum_centered_eq_zero {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ) :
    ∑ i : Fin n, (y i - (∑ j : Fin n, y j) / (n : ℝ)) = 0 := by
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hnr]
  ring

theorem caTrendScore_centered_invariant {n : ℕ} (hn : 0 < n) (g y : Fin n → ℝ) (c : ℝ) :
    caTrendScore (fun i => g i + c) y = caTrendScore g y := by
  unfold caTrendScore
  have hexp :
      ∑ i : Fin n, (g i + c) * (y i - (∑ j : Fin n, y j) / (n : ℝ)) =
      (∑ i : Fin n, g i * (y i - (∑ j : Fin n, y j) / (n : ℝ))) +
        c * ∑ i : Fin n, (y i - (∑ j : Fin n, y j) / (n : ℝ)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hexp, sum_centered_eq_zero hn y, mul_zero, add_zero]

theorem caTrendScore_perm_sum_zero {n : ℕ} (g y : Fin n → ℝ) :
    ∑ σ : Equiv.Perm (Fin n), caTrendScore g (y ∘ σ) = 0 := by
  by_cases hn : n = 0
  · subst hn
    simp [caTrendScore]
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    let yc : Fin n → ℝ := fun k => y k - (∑ j : Fin n, y j) / (n : ℝ)
    have hyc_sum : ∑ k : Fin n, yc k = 0 := sum_centered_eq_zero hn_pos y
    have hrewrite :
        ∑ σ : Equiv.Perm (Fin n), caTrendScore g (y ∘ σ) =
        ∑ i : Fin n, g i * ∑ σ : Equiv.Perm (Fin n), yc (σ i) := by
      have hterm : ∀ σ : Equiv.Perm (Fin n),
          caTrendScore g (y ∘ σ) = ∑ i : Fin n, g i * yc (σ i) := by
        intro σ
        unfold caTrendScore
        have hcomp : ∑ j : Fin n, (y ∘ σ) j = ∑ j : Fin n, y j := Equiv.sum_comp σ y
        rw [hcomp]
        rfl
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.mul_sum]
    have hperm_const : ∀ i j : Fin n,
        ∑ σ : Equiv.Perm (Fin n), yc (σ i) = ∑ σ : Equiv.Perm (Fin n), yc (σ j) := by
      intro i j
      let e : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) := Equiv.mulRight (Equiv.swap i j)
      have hcomp := Equiv.sum_comp e (fun σ : Equiv.Perm (Fin n) => yc (σ i))
      rw [← hcomp]
      refine Finset.sum_congr rfl fun σ _ => ?_
      change yc ((σ * Equiv.swap i j) i) = yc (σ j)
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    have hperm_zero : ∀ i : Fin n, ∑ σ : Equiv.Perm (Fin n), yc (σ i) = 0 := by
      intro i
      have hmul : (n : ℝ) * ∑ σ : Equiv.Perm (Fin n), yc (σ i) = 0 := by
        calc
          (n : ℝ) * ∑ σ : Equiv.Perm (Fin n), yc (σ i)
            = ∑ j : Fin n, ∑ σ : Equiv.Perm (Fin n), yc (σ i) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ = ∑ j : Fin n, ∑ σ : Equiv.Perm (Fin n), yc (σ j) :=
                Finset.sum_congr rfl fun j _ => hperm_const i j
          _ = ∑ σ : Equiv.Perm (Fin n), ∑ j : Fin n, yc (σ j) := Finset.sum_comm
          _ = ∑ σ : Equiv.Perm (Fin n), ∑ j : Fin n, yc j :=
                Finset.sum_congr rfl fun σ _ => Equiv.sum_comp σ yc
          _ = 0 := by simp [hyc_sum]
      exact (mul_eq_zero.mp hmul).resolve_left hnr
    rw [hrewrite]
    exact Finset.sum_eq_zero fun i _ => by rw [hperm_zero i, mul_zero]

theorem caTrendScore_perm_mean_zero {n : ℕ} (g y : Fin n → ℝ) :
    (∑ σ : Equiv.Perm (Fin n), caTrendScore g (y ∘ σ)) /
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) = 0 := by
  rw [caTrendScore_perm_sum_zero, zero_div]

theorem lambdaGC_nonidentifiable {M : ℕ} {N lam : ℝ} (hN : 0 < N) (hM : 0 < M)
    (r : Fin M → Fin M → ℝ) (j : Fin M) (hℓ : 0 < ldScore r j) (hlam : 1 < lam) :
    (∃ h2 : ℝ, 0 < h2 ∧ ldscExpect N h2 0 r j = lam) ∧
    (∃ a : ℝ, 0 < a ∧ ldscExpect N 0 a r j = lam) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  refine ⟨⟨(lam - 1) * (M : ℝ) / (N * ldScore r j), ?_, ?_⟩, ⟨(lam - 1) / N, ?_, ?_⟩⟩
  · exact div_pos (mul_pos (sub_pos.mpr hlam) hMpos) (mul_pos hN hℓ)
  · unfold ldscExpect
    field_simp [hN.ne', hMpos.ne', hℓ.ne']
    ring
  · exact div_pos (sub_pos.mpr hlam) hN
  · unfold ldscExpect
    field_simp [hN.ne']
    ring

theorem lambdaGC_nonidentifiable_scalar {N M ℓ lam : ℝ}
    (hN : 0 < N) (hM : 0 < M) (hℓ : 0 < ℓ) (hlam : 1 < lam) :
    (∃ h2 : ℝ, 0 < h2 ∧ 1 + N * 0 + (N * h2 / M) * ℓ = lam) ∧
    (∃ a : ℝ, 0 < a ∧ 1 + N * a + (N * 0 / M) * ℓ = lam) := by
  refine ⟨⟨(lam - 1) * M / (N * ℓ), ?_, ?_⟩, ⟨(lam - 1) / N, ?_, ?_⟩⟩
  · exact div_pos (mul_pos (sub_pos.mpr hlam) hM) (mul_pos hN hℓ)
  · field_simp [hN.ne', hM.ne', hℓ.ne']
    ring
  · exact div_pos (sub_pos.mpr hlam) hN
  · field_simp [hN.ne']
    ring

end GwasTrendAndInflation

section MetaAnalysis

noncomputable def metaIVW {K : ℕ} (v β : Fin K → ℝ) : ℝ :=
  (∑ k : Fin K, (v k)⁻¹ * β k) / (∑ k : Fin K, (v k)⁻¹)

noncomputable def metaIVWWeight {K : ℕ} (v : Fin K → ℝ) (k : Fin K) : ℝ :=
  (v k)⁻¹ / (∑ j : Fin K, (v j)⁻¹)

def metaLinearVar {K : ℕ} (w v : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, (w k) ^ 2 * v k

private lemma sum_inv_pos {K : ℕ} (hK : 0 < K) {v : Fin K → ℝ} (hv : ∀ k, 0 < v k) :
    0 < ∑ k : Fin K, (v k)⁻¹ := by
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  exact Finset.sum_pos (fun k _ => inv_pos.mpr (hv k)) Finset.univ_nonempty

theorem metaIVW_eq_weighted_sum {K : ℕ} (v β : Fin K → ℝ) :
    metaIVW v β = ∑ k : Fin K, metaIVWWeight v k * β k := by
  unfold metaIVW metaIVWWeight
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem sum_metaIVWWeight_eq_one {K : ℕ} (hK : 0 < K) {v : Fin K → ℝ} (hv : ∀ k, 0 < v k) :
    ∑ k : Fin K, metaIVWWeight v k = 1 := by
  have hW : ∑ j : Fin K, (v j)⁻¹ ≠ 0 := (sum_inv_pos hK hv).ne'
  unfold metaIVWWeight
  rw [← Finset.sum_div, div_self hW]

theorem metaLinearVar_sub_ivw_eq {K : ℕ} (hK : 0 < K) {v w : Fin K → ℝ}
    (hv : ∀ k, 0 < v k) (hw : ∑ k : Fin K, w k = 1) :
    metaLinearVar w v - (∑ k : Fin K, (v k)⁻¹)⁻¹ =
      ∑ k : Fin K, v k * (w k - metaIVWWeight v k) ^ 2 := by
  set W : ℝ := ∑ j : Fin K, (v j)⁻¹
  have hW : W ≠ 0 := (sum_inv_pos hK hv).ne'
  have hterm : ∀ k : Fin K,
      v k * (w k - metaIVWWeight v k) ^ 2 =
        (w k) ^ 2 * v k - (2 / W) * w k + (1 / W ^ 2) * (v k)⁻¹ := by
    intro k
    have hvk : v k ≠ 0 := (hv k).ne'
    unfold metaIVWWeight
    change v k * (w k - (v k)⁻¹ / W) ^ 2 =
      (w k) ^ 2 * v k - (2 / W) * w k + (1 / W ^ 2) * (v k)⁻¹
    field_simp [hvk, hW]
    ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw]
  change metaLinearVar w v - W⁻¹ = metaLinearVar w v - 2 / W * 1 + 1 / W ^ 2 * W
  field_simp [hW]
  ring

theorem metaLinearVar_ivw {K : ℕ} (hK : 0 < K) {v : Fin K → ℝ} (hv : ∀ k, 0 < v k) :
    metaLinearVar (metaIVWWeight v) v = (∑ k : Fin K, (v k)⁻¹)⁻¹ := by
  have hsub := metaLinearVar_sub_ivw_eq hK hv (sum_metaIVWWeight_eq_one hK hv)
  simp only [sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, Finset.sum_const_zero] at hsub
  linarith

theorem metaIVW_min_variance {K : ℕ} (hK : 0 < K) {v w : Fin K → ℝ}
    (hv : ∀ k, 0 < v k) (hw : ∑ k : Fin K, w k = 1) :
    (∑ k : Fin K, (v k)⁻¹)⁻¹ ≤ metaLinearVar w v ∧
    metaLinearVar (metaIVWWeight v) v = (∑ k : Fin K, (v k)⁻¹)⁻¹ := by
  refine ⟨?_, metaLinearVar_ivw hK hv⟩
  have hsub := metaLinearVar_sub_ivw_eq hK hv hw
  have hnonneg : 0 ≤ ∑ k : Fin K, v k * (w k - metaIVWWeight v k) ^ 2 :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hv k).le (sq_nonneg _)
  linarith

theorem metaIVW_min_variance_eq_iff {K : ℕ} (hK : 0 < K) {v w : Fin K → ℝ}
    (hv : ∀ k, 0 < v k) (hw : ∑ k : Fin K, w k = 1) :
    metaLinearVar w v = (∑ k : Fin K, (v k)⁻¹)⁻¹ ↔ w = metaIVWWeight v := by
  constructor
  · intro heq
    have hsub := metaLinearVar_sub_ivw_eq hK hv hw
    rw [heq, sub_self] at hsub
    have hzero :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
        mul_nonneg (hv k).le (sq_nonneg (w k - metaIVWWeight v k))).mp hsub.symm
    funext k
    have hk := hzero k (Finset.mem_univ k)
    have hsq : (w k - metaIVWWeight v k) ^ 2 = 0 := (mul_eq_zero.mp hk).resolve_left (hv k).ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · intro heq
    rw [heq]
    exact metaLinearVar_ivw hK hv

noncomputable def metaQ {K : ℕ} (v β : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, (v k)⁻¹ * (β k - metaIVW v β) ^ 2

noncomputable def metaI2 (Q : ℝ) (K : ℕ) : ℝ :=
  if Q ≤ 0 then 0 else max 0 ((Q - ((K : ℝ) - 1)) / Q)

noncomputable def metaDLC {K : ℕ} (v : Fin K → ℝ) : ℝ :=
  (∑ k : Fin K, (v k)⁻¹) - (∑ k : Fin K, ((v k)⁻¹) ^ 2) / (∑ k : Fin K, (v k)⁻¹)

noncomputable def tauSqDL {K : ℕ} (v β : Fin K → ℝ) : ℝ :=
  max 0 ((metaQ v β - ((K : ℝ) - 1)) / metaDLC v)

theorem metaQ_nonneg {K : ℕ} {v : Fin K → ℝ} (hv : ∀ k, 0 < v k) (β : Fin K → ℝ) :
    0 ≤ metaQ v β := by
  unfold metaQ
  exact Finset.sum_nonneg fun k _ => mul_nonneg (inv_pos.mpr (hv k)).le (sq_nonneg _)

theorem metaQ_eq_zero_iff {K : ℕ} (hK : 0 < K) {v : Fin K → ℝ} (hv : ∀ k, 0 < v k)
    (β : Fin K → ℝ) :
    metaQ v β = 0 ↔ ∀ k₁ k₂ : Fin K, β k₁ = β k₂ := by
  constructor
  · intro hQ
    have hzero :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
        mul_nonneg (inv_pos.mpr (hv k)).le (sq_nonneg (β k - metaIVW v β))).mp hQ
    have hall : ∀ k : Fin K, β k = metaIVW v β := by
      intro k
      have hk := hzero k (Finset.mem_univ k)
      have hsq : (β k - metaIVW v β) ^ 2 = 0 :=
        (mul_eq_zero.mp hk).resolve_left (inv_pos.mpr (hv k)).ne'
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    intro k₁ k₂
    rw [hall k₁, hall k₂]
  · intro hall
    let k₀ : Fin K := ⟨0, hK⟩
    have hW : ∑ k : Fin K, (v k)⁻¹ ≠ 0 := (sum_inv_pos hK hv).ne'
    have hivw : metaIVW v β = β k₀ := by
      unfold metaIVW
      have hnum : ∑ k : Fin K, (v k)⁻¹ * β k = (∑ k : Fin K, (v k)⁻¹) * β k₀ := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => by rw [hall k k₀]
      rw [hnum, mul_div_cancel_left₀ _ hW]
    unfold metaQ
    exact Finset.sum_eq_zero fun k _ => by rw [hivw, hall k k₀, sub_self, zero_pow (by decide),
      mul_zero]

theorem metaI2_mem_unit (Q : ℝ) {K : ℕ} (hK : 1 ≤ K) :
    0 ≤ metaI2 Q K ∧ metaI2 Q K ≤ 1 := by
  unfold metaI2
  split_ifs with hQ
  · exact ⟨le_rfl, zero_le_one⟩
  · have hQpos : 0 < Q := lt_of_not_ge hQ
    refine ⟨le_max_left 0 _, max_le zero_le_one ?_⟩
    rw [div_le_one hQpos]
    have hKr : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK
    linarith

theorem metaDLC_pos {K : ℕ} (hK : 2 ≤ K) {v : Fin K → ℝ} (hv : ∀ k, 0 < v k) :
    0 < metaDLC v := by
  have hKpos : 0 < K := lt_of_lt_of_le (by decide : 0 < 2) hK
  set W : ℝ := ∑ k : Fin K, (v k)⁻¹
  have hW : 0 < W := sum_inv_pos hKpos hv
  unfold metaDLC
  change 0 < W - (∑ k : Fin K, ((v k)⁻¹) ^ 2) / W
  rw [sub_pos, div_lt_iff₀ hW]
  let k₀ : Fin K := ⟨0, hKpos⟩
  let k₁ : Fin K := ⟨1, lt_of_lt_of_le (by decide : 1 < 2) hK⟩
  have hne : k₀ ≠ k₁ := by
    intro heq
    have hval := congrArg Fin.val heq
    norm_num [k₀, k₁] at hval
  have hterm : ∀ k : Fin K, ((v k)⁻¹) ^ 2 ≤ (v k)⁻¹ * W := by
    intro k
    have hle : (v k)⁻¹ ≤ W :=
      Finset.single_le_sum (fun j _ => (inv_pos.mpr (hv j)).le) (Finset.mem_univ k)
    rw [sq]
    exact mul_le_mul_of_nonneg_left hle (inv_pos.mpr (hv k)).le
  have hstrict : ((v k₀)⁻¹) ^ 2 < (v k₀)⁻¹ * W := by
    have hpair : (v k₀)⁻¹ + (v k₁)⁻¹ ≤ W := by
      have hsub : ({k₀, k₁} : Finset (Fin K)) ⊆ Finset.univ := Finset.subset_univ _
      have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun j _ _ => (inv_pos.mpr (hv j)).le)
      rwa [Finset.sum_pair hne] at hsum
    have hlt : (v k₀)⁻¹ < W := by linarith [inv_pos.mpr (hv k₁)]
    rw [sq]
    exact mul_lt_mul_of_pos_left hlt (inv_pos.mpr (hv k₀))
  calc
    ∑ k : Fin K, ((v k)⁻¹) ^ 2
      < ∑ k : Fin K, (v k)⁻¹ * W :=
        Finset.sum_lt_sum (fun k _ => hterm k) ⟨k₀, Finset.mem_univ k₀, hstrict⟩
    _ = W * W := by rw [← Finset.sum_mul]

theorem tauSqDL_nonneg {K : ℕ} (v β : Fin K → ℝ) :
    0 ≤ tauSqDL v β :=
  le_max_left 0 _

end MetaAnalysis

section WakefieldAndSusie

noncomputable def wakefieldABF (z V W : ℝ) : ℝ :=
  Real.sqrt (V / (V + W)) * Real.exp (z ^ 2 * W / (2 * (V + W)))

theorem wakefieldABF_pos (z : ℝ) {V W : ℝ} (hV : 0 < V) (hW : 0 ≤ W) :
    0 < wakefieldABF z V W := by
  unfold wakefieldABF
  have hVW : 0 < V + W := by linarith
  exact mul_pos (Real.sqrt_pos.mpr (div_pos hV hVW)) (Real.exp_pos _)

theorem wakefieldABF_at_zero_lt_one {V W : ℝ} (hV : 0 < V) (hW : 0 < W) :
    wakefieldABF 0 V W < 1 := by
  unfold wakefieldABF
  have hVW : 0 < V + W := by linarith
  have hfrac : V / (V + W) < 1 := (div_lt_one hVW).mpr (by linarith)
  simp only [zero_pow (by decide : 2 ≠ 0), zero_mul, zero_div, Real.exp_zero, mul_one]
  calc
    Real.sqrt (V / (V + W)) < Real.sqrt 1 := Real.sqrt_lt_sqrt (div_nonneg hV.le hVW.le) hfrac
    _ = 1 := Real.sqrt_one

theorem wakefieldABF_strictMono_abs_z {z₁ z₂ V W : ℝ} (hV : 0 < V) (hW : 0 < W)
    (habs : |z₁| < |z₂|) :
    wakefieldABF z₁ V W < wakefieldABF z₂ V W := by
  unfold wakefieldABF
  have hVW : 0 < V + W := by linarith
  have hsq : z₁ ^ 2 < z₂ ^ 2 := sq_lt_sq.mpr habs
  have hcoef : 0 < W / (2 * (V + W)) := div_pos hW (by linarith)
  have hexp : z₁ ^ 2 * W / (2 * (V + W)) < z₂ ^ 2 * W / (2 * (V + W)) := by
    have hmul := mul_lt_mul_of_pos_right hsq hcoef
    simpa [mul_div_assoc] using hmul
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hexp) (Real.sqrt_pos.mpr (div_pos hV hVW))

noncomputable def susiePIP {P : ℕ} (π BF : Fin P → ℝ) (j : Fin P) : ℝ :=
  π j * BF j / ∑ k : Fin P, π k * BF k

theorem susiePIP_nonneg {P : ℕ} {π BF : Fin P → ℝ}
    (hπ : ∀ k, 0 ≤ π k) (hBF : ∀ k, 0 ≤ BF k) (j : Fin P) :
    0 ≤ susiePIP π BF j := by
  unfold susiePIP
  exact div_nonneg (mul_nonneg (hπ j) (hBF j))
    (Finset.sum_nonneg fun k _ => mul_nonneg (hπ k) (hBF k))

theorem susiePIP_le_one {P : ℕ} {π BF : Fin P → ℝ}
    (hπ : ∀ k, 0 ≤ π k) (hBF : ∀ k, 0 ≤ BF k) (hden : 0 < ∑ k : Fin P, π k * BF k) (j : Fin P) :
    susiePIP π BF j ≤ 1 := by
  unfold susiePIP
  exact (div_le_one hden).mpr
    (Finset.single_le_sum (fun k _ => mul_nonneg (hπ k) (hBF k)) (Finset.mem_univ j))

theorem sum_susiePIP_eq_one {P : ℕ} {π BF : Fin P → ℝ}
    (hden : 0 < ∑ k : Fin P, π k * BF k) :
    ∑ j : Fin P, susiePIP π BF j = 1 := by
  unfold susiePIP
  rw [← Finset.sum_div, div_self hden.ne']

noncomputable def susiePosteriorLaw {P : ℕ} (π BF : Fin P → ℝ)
    (hπ : ∀ k, 0 ≤ π k) (hBF : ∀ k, 0 ≤ BF k) (hden : 0 < ∑ k : Fin P, π k * BF k) :
    Law (Fin P) where
  mass j := susiePIP π BF j
  nonneg j := susiePIP_nonneg hπ hBF j
  total := sum_susiePIP_eq_one hden

def isCredibleSet {P : ℕ} (π BF : Fin P → ℝ) (ρ : ℝ) (S : Finset (Fin P)) : Prop :=
  ρ ≤ ∑ j ∈ S, susiePIP π BF j

theorem isCredibleSet_mono {P : ℕ} {π BF : Fin P → ℝ}
    (hπ : ∀ k, 0 ≤ π k) (hBF : ∀ k, 0 ≤ BF k)
    {ρ : ℝ} {S T : Finset (Fin P)} (hST : S ⊆ T) (hS : isCredibleSet π BF ρ S) :
    isCredibleSet π BF ρ T := by
  unfold isCredibleSet at hS ⊢
  exact le_trans hS
    (Finset.sum_le_sum_of_subset_of_nonneg hST fun j _ _ => susiePIP_nonneg hπ hBF j)

theorem credibleSet_posterior_ge_rho {P : ℕ} {π BF : Fin P → ℝ}
    (hπ : ∀ k, 0 ≤ π k) (hBF : ∀ k, 0 ≤ BF k) (hden : 0 < ∑ k : Fin P, π k * BF k)
    {ρ : ℝ} {S : Finset (Fin P)} (hS : isCredibleSet π BF ρ S) :
    ρ ≤ probability (susiePosteriorLaw π BF hπ hBF hden) (fun j => j ∈ S) := by
  unfold probability susiePosteriorLaw
  dsimp only
  have hsum :
      ∑ j ∈ S, susiePIP π BF j =
        ∑ j : Fin P, if j ∈ S then susiePIP π BF j else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext j
    simp
  refine le_trans hS (le_of_eq (hsum.trans ?_))
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ S <;> simp [hj]

theorem univ_isCredibleSet {P : ℕ} {π BF : Fin P → ℝ}
    (hden : 0 < ∑ k : Fin P, π k * BF k) {ρ : ℝ} (hρ : ρ ≤ 1) :
    isCredibleSet π BF ρ Finset.univ := by
  unfold isCredibleSet
  rw [sum_susiePIP_eq_one hden]
  exact hρ

theorem ld_tagging_mislocalization_equal_pip
    (π z V : Fin 2 → ℝ) (W : ℝ)
    (hπ0 : 0 < π 0) (hπeq : π 0 = π 1)
    (hz : z 0 = z 1) (hV0 : 0 < V 0) (hVeq : V 0 = V 1) (hW : 0 ≤ W) :
    let BF : Fin 2 → ℝ := fun j => wakefieldABF (z j) (V j) W
    susiePIP π BF 0 = 1 / 2 ∧ susiePIP π BF 1 = 1 / 2 ∧
    ∀ {ρ : ℝ} {S : Finset (Fin 2)}, 1 / 2 < ρ → isCredibleSet π BF ρ S →
      (0 : Fin 2) ∈ S ∧ (1 : Fin 2) ∈ S := by
  intro BF
  have hBFpos : 0 < BF 0 := wakefieldABF_pos (z 0) hV0 hW
  have hBFeq : BF 0 = BF 1 := by
    dsimp only [BF]
    rw [hz, hVeq]
  have hprod_pos : 0 < π 0 * BF 0 := mul_pos hπ0 hBFpos
  have hden : ∑ k : Fin 2, π k * BF k = 2 * (π 0 * BF 0) := by
    rw [Fin.sum_univ_two, ← hπeq, ← hBFeq]
    ring
  have hpip0 : susiePIP π BF 0 = 1 / 2 := by
    unfold susiePIP
    rw [hden]
    field_simp [hprod_pos.ne']
  have hpip1 : susiePIP π BF 1 = 1 / 2 := by
    unfold susiePIP
    rw [hden, ← hπeq, ← hBFeq]
    field_simp [hprod_pos.ne']
  have hnonneg : ∀ j : Fin 2, 0 ≤ susiePIP π BF j := by
    intro j
    fin_cases j
    · change 0 ≤ susiePIP π BF 0; rw [hpip0]; norm_num
    · change 0 ≤ susiePIP π BF 1; rw [hpip1]; norm_num
  refine ⟨hpip0, hpip1, ?_⟩
  intro ρ S hρ hS
  constructor
  · by_contra h0
    have hsub : S ⊆ ({1} : Finset (Fin 2)) := by
      intro j hj
      fin_cases j
      · exact absurd hj h0
      · simp
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hnonneg j)
    rw [Finset.sum_singleton, hpip1] at hle
    unfold isCredibleSet at hS
    linarith
  · by_contra h1
    have hsub : S ⊆ ({0} : Finset (Fin 2)) := by
      intro j hj
      fin_cases j
      · simp
      · exact absurd hj h1
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hnonneg j)
    rw [Finset.sum_singleton, hpip0] at hle
    unfold isCredibleSet at hS
    linarith

end WakefieldAndSusie

section BayesFactorEValueDuality

noncomputable def likelihoodRatio {Ω : Type*} [Fintype Ω] (P₁ Q : Law Ω) (ω : Ω) : ℝ :=
  P₁.mass ω / Q.mass ω

theorem bf_is_valid_evalue {Ω : Type*} [Fintype Ω] (P₁ Q : Law Ω)
    (hQ : ∀ ω, 0 < Q.mass ω) :
    (∀ ω, 0 ≤ likelihoodRatio P₁ Q ω) ∧
    rejection Q (likelihoodRatio P₁ Q) = 1 := by
  refine ⟨fun ω => div_nonneg (P₁.nonneg ω) (hQ ω).le, ?_⟩
  unfold rejection likelihoodRatio
  have hsum : ∑ ω : Ω, Q.mass ω * (P₁.mass ω / Q.mass ω) = ∑ ω : Ω, P₁.mass ω :=
    Finset.sum_congr rfl fun ω _ => mul_div_cancel₀ (P₁.mass ω) (hQ ω).ne'
  rw [hsum, P₁.total]

noncomputable def likelihoodRatioFiniteEValue {Ω : Type*} [Fintype Ω] (P₁ Q : Law Ω)
    (hQ : ∀ ω, 0 < Q.mass ω) : FiniteEValue Q where
  val := likelihoodRatio P₁ Q
  nonneg := (bf_is_valid_evalue P₁ Q hQ).1
  expect_le_one := (bf_is_valid_evalue P₁ Q hQ).2.le

theorem abf_mixture_evalue_valid {Ω : Type*} [Fintype Ω] {P : ℕ} (Q : Law Ω)
    (π : Fin P → ℝ) (BF : Fin P → Ω → ℝ)
    (hπ_nonneg : ∀ k, 0 ≤ π k) (hπ_sum : ∑ k : Fin P, π k = 1)
    (hBF_valid : ∀ k, rejection Q (BF k) ≤ 1) :
    rejection Q (fun ω => ∑ k : Fin P, π k * BF k ω) ≤ 1 := by
  have hlin :
      rejection Q (fun ω => ∑ k : Fin P, π k * BF k ω) =
        ∑ k : Fin P, π k * rejection Q (BF k) := by
    unfold rejection
    calc
      ∑ ω : Ω, Q.mass ω * ∑ k : Fin P, π k * BF k ω
        = ∑ ω : Ω, ∑ k : Fin P, π k * (Q.mass ω * BF k ω) := by
            refine Finset.sum_congr rfl fun ω _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            ring
      _ = ∑ k : Fin P, ∑ ω : Ω, π k * (Q.mass ω * BF k ω) := Finset.sum_comm
      _ = ∑ k : Fin P, π k * ∑ ω : Ω, Q.mass ω * BF k ω := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [← Finset.mul_sum]
  rw [hlin]
  calc
    ∑ k : Fin P, π k * rejection Q (BF k)
      ≤ ∑ k : Fin P, π k * 1 :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hBF_valid k) (hπ_nonneg k)
    _ = 1 := by simp [hπ_sum]

theorem abf_mixture_evalue_expect_eq_one {Ω : Type*} [Fintype Ω] {P : ℕ} (Q : Law Ω)
    (π : Fin P → ℝ) (BF : Fin P → Ω → ℝ)
    (hπ_sum : ∑ k : Fin P, π k = 1)
    (hBF_eq : ∀ k, rejection Q (BF k) = 1) :
    rejection Q (fun ω => ∑ k : Fin P, π k * BF k ω) = 1 := by
  unfold rejection
  calc
    ∑ ω : Ω, Q.mass ω * ∑ k : Fin P, π k * BF k ω
      = ∑ ω : Ω, ∑ k : Fin P, π k * (Q.mass ω * BF k ω) := by
          refine Finset.sum_congr rfl fun ω _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          ring
    _ = ∑ k : Fin P, ∑ ω : Ω, π k * (Q.mass ω * BF k ω) := Finset.sum_comm
    _ = ∑ k : Fin P, π k * rejection Q (BF k) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Finset.mul_sum]
          rfl
    _ = 1 := by simp [hBF_eq, hπ_sum]

theorem abf_is_valid_evalue {V W : ℝ} (hV : 0 < V) (hW : 0 ≤ W) :
    ∫ z : ℝ, (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(z ^ 2) / 2) * wakefieldABF z V W = 1 := by
  have hVW : 0 < V + W := by linarith
  have hfn :
      (fun z : ℝ =>
        (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(z ^ 2) / 2) * wakefieldABF z V W) =
      fun z : ℝ =>
        ((1 / Real.sqrt (2 * Real.pi)) * Real.sqrt (V / (V + W))) *
          Real.exp (-(V / (2 * (V + W))) * z ^ 2) := by
    funext z
    unfold wakefieldABF
    have hexp :
        Real.exp (-(z ^ 2) / 2) * Real.exp (z ^ 2 * W / (2 * (V + W))) =
          Real.exp (-(V / (2 * (V + W))) * z ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      field_simp [hVW.ne']
      ring
    calc
      (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(z ^ 2) / 2) *
          (Real.sqrt (V / (V + W)) * Real.exp (z ^ 2 * W / (2 * (V + W))))
        = ((1 / Real.sqrt (2 * Real.pi)) * Real.sqrt (V / (V + W))) *
            (Real.exp (-(z ^ 2) / 2) * Real.exp (z ^ 2 * W / (2 * (V + W)))) := by ring
      _ = ((1 / Real.sqrt (2 * Real.pi)) * Real.sqrt (V / (V + W))) *
            Real.exp (-(V / (2 * (V + W))) * z ^ 2) := by rw [hexp]
  rw [hfn, integral_const_mul, integral_gaussian]
  have harg : Real.pi / (V / (2 * (V + W))) = (2 * Real.pi) * ((V + W) / V) := by
    field_simp [hV.ne', hVW.ne']
  rw [harg, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  have hsq2pi : Real.sqrt (2 * Real.pi) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsqprod : Real.sqrt (V / (V + W)) * Real.sqrt ((V + W) / V) = 1 := by
    rw [← Real.sqrt_mul (div_nonneg hV.le hVW.le)]
    have hmul : V / (V + W) * ((V + W) / V) = 1 := by
      field_simp [hV.ne', hVW.ne']
    rw [hmul, Real.sqrt_one]
  calc
    (1 / Real.sqrt (2 * Real.pi)) * Real.sqrt (V / (V + W)) *
        (Real.sqrt (2 * Real.pi) * Real.sqrt ((V + W) / V))
      = ((1 / Real.sqrt (2 * Real.pi)) * Real.sqrt (2 * Real.pi)) *
          (Real.sqrt (V / (V + W)) * Real.sqrt ((V + W) / V)) := by ring
    _ = 1 * 1 := by rw [one_div_mul_cancel hsq2pi, hsqprod]
    _ = 1 := one_mul 1

end BayesFactorEValueDuality

section ComputableWitness

def susiePIPRat (π BF : List ℚ) : List ℚ :=
  let weights := List.zipWith (· * ·) π BF
  let denom := weights.sum
  weights.map (fun w => w / denom)

def isCredibleSetRat (π BF : List ℚ) (idxs : List ℕ) (ρ : ℚ) : Bool :=
  let pips := susiePIPRat π BF
  let mass := (pips.zipIdx.map fun p => if idxs.contains p.2 then p.1 else 0).sum
  decide (ρ ≤ mass)

private lemma zipWith_mul_ofFn {P : ℕ} (a b : Fin P → ℚ) :
    List.zipWith (· * ·) (List.ofFn a) (List.ofFn b) = List.ofFn (fun k => a k * b k) := by
  refine List.ext_getElem ?_ ?_
  · simp
  · intro i hi1 hi2
    simp

private lemma sum_ofFn_eq_finset_sum {P : ℕ} (f : Fin P → ℚ) :
    (List.ofFn f).sum = ∑ k : Fin P, f k := by
  rw [Fin.sum_univ_def, List.ofFn_eq_map]

theorem susiePIPRat_cast {P : ℕ} (πRat BFRat : Fin P → ℚ) :
    (susiePIPRat (List.ofFn πRat) (List.ofFn BFRat)).map (fun q : ℚ => (q : ℝ)) =
      List.ofFn (susiePIP (fun k => (πRat k : ℝ)) (fun k => (BFRat k : ℝ))) := by
  unfold susiePIPRat
  dsimp only
  rw [zipWith_mul_ofFn, sum_ofFn_eq_finset_sum, List.map_ofFn, List.map_ofFn]
  congr 1
  funext j
  unfold susiePIP
  simp [Function.comp_def]

theorem isCredibleSetRat_sound {P : ℕ} (πRat BFRat : Fin P → ℚ)
    (idxs : List ℕ) (ρ : ℚ)
    (h : isCredibleSetRat (List.ofFn πRat) (List.ofFn BFRat) idxs ρ = true) :
    isCredibleSet (fun k => (πRat k : ℝ)) (fun k => (BFRat k : ℝ)) (ρ : ℝ)
      (Finset.univ.filter (fun j : Fin P => idxs.contains j.val)) := by
  unfold isCredibleSetRat at h
  have hle :
      ρ ≤ ((susiePIPRat (List.ofFn πRat) (List.ofFn BFRat)).zipIdx.map
        fun p => if idxs.contains p.2 then p.1 else 0).sum := of_decide_eq_true h
  let f : Fin P → ℚ := fun j =>
    πRat j * BFRat j / ∑ k : Fin P, πRat k * BFRat k
  have hpips : susiePIPRat (List.ofFn πRat) (List.ofFn BFRat) = List.ofFn f := by
    unfold susiePIPRat
    dsimp only
    rw [zipWith_mul_ofFn, sum_ofFn_eq_finset_sum, List.map_ofFn]
    rfl
  have hmap :
      ((List.ofFn f).zipIdx.map fun p => if idxs.contains p.2 then p.1 else 0) =
        List.ofFn (fun j : Fin P => if idxs.contains j.val then f j else 0) := by
    refine List.ext_getElem ?_ ?_
    · simp
    · intro i hi1 hi2
      simp
  rw [hpips, hmap, sum_ofFn_eq_finset_sum] at hle
  have hle_real :
      (ρ : ℝ) ≤ ((∑ j : Fin P, if idxs.contains j.val then f j else 0 : ℚ) : ℝ) :=
    Rat.cast_le.mpr hle
  unfold isCredibleSet
  rw [Finset.sum_filter]
  have hcast :
      ((∑ j : Fin P, if idxs.contains j.val then f j else 0 : ℚ) : ℝ) =
        ∑ j : Fin P, if idxs.contains j.val then
          susiePIP (fun k => (πRat k : ℝ)) (fun k => (BFRat k : ℝ)) j else 0 := by
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · dsimp only [f]
      unfold susiePIP
      push_cast
      rfl
    · simp
  rw [← hcast]
  exact hle_real

theorem witness_susie_credible_set_95 :
    isCredibleSetRat [1 / 5, 1 / 5, 1 / 5, 1 / 5, 1 / 5] [70, 26, 2, 1, 1] [0, 1] (95 / 100) =
      true ∧
    isCredibleSetRat [1 / 5, 1 / 5, 1 / 5, 1 / 5, 1 / 5] [70, 26, 2, 1, 1] [0] (95 / 100) =
      false := by
  decide +kernel

end ComputableWitness

end Rhone.Statistics.Gwas.FineMapping
