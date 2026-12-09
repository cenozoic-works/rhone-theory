/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Probability.FiniteDivergence.SampleSize
public import Rhone.Statistics.FiniteObservationRate.Testing

/-!
# The finite observation-rate bounds through the finite-divergence library

Source: tsybakov2009, ch. 2. -/

@[expose] public section

noncomputable section

namespace Rhone.Statistics.FiniteObservationRate.Divergence

open Rhone.Probability.FiniteDivergence
open Rhone.Statistics.DependenceBudget Rhone.Statistics.DependentPairedTest
  Rhone.Statistics.FiniteObservationRate

variable {X : Type*} [Fintype X]

def toFiniteLaw (P : Law X) : FiniteLaw X where
  mass := P.mass
  nonneg := P.nonneg
  total := P.total

def ofFiniteLaw (q : FiniteLaw X) : Law X where
  mass := q.mass
  nonneg := q.nonneg
  total := q.total

@[simp] theorem toFiniteLaw_mass (P : Law X) (x : X) : (toFiniteLaw P).mass x = P.mass x := rfl

@[simp] theorem ofFiniteLaw_mass (q : FiniteLaw X) (x : X) :
    (ofFiniteLaw q).mass x = q.mass x := rfl

@[simp] theorem ofFiniteLaw_toFiniteLaw (P : Law X) : ofFiniteLaw (toFiniteLaw P) = P := rfl

@[simp] theorem toFiniteLaw_ofFiniteLaw (q : FiniteLaw X) : toFiniteLaw (ofFiniteLaw q) = q :=
  rfl

def lawEquiv : Law X ≃ FiniteLaw X where
  toFun := toFiniteLaw
  invFun := ofFiniteLaw
  left_inv := ofFiniteLaw_toFiniteLaw
  right_inv := toFiniteLaw_ofFiniteLaw

theorem affinity_eq_bc (P Q : Law X) : affinity P Q = bc (toFiniteLaw P) (toFiniteLaw Q) := by
  unfold affinity bc
  exact Finset.sum_congr rfl fun x _ => (Real.sqrt_mul (P.nonneg x) (Q.mass x)).symm

theorem totalVariation_eq_tv (P Q : Law X) :
    totalVariation P Q = tv (toFiniteLaw P) (toFiniteLaw Q) := by
  unfold totalVariation tv
  simp only [toFiniteLaw_mass]
  ring

theorem hellingerSq_eq_bc (P Q : Law X) :
    hellingerSq P Q = 2 - 2 * bc (toFiniteLaw P) (toFiniteLaw Q) := by
  rw [hellinger_affinity, affinity_eq_bc]

theorem rejection_sub_rejection_eq_adv (P Q : Law X) (φ : X → ℝ) :
    rejection P φ - rejection Q φ = adv φ (toFiniteLaw P) (toFiniteLaw Q) := by
  unfold rejection adv
  congr 1 <;> exact Finset.sum_congr rfl fun x _ => mul_comm _ _

theorem toFiniteLaw_iid (P : Law X) (N : ℕ) :
    toFiniteLaw (iid P N) = prodN (toFiniteLaw P) N :=
  finiteLaw_ext fun _ => rfl

theorem ofFiniteLaw_prodN (q : FiniteLaw X) (N : ℕ) :
    ofFiniteLaw (prodN q N) = iid (ofFiniteLaw q) N := rfl

theorem affinity_iid_eq_bc_pow (P Q : Law X) (N : ℕ) :
    affinity (iid P N) (iid Q N) = bc (toFiniteLaw P) (toFiniteLaw Q) ^ N := by
  rw [affinity_eq_bc, toFiniteLaw_iid, toFiniteLaw_iid, bc_prodN]

theorem iid_tv_sq_le_one_sub_affinity_pow (P Q : Law X) (N : ℕ) :
    totalVariation (iid P N) (iid Q N) ^ 2 ≤ 1 - affinity P Q ^ (2 * N) := by
  rw [totalVariation_eq_tv, toFiniteLaw_iid, toFiniteLaw_iid, affinity_eq_bc]
  exact tv_prodN_sq_le _ _ N

theorem one_sub_affinity_pow_le_iid_hellinger (P Q : Law X) (N : ℕ) :
    1 - affinity P Q ^ (2 * N) ≤ hellingerSq (iid P N) (iid Q N) := by
  rw [hellinger_affinity, affinity_iid, mul_comm 2 N, pow_mul]
  nlinarith [sq_nonneg (1 - affinity P Q ^ N)]

theorem one_sub_affinity_pow_le_hellinger (P Q : Law X) (N : ℕ) :
    1 - affinity P Q ^ (2 * N) ≤ N * hellingerSq P Q :=
  (one_sub_affinity_pow_le_iid_hellinger P Q N).trans (iid_hellinger_le P Q N)

theorem iid_advantage_sq_le (P Q : Law X) (N : ℕ) (φ : (Fin N → X) → ℝ)
    (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ)
    (hadvantage : δ ≤ rejection (iid P N) φ - rejection (iid Q N) φ) :
    δ ^ 2 ≤ 1 - affinity P Q ^ (2 * N) := by
  rw [rejection_sub_rejection_eq_adv, toFiniteLaw_iid, toFiniteLaw_iid] at hadvantage
  rw [affinity_eq_bc]
  exact adv_prodN_sq_le _ _ N φ (fun x => (hφ x).1) (fun x => (hφ x).2) hδ hadvantage

theorem iid_necessary_log (P Q : Law X) (N : ℕ) (φ : (Fin N → X) → ℝ)
    (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ)
    (ha0 : 0 < affinity P Q) (ha1 : affinity P Q < 1)
    (hadvantage : δ ≤ rejection (iid P N) φ - rejection (iid Q N) φ) :
    Real.log (1 / (1 - δ ^ 2)) / (2 * Real.log (1 / affinity P Q)) ≤ N := by
  rw [rejection_sub_rejection_eq_adv, toFiniteLaw_iid, toFiniteLaw_iid] at hadvantage
  rw [affinity_eq_bc] at ha0 ha1 ⊢
  exact sample_size_necessary_bc _ _ N φ (fun x => (hφ x).1) (fun x => (hφ x).2) hδ ha0 ha1
    hadvantage

theorem iid_npDetector_advantage_ge (P Q : Law X) (N : ℕ) :
    1 - affinity P Q ^ N ≤
      rejection (iid P N) (npDetector (toFiniteLaw (iid P N)) (toFiniteLaw (iid Q N))) -
        rejection (iid Q N) (npDetector (toFiniteLaw (iid P N)) (toFiniteLaw (iid Q N))) := by
  rw [rejection_sub_rejection_eq_adv, toFiniteLaw_iid, toFiniteLaw_iid, affinity_eq_bc]
  exact adv_npDetector_prodN_ge _ _ N

theorem iid_sufficient (P Q : Law X) (N : ℕ) {δ : ℝ} (hδ1 : δ < 1)
    (ha0 : 0 < affinity P Q) (ha1 : affinity P Q < 1)
    (hN : Real.log (1 / (1 - δ)) / Real.log (1 / affinity P Q) ≤ N) :
    ∃ φ : (Fin N → X) → ℝ, (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧
      δ ≤ rejection (iid P N) φ - rejection (iid Q N) φ := by
  refine ⟨npDetector (toFiniteLaw (iid P N)) (toFiniteLaw (iid Q N)),
    fun x => ⟨npDetector_nonneg _ _ x, npDetector_le_one _ _ x⟩, ?_⟩
  rw [rejection_sub_rejection_eq_adv, toFiniteLaw_iid, toFiniteLaw_iid]
  rw [affinity_eq_bc] at ha0 ha1 hN
  exact sample_size_sufficient_bc _ _ N hδ1 ha0 ha1 hN

theorem inverse_square_threshold_le_log_threshold_iff (P Q : Law X) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (ha0 : 0 < affinity P Q) (ha1 : affinity P Q < 1) :
    δ ^ 2 / hellingerSq P Q ≤ Real.log (1 / (1 - δ ^ 2)) / (2 * Real.log (1 / affinity P Q)) ↔
      hellingerSq P Q ≤ 2 * δ ^ 2 := by
  have key := hellinger_threshold_le_log_threshold_iff ha0 ha1 hδ0 hδ1
  rw [hellinger_affinity, show 2 - 2 * affinity P Q = 2 * (1 - affinity P Q) by ring, key]
  constructor <;> intro h <;> linarith

theorem inverse_square_le_of_log_le (P Q : Law X) (N : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (ha0 : 0 < affinity P Q) (ha1 : affinity P Q < 1)
    (hN : Real.log (1 / (1 - δ ^ 2)) / (2 * Real.log (1 / affinity P Q)) ≤ N) :
    δ ^ 2 / hellingerSq P Q ≤ N := by
  have h := hellinger_threshold_le_of_log_threshold_le ha0 ha1 hδ0 hδ1 N hN
  rwa [hellinger_affinity, show 2 - 2 * affinity P Q = 2 * (1 - affinity P Q) by ring]

end Rhone.Statistics.FiniteObservationRate.Divergence
