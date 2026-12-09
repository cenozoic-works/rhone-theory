/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Statistics.DependenceBudget.Transfer
public import Rhone.Statistics.DependentPairedTest.FiniteProbability
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Tactic

/-! # Dependence-inflated e-value certification and ball-rounded wire soundness -/

@[expose] public section

open scoped BigOperators
open MeasureTheory
open Rhone.Statistics.DependenceBudget
open Rhone.Statistics.DependentPairedTest

namespace Rhone.Statistics.EValues

section DependenceInflated

private theorem probability_eq_rejection_indicator {X : Type*} [Fintype X]
    (P : Law X) (A : X → Prop) :
    probability P A = rejection P (fun x => by classical exact if A x then 1 else 0) := by
  classical
  unfold probability rejection
  apply Finset.sum_congr rfl
  intro x _
  by_cases hA : A x <;> simp [hA]

private theorem indicator_unit {X : Type*} (A : X → Prop) :
    ∀ x, (0 : ℝ) ≤ (by classical exact if A x then (1 : ℝ) else 0) ∧
      (by classical exact if A x then (1 : ℝ) else 0) ≤ (1 : ℝ) := by
  classical
  intro x
  by_cases hA : A x <;> simp [hA]

private theorem evalue_markov_budget {X : Type*} [Fintype X]
    (Q : Law X) (e : X → ℝ) (he : ∀ x, 0 ≤ e x) (hQ : rejection Q e ≤ 1)
    {α δ : ℝ} (hδα : δ < α) :
    probability Q (fun x => 1 / (α - δ) ≤ e x) ≤ α - δ := by
  have hpos : 0 < α - δ := sub_pos.mpr hδα
  have ht : 0 < 1 / (α - δ) := div_pos zero_lt_one hpos
  calc
    probability Q (fun x => 1 / (α - δ) ≤ e x) ≤ rejection Q e / (1 / (α - δ)) :=
      finite_markov Q e he ht
    _ = rejection Q e * (α - δ) := by rw [div_div_eq_mul_div, div_one]
    _ ≤ 1 * (α - δ) := mul_le_mul_of_nonneg_right hQ hpos.le
    _ = α - δ := one_mul _

theorem dependence_inflated_evalue_soundness {X : Type*} [Fintype X]
    (P Q : Law X) (e : X → ℝ) (he : ∀ x, 0 ≤ e x) (hQ : rejection Q e ≤ 1)
    {α δ : ℝ} (hδα : δ < α) (hTV : totalVariation P Q ≤ δ) :
    probability P (fun x => 1 / (α - δ) ≤ e x) ≤ α := by
  let A : X → Prop := fun x => 1 / (α - δ) ≤ e x
  have hQprob : probability Q A ≤ α - δ := evalue_markov_budget Q e he hQ hδα
  rw [probability_eq_rejection_indicator P A]
  rw [probability_eq_rejection_indicator Q A] at hQprob
  have htr := size_transfer P Q (fun x => by classical exact if A x then 1 else 0)
    (indicator_unit A) hQprob hTV
  linarith

theorem coupling_inflated_evalue_soundness {X : Type*} [Fintype X] [DecidableEq X]
    {P Q : Law X} (R : Coupling P Q) (e : X → ℝ) (he : ∀ x, 0 ≤ e x)
    (hQ : rejection Q e ≤ 1) {α δ : ℝ} (hδα : δ < α) (hmis : mismatch R ≤ δ) :
    probability P (fun x => 1 / (α - δ) ≤ e x) ≤ α := by
  let A : X → Prop := fun x => 1 / (α - δ) ≤ e x
  have hQprob : probability Q A ≤ α - δ := evalue_markov_budget Q e he hQ hδα
  rw [probability_eq_rejection_indicator P A]
  rw [probability_eq_rejection_indicator Q A] at hQprob
  have htr := coupling_transfer R (fun x => by classical exact if A x then 1 else 0)
    (indicator_unit A) hmis
  have hle := (abs_le.mp htr).2
  linarith

theorem dependence_inflated_measure_soundness {Ω : Type*} [MeasurableSpace Ω]
    (μ ν : Measure Ω) (e : Ω → ℝ) (he : ∀ ω, 0 ≤ e ω)
    (he_meas : Measurable e) (hint : Integrable e ν) (hν : ∫ ω, e ω ∂ν ≤ 1)
    {α δ : ℝ} (hδα : δ < α)
    (hTV : ∀ s : Set Ω, MeasurableSet s → |μ.real s - ν.real s| ≤ δ) :
    μ.real {ω | 1 / (α - δ) ≤ e ω} ≤ α := by
  have hpos : 0 < α - δ := sub_pos.mpr hδα
  have ht : 0 < 1 / (α - δ) := div_pos zero_lt_one hpos
  let s : Set Ω := {ω | 1 / (α - δ) ≤ e ω}
  have hs : MeasurableSet s := measurableSet_le measurable_const he_meas
  have hmarkov : (1 / (α - δ)) * ν.real s ≤ ∫ ω, e ω ∂ν :=
    mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall he) hint (1 / (α - δ))
  have hνs : ν.real s ≤ α - δ := by
    have h1 : (1 / (α - δ)) * ν.real s ≤ 1 := hmarkov.trans hν
    have h2 : ν.real s ≤ 1 / (1 / (α - δ)) := (le_div_iff₀' ht).mpr h1
    simpa [div_div_eq_mul_div, div_one] using h2
  have hdiff := (abs_le.mp (hTV s hs)).2
  linarith

end DependenceInflated

section HonestUninformative

theorem extremal_tv_budget_witness {X : Type*} [Fintype X]
    {x₀ x₁ : X} (hne : x₁ ≠ x₀) (φ : X → ℝ) (hφ0 : φ x₀ = 0) (hφ1 : φ x₁ = 1)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ∃ P Q : Law X,
      totalVariation P Q = δ ∧ rejection Q φ = 0 ∧ rejection P φ = δ := by
  classical
  let Q : Law X :=
    { mass := fun x => if x = x₀ then 1 else 0
      nonneg := fun x => by split_ifs <;> norm_num
      total := by simp }
  let P : Law X :=
    { mass := fun x => if x = x₁ then δ else if x = x₀ then 1 - δ else 0
      nonneg := fun x => by
        split_ifs <;> linarith
      total := by
        have hsum :
            ∑ x : X, (if x = x₁ then δ else if x = x₀ then 1 - δ else 0) =
              (∑ x : X, if x = x₁ then δ else 0) +
              (∑ x : X, if x = x₀ then 1 - δ else 0) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro x _
          by_cases h1 : x = x₁
          · subst h1
            simp [hne]
          · by_cases h0 : x = x₀ <;> simp [h1, h0, Ne.symm hne]
        rw [hsum]
        simp }
  refine ⟨P, Q, ?_, ?_, ?_⟩
  · unfold totalVariation
    have hdiff :
        ∑ x : X, |P.mass x - Q.mass x| =
          (∑ x : X, if x = x₁ then δ else 0) +
          (∑ x : X, if x = x₀ then δ else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      by_cases h1 : x = x₁
      · subst h1
        simp [P, Q, hne, abs_of_nonneg hδ0]
      · by_cases h0 : x = x₀
        · subst h0
          simp [P, Q, Ne.symm hne, abs_of_nonneg hδ0]
        · simp [P, Q, h1, h0]
    rw [hdiff]
    simp
  · unfold rejection
    have hQ : ∑ x : X, Q.mass x * φ x = φ x₀ := by
      simp [Q]
    rw [hQ, hφ0]
  · unfold rejection
    have hP :
        ∑ x : X, P.mass x * φ x =
          (∑ x : X, if x = x₁ then δ * φ x else 0) +
          (∑ x : X, if x = x₀ then (1 - δ) * φ x else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      by_cases h1 : x = x₁
      · subst h1
        simp [P, hne]
      · by_cases h0 : x = x₀ <;> simp [P, h1, h0, Ne.symm hne]
    rw [hP]
    simp [hφ0, hφ1]

theorem honest_uninformative_of_budget_ge_alpha {X : Type*} [Fintype X]
    {x₀ x₁ : X} (hne : x₁ ≠ x₀) (φ : X → ℝ) (hφ0 : φ x₀ = 0) (hφ1 : φ x₁ = 1)
    {α δ : ℝ} (hα : 0 ≤ α) (hαδ : α ≤ δ) (hδ1 : δ ≤ 1) :
    ∃ P Q : Law X,
      totalVariation P Q ≤ δ ∧
      rejection Q φ = 0 ∧
      α ≤ rejection P φ ∧
      (α < δ → α < rejection P φ) := by
  obtain ⟨P, Q, htv, hQ, hP⟩ :=
    extremal_tv_budget_witness hne φ hφ0 hφ1 (hα.trans hαδ) hδ1
  exact ⟨P, Q, htv.le, hQ, by linarith, fun hlt => by linarith⟩

inductive CertOutcome (Θ : Type*) where
  | uninformative (full : Set Θ)
  | certified (poss : Set Θ)

def CertOutcome.toSet {Θ : Type*} : CertOutcome Θ → Set Θ
  | .uninformative full => full
  | .certified poss => poss

noncomputable def emitConfidenceSetCert {Θ X : Type*} (M : Set Θ) (E : Θ → X → ℝ)
    (α δ : ℝ) (x : X) : CertOutcome Θ := by
  classical
  exact if δ < α then
    .certified {θ ∈ M | E θ x < 1 / (α - δ)}
  else
    .uninformative M

theorem emitConfidenceSetCert_miscoverage_le {Θ X : Type*} [Fintype X]
    (M : Set Θ) (E : Θ → X → ℝ) (P Q : Law X) {θ : Θ} (hθ : θ ∈ M)
    (he : ∀ x, 0 ≤ E θ x) (hQ : rejection Q (E θ) ≤ 1)
    {α δ : ℝ} (hα : 0 ≤ α) (hTV : totalVariation P Q ≤ δ) :
    probability P (fun x => θ ∉ (emitConfidenceSetCert M E α δ x).toSet) ≤ α := by
  by_cases hδα : δ < α
  · have hsub :
        ∀ x, θ ∉ (emitConfidenceSetCert M E α δ x).toSet → 1 / (α - δ) ≤ E θ x := by
      intro x hx
      simp only [emitConfidenceSetCert, hδα, ↓reduceIte, CertOutcome.toSet,
        Set.mem_ofPred_eq, not_and, not_lt] at hx
      exact hx hθ
    exact (probability_mono P hsub).trans
      (dependence_inflated_evalue_soundness P Q (E θ) he hQ hδα hTV)
  · have hzero : probability P (fun x => θ ∉ (emitConfidenceSetCert M E α δ x).toSet) = 0 := by
      classical
      unfold probability
      apply Finset.sum_eq_zero
      intro x _
      have hmem : θ ∈ (emitConfidenceSetCert M E α δ x).toSet := by
        simp [emitConfidenceSetCert, hδα, CertOutcome.toSet, hθ]
      simp [hmem]
    linarith

theorem emitConfidenceSetCert_sound {Θ X : Type*} [Fintype X]
    (M : Set Θ) (E : Θ → X → ℝ) (P Q : Law X) {θ : Θ} (hθ : θ ∈ M)
    (he : ∀ x, 0 ≤ E θ x) (hQ : rejection Q (E θ) ≤ 1)
    {α δ : ℝ} (hα : 0 ≤ α) (hTV : totalVariation P Q ≤ δ) :
    1 - α ≤ probability P (fun x => θ ∈ (emitConfidenceSetCert M E α δ x).toSet) := by
  have hmisc := emitConfidenceSetCert_miscoverage_le M E P Q hθ he hQ hα hTV
  have hcomp := probability_complement P (fun x => θ ∈ (emitConfidenceSetCert M E α δ x).toSet)
  linarith

end HonestUninformative

section BallArithmetic

structure RealInterval where
  lo : ℝ
  hi : ℝ
  valid : lo ≤ hi

def RealInterval.contains (I : RealInterval) (v : ℝ) : Prop :=
  I.lo ≤ v ∧ v ≤ I.hi

noncomputable def emitBallConfidenceSetCert {Θ X : Type*} (M : Set Θ)
    (B : Θ → X → RealInterval) (α δ : ℝ) (x : X) : CertOutcome Θ := by
  classical
  exact if δ < α then
    .certified {θ ∈ M | (B θ x).lo < 1 / (α - δ)}
  else
    .uninformative M

theorem ball_rounded_evalue_cert_sound {Θ X : Type*} [Fintype X]
    (M : Set Θ) (E : Θ → X → ℝ) (B : Θ → X → RealInterval)
    (P Q : Law X) {θ : Θ} (hθ : θ ∈ M)
    (hB : ∀ x, (B θ x).contains (E θ x))
    (he : ∀ x, 0 ≤ E θ x) (hQ : rejection Q (E θ) ≤ 1)
    {α δ : ℝ} (hα : 0 ≤ α) (hTV : totalVariation P Q ≤ δ) :
    1 - α ≤ probability P (fun x => θ ∈ (emitBallConfidenceSetCert M B α δ x).toSet) := by
  have hcov := emitConfidenceSetCert_sound M E P Q hθ he hQ hα hTV
  refine hcov.trans (probability_mono P fun x hx => ?_)
  by_cases hδα : δ < α
  · simp only [emitConfidenceSetCert, emitBallConfidenceSetCert, hδα, ↓reduceIte,
      CertOutcome.toSet, Set.mem_ofPred_eq] at hx ⊢
    exact ⟨hx.1, lt_of_le_of_lt (hB x).1 hx.2⟩
  · simp only [emitConfidenceSetCert, emitBallConfidenceSetCert, hδα, ↓reduceIte,
      CertOutcome.toSet] at hx ⊢
    exact hx

theorem ball_inner_witness_sound {Θ X : Type*}
    (M : Set Θ) (E : Θ → X → ℝ) (B : Θ → X → RealInterval)
    {θ : Θ} (hθ : θ ∈ M) {x : X} (hB : (B θ x).contains (E θ x))
    {α δ : ℝ} (hδα : δ < α) (hhi : (B θ x).hi < 1 / (α - δ)) :
    θ ∈ (emitConfidenceSetCert M E α δ x).toSet := by
  simp only [emitConfidenceSetCert, hδα, ↓reduceIte, CertOutcome.toSet, Set.mem_ofPred_eq]
  exact ⟨hθ, lt_of_le_of_lt hB.2 hhi⟩

end BallArithmetic

end Rhone.Statistics.EValues
