/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Statistics.EValues.BallEnclosure
public import Rhone.Statistics.EValues.DependenceInflation
public import Rhone.Statistics.InformationLimits.LinkageCorrelation
public import Rhone.Statistics.DependenceBudget.Transfer
public import Rhone.Statistics.DependentPairedTest.FiniteProbability
public import Mathlib.Tactic

/-!
# ARG posterior uncertainty quantification and certified confidence-set soundness

Source: ralph2020_tskit_stats. -/

@[expose] public section

open scoped BigOperators
open Rhone.Statistics.DependenceBudget
open Rhone.Statistics.DependentPairedTest
open Rhone.Statistics.EValues
open Rhone.Statistics.InformationLimits

namespace Rhone.Statistics.ARG.PosteriorUncertainty

section NoisyArgChannel

abbrev ArgInferer (D G : Type*) [Fintype G] :=
  D → DependenceBudget.Law G

noncomputable def inferredArgLaw {D G : Type*} [Fintype D] [Fintype G]
    (P_data : Law D) (A : ArgInferer D G) : Law G where
  mass g := ∑ d, P_data.mass d * (A d).mass g
  nonneg g := Finset.sum_nonneg fun d _ => mul_nonneg (P_data.nonneg d) ((A d).nonneg g)
  total := by
    rw [Finset.sum_comm]
    calc
      ∑ d : D, ∑ g : G, P_data.mass d * (A d).mass g =
          ∑ d : D, P_data.mass d * ∑ g : G, (A d).mass g := by
        apply Finset.sum_congr rfl
        intro d _
        rw [Finset.mul_sum]
      _ = ∑ d : D, P_data.mass d := by
        apply Finset.sum_congr rfl
        intro d _
        rw [(A d).total, mul_one]
      _ = 1 := P_data.total

theorem rejection_inferredArgLaw {D G : Type*} [Fintype D] [Fintype G]
    (P_data : Law D) (A : ArgInferer D G) (f : G → ℝ) :
    rejection (inferredArgLaw P_data A) f =
      rejection P_data (fun d => rejection (A d) f) :=
  readoutRejection_eq P_data A f

theorem rejection_inferredArgLaw_eq_readout {D G : Type*} [Fintype D] [Fintype G]
    (P_data : Law D) (A : ArgInferer D G) (f : G → ℝ) :
    rejection (inferredArgLaw P_data A) f = readoutRejection P_data A f :=
  rfl

noncomputable def posteriorAvgEValue {D G : Type*} [Fintype G]
    (A : ArgInferer D G) (e : G → ℝ) (d : D) : ℝ :=
  rejection (A d) e

theorem posteriorAvgEValue_nonneg {D G : Type*} [Fintype G]
    (A : ArgInferer D G) (e : G → ℝ) (he : ∀ g, 0 ≤ e g) (d : D) :
    0 ≤ posteriorAvgEValue A e d :=
  Finset.sum_nonneg fun g _ => mul_nonneg ((A d).nonneg g) (he g)

theorem rejection_posteriorAvgEValue {D G : Type*} [Fintype D] [Fintype G]
    (P_data : Law D) (A : ArgInferer D G) (e : G → ℝ) :
    rejection P_data (posteriorAvgEValue A e) =
      rejection (inferredArgLaw P_data A) e :=
  (rejection_inferredArgLaw P_data A e).symm

end NoisyArgChannel

section ArgTVBudget

structure ArgReconstructionBudget {G : Type*} [Fintype G]
    (P_hat P_arg P_ped P_iid : Law G) (ε_ARG Δ_ARG Δ_ped : ℝ) where
  tv_recon : totalVariation P_hat P_arg ≤ ε_ARG
  tv_arg : totalVariation P_arg P_ped ≤ Δ_ARG
  tv_ped : totalVariation P_ped P_iid ≤ Δ_ped

def totalArgBudget (Δ_ARG Δ_ped ε_ARG : ℝ) : ℝ :=
  Δ_ARG + Δ_ped + ε_ARG

theorem argReconstructionBudget_tv_le {G : Type*} [Fintype G]
    {P_hat P_arg P_ped P_iid : Law G} {ε_ARG Δ_ARG Δ_ped : ℝ}
    (B : ArgReconstructionBudget P_hat P_arg P_ped P_iid ε_ARG Δ_ARG Δ_ped) :
    totalVariation P_hat P_iid ≤ totalArgBudget Δ_ARG Δ_ped ε_ARG := by
  have h1 := totalVariation_triangle P_hat P_arg P_iid
  have h2 := totalVariation_triangle P_arg P_ped P_iid
  unfold totalArgBudget
  linarith [B.tv_recon, B.tv_arg, B.tv_ped]

theorem arg_reconstruction_evalue_tv_sound {G : Type*} [Fintype G]
    {P_hat P_arg P_ped P_iid : Law G} {ε_ARG Δ_ARG Δ_ped α : ℝ}
    (B : ArgReconstructionBudget P_hat P_arg P_ped P_iid ε_ARG Δ_ARG Δ_ped)
    (e : G → ℝ) (he : ∀ g, 0 ≤ e g) (hmean : rejection P_iid e ≤ 1)
    (hα : totalArgBudget Δ_ARG Δ_ped ε_ARG < α) :
    probability P_hat
      (fun g => 1 / (α - totalArgBudget Δ_ARG Δ_ped ε_ARG) ≤ e g) ≤ α :=
  dependence_inflated_evalue_soundness P_hat P_iid e he hmean hα
    (argReconstructionBudget_tv_le B)

theorem arg_reconstruction_inferred_tv_sound {D G : Type*} [Fintype D] [Fintype G]
    (P_data : Law D) (A : ArgInferer D G)
    {P_arg P_ped P_iid : Law G} {ε_ARG Δ_ARG Δ_ped α : ℝ}
    (B : ArgReconstructionBudget (inferredArgLaw P_data A)
      P_arg P_ped P_iid ε_ARG Δ_ARG Δ_ped)
    (e : G → ℝ) (he : ∀ g, 0 ≤ e g) (hmean : rejection P_iid e ≤ 1)
    (hα : totalArgBudget Δ_ARG Δ_ped ε_ARG < α) :
    probability (inferredArgLaw P_data A)
      (fun g => 1 / (α - totalArgBudget Δ_ARG Δ_ped ε_ARG) ≤ e g) ≤ α :=
  arg_reconstruction_evalue_tv_sound B e he hmean hα

end ArgTVBudget

section WassersteinLipschitz

def IsBranchLipschitz {G : Type*} (d_G : G → G → ℝ) (L : ℝ) (f : G → ℝ) : Prop :=
  ∀ g₁ g₂, |f g₁ - f g₂| ≤ L * d_G g₁ g₂

noncomputable def transportCost {G : Type*} [Fintype G] (d_G : G → G → ℝ)
    {P Q : Law G} (R : Coupling P Q) : ℝ :=
  ∑ g₁, ∑ g₂, R.mass g₁ g₂ * d_G g₁ g₂

def HasWassersteinBound {G : Type*} [Fintype G] (d_G : G → G → ℝ)
    (P Q : Law G) (W1 : ℝ) : Prop :=
  ∃ R : Coupling P Q, transportCost d_G R ≤ W1

theorem lipschitz_expectation_diff_le {G : Type*} [Fintype G]
    (d_G : G → G → ℝ) {P Q : Law G} (R : Coupling P Q)
    (f : G → ℝ) {L W1 : ℝ}
    (hLip : IsBranchLipschitz d_G L f)
    (hcost : transportCost d_G R ≤ W1)
    (hL : 0 ≤ L) :
    |rejection P f - rejection Q f| ≤ L * W1 := by
  have hfirst : rejection P f = ∑ g₁, ∑ g₂, R.mass g₁ g₂ * f g₁ := by
    simp only [← Finset.sum_mul, R.first, rejection]
  have hsecond : rejection Q f = ∑ g₁, ∑ g₂, R.mass g₁ g₂ * f g₂ := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, R.second, rejection]
  rw [hfirst, hsecond, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
  calc
    |∑ g₁, ∑ g₂, R.mass g₁ g₂ * (f g₁ - f g₂)| ≤
        ∑ g₁, |∑ g₂, R.mass g₁ g₂ * (f g₁ - f g₂)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ g₁, ∑ g₂, R.mass g₁ g₂ * (L * d_G g₁ g₂) := by
      apply Finset.sum_le_sum
      intro g₁ _
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro g₂ _
      rw [abs_mul, abs_of_nonneg (R.nonneg g₁ g₂)]
      exact mul_le_mul_of_nonneg_left (hLip g₁ g₂) (R.nonneg g₁ g₂)
    _ = L * transportCost d_G R := by
      unfold transportCost
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro g₁ _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro g₂ _
      ring
    _ ≤ L * W1 := mul_le_mul_of_nonneg_left hcost hL

private theorem rejection_div_const {X : Type*} [Fintype X]
    (P : Law X) (f : X → ℝ) (c : ℝ) :
    rejection P (fun x => f x / c) = rejection P f / c := by
  unfold rejection
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  rw [mul_div_assoc]

theorem arg_reconstruction_lipschitz_rescaled_evalue_sound {G : Type*} [Fintype G]
    (d_G : G → G → ℝ) {P_hat P_arg : Law G} {L W1_ARG : ℝ}
    (e : G → ℝ) (hLip : IsBranchLipschitz d_G L e) (hL : 0 ≤ L)
    (he : ∀ g, 0 ≤ e g) (hmean : rejection P_arg e ≤ 1)
    (hW1 : HasWassersteinBound d_G P_hat P_arg W1_ARG) (hW1_nn : 0 ≤ W1_ARG) :
    (∀ g, 0 ≤ e g / (1 + L * W1_ARG)) ∧
    rejection P_hat (fun g => e g / (1 + L * W1_ARG)) ≤ 1 ∧
    ∀ {α : ℝ}, 0 < α →
      probability P_hat (fun g => 1 / α ≤ e g / (1 + L * W1_ARG)) ≤ α := by
  have hc_pos : 0 < 1 + L * W1_ARG := by nlinarith
  have hnonneg : ∀ g, 0 ≤ e g / (1 + L * W1_ARG) :=
    fun g => div_nonneg (he g) hc_pos.le
  rcases hW1 with ⟨R, hcost⟩
  have hdiff := lipschitz_expectation_diff_le d_G R e hLip hcost hL
  have hhat_le : rejection P_hat e ≤ 1 + L * W1_ARG := by
    have hupper := (abs_le.mp hdiff).2
    linarith
  have hscaled_mean : rejection P_hat (fun g => e g / (1 + L * W1_ARG)) ≤ 1 := by
    rw [rejection_div_const]
    exact (div_le_one hc_pos).mpr hhat_le
  refine ⟨hnonneg, hscaled_mean, ?_⟩
  intro α hα
  have hm := finite_markov P_hat (fun g => e g / (1 + L * W1_ARG)) hnonneg (one_div_pos.mpr hα)
  have hdiv : rejection P_hat (fun g => e g / (1 + L * W1_ARG)) / (1 / α) ≤ α := by
    rw [one_div, div_inv_eq_mul]
    nlinarith
  exact hm.trans hdiv

theorem posterior_avg_lipschitz_evalue_sound {D G : Type*} [Fintype D] [Fintype G]
    (d_G : G → G → ℝ) (P_data : Law D) (A : ArgInferer D G)
    {P_arg : Law G} {L W1_ARG : ℝ}
    (e : G → ℝ) (hLip : IsBranchLipschitz d_G L e) (hL : 0 ≤ L)
    (he : ∀ g, 0 ≤ e g) (hmean : rejection P_arg e ≤ 1)
    (hW1 : HasWassersteinBound d_G (inferredArgLaw P_data A) P_arg W1_ARG)
    (hW1_nn : 0 ≤ W1_ARG) :
    (∀ d, 0 ≤ posteriorAvgEValue A e d / (1 + L * W1_ARG)) ∧
    rejection P_data (fun d => posteriorAvgEValue A e d / (1 + L * W1_ARG)) ≤ 1 ∧
    ∀ {α : ℝ}, 0 < α →
      probability P_data
        (fun d => 1 / α ≤ posteriorAvgEValue A e d / (1 + L * W1_ARG)) ≤ α := by
  have hc_pos : 0 < 1 + L * W1_ARG := by nlinarith
  have hnonneg : ∀ d, 0 ≤ posteriorAvgEValue A e d / (1 + L * W1_ARG) :=
    fun d => div_nonneg (posteriorAvgEValue_nonneg A e he d) hc_pos.le
  have hres := arg_reconstruction_lipschitz_rescaled_evalue_sound d_G e hLip hL he hmean hW1 hW1_nn
  have hscaled_mean :
      rejection P_data (fun d => posteriorAvgEValue A e d / (1 + L * W1_ARG)) ≤ 1 := by
    rw [rejection_div_const, rejection_posteriorAvgEValue, ← rejection_div_const]
    exact hres.2.1
  refine ⟨hnonneg, hscaled_mean, ?_⟩
  intro α hα
  have hm := finite_markov P_data
    (fun d => posteriorAvgEValue A e d / (1 + L * W1_ARG)) hnonneg (one_div_pos.mpr hα)
  have hdiv :
      rejection P_data (fun d => posteriorAvgEValue A e d / (1 + L * W1_ARG)) / (1 / α) ≤ α := by
    rw [one_div, div_inv_eq_mul]
    nlinarith
  exact hm.trans hdiv

theorem arg_reconstruction_lipschitz_evalue_sound {G : Type*} [Fintype G]
    (d_G : G → G → ℝ) {P_hat P_arg P_ped P_iid : Law G}
    {L W1_ARG Δ_ARG Δ_ped η α : ℝ}
    (e : G → ℝ) (he : ∀ g, 0 ≤ e g) (hmean : rejection P_iid e ≤ 1)
    (hLip : IsBranchLipschitz d_G L e) (hL : 0 ≤ L)
    (hd_nonneg : ∀ g₁ g₂, 0 ≤ d_G g₁ g₂)
    (htv_arg : totalVariation P_arg P_ped ≤ Δ_ARG)
    (htv_ped : totalVariation P_ped P_iid ≤ Δ_ped)
    (hW1 : HasWassersteinBound d_G P_hat P_arg W1_ARG) (hW1_nn : 0 ≤ W1_ARG)
    (hη : 0 < η)
    (hα : totalArgBudget Δ_ARG Δ_ped (L * W1_ARG / η) < α) :
    probability P_hat
      (fun g => 1 / (α - totalArgBudget Δ_ARG Δ_ped (L * W1_ARG / η)) + η ≤ e g) ≤ α := by
  classical
  have _ := hW1_nn
  set β : ℝ := α - totalArgBudget Δ_ARG Δ_ped (L * W1_ARG / η) with hβ_def
  have hβ : 0 < β := sub_pos.mpr hα
  set t : ℝ := 1 / β with ht_def
  rcases hW1 with ⟨R, hcost⟩
  have hpt : ∀ g₁ g₂ : G,
      (if t + η ≤ e g₁ then (1 : ℝ) else 0) ≤
        (if t ≤ e g₂ then (1 : ℝ) else 0) + (L * d_G g₁ g₂) / η := by
    intro g₁ g₂
    have hterm_nn : 0 ≤ (L * d_G g₁ g₂) / η :=
      div_nonneg (mul_nonneg hL (hd_nonneg g₁ g₂)) hη.le
    by_cases h1 : t + η ≤ e g₁
    · by_cases h2 : t ≤ e g₂
      · simp only [h1, h2, ↓reduceIte]
        linarith
      · simp only [h1, h2, ↓reduceIte, zero_add]
        have hlt : e g₂ < t := lt_of_not_ge h2
        have hdiff : η ≤ |e g₁ - e g₂| := by
          have hsub : η ≤ e g₁ - e g₂ := by linarith
          exact hsub.trans (le_abs_self _)
        have hlip_le : η ≤ L * d_G g₁ g₂ := hdiff.trans (hLip g₁ g₂)
        exact (one_le_div hη).mpr hlip_le
    · simp only [h1, ↓reduceIte]
      split_ifs <;> linarith
  have hcoupl :
      probability P_hat (fun g => t + η ≤ e g) ≤
        probability P_arg (fun g => t ≤ e g) + L * W1_ARG / η := by
    have hLhat :
        probability P_hat (fun g => t + η ≤ e g) =
          ∑ g₁, ∑ g₂, R.mass g₁ g₂ * (if t + η ≤ e g₁ then (1 : ℝ) else 0) := by
      unfold probability
      apply Finset.sum_congr rfl
      intro g₁ _
      rw [← Finset.sum_mul, R.first]
      split_ifs <;> ring
    have hLarg :
        probability P_arg (fun g => t ≤ e g) =
          ∑ g₁, ∑ g₂, R.mass g₁ g₂ * (if t ≤ e g₂ then (1 : ℝ) else 0) := by
      rw [Finset.sum_comm]
      unfold probability
      apply Finset.sum_congr rfl
      intro g₂ _
      rw [← Finset.sum_mul, R.second]
      split_ifs <;> ring
    have hWterm :
        ∑ g₁, ∑ g₂, R.mass g₁ g₂ * ((L * d_G g₁ g₂) / η) =
          (L / η) * transportCost d_G R := by
      unfold transportCost
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro g₁ _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro g₂ _
      ring
    have hsum_le :
        ∑ g₁, ∑ g₂, R.mass g₁ g₂ * (if t + η ≤ e g₁ then (1 : ℝ) else 0) ≤
          (∑ g₁, ∑ g₂, R.mass g₁ g₂ * (if t ≤ e g₂ then (1 : ℝ) else 0)) +
          ∑ g₁, ∑ g₂, R.mass g₁ g₂ * ((L * d_G g₁ g₂) / η) := by
      simp_rw [← Finset.sum_add_distrib, ← mul_add]
      apply Finset.sum_le_sum
      intro g₁ _
      apply Finset.sum_le_sum
      intro g₂ _
      exact mul_le_mul_of_nonneg_left (hpt g₁ g₂) (R.nonneg g₁ g₂)
    rw [hLhat, hLarg]
    have hcost_mul : (L / η) * transportCost d_G R ≤ L * W1_ARG / η := by
      have hdiv_nn : 0 ≤ L / η := div_nonneg hL hη.le
      calc
        (L / η) * transportCost d_G R ≤ (L / η) * W1_ARG :=
          mul_le_mul_of_nonneg_left hcost hdiv_nn
        _ = L * W1_ARG / η := by ring
    linarith [hsum_le, hWterm, hcost_mul]
  have htv_arg_iid : totalVariation P_arg P_iid ≤ Δ_ARG + Δ_ped :=
    (totalVariation_triangle P_arg P_ped P_iid).trans (add_le_add htv_arg htv_ped)
  have harg_le : probability P_arg (fun g => t ≤ e g) ≤ β + (Δ_ARG + Δ_ped) := by
    have hδα : Δ_ARG + Δ_ped < β + (Δ_ARG + Δ_ped) := by linarith
    have hsub : β + (Δ_ARG + Δ_ped) - (Δ_ARG + Δ_ped) = β := by ring
    have hdep := dependence_inflated_evalue_soundness P_arg P_iid e he hmean hδα htv_arg_iid
    simpa only [hsub, ht_def] using hdep
  unfold totalArgBudget at hβ_def
  linarith [hcoupl, harg_le, hβ_def]

end WassersteinLipschitz

section PossibilityConfidenceSetAndAbstention

noncomputable def emitArgConfidenceSetCert {Θ G : Type*} (M : Set Θ) (E : Θ → G → ℝ)
    (α Δ_ARG Δ_ped ε_ARG : ℝ) (g : G) : CertOutcome Θ :=
  emitConfidenceSetCert M E α (totalArgBudget Δ_ARG Δ_ped ε_ARG) g

noncomputable def emitArgLipschitzConfidenceSetCert {Θ G : Type*} (M : Set Θ) (E : Θ → G → ℝ)
    (α Δ_ARG Δ_ped L W1_ARG η : ℝ) (g : G) : CertOutcome Θ := by
  classical
  exact if 0 < η ∧ totalArgBudget Δ_ARG Δ_ped (L * W1_ARG / η) < α then
    .certified
      {θ ∈ M | E θ g < 1 / (α - totalArgBudget Δ_ARG Δ_ped (L * W1_ARG / η)) + η}
  else
    .uninformative M

theorem arg_reconstruction_confidence_set_sound {Θ G : Type*} [Fintype G]
    (M : Set Θ) (E : Θ → G → ℝ)
    {P_hat P_arg P_ped P_iid : Law G} {ε_ARG Δ_ARG Δ_ped α : ℝ}
    (B : ArgReconstructionBudget P_hat P_arg P_ped P_iid ε_ARG Δ_ARG Δ_ped)
    {θ₀ : Θ} (hθ₀ : θ₀ ∈ M)
    (he : ∀ g, 0 ≤ E θ₀ g) (hmean : rejection P_iid (E θ₀) ≤ 1)
    (hα : 0 ≤ α) :
    1 - α ≤
      probability P_hat (fun g => θ₀ ∈ (emitArgConfidenceSetCert M E α Δ_ARG Δ_ped ε_ARG g).toSet) :=
  emitConfidenceSetCert_sound M E P_hat P_iid hθ₀ he hmean hα (argReconstructionBudget_tv_le B)

theorem arg_reconstruction_uninformative_of_budget_ge_alpha {Θ G : Type*}
    (M : Set Θ) (E : Θ → G → ℝ) {α Δ_ARG Δ_ped ε_ARG : ℝ}
    (hbudget : α ≤ totalArgBudget Δ_ARG Δ_ped ε_ARG) (g : G) :
    emitArgConfidenceSetCert M E α Δ_ARG Δ_ped ε_ARG g = CertOutcome.uninformative M := by
  unfold emitArgConfidenceSetCert emitConfidenceSetCert
  have hnot : ¬ totalArgBudget Δ_ARG Δ_ped ε_ARG < α := not_lt.mpr hbudget
  simp [hnot]

private noncomputable def twoPointLaw {G : Type*} [Fintype G] [DecidableEq G]
    {g₀ g₁ : G} (hne : g₁ ≠ g₀) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : Law G where
  mass g := if g = g₁ then p else if g = g₀ then 1 - p else 0
  nonneg g := by split_ifs <;> linarith
  total := by
    have hsum :
        ∑ g : G, (if g = g₁ then p else if g = g₀ then 1 - p else 0) =
          (∑ g : G, if g = g₁ then p else 0) +
          (∑ g : G, if g = g₀ then 1 - p else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro g _
      by_cases h1 : g = g₁
      · subst h1
        simp [hne]
      · by_cases h0 : g = g₀ <;> simp [h1, h0, Ne.symm hne]
    rw [hsum]
    simp

private theorem totalVariation_twoPointLaw {G : Type*} [Fintype G] [DecidableEq G]
    {g₀ g₁ : G} (hne : g₁ ≠ g₀) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hpq : p ≤ q) :
    totalVariation (twoPointLaw hne q hq0 hq1) (twoPointLaw hne p hp0 hp1) = q - p := by
  unfold totalVariation
  have hdiff :
      ∑ g : G, |(twoPointLaw hne q hq0 hq1).mass g - (twoPointLaw hne p hp0 hp1).mass g| =
        (∑ g : G, if g = g₁ then q - p else 0) +
        (∑ g : G, if g = g₀ then q - p else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro g _
    by_cases h1 : g = g₁
    · subst h1
      simp only [twoPointLaw, hne, ↓reduceIte, add_zero]
      exact abs_of_nonneg (by linarith)
    · by_cases h0 : g = g₀
      · subst h0
        simp only [twoPointLaw, h1, ↓reduceIte, zero_add]
        rw [show (1 - q) - (1 - p) = -(q - p) by ring, abs_neg, abs_of_nonneg (by linarith)]
      · simp [twoPointLaw, h1, h0]
  rw [hdiff]
  simp

private theorem rejection_twoPointLaw {G : Type*} [Fintype G] [DecidableEq G]
    {g₀ g₁ : G} (hne : g₁ ≠ g₀) (φ : G → ℝ) (hφ0 : φ g₀ = 0) (hφ1 : φ g₁ = 1)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    rejection (twoPointLaw hne p hp0 hp1) φ = p := by
  unfold rejection
  have hsum :
      ∑ g : G, (twoPointLaw hne p hp0 hp1).mass g * φ g =
        (∑ g : G, if g = g₁ then p * φ g else 0) +
        (∑ g : G, if g = g₀ then (1 - p) * φ g else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro g _
    by_cases h1 : g = g₁
    · subst h1
      simp [twoPointLaw, hne]
    · by_cases h0 : g = g₀ <;> simp [twoPointLaw, h1, h0, Ne.symm hne]
  rw [hsum]
  simp [hφ0, hφ1]

theorem arg_reconstruction_budget_horizon_sharp {G : Type*} [Fintype G]
    {g₀ g₁ : G} (hne : g₁ ≠ g₀) (φ : G → ℝ) (hφ0 : φ g₀ = 0) (hφ1 : φ g₁ = 1)
    {α Δ_ARG Δ_ped ε_ARG : ℝ} (_hα : 0 ≤ α)
    (hΔ_arg : 0 ≤ Δ_ARG) (hΔ_ped : 0 ≤ Δ_ped) (hε_arg : 0 ≤ ε_ARG)
    (hbudget : α ≤ totalArgBudget Δ_ARG Δ_ped ε_ARG)
    (hbudget1 : totalArgBudget Δ_ARG Δ_ped ε_ARG ≤ 1) :
    ∃ P_hat P_arg P_ped P_iid : Law G,
      ArgReconstructionBudget P_hat P_arg P_ped P_iid ε_ARG Δ_ARG Δ_ped ∧
      rejection P_iid φ = 0 ∧
      α ≤ rejection P_hat φ ∧
      (α < totalArgBudget Δ_ARG Δ_ped ε_ARG → α < rejection P_hat φ) := by
  classical
  unfold totalArgBudget at hbudget hbudget1 ⊢
  have hped1 : Δ_ped ≤ 1 := by linarith
  have harg0 : 0 ≤ Δ_ped + Δ_ARG := by linarith
  have harg1 : Δ_ped + Δ_ARG ≤ 1 := by linarith
  have hhat0 : 0 ≤ Δ_ped + Δ_ARG + ε_ARG := by linarith
  have hhat1 : Δ_ped + Δ_ARG + ε_ARG ≤ 1 := by linarith
  let P_iid := twoPointLaw hne 0 le_rfl zero_le_one
  let P_ped := twoPointLaw hne Δ_ped hΔ_ped hped1
  let P_arg := twoPointLaw hne (Δ_ped + Δ_ARG) harg0 harg1
  let P_hat := twoPointLaw hne (Δ_ped + Δ_ARG + ε_ARG) hhat0 hhat1
  refine ⟨P_hat, P_arg, P_ped, P_iid, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · rw [totalVariation_twoPointLaw hne harg0 harg1 hhat0 hhat1 (by linarith)]
      linarith
    · rw [totalVariation_twoPointLaw hne hΔ_ped hped1 harg0 harg1 (by linarith)]
      linarith
    · rw [totalVariation_twoPointLaw hne le_rfl zero_le_one hΔ_ped hped1 hΔ_ped]
      linarith
  · exact rejection_twoPointLaw hne φ hφ0 hφ1 le_rfl zero_le_one
  · rw [rejection_twoPointLaw hne φ hφ0 hφ1 hhat0 hhat1]
    linarith
  · intro hlt
    rw [rejection_twoPointLaw hne φ hφ0 hφ1 hhat0 hhat1]
    linarith

theorem arg_reconstruction_lipschitz_confidence_set_sound {Θ G : Type*} [Fintype G]
    (d_G : G → G → ℝ) (M : Set Θ) (E : Θ → G → ℝ)
    {P_hat P_arg P_ped P_iid : Law G} {L W1_ARG Δ_ARG Δ_ped η α : ℝ}
    {θ₀ : Θ} (hθ₀ : θ₀ ∈ M)
    (he : ∀ g, 0 ≤ E θ₀ g) (hmean : rejection P_iid (E θ₀) ≤ 1)
    (hLip : IsBranchLipschitz d_G L (E θ₀)) (hL : 0 ≤ L)
    (hd_nonneg : ∀ g₁ g₂, 0 ≤ d_G g₁ g₂)
    (htv_arg : totalVariation P_arg P_ped ≤ Δ_ARG)
    (htv_ped : totalVariation P_ped P_iid ≤ Δ_ped)
    (hW1 : HasWassersteinBound d_G P_hat P_arg W1_ARG) (hW1_nn : 0 ≤ W1_ARG)
    (hα : 0 ≤ α) :
    1 - α ≤ probability P_hat
      (fun g => θ₀ ∈ (emitArgLipschitzConfidenceSetCert M E α Δ_ARG Δ_ped L W1_ARG η g).toSet) := by
  have hmisc :
      probability P_hat
        (fun g => θ₀ ∉ (emitArgLipschitzConfidenceSetCert M E α Δ_ARG Δ_ped L W1_ARG η g).toSet) ≤
        α := by
    by_cases hcond : 0 < η ∧ totalArgBudget Δ_ARG Δ_ped (L * W1_ARG / η) < α
    · have hsub :
          ∀ g, θ₀ ∉ (emitArgLipschitzConfidenceSetCert M E α Δ_ARG Δ_ped L W1_ARG η g).toSet →
            1 / (α - totalArgBudget Δ_ARG Δ_ped (L * W1_ARG / η)) + η ≤ E θ₀ g := by
        intro g hg
        simp only [emitArgLipschitzConfidenceSetCert, hcond, and_self, ↓reduceIte, CertOutcome.toSet,
          Set.mem_ofPred_eq, not_and, not_lt] at hg
        exact hg hθ₀
      exact (probability_mono P_hat hsub).trans
        (arg_reconstruction_lipschitz_evalue_sound d_G (E θ₀) he hmean hLip hL hd_nonneg
          htv_arg htv_ped hW1 hW1_nn hcond.1 hcond.2)
    · have hzero :
          probability P_hat
            (fun g => θ₀ ∉ (emitArgLipschitzConfidenceSetCert M E α Δ_ARG Δ_ped L W1_ARG η g).toSet) =
            0 := by
        classical
        unfold probability
        apply Finset.sum_eq_zero
        intro g _
        have hmem :
            θ₀ ∈ (emitArgLipschitzConfidenceSetCert M E α Δ_ARG Δ_ped L W1_ARG η g).toSet := by
          simp [emitArgLipschitzConfidenceSetCert, hcond, CertOutcome.toSet, hθ₀]
        simp [hmem]
      linarith
  have hcomp := probability_complement P_hat
    (fun g => θ₀ ∈ (emitArgLipschitzConfidenceSetCert M E α Δ_ARG Δ_ped L W1_ARG η g).toSet)
  linarith

end PossibilityConfidenceSetAndAbstention

section ComputableArgBallCert

def totalArgBudgetRat (Δ_ARG Δ_ped ε_ARG : ℚ) : ℚ :=
  Δ_ARG + Δ_ped + ε_ARG

def decideArgConfidenceSetRejectionRat (α Δ_ARG Δ_ped ε_ARG : ℚ) (I : RatInterval) : Bool :=
  decide (0 ≤ Δ_ARG ∧ 0 ≤ Δ_ped ∧ 0 ≤ ε_ARG) &&
    decideConfidenceSetRejectionRatChecked α (totalArgBudgetRat Δ_ARG Δ_ped ε_ARG) I

def decideArgConfidenceSetMembershipRat (α Δ_ARG Δ_ped ε_ARG : ℚ) (I : RatInterval) : Bool :=
  !decideArgConfidenceSetRejectionRat α Δ_ARG Δ_ped ε_ARG I

def filterArgPossibilityGridRat {Θ : Type*} (grid : List Θ) (B : Θ → RatInterval)
    (α Δ_ARG Δ_ped ε_ARG : ℚ) : List Θ :=
  grid.filter (fun θ => decideArgConfidenceSetMembershipRat α Δ_ARG Δ_ped ε_ARG (B θ))

def decideArgLipschitzRejectionRat (α Δ_ARG Δ_ped L W1 η : ℚ) (I : RatInterval) : Bool :=
  decide
    (0 ≤ Δ_ARG ∧ 0 ≤ Δ_ped ∧ 0 ≤ L ∧ 0 ≤ W1 ∧ 0 < η ∧ 0 < α ∧
      totalArgBudgetRat Δ_ARG Δ_ped (L * W1 / η) < α ∧
      1 / (α - totalArgBudgetRat Δ_ARG Δ_ped (L * W1 / η)) + η ≤ I.lo)

def decideArgLipschitzMembershipRat (α Δ_ARG Δ_ped L W1 η : ℚ) (I : RatInterval) : Bool :=
  !decideArgLipschitzRejectionRat α Δ_ARG Δ_ped L W1 η I

theorem decideArgConfidenceSetRejectionRat_eq_true_iff
    (α Δ_ARG Δ_ped ε_ARG : ℚ) (I : RatInterval) :
    decideArgConfidenceSetRejectionRat α Δ_ARG Δ_ped ε_ARG I = true ↔
      0 ≤ Δ_ARG ∧ 0 ≤ Δ_ped ∧ 0 ≤ ε_ARG ∧ 0 < α ∧
        totalArgBudgetRat Δ_ARG Δ_ped ε_ARG < α ∧
        1 / (α - totalArgBudgetRat Δ_ARG Δ_ped ε_ARG) ≤ I.lo := by
  unfold decideArgConfidenceSetRejectionRat
  rw [Bool.and_eq_true, decide_eq_true_eq, decideConfidenceSetRejectionRatChecked_eq_true_iff]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, ⟨_, hα, hbud, hlo⟩⟩
    exact ⟨h1, h2, h3, hα, hbud, hlo⟩
  · rintro ⟨h1, h2, h3, hα, hbud, hlo⟩
    have hsum : 0 ≤ totalArgBudgetRat Δ_ARG Δ_ped ε_ARG := by
      unfold totalArgBudgetRat
      linarith
    exact ⟨⟨h1, h2, h3⟩, ⟨hsum, hα, hbud, hlo⟩⟩

theorem decideArgConfidenceSetRejectionRat_false_of_neg_component
    {α Δ_ARG Δ_ped ε_ARG : ℚ}
    (hneg : Δ_ARG < 0 ∨ Δ_ped < 0 ∨ ε_ARG < 0) (I : RatInterval) :
    decideArgConfidenceSetRejectionRat α Δ_ARG Δ_ped ε_ARG I = false := by
  rw [Bool.eq_false_iff, ne_eq, decideArgConfidenceSetRejectionRat_eq_true_iff]
  rintro ⟨h1, h2, h3, _, _, _⟩
  rcases hneg with h | h | h
  · exact not_le_of_gt h h1
  · exact not_le_of_gt h h2
  · exact not_le_of_gt h h3

theorem decideArgConfidenceSetRejectionRat_false_of_budget_ge_alpha
    {α Δ_ARG Δ_ped ε_ARG : ℚ}
    (hbudget : α ≤ totalArgBudgetRat Δ_ARG Δ_ped ε_ARG) (I : RatInterval) :
    decideArgConfidenceSetRejectionRat α Δ_ARG Δ_ped ε_ARG I = false := by
  rw [Bool.eq_false_iff, ne_eq, decideArgConfidenceSetRejectionRat_eq_true_iff]
  rintro ⟨_, _, _, _, hlt, _⟩
  exact not_lt_of_ge hbudget hlt

theorem computable_arg_ball_confidence_set_sound {Θ G : Type*} [Fintype G]
    (E : Θ → G → ℝ) (B : Θ → G → RatInterval)
    {P_hat P_arg P_ped P_iid : Law G} {θ : Θ}
    {α Δ_ARG Δ_ped ε_ARG : ℚ}
    (hBudget : ArgReconstructionBudget P_hat P_arg P_ped P_iid
      (ε_ARG : ℝ) (Δ_ARG : ℝ) (Δ_ped : ℝ))
    (hB : ∀ g, (B θ g).containsReal (E θ g))
    (he : ∀ g, 0 ≤ E θ g) (hmean : rejection P_iid (E θ) ≤ 1)
    (hα : 0 ≤ α) :
    1 - (α : ℝ) ≤
      probability P_hat
        (fun g => decideArgConfidenceSetMembershipRat α Δ_ARG Δ_ped ε_ARG (B θ g) = true) ∧
    probability P_hat
      (fun g => decideArgConfidenceSetRejectionRat α Δ_ARG Δ_ped ε_ARG (B θ g) = true) ≤ (α : ℝ) := by
  have hTV : totalVariation P_hat P_iid ≤ ((totalArgBudgetRat Δ_ARG Δ_ped ε_ARG : ℚ) : ℝ) := by
    have h := argReconstructionBudget_tv_le hBudget
    simpa [totalArgBudget, totalArgBudgetRat, Rat.cast_add] using h
  have hbase := computable_ball_confidence_set_checked_sound E B P_hat P_iid hB he hmean hα hTV
  have hsub :
      ∀ g, decideArgConfidenceSetRejectionRat α Δ_ARG Δ_ped ε_ARG (B θ g) = true →
        decideConfidenceSetRejectionRatChecked α (totalArgBudgetRat Δ_ARG Δ_ped ε_ARG) (B θ g) = true := by
    intro g hg
    unfold decideArgConfidenceSetRejectionRat at hg
    exact (Bool.and_eq_true _ _ |>.mp hg).2
  have hrej :
      probability P_hat
        (fun g => decideArgConfidenceSetRejectionRat α Δ_ARG Δ_ped ε_ARG (B θ g) = true) ≤ (α : ℝ) :=
    (probability_mono P_hat hsub).trans hbase.2
  have hmem_eq :
      (fun g => decideArgConfidenceSetRejectionRat α Δ_ARG Δ_ped ε_ARG (B θ g) = true) =
      (fun g => ¬ (decideArgConfidenceSetMembershipRat α Δ_ARG Δ_ped ε_ARG (B θ g) = true)) := by
    funext g
    apply propext
    unfold decideArgConfidenceSetMembershipRat
    cases decideArgConfidenceSetRejectionRat α Δ_ARG Δ_ped ε_ARG (B θ g) <;> simp
  have hcov :
      1 - (α : ℝ) ≤
        probability P_hat
          (fun g => decideArgConfidenceSetMembershipRat α Δ_ARG Δ_ped ε_ARG (B θ g) = true) := by
    rw [hmem_eq, probability_complement] at hrej
    linarith
  exact ⟨hcov, hrej⟩

theorem computable_arg_lipschitz_ball_confidence_set_sound {Θ G : Type*} [Fintype G]
    (d_G : G → G → ℝ) (hd_nonneg : ∀ g₁ g₂, 0 ≤ d_G g₁ g₂)
    (E : Θ → G → ℝ) (B : Θ → G → RatInterval)
    {P_hat P_arg P_ped P_iid : Law G} {θ : Θ}
    {α Δ_ARG Δ_ped L W1 η : ℚ}
    (hB : ∀ g, (B θ g).containsReal (E θ g))
    (he : ∀ g, 0 ≤ E θ g) (hmean : rejection P_iid (E θ) ≤ 1)
    (hLip : IsBranchLipschitz d_G (L : ℝ) (E θ))
    (htv_arg : totalVariation P_arg P_ped ≤ (Δ_ARG : ℝ))
    (htv_ped : totalVariation P_ped P_iid ≤ (Δ_ped : ℝ))
    (hW1 : HasWassersteinBound d_G P_hat P_arg (W1 : ℝ))
    (hα : 0 ≤ α) :
    1 - (α : ℝ) ≤
      probability P_hat
        (fun g => decideArgLipschitzMembershipRat α Δ_ARG Δ_ped L W1 η (B θ g) = true) ∧
    probability P_hat
      (fun g => decideArgLipschitzRejectionRat α Δ_ARG Δ_ped L W1 η (B θ g) = true) ≤
      (α : ℝ) := by
  have hrej :
      probability P_hat
        (fun g => decideArgLipschitzRejectionRat α Δ_ARG Δ_ped L W1 η (B θ g) = true) ≤
        (α : ℝ) := by
    by_cases hcond :
        0 ≤ Δ_ARG ∧ 0 ≤ Δ_ped ∧ 0 ≤ L ∧ 0 ≤ W1 ∧ 0 < η ∧ 0 < α ∧
          totalArgBudgetRat Δ_ARG Δ_ped (L * W1 / η) < α
    · rcases hcond with ⟨_, _, hL_q, hW1_q, hη_q, _, hbud_q⟩
      have hL_r : (0 : ℝ) ≤ (L : ℝ) := Rat.cast_nonneg.mpr hL_q
      have hW1_r : (0 : ℝ) ≤ (W1 : ℝ) := Rat.cast_nonneg.mpr hW1_q
      have hη_r : (0 : ℝ) < (η : ℝ) := Rat.cast_pos.mpr hη_q
      have hbud_r :
          totalArgBudget (Δ_ARG : ℝ) (Δ_ped : ℝ) ((L : ℝ) * (W1 : ℝ) / (η : ℝ)) < (α : ℝ) := by
        have hc := Rat.cast_lt (K := ℝ).mpr hbud_q
        simpa [totalArgBudget, totalArgBudgetRat, Rat.cast_add, Rat.cast_mul, Rat.cast_div] using hc
      have hsub :
          ∀ g, decideArgLipschitzRejectionRat α Δ_ARG Δ_ped L W1 η (B θ g) = true →
            1 / ((α : ℝ) - totalArgBudget (Δ_ARG : ℝ) (Δ_ped : ℝ)
              ((L : ℝ) * (W1 : ℝ) / (η : ℝ))) + (η : ℝ) ≤ E θ g := by
        intro g hg
        simp only [decideArgLipschitzRejectionRat, decide_eq_true_eq] at hg
        have hlo_r :
            1 / ((α : ℝ) - totalArgBudget (Δ_ARG : ℝ) (Δ_ped : ℝ)
              ((L : ℝ) * (W1 : ℝ) / (η : ℝ))) + (η : ℝ) ≤ ((B θ g).lo : ℝ) := by
          have hc := Rat.cast_le (K := ℝ).mpr hg.2.2.2.2.2.2.2
          simpa [totalArgBudget, totalArgBudgetRat, Rat.cast_add, Rat.cast_sub,
            Rat.cast_mul, Rat.cast_div, Rat.cast_one] using hc
        exact hlo_r.trans (hB g).1
      exact (probability_mono P_hat hsub).trans
        (arg_reconstruction_lipschitz_evalue_sound d_G (E θ) he hmean hLip hL_r hd_nonneg
          htv_arg htv_ped hW1 hW1_r hη_r hbud_r)
    · have hzero :
          probability P_hat
            (fun g => decideArgLipschitzRejectionRat α Δ_ARG Δ_ped L W1 η (B θ g) = true) = 0 := by
        classical
        unfold probability
        apply Finset.sum_eq_zero
        intro g _
        have hf : decideArgLipschitzRejectionRat α Δ_ARG Δ_ped L W1 η (B θ g) = false := by
          unfold decideArgLipschitzRejectionRat
          rw [Bool.eq_false_iff, ne_eq, decide_eq_true_eq]
          intro h
          exact hcond ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
            h.2.2.2.2.2.2.1⟩
        simp [hf]
      have hα_r : (0 : ℝ) ≤ (α : ℝ) := Rat.cast_nonneg.mpr hα
      linarith
  have hmem_eq :
      (fun g => decideArgLipschitzRejectionRat α Δ_ARG Δ_ped L W1 η (B θ g) = true) =
      (fun g => ¬ (decideArgLipschitzMembershipRat α Δ_ARG Δ_ped L W1 η (B θ g) = true)) := by
    funext g
    apply propext
    unfold decideArgLipschitzMembershipRat
    cases decideArgLipschitzRejectionRat α Δ_ARG Δ_ped L W1 η (B θ g) <;> simp
  have hcov :
      1 - (α : ℝ) ≤
        probability P_hat
          (fun g => decideArgLipschitzMembershipRat α Δ_ARG Δ_ped L W1 η (B θ g) = true) := by
    rw [hmem_eq, probability_complement] at hrej
    linarith
  exact ⟨hcov, hrej⟩

end ComputableArgBallCert

section KernelVerifiedWitnesses

theorem witness_arg_posterior_confidence_set_certified :
    decideArgConfidenceSetRejectionRat (1 / 20) (1 / 200) (1 / 200) (1 / 100)
      (evalBettingWealthRat
        [ (1 / 2, ⟨5 / 2, 27 / 10, by norm_num⟩),
          (1 / 2, ⟨5 / 2, 27 / 10, by norm_num⟩),
          (1 / 2, ⟨5 / 2, 27 / 10, by norm_num⟩),
          (1 / 2, ⟨5 / 2, 27 / 10, by norm_num⟩),
          (1 / 2, ⟨5 / 2, 27 / 10, by norm_num⟩) ]) = true := by
  decide +kernel

theorem witness_arg_posterior_grid_certified :
    filterArgPossibilityGridRat [0, 1, 2]
      (fun k =>
        if k = 0 then ⟨35, 37, by norm_num⟩
        else if k = 1 then ⟨10, 12, by norm_num⟩
        else ⟨30, 32, by norm_num⟩)
      (1 / 20) (1 / 200) (1 / 200) (1 / 100) = [1, 2] := by
  decide +kernel

theorem witness_arg_posterior_uninformative_abstains :
    decideArgConfidenceSetRejectionRat (1 / 20) (1 / 50) (1 / 50) (1 / 50)
      (RatInterval.point 1000) = false := by
  decide +kernel

theorem witness_arg_posterior_neg_budget_abstains :
    decideArgConfidenceSetRejectionRat (1 / 20) (-(1 / 100)) (1 / 50) (1 / 50)
      (RatInterval.point 1000) = false := by
  decide +kernel

theorem witness_arg_lipschitz_ball_certified :
    decideArgLipschitzRejectionRat (1 / 20) (1 / 200) (1 / 200) 2 (1 / 100) 2
      ⟨40, 42, by norm_num⟩ = true := by
  decide +kernel

end KernelVerifiedWitnesses

end Rhone.Statistics.ARG.PosteriorUncertainty
