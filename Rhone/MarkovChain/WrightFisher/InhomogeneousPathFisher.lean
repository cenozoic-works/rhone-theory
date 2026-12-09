/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module
public import Rhone.Probability.Fisher.ChainRule
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
/-! # Fisher information in inhomogeneous finite-state paths -/

@[expose] public section
namespace Rhone.MarkovChain.Inhomogeneous
open Rhone.Probability.FiniteDivergence Rhone.Probability.Fisher
open scoped BigOperators

def Path (S : ℕ → Type) (t : ℕ) : ℕ → Type
  | 0 => PUnit
  | n + 1 => S (t + 1) × Path S (t + 1) n

instance pathFintype (S : ℕ → Type) [∀ t, Fintype (S t)] (t : ℕ) :
    (n : ℕ) → Fintype (Path S t n)
  | 0 => inferInstanceAs (Fintype PUnit)
  | n + 1 => @instFintypeProd (S (t + 1)) (Path S (t + 1) n)
      inferInstance (pathFintype S (t + 1) n)

noncomputable def pathLaw {S : ℕ → Type} [∀ t, Fintype (S t)]
    (K : ℝ → (t : ℕ) → S t → FiniteLaw (S (t + 1))) (θ : ℝ) (t : ℕ) :
    (n : ℕ) → S t → FiniteLaw (Path S t n)
  | 0, _ =>
    { mass := fun _ => 1, nonneg := fun _ => zero_le_one,
      total := by change (∑ _ : PUnit, (1 : ℝ)) = 1; simp }
  | n + 1, x => jointLaw (K θ t x) (fun y => pathLaw K θ (t + 1) n y)

noncomputable def pathScore {S : ℕ → Type} [∀ t, Fintype (S t)]
    (K : ℝ → (t : ℕ) → S t → FiniteLaw (S (t + 1))) (θ : ℝ) (t : ℕ) :
    (n : ℕ) → (x : S t) → Path S t n → ℝ
  | 0, _, _ => 0
  | n + 1, x, ω => deriv (fun s => (K s t x).mass ω.1) θ / (K θ t x).mass ω.1 +
      pathScore K θ (t + 1) n ω.1 ω.2

noncomputable def pathFisherInformation {S : ℕ → Type} [∀ t, Fintype (S t)]
    (K : ℝ → (t : ℕ) → S t → FiniteLaw (S (t + 1))) (θ : ℝ)
    (t n : ℕ) (x : S t) : ℝ :=
  fisherScore (fun s ω => (pathLaw K s t n x).mass ω) θ

noncomputable def rowInformationReward {S : ℕ → Type} [∀ t, Fintype (S t)]
    (K : ℝ → (t : ℕ) → S t → FiniteLaw (S (t + 1))) (θ : ℝ) (t : ℕ) :
    (n : ℕ) → (x : S t) → Path S t n → ℝ
  | 0, _, _ => 0
  | n + 1, x, ω => fisherScore (fun s y => (K s t x).mass y) θ +
      rowInformationReward K θ (t + 1) n ω.1 ω.2

theorem hasDerivAt_pathLaw_mass
    {S : ℕ → Type} [∀ t, Fintype (S t)]
    (K : ℝ → (t : ℕ) → S t → FiniteLaw (S (t + 1))) (θ : ℝ)
    (hd : ∀ t x y, DifferentiableAt ℝ (fun s => (K s t x).mass y) θ)
    (t n : ℕ) (x : S t) (ω : Path S t n) :
    HasDerivAt (fun s => (pathLaw K s t n x).mass ω)
      ((pathLaw K θ t n x).mass ω * pathScore K θ t n x ω) θ := by
  induction n generalizing t with
  | zero =>
    change HasDerivAt (fun _ : ℝ => (1 : ℝ)) (1 * 0) θ
    simpa using hasDerivAt_const θ (1 : ℝ)
  | succ n ih =>
    have hrow : (K θ t x).mass ω.1 *
        (deriv (fun s => (K s t x).mass ω.1) θ / (K θ t x).mass ω.1) =
        deriv (fun s => (K s t x).mass ω.1) θ := by
      by_cases hz : (K θ t x).mass ω.1 = 0
      · have hm : IsLocalMin (fun s => (K s t x).mass ω.1) θ :=
          Filter.Eventually.of_forall fun s => by simpa [hz] using (K s t x).nonneg ω.1
        simp [hz, hm.deriv_eq_zero]
      · field_simp [hz]
    convert! (hd t x ω.1).hasDerivAt.mul (ih (t + 1) ω.1 ω.2) using 1
    dsimp [pathLaw, jointLaw, pathScore]
    linear_combination (pathLaw K θ (t + 1) n ω.1).mass ω.2 * hrow

theorem hasDerivAt_log_pathLaw_mass
    {S : ℕ → Type} [∀ t, Fintype (S t)]
    (K : ℝ → (t : ℕ) → S t → FiniteLaw (S (t + 1))) (θ : ℝ)
    (hd : ∀ t x y, DifferentiableAt ℝ (fun s => (K s t x).mass y) θ)
    (t n : ℕ) (x : S t) (ω : Path S t n)
    (hω : 0 < (pathLaw K θ t n x).mass ω) :
    HasDerivAt (fun s => Real.log ((pathLaw K s t n x).mass ω))
      (pathScore K θ t n x ω) θ := by
  convert (hasDerivAt_pathLaw_mass K θ hd t n x ω).log hω.ne' using 1
  exact (mul_div_cancel_left₀ _ hω.ne').symm

theorem sum_pathScore
    {S : ℕ → Type} [∀ t, Fintype (S t)]
    (K : ℝ → (t : ℕ) → S t → FiniteLaw (S (t + 1))) (θ : ℝ)
    (hd : ∀ t x y, DifferentiableAt ℝ (fun s => (K s t x).mass y) θ) (t n : ℕ) (x : S t) :
    (∑ ω : Path S t n, (pathLaw K θ t n x).mass ω * pathScore K θ t n x ω) = 0 := by
  have h := HasDerivAt.fun_sum (u := Finset.univ)
    (fun ω _ => hasDerivAt_pathLaw_mass K θ hd t n x ω)
  have he : (fun s => ∑ ω, (pathLaw K s t n x).mass ω) = fun _ : ℝ => 1 :=
    funext fun s => (pathLaw K s t n x).total
  rw [he] at h
  exact h.unique (hasDerivAt_const θ (1 : ℝ))

theorem pathFisherInformation_eq_score
    {S : ℕ → Type} [∀ t, Fintype (S t)]
    (K : ℝ → (t : ℕ) → S t → FiniteLaw (S (t + 1))) (θ : ℝ)
    (hd : ∀ t x y, DifferentiableAt ℝ (fun s => (K s t x).mass y) θ) (t n : ℕ) (x : S t) :
    pathFisherInformation K θ t n x =
      ∑ ω : Path S t n, (pathLaw K θ t n x).mass ω * (pathScore K θ t n x ω) ^ 2 := by
  classical
  unfold pathFisherInformation fisherScore
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [(hasDerivAt_pathLaw_mass K θ hd t n x ω).deriv]
  by_cases hz : (pathLaw K θ t n x).mass ω = 0
  · simp [hz]
  · field_simp [hz]

theorem pathFisherInformation_succ
    {S : ℕ → Type} [∀ t, Fintype (S t)]
    (K : ℝ → (t : ℕ) → S t → FiniteLaw (S (t + 1))) (θ : ℝ)
    (hd : ∀ t x y, DifferentiableAt ℝ (fun s => (K s t x).mass y) θ) (t n : ℕ) (x : S t) :
    pathFisherInformation K θ t (n + 1) x =
      fisherScore (fun s y => (K s t x).mass y) θ +
      ∑ y : S (t + 1), (K θ t x).mass y * pathFisherInformation K θ (t + 1) n y := by
  simpa only [pathFisherInformation, pathLaw] using!
    fisherScore_jointLaw (fun s => K s t x)
      (fun s y => pathLaw K s (t + 1) n y) θ
      (fun y => hd t x y)
      (fun y ω => (hasDerivAt_pathLaw_mass K θ hd (t + 1) n y ω).differentiableAt)

theorem pathFisherInformation_eq_expected_rows
    {S : ℕ → Type} [∀ t, Fintype (S t)]
    (K : ℝ → (t : ℕ) → S t → FiniteLaw (S (t + 1))) (θ : ℝ)
    (hd : ∀ t x y, DifferentiableAt ℝ (fun s => (K s t x).mass y) θ) (t n : ℕ) (x : S t) :
    pathFisherInformation K θ t n x =
      ∑ ω : Path S t n, (pathLaw K θ t n x).mass ω * rowInformationReward K θ t n x ω := by
  classical
  induction n generalizing t with
  | zero => simp [pathFisherInformation, pathLaw, rowInformationReward, fisherScore]
  | succ n ih =>
    rw [pathFisherInformation_succ K θ hd]
    change _ = ∑ ω : S (t + 1) × Path S (t + 1) n,
      ((K θ t x).mass ω.1 * (pathLaw K θ (t + 1) n ω.1).mass ω.2) *
        (fisherScore (fun s y => (K s t x).mass y) θ +
          rowInformationReward K θ (t + 1) n ω.1 ω.2)
    rw [Fintype.sum_prod_type]
    simp_rw [mul_add, Finset.sum_add_distrib]
    have hn (y : S (t + 1)) :
        (∑ ω : Path S (t + 1) n, (K θ t x).mass y *
          (pathLaw K θ (t + 1) n y).mass ω *
            fisherScore (fun s z => (K s t x).mass z) θ) =
          (K θ t x).mass y * fisherScore (fun s z => (K s t x).mass z) θ := by
      simp_rw [mul_right_comm _ _ (fisherScore _ _)]
      rw [← Finset.mul_sum, (pathLaw K θ (t + 1) n y).total, mul_one]
    simp_rw [hn, mul_assoc, ← Finset.mul_sum, ← ih]
    rw [← Finset.sum_mul, (K θ t x).total, one_mul]

end Rhone.MarkovChain.Inhomogeneous
