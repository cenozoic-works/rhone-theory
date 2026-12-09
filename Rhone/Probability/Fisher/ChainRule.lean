/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Probability.Fisher.DataProcessing

/-! # Fisher information chain rule for finite conditional laws -/

@[expose] public section

namespace Rhone.Probability.Fisher

open Rhone.Probability.FiniteDivergence

variable {α β : Type*} [Fintype α] [Fintype β]

noncomputable def jointLaw (p : FiniteLaw α) (K : α → FiniteLaw β) : FiniteLaw (α × β) :=
  { mass := fun z => p.mass z.1 * (K z.1).mass z.2
    nonneg := fun z => mul_nonneg (p.nonneg z.1) ((K z.1).nonneg z.2)
    total := by
      classical
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, (K _).total, mul_one]
      exact p.total }

theorem fisherScore_jointLaw (p : ℝ → FiniteLaw α) (K : ℝ → α → FiniteLaw β)
    (θ : ℝ)
    (hp : ∀ a, DifferentiableAt ℝ (fun t => (p t).mass a) θ)
    (hK : ∀ a b, DifferentiableAt ℝ (fun t => (K t a).mass b) θ) :
    fisherScore (fun t z => (jointLaw (p t) (K t)).mass z) θ =
      fisherScore (fun t a => (p t).mass a) θ +
        ∑ a, (p θ).mass a * fisherScore (fun t b => (K t a).mass b) θ
 := by
  classical
  have htotal (a : α) : (∑ b, deriv (fun t => (K t a).mass b) θ) = 0 := by
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun b _ => (hK a b).hasDerivAt
    have he : (fun t => ∑ b, (K t a).mass b) = fun _ : ℝ => 1 :=
      funext fun t => (K t a).total
    rw [he] at hsum
    exact hsum.unique (hasDerivAt_const θ (1 : ℝ))
  have hpoint (a : α) (b : β) :
      deriv (fun t => (jointLaw (p t) (K t)).mass (a, b)) θ ^ 2 /
          (jointLaw (p θ) (K θ)).mass (a, b) =
        (deriv (fun t => (p t).mass a) θ ^ 2 / (p θ).mass a) * (K θ a).mass b +
          2 * deriv (fun t => (p t).mass a) θ * deriv (fun t => (K t a).mass b) θ +
          (p θ).mass a * (deriv (fun t => (K t a).mass b) θ ^ 2 / (K θ a).mass b) := by
    change deriv (fun t => (p t).mass a * (K t a).mass b) θ ^ 2 /
      ((p θ).mass a * (K θ a).mass b) = _
    rw [((hp a).hasDerivAt.fun_mul (hK a b).hasDerivAt).deriv]
    by_cases hpa : (p θ).mass a = 0
    · have hm : IsLocalMin (fun t => (p t).mass a) θ :=
        Filter.Eventually.of_forall fun t => by simpa [hpa] using (p t).nonneg a
      simp [hpa, hm.deriv_eq_zero]
    · by_cases hkb : (K θ a).mass b = 0
      · have hm : IsLocalMin (fun t => (K t a).mass b) θ :=
          Filter.Eventually.of_forall fun t => by simpa [hkb] using (K t a).nonneg b
        simp [hkb, hm.deriv_eq_zero]
      · field_simp [hpa, hkb]
        ring
  unfold fisherScore
  rw [Fintype.sum_prod_type]
  simp only [hpoint, Finset.sum_add_distrib, ← Finset.mul_sum, htotal, FiniteLaw.total,
    mul_one, mul_zero, add_zero]

end Rhone.Probability.Fisher
