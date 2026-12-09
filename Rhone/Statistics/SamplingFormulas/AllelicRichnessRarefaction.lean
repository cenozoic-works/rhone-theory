/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Probability.FiniteDivergence.Basic
public import Mathlib.Data.Finset.Powerset

/-!
# Allelic richness in a random subsample without replacement

Source: hurlbert1971, p. 581; heck_vanbelle_simberloff1975; el_mousadik_petit1996. -/

@[expose] public section

namespace Rhone.Statistics.AllelicRichnessRarefaction

open Finset Rhone.Probability.FiniteDivergence

variable {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

noncomputable def subsetLaw (roster : Finset I) (m : ℕ) (hm : m ≤ roster.card) : FiniteLaw (Finset I) where
  mass s := if s ∈ roster.powersetCard m then ((roster.card.choose m : ℝ))⁻¹ else 0
  nonneg s := by split <;> positivity
  total := by
    have h : (roster.card.choose m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hm).ne'
    rw [sum_ite_mem_eq]
    simp [card_powersetCard, h]

noncomputable def subsetMean (roster : Finset I) (m : ℕ) (hm : m ≤ roster.card)
    (f : Finset I → ℝ) : ℝ := ∑ s, (subsetLaw roster m hm).mass s * f s

def alleleCount (roster : Finset I) (y : I → A) (a : A) := (roster.filter fun i => y i = a).card

def absent (s : Finset I) (y : I → A) (a : A) : ℝ := if a ∈ s.image y then 0 else 1

omit [Fintype A] in
theorem mean_absent (roster : Finset I) (m : ℕ) (hm : m ≤ roster.card) (y : I → A) (a : A) :
    subsetMean roster m hm (fun s => absent s y a) =
      ((roster.card - alleleCount roster y a).choose m : ℝ) / roster.card.choose m := by
  classical
  let left := roster.filter (fun i => y i ≠ a)
  have hl : left.card = roster.card - alleleCount roster y a := by
    have h := card_filter_add_card_filter_not (s := roster) (p := fun i => y i = a)
    change _ = roster.card - (roster.filter fun i => y i = a).card
    dsimp [left]
    omega
  have hmem (s : Finset I) : s ∈ left.powersetCard m ↔ s ∈ roster.powersetCard m ∧ a ∉ s.image y := by
    simp only [mem_powersetCard, left, subset_iff, mem_filter, mem_image]
    grind
  have e (s : Finset I) : (subsetLaw roster m hm).mass s * absent s y a =
      if s ∈ left.powersetCard m then ((roster.card.choose m : ℝ))⁻¹ else 0 := by
    by_cases hs : s ∈ roster.powersetCard m <;> by_cases ha : a ∈ s.image y <;>
      simp [subsetLaw,absent,hmem,hs,ha,-mem_powersetCard]
  simp only [subsetMean,e,sum_ite_mem_eq,sum_const,nsmul_eq_mul,card_powersetCard,hl,div_eq_mul_inv]

omit [Fintype I] [DecidableEq I] in
theorem richness_eq (s : Finset I) (y : I → A) :
    ((s.image y).card : ℝ) = ∑ a : A, (1-absent s y a) := by
  have h (a : A) : 1-absent s y a = if a ∈ s.image y then (1 : ℝ) else 0 := by
    by_cases ha : a ∈ s.image y <;> simp [absent,ha]
  simp only [h,sum_ite_mem_eq,sum_const,nsmul_eq_mul,mul_one]

theorem expected_allelic_richness (roster : Finset I) (m : ℕ) (hm : m ≤ roster.card) (y : I → A) :
    subsetMean roster m hm (fun s => ((s.image y).card : ℝ)) =
      ∑ a : A, (1-((roster.card - alleleCount roster y a).choose m : ℝ)/roster.card.choose m) := by
  simp_rw [subsetMean, richness_eq, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  simp_rw [mul_sub, mul_one, sum_sub_distrib, (subsetLaw roster m hm).total]
  exact congrArg (fun t => 1-t) (mean_absent roster m hm y a)

omit [Fintype A] in
theorem mean_absent_pair (roster : Finset I) (m : ℕ) (hm : m ≤ roster.card) (y : I → A) (a b : A) :
    subsetMean roster m hm (fun s => absent s y a * absent s y b) =
      ((roster.card - alleleCount roster (fun i => decide (y i = a ∨ y i = b)) true).choose m : ℝ) /
        roster.card.choose m := by
  let tag := fun i => decide (y i = a ∨ y i = b)
  have h (s : Finset I) : true ∈ s.image tag ↔ a ∈ s.image y ∨ b ∈ s.image y := by
    simp only [mem_image,tag,decide_eq_true_eq]
    grind
  have ex (s : Finset I) : absent s y a * absent s y b = absent s tag true := by
    by_cases ha : a ∈ s.image y <;> by_cases hb : b ∈ s.image y <;> simp [absent,h,ha,hb]
  simp_rw [ex]
  exact mean_absent roster m hm tag true

noncomputable def missRate (roster : Finset I) (m : ℕ) (y : I → A) (a : A) : ℝ :=
  ((roster.card-alleleCount roster y a).choose m : ℝ)/roster.card.choose m

theorem variance_allelic_richness (roster : Finset I) (m : ℕ) (hm : m ≤ roster.card) (y : I → A) :
    subsetMean roster m hm (fun s => (((s.image y).card : ℝ) -
      subsetMean roster m hm (fun t => ((t.image y).card : ℝ)))^2) =
    ∑ a : A, ∑ b : A, (missRate roster m (fun i => decide (y i = a ∨ y i = b)) true -
      missRate roster m y a * missRate roster m y b) := by
  let q := missRate roster m y
  let H := fun (s : Finset I) (a : A) => q a - absent s y a
  have diff (s : Finset I) : ((s.image y).card : ℝ) - subsetMean roster m hm
      (fun t => ((t.image y).card : ℝ)) = ∑ a, H s a := by
    rw [richness_eq,expected_allelic_richness,← sum_sub_distrib]
    apply sum_congr rfl
    intro a _
    dsimp [H,q,missRate]
    ring
  have prod (s : Finset I) (a b : A) : H s a * H s b =
      absent s y a * absent s y b - q a * absent s y b - q b * absent s y a + q a*q b := by
    dsimp [H]
    ring
  have av (a b : A) :
      subsetMean roster m hm (fun s => H s a * H s b) =
        missRate roster m (fun i => decide (y i = a ∨ y i = b)) true - q a*q b := by
    let μ := subsetLaw roster m hm
    have e (s : Finset I) : μ.mass s * (H s a * H s b) =
        μ.mass s*(absent s y a*absent s y b) - q a*(μ.mass s*absent s y b) -
        q b*(μ.mass s*absent s y a) + μ.mass s*(q a*q b) := by rw [prod]; ring
    change (∑ s, μ.mass s * (H s a * H s b)) = _
    simp_rw [e, sum_add_distrib,sum_sub_distrib,← mul_sum, ← sum_mul]
    have hab := mean_absent_pair roster m hm y a b
    have ha := mean_absent roster m hm y a
    have hb := mean_absent roster m hm y b
    change (∑ s, μ.mass s * (absent s y a*absent s y b)) = _ at hab
    change (∑ s, μ.mass s * absent s y a) = q a at ha
    change (∑ s, μ.mass s * absent s y b) = q b at hb
    rw [hab,ha,hb,μ.total]
    dsimp [missRate]
    ring
  simp_rw [diff,pow_two,sum_mul,mul_sum]
  unfold subsetMean
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  exact sum_congr rfl fun b _ => av a b

end Rhone.Statistics.AllelicRichnessRarefaction
