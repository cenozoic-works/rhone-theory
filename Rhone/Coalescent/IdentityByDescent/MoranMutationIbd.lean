/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.Moran.Ibd
public import Rhone.Coalescent.IdentityByDescent.CanningsMutationIbd

/-! # Founder-label IBD for two mutation conventions in the finite Moran event -/

@[expose] public section
noncomputable section
namespace Rhone.MarkovChain.MoranMutationIbd

open Finset EffectiveSize MoranIbd
open Rhone.Coalescent.CanningsMutationIbd (mutationMass mutatedLabels fresh_label_pair_iff)

variable {M : ℕ} {A : Type*} [DecidableEq A]

/-- Site-dependent independent mutation flags, with `r i` the retention
probability at physical position `i`. -/
def maskMass (r : Fin M → ℝ) (flags : Fin M → Bool) : ℝ :=
  ∏ i, mutationMass (1 - r i) (flags i)

theorem maskMass_sum (r : Fin M → ℝ) : ∑ flags : Fin M → Bool, maskMass r flags = 1 := by
  unfold maskMass
  rw [← Fintype.prod_sum]
  have h (i : Fin M) : ∑ b : Bool, mutationMass (1 - r i) b = 1 := by
    simp [mutationMass]
  simp only [h, prod_const_one]

theorem maskMass_nonneg (r : Fin M → ℝ) (h₀ : ∀ i, 0 ≤ r i) (h₁ : ∀ i, r i ≤ 1)
    (flags : Fin M → Bool) : 0 ≤ maskMass r flags := by
  apply prod_nonneg
  intro i _
  cases h : flags i
  · simpa [mutationMass, h] using h₀ i
  · simpa [mutationMass, h] using sub_nonneg.mpr (h₁ i)

theorem pair_retained (r : Fin M → ℝ) (x y : Fin M) (hxy : x ≠ y) :
    (∑ f : Fin M → Bool, if f x = false ∧ f y = false then maskMass r f else 0) = r x * r y := by
  let restricted (i : Fin M) (b : Bool) :=
    if (i = x ∨ i = y) ∧ b = true then 0 else mutationMass (1 - r i) b
  have hterm (f : Fin M → Bool) :
      (if f x = false ∧ f y = false then maskMass r f else 0) =
        ∏ i, restricted i (f i) := by
    by_cases h : f x = false ∧ f y = false
    · rw [ite_eq_left h]
      unfold maskMass
      apply prod_congr rfl
      intro i _
      by_cases hx : i = x
      · subst i
        simp [restricted, h.1]
      · by_cases hy : i = y
        · subst i
          simp [restricted, h.2]
        · simp [restricted, hx, hy]
    · rw [ite_eq_right h]
      by_cases hx : f x = true
      · exact (prod_eq_zero (mem_univ x) (by simp [restricted, hx])).symm
      · have hy : f y = true := by
          have hx' := Bool.eq_false_of_not_eq_true hx
          cases hy : f y <;> simp_all
        exact (prod_eq_zero (mem_univ y) (by simp [restricted, hy])).symm
  simp_rw [hterm]
  rw [← Fintype.prod_sum]
  have hfactor (i : Fin M) : (∑ b : Bool, restricted i b) =
      (if i = x then r x else 1) * (if i = y then r y else 1) := by
    by_cases hx : i = x
    · subst i
      simp [restricted, mutationMass, hxy]
    · by_cases hy : i = y
      · subst i
        simp [restricted, mutationMass, hx]
      · simp [restricted, mutationMass, hx, hy]
  simp only [hfactor, prod_mul_distrib, prod_ite_eq', mem_univ, ite_true]

def siteRetention (a b : ℝ) (death site : Fin M) : ℝ := if site = death then a else b

/-- The actual event outcomes, retained in the old-label summand or given a
fresh label unique to each physical position. -/
def labelledEvent (g : Fin M → A) (death parent : Fin M) (flags : Fin M → Bool) :
    Fin M → A ⊕ Fin M := mutatedLabels (replaceCopy g death parent) flags

/-- Pairs use the same ordered distinct-copy sampling law as the neutral
Moran theorem. All physical parent, death and independent mutation outcomes
are averaged explicitly. -/
def nextIbd (g : Fin M → A) (a b : ℝ) : ℝ :=
  ∑ ab : Fin M × Fin M, distinctCopyPairMass M ab *
    ((∑ d : Fin M, ∑ p : Fin M, (1 / (M : ℝ)) *
      ∑ f : Fin M → Bool, maskMass (siteRetention a b d) f *
        same (labelledEvent g d p f ab.1) (labelledEvent g d p f ab.2)) / (M : ℝ))

theorem event_pair_eq (g : Fin M → A) (r : Fin M → ℝ) (d p x y : Fin M) (hxy : x ≠ y) :
    (∑ f : Fin M → Bool, maskMass r f *
      same (labelledEvent g d p f x) (labelledEvent g d p f y)) =
      (r x * r y) * same (replaceCopy g d p x) (replaceCopy g d p y) := by
  have hterm (f : Fin M → Bool) :
      maskMass r f * same (labelledEvent g d p f x) (labelledEvent g d p f y) =
        (if f x = false ∧ f y = false then maskMass r f else 0) *
          same (replaceCopy g d p x) (replaceCopy g d p y) := by
    by_cases h : f x = false ∧ f y = false <;>
      simp [same, labelledEvent, fresh_label_pair_iff _ _ hxy, h]
  simp_rw [hterm]
  rw [← sum_mul, pair_retained r x y hxy]

private theorem uniform_sum (hM : 2 ≤ M) : (∑ _ : Fin M, 1 / (M : ℝ)) = 1 := by
  have hM0 : (M : ℝ) ≠ 0 := by positivity
  simp [div_eq_mul_inv, mul_inv_cancel₀ hM0]

private theorem site_term (a b : ℝ) {d x y : Fin M} (hxy : x ≠ y) :
    siteRetention a b d x * siteRetention a b d y =
      a * b + (b^2 - a * b) * (if d ≠ x ∧ d ≠ y then 1 else 0) := by
  by_cases hx : d = x
  · subst d
    simp [siteRetention, hxy, Ne.symm hxy]
  · by_cases hy : d = y
    · subst d
      simp [siteRetention, hx, Ne.symm hx]
      ring
    · simp [siteRetention, hx, hy, Ne.symm hx, Ne.symm hy]
      ring

private theorem resident_death_sum (x y : Fin M) (hxy : x ≠ y) :
    (∑ d : Fin M, if d ≠ x ∧ d ≠ y then (1 : ℝ) else 0) = (M : ℝ) - 2 := by
  have h (d : Fin M) :
      (if d ≠ x ∧ d ≠ y then (1 : ℝ) else 0) =
        1 - (if d = x then 1 else 0) - (if d = y then 1 else 0) := by
    by_cases hx : d = x
    · subst d
      simp [hxy]
    · by_cases hy : d = y <;> simp [hx, hy, Ne.symm hxy]
  simp_rw [h, sum_sub_distrib]
  simp
  ring

private theorem pair_split (hM : 2 ≤ M) (g : Fin M → A) (a b : ℝ) (x y : Fin M)
    (hxy : x ≠ y) :
    ((∑ d : Fin M, ∑ p : Fin M, (1 / (M : ℝ)) *
      ∑ f : Fin M → Bool, maskMass (siteRetention a b d) f *
        same (labelledEvent g d p f x) (labelledEvent g d p f y)) / (M : ℝ)) =
      a * b * pairIbd g (fun _ => 1 / (M : ℝ)) x y +
      (b^2 - a * b) * (1 - 2 / (M : ℝ)) * same (g x) (g y) := by
  have hM0 : (M : ℝ) ≠ 0 := by positivity
  have hterm (d p : Fin M) :
      (1 / (M : ℝ)) *
        ((siteRetention a b d x * siteRetention a b d y) *
          same (replaceCopy g d p x) (replaceCopy g d p y)) =
      a * b * ((1 / (M : ℝ)) * same (replaceCopy g d p x) (replaceCopy g d p y)) +
        (b^2 - a * b) * ((1 / (M : ℝ)) *
          ((if d ≠ x ∧ d ≠ y then 1 else 0) * same (g x) (g y))) := by
    rw [site_term a b hxy]
    by_cases hd : d ≠ x ∧ d ≠ y
    · simp [hd, replaceCopy, Ne.symm hd.1, Ne.symm hd.2]
      ring
    · simp [hd]
      ring
  have hconstant (d : Fin M) :
      (∑ _ : Fin M, (1 / (M : ℝ)) *
        ((if d ≠ x ∧ d ≠ y then 1 else 0) * same (g x) (g y))) =
        (if d ≠ x ∧ d ≠ y then 1 else 0) * same (g x) (g y) := by
    rw [← sum_mul, uniform_sum hM, one_mul]
  have hparent (d : Fin M) :
      (∑ p : Fin M,
        (a * b * ((1 / (M : ℝ)) * same (replaceCopy g d p x) (replaceCopy g d p y)) +
        (b^2 - a * b) * ((1 / (M : ℝ)) *
          ((if d ≠ x ∧ d ≠ y then 1 else 0) * same (g x) (g y))))) =
      a * b * (∑ p : Fin M, (1 / (M : ℝ)) *
        same (replaceCopy g d p x) (replaceCopy g d p y)) +
      (b^2 - a * b) * ((if d ≠ x ∧ d ≠ y then 1 else 0) * same (g x) (g y)) := by
    rw [sum_add_distrib, ← Finset.mul_sum _ _ (a * b), ← Finset.mul_sum _ _ (b^2 - a * b),
      hconstant]
  simp_rw [event_pair_eq _ _ _ _ _ _ hxy, hterm, hparent]
  rw [sum_add_distrib, ← Finset.mul_sum _ _ (a * b), ← Finset.mul_sum _ _ (b^2 - a * b),
    ← sum_mul, resident_death_sum x y hxy]
  unfold pairIbd
  field_simp

private theorem distinct_Ibd_eq (g : Fin M → A) :
    ∑ ab : Fin M × Fin M, distinctCopyPairMass M ab * same (g ab.1) (g ab.2) =
      distinctCopyIbd M g := by
  rw [distinct_copy_ibd_pushforward]
  apply sum_congr rfl
  intro ab _
  by_cases h : g ab.1 = g ab.2 <;> simp [same, h]

/-- The untouched sampled pair needs two resident retentions. A sampled pair
containing the newborn needs one newborn and one resident retention. -/
theorem nextIbd_recursion (hM : 2 ≤ M) (g : Fin M → A) (a b : ℝ) :
    nextIbd g a b =
      b^2 * (1 - 2 / (M : ℝ)) * distinctCopyIbd M g +
      a * b * (2 / (M : ℝ)) * (1 / (M : ℝ) + (1 - 1 / (M : ℝ)) * distinctCopyIbd M g) := by
  have hpoint (ab : Fin M × Fin M) :
      distinctCopyPairMass M ab *
        ((∑ d : Fin M, ∑ p : Fin M, (1 / (M : ℝ)) *
          ∑ f : Fin M → Bool, maskMass (siteRetention a b d) f *
            same (labelledEvent g d p f ab.1) (labelledEvent g d p f ab.2)) / (M : ℝ)) =
      a * b * (distinctCopyPairMass M ab * pairIbd g (fun _ => 1 / (M : ℝ)) ab.1 ab.2) +
        ((b^2 - a * b) * (1 - 2 / (M : ℝ))) *
          (distinctCopyPairMass M ab * same (g ab.1) (g ab.2)) := by
    by_cases hd : ab.1 = ab.2
    · simp [distinctCopyPairMass, hd]
    · rw [pair_split hM g a b _ _ hd]
      ring
  unfold nextIbd
  simp_rw [hpoint, sum_add_distrib, ← mul_sum]
  rw [distinct_Ibd_eq]
  change a * b * nextDistinctCopyIbd g (fun _ => 1 / (M : ℝ)) + _ = _
  rw [moran_one_replacement_ibd hM, offspring_copy_ibd_recursion _ hM]
  ring


/-- Residents are retained and only the newborn mutates. -/
def birthOnly (g : Fin M → A) (u : ℝ) : ℝ := nextIbd g (1 - u) 1

/-- Each copy mutates independently after reproduction. -/
def allCopies (g : Fin M → A) (u : ℝ) : ℝ := nextIbd g (1 - u) (1 - u)

theorem birthOnly_recursion (hM : 2 ≤ M) (g : Fin M → A) (u : ℝ) :
    birthOnly g u = (1 - 2 / (M : ℝ)) * distinctCopyIbd M g +
      (2 / (M : ℝ)) * (1 - u) * (1 / (M : ℝ) + (1 - 1 / (M : ℝ)) * distinctCopyIbd M g) := by
  rw [birthOnly, nextIbd_recursion hM]
  ring

theorem allCopies_recursion (hM : 2 ≤ M) (g : Fin M → A) (u : ℝ) :
    allCopies g u = (1 - u)^2 * (2 / (M : ℝ)^2 +
      (1 - 2 / (M : ℝ)^2) * distinctCopyIbd M g) := by
  have hM0 : (M : ℝ) ≠ 0 := by positivity
  rw [allCopies, nextIbd_recursion hM]
  field_simp
  ring

theorem difference (hM : 2 ≤ M) (g : Fin M → A) (u : ℝ) :
    birthOnly g u - allCopies g u =
      (u * (2 - u)) * ((1 - 2 / (M : ℝ)) * distinctCopyIbd M g) +
      (u * (1 - u)) * ((2 / (M : ℝ)) *
        (1 / (M : ℝ) + (1 - 1 / (M : ℝ)) * distinctCopyIbd M g)) := by
  rw [birthOnly, allCopies, nextIbd_recursion hM, nextIbd_recursion hM]
  ring

private theorem ibd_nonneg (g : Fin M → A) : 0 ≤ distinctCopyIbd M g := by
  apply sum_nonneg
  intro x _
  split_ifs <;> positivity

/-- Birth-only mutation gives strictly higher IBD for all strictly interior
mutation probabilities and every founder labeling. -/
theorem birthOnly_gt_allCopies (hM : 2 ≤ M) (g : Fin M → A) {u : ℝ}
    (hu : 0 < u) (hu' : u < 1) : allCopies g u < birthOnly g u := by
  have hM' : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hMpos : 0 < (M : ℝ) := by positivity
  have hF := ibd_nonneg g
  have htwo : 0 ≤ 1 - 2 / (M : ℝ) := sub_nonneg.mpr ((div_le_one hMpos).mpr hM')
  have hone : 0 ≤ 1 - 1 / (M : ℝ) := sub_nonneg.mpr ((div_le_one hMpos).mpr (by linarith))
  apply sub_pos.mp
  rw [difference hM]
  exact add_pos_of_nonneg_of_pos
    (mul_nonneg (mul_nonneg hu.le (by linarith)) (mul_nonneg htwo hF))
    (mul_pos (mul_pos hu (sub_pos.mpr hu'))
      (mul_pos (by positivity) (add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg hone hF))))

theorem at_zero (hM : 2 ≤ M) (g : Fin M → A) :
    birthOnly g 0 = nextDistinctCopyIbd g (fun _ => 1 / (M : ℝ)) ∧
    allCopies g 0 = nextDistinctCopyIbd g (fun _ => 1 / (M : ℝ)) := by
  rw [birthOnly, allCopies, sub_zero, nextIbd_recursion hM, moran_one_replacement_ibd hM,
    offspring_copy_ibd_recursion _ hM]
  simp only [one_pow, one_mul]
  exact ⟨True.intro, True.intro⟩

theorem at_one (hM : 2 ≤ M) (g : Fin M → A) :
    birthOnly g 1 = (1 - 2 / (M : ℝ)) * distinctCopyIbd M g ∧ allCopies g 1 = 0 := by
  rw [birthOnly_recursion hM, allCopies_recursion hM]
  norm_num

theorem at_one_agreement_iff (hM : 2 ≤ M) (g : Fin M → A) :
    birthOnly g 1 = allCopies g 1 ↔ M = 2 ∨ distinctCopyIbd M g = 0 := by
  rw [(at_one hM g).1, (at_one hM g).2, mul_eq_zero]
  have hM0 : (M : ℝ) ≠ 0 := by positivity
  have h : 1 - 2 / (M : ℝ) = 0 ↔ M = 2 := by
    constructor
    · intro h
      field_simp at h
      exact_mod_cast (show (M : ℝ) = 2 by linarith)
    · intro h
      subst M
      norm_num
  rw [h]

end Rhone.MarkovChain.MoranMutationIbd
