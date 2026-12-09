/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.ARG.ParityMoves
public import Rhone.Coalescent.ARG.SelectedPairMarkerSteps

/-! # The parity-count generator of the physical interval ARG -/

@[expose] public section

namespace Rhone.Coalescent.IntervalProcess

open Finset FiniteLaminarParity ParityCount MeasureTheory ProbabilityTheory SmcSupport
open scoped ENNReal

private theorem coalitionClass_comm (u v : CarrierTag) :
    coalitionClass u v = coalitionClass v u := by
  rcases u with ⟨u₁,u₂⟩
  rcases v with ⟨v₁,v₂⟩
  cases u₁ <;> cases u₂ <;> cases v₁ <;> cases v₂ <;> rfl

private theorem mem_oddCoalClassPairs_iff {A B : Finset ℕ} {a b : ℕ}
    (hab : a < b) (j : Fin 7) :
    (a,b) ∈ oddCoalClassPairs A B j ↔
      coalitionClass (carrierTag A B a) (carrierTag A B b) = some j := by
  by_cases ha : a ∈ A <;> by_cases hb : a ∈ B <;>
    by_cases hc : b ∈ A <;> by_cases hd : b ∈ B <;> fin_cases j <;>
    simp [ha,hb,hc,hd,hab, oddCoalClassPairs, sameOddPairs, mixedPairs,
      coalitionClass, carrierTag]

private theorem oddParityMarker_coal (x y : GenomicProbe) (z w : AugmentedState)
    (hv : Valid z.1) (i k : Fin z.1.2.2.1) (hik : i.val < k.val)
    (hw : w.2.2 = .inr (.inl (i.val,k.val))) (A B : Finset ℕ)
    (hA : ∀ a ∈ A, ancestorCarried z.1 (x.val : ℝ) a)
    (hB : ∀ b ∈ B, ancestorCarried z.1 (y.val : ℝ) b) (j : Fin 7) :
    oddParityMarker x y z w A B j =
      if coalitionClass (carrierTag A B (z.1.2.2.2 i).1)
          (carrierTag A B (z.1.2.2.2 k).1) = some j then 1 else 0 := by
  classical
  let a := (z.1.2.2.2 i).1
  let b := (z.1.2.2.2 k).1
  have hab : a ≠ b := fun h => hik.ne (congrArg Fin.val (hv.2.2.2 h))
  by_cases hj : j = 6
  · subst j
    have hc : coalitionClass (carrierTag A B a) (carrierTag A B b) ≠ some 6 := by
      generalize carrierTag A B a = t₁
      generalize carrierTag A B b = t₂
      rcases t₁ with ⟨l₁,r₁⟩
      rcases t₂ with ⟨l₂,r₂⟩
      cases l₁ <;> cases r₁ <;> cases l₂ <;> cases r₂ <;> decide
    change oddParityMarker x y z w A B 6 = if
      coalitionClass (carrierTag A B a) (carrierTag A B b) = some 6
      then (1 : ℝ≥0∞) else 0
    simp only [oddParityMarker, ite_true, hc, ite_false]
    refine Finset.sum_eq_zero fun p hp => ?_
    unfold crossSeparateMarker
    simp [hw, ancestorStep_coal_cross_eq_iff z.1 x y hv i k hik
      (hA p (mem_inter.mp hp).1) (hB p (mem_inter.mp hp).2)]
  simp only [oddParityMarker, hj, ite_false]
  let p₀ : ℕ × ℕ := (min a b, max a b)
  have hsort : p₀.1 < p₀.2 := by
    dsimp [p₀]
    omega
  have hmember : p₀ ∈ oddCoalClassPairs A B j ↔
      coalitionClass (carrierTag A B a) (carrierTag A B b) = some j := by
    rw [mem_oddCoalClassPairs_iff hsort]
    dsimp [p₀]
    rcases lt_or_gt_of_ne hab with h | h
    · rw [min_eq_left h.le, max_eq_right h.le]
    · rw [min_eq_right h.le, max_eq_left h.le, coalitionClass_comm]
  have hval (p : ℕ × ℕ) (hp : p ∈ oddCoalClassPairs A B j) :
      crossJoinMarker (oddCarrierProbe x y A p.1) (oddCarrierProbe x y A p.2) z w p.1 p.2 =
        if p = p₀ then 1 else 0 := by
    obtain ⟨h₁,h₂,hpord⟩ := oddCoalClassPairs_carried hp
    unfold crossJoinMarker
    rw [hw]
    have hcoal := ancestorStep_coal_cross_eq_iff z.1 _ _ hv i k hik
      (oddCarrierProbe_carried x y z.1 A B hA hB h₁)
      (oddCarrierProbe_carried x y z.1 A B hA hB h₂)
    have he : (p.1 = a ∧ p.2 = b) ∨ (p.1 = b ∧ p.2 = a) ↔ p = p₀ := by
      rcases p with ⟨u,v⟩
      change u < v at hpord
      rcases lt_or_gt_of_ne hab with h | h
      · simp only [p₀, min_eq_left h.le, max_eq_right h.le, Prod.mk.injEq]
        omega
      · simp only [p₀, min_eq_right h.le, max_eq_left h.le, Prod.mk.injEq]
        omega
    simp only [hcoal, hpord.ne, false_or]
    simp only [a, b] at he
    simp only [he]
  rw [sum_congr rfl hval, Finset.sum_ite_eq']
  simp only [hmember, a, b]

private theorem oddParityMarker_split (x y : GenomicProbe) (hxy : x < y) (z w : AugmentedState)
    (hv : Valid z.1) (i : Fin z.1.2.2.1) (c : ℝ)
    (hw : w.2.2 = .inr (.inr (i.val,c))) (A B : Finset ℕ)
    (hA : ∀ a ∈ A, ancestorCarried z.1 (x.val : ℝ) a)
    (hB : ∀ b ∈ B, ancestorCarried z.1 (y.val : ℝ) b) (j : Fin 7) :
    oddParityMarker x y z w A B j =
      if j = 6 ∧ (z.1.2.2.2 i).1 ∈ A ∩ B ∧ (x.val : ℝ) < c ∧ c ≤ (y.val : ℝ)
      then 1 else 0 := by
  by_cases hj : j = 6
  · subst j
    simpa only [oddParityMarker, ite_true, true_and] using
      sum_crossSeparateMarker_split x y hxy z w hv i c hw A B hA hB
  simp only [oddParityMarker, hj, ite_false, false_and]
  refine Finset.sum_eq_zero fun p hp => ?_
  obtain ⟨h₁,h₂,hpord⟩ := oddCoalClassPairs_carried hp
  let q := oddCarrierProbe x y A p.1
  let r := oddCarrierProbe x y A p.2
  have hq := oddCarrierProbe_carried x y z.1 A B hA hB h₁
  have hr := oddCarrierProbe_carried x y z.1 A B hA hB h₂
  unfold crossJoinMarker
  rw [hw]
  apply ite_eq_right
  intro he
  rcases lt_trichotomy q r with h | h | h
  · exact hpord.ne ((ancestorStep_split_cross_eq_iff z.1 q r h hv i c hq hr).mp he).1
  · change ancestorCarried z.1 (r.val : ℝ) p.2 at hr
    change ancestorStep z.1 (.inr (.inr (i.val,c))) q p.1 =
      ancestorStep z.1 (.inr (.inr (i.val,c))) r p.2 at he
    rw [← h] at hr he
    exact ancestorStep_split_ne z.1 q hv i c hq hr hpord.ne he
  · exact hpord.ne (((ancestorStep_split_cross_eq_iff z.1 r q h hv i c hr hq).mp he.symm).1.symm)

theorem oddParityCount_increment_coal (x y : GenomicProbe) (z w : AugmentedState)
    (hv : Valid z.1) (i k : Fin z.1.2.2.1) (hik : i.val < k.val)
    (hw : w.2.2 = .inr (.inl (i.val,k.val))) (A B : Finset ℕ)
    (hA : ∀ a ∈ A, ancestorCarried z.1 (x.val : ℝ) a)
    (hB : ∀ b ∈ B, ancestorCarried z.1 (y.val : ℝ) b) (f : ParityCount.State → ℝ) :
    f (fromOddIds (oddFiberValues A (ancestorStep z.1 w.2.2 x))
        (oddFiberValues B (ancestorStep z.1 w.2.2 y))) - f (fromOddIds A B) =
      ∑ j : Fin 7, (oddParityMarker x y z w A B j).toReal *
        (f (transitions (fromOddIds A B) j) - f (fromOddIds A B)) := by
  conv_lhs => rw [hw]
  rw [oddParityCount_ancestorStep_coal z.1 hv x y i k hik A B hA hB]
  simp_rw [oddParityMarker_coal x y z w hv i k hik hw A B hA hB]
  cases h : coalitionClass (carrierTag A B (z.1.2.2.2 i).1)
      (carrierTag A B (z.1.2.2.2 k).1) with
  | none => simp
  | some j =>
    simp only [Option.elim_some, Option.some.injEq]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      simp [Ne.symm hk]
    · simp

theorem oddParityCount_increment_split (x y : GenomicProbe) (hxy : x < y) (z w : AugmentedState)
    (hv : Valid z.1) (i : Fin z.1.2.2.1) (c : ℝ)
    (hw : w.2.2 = .inr (.inr (i.val,c))) (A B : Finset ℕ)
    (hA : ∀ a ∈ A, ancestorCarried z.1 (x.val : ℝ) a)
    (hB : ∀ b ∈ B, ancestorCarried z.1 (y.val : ℝ) b) (f : ParityCount.State → ℝ) :
    f (fromOddIds (oddFiberValues A (ancestorStep z.1 w.2.2 x))
        (oddFiberValues B (ancestorStep z.1 w.2.2 y))) - f (fromOddIds A B) =
      ∑ j : Fin 7, (oddParityMarker x y z w A B j).toReal *
        (f (transitions (fromOddIds A B) j) - f (fromOddIds A B)) := by
  conv_lhs => rw [hw]
  rw [oddParityCount_ancestorStep_split z.1 hv x y hxy i c A B hA hB]
  simp_rw [oddParityMarker_split x y hxy z w hv i c hw A B hA hB]
  by_cases h : (z.1.2.2.2 i).1 ∈ A ∩ B ∧ (x.val : ℝ) < c ∧ c ≤ (y.val : ℝ)
  · simp only [h, and_true, ite_true]
    rw [Finset.sum_eq_single (6 : Fin 7)]
    · simp
    · intro k _ hk
      simp [hk]
    · simp
  · simp only [h, and_false, ite_false, sub_self, ENNReal.toReal_zero, zero_mul, Finset.sum_const_zero]

private theorem oddParityMarker_measurable (x y : GenomicProbe) (z : AugmentedState)
    (A B : Finset ℕ) (j : Fin 7) :
    Measurable (fun w => oddParityMarker x y z w A B j) := by
  by_cases h : j = 6
  · simpa only [oddParityMarker, h, ite_true] using
      Finset.measurable_sum (A ∩ B) (fun p _ => crossSeparateMarker_measurable x y z p)
  · simpa only [oddParityMarker, h, ite_false] using
      Finset.measurable_sum (oddCoalClassPairs A B j) (fun p _ =>
        crossJoinMarker_measurable (oddCarrierProbe x y A p.1) (oddCarrierProbe x y A p.2)
          z p.1 p.2)

private theorem oddParityMarker_bound (x y : GenomicProbe) (z w : AugmentedState)
    (A B : Finset ℕ) (j : Fin 7) :
    oddParityMarker x y z w A B j ≤ ((A ∩ B).card + (oddCoalClassPairs A B j).card : ℕ) := by
  unfold oddParityMarker
  split_ifs
  · calc
      _ ≤ ∑ _p ∈ A ∩ B, (1 : ℝ≥0∞) := by
        exact Finset.sum_le_sum fun p _ => by unfold crossSeparateMarker; split_ifs <;> simp
      _ ≤ _ := by simp
  · calc
      _ ≤ ∑ _p ∈ oddCoalClassPairs A B j, (1 : ℝ≥0∞) := by
        exact Finset.sum_le_sum fun p _ => by unfold crossJoinMarker; split_ifs <;> simp
      _ ≤ _ := by simp

private theorem oddParityMarker_integrable (R : ℝ) (x y : GenomicProbe) (z : AugmentedState)
    (A B : Finset ℕ) (j : Fin 7) :
    Integrable (fun w => (oddParityMarker x y z w A B j).toReal) (eventKernel false R z) := by
  apply Integrable.of_bound
    (oddParityMarker_measurable x y z A B j).ennreal_toReal.aestronglyMeasurable
    ((A ∩ B).card + (oddCoalClassPairs A B j).card : ℕ)
  exact ae_of_all _ fun w => by
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    simpa only [ENNReal.toReal_natCast] using ENNReal.toReal_mono
      (ENNReal.natCast_ne_top _) (oddParityMarker_bound x y z w A B j)

private theorem oddParityMarker_mean (R : ℝ) (hR : 0 ≤ R) (x y : GenomicProbe)
    (hxy : x < y) (z : AugmentedState) (hv : Valid z.1) (hm : 2 ≤ z.1.2.2.1)
    (A B : Finset ℕ) (hA : ∀ a ∈ A, ancestorCarried z.1 (x.val : ℝ) a)
    (hB : ∀ b ∈ B, ancestorCarried z.1 (y.val : ℝ) b) (j : Fin 7) :
    (totalRate false R z.1 : ℝ) *
        (∫ w, (oddParityMarker x y z w A B j).toReal ∂eventKernel false R z) =
      rate (R * ((y.val : ℝ) - (x.val : ℝ))) (fromOddIds A B) j := by
  have hfin (w : AugmentedState) : oddParityMarker x y z w A B j ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (oddParityMarker_bound x y z w A B j)
  have hl : (0 : ℝ) < totalRate false R z.1 := by
    exact_mod_cast unrestricted_totalRate_positive R z.1 hm
  have hdist : (x.val : ℝ) ≤ (y.val : ℝ) := Rat.cast_le.mpr hxy.le
  have hr := rate_nonneg (mul_nonneg hR (sub_nonneg.mpr hdist)) (fromOddIds A B) j
  rw [integral_toReal (oddParityMarker_measurable x y z A B j).aemeasurable
    (ae_of_all _ fun w => lt_top_iff_ne_top.mpr (hfin w)),
    eventKernel_oddParityMarker R hR x y hxy z hv hm A B hA hB j,
    ENNReal.toReal_ofReal (div_nonneg hr hl.le)]
  field_simp

theorem oddFiberValues_ancestorStep_measurable (q : GenomicProbe) :
    Measurable (fun p : (State × Event) × Finset ℕ =>
      oddFiberValues p.2 (ancestorStep p.1.1 p.1.2 q)) := by
  apply measurable_from_prod_countable_left
  intro A
  classical
  let extend (v : (a : {a // a ∈ A}) → ℕ) (a : ℕ) :=
    if h : a ∈ A then v ⟨a,h⟩ else 0
  let V (w : State × Event) (a : {a // a ∈ A}) := ancestorStep w.1 w.2 q a.1
  have hV : Measurable V := measurable_pi_iff.mpr fun a =>
    (ancestorStep_measurable q).comp
      (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  have heq : (fun v => oddFiberValues A (extend v)) ∘ V =
      fun w : State × Event => oddFiberValues A (ancestorStep w.1 w.2 q) := by
    funext w
    apply Finset.ext
    intro b
    rw [Function.comp_apply, mem_oddFiberValues, mem_oddFiberValues]
    have he : A.filter (fun a => extend (V w) a = b) =
        A.filter (fun a => ancestorStep w.1 w.2 q a = b) := by
      ext a
      by_cases ha : a ∈ A <;> simp [ha, extend, V]
    rw [he]
  rw [← heq]
  exact (measurable_of_countable (fun v => oddFiberValues A (extend v))).comp hV

theorem eventKernel_oddParityCount_generator (R : ℝ) (hR : 0 ≤ R)
    (x y : GenomicProbe) (hxy : x < y) (z : AugmentedState)
    (hv : Valid z.1) (hm : 2 ≤ z.1.2.2.1)
    (A B : Finset ℕ) (hA : ∀ a ∈ A, ancestorCarried z.1 (x.val : ℝ) a)
    (hB : ∀ b ∈ B, ancestorCarried z.1 (y.val : ℝ) b) (f : ParityCount.State → ℝ) :
    (totalRate false R z.1 : ℝ) *
      (∫ w, (f (fromOddIds (oddFiberValues A (ancestorStep z.1 w.2.2 x))
          (oddFiberValues B (ancestorStep z.1 w.2.2 y))) - f (fromOddIds A B))
          ∂eventKernel false R z) =
      generator (R * ((y.val : ℝ) - (x.val : ℝ))) f (fromOddIds A B) := by
  classical
  let F (w : AugmentedState) := f (fromOddIds (oddFiberValues A (ancestorStep z.1 w.2.2 x))
    (oddFiberValues B (ancestorStep z.1 w.2.2 y))) - f (fromOddIds A B)
  let c (j : Fin 7) := f (transitions (fromOddIds A B) j) - f (fromOddIds A B)
  let G (w : AugmentedState) (j : Fin 7) := (oddParityMarker x y z w A B j).toReal * c j
  have hFm : Measurable F :=
    (measurable_of_countable (fun p : Finset ℕ × Finset ℕ => f (fromOddIds p.1 p.2))).comp
      (((oddFiberValues_ancestorStep_measurable x).comp
        ((measurable_const.prodMk measurable_snd.snd).prodMk measurable_const)).prodMk
        ((oddFiberValues_ancestorStep_measurable y).comp
          ((measurable_const.prodMk measurable_snd.snd).prodMk measurable_const))) |>.sub measurable_const
  have hGm : Measurable fun w => ∑ j, G w j :=
    Finset.measurable_sum _ fun j _ =>
      (oddParityMarker_measurable x y z A B j).ennreal_toReal.mul_const (c j)
  have he : ∀ᵐ w ∂eventKernel false R z, F w = ∑ j, G w j := by
    rw [eventKernel_apply]
    apply (ae_map_iff
      ((sampleStep_measurable false R).comp (measurable_const.prodMk measurable_id)).aemeasurable
      (measurableSet_eq_fun hFm hGm)).mpr
    filter_upwards [noiseLaw_interior] with u hu
    obtain ⟨t, _, hform⟩ := sampleStep_active_form R z.1 u hu hm
    rcases hform with ⟨i,k,hik,h⟩ | ⟨i,cut,h⟩
    · exact oddParityCount_increment_coal x y z _ hv i k hik
        (congrArg (fun w : AugmentedState => w.2.2) h) A B hA hB f
    · exact oddParityCount_increment_split x y hxy z _ hv i cut
        (congrArg (fun w : AugmentedState => w.2.2) h) A B hA hB f
  change (totalRate false R z.1 : ℝ) * (∫ w, F w ∂eventKernel false R z) = _
  rw [integral_congr_ae he, integral_finsetSum _ (fun j _ =>
    (oddParityMarker_integrable R x y z A B j).mul_const (c j)), Finset.mul_sum]
  unfold generator
  apply Finset.sum_congr rfl
  intro j _
  simp only [integral_mul_const, ← mul_assoc]
  rw [oddParityMarker_mean R hR x y hxy z hv hm A B hA hB]

end Rhone.Coalescent.IntervalProcess
