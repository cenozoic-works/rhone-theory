/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.ARG.FiniteLaminarParity
public import Rhone.Coalescent.FullARGMrcaPath
public import Rhone.Coalescent.ARG.SampledPairLaplace
public import Mathlib.Data.Nat.Choose.Cast

/-! # Physical one-probe transition probabilities for odd descendant carriers -/

@[expose] public section

namespace Rhone.Coalescent.IntervalProcess

open Finset MeasureTheory SmcSupport FiniteLaminarParity
open scoped ENNReal

private theorem eventKernel_labelMergeTransition_ae (R : ℝ) (z : AugmentedState)
    (q : GenomicProbe) : ∀ᵐ w ∂eventKernel false R z, labelMergeTransition q (z,w) := by
  rw [eventKernel_apply]
  apply (ae_map_iff
    ((sampleStep_measurable false R).comp (measurable_const.prodMk measurable_id)).aemeasurable
    ((labelMergeTransition_measurable q).preimage
      (measurable_const.prodMk measurable_id))).mpr
  filter_upwards [noiseLaw_interior] with u hu
  exact sampleStep_labelMergeTransition R z u hu q

theorem eventKernel_oddCarrier_card_ae (R : ℝ) (q : GenomicProbe) (z : AugmentedState)
    (hv : Valid z.1) (S : Finset ℕ)
    (hS : ∀ a ∈ S, ancestorCarried z.1 (q.val : ℝ) a) :
    ∀ᵐ w ∂eventKernel false R z,
      (oddFiberValues S (ancestorStep z.1 w.2.2 q)).card = S.card ∨
        (oddFiberValues S (ancestorStep z.1 w.2.2 q)).card = S.card - 2 := by
  classical
  filter_upwards [eventKernel_labelMergeTransition_ae R z q] with w hw
  let f := ancestorStep z.1 w.2.2 q
  by_cases hinj : Set.InjOn f S
  · left
    rw [oddFiberValues_of_injective S f hinj, card_image_of_injOn hinj]
  · simp only [Set.InjOn, not_forall] at hinj
    obtain ⟨i, hi, j, hj, he, hne⟩ := hinj
    right
    exact oddFiberValues_card_of_single_merge S f hi hj hne he fun a ha b hb hab he' =>
      hw a b i j hv (hS _ ha) (hS _ hb) (hS _ hi) (hS _ hj) hab hne he' he

theorem eventKernel_oddCarrier_drop (R : ℝ) (q : GenomicProbe) (z : AugmentedState)
    (hv : Valid z.1) (S : Finset ℕ)
    (hS : ∀ a ∈ S, ancestorCarried z.1 (q.val : ℝ) a) :
    (∫⁻ w, if (oddFiberValues S (ancestorStep z.1 w.2.2 q)).card < S.card
      then (1 : ℝ≥0∞) else 0 ∂eventKernel false R z) =
      (S.card.choose 2 : ℝ≥0∞) * ENNReal.ofReal (1 / (totalRate false R z.1 : ℝ)) := by
  classical
  let P := (S ×ˢ S).filter (fun p => p.1 < p.2)
  have memP (p : ℕ × ℕ) : p ∈ P ↔ p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 < p.2 := by
    simp [P, and_assoc]
  have hae : ∀ᵐ w ∂eventKernel false R z,
      (if (oddFiberValues S (ancestorStep z.1 w.2.2 q)).card < S.card
       then (1 : ℝ≥0∞) else 0) = ∑ p ∈ P, sampledPairMerge q z w p.1 p.2 := by
    filter_upwards [eventKernel_labelMergeTransition_ae R z q] with w hw
    let f := ancestorStep z.1 w.2.2 q
    have uniq (p : ℕ × ℕ) (hp : p ∈ P) (r : ℕ × ℕ) (hr : r ∈ P)
        (he : f p.1 = f p.2) (hr' : f r.1 = f r.2) : p = r := by
      obtain ⟨hp1, hp2, hlp⟩ := (memP p).mp hp
      obtain ⟨hr1, hr2, hlr⟩ := (memP r).mp hr
      rcases hw p.1 p.2 r.1 r.2 hv (hS _ hp1) (hS _ hp2) (hS _ hr1) (hS _ hr2)
          hlp.ne hlr.ne he hr' with h | h
      · exact Prod.ext h.1 h.2
      · omega
    by_cases h : ∃ p ∈ P, f p.1 = f p.2
    · obtain ⟨p,hp,he⟩ := h
      obtain ⟨hp1, hp2, hlt⟩ := (memP p).mp hp
      have hu (a : ℕ) (ha : a ∈ S) (b : ℕ) (hb : b ∈ S) (hab : a ≠ b)
          (hef : f a = f b) : (a = p.1 ∧ b = p.2) ∨ (a = p.2 ∧ b = p.1) :=
        hw a b p.1 p.2 hv (hS _ ha) (hS _ hb) (hS _ hp1) (hS _ hp2) hab hlt.ne hef he
      have hcard : 2 ≤ S.card := by
        have hh := Finset.one_lt_card.mpr ⟨p.1,hp1,p.2,hp2,hlt.ne⟩
        omega
      change (if (oddFiberValues S f).card < S.card then (1 : ℝ≥0∞) else 0) = _
      rw [oddFiberValues_card_of_single_merge S f hp1 hp2 hlt.ne he hu, ite_eq_left (by omega)]
      symm
      rw [Finset.sum_eq_single_of_mem p hp]
      · exact ite_eq_left he
      · intro r hr hne
        exact ite_eq_right (fun hr' => hne (uniq r hr p hp hr' he))
    · have hf : Set.InjOn f S := by
        intro a ha b hb he
        by_contra hne
        rcases lt_or_gt_of_ne hne with hab | hab
        · exact h ⟨(a,b), (memP _).mpr ⟨ha,hb,hab⟩, he⟩
        · exact h ⟨(b,a), (memP _).mpr ⟨hb,ha,hab⟩, he.symm⟩
      change (if (oddFiberValues S f).card < S.card then (1 : ℝ≥0∞) else 0) = _
      rw [oddFiberValues_of_injective S f hf, card_image_of_injOn hf, ite_eq_right (lt_irrefl _)]
      symm
      exact Finset.sum_eq_zero fun p hp => ite_eq_right (fun he => h ⟨p,hp,he⟩)
  rw [lintegral_congr_ae hae, lintegral_finsetSum P
    (fun p _ => sampledPairMerge_measurable q z p.1 p.2)]
  have hsum (p : ℕ × ℕ) (hp : p ∈ P) :=
    eventKernel_sampledPairMerge R q z hv (hS _ ((memP p).mp hp).1)
      (hS _ ((memP p).mp hp).2.1) ((memP p).mp hp).2.2.ne
  rw [sum_congr rfl hsum, sum_const, nsmul_eq_mul]
  have hc : P.card = S.card.choose 2 := Finset.card_product_filter_lt
  rw [hc]

noncomputable def oddCarrierPotential (a : ℝ) (n : ℕ) : ℝ :=
  ∏ i ∈ range (n / 2), (2 * (i : ℝ) + 1) / (2 * (i : ℝ) + 1 + a)

theorem oddCarrierPotential_mem {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    0 ≤ oddCarrierPotential a n ∧ oddCarrierPotential a n ≤ 1 := by
  have hp (i : ℕ) : 0 < (2 * (i : ℝ) + 1 + a) := by positivity
  unfold oddCarrierPotential
  refine ⟨Finset.prod_nonneg (fun i _ => div_nonneg (by positivity) (hp i).le),
    Finset.prod_le_one₀ (fun i _ => div_nonneg (by positivity) (hp i).le) (fun i _ => ?_)⟩
  exact (div_le_one (hp i)).mpr (by linarith)

private theorem oddCarrierPotential_succ {a : ℝ} (k : ℕ) :
    oddCarrierPotential a (2*k+2) =
      oddCarrierPotential a (2*k) * (2*(k : ℝ)+1) / (2*(k : ℝ)+1+a) := by
  unfold oddCarrierPotential
  rw [show (2*k+2)/2 = k+1 by omega, show (2*k)/2 = k by omega, prod_range_succ]
  ring

theorem oddCarrierPotential_oddDrop {a : ℝ} (ha : 0 ≤ a) {n : ℕ}
    (hn : 2 ≤ n) (he : Even n) :
    (n.choose 2 : ℝ) * (oddCarrierPotential a (n - 2) - oddCarrierPotential a n) =
      (a * n / 2) * oddCarrierPotential a n := by
  obtain ⟨k,hk⟩ : ∃ k, n = 2*k+2 := by
    obtain ⟨d,hd⟩ := he
    exact ⟨d-1, by omega⟩
  subst n
  rw [show 2*k+2-2 = 2*k by omega, oddCarrierPotential_succ, Nat.cast_choose_two]
  push_cast
  have hp : 0 < 2 * (k : ℝ) + 1 + a := by positivity
  field_simp
  ring

theorem oddCarrier_step_count_measurable (q : GenomicProbe) (z : AugmentedState) (S : Finset ℕ) :
    Measurable (fun e : Event => (oddFiberValues S (ancestorStep z.1 e q)).card) := by
  classical
  let f (e : Event) (b : S) := ancestorStep z.1 e q b
  let C (F : S → ℕ) := (oddFiberValues S
    (fun b => if hb : b ∈ S then F ⟨b,hb⟩ else 0)).card
  have hC : Measurable C := measurable_of_countable _
  have hF : Measurable f := by
    apply measurable_pi_iff.mpr
    intro b
    exact (ancestorStep_measurable q).comp
      (measurable_const.prodMk (measurable_id.prodMk measurable_const))
  have he (e : Event) : oddFiberValues S (ancestorStep z.1 e q) =
      oddFiberValues S (fun b => if hb : b ∈ S then f e ⟨b,hb⟩ else 0) := by
    ext b
    simp only [mem_oddFiberValues]
    have h : S.filter (fun i => ancestorStep z.1 e q i = b) =
        S.filter (fun i => (if hi : i ∈ S then f e ⟨i,hi⟩ else 0) = b) := by
      ext i
      simp only [mem_filter]
      exact and_congr_right (fun hi => by simp [hi, f])
    rw [h]
  convert hC.comp hF using 1
  funext e
  exact congrArg Finset.card (he e)

theorem eventKernel_oddCarrier_discount (R : ℝ) {a : ℝ} (ha : 0 ≤ a)
    (q : GenomicProbe) (z : AugmentedState) (hv : Valid z.1) (S : Finset ℕ)
    (hS : ∀ b ∈ S, ancestorCarried z.1 (q.val : ℝ) b) (he : Even S.card) :
    (∫⁻ w, pairDiscount (a * S.card / 2) z.1.1 w.1.1 *
      ENNReal.ofReal (oddCarrierPotential a
        (oddFiberValues S (ancestorStep z.1 w.2.2 q)).card) ∂eventKernel false R z) =
      ENNReal.ofReal (oddCarrierPotential a S.card) := by
  by_cases h0 : S.card = 0
  · have hempty := Finset.card_eq_zero.mp h0
    simp [hempty, oddFiberValues, pairDiscount, oddCarrierPotential]
  have h2 : 2 ≤ S.card := by
    obtain ⟨k,hk⟩ := he
    omega
  have hM : 2 ≤ z.1.2.2.1 := by
    obtain ⟨b,hb,c,hc,hbc⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    obtain ⟨i,hi,_⟩ := hS b hb
    obtain ⟨j,hj,_⟩ := hS c hc
    have hij : i.val ≠ j.val := fun he' =>
      hbc (hi.symm.trans ((congrArg (fun k => (z.1.2.2.2 k).1) (Fin.ext he')).trans hj))
    have := i.isLt
    have := j.isLt
    omega
  let lam : ℝ := totalRate false R z.1
  let c : ℝ := a * S.card / 2
  let r : ℝ := S.card.choose 2
  let u := oddCarrierPotential a S.card
  let v := oddCarrierPotential a (S.card - 2)
  let G (e : Event) := ENNReal.ofReal (oddCarrierPotential a
    (oddFiberValues S (ancestorStep z.1 e q)).card)
  have hlam : 0 < lam := by exact_mod_cast unrestricted_totalRate_positive R z.1 hM
  have hc : 0 ≤ c := by unfold c; positivity
  have hr : 0 < r := by
    change 0 < (S.card.choose 2 : ℝ)
    exact_mod_cast Nat.choose_pos h2
  have hu : 0 ≤ u := (oddCarrierPotential_mem ha _).1
  have hstep : r * (v - u) = c * u := oddCarrierPotential_oddDrop ha h2 he
  have hvu : 0 ≤ v - u := nonneg_of_mul_nonneg_right (hstep ▸ mul_nonneg hc hu) hr
  have hM' := oddCarrier_step_count_measurable q z S
  have hG : Measurable G := (measurable_of_countable
    (fun n => ENNReal.ofReal (oddCarrierPotential a n))).comp hM'
  have hF : Measurable (pairDiscount c z.1.1) :=
    pairDiscount_measurable.comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  change (∫⁻ w, pairDiscount c z.1.1 w.1.1 * G w.2.2 ∂eventKernel false R z) =
    ENNReal.ofReal u
  rw [eventKernel_lintegral_time_mul_marker R z hM hF hG]
  have hval : ∀ᵐ w ∂eventKernel false R z, G w.2.2 =
      ENNReal.ofReal u + ENNReal.ofReal (v - u) *
        (if (oddFiberValues S (ancestorStep z.1 w.2.2 q)).card < S.card then 1 else 0) := by
    filter_upwards [eventKernel_oddCarrier_card_ae R q z hv S hS] with w hw
    rcases hw with hw | hw
    · simp [G, hw, u]
    · have hlt : S.card - 2 < S.card := by omega
      simp only [G, hw, hlt, ite_true, mul_one]
      rw [← ENNReal.ofReal_add hu hvu]
      congr 1
      dsimp [u,v]
      ring
  have hm : Measurable (fun w : AugmentedState =>
      if (oddFiberValues S (ancestorStep z.1 w.2.2 q)).card < S.card then (1 : ℝ≥0∞) else 0) :=
    (measurable_of_countable (fun n : ℕ => if n < S.card then (1 : ℝ≥0∞) else 0)).comp
      (hM'.comp measurable_snd.snd)
  rw [lintegral_congr_ae hval, lintegral_add_left measurable_const,
    lintegral_const_mul _ hm, lintegral_const, measure_univ, mul_one,
    eventKernel_oddCarrier_drop R q z hv S hS]
  change (∫⁻ u', pairDiscount c z.1.1 (z.1.1 - Real.log u' / lam) ∂unitUniform) *
    (ENNReal.ofReal u + ENNReal.ofReal (v - u) *
      ((S.card.choose 2 : ℝ≥0∞) * ENNReal.ofReal (1 / lam))) = _
  simp only [pairDiscount]
  rw [IntervalCounts.lintegral_clockDiscount _ _ _ hlam hc,
    ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul hr.le,
    ← ENNReal.ofReal_mul hvu,
    ← ENNReal.ofReal_add hu (mul_nonneg hvu (mul_nonneg hr.le (div_nonneg zero_le_one hlam.le))),
    ← ENNReal.ofReal_mul (div_nonneg hlam.le (add_nonneg hlam.le hc))]
  congr 1
  have hden : 0 < lam + c := add_pos_of_pos_of_nonneg hlam hc
  change lam / (lam + c) * (u + (v - u) * (r * (1 / lam))) = u
  field_simp [hlam.ne', hden.ne']
  linear_combination hstep

end Rhone.Coalescent.IntervalProcess
