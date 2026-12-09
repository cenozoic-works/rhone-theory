/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.ARG.SelectedPairClockAdjustment

/-! # Generator of the selected pair clock in the physical interval ARG -/

@[expose] public section

namespace Rhone.Coalescent.IntervalProcess

open Finset MeasureTheory ProbabilityTheory SmcSupport IntervalCounts SelectedPairClockState
open scoped ENNReal

private theorem markerSum_integral {ι : Type*} (I : Finset ι)
    (μ : Measure AugmentedState) [IsFiniteMeasure μ]
    (M : ι → AugmentedState → ℝ≥0∞) (hM : ∀ i ∈ I, Measurable (M i))
    (hbound : ∀ i ∈ I, ∀ w, M i w ≤ 1) :
    Integrable (fun w => (∑ i ∈ I, M i w).toReal) μ ∧
      (∫ w, (∑ i ∈ I, M i w).toReal ∂μ) = (∫⁻ w, ∑ i ∈ I, M i w ∂μ).toReal := by
  have hm : Measurable (fun w => ∑ i ∈ I, M i w) := Finset.measurable_sum _ hM
  have hle (w : AugmentedState) : (∑ i ∈ I, M i w) ≤ ↑I.card := by
    exact (Finset.sum_le_sum (fun i hi => hbound i hi w)).trans_eq (by simp)
  have hfin (w : AugmentedState) : (∑ i ∈ I, M i w) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (hle w)
  constructor
  · apply Integrable.of_bound hm.ennreal_toReal.aestronglyMeasurable (I.card : ℝ)
    exact ae_of_all _ fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      simpa using ENNReal.toReal_mono (ENNReal.natCast_ne_top _) (hle w)
  · exact integral_toReal hm.aemeasurable (ae_of_all _ (fun w => lt_top_iff_ne_top.mpr (hfin w)))

private theorem join_integrable_and_mean (R : ℝ) (x y : GenomicProbe) (z : AugmentedState)
    (hm : 2 ≤ z.1.2.2.1) (hv : Valid z.1)
    (a b : Fin 2 → ℕ) (ha : ∀ i, ancestorCarried z.1 (x.val : ℝ) (a i))
    (hb : ∀ i, ancestorCarried z.1 (y.val : ℝ) (b i)) :
    Integrable (fun w => selectedClockJoin x y z w a b) (eventKernel false R z) ∧
      (Function.Injective a → Function.Injective b →
        (totalRate false R z.1 : ℝ) * (∫ w, selectedClockJoin x y z w a b ∂eventKernel false R z) =
          ((2 - selectedPairOverlap a b : ℕ) : ℝ) ^ 2) := by
  let A := selectedCarrierIds a
  let B := selectedCarrierIds b
  have hA (i : ℕ) (hi : i ∈ A) : ancestorCarried z.1 (x.val : ℝ) i := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    exact ha j
  have hB (i : ℕ) (hi : i ∈ B) : ancestorCarried z.1 (y.val : ℝ) i := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    exact hb j
  obtain ⟨hint,he⟩ := markerSum_integral ((A \ B) ×ˢ (B \ A)) (eventKernel false R z)
    (fun p w => crossJoinMarker x y z w p.1 p.2)
    (fun p _ => crossJoinMarker_measurable x y z p.1 p.2)
    (fun p _ w => by unfold crossJoinMarker; split_ifs <;> simp)
  refine ⟨hint, fun hai hbi => ?_⟩
  have hl : (0 : ℝ) < totalRate false R z.1 := by
    exact_mod_cast unrestricted_totalRate_positive R z.1 hm
  have hA2 : A.card = 2 := (selectedCarrierIds_card_eq_two_iff a).mpr hai
  have hB2 : B.card = 2 := (selectedCarrierIds_card_eq_two_iff b).mpr hbi
  unfold selectedClockJoin
  rw [he, eventKernel_selectedPair_joinCount R x y z hv A B hA hB hA2 hB2,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_nonneg zero_le_one hl.le)]
  simp only [Nat.cast_pow, ENNReal.toReal_pow, ENNReal.toReal_natCast, selectedPairOverlap]
  field_simp
  rfl

private theorem split_integrable_and_mean (R : ℝ) (hR : 0 ≤ R) (x y : GenomicProbe)
    (hxy : x < y) (z : AugmentedState) (hm : 2 ≤ z.1.2.2.1) (hv : Valid z.1)
    (a b : Fin 2 → ℕ) (ha : ∀ i, ancestorCarried z.1 (x.val : ℝ) (a i))
    (hb : ∀ i, ancestorCarried z.1 (y.val : ℝ) (b i)) :
    Integrable (fun w => selectedClockSplit x y z w a b) (eventKernel false R z) ∧
      (totalRate false R z.1 : ℝ) * (∫ w, selectedClockSplit x y z w a b ∂eventKernel false R z) =
        (selectedPairOverlap a b : ℝ) * (R * ((y.val : ℝ) - (x.val : ℝ)) / 2) := by
  let A := selectedCarrierIds a
  let B := selectedCarrierIds b
  have hA (i : ℕ) (hi : i ∈ A) : ancestorCarried z.1 (x.val : ℝ) i := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    exact ha j
  have hB (i : ℕ) (hi : i ∈ B) : ancestorCarried z.1 (y.val : ℝ) i := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    exact hb j
  obtain ⟨hint, he⟩ := markerSum_integral (A ∩ B) (eventKernel false R z)
    (fun p w => crossSeparateMarker x y z w p) (fun p _ => crossSeparateMarker_measurable x y z p)
    (fun p _ w => by unfold crossSeparateMarker; split_ifs <;> simp)
  refine ⟨hint, ?_⟩
  have hl : (0 : ℝ) < totalRate false R z.1 := by
    exact_mod_cast unrestricted_totalRate_positive R z.1 hm
  have hxy' : (x.val : ℝ) ≤ (y.val : ℝ) := Rat.cast_le.mpr hxy.le
  unfold selectedClockSplit
  rw [he, eventKernel_selectedPair_separateCount R hR x y hxy z hv hm A B hA hB,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  simp only [ENNReal.toReal_natCast, selectedPairOverlap]
  field_simp
  ring

private theorem locusMerge_integrable_and_mean (R : ℝ) (x : GenomicProbe) (z : AugmentedState)
    (hm : 2 ≤ z.1.2.2.1) (hv : Valid z.1) (a : Fin 2 → ℕ)
    (ha : ∀ i, ancestorCarried z.1 (x.val : ℝ) (a i)) :
    Integrable (fun w => selectedClockLocusMerge x z w a) (eventKernel false R z) ∧
      (Function.Injective a →
        (totalRate false R z.1 : ℝ) *
          (∫ w, selectedClockLocusMerge x z w a ∂eventKernel false R z) = 1) := by
  classical
  by_cases hi : Function.Injective a
  · have hh := hi.ne (show (0 : Fin 2) ≠ 1 by decide)
    simp only [selectedClockLocusMerge, hi, ite_true]
    have hb (w : AugmentedState) : crossJoinMarker x x z w (a 0) (a 1) ≤ 1 := by
      unfold crossJoinMarker
      split_ifs <;> simp
    have hfin (w : AugmentedState) : crossJoinMarker x x z w (a 0) (a 1) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (hb w)
    have hM := crossJoinMarker_measurable x x z (a 0) (a 1)
    refine ⟨Integrable.of_bound hM.ennreal_toReal.aestronglyMeasurable 1
      (ae_of_all _ fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
        simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hb w)), ?_⟩
    have hl : (0 : ℝ) < totalRate false R z.1 := by
      exact_mod_cast unrestricted_totalRate_positive R z.1 hm
    rw [integral_toReal hM.aemeasurable (ae_of_all _ (fun w => lt_top_iff_ne_top.mpr (hfin w))),
      eventKernel_crossJoinMarker R x x z hv (ha 0) (ha 1) hh,
      ENNReal.toReal_ofReal (div_nonneg zero_le_one hl.le)]
    field_simp
    exact fun h => h
  · simp [selectedClockLocusMerge, hi]

private theorem integral_clockAdjustment (μ : Measure AugmentedState) [IsFiniteMeasure μ]
    (f : SelectedPairClockState → ℝ) (s : SelectedPairClockState)
    (j σ l r : AugmentedState → ℝ)
    (hj : Integrable j μ) (hσ : Integrable σ μ)
    (hl : Integrable l μ) (hr : Integrable r μ) :
    (∫ w, selectedPairClockAdjustment f s (j w) (σ w) (l w) (r w) ∂μ) =
      selectedPairClockAdjustment f s (∫ w, j w ∂μ) (∫ w, σ w ∂μ)
        (∫ w, l w ∂μ) (∫ w, r w ∂μ) := by
  have hadd {u v : AugmentedState → ℝ} (hu : Integrable u μ) (hv : Integrable v μ) :
      (∫ w, u w + v w ∂μ) = (∫ w, u w ∂μ) + (∫ w, v w ∂μ) :=
    integral_add hu hv
  cases s
  · simp only [selectedPairClockAdjustment]
    have haux : Integrable (fun w => j w * (f oneShared - f disjoint) +
        l w * (f rightOnly - f disjoint)) μ :=
      (hj.mul_const _).add (hl.mul_const _)
    rw [hadd haux (hr.mul_const _), hadd (hj.mul_const _) (hl.mul_const _)]
    simp only [integral_mul_const]
  · simp only [selectedPairClockAdjustment]
    have haux : Integrable (fun w => j w * (f twoShared - f oneShared) +
        σ w * (f disjoint - f oneShared)) μ :=
      (hj.mul_const _).add (hσ.mul_const _)
    have haux' : Integrable (fun w => j w * (f twoShared - f oneShared) +
        σ w * (f disjoint - f oneShared) + l w * (f rightOnly - f oneShared)) μ :=
      haux.add (hl.mul_const _)
    rw [hadd haux' (hr.mul_const _), hadd haux (hl.mul_const _),
      hadd (hj.mul_const _) (hσ.mul_const _)]
    simp only [integral_mul_const]
  · simp only [selectedPairClockAdjustment]
    rw [hadd (hσ.mul_const _) (hl.mul_const _)]
    simp only [integral_mul_const]
  · simp [selectedPairClockAdjustment, integral_mul_const]
  · simp [selectedPairClockAdjustment, integral_mul_const]
  · simp [selectedPairClockAdjustment]

set_option maxHeartbeats 2000000 in
theorem totalRate_mul_eventKernel_sub_eq_selectedPairClockGenerator (R : ℝ) (hR : 0 ≤ R)
    (x y : GenomicProbe) (hxy : x < y) (z : AugmentedState)
    (hm : 2 ≤ z.1.2.2.1) (hv : Valid z.1)
    (a b : Fin 2 → ℕ) (ha : ∀ i, ancestorCarried z.1 (x.val : ℝ) (a i))
    (hb : ∀ i, ancestorCarried z.1 (y.val : ℝ) (b i))
    (f : SelectedPairClockState → ℝ) :
    (totalRate false R z.1 : ℝ) *
      ((∫ w, f (selectedPairClockState
        (fun i => ancestorStep z.1 w.2.2 x (a i))
        (fun i => ancestorStep z.1 w.2.2 y (b i))) ∂eventKernel false R z) -
        f (selectedPairClockState a b)) =
      selectedPairClockGenerator (R * ((y.val : ℝ) - (x.val : ℝ))) f
        (selectedPairClockState a b) := by
  classical
  let μ := eventKernel false R z
  let lam : ℝ := totalRate false R z.1
  let ρ := R * ((y.val : ℝ) - (x.val : ℝ))
  let pa (w : AugmentedState) (i : Fin 2) := ancestorStep z.1 w.2.2 x (a i)
  let pb (w : AugmentedState) (i : Fin 2) := ancestorStep z.1 w.2.2 y (b i)
  let s := selectedPairClockState a b
  let F (w : AugmentedState) := f (selectedPairClockState (pa w) (pb w))
  let J := fun w => selectedClockJoin x y z w a b
  let S := fun w => selectedClockSplit x y z w a b
  let L := fun w => selectedClockLocusMerge x z w a
  let T := fun w => selectedClockLocusMerge y z w b
  obtain ⟨hJi,hJ⟩ := join_integrable_and_mean R x y z hm hv a b ha hb
  obtain ⟨hSi,hS⟩ := split_integrable_and_mean R hR x y hxy z hm hv a b ha hb
  obtain ⟨hLi,hL⟩ := locusMerge_integrable_and_mean R x z hm hv a ha
  obtain ⟨hTi,hT⟩ := locusMerge_integrable_and_mean R y z hm hv b hb
  have hJm : Measurable J :=
    (Finset.measurable_sum _ fun p _ => crossJoinMarker_measurable x y z p.1 p.2).ennreal_toReal
  have hSm : Measurable S :=
    (Finset.measurable_sum _ fun p _ => crossSeparateMarker_measurable x y z p).ennreal_toReal
  have hLm (q : GenomicProbe) (v : Fin 2 → ℕ) :
      Measurable (fun w => selectedClockLocusMerge q z w v) := by
    by_cases h : Function.Injective v
    · simpa [selectedClockLocusMerge, h] using
        (crossJoinMarker_measurable q q z (v 0) (v 1)).ennreal_toReal
    · simp [selectedClockLocusMerge, h]
  have hAJ : Measurable fun w => selectedPairClockAdjustment f s (J w) (S w) (L w) (T w) := by
    have hm' : Measurable fun p : ℝ × ℝ × ℝ × ℝ =>
        selectedPairClockAdjustment f s p.1 p.2.1 p.2.2.1 p.2.2.2 := by
      cases s <;> simp only [selectedPairClockAdjustment] <;> fun_prop
    have htup : Measurable (fun w => (J w, S w, L w, T w)) :=
      hJm.prodMk (hSm.prodMk ((hLm x a).prodMk (hLm y b)))
    exact hm'.comp htup
  have he : ∀ᵐ w ∂μ, F w - f s = selectedPairClockAdjustment f s (J w) (S w) (L w) (T w) := by
    have hev (q : GenomicProbe) (v : Fin 2 → ℕ) :
        Measurable fun w : AugmentedState => fun i => ancestorStep z.1 w.2.2 q (v i) :=
      measurable_pi_iff.mpr fun i => (ancestorStep_measurable q).comp
        (measurable_const.prodMk (measurable_snd.snd.prodMk measurable_const))
    have hFm : Measurable F := (measurable_of_countable
      (fun p : (Fin 2 → ℕ) × (Fin 2 → ℕ) => f (selectedPairClockState p.1 p.2))).comp
      ((hev x a).prodMk (hev y b))
    change ∀ᵐ w ∂eventKernel false R z, _
    rw [eventKernel_apply]
    apply (ae_map_iff
      ((sampleStep_measurable false R).comp (measurable_const.prodMk measurable_id)).aemeasurable
      (measurableSet_eq_fun (hFm.sub measurable_const) hAJ)).mpr
    filter_upwards [noiseLaw_interior] with u hu
    obtain ⟨t, _, hform⟩ := sampleStep_active_form R z.1 u hu hm
    rcases hform with ⟨i,j,hij,he⟩ | ⟨i,c,he⟩
    · have hw := congrArg (fun w : AugmentedState => w.2.2) he
      exact selectedPairClock_adjustment_coal f x y z (sampleStep false R z.1 u) hv i j hij hw
        a b ha hb
    · have hw := congrArg (fun w : AugmentedState => w.2.2) he
      exact selectedPairClock_adjustment_split f x y hxy z (sampleStep false R z.1 u) hv i c hw
        a b ha hb
  have hFi : Integrable F μ := by
    have hAi : Integrable (fun w => selectedPairClockAdjustment f s (J w) (S w) (L w) (T w)) μ := by
      cases s
      · exact ((hJi.mul_const _).add (hLi.mul_const _)).add (hTi.mul_const _)
      · exact (((hJi.mul_const _).add (hSi.mul_const _)).add (hLi.mul_const _)).add
          (hTi.mul_const _)
      · exact (hSi.mul_const _).add (hLi.mul_const _)
      · exact hLi.mul_const _
      · exact hTi.mul_const _
      · exact integrable_const 0
    refine (hAi.add (integrable_const (f s))).congr ?_
    filter_upwards [he] with w hw
    change selectedPairClockAdjustment f s (J w) (S w) (L w) (T w) + f s = F w
    exact (sub_eq_iff_eq_add.mp hw).symm
  change lam * ((∫ w, F w ∂μ) - f s) = selectedPairClockGenerator ρ f s
  have hInt : (∫ w, F w - f s ∂μ) = (∫ w, F w ∂μ) - f s := by
    simp [integral_sub hFi (integrable_const _), integral_const]
  rw [← hInt, integral_congr_ae he, integral_clockAdjustment μ f s J S L T hJi hSi hLi hTi]
  have hk : selectedPairOverlap a b ≤ 2 :=
    (Finset.card_le_card Finset.inter_subset_left).trans (selectedCarrierIds_card_le a)
  change lam * selectedPairClockAdjustment f s _ _ _ _ = _
  have hscl (s : SelectedPairClockState) (j σ l t : ℝ) :
      lam * selectedPairClockAdjustment f s j σ l t =
        selectedPairClockAdjustment f s (lam * j) (lam * σ) (lam * l) (lam * t) := by
    cases s <;> simp only [selectedPairClockAdjustment] <;> ring
  rw [hscl]
  by_cases hA : Function.Injective a <;> by_cases hB : Function.Injective b
  · rw [hJ hA hB, hS, hL hA, hT hB]
    unfold s selectedPairClockState
    simp only [selectedCarrierIds_card_eq_two_iff, hA, hB, ite_true]
    interval_cases selectedPairOverlap a b <;>
      norm_num [selectedPairClockAdjustment, selectedPairClockGenerator, ρ]
    all_goals ring_nf
    all_goals simp
  · rw [hL hA]
    simp [s, selectedPairClockState, selectedCarrierIds_card_eq_two_iff, hA, hB,
      selectedPairClockAdjustment, selectedPairClockGenerator]
  · rw [hT hB]
    simp [s, selectedPairClockState, selectedCarrierIds_card_eq_two_iff, hA, hB,
      selectedPairClockAdjustment, selectedPairClockGenerator]
  · simp [s, selectedPairClockState, selectedCarrierIds_card_eq_two_iff, hA, hB,
      selectedPairClockAdjustment, selectedPairClockGenerator]

end Rhone.Coalescent.IntervalProcess
