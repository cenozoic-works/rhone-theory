/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.Annular.EffectiveMarks
public import Rhone.Coalescent.Xi.SharedClock.ClockIncrements
public import Rhone.Probability.FinitePoissonCounts

/-! # Effective arrivals in independent annular clock streams -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent.ExchangeablePartition

open Filter MeasureTheory ProbabilityTheory Rhone.Probability Set
open scoped ENNReal NNReal

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem poissonCommonClockLaw_map_count_at (r : ℝ≥0) (hr : 0 < r) (T : ℝ≥0) :
    (poissonCommonClockLaw r).map (fun z => poissonClockRightContinuous z T) =
      poissonMeasure (r * T) := by
  let t : Fin 1 → ℝ≥0 := fun _ => T
  have hi : xiPoissonObservationIntervals t monotone_const 0 = T := by
    ext
    exact sub_zero (T : ℝ)
  have h := poissonCommonClockLaw_map_increments r hr t monotone_const
  have hm : Measurable (fun (z : ℝ≥0 → ℕ) => poissonCountDelta
      (fun i => poissonClockRightContinuous z (t i))) :=
    (measurable_of_countable (poissonCountDelta (k := 1))).comp
      (Measurable.of_eval fun i => (measurable_pi_apply (t i)).comp
        measurable_poissonClockRightContinuous)
  have he := congrArg (Measure.map (fun (u : Fin 1 → ℕ) => u 0)) h
  rw [Measure.map_map (measurable_pi_apply 0) hm, Measure.infinitePi_map_eval, hi] at he
  convert he using 2
  funext z
  exact (Nat.sub_zero _).symm

private theorem measurableSet_iid_hit {X : Type*} [MeasurableSpace X] {A : Set X}
    (hA : MeasurableSet A) : MeasurableSet {u : ℕ × (ℕ → X) | ∃ k < u.1, u.2 k ∈ A} := by
  have he : {u : ℕ × (ℕ → X) | ∃ k < u.1, u.2 k ∈ A} =
      ⋃ k : ℕ, Prod.fst ⁻¹' {j : ℕ | k < j} ∩ (fun u : ℕ × (ℕ → X) => u.2 k) ⁻¹' A := by
    ext u
    simp
  rw [he]
  exact MeasurableSet.iUnion fun k => (measurable_fst MeasurableSet.of_discrete).inter
    (((measurable_pi_apply k).comp measurable_snd) hA)

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem prod_poisson_iid_any_mark_le {X : Type*} [MeasurableSpace X]
    (ρ : Measure X) [IsProbabilityMeasure ρ] {A : Set X} (hA : MeasurableSet A) (r : ℝ≥0) :
    ((poissonMeasure r).prod (Measure.infinitePi (fun _ : ℕ => ρ)))
      {u | ∃ k < u.1, u.2 k ∈ A} ≤ (r : ℝ≥0∞) * ρ A := by
  let ν := Measure.infinitePi (fun _ : ℕ => ρ)
  let E : Set (ℕ × (ℕ → X)) := {u | ∃ k < u.1, u.2 k ∈ A}
  have hE : MeasurableSet E := measurableSet_iid_hit hA
  have hsec (i : ℕ) : ν (Prod.mk i ⁻¹' E) ≤ (i : ℝ≥0∞) * ρ A := by
    have he : Prod.mk i ⁻¹' E = ⋃ k : Fin i, (fun z : ℕ → X => z k.val) ⁻¹' A := by
      ext z
      simp only [Set.mem_preimage, E, Set.mem_ofPred_eq, Set.mem_iUnion]
      exact ⟨fun ⟨k, hk, h⟩ => ⟨⟨k, hk⟩, h⟩, fun ⟨k, hk⟩ => ⟨k, k.isLt, hk⟩⟩
    rw [he]
    refine (measure_iUnion_le _).trans_eq ?_
    simp only [tsum_fintype]
    have h (k : Fin i) : ν ((fun z : ℕ → X => z k.val) ⁻¹' A) = ρ A := by
      rw [← Measure.map_apply (measurable_pi_apply k.val) hA]
      rw [Measure.infinitePi_map_eval]
    simp [h]
  have hmean : (∫⁻ i : ℕ, (i : ℝ≥0∞) ∂poissonMeasure r) = (r : ℝ≥0∞) := by
    have h := ofReal_integral_eq_lintegral_ofReal (poisson_integrable_count r)
      (.of_forall fun i : ℕ => Nat.cast_nonneg i)
    rw [poisson_integral_count] at h
    simpa using h.symm
  change ((poissonMeasure r).prod ν) E ≤ _
  rw [Measure.prod_apply hE]
  refine (lintegral_mono hsec).trans_eq ?_
  simp_rw [mul_comm _ (ρ A)]
  rw [lintegral_const_mul _ (measurable_of_countable _), hmean, mul_comm]

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
abbrev XiAnnularClockInput := (ℝ≥0 → ℕ) × (ℕ → ℕ → ℕ)

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
def xiAnnularClockLaw (Ξ : Measure RankedMass) (m : ℕ) : Measure XiAnnularClockInput :=
  let Ξm := xiAnnularPainting Ξ m
  let r := xiPaintboxEventRate Ξm
  if r = 0 then Measure.dirac (fun _ => 0, fun _ _ => 0)
  else (poissonCommonClockLaw r).prod (xiGenerationColourStream Ξm r⁻¹)

private theorem xiAnnularClock_zero_iff {Ξ : Measure RankedMass} [IsFiniteMeasure Ξ] {m : ℕ} :
    xiPaintboxEventRate (xiAnnularPainting Ξ m) = 0 ↔
      xiEventIntensityMeasure (xiAnnularPainting Ξ m) univ = 0 := by
  exact (ENNReal.toNNReal_eq_zero_iff _).trans
    (or_iff_left (xiAnnularPainting_eventIntensity_ne_top Ξ m))

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
def xiAnnularEffectiveRate (Ξ : Measure RankedMass) (n m : ℕ) : ℝ≥0∞ :=
  let Ξm := xiAnnularPainting Ξ m
  let r := xiPaintboxEventRate Ξm
  (r : ℝ≥0∞) * xiGenerationColourLaw Ξm r⁻¹ (xiEffectivePaintMark n)

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiAnnularEffectiveRate_le (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] (n m : ℕ) :
    xiAnnularEffectiveRate Ξ n m ≤ (n.choose 2 : ℝ≥0∞) * Ξ (xiPaintingAnnulus m) := by
  let Ξm := xiAnnularPainting Ξ m
  let r := xiPaintboxEventRate Ξm
  change (r : ℝ≥0∞) * xiGenerationColourLaw Ξm r⁻¹ (xiEffectivePaintMark n) ≤ _
  by_cases hr : r = 0
  · simp [hr]
  · have h₀ := fun h => hr (xiAnnularClock_zero_iff.mpr h)
    have hfin := xiAnnularPainting_eventIntensity_ne_top Ξ m
    have he := xiGenerationColourLaw_effectivePaintMark_rate_bound Ξm h₀ hfin n
    rwa [show Ξm univ = Ξ (xiPaintingAnnulus m) from Measure.restrict_apply_univ _] at he

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem tsum_xiAnnularEffectiveRate_le (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] (n : ℕ) :
    (∑' m, xiAnnularEffectiveRate Ξ n m) ≤ (n.choose 2 : ℝ≥0∞) * Ξ univ := by
  refine (ENNReal.tsum_le_tsum (xiAnnularEffectiveRate_le Ξ n)).trans ?_
  rw [ENNReal.tsum_mul_left, tsum_xiPaintingAnnulus_mass]
  gcongr
  exact Set.subset_univ _

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
instance xiAnnularClockLaw_isProbabilityMeasure (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (m : ℕ) : IsProbabilityMeasure (xiAnnularClockLaw Ξ m) := by
  simp only [xiAnnularClockLaw]
  split
  · infer_instance
  · rename_i hr
    have h₀ := fun h => hr (xiAnnularClock_zero_iff.mpr h)
    let _ := xiGenerationColourLaw_isProbabilityMeasure (xiAnnularPainting Ξ m) _
      (xiPaintboxEventRate_inv_mul_intensity _ h₀ (xiAnnularPainting_eventIntensity_ne_top Ξ m)).le
    unfold xiGenerationColourStream
    infer_instance

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
def xiAnnularEffectiveArrival (n : ℕ) (T : ℝ≥0) : Set XiAnnularClockInput :=
  {u | ∃ k < poissonClockRightContinuous u.1 T, u.2 k ∈ xiEffectivePaintMark n}

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiAnnularClockLaw_effectiveArrival_le (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (m n : ℕ) (T : ℝ≥0) :
    xiAnnularClockLaw Ξ m (xiAnnularEffectiveArrival n T) ≤
      ((n.choose 2 : ℝ≥0∞) * (T : ℝ≥0∞)) * Ξ (xiPaintingAnnulus m) := by
  let Ξm := xiAnnularPainting Ξ m
  let r := xiPaintboxEventRate Ξm
  let f (z : ℝ≥0 → ℕ) := poissonClockRightContinuous z T
  have hf : Measurable f :=
    (measurable_pi_apply T).comp measurable_poissonClockRightContinuous
  let E : Set (ℕ × (ℕ → ℕ → ℕ)) := {u | ∃ k < u.1, u.2 k ∈ xiEffectivePaintMark n}
  have hhit : MeasurableSet E := measurableSet_iid_hit (measurableSet_xiEffectivePaintMark n)
  have he : xiAnnularEffectiveArrival n T = (Prod.map f id) ⁻¹' E := rfl
  by_cases hr : r = 0
  · rw [xiAnnularClockLaw, ite_eq_left hr, he, Measure.dirac_apply' _
      (hf.prodMap measurable_id hhit)]
    apply bot_le.trans'
    have hzero : poissonClockRightContinuous (fun _ => 0) T = 0 := by
      unfold poissonClockRightContinuous
      split
      · apply Nat.eq_zero_of_le_zero
        obtain ⟨q, hq⟩ := exists_rat_gt (T : ℝ)
        apply Nat.sInf_le
        refine ⟨q, ?_, rfl⟩
        change (T : ℝ) < (Real.toNNReal (q : ℝ) : ℝ)
        rwa [Real.coe_toNNReal _ (T.coe_nonneg.trans hq.le)]
      · rfl
    simp [E, f, hzero]
  · have h₀ := fun h => hr (xiAnnularClock_zero_iff.mpr h)
    have hfin := xiAnnularPainting_eventIntensity_ne_top Ξ m
    let ρ := xiGenerationColourLaw Ξm r⁻¹
    let _ : IsProbabilityMeasure ρ := xiGenerationColourLaw_isProbabilityMeasure _ _
      (xiPaintboxEventRate_inv_mul_intensity _ h₀ hfin).le
    rw [xiAnnularClockLaw, ite_eq_right hr, he]
    change ((poissonCommonClockLaw r).prod (Measure.infinitePi fun _ : ℕ => ρ))
      ((Prod.map f id) ⁻¹' E) ≤ _
    rw [← Measure.map_apply (hf.prodMap measurable_id) hhit,
      ← Measure.map_prod_map _ _ hf measurable_id, Measure.map_id,
      show (poissonCommonClockLaw r).map f = _ from
        poissonCommonClockLaw_map_count_at r (bot_lt_iff_ne_bot.mpr hr) T]
    refine (prod_poisson_iid_any_mark_le ρ (measurableSet_xiEffectivePaintMark n) (r * T)).trans ?_
    have h := xiGenerationColourLaw_effectivePaintMark_rate_bound Ξm h₀ hfin n
    change (r : ℝ≥0∞) * ρ (xiEffectivePaintMark n) ≤ (n.choose 2 : ℝ≥0∞) * Ξm univ at h
    rw [show Ξm univ = Ξ (xiPaintingAnnulus m) from Measure.restrict_apply_univ _] at h
    rw [ENNReal.coe_mul]
    calc
      ((r : ℝ≥0∞) * (T : ℝ≥0∞)) * ρ (xiEffectivePaintMark n) =
          ((r : ℝ≥0∞) * ρ (xiEffectivePaintMark n)) * (T : ℝ≥0∞) := by ac_rfl
      _ ≤ ((n.choose 2 : ℝ≥0∞) * Ξ (xiPaintingAnnulus m)) * (T : ℝ≥0∞) :=
        mul_le_mul_left h _
      _ = _ := by ac_rfl

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
def xiIndependentAnnularClockLaw (Ξ : Measure RankedMass) : Measure (ℕ → XiAnnularClockInput) :=
  Measure.infinitePi (xiAnnularClockLaw Ξ)

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiIndependentAnnularClockLaw_ae_finite_effective (Ξ : Measure RankedMass)
    [IsFiniteMeasure Ξ] :
    ∀ᵐ u ∂xiIndependentAnnularClockLaw Ξ, ∀ (n l : ℕ),
      {m | u m ∈ xiAnnularEffectiveArrival n (l : ℝ≥0)}.Finite := by
  apply ae_all_iff.mpr
  intro n
  apply ae_all_iff.mpr
  intro l
  apply ae_finite_xiPaintingAnnulus_events _ Ξ
    (C := (n.choose 2 : ℝ≥0∞) * (l : ℝ≥0∞))
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _))
  intro m
  have hf : Measurable (fun z : ℝ≥0 → ℕ => poissonClockRightContinuous z (l : ℝ≥0)) :=
    (measurable_pi_apply (l : ℝ≥0)).comp measurable_poissonClockRightContinuous
  have hm : MeasurableSet (xiAnnularEffectiveArrival n (l : ℝ≥0)) :=
    hf.prodMap measurable_id (measurableSet_iid_hit (measurableSet_xiEffectivePaintMark n))
  change xiIndependentAnnularClockLaw Ξ ((fun u : ℕ → XiAnnularClockInput => u m) ⁻¹'
    xiAnnularEffectiveArrival n (l : ℝ≥0)) ≤ _
  rw [← Measure.map_apply (measurable_pi_apply m) hm]
  unfold xiIndependentAnnularClockLaw
  rw [Measure.infinitePi_map_eval]
  exact xiAnnularClockLaw_effectiveArrival_le Ξ m n l

end Rhone.Coalescent.ExchangeablePartition
