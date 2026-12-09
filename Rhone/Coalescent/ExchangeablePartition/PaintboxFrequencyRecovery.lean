/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.ExchangeablePartition.PaintboxMeasure
public import Mathlib.Probability.StrongLaw

/-! # Recovery of paintbox block frequencies -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

/-- Source: berestycki2009, sec. 1.1, pp. 9, 11. -/
noncomputable def blockFrequency (R : EInf) (i n : ℕ) : ℝ :=
  by
    classical
    exact (∑ j ∈ Finset.range n, if R.r i j then (1 : ℝ) else 0) / n

/-- Source: berestycki2009, sec. 1.1, p. 9. -/
theorem iidColourMeasure_colour_frequency (p : PMF ℕ) (c : ℕ) :
    ∀ᵐ z ∂iidColourMeasure p,
      Tendsto (fun n : ℕ =>
        (∑ j ∈ Finset.range n, if z j = c then (1 : ℝ) else 0) / n)
        atTop (𝓝 (p c).toReal) := by
  classical
  let f : ℕ → ℝ := fun x => if x = c then 1 else 0
  have hf : Measurable f := Measurable.of_discrete
  have hmeas (j : ℕ) : Measurable (fun z : ℕ → ℕ => f (z j)) :=
    hf.comp (measurable_pi_apply j)
  have hint : Integrable (fun z : ℕ → ℕ => f (z 0)) (iidColourMeasure p) := by
    have heq : (fun z : ℕ → ℕ => f (z 0)) =
        {z : ℕ → ℕ | z 0 = c}.indicator (fun _ => (1 : ℝ)) := by
      funext z
      simp [f, Set.indicator_apply]
    rw [heq]
    exact (integrable_const 1).indicator
      (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const)
  have hind : iIndepFun (fun j : ℕ => fun z : ℕ → ℕ => f (z j))
      (iidColourMeasure p) :=
    (iidColourMeasure_iIndepFun p).comp (fun _ => f) (fun _ => hf)
  have hid (j : ℕ) : IdentDistrib (fun z : ℕ → ℕ => f (z j))
      (fun z : ℕ → ℕ => f (z 0)) (iidColourMeasure p) (iidColourMeasure p) := by
    exact (show IdentDistrib (fun z : ℕ → ℕ => z j) (fun z => z 0)
      (iidColourMeasure p) (iidColourMeasure p) from
      ⟨(measurable_pi_apply j).aemeasurable, (measurable_pi_apply 0).aemeasurable,
        (iidColourMeasure_map_eval p j).trans (iidColourMeasure_map_eval p 0).symm⟩).comp hf
  have hav : (∫ z, f (z 0) ∂iidColourMeasure p) = (p c).toReal := by
    rw [← integral_map (measurable_pi_apply 0).aemeasurable hf.aestronglyMeasurable,
      iidColourMeasure_map_eval]
    have heq : f = ({c} : Set ℕ).indicator (fun _ => (1 : ℝ)) := by
      funext x
      simp [f, Set.indicator_apply]
    rw [heq, integral_indicator_const 1 (measurableSet_singleton c)]
    simp [Measure.real, PMF.toMeasure_apply_singleton]
  have hlln := strong_law_ae_real (μ := iidColourMeasure p)
    (fun (j : ℕ) (z : ℕ → ℕ) => f (z j)) hint
    (fun i j hij => hind.indepFun hij) hid
  rw [hav] at hlln
  exact hlln

/-- Source: berestycki2009, sec. 1.1, p. 9. -/
theorem blockFrequency_paintboxRel_of_pos (z : ℕ → ℕ) (i : ℕ) (hi : 0 < z i)
    (n : ℕ) :
    blockFrequency (paintboxRel z) i n =
      (∑ j ∈ Finset.range n, if z j = z i then (1 : ℝ) else 0) / n := by
  classical
  unfold blockFrequency
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have heq : (paintboxRel z).r i j ↔ z j = z i := by
    rw [paintboxRel_rel]
    constructor
    · rintro (rfl | ⟨h, _⟩)
      · rfl
      · exact h.symm
    · intro h
      exact Or.inr ⟨h.symm, hi⟩
  simp only [heq]

/-- Source: berestycki2009, sec. 1.1, p. 9. -/
theorem blockFrequency_paintboxRel_dust (z : ℕ → ℕ) (i : ℕ) (hi : z i = 0) :
    Tendsto (blockFrequency (paintboxRel z) i) atTop (𝓝 0) := by
  classical
  apply (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).congr'
  filter_upwards [eventually_gt_atTop i] with n hn
  unfold blockFrequency
  have heq : (∑ j ∈ Finset.range n,
      if (paintboxRel z).r i j then (1 : ℝ) else 0) = 1 := by
    simp [paintboxRel_rel, hi, hn]
  rw [heq]

/-- Source: berestycki2009, sec. 1.1, pp. 9, 11. -/
theorem iidColourMeasure_block_frequency (p : PMF ℕ) :
    ∀ᵐ z ∂iidColourMeasure p, ∀ i : ℕ,
      Tendsto (blockFrequency (paintboxRel z) i) atTop
        (𝓝 (if z i = 0 then 0 else (p (z i)).toReal)) := by
  classical
  have hall := ae_all_iff.mpr (iidColourMeasure_colour_frequency p)
  filter_upwards [hall] with z hz i
  by_cases hi : z i = 0
  · simpa only [hi, ↓reduceIte] using blockFrequency_paintboxRel_dust z i hi
  · simpa only [hi, ↓reduceIte,
      show blockFrequency (paintboxRel z) i = _ from
        funext (blockFrequency_paintboxRel_of_pos z i (Nat.pos_of_ne_zero hi))] using hz (z i)

/-- Source: berestycki2009, sec. 1.1, p. 11. -/
theorem measurable_blockFrequency (i n : ℕ) : Measurable (fun R => blockFrequency R i n) := by
  classical
  change Measurable (fun R : EInf =>
    (∑ j ∈ Finset.range n, if R.r i j then (1 : ℝ) else 0) / (n : ℝ))
  exact (Finset.measurable_sum (Finset.range n) fun j hj =>
    Measurable.ite (measurable_rel i j) measurable_const measurable_const).div_const (n : ℝ)

/-- Source: berestycki2009, sec. 1.1, p. 11. -/
noncomputable def blockMass (R : EInf) (i : ℕ) : ℝ≥0∞ :=
  limsup (fun n => ENNReal.ofReal (blockFrequency R i n)) atTop

/-- Source: berestycki2009, sec. 1.1, p. 11. -/
theorem measurable_blockMass (i : ℕ) : Measurable (fun R => blockMass R i) := by
  exact Measurable.limsup (fun n => ENNReal.measurable_ofReal.comp
    (measurable_blockFrequency i n))

/-- Source: berestycki2009, sec. 1.1, pp. 9, 11. -/
theorem iidColourMeasure_blockMass (p : PMF ℕ) :
    ∀ᵐ z ∂iidColourMeasure p, ∀ i : ℕ,
      blockMass (paintboxRel z) i = if z i = 0 then 0 else p (z i) := by
  filter_upwards [iidColourMeasure_block_frequency p] with z hz i
  have ht := (ENNReal.tendsto_ofReal (hz i)).limsup_eq
  simpa only [blockMass, apply_ite ENNReal.ofReal, ENNReal.ofReal_zero,
    ENNReal.ofReal_toReal (PMF.apply_ne_top p (z i))] using ht

/-- Source: berestycki2009, sec. 1.1, p. 9. -/
theorem iidColourMeasure_positive_colours_observed (p : PMF ℕ) :
    ∀ᵐ z ∂iidColourMeasure p, ∀ c : ℕ, 0 < p c → ∃ i : ℕ, z i = c := by
  have hall := ae_all_iff.mpr (iidColourMeasure_colour_frequency p)
  filter_upwards [hall] with z hz c hc
  by_contra hnone
  push Not at hnone
  have hzero : (fun n : ℕ =>
      (∑ j ∈ Finset.range n, if z j = c then (1 : ℝ) else 0) / n) = fun _ => 0 := by
    funext n
    simp [hnone]
  have heq : (p c).toReal = 0 := tendsto_nhds_unique (hz c)
    (by rw [hzero]; exact tendsto_const_nhds)
  exact (ne_of_gt (ENNReal.toReal_pos hc.ne' (p.apply_ne_top c))) heq

/-- Source: berestycki2009, sec. 1.1, p. 9. -/
theorem iidColourMeasure_sampled_colours_positive (p : PMF ℕ) :
    ∀ᵐ z ∂iidColourMeasure p, ∀ i : ℕ, 0 < p (z i) := by
  have hs : ∀ᵐ c ∂p.toMeasure, 0 < p c := by
    apply (mem_ae_iff_prob_eq_one (MeasurableSet.of_discrete :
      MeasurableSet {c : ℕ | 0 < p c})).mpr
    exact (p.toMeasure_apply_eq_one_iff MeasurableSet.of_discrete).mpr
      (fun c hc => (p.apply_pos_iff c).mpr hc)
  apply ae_all_iff.mpr
  intro i
  exact ae_of_ae_map (μ := iidColourMeasure p) (f := fun z : ℕ → ℕ => z i)
    (measurable_pi_apply i).aemeasurable (by rwa [iidColourMeasure_map_eval])

/-- Source: berestycki2009, sec. 1.1, pp. 9, 11. -/
theorem iidColourMeasure_blockMass_zero_iff (p : PMF ℕ) :
    ∀ᵐ z ∂iidColourMeasure p, ∀ i : ℕ,
      blockMass (paintboxRel z) i = 0 ↔ z i = 0 := by
  filter_upwards [iidColourMeasure_blockMass p,
    iidColourMeasure_sampled_colours_positive p] with z hm hp i
  rw [hm i]
  by_cases hi : z i = 0
  · simp [hi]
  · simp [hi, ne_of_gt (hp i)]

/-- Source: berestycki2009, sec. 1.1, p. 11. -/
noncomputable def dustFrequency (R : EInf) (n : ℕ) : ℝ := by
  classical
  exact (∑ j ∈ Finset.range n, if blockMass R j = 0 then (1 : ℝ) else 0) / n

/-- Source: berestycki2009, sec. 1.1, p. 11. -/
theorem measurable_dustFrequency (n : ℕ) : Measurable (fun R => dustFrequency R n) := by
  classical
  change Measurable (fun R : EInf =>
    (∑ j ∈ Finset.range n, if blockMass R j = 0 then (1 : ℝ) else 0) / (n : ℝ))
  exact (Finset.measurable_sum (Finset.range n) fun j hj =>
    Measurable.ite (measurableSet_eq_fun (measurable_blockMass j) measurable_const)
      measurable_const measurable_const).div_const (n : ℝ)

/-- Source: berestycki2009, sec. 1.1, p. 11. -/
theorem iidColourMeasure_dust_frequency (p : PMF ℕ) :
    ∀ᵐ z ∂iidColourMeasure p,
      Tendsto (dustFrequency (paintboxRel z)) atTop (𝓝 (p 0).toReal) := by
  classical
  filter_upwards [iidColourMeasure_blockMass_zero_iff p,
    iidColourMeasure_colour_frequency p 0] with z hm hf
  have heq : dustFrequency (paintboxRel z) =
      (fun n : ℕ => (∑ j ∈ Finset.range n,
        if z j = 0 then (1 : ℝ) else 0) / n) := by
    funext n
    unfold dustFrequency
    simp_rw [hm]
  rwa [heq]

/-- Source: berestycki2009, sec. 1.1, p. 11. -/
theorem paintboxLaw_dust_frequency (p : PMF ℕ) :
    ∀ᵐ R ∂paintboxLaw p, Tendsto (dustFrequency R) atTop (𝓝 (p 0).toReal) := by
  apply (ae_map_iff (measurable_paintboxRel
    (fun i => measurable_pi_apply i)).aemeasurable ?_).mpr
  · exact iidColourMeasure_dust_frequency p
  · exact measurableSet_tendsto_fun measurable_dustFrequency measurable_const

/-- Source: berestycki2009, sec. 1.1, p. 11. -/
theorem paintboxLaw_block_frequency_exists (p : PMF ℕ) :
    ∀ᵐ R ∂paintboxLaw p, ∀ i : ℕ, ∃ a : ℝ,
      Tendsto (blockFrequency R i) atTop (𝓝 a) := by
  apply (ae_map_iff (measurable_paintboxRel
    (fun i => measurable_pi_apply i)).aemeasurable ?_).mpr
  · filter_upwards [iidColourMeasure_block_frequency p] with z hz i
    exact ⟨_, hz i⟩
  · have hmeas : MeasurableSet (⋂ i : ℕ,
        {R : EInf | ∃ a : ℝ, Tendsto (blockFrequency R i) atTop (𝓝 a)}) :=
      MeasurableSet.iInter fun i =>
        measurableSet_exists_tendsto (fun n => measurable_blockFrequency i n)
    simpa only [Set.ofPred_forall] using hmeas

/-- Source: berestycki2009, sec. 1.1, p. 11. -/
noncomputable def dustMass (R : EInf) : ℝ≥0∞ :=
  limsup (fun n => ENNReal.ofReal (dustFrequency R n)) atTop

/-- Source: berestycki2009, sec. 1.1, p. 11. -/
theorem measurable_dustMass : Measurable dustMass := by
  exact Measurable.limsup (fun n => ENNReal.measurable_ofReal.comp
    (measurable_dustFrequency n))

/-- Source: berestycki2009, sec. 1.1, p. 11. -/
theorem iidColourMeasure_dustMass (p : PMF ℕ) :
    ∀ᵐ z ∂iidColourMeasure p, dustMass (paintboxRel z) = p 0 := by
  filter_upwards [iidColourMeasure_dust_frequency p] with z hz
  have ht := (ENNReal.tendsto_ofReal hz).limsup_eq
  simpa only [dustMass, ENNReal.ofReal_toReal (p.apply_ne_top 0)] using ht

/-- Source: berestycki2009, sec. 1.1, p. 11. -/
theorem paintboxLaw_dustMass (p : PMF ℕ) :
    ∀ᵐ R ∂paintboxLaw p, dustMass R = p 0 := by
  filter_upwards [paintboxLaw_dust_frequency p] with R hR
  have ht := (ENNReal.tendsto_ofReal hR).limsup_eq
  simpa only [dustMass, ENNReal.ofReal_toReal (p.apply_ne_top 0)] using ht

end Rhone.Coalescent.ExchangeablePartition
