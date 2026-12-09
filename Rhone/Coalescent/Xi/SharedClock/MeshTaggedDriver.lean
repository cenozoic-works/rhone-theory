/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.SharedClock.MeshPairedRows

/-! # A tagged driver whose colour projection is the exact hybrid driver -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent.ExchangeablePartition

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
def finiteRateTagLaw {I : Type*} [Fintype I] [MeasurableSpace I] (r : I → ℝ≥0) :
    Measure I :=
  ((∑ i, r i : ℝ≥0) : ℝ≥0∞)⁻¹ • ∑ i, (r i : ℝ≥0∞) • Measure.dirac i

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem finiteRateTagLaw_probability {I : Type*} [Fintype I] [MeasurableSpace I]
    (r : I → ℝ≥0) (hr : 0 < ∑ i, r i) : IsProbabilityMeasure (finiteRateTagLaw r) := by
  constructor
  simp only [finiteRateTagLaw, Measure.smul_apply, smul_eq_mul,
    Measure.finsetSum_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one,
    ← ENNReal.ofNNReal_finsetSum]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast hr.ne') ENNReal.coe_ne_top

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem finiteRateTagLaw_real_singleton {I : Type*} [Fintype I] [MeasurableSpace I]
    [MeasurableSingletonClass I] (r : I → ℝ≥0) (i : I) :
    (finiteRateTagLaw r).real {i} = (r i : ℝ) / ∑ j, (r j : ℝ) := by
  classical
  simp only [measureReal_def, finiteRateTagLaw, Measure.smul_apply, smul_eq_mul,
    Measure.finsetSum_apply, Measure.dirac_apply' _ (measurableSet_singleton i),
    Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply, mul_ite, mul_one, mul_zero,
    sum_ite_eq', mem_univ, ite_true, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.coe_toReal, NNReal.coe_sum]
  exact (div_eq_inv_mul _ _).symm

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
abbrev XiHybridSource (n : ℕ) := Option {p // p ∈ xiBinaryPairs n}

local instance (n : ℕ) : MeasurableSpace (XiHybridSource n) := ⊤
local instance (n : ℕ) : DiscreteMeasurableSpace (XiHybridSource n) :=
  ⟨fun _ => trivial⟩

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
def xiHybridSourceRate (Ξ : Measure RankedMass) (κ : ℝ≥0) (n : ℕ) : XiHybridSource n → ℝ≥0
  | none => xiPaintboxEventRate Ξ
  | some _ => κ

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiHybridSourceRate_sum (Ξ : Measure RankedMass) (κ : ℝ≥0) (n : ℕ)
    (hfin : xiEventIntensityMeasure Ξ Set.univ ≠ ∞) :
    ∑ i, xiHybridSourceRate Ξ κ n i = xiHybridRate Ξ κ n := by
  rw [Fintype.sum_option, xiHybridRate_eq Ξ κ n hfin]
  simp [xiHybridSourceRate, xiBinaryPairs_card, mul_comm]

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
def xiRenderHybridSource {n : ℕ} (v : XiHybridSource n × (ℕ → ℕ)) : ℕ → ℕ :=
  match v.1 with
  | none => v.2
  | some p => xiBinaryColour p.val.1.val p.val.2.val

private theorem measurable_xiRenderHybridSource (n : ℕ) :
    Measurable (xiRenderHybridSource (n := n)) := by
  apply measurable_from_prod_countable_right
  rintro (_ | p)
  · exact measurable_id
  · exact measurable_const

private theorem xiHybridColourIntensity_mass (Ξ : Measure RankedMass) (κ : ℝ≥0) (n : ℕ)
    (hfin : xiEventIntensityMeasure Ξ Set.univ ≠ ∞) :
    (xiHybridRate Ξ κ n : ℝ≥0∞) = xiHybridColourIntensity Ξ κ n Set.univ := by
  have hpaint : (xiPaintboxEventRate Ξ : ℝ≥0∞) = xiEventIntensityMeasure Ξ Set.univ :=
    ENNReal.coe_toNNReal hfin
  rw [xiHybridRate_eq Ξ κ n hfin, ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_natCast, hpaint,
    xiHybridColourIntensity, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    Measure.bind_apply MeasurableSet.univ (Kernel.aemeasurable _), xiBinaryColourIntensity,
    Measure.finsetSum_apply]
  simp [xiBinaryPairs_card]

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiRenderHybridSource_map (Ξ : Measure RankedMass) (κ : ℝ≥0) (n : ℕ)
    (h₀ : xiEventIntensityMeasure Ξ Set.univ ≠ 0) (hfin : xiEventIntensityMeasure Ξ Set.univ ≠ ∞) :
    ((finiteRateTagLaw (xiHybridSourceRate Ξ κ n)).prod
      (xiGenerationColourLaw Ξ (xiPaintboxEventRate Ξ)⁻¹)).map xiRenderHybridSource =
      xiHybridColourLaw Ξ κ n := by
  classical
  let ρ := xiGenerationColourLaw Ξ (xiPaintboxEventRate Ξ)⁻¹
  let _ : IsProbabilityMeasure ρ := xiGenerationColourLaw_isProbabilityMeasure Ξ _
    (xiPaintboxEventRate_inv_mul_intensity Ξ h₀ hfin).le
  let f := xiRenderHybridSource (n := n)
  let r := xiHybridSourceRate Ξ κ n
  have hf := measurable_xiRenderHybridSource n
  ext A hA
  rw [Measure.map_apply hf hA, Measure.prod_apply (hf hA), finiteRateTagLaw,
    lintegral_smul_measure, lintegral_finsetSum_measure]
  simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  rw [xiHybridSourceRate_sum Ξ κ n hfin, xiHybridColourIntensity_mass Ξ κ n hfin,
    xiHybridColourLaw, Measure.smul_apply, smul_eq_mul]
  congr 1
  rw [Fintype.sum_option]
  change (xiPaintboxEventRate Ξ : ℝ≥0∞) * ρ (Prod.mk none ⁻¹' (f ⁻¹' A)) +
    (∑ p : {p // p ∈ xiBinaryPairs n},
      (κ : ℝ≥0∞) * ρ (Prod.mk (some p) ⁻¹' (f ⁻¹' A))) =
      xiHybridColourIntensity Ξ κ n A
  have hpaint : Prod.mk (none : XiHybridSource n) ⁻¹' (f ⁻¹' A) = A := rfl
  rw [hpaint, ← mul_sum, xiHybridColourIntensity, Measure.add_apply, Measure.smul_apply,
    smul_eq_mul]
  congr 1
  · change (xiPaintboxEventRate Ξ : ℝ≥0∞) *
      xiGenerationColourLaw Ξ (xiPaintboxEventRate Ξ)⁻¹ A = _
    rw [xiGenerationColourLaw_at_event_rate Ξ h₀ hfin, Measure.smul_apply, smul_eq_mul,
      show (xiPaintboxEventRate Ξ : ℝ≥0∞) = xiEventIntensityMeasure Ξ Set.univ from
        ENNReal.coe_toNNReal hfin,
      ← mul_assoc, ENNReal.mul_inv_cancel h₀ hfin, one_mul]
  · rw [xiBinaryColourIntensity, Measure.finsetSum_apply]
    have he : (∑ p ∈ xiBinaryPairs n, Measure.dirac (xiBinaryColour p.1.val p.2.val) A) =
        ∑ p : {p // p ∈ xiBinaryPairs n},
          Measure.dirac (xiBinaryColour p.val.1.val p.val.2.val) A :=
      Finset.sum_subtype (xiBinaryPairs n) (fun _ => Iff.rfl) _
    rw [he]
    apply congrArg (fun x : ℝ≥0∞ => (κ : ℝ≥0∞) * x)
    apply sum_congr rfl
    intro p hp
    rw [Measure.dirac_apply' _ hA]
    change ρ ((fun _ : ℕ → ℕ => xiBinaryColour p.val.1.val p.val.2.val) ⁻¹' A) = _
    by_cases h : xiBinaryColour p.val.1.val p.val.2.val ∈ A
    · simp [Set.preimage_const_of_mem h, Set.indicator_of_mem h]
    · simp [Set.preimage_const_of_notMem h, Set.indicator_of_notMem h]

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiTaggedHybridColourStream_map (Ξ : Measure RankedMass) (κ : ℝ≥0) (n : ℕ)
    (h₀ : xiEventIntensityMeasure Ξ Set.univ ≠ 0) (hfin : xiEventIntensityMeasure Ξ Set.univ ≠ ∞) :
    (Measure.infinitePi (fun _ : ℕ => (finiteRateTagLaw (xiHybridSourceRate Ξ κ n)).prod
      (xiGenerationColourLaw Ξ (xiPaintboxEventRate Ξ)⁻¹))).map
      (fun v j => xiRenderHybridSource (v j)) =
      Measure.infinitePi (fun _ : ℕ => xiHybridColourLaw Ξ κ n) := by
  let _ := xiGenerationColourLaw_isProbabilityMeasure Ξ (xiPaintboxEventRate Ξ)⁻¹
    (xiPaintboxEventRate_inv_mul_intensity Ξ h₀ hfin).le
  let _ := finiteRateTagLaw_probability (xiHybridSourceRate Ξ κ n) (by
    rw [xiHybridSourceRate_sum Ξ κ n hfin]
    exact xiHybridRate_pos Ξ κ n h₀ hfin)
  rw [Measure.infinitePi_map_pi _ (fun _ => measurable_xiRenderHybridSource n)]
  simp_rw [xiRenderHybridSource_map Ξ κ n h₀ hfin]

end Rhone.Coalescent.ExchangeablePartition
