/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.PaintingAnnuli
public import Rhone.Coalescent.Xi.PoissonPaintboxGenealogy

/-! # Effective paintbox marks and their finite-prefix rate -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent.ExchangeablePartition

open Finset MeasureTheory Rhone.Coalescent Rhone.MarkovChain Set
open scoped ENNReal NNReal

attribute [local instance] xiPartitionMeasurableSpace xiPartitionDiscreteMeasurableSpace

private theorem leastRepresentative_part_eq {n : ℕ} (π : XiPrefixState n) (i j : Fin n) :
    (xiLeastRepresentative π i).val = (xiLeastRepresentative π j).val ↔
      π.part i = π.part j := by
  have hi : xiLeastRepresentative π i ∈ π.part i := Finset.min'_mem _ _
  have hj : xiLeastRepresentative π j ∈ π.part j := Finset.min'_mem _ _
  constructor
  · intro h
    rw [Fin.ext h] at hi
    exact (π.part_eq_of_mem (π.part_mem.mpr (Finset.mem_univ i)) hi).symm.trans
      (π.part_eq_of_mem (π.part_mem.mpr (Finset.mem_univ j)) hj)
  · intro h
    apply congrArg Fin.val
    exact le_antisymm (Finset.min'_le _ _ (h.symm ▸ hj)) (Finset.min'_le _ _ (h ▸ hi))

private theorem leastRepresentative_bot {n : ℕ} (i : Fin n) :
    xiLeastRepresentative (⊥ : XiPrefixState n) i = i := by
  have hmem := (⊥ : XiPrefixState n).part_mem.mpr (Finset.mem_univ i)
  obtain ⟨j, _, hj⟩ := Finpartition.mem_bot_iff.mp hmem
  have h : xiLeastRepresentative (⊥ : XiPrefixState n) i ∈
      (⊥ : XiPrefixState n).part i := min'_mem _ _
  have hi := (⊥ : XiPrefixState n).mem_part (Finset.mem_univ i)
  rw [← hj, Finset.mem_singleton] at h hi
  exact h.trans hi.symm

private theorem leastCoagulate_part {n : ℕ} (π : XiPrefixState n) (z : ℕ → ℕ) (i j : Fin n) :
    j ∈ (xiLeastCoagulate π z).part i ↔
      (paintboxRel z).r (xiLeastRepresentative π i).val (xiLeastRepresentative π j).val := by
  classical
  exact Finpartition.mem_part_ofSetoid_iff_rel

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
def xiEffectivePaintMark (n : ℕ) : Set (ℕ → ℕ) :=
  {z | xiLeastCoagulate (⊥ : XiPrefixState n) z ≠ ⊥}

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem measurableSet_xiEffectivePaintMark (n : ℕ) : MeasurableSet (xiEffectivePaintMark n) :=
  (measurable_xiLeastCoagulate (⊥ : XiPrefixState n) (measurableSet_singleton ⊥)).compl

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiLeastCoagulate_eq_self_of_notMem_effectivePaintMark {n : ℕ}
    (π : XiPrefixState n) {z : ℕ → ℕ} (hz : z ∉ xiEffectivePaintMark n) :
    xiLeastCoagulate π z = π := by
  have hbot : xiLeastCoagulate (⊥ : XiPrefixState n) z = ⊥ := not_not.mp hz
  apply finpartition_eq_of_mem_part_iff
  intro i j
  rw [leastCoagulate_part, mem_part_iff_part_eq, eq_comm (a := π.part j),
    ← leastRepresentative_part_eq]
  let a := xiLeastRepresentative π i
  let b := xiLeastRepresentative π j
  change (paintboxRel z).r a.val b.val ↔ a.val = b.val
  have hr := leastCoagulate_part (⊥ : XiPrefixState n) z a b
  rw [hbot, leastRepresentative_bot, leastRepresentative_bot] at hr
  constructor
  · intro h
    obtain ⟨q, _, hq⟩ := Finpartition.mem_bot_iff.mp
      ((⊥ : XiPrefixState n).part_mem.mpr (Finset.mem_univ a))
    have hb := hr.mpr h
    have ha := (⊥ : XiPrefixState n).mem_part (Finset.mem_univ a)
    rw [← hq, Finset.mem_singleton] at ha hb
    exact congrArg Fin.val (ha.trans hb.symm)
  · intro h
    exact (paintboxRel_rel _ _ _).mpr (Or.inl h)

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiGenerationColourLaw_effectivePaintMark_real (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (a : ℝ≥0) (ha : 0 < a) (h : (a : ℝ≥0∞) * xiEventIntensityMeasure Ξ univ ≤ 1) (n : ℕ) :
    (xiGenerationColourLaw Ξ a).real (xiEffectivePaintMark n) =
      (a : ℝ) * (xiPartitionChain (α := Fin n) Ξ).rate ⊥ := by
  let π : XiPrefixState n := ⊥
  let μ := xiGenerationColourLaw Ξ a
  let f := xiLeastCoagulate π
  have hf : Measurable f := measurable_xiLeastCoagulate π
  let _ : IsProbabilityMeasure μ := xiGenerationColourLaw_isProbabilityMeasure Ξ a h
  have he : μ.real (f ⁻¹' {π}) = 1 - (a : ℝ) * (xiPartitionChain (α := Fin n) Ξ).rate π := by
    rw [← map_measureReal_apply hf (measurableSet_singleton π)]
    change ((xiGenerationColourLaw Ξ a).map (xiLeastCoagulate π)).real {π} = _
    rw [xiGenerationColourLaw_map, xiPositiveClockLaw_matrix Ξ a ha h, Matrix.add_apply,
      Matrix.one_apply, ite_eq_left rfl, Matrix.smul_apply, smul_eq_mul, RateChain.rate]
    ring
  have htotal := probReal_add_probReal_compl (μ := μ) (hf (measurableSet_singleton π))
  change μ.real (f ⁻¹' {π}) + μ.real (xiEffectivePaintMark n) = 1 at htotal
  linarith

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiGenerationColourLaw_effectivePaintMark_rate_bound (Ξ : Measure RankedMass)
    [IsFiniteMeasure Ξ] (h₀ : xiEventIntensityMeasure Ξ univ ≠ 0)
    (hfin : xiEventIntensityMeasure Ξ univ ≠ ∞) (n : ℕ) :
    (xiPaintboxEventRate Ξ : ℝ≥0∞) *
      xiGenerationColourLaw Ξ (xiPaintboxEventRate Ξ)⁻¹ (xiEffectivePaintMark n) ≤
        (n.choose 2 : ℝ≥0∞) * Ξ univ := by
  let r := xiPaintboxEventRate Ξ
  let μ := xiGenerationColourLaw Ξ r⁻¹
  have hr : 0 < r := xiPaintboxEventRate_pos Ξ h₀ hfin
  have hnorm := (xiPaintboxEventRate_inv_mul_intensity Ξ h₀ hfin).le
  let _ : IsProbabilityMeasure μ := xiGenerationColourLaw_isProbabilityMeasure Ξ r⁻¹ hnorm
  apply (ENNReal.toReal_le_toReal
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _))
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (measure_ne_top _ _))).mp
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_natCast]
  change (r : ℝ) * μ.real (xiEffectivePaintMark n) ≤ n.choose 2 * (Ξ univ).toReal
  rw [show μ.real (xiEffectivePaintMark n) = _ from
    xiGenerationColourLaw_effectivePaintMark_real Ξ r⁻¹ (inv_pos.mpr hr) hnorm n,
    ← mul_assoc, NNReal.coe_inv, mul_inv_cancel₀ (by exact_mod_cast hr.ne'), one_mul]
  simpa only [Finpartition.card_bot, Finset.card_univ, Fintype.card_fin] using
    xiPartitionChain_rate_bound Ξ (⊥ : XiPrefixState n)

end Rhone.Coalescent.ExchangeablePartition
