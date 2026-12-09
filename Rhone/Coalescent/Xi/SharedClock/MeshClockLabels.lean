/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.SharedClock.MeshTaggedDriver

/-! # Identifying merged source tags with the visible independent clocks -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent.ExchangeablePartition

open Finset MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
def xiHybridSourceClock (n : ℕ) : XiHybridSource n → xiSharedClockPrefix n
  | none => ⟨none, mem_insert_self _ _⟩
  | some p => ⟨some (p.val.1.val, p.val.2.val),
      mem_insert_of_mem (mem_image.mpr ⟨p.val, p.property, rfl⟩)⟩

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiHybridSourceClock_injective (n : ℕ) :
    Function.Injective (xiHybridSourceClock n) := by
  intro p q hp
  have hv := congrArg Subtype.val hp
  cases p <;> cases q
  · rfl
  · cases hv
  · cases hv
  · rename_i p q
    have h : (p.val.1.val, p.val.2.val) = (q.val.1.val, q.val.2.val) := Option.some.inj hv
    exact congrArg some (Subtype.ext (Prod.ext (Fin.ext (congrArg Prod.fst h))
      (Fin.ext (congrArg Prod.snd h))))

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiHybridSourceClock_surjective (n : ℕ) :
    Function.Surjective (xiHybridSourceClock n) := by
  rintro ⟨v, hv⟩
  rcases mem_insert.mp hv with he | he
  · exact ⟨none, Subtype.ext he.symm⟩
  · obtain ⟨a, ha, he⟩ := mem_image.mp he
    exact ⟨some ⟨a, ha⟩, Subtype.ext he⟩

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
def xiHybridSourceClockEquiv (n : ℕ) : XiHybridSource n ≃ xiSharedClockPrefix n :=
  Equiv.ofBijective (xiHybridSourceClock n)
    ⟨xiHybridSourceClock_injective n, xiHybridSourceClock_surjective n⟩

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiHybridSourceClock_rate (Ξ : Measure RankedMass) (κ : ℝ≥0) (n : ℕ)
    (i : XiHybridSource n) :
    xiSharedClockRate Ξ κ (xiHybridSourceClock n i) = xiHybridSourceRate Ξ κ n i := by
  cases i <;> rfl

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiSharedClockPrefix_rate_sum (Ξ : Measure RankedMass) (κ : ℝ≥0) (n : ℕ)
    (hfin : xiEventIntensityMeasure Ξ Set.univ ≠ ∞) :
    ∑ i : xiSharedClockPrefix n, xiSharedClockRate Ξ κ i = xiHybridRate Ξ κ n := by
  rw [← xiHybridSourceRate_sum Ξ κ n hfin]
  exact (Fintype.sum_equiv (xiHybridSourceClockEquiv n) _ _
    (fun i => (xiHybridSourceClock_rate Ξ κ n i).symm)).symm

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
def xiRenderVisibleClock {n : ℕ} (u : xiSharedClockPrefix n × (ℕ → ℕ)) : ℕ → ℕ :=
  match u.1.val with
  | none => u.2
  | some (a, b) => xiBinaryColour a b

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiRenderVisibleClock_clockEquiv {n : ℕ} (i : XiHybridSource n) (z : ℕ → ℕ) :
    xiRenderVisibleClock (xiHybridSourceClockEquiv n i, z) = xiRenderHybridSource (i, z) := by
  cases i <;> rfl

local instance (n : ℕ) : MeasurableSpace (XiHybridSource n) := ⊤
local instance (n : ℕ) : DiscreteMeasurableSpace (XiHybridSource n) := ⟨fun _ => trivial⟩
local instance (n : ℕ) : MeasurableSpace (xiSharedClockPrefix n) := ⊤
local instance (n : ℕ) : DiscreteMeasurableSpace (xiSharedClockPrefix n) := ⟨fun _ => trivial⟩

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem map_xiHybridSourceClockEquiv (Ξ : Measure RankedMass) (κ : ℝ≥0) (n : ℕ)
    (h₀ : xiEventIntensityMeasure Ξ Set.univ ≠ 0) (hfin : xiEventIntensityMeasure Ξ Set.univ ≠ ∞) :
    (finiteRateTagLaw (xiHybridSourceRate Ξ κ n)).map (xiHybridSourceClockEquiv n) =
      finiteRateTagLaw (fun i : xiSharedClockPrefix n => xiSharedClockRate Ξ κ i) := by
  let e := xiHybridSourceClockEquiv n
  let r (i : xiSharedClockPrefix n) := xiSharedClockRate Ξ κ i
  have hp := xiHybridRate_pos Ξ κ n h₀ hfin
  let _ := finiteRateTagLaw_probability (xiHybridSourceRate Ξ κ n) (by
    rw [xiHybridSourceRate_sum Ξ κ n hfin]
    exact hp)
  let _ := finiteRateTagLaw_probability r (by
    rw [xiSharedClockPrefix_rate_sum Ξ κ n hfin]
    exact hp)
  apply Measure.ext_of_singleton
  intro i
  have he : e ⁻¹' {i} = {e.symm i} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h => e.injective (h.trans (e.apply_symm_apply i).symm),
      fun h => (congrArg e h).trans (e.apply_symm_apply i)⟩
  rw [Measure.map_apply (measurable_of_countable e) (measurableSet_singleton i), he]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change (finiteRateTagLaw (xiHybridSourceRate Ξ κ n)).real {e.symm i} =
    (finiteRateTagLaw r).real {i}
  rw [finiteRateTagLaw_real_singleton, finiteRateTagLaw_real_singleton,
    ← NNReal.coe_sum, ← NNReal.coe_sum, xiHybridSourceRate_sum Ξ κ n hfin,
    xiSharedClockPrefix_rate_sum Ξ κ n hfin]
  have hr : xiHybridSourceRate Ξ κ n (e.symm i) = r i := by
    rw [← xiHybridSourceClock_rate]
    change r (e (e.symm i)) = r i
    rw [e.apply_symm_apply]
  rw [hr]

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiRenderVisibleClock_map (Ξ : Measure RankedMass) (κ : ℝ≥0) (n : ℕ)
    (h₀ : xiEventIntensityMeasure Ξ Set.univ ≠ 0) (hfin : xiEventIntensityMeasure Ξ Set.univ ≠ ∞) :
    ((finiteRateTagLaw (fun i : xiSharedClockPrefix n => xiSharedClockRate Ξ κ i)).prod
      (xiGenerationColourLaw Ξ (xiPaintboxEventRate Ξ)⁻¹)).map xiRenderVisibleClock =
        xiHybridColourLaw Ξ κ n := by
  let τ := finiteRateTagLaw (xiHybridSourceRate Ξ κ n)
  let ρ := xiGenerationColourLaw Ξ (xiPaintboxEventRate Ξ)⁻¹
  let e := xiHybridSourceClockEquiv n
  let _ : IsProbabilityMeasure τ := finiteRateTagLaw_probability (xiHybridSourceRate Ξ κ n) (by
    rw [xiHybridSourceRate_sum Ξ κ n hfin]
    exact xiHybridRate_pos Ξ κ n h₀ hfin)
  let _ : IsProbabilityMeasure ρ := xiGenerationColourLaw_isProbabilityMeasure Ξ _
    (xiPaintboxEventRate_inv_mul_intensity Ξ h₀ hfin).le
  have he : Measurable e := measurable_of_countable _
  have hf : Measurable (xiRenderVisibleClock (n := n)) := by
    apply measurable_from_prod_countable_right
    rintro ⟨(_ | ⟨a, b⟩), hi⟩
    · exact measurable_id
    · exact measurable_const
  rw [← map_xiHybridSourceClockEquiv Ξ κ n h₀ hfin]
  change ((τ.map e).prod ρ).map xiRenderVisibleClock = _
  rw [← show ρ.map id = ρ from Measure.map_id, Measure.map_prod_map τ ρ he measurable_id,
    Measure.map_map hf (he.prodMap measurable_id)]
  have hrender : xiRenderVisibleClock ∘ Prod.map e id = xiRenderHybridSource :=
    funext fun u => xiRenderVisibleClock_clockEquiv u.1 u.2
  rw [hrender]
  exact xiRenderHybridSource_map Ξ κ n h₀ hfin

end Rhone.Coalescent.ExchangeablePartition
