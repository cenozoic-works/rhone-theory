/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.Annular.ClockTraffic

/-! # Simultaneous stabilization of effective paintbox arrival lists -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent.ExchangeablePartition

open Filter MeasureTheory Set
open scoped NNReal

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
def xiAnnularEffectiveMarkIds (u : ℕ → XiAnnularClockInput) (n : ℕ) (t : ℝ≥0) :
    Set (ℕ × ℕ) :=
  {e | e.2 < poissonClockRightContinuous (u e.1).1 t ∧
    (u e.1).2 e.2 ∈ xiEffectivePaintMark n}

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiAnnularEffectiveMarkIds_mono (u : ℕ → XiAnnularClockInput) (n : ℕ) :
    Monotone (xiAnnularEffectiveMarkIds u n) := by
  intro s t hst e he
  exact ⟨he.1.trans_le (poissonClockRightContinuous_mono _ hst), he.2⟩

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem finite_xiAnnularEffectiveMarkIds {u : ℕ → XiAnnularClockInput} {n : ℕ} {T : ℝ≥0}
    (hfin : {m | u m ∈ xiAnnularEffectiveArrival n T}.Finite) :
    (xiAnnularEffectiveMarkIds u n T).Finite := by
  classical
  let P (m : ℕ) := Set.Iio (poissonClockRightContinuous (u m).1 T)
  have h : (⋃ m ∈ {m | u m ∈ xiAnnularEffectiveArrival n T}, Prod.mk m '' P m).Finite :=
    hfin.biUnion fun m _ => (Set.finite_Iio _).image _
  apply h.subset
  rintro ⟨m, k⟩ hk
  exact mem_iUnion₂.mpr ⟨m, ⟨k, hk.1, hk.2⟩, k, hk.1, rfl⟩

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiAnnularEffectiveMarkIds_eventually_truncation
    {u : ℕ → XiAnnularClockInput} {n : ℕ} {T : ℝ≥0}
    (hfin : (xiAnnularEffectiveMarkIds u n T).Finite) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ t ≤ T,
      xiAnnularEffectiveMarkIds u n t ∩ {e | e.1 < m} = xiAnnularEffectiveMarkIds u n t := by
  classical
  let M := hfin.toFinset.sup Prod.fst + 1
  refine ⟨M, fun m hm t ht => inter_eq_left.mpr ?_⟩
  intro e he
  have hT := xiAnnularEffectiveMarkIds_mono u n ht he
  have he' : e ∈ hfin.toFinset := hfin.mem_toFinset.mpr hT
  exact (Nat.lt_succ_of_le (Finset.le_sup (f := Prod.fst) he')).trans_le hm

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiIndependentAnnularClockLaw_ae_stabilization (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] :
    ∀ᵐ u ∂xiIndependentAnnularClockLaw Ξ, ∀ (n : ℕ) (T : ℝ≥0),
      (xiAnnularEffectiveMarkIds u n T).Finite ∧
      ∃ M : ℕ, ∀ m ≥ M, ∀ t ≤ T,
        xiAnnularEffectiveMarkIds u n t ∩ {e | e.1 < m} = xiAnnularEffectiveMarkIds u n t := by
  filter_upwards [xiIndependentAnnularClockLaw_ae_finite_effective Ξ] with u hu
  intro n T
  obtain ⟨l, hl⟩ := exists_nat_ge T
  have hfin := (finite_xiAnnularEffectiveMarkIds (hu n l)).subset
    (xiAnnularEffectiveMarkIds_mono u n hl)
  exact ⟨hfin, xiAnnularEffectiveMarkIds_eventually_truncation hfin⟩

end Rhone.Coalescent.ExchangeablePartition
