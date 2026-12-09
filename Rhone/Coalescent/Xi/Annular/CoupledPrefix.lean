/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.Annular.Stabilization
public import Rhone.Coalescent.Xi.SharedClock.GraphicalClocks

/-! # Coupled finite-prefix paths from annular and binary clocks -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent.ExchangeablePartition

open Filter Finset MeasureTheory Set
open scoped ENNReal NNReal

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
abbrev XiAnnularGraphicalInput := (ℕ → XiAnnularClockInput) × ((ℕ × ℕ) → ℝ≥0 → ℕ)

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
def xiAnnularGraphicalInputLaw (Ξ : Measure RankedMass) (κ : ℝ≥0) :
    Measure XiAnnularGraphicalInput :=
  (xiIndependentAnnularClockLaw Ξ).prod
    (Measure.infinitePi fun _ : ℕ × ℕ =>
      if κ = 0 then Measure.dirac (fun _ => 0) else poissonCommonClockLaw κ)

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
instance xiAnnularGraphicalInputLaw_isProbabilityMeasure (Ξ : Measure RankedMass)
    [IsFiniteMeasure Ξ] (κ : ℝ≥0) : IsProbabilityMeasure (xiAnnularGraphicalInputLaw Ξ κ) := by
  dsimp only [xiAnnularGraphicalInputLaw, xiIndependentAnnularClockLaw]
  infer_instance

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
abbrev XiAnnularGraphicalEvent := (ℕ × ℕ) ⊕ XiSharedEvent

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
def xiAnnularBinaryInput (u : XiAnnularGraphicalInput) : XiSharedClockInput :=
  (fun i => i.elim (fun _ => 0) u.2, fun _ _ => 0)

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
def xiAnnularGraphicalArrival (u : XiAnnularGraphicalInput) :
    XiAnnularGraphicalEvent → ℝ≥0∞
  | .inl (m, k) => xiSharedArrival (fun _ => (u.1 m).1, (u.1 m).2) (none, k)
  | .inr e => xiSharedArrival (xiAnnularBinaryInput u) e

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
def xiAnnularGraphicalColour (u : XiAnnularGraphicalInput) :
    XiAnnularGraphicalEvent → ℕ → ℕ
  | .inl (m, k) => (u.1 m).2 k
  | .inr e => xiSharedEventColour (xiAnnularBinaryInput u).2 e

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
def xiAnnularGraphicalEventLE (u : XiAnnularGraphicalInput)
    (a b : XiAnnularGraphicalEvent) : Prop :=
  toLex (xiAnnularGraphicalArrival u a, Encodable.encode a) ≤
    toLex (xiAnnularGraphicalArrival u b, Encodable.encode b)

instance (u : XiAnnularGraphicalInput) : DecidableRel (xiAnnularGraphicalEventLE u) :=
  fun _a _b => inferInstanceAs (Decidable (_ ≤ _))

instance (u : XiAnnularGraphicalInput) :
    IsTrans XiAnnularGraphicalEvent (xiAnnularGraphicalEventLE u) :=
  ⟨fun _ _ _ h k => le_trans (α := ℝ≥0∞ ×ₗ ℕ) h k⟩

instance (u : XiAnnularGraphicalInput) :
    Std.Antisymm (xiAnnularGraphicalEventLE u) where
  antisymm a b h k := by
    have he := le_antisymm (α := ℝ≥0∞ ×ₗ ℕ) h k
    exact Encodable.encode_injective (congrArg (fun p => (ofLex p).2) he)

instance (u : XiAnnularGraphicalInput) : Std.Total (xiAnnularGraphicalEventLE u) :=
  ⟨fun _ _ => le_total (α := ℝ≥0∞ ×ₗ ℕ) _ _⟩

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
def xiAnnularGraphicalEvents (u : XiAnnularGraphicalInput) (n : ℕ) (t : ℝ≥0)
    (A : Finset (ℕ × ℕ)) : Finset XiAnnularGraphicalEvent :=
  A.disjSum ((xiSharedEventFinset (xiAnnularBinaryInput u) n t).filter
    fun e => e.1.isSome)

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
def xiAnnularGraphicalReadPrefix (u : XiAnnularGraphicalInput) (n : ℕ) (t : ℝ≥0)
    (A : Finset (ℕ × ℕ)) : XiPrefixState n :=
  ((xiAnnularGraphicalEvents u n t A).sort (xiAnnularGraphicalEventLE u)).foldl
    (fun π e => xiLeastCoagulate π (xiAnnularGraphicalColour u e)) ⊥

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
def xiTruncatedAnnularEffectiveMarkFinset (u : ℕ → XiAnnularClockInput) (n M : ℕ)
    (t : ℝ≥0) : Finset (ℕ × ℕ) := by
  classical
  exact (range M).biUnion fun m =>
    (((range (poissonClockRightContinuous (u m).1 t)).filter fun k =>
       (u m).2 k ∈ xiEffectivePaintMark n).image (Prod.mk m))

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem mem_xiTruncatedAnnularEffectiveMarkFinset (u : ℕ → XiAnnularClockInput) (n M : ℕ)
    (t : ℝ≥0) (e : ℕ × ℕ) :
    e ∈ xiTruncatedAnnularEffectiveMarkFinset u n M t ↔
      e ∈ xiAnnularEffectiveMarkIds u n t ∩ {e | e.1 < M} := by
  rcases e with ⟨m, k⟩
  classical
  simp [xiTruncatedAnnularEffectiveMarkFinset, xiAnnularEffectiveMarkIds, and_left_comm, and_comm]

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
def xiTruncatedAnnularGraphicalPrefix (u : XiAnnularGraphicalInput) (n M : ℕ) (t : ℝ≥0) :
    XiPrefixState n :=
  xiAnnularGraphicalReadPrefix u n t (xiTruncatedAnnularEffectiveMarkFinset u.1 n M t)

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
def xiAnnularGraphicalPrefix (u : XiAnnularGraphicalInput) (n : ℕ) (t : ℝ≥0) :
    XiPrefixState n := by
  classical
  exact if h : (xiAnnularEffectiveMarkIds u.1 n t).Finite then
    xiAnnularGraphicalReadPrefix u n t h.toFinset else ⊥

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiTruncatedAnnularGraphicalPrefix_eventually_eq (u : XiAnnularGraphicalInput)
    (n : ℕ) {T : ℝ≥0} (hfin : (xiAnnularEffectiveMarkIds u.1 n T).Finite) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ t ≤ T,
      xiTruncatedAnnularGraphicalPrefix u n m t = xiAnnularGraphicalPrefix u n t := by
  classical
  obtain ⟨M, hM⟩ := xiAnnularEffectiveMarkIds_eventually_truncation hfin
  refine ⟨M, fun m hm t ht => ?_⟩
  have hf := hfin.subset (xiAnnularEffectiveMarkIds_mono u.1 n ht)
  rw [xiAnnularGraphicalPrefix, dite_eq_left hf, xiTruncatedAnnularGraphicalPrefix]
  congr 1
  ext e
  rw [mem_xiTruncatedAnnularEffectiveMarkFinset, hM m hm t ht, Set.Finite.mem_toFinset]

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiAnnularGraphicalInputLaw_ae_stabilization (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (κ : ℝ≥0) :
    ∀ᵐ u ∂xiAnnularGraphicalInputLaw Ξ κ, ∀ (n : ℕ) (T : ℝ≥0),
      ∃ M : ℕ, ∀ m ≥ M, ∀ t ≤ T,
        xiTruncatedAnnularGraphicalPrefix u n m t = xiAnnularGraphicalPrefix u n t := by
  have hae := xiIndependentAnnularClockLaw_ae_stabilization Ξ
  have hf :
      (xiAnnularGraphicalInputLaw Ξ κ).map Prod.fst = xiIndependentAnnularClockLaw Ξ := by
    unfold xiAnnularGraphicalInputLaw
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hma : AEMeasurable (@Prod.fst (ℕ → XiAnnularClockInput) ((ℕ × ℕ) → ℝ≥0 → ℕ))
      (xiAnnularGraphicalInputLaw Ξ κ) := measurable_fst.aemeasurable
  rw [← hf] at hae
  filter_upwards [ae_of_ae_map hma hae] with u hu
  exact fun n T => xiTruncatedAnnularGraphicalPrefix_eventually_eq u n (hu n T).1

end Rhone.Coalescent.ExchangeablePartition
