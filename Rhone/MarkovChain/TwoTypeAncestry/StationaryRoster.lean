/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.JumpProcesses.FiniteFiberStationaryLift
public import Rhone.MarkovChain.TwoTypeAncestry.RosterCountBridge
public import Rhone.MarkovChain.TwoTypeAncestry.CountStationary

/-! # Stationary law and count reversal of the two-type roster chain -/

@[expose] public section

noncomputable section

namespace Rhone.MarkovChain

open MeasureTheory ProbabilityTheory Finset Matrix

theorem twoTypeRosterCount_le {N : ℕ} (r : Fin N → Bool) : twoTypeRosterCount r ≤ N := by
  unfold twoTypeRosterCount
  simpa using Fintype.card_le_of_injective (fun x : {p // r p = true} => x.val)
    Subtype.val_injective

def twoTypeRosterCountIndex {N : ℕ} (r : Fin N → Bool) : Fin (N + 1) :=
  ⟨twoTypeRosterCount r, Nat.lt_succ_of_le (twoTypeRosterCount_le r)⟩

theorem twoTypeRosterCountIndex_surjective (N : ℕ) :
    Function.Surjective (twoTypeRosterCountIndex (N := N)) := by
  intro j
  let r (i : Fin N) := decide (i.val < j.val)
  refine ⟨r, Fin.ext ?_⟩
  change Fintype.card {i // r i = true} = j.val
  let e : Fin j.val ≃ {i // r i = true} :=
    { toFun := fun i => ⟨⟨i.val, by have := j.isLt; have := i.isLt; omega⟩, by simp [r]⟩
      invFun := fun i => ⟨i.val.val, by simpa [r] using i.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.card_congr e, Fintype.card_fin]

variable (N : ℕ) (w : ℝ) (hw : 0 ≤ w) (ρ ε : unitInterval)

local notation "Q" => twoTypeCountChain N w ρ ε hw ρ.property ε.property

def twoTypeRosterRow (r : Fin N → Bool) : Measure (Fin N → Bool) :=
  Measure.pi (fun _ => bernoulliMeasure true false
    ⟨highChildProb N w ρ ε (twoTypeRosterCount r),
      highChildProb_mem_Icc (twoTypeRosterCount_le r) hw ρ.property ε.property⟩)

instance (r : Fin N → Bool) : IsProbabilityMeasure (twoTypeRosterRow N w hw ρ ε r) := by
  unfold twoTypeRosterRow
  infer_instance

def twoTypeRosterChain : FinChain (Fin N → Bool) where
  P r s := (twoTypeRosterRow N w hw ρ ε r).real {s}
  nonneg _ _ := ENNReal.toReal_nonneg
  row_sum r := by
    rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]

theorem twoTypeRosterChain_lumps :
    (twoTypeRosterChain N w hw ρ ε).Lumps twoTypeRosterCountIndex Q := by
  intro r j
  let m := twoTypeRosterRow N w hw ρ ε r
  let p : unitInterval := ⟨highChildProb N w ρ ε (twoTypeRosterCount r),
      highChildProb_mem_Icc (twoTypeRosterCount_le r) hw ρ.property ε.property⟩
  have hmap : m.map twoTypeRosterCount = binomial N p :=
    iidBernoulliRosterCount_eq_binomial N p
  have he : (↑(univ.filter fun s => twoTypeRosterCountIndex s = j) : Set (Fin N → Bool)) =
      twoTypeRosterCount ⁻¹' {j.val} := by
    ext s
    simp [twoTypeRosterCountIndex, Fin.ext_iff]
  change (∑ s with twoTypeRosterCountIndex s = j, m.real {s}) = (Q).P (twoTypeRosterCountIndex r) j
  rw [sum_measureReal_singleton, he, ← map_measureReal_apply
    (measurable_of_countable _) (measurableSet_singleton j.val), hmap,
    binomial_real_singleton]
  rfl

theorem twoTypeRosterChain_fiber_constant (r s t : Fin N → Bool)
    (hst : twoTypeRosterCountIndex s = twoTypeRosterCountIndex t) :
    (twoTypeRosterChain N w hw ρ ε).P r s = (twoTypeRosterChain N w hw ρ ε).P r t := by
  obtain ⟨σ, hσ⟩ := exists_rosterRelabel s t (congrArg Fin.val hst)
  unfold twoTypeRosterChain twoTypeRosterRow Measure.real
  simp only [Measure.pi_singleton]
  congr 1
  let p : unitInterval := ⟨highChildProb N w ρ ε (twoTypeRosterCount r),
      highChildProb_mem_Icc (twoTypeRosterCount_le r) hw ρ.property ε.property⟩
  let μ := bernoulliMeasure true false p
  change (∏ i, μ {s i}) = ∏ i, μ {t i}
  calc
    _ = ∏ i, μ {t (σ i)} := by
      apply prod_congr rfl
      intro i _
      rw [hσ]
    _ = _ := Equiv.prod_comp σ (fun i => μ {t i})

theorem twoTypeRosterChain_eq_uniformLift :
    twoTypeRosterChain N w hw ρ ε =
      (Q).fiberLift twoTypeRosterCountIndex (FinChain.uniformFiberWeight twoTypeRosterCountIndex)
        (fun r => (FinChain.uniformFiberWeight_pos twoTypeRosterCountIndex r).le)
        (FinChain.sum_uniformFiberWeight _ (twoTypeRosterCountIndex_surjective N)) :=
  FinChain.eq_uniformFiberLift_of_lumps (twoTypeRosterCountIndex_surjective N)
    (twoTypeRosterChain_lumps N w hw ρ ε) (twoTypeRosterChain_fiber_constant N w hw ρ ε)

def twoTypeStationaryRosterWeight (π : Fin (N + 1) → ℝ) (r : Fin N → Bool) : ℝ :=
  π (twoTypeRosterCountIndex r) * FinChain.uniformFiberWeight twoTypeRosterCountIndex r

theorem twoTypeStationaryRosterWeight_nonneg (π : Fin (N + 1) → ℝ)
    (hπ₀ : ∀ j, 0 ≤ π j) (r : Fin N → Bool) : 0 ≤ twoTypeStationaryRosterWeight N π r :=
  mul_nonneg (hπ₀ _) (FinChain.uniformFiberWeight_pos twoTypeRosterCountIndex r).le

theorem twoTypeStationaryRosterWeight_sum (π : Fin (N + 1) → ℝ) (hπsum : ∑ j, π j = 1) :
    ∑ r, twoTypeStationaryRosterWeight N π r = 1 :=
  FinChain.fiberLift_stationary_sum twoTypeRosterCountIndex _
    (FinChain.sum_uniformFiberWeight _ (twoTypeRosterCountIndex_surjective N)) π hπsum

theorem twoTypeStationaryRosterWeight_stationary (π : Fin (N + 1) → ℝ) (hπ : π ᵥ* (Q).P = π) :
    twoTypeStationaryRosterWeight N π ᵥ* (twoTypeRosterChain N w hw ρ ε).P =
      twoTypeStationaryRosterWeight N π := by
  rw [twoTypeRosterChain_eq_uniformLift]
  exact FinChain.fiberLift_stationary Q _ _ _ _ π hπ

theorem twoTypeStationaryRosterWeight_count (π : Fin (N + 1) → ℝ) (j : Fin (N + 1)) :
    ∑ r with twoTypeRosterCountIndex r = j, twoTypeStationaryRosterWeight N π r = π j := by
  calc
    _ = ∑ r with twoTypeRosterCountIndex r = j,
        π j * FinChain.uniformFiberWeight twoTypeRosterCountIndex r := by
      apply sum_congr rfl
      intro r hr
      rw [twoTypeStationaryRosterWeight, (mem_filter.mp hr).2]
    _ = _ := by
      rw [← mul_sum, FinChain.sum_uniformFiberWeight _ (twoTypeRosterCountIndex_surjective N),
        mul_one]

theorem twoTypeRosterChain_reverse_eq_uniformLift (π : Fin (N + 1) → ℝ)
    (hπ₀ : ∀ j, 0 ≤ π j) (hπ : π ᵥ* (Q).P = π) :
    (twoTypeRosterChain N w hw ρ ε).stationaryReverse (twoTypeStationaryRosterWeight N π)
        (twoTypeStationaryRosterWeight_nonneg N π hπ₀)
        (twoTypeStationaryRosterWeight_stationary N w hw ρ ε π hπ) =
      ((Q).stationaryReverse π hπ₀ hπ).fiberLift twoTypeRosterCountIndex
        (FinChain.uniformFiberWeight twoTypeRosterCountIndex)
        (fun r => (FinChain.uniformFiberWeight_pos twoTypeRosterCountIndex r).le)
        (FinChain.sum_uniformFiberWeight _ (twoTypeRosterCountIndex_surjective N)) := by
  let f := twoTypeRosterCountIndex (N := N)
  let q := FinChain.uniformFiberWeight f
  let hp := fun r => FinChain.uniformFiberWeight_pos f r
  let hs := FinChain.sum_uniformFiberWeight f (twoTypeRosterCountIndex_surjective N)
  have he : twoTypeRosterChain N w hw ρ ε = (Q).fiberLift f q (fun x => (hp x).le) hs :=
    twoTypeRosterChain_eq_uniformLift N w hw ρ ε
  have htransport (A B : FinChain (Fin N → Bool)) (hAB : A = B)
      (hA : twoTypeStationaryRosterWeight N π ᵥ* A.P = twoTypeStationaryRosterWeight N π)
      (hB : twoTypeStationaryRosterWeight N π ᵥ* B.P = twoTypeStationaryRosterWeight N π) :
      A.stationaryReverse _ (twoTypeStationaryRosterWeight_nonneg N π hπ₀) hA =
        B.stationaryReverse _ (twoTypeStationaryRosterWeight_nonneg N π hπ₀) hB := by
    subst B
    rfl
  exact (htransport _ _ he _ (FinChain.fiberLift_stationary Q f q _ hs π hπ)).trans
    (FinChain.stationaryReverse_fiberLift Q f q hp hs π hπ₀ hπ)

theorem twoTypeRosterChain_reverse_lumps (π : Fin (N + 1) → ℝ)
    (hπ₀ : ∀ j, 0 ≤ π j) (hπ : π ᵥ* (Q).P = π) :
    ((twoTypeRosterChain N w hw ρ ε).stationaryReverse (twoTypeStationaryRosterWeight N π)
      (twoTypeStationaryRosterWeight_nonneg N π hπ₀)
      (twoTypeStationaryRosterWeight_stationary N w hw ρ ε π hπ)).Lumps
        twoTypeRosterCountIndex ((Q).stationaryReverse π hπ₀ hπ) := by
  rw [twoTypeRosterChain_reverse_eq_uniformLift N w hw ρ ε π hπ₀ hπ]
  exact FinChain.fiberLift_lumps _ _ _ _ _

end Rhone.MarkovChain
