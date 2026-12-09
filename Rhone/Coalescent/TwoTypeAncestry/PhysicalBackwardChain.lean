/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.TwoTypeAncestry.PhysicalLineageProjection

/-! # The exact backward chain on physical roster and sample labels -/

@[expose] public section

noncomputable section

namespace Rhone.MarkovChain.TwoTypeAugmented

open Finset MeasureTheory ProbabilityTheory Matrix
open Rhone.Coalescent

variable {N : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

variable (hN : 0 < N) (w : ℝ) (hw : 0 ≤ w) (ρ ε : unitInterval)

abbrev PhysicalState (N : ℕ) (α : Type*) := (Fin N → Bool) × (α → Fin N)

def rosterPairArray (r : Fin N → Bool) : Measure ((Fin N → Fin N) × (Fin N → Bool)) :=
  independentParentChildArrays (fun _ : Fin N => physicalRosterPair hN w hw ρ ε r)

instance (r : Fin N → Bool) : IsProbabilityMeasure (rosterPairArray hN w hw ρ ε r) := by
  unfold rosterPairArray
  infer_instance

theorem rosterPairArray_child_event (r c : Fin N → Bool) :
    rosterPairArray hN w hw ρ ε r (Prod.snd ⁻¹' {c}) = twoTypeRosterRow N w hw ρ ε r {c} := by
  rw [← Measure.map_apply measurable_snd (measurableSet_singleton c)]
  exact congrArg (fun μ => μ {c}) (physicalRosterArray_map_child hN w hw ρ ε r)

def conditionalPhysicalParentArrays (r c : Fin N → Bool) :
    Measure ((Fin N → Fin N) × (Fin N → Bool)) :=
  if rosterPairArray hN w hw ρ ε r (Prod.snd ⁻¹' {c}) = 0 then Measure.dirac (id, c)
  else ProbabilityTheory.cond (rosterPairArray hN w hw ρ ε r) (Prod.snd ⁻¹' {c})

instance (r c : Fin N → Bool) :
    IsProbabilityMeasure (conditionalPhysicalParentArrays hN w hw ρ ε r c) := by
  unfold conditionalPhysicalParentArrays
  split_ifs with h
  · infer_instance
  · exact cond_isProbabilityMeasure h

def physicalBackwardSampleRow (r c : Fin N → Bool) (f : α → Fin N) : Measure (α → Fin N) :=
  (conditionalPhysicalParentArrays hN w hw ρ ε r c).map (fun z => z.1 ∘ f)

instance (r c : Fin N → Bool) (f : α → Fin N) :
    IsProbabilityMeasure (physicalBackwardSampleRow hN w hw ρ ε r c f) := by
  unfold physicalBackwardSampleRow
  infer_instance

def physicalBackwardChain (R : FinChain (Fin N → Bool)) : FinChain (PhysicalState N α) where
  P x y := R.P x.1 y.1 * (physicalBackwardSampleRow hN w hw ρ ε y.1 x.1 x.2).real {y.2}
  nonneg x y := mul_nonneg (R.nonneg _ _) measureReal_nonneg
  row_sum x := by
    rw [Fintype.sum_prod_type]
    simp_rw [← mul_sum, sum_measureReal_singleton, Finset.coe_univ, probReal_univ, mul_one]
    exact R.row_sum x.1

theorem observed_likelihood_pos_of_rosterRow_ne_zero (r c : Fin N → Bool)
    (hobs : twoTypeRosterRow N w hw ρ ε r {c} ≠ 0) (i : Fin N) :
    0 < if c i then highChildProb N w ρ ε (twoTypeRosterCount r)
      else 1 - highChildProb N w ρ ε (twoTypeRosterCount r) := by
  let p := rosterChildParameter w hw ρ ε r
  have hprod : (∏ i : Fin N, bernoulliMeasure true false p {c i}) ≠ 0 := by
    change Measure.pi (fun _ : Fin N => bernoulliMeasure true false p) {c} ≠ 0 at hobs
    rwa [Measure.pi_singleton] at hobs
  have h := Finset.prod_ne_zero_iff.mp hprod i (mem_univ i)
  have hcoe (q : unitInterval) : ENNReal.ofReal (q : ℝ) = (unitInterval.toNNReal q : ENNReal) :=
    ENNReal.ofReal_eq_coe_nnreal q.property.1
  cases hb : c i with
  | true =>
    rw [hb, bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton true)
      (by simp) (by simp), ← hcoe] at h
    simpa [hb, p, rosterChildParameter] using ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr h)
  | false =>
    rw [hb, bernoulliMeasure_apply_of_notMem_of_mem p (measurableSet_singleton false)
      (by simp) (by simp), ← hcoe] at h
    simpa [hb, p, rosterChildParameter, unitInterval.coe_symm_eq] using
      ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr h)

theorem physicalBackwardSampleRow_map_lineages (r c : Fin N → Bool) (f : α → Fin N)
    (hobs : twoTypeRosterRow N w hw ρ ε r {c} ≠ 0) :
    (physicalBackwardSampleRow hN w hw ρ ε r c f).map (projectPhysicalLineages r) =
      conditionalRow hN w ρ ε hw ρ.property ε.property (twoTypeRosterCountIndex r)
        (projectPhysicalLineages c f) := by
  let x := projectPhysicalLineages c f
  obtain ⟨e, he⟩ := physical_retainedEmbedding f
  change ∀ i, e (blockOf x.partition i) = f i at he
  have htype (B : {B // B ∈ x.partition.parts}) : c (e B) = decide (B.val ∈ x.highBlocks) := by
    obtain ⟨i, hi⟩ := x.partition.nonempty_of_mem_parts B.property
    have hblock : blockOf x.partition i = B :=
      Subtype.ext (x.partition.part_eq_of_mem B.property hi)
    have hi' := projectPhysicalLineages_highBlock_iff c f i
    change (blockOf x.partition i).val ∈ x.highBlocks ↔ c (f i) = true at hi'
    rw [← hblock, he]
    cases hb : c (f i) <;> simp_all
  have hcond := conditional_physicalRosterStep hN x r c e htype hw ρ ε
    (observed_likelihood_pos_of_rosterRow_ne_zero w hw ρ ε r c hobs)
  have hpair : rosterPairArray hN w hw ρ ε r (Prod.snd ⁻¹' {c}) ≠ 0 := by
    rwa [rosterPairArray_child_event]
  unfold physicalBackwardSampleRow conditionalPhysicalParentArrays
  rw [ite_eq_right hpair, Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  have hm : projectPhysicalLineages r ∘ (fun z : (Fin N → Fin N) × (Fin N → Bool) => z.1 ∘ f) =
      fun z => assignmentOutput (twoTypeRosterCountIndex r) x
        (fun B => (rosterEnumeration r rfl).symm (z.1 (e B))) := by
    funext z
    exact projectPhysicalLineages_update r c f z.1 e he
  rw [hm]
  exact hcond

theorem physicalBackwardChain_lumps (R : FinChain (Fin N → Bool)) (C : FinChain (Fin (N + 1)))
    (hR : R.Lumps twoTypeRosterCountIndex C)
    (hRsupp : ∀ c r, R.P c r ≠ 0 → twoTypeRosterRow N w hw ρ ε r {c} ≠ 0) :
    (physicalBackwardChain (α := α) hN w hw ρ ε R).Lumps
      (fun z => projectPhysicalLineages z.1 z.2)
      (chain hN w ρ ε hw ρ.property ε.property C) := by
  classical
  intro x y
  let μ r := physicalBackwardSampleRow hN w hw ρ ε r x.1 x.2
  let ν := conditionalRow hN w ρ ε hw ρ.property ε.property y.count
    (projectPhysicalLineages x.1 x.2)
  have hpart (r : Fin N → Bool) :
      (∑ f : α → Fin N, if projectPhysicalLineages r f = y then R.P x.1 r * (μ r).real {f}
        else 0) = if twoTypeRosterCountIndex r = y.count then R.P x.1 r * ν.real {y} else 0 := by
    by_cases he : twoTypeRosterCountIndex r = y.count
    · rw [ite_eq_left he, ← sum_filter, ← mul_sum, sum_measureReal_singleton]
      have hset : (↑(univ.filter (fun f => projectPhysicalLineages r f = y)) : Set (α → Fin N)) =
          projectPhysicalLineages r ⁻¹' {y} := by ext f; simp
      rw [hset, ← map_measureReal_apply (measurable_of_countable _) (measurableSet_singleton y)]
      by_cases h0 : R.P x.1 r = 0
      · simp [h0]
      · have hmap := physicalBackwardSampleRow_map_lineages hN w hw ρ ε r x.1 x.2 (hRsupp _ _ h0)
        change (μ r).map (projectPhysicalLineages r) = _ at hmap
        rw [hmap, he]
    · rw [ite_eq_right he]
      apply sum_eq_zero
      intro f _
      have hy : projectPhysicalLineages r f ≠ y := fun h =>
        he (congrArg TwoTypeLineageState.count h)
      simp [hy]
  change (∑ z : PhysicalState N α with projectPhysicalLineages z.1 z.2 = y,
      R.P x.1 z.1 * (μ z.1).real {z.2}) =
    C.P (twoTypeRosterCountIndex x.1) y.count * ν.real {y}
  rw [sum_filter, Fintype.sum_prod_type]
  simp_rw [hpart]
  rw [← sum_filter, ← sum_mul, hR x.1 y.count]

theorem stationaryPhysicalBackwardChain_lumps (π : Fin (N + 1) → ℝ)
    (hπpos : ∀ j, 0 < π j)
    (hπ : π ᵥ* (twoTypeCountChain N w ρ ε hw ρ.property ε.property).P = π) :
    let Q := twoTypeCountChain N w ρ ε hw ρ.property ε.property
    let R := (twoTypeRosterChain N w hw ρ ε).stationaryReverse (twoTypeStationaryRosterWeight N π)
      (twoTypeStationaryRosterWeight_nonneg N π (fun j => (hπpos j).le))
      (twoTypeStationaryRosterWeight_stationary N w hw ρ ε π hπ)
    (physicalBackwardChain (α := α) hN w hw ρ ε R).Lumps
      (fun z => projectPhysicalLineages z.1 z.2)
      (chain hN w ρ ε hw ρ.property ε.property
        (Q.stationaryReverse π (fun j => (hπpos j).le) hπ)) := by
  dsimp
  apply physicalBackwardChain_lumps hN w hw ρ ε
  · exact twoTypeRosterChain_reverse_lumps N w hw ρ ε π (fun j => (hπpos j).le) hπ
  · intro c r hrev hf
    have hp : 0 < twoTypeStationaryRosterWeight N π c :=
      mul_pos (hπpos _) (FinChain.uniformFiberWeight_pos twoTypeRosterCountIndex c)
    have hz : (twoTypeRosterChain N w hw ρ ε).P r c = 0 := by
      change (twoTypeRosterRow N w hw ρ ε r {c}).toReal = 0
      rw [hf, ENNReal.toReal_zero]
    apply hrev
    simp [FinChain.stationaryReverse, hp.ne', hz]

theorem twoTypeStationaryCountWeight_pos (π : Fin (N + 1) → ℝ) (hπ₀ : ∀ j, 0 ≤ π j)
    (hπsum : ∑ j, π j = 1)
    (hπ : π ᵥ* (twoTypeCountChain N w ρ ε hw ρ.property ε.property).P = π)
    (hε₀ : 0 < (ε : ℝ)) (hε₁ : (ε : ℝ) < 1) (hρ₁ : (ρ : ℝ) < 1) : ∀ j, 0 < π j := by
  let Q := twoTypeCountChain N w ρ ε hw ρ.property ε.property
  have hsum : 0 < ∑ j, π j := by rw [hπsum]; exact zero_lt_one
  obtain ⟨i, _, hi⟩ := (sum_pos_iff_of_nonneg (fun j _ => hπ₀ j)).mp hsum
  have hstep (i j : Fin (N + 1)) (hij : 0 < π i) (hQ : 0 < Q.P i j) : 0 < π j := by
    rw [← congrFun hπ j]
    exact (mul_pos hij hQ).trans_le (single_le_sum (fun k _ => mul_nonneg (hπ₀ k)
      (Q.nonneg k j)) (mem_univ i))
  have hrow0 : 0 < Q.P i 0 := by
    have ha := highParentFraction_mem_Icc (Nat.lt_succ_iff.mp i.isLt) hw
    let a := highParentFraction N w i
    have hle : highChildProb N w ρ ε i ≤ max (ρ : ℝ) (ε : ℝ) := by
      calc
        _ = a * (ρ : ℝ) + (1 - a) * (ε : ℝ) := rfl
        _ ≤ a * max (ρ : ℝ) (ε : ℝ) + (1 - a) * max (ρ : ℝ) (ε : ℝ) :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha.1)
            (mul_le_mul_of_nonneg_left (le_max_right _ _) (sub_nonneg.mpr ha.2))
        _ = _ := by ring
    have hp : highChildProb N w ρ ε i < 1 := hle.trans_lt (max_lt hρ₁ hε₁)
    change 0 < binomRow N (highChildProb N w ρ ε i) 0
    simpa [binomRow] using pow_pos (sub_pos.mpr hp) N
  have hzero : 0 < π 0 := hstep i 0 hi hrow0
  intro j
  apply hstep 0 j hzero
  change 0 < binomRow N (highChildProb N w ρ ε 0) j
  rw [highChildProb_zero, binomRow]
  have hk : 0 < N.choose j := Nat.choose_pos (Nat.lt_succ_iff.mp j.isLt)
  exact mul_pos (mul_pos (by exact_mod_cast hk) (pow_pos hε₀ _)) (pow_pos (sub_pos.mpr hε₁) _)

end Rhone.MarkovChain.TwoTypeAugmented
