/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.ExchangeablePartition.RankedPaintbox
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.Data.Finset.Powerset

/-! # Paintbox pair collisions and finite collision bounds -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

/-- Source: schweinsberg2000, sec. 3, eq. (16)–(18), p. 11. -/
noncomputable def paintboxCollisionMass (p : RankedMass) : ℝ≥0∞ :=
  ∑' n, (p.1 (n + 1)) ^ 2

/-- Source: schweinsberg2000, sec. 3, eq. (16)–(18), p. 11. -/
theorem measurable_paintboxCollisionMass : Measurable paintboxCollisionMass :=
  Measurable.tsum fun n => (measurable_rankedMass_apply (n + 1)).pow_const 2

/-- Source: schweinsberg2000, sec. 3, eq. (16)–(18), p. 11. -/
theorem paintboxCollisionMass_le_one (p : RankedMass) : paintboxCollisionMass p ≤ 1 := by
  have hsum : p.1 0 + (∑' n, p.1 (n + 1)) = 1 :=
    (tsum_eq_zero_add' (ENNReal.summable (f := fun n => p.1 (n + 1)))).symm.trans p.1.tsum_coe
  calc
    paintboxCollisionMass p ≤ ∑' n, p.1 (n + 1) := by
      apply ENNReal.tsum_le_tsum
      intro n
      rw [pow_two]
      exact mul_le_of_le_one_right bot_le (p.1.coe_le_one (n + 1))
    _ ≤ p.1 0 + (∑' n, p.1 (n + 1)) := le_add_self
    _ = 1 := hsum

/-- Source: schweinsberg2000, sec. 3, eq. (16)–(18), p. 11. -/
theorem paintboxCollisionMass_eq_zero_iff (p : RankedMass) :
    paintboxCollisionMass p = 0 ↔ ∀ n, p.1 (n + 1) = 0 := by
  unfold paintboxCollisionMass
  rw [ENNReal.tsum_eq_zero]
  simp only [pow_eq_zero_iff (by decide : 2 ≠ 0)]

/-- Source: schweinsberg2000, sec. 3, eq. (16)–(18), p. 11. -/
theorem paintboxCollisionMass_zero_pmf (p : RankedMass) (hp : paintboxCollisionMass p = 0) :
    p.1 = PMF.pure 0 := by
  have hpos := (paintboxCollisionMass_eq_zero_iff p).mp hp
  have hsum : p.1 0 + (∑' n, p.1 (n + 1)) = 1 :=
    (tsum_eq_zero_add' (ENNReal.summable (f := fun n => p.1 (n + 1)))).symm.trans p.1.tsum_coe
  have hzero : p.1 0 = 1 := by simpa only [hpos, tsum_zero, add_zero] using hsum
  apply PMF.ext
  intro n
  cases n with
  | zero => simpa using hzero
  | succ n => simpa using hpos n

/-- Source: schweinsberg2000, sec. 3, eq. (16)–(18), p. 11. -/
theorem iidColourMeasure_pair_collision (p : RankedMass) (i j : ℕ) (hij : i ≠ j) :
    iidColourMeasure p.1 {z | z i = z j ∧ 1 ≤ z i} = paintboxCollisionMass p := by
  have hmap : (iidColourMeasure p.1).map (fun z => (z i, z j)) =
      p.1.toMeasure.prod p.1.toMeasure := by
    rw [((iidColourMeasure_iIndepFun p.1).indepFun hij).map_prod_eq_prod_map_map
      (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable,
      iidColourMeasure_map_eval, iidColourMeasure_map_eval]
  let A : Set (ℕ × ℕ) := {x | x.1 = x.2 ∧ 1 ≤ x.1}
  have hA : MeasurableSet A := MeasurableSet.of_discrete
  have heq : iidColourMeasure p.1 {z | z i = z j ∧ 1 ≤ z i} =
      (p.1.toMeasure.prod p.1.toMeasure) A := by
    have hm := Measure.map_apply (μ := iidColourMeasure p.1)
      (f := fun z : ℕ → ℕ => (z i, z j))
      ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) hA
    rw [hmap] at hm
    exact hm.symm
  rw [heq, Measure.prod_apply hA]
  have hsec (n : ℕ) : p.1.toMeasure (Prod.mk n ⁻¹' A) =
      if n = 0 then 0 else p.1 n := by
    by_cases hn : n = 0
    · subst n
      simp [A]
    · have hset : Prod.mk n ⁻¹' A = {n} := by
        ext m
        simp only [mem_preimage, A, mem_ofPred_eq, mem_singleton_iff]
        exact ⟨fun h => h.1.symm, fun h => ⟨h.symm, by omega⟩⟩
      rw [hset, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), ite_eq_right hn]
  simp_rw [hsec]
  rw [lintegral_countable']
  have heq' : (fun n : ℕ => (if n = 0 then 0 else p.1 n) * p.1.toMeasure {n}) =
      (fun n => if n = 0 then 0 else (p.1 n)^2) := by
    funext n
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    by_cases hn : n = 0 <;> simp only [hn, ite_true, ite_false, zero_mul, pow_two]
  rw [heq', tsum_eq_zero_add' ENNReal.summable]
  simp only [ite_true, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false, zero_add]
  rfl

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), p. 11. -/
def finitePaintboxCollision (b : ℕ) : Set (ℕ → ℕ) :=
  {z | ∃ i j : Fin b, i ≠ j ∧ z i.val = z j.val ∧ 1 ≤ z i.val}

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), p. 11. -/
def pairSetPaintboxCollision {b : ℕ} (s : Finset (Fin b)) : Set (ℕ → ℕ) :=
  {z | ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ z i.val = z j.val ∧ 1 ≤ z i.val}

/-- Source: schweinsberg2000, sec. 3, eq. (16)–(18), p. 11. -/
theorem pairSetPaintboxCollision_pair {b : ℕ} (i j : Fin b) (hij : i ≠ j) :
    pairSetPaintboxCollision {i, j} = {z | z i.val = z j.val ∧ 1 ≤ z i.val} := by
  ext z
  constructor
  · rintro ⟨a, ha, c, hc, hac, heq, hpos⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hc
    rcases ha with rfl | rfl <;> rcases hc with rfl | rfl
    · exact False.elim (hac rfl)
    · exact ⟨heq, hpos⟩
    · exact ⟨heq.symm, heq ▸ hpos⟩
    · exact False.elim (hac rfl)
  · rintro ⟨heq, hpos⟩
    exact ⟨i, by simp, j, by simp, hij, heq, hpos⟩

/-- Source: schweinsberg2000, sec. 3, eq. (16)–(18), p. 11. -/
theorem iidColourMeasure_pairSet_collision (p : RankedMass) {b : ℕ}
    (s : Finset (Fin b)) (hs : s.card = 2) :
    iidColourMeasure p.1 (pairSetPaintboxCollision s) = paintboxCollisionMass p := by
  obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hs
  rw [pairSetPaintboxCollision_pair i j hij]
  exact iidColourMeasure_pair_collision p i.val j.val (fun h => hij (Fin.ext h))

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), p. 11. -/
theorem finitePaintboxCollision_eq_biUnion (b : ℕ) :
    finitePaintboxCollision b =
      ⋃ s ∈ (Finset.univ : Finset (Fin b)).powersetCard 2, pairSetPaintboxCollision s := by
  ext z
  constructor
  · rintro ⟨i, j, hij, heq, hpos⟩
    apply Set.mem_iUnion.mpr
    refine ⟨{i, j}, Set.mem_iUnion.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hij⟩
    · exact ⟨i, by simp, j, by simp, hij, heq, hpos⟩
  · intro hz
    obtain ⟨s, hs⟩ := Set.mem_iUnion.mp hz
    obtain ⟨_, i, _, j, _, hij, heq, hpos⟩ := Set.mem_iUnion.mp hs
    exact ⟨i, j, hij, heq, hpos⟩

/-- Source: schweinsberg2000, sec. 3, eq. (18), p. 11. -/
theorem iidColourMeasure_finite_collision_bound (p : RankedMass) (b : ℕ) :
    iidColourMeasure p.1 (finitePaintboxCollision b) ≤
      (Nat.choose b 2 : ℝ≥0∞) * paintboxCollisionMass p := by
  rw [finitePaintboxCollision_eq_biUnion]
  calc
    iidColourMeasure p.1
        (⋃ s ∈ (Finset.univ : Finset (Fin b)).powersetCard 2, pairSetPaintboxCollision s) ≤
        ∑ s ∈ (Finset.univ : Finset (Fin b)).powersetCard 2,
          iidColourMeasure p.1 (pairSetPaintboxCollision s) :=
      measure_biUnion_finset_le _ _
    _ = ∑ _s ∈ (Finset.univ : Finset (Fin b)).powersetCard 2, paintboxCollisionMass p := by
      apply Finset.sum_congr rfl
      intro s hs
      exact iidColourMeasure_pairSet_collision p s (Finset.mem_powersetCard.mp hs).2
    _ = (Nat.choose b 2 : ℝ≥0∞) * paintboxCollisionMass p := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_univ,
        Fintype.card_fin]

end Rhone.Coalescent.ExchangeablePartition
