/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.JumpProcesses.JumpClockCoupling
public import Rhone.MarkovChain.JumpHold

/-! # Exact marked jump-clock cylinder laws -/

@[expose] public section

namespace Rhone.MarkovChain

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Filter

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem FinChain.ae_jumpClockMeasure_categoricalPath_step_pos {n : ℕ}
    (C : FinChain (Fin (n + 1))) (x : Fin (n + 1)) :
    ∀ᵐ w ∂jumpClockMeasure, ∀ k, 0 < C.P (C.categoricalPath w.1 x k)
      (C.categoricalPath w.1 x (k + 1)) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  unfold jumpClockMeasure
  filter_upwards [quasiMeasurePreserving_fst.ae ae_uniformClock_mem] with w hw
  exact fun k => C.cdfSkeleton_step_pos w.1 x k (hw k)

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem FinChain.map_jumpClockMeasure_categoricalPath_prod_clockLaw {n : ℕ}
    (C : FinChain (Fin (n + 1))) (x : Fin (n + 1)) :
    jumpClockMeasure.map (fun w => (C.categoricalPath w.1 x, w.2)) =
      (C.pathLaw x).prod clockLaw := by
  let U := Measure.infinitePi (fun _ : ℕ => uniformClock)
  have hM : Measurable (fun u => C.categoricalPath u x) := measurable_cdfSkeleton _ _
  change (U.prod clockLaw).map (Prod.map (fun u => C.categoricalPath u x) id) = _
  rw [← Measure.map_prod_map U clockLaw hM measurable_id, Measure.map_id]
  change (U.map (fun u => cdfSkeleton (fun y => cumulativeMass (C.P y)) u x)).prod
    clockLaw = (C.pathLaw x).prod clockLaw
  rw [C.map_cdfSkeleton_pathLaw x]

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem RateChain.map_jumpClockMeasure_jumpHoldLaw {n : ℕ} (R : RateChain (Fin (n + 1)))
    (x : Fin (n + 1)) :
    jumpClockMeasure.map (fun w => (R.jumpChain.categoricalPath w.1 x, w.2)) =
      R.jumpHoldLaw x :=
  R.jumpChain.map_jumpClockMeasure_categoricalPath_prod_clockLaw x

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem FinChain.jumpClockMeasure_marked_rectangle {n : ℕ} {B : Type*} [MeasurableSpace B]
    (C : FinChain (Fin (n + 1))) (x : Fin (n + 1)) (z : ℕ → Fin (n + 1)) (k ℓ : ℕ) (hℓ : ℓ ≤ k + 1)
    (H : Fin (n + 1) → ℝ → B) (hH : ∀ y, Measurable (H y))
    (A : ℕ → Set B) (hA : ∀ j < ℓ, MeasurableSet (A j)) :
    jumpClockMeasure {w | (∀ i ≤ k, C.categoricalPath w.1 x i = z i) ∧
      ∀ j < ℓ, H (C.categoricalPath w.1 x j) (w.2 j) ∈ A j} =
        C.pathLaw x {p | ∀ i ≤ k, p i = z i} *
          ∏ j ∈ Finset.range ℓ, expMeasure 1 (H (z j) ⁻¹' A j) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let U := Measure.infinitePi (fun _ : ℕ => uniformClock)
  let E := Measure.infinitePi (fun _ : ℕ => expMeasure 1)
  let V : Set (ℕ → Fin (n + 1)) := {p | ∀ i ≤ k, p i = z i}
  let Z : Set (ℕ → ℝ) := {u | C.categoricalPath u x ∈ V}
  let Q : Set ((ℕ → ℝ) × (ℕ → ℝ)) := {w | w.1 ∈ Z ∧
    ∀ j < ℓ, H (C.categoricalPath w.1 x j) (w.2 j) ∈ A j}
  let box : Set (ℕ → ℝ) := Set.pi (↑(Finset.range ℓ)) (fun j => H (z j) ⁻¹' A j)
  have hC : Measurable (fun u => C.categoricalPath u x) := measurable_cdfSkeleton _ _
  have hV : MeasurableSet V := by
    have hset : V = ⋂ j : {j : ℕ // j ≤ k}, {p : ℕ → Fin (n + 1) | p j = z j} := by
      ext p
      simp [V]
    rw [hset]
    exact MeasurableSet.iInter fun j => (measurable_pi_apply j.val) (measurableSet_singleton _)
  have hZ : MeasurableSet Z := hC hV
  have hQ : MeasurableSet Q := by
    have hset : Q = (Prod.fst ⁻¹' Z) ∩ ⋂ j : {j : ℕ // j < ℓ},
        {w : (ℕ → ℝ) × (ℕ → ℝ) | H (C.categoricalPath w.1 x j) (w.2 j) ∈ A j} := by
      ext w
      simp [Q]
    rw [hset]
    refine (measurable_fst hZ).inter (MeasurableSet.iInter fun j => ?_)
    have hF : Measurable (fun p : Fin (n + 1) × ℝ => H p.1 p.2) :=
      measurable_from_prod_countable_right fun y => hH y
    exact (hF.comp (((measurable_pi_apply j.val).comp (hC.comp measurable_fst)).prodMk
      ((measurable_pi_apply j.val).comp measurable_snd))) (hA j j.property)
  have hsec (u : ℕ → ℝ) : E (Prod.mk u ⁻¹' Q) = Z.indicator (fun _ => E box) u := by
    by_cases hu : u ∈ Z
    · rw [Set.indicator_of_mem hu]
      have heq : Prod.mk u ⁻¹' Q = box := by
        ext e
        have huZ := hu
        change (u ∈ Z ∧ ∀ j < ℓ, H (C.categoricalPath u x j) (e j) ∈ A j) ↔ _
        change ∀ i ≤ k, C.categoricalPath u x i = z i at hu
        simp only [huZ, true_and, box, Set.mem_pi, Finset.mem_coe, Finset.mem_range,
          Set.mem_preimage]
        constructor
        · intro h j hj
          rw [← hu j (Nat.lt_succ_iff.mp (hj.trans_le hℓ))]
          exact h j hj
        · intro h j hj
          rw [hu j (Nat.lt_succ_iff.mp (hj.trans_le hℓ))]
          exact h j hj
      rw [heq]
    · rw [Set.indicator_of_notMem hu]
      have heq : Prod.mk u ⁻¹' Q = ∅ := by ext e; simp [Q, hu]
      rw [heq, measure_empty]
  have hUZ : U Z = C.pathLaw x V := by
    change U ((fun u => C.categoricalPath u x) ⁻¹' V) = C.pathLaw x V
    rw [← Measure.map_apply hC hV]
    change (U.map (fun u => cdfSkeleton (fun y => cumulativeMass (C.P y)) u x)) V =
      C.pathLaw x V
    rw [C.map_cdfSkeleton_pathLaw x]
  have hbox : E box = ∏ j ∈ Finset.range ℓ, expMeasure 1 (H (z j) ⁻¹' A j) :=
    Measure.infinitePi_pi _ fun j hj => hH _ (hA j (Finset.mem_range.mp hj))
  change (U.prod E) Q = C.pathLaw x V * _
  rw [Measure.prod_apply hQ, lintegral_congr hsec, lintegral_indicator hZ, lintegral_const,
    Measure.restrict_apply_univ, hUZ, hbox, mul_comm]

end Rhone.MarkovChain
