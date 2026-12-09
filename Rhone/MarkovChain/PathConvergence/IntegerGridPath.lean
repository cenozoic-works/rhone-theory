/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.JumpProcesses.FiniteArrivalEvaluation

/-! # Cadlag embeddings of discrete generation paths -/

@[expose] public section

namespace Rhone.MarkovChain

open External.RandomTrees.Skorokhod MeasureTheory

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
noncomputable def integerGridPath {T : ℝ} {S : Type*} [TopologicalSpace S]
    (c : ℝ) (hT : 0 < T) (w : ℕ → S) : D T S :=
  finiteArrivalPath hT
    (fun i : Fin ⌊T / c⌋₊ => (↑(((i.val + 1 : ℕ) : ℝ) * c) : WithTop ℝ))
    (fun i : Fin (⌊T / c⌋₊ + 1) => w i.val)

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
theorem integerGridPath_apply {T c : ℝ} {S : Type*} [TopologicalSpace S]
    (hc : 0 < c) (hT : 0 < T) (w : ℕ → S) (t : Set.Icc (0 : ℝ) T) :
    integerGridPath c hT w t = w ⌊(t : ℝ) / c⌋₊ := by
  let k := ⌊T / c⌋₊
  let a (i : Fin k) : WithTop ℝ := ↑(((i.val + 1 : ℕ) : ℝ) * c)
  let p : Fin (k + 1) := ⟨⌊(t : ℝ) / c⌋₊, Nat.lt_succ_of_le
    (Nat.floor_mono (div_le_div_of_nonneg_right t.property.2 hc.le))⟩
  have ha : StrictMono a := by
    intro i j hij
    apply WithTop.coe_lt_coe.mpr
    apply mul_lt_mul_of_pos_right _ hc
    exact Nat.cast_lt.mpr (Nat.succ_lt_succ hij)
  change finiteArrivalPath hT a (fun i => w i.val) t = w p.val
  refine finiteArrivalPath_apply_of_latest hT _ ha.monotone (fun i => ?_)
    (fun i j hij _ => ha hij) t p ?_
  · apply WithTop.coe_lt_coe.mpr
    exact mul_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) hc
  · intro i
    change (↑(((i.val + 1 : ℕ) : ℝ) * c) : WithTop ℝ) ≤ ↑(t : ℝ) ↔
      i.val < ⌊(t : ℝ) / c⌋₊
    rw [WithTop.coe_le_coe, ← (le_div_iff₀ hc), ← Nat.le_floor_iff (div_nonneg t.property.1 hc.le),
      Nat.succ_le_iff]

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
theorem measurable_integerGridPath {T : ℝ} {S : Type*} [MetricSpace S]
    [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    [MeasurableSpace (D T S)] [BorelSpace (D T S)] (c : ℝ) (hT : 0 < T) :
    Measurable (integerGridPath (S := S) c hT) := by
  exact (measurable_finiteArrivalPath hT).comp
    (measurable_const.prodMk (Measurable.of_eval fun i : Fin (⌊T / c⌋₊ + 1) =>
      measurable_pi_apply i.val))

theorem finite_integerGridPath_range {S : Type*} [Finite S] [TopologicalSpace S]
    (hT : 0 < T) (a : ℝ) : (Set.range (integerGridPath (S := S) a hT)).Finite := by
  let k := ⌊T / a⌋₊
  let G (z : Fin (k + 1) → S) := finiteArrivalPath hT
    (fun i : Fin k => (↑(((i.val + 1 : ℕ) : ℝ) * a) : WithTop ℝ)) z
  refine (Set.finite_range G).subset ?_
  rintro p ⟨f, rfl⟩
  exact ⟨fun i => f i.val, rfl⟩

end Rhone.MarkovChain
