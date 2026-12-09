/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.Probability.Kernel.Composition.CompMap
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.Basic.NNReal.Defs

/-! # Chronological grids of a Markov kernel semigroup -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Rhone.Probability

variable {S : Type*} [MeasurableSpace S]

noncomputable def timeGrid (K : ℝ≥0 → Kernel S S) (s : ℝ≥0) :
    {n : ℕ} → (Fin n → ℝ≥0) → Kernel S (Fin n → S)
  | 0, _ => Kernel.const S (Measure.dirac fun i => Fin.elim0 i)
  | n + 1, t =>
    ((Kernel.id ×ₖ timeGrid K (t 0) (Fin.tail t)).map
      (fun p : S × (Fin n → S) => Fin.cons (α := fun _ => S) p.1 p.2)) ∘ₖ K (t 0 - s)

theorem measurable_timeGrid_cons (n : ℕ) :
    Measurable (fun p : S × (Fin n → S) => Fin.cons (α := fun _ => S) p.1 p.2) := by
  apply measurable_pi_iff.mpr
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact measurable_fst
  · exact (measurable_pi_apply j).comp measurable_snd

theorem measurable_removeNth {n : ℕ} (i : Fin (n + 1)) :
    Measurable (Fin.removeNth i : (Fin (n + 1) → S) → Fin n → S) :=
  measurable_pi_iff.mpr fun j => measurable_pi_apply (i.succAbove j)

instance (K : ℝ≥0 → Kernel S S) [∀ h, IsMarkovKernel (K h)]
    (s : ℝ≥0) {n : ℕ} (t : Fin n → ℝ≥0) : IsMarkovKernel (timeGrid K s t) := by
  induction n generalizing s with
  | zero =>
    rw [timeGrid]
    infer_instance
  | succ n ih =>
    let _ := ih (t 0) (Fin.tail t)
    rw [timeGrid]
    let _ := Kernel.IsMarkovKernel.map (Kernel.id ×ₖ timeGrid K (t 0) (Fin.tail t))
      (measurable_timeGrid_cons n)
    infer_instance

variable (K : ℝ≥0 → Kernel S S) [∀ h, IsMarkovKernel (K h)]
variable (hK : ∀ s t, K (s + t) = K t ∘ₖ K s)
include hK

theorem timeGrid_comp_start {n : ℕ} (t : Fin n → ℝ≥0) {s u : ℝ≥0}
    (hsu : s ≤ u) (hu : ∀ i, u ≤ t i) :
    timeGrid K u t ∘ₖ K (u - s) = timeGrid K s t := by
  cases n with
  | zero => simp only [timeGrid, Kernel.const_comp']
  | succ n =>
    have htime : u - s + (t 0 - u) = t 0 - s := by
      apply NNReal.coe_injective
      rw [NNReal.coe_add, NNReal.coe_sub hsu, NNReal.coe_sub (hu 0),
        NNReal.coe_sub (hsu.trans (hu 0))]
      ring
    rw [timeGrid, timeGrid, Kernel.comp_assoc, ← hK, htime]

theorem timeGrid_map_removeNth {n : ℕ} (s : ℝ≥0) (t : Fin (n + 1) → ℝ≥0)
    (ht : Monotone t) (hs : ∀ i, s ≤ t i) (i : Fin (n + 1)) :
    (timeGrid K s t).map (Fin.removeNth i) = timeGrid K s (Fin.removeNth i t) := by
  induction n generalizing s with
  | zero =>
    have hi : i = 0 := Fin.eq_zero i
    subst i
    conv_lhs => rw [timeGrid]
    rw [Kernel.map_comp, ← Kernel.map_comp_right _ (measurable_timeGrid_cons 0)
      (measurable_removeNth 0)]
    have hhead :
        (Fin.removeNth 0 : (Fin 1 → S) → Fin 0 → S) ∘
          (fun p : S × (Fin 0 → S) => Fin.cons (α := fun _ => S) p.1 p.2) = Prod.snd := by
      rfl
    rw [hhead, ← Kernel.snd_eq, Kernel.snd_prod, Fin.removeNth_zero]
    exact timeGrid_comp_start K hK _ (hs 0) fun j => Fin.elim0 j
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · conv_lhs => rw [timeGrid]
      rw [Kernel.map_comp, ← Kernel.map_comp_right _ (measurable_timeGrid_cons (n + 1))
        (measurable_removeNth 0)]
      have hhead :
          (Fin.removeNth 0 : (Fin (n + 2) → S) → Fin (n + 1) → S) ∘
            (fun p : S × (Fin (n + 1) → S) => Fin.cons (α := fun _ => S) p.1 p.2) = Prod.snd := by
        rfl
      rw [hhead, ← Kernel.snd_eq, Kernel.snd_prod, Fin.removeNth_zero]
      exact timeGrid_comp_start K hK _ (hs 0) fun j => ht (Fin.zero_le j.succ)
    · conv_lhs => rw [timeGrid]
      rw [Kernel.map_comp, ← Kernel.map_comp_right _ (measurable_timeGrid_cons (n + 1))
        (measurable_removeNth j.succ)]
      have hf :
          (Fin.removeNth j.succ : (Fin (n + 2) → S) → Fin (n + 1) → S) ∘
            (fun p : S × (Fin (n + 1) → S) => Fin.cons (α := fun _ => S) p.1 p.2) =
            (fun p : S × (Fin n → S) => Fin.cons (α := fun _ => S) p.1 p.2) ∘
              Prod.map id (Fin.removeNth j) := by
        funext p
        exact Fin.cons_comp_succ_succAbove p.1 p.2 j
      have ht' : Fin.removeNth j.succ t =
          Fin.cons (t 0) (Fin.removeNth j (Fin.tail t)) := by
        conv_lhs => rw [← Fin.cons_self_tail t]
        exact Fin.cons_comp_succ_succAbove _ _ j
      rw [hf, Kernel.map_comp_right _ (measurable_id.prodMap (measurable_removeNth j))
        (measurable_timeGrid_cons n),
        ← Kernel.map_prod_map _ _ measurable_id (measurable_removeNth j),
        Kernel.map_id, ih (t 0) (Fin.tail t) (fun _ _ h => ht (Fin.succ_le_succ_iff.mpr h))
          (fun k => ht (Fin.zero_le k.succ)) j, ht', timeGrid]
      rfl

end Rhone.Probability
