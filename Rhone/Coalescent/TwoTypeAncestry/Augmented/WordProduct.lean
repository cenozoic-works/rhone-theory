/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.TwoTypeAncestry.Augmented.FixedWordRow

/-! # Independence of the rows of the typed excursion table -/

@[expose] public section

namespace Rhone.MarkovChain.TwoTypeCapture

open Finset MeasureTheory

variable {m b N : ℕ} {l h : Fin (m + 1) → ℕ} (hN : 0 < N)
  (hl : ∀ t, 0 < l t) (hh : ∀ t, 0 < h t) (pL pH : Fin (m + 1) → unitInterval)

abbrev ExcursionRows (b : ℕ) (l h : Fin (m + 1) → ℕ) (N : ℕ) :=
  (∀ t : Fin (m + 1), Fin b → Draw (l t) (h t) × Draw (l t) (h t)) × (Fin b → Fin N)

def transposeExcursion (ω : Fin b → ExcursionColumn l h N) : ExcursionRows b l h N :=
  (fun t i => (ω i).1 t, fun i => (ω i).2)

noncomputable def excursionRowProduct : Measure (ExcursionRows b l h N) :=
  (Measure.pi (fun t => Measure.pi (fun _ : Fin b => rowLaw hl hh pL pH t))).prod
    (Measure.pi (fun _ : Fin b => uniformParent N hN))

instance : IsProbabilityMeasure (excursionRowProduct (b := b) hN hl hh pL pH) := by
  unfold excursionRowProduct
  infer_instance

theorem choiceLaw_map_transposeExcursion :
    (choiceLaw (b := b) hN hl hh pL pH).map transposeExcursion =
      excursionRowProduct hN hl hh pL pH := by
  classical
  apply Measure.ext_of_singleton
  rintro ⟨r, q⟩
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
  have he : transposeExcursion ⁻¹' {((r, q) : ExcursionRows b l h N)} =
      {fun i => ((fun t => r t i), q i)} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, transposeExcursion, Prod.mk.injEq,
      funext_iff]
    constructor
    · rintro ⟨hr, hq⟩ i
      exact Prod.ext (funext fun t => hr t i) (hq i)
    · intro hω
      exact ⟨fun t i => congrFun (congrArg Prod.fst (hω i)) t,
        fun i => congrArg Prod.snd (hω i)⟩
  rw [he, choiceLaw, excursionRowProduct, Measure.pi_singleton,
    ← Set.singleton_prod_singleton, Measure.prod_prod,
    Measure.pi_singleton, Measure.pi_singleton]
  simp_rw [columnLaw,
    ← Set.singleton_prod_singleton, Measure.prod_prod, Measure.pi_singleton]
  rw [prod_mul_distrib, prod_comm]

end Rhone.MarkovChain.TwoTypeCapture
