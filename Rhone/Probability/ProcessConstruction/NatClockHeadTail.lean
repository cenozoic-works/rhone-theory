/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Probability.Independence.InfinitePi

/-! # Independent head and stationary tail of an iid natural-number clock -/

@[expose] public section

namespace Rhone.Probability

open MeasureTheory ProbabilityTheory

theorem measurePreserving_natHeadTail_infinitePi {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun w : ℕ → X => (w 0, fun j : ℕ => w (j + 1)))
      (Measure.infinitePi (fun _ : ℕ => μ)) (μ.prod (Measure.infinitePi (fun _ : ℕ => μ))) := by
  let P := Measure.infinitePi (fun _ : ℕ => μ)
  let head (w : ℕ → X) := w 0
  let tail (w : ℕ → X) (j : ℕ) := w (j + 1)
  have hmHead : Measurable head := measurable_pi_apply 0
  have hmTail : Measurable tail := Measurable.of_eval fun j => measurable_pi_apply (j + 1)
  refine ⟨hmHead.prodMk hmTail, ?_⟩
  have hi : iIndepFun (fun j (w : ℕ → X) => w j) P :=
    iIndepFun_infinitePi (P := fun _ : ℕ => μ) (fun _ => measurable_id)
  have hTailMap : P.map tail = P := by
    have ht := hi.precomp (g := fun j : ℕ => j + 1) (fun _ _ h => Nat.succ.inj h)
    rw [ht.map_fun_eq_infinitePi_map₀ hmTail.aemeasurable]
    simp_rw [P, Measure.infinitePi_map_eval]
  let m (j : ℕ) := MeasurableSpace.comap (fun w : ℕ → X => w j) inferInstance
  have hHd : MeasurableSpace.comap head inferInstance = ⨆ j ∈ ({0} : Set ℕ), m j := by
    rw [iSup_singleton]
  have hTl : MeasurableSpace.comap tail inferInstance = ⨆ j ∈ {k : ℕ | 0 < k}, m j := by
    rw [MeasurableSpace.comap_process_pi]
    change (⨆ j : ℕ, m (j + 1)) = _
    apply le_antisymm
    · exact iSup_le fun j => le_iSup₂_of_le (j + 1) (Nat.zero_lt_succ j) le_rfl
    · refine iSup₂_le fun j hj => ?_
      cases j with
      | zero => exact (Nat.lt_irrefl 0 hj).elim
      | succ j => exact le_iSup (fun k : ℕ => m (k + 1)) j
  have hDis : Disjoint ({0} : Set ℕ) {k : ℕ | 0 < k} := by simp
  have hInd : IndepFun head tail P := by
    change Indep (MeasurableSpace.comap head _) (MeasurableSpace.comap tail _) P
    rw [hHd, hTl]
    exact indep_iSup_of_disjoint (fun j => measurable_iff_comap_le.mp (measurable_pi_apply j))
      hi hDis
  change P.map (fun w => (head w, tail w)) = _
  rw [hInd.map_prod_eq_prod_map_map hmHead.aemeasurable hmTail.aemeasurable,
    hTailMap, show P.map head = μ from Measure.infinitePi_map_eval _ 0]

end Rhone.Probability
