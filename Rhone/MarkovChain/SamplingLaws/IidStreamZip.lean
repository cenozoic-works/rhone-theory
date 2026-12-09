/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.LumpingTrajectory
public import Mathlib.Probability.ProductMeasure

/-! # Zipping independent countable-state iid streams -/

@[expose] public section

namespace Rhone.MarkovChain

open MeasureTheory

variable {U V : Type*}

def zipStreams (p : (ℕ → U) × (ℕ → V)) (i : ℕ) : U × V := (p.1 i, p.2 i)

variable [MeasurableSpace U] [MeasurableSpace V]

theorem measurable_zipStreams : Measurable (zipStreams (U := U) (V := V)) :=
  Measurable.of_eval fun i => ((measurable_pi_apply i).comp measurable_fst).prodMk
    ((measurable_pi_apply i).comp measurable_snd)

theorem map_zipStreams_iid [Countable U] [Countable V]
    [MeasurableSingletonClass U] [MeasurableSingletonClass V]
    (μ : Measure U) (ν : Measure V) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ((Measure.infinitePi (fun _ : ℕ => μ)).prod (Measure.infinitePi (fun _ : ℕ => ν))).map
      zipStreams = Measure.infinitePi (fun _ : ℕ => μ.prod ν) := by
  let P := (Measure.infinitePi (fun _ : ℕ => μ)).prod (Measure.infinitePi (fun _ : ℕ => ν))
  have : IsProbabilityMeasure (P.map zipStreams) :=
    (Measure.isProbabilityMeasure_map_iff measurable_zipStreams.aemeasurable).2 inferInstance
  refine measure_ext_of_cylinder fun n z => ?_
  let S := Finset.Iic n
  let E : Set (ℕ → U × V) := {w | ∀ i ≤ n, w i = z i}
  let L : Set (ℕ → U) := Set.pi S (fun i => {(z i).1})
  let R : Set (ℕ → V) := Set.pi S (fun i => {(z i).2})
  have hE : E = Set.pi S (fun i => {z i}) := by
    ext w
    simp [E, S, Set.mem_pi]
  have hPre : zipStreams ⁻¹' E = L ×ˢ R := by
    ext w
    simp only [E, S, L, R, Set.mem_preimage, Set.mem_ofPred_eq, zipStreams,
      Prod.ext_iff, forall_and, Set.mem_prod, Set.mem_pi, Finset.mem_coe, Finset.mem_Iic,
      Set.mem_singleton_iff]
  change P.map zipStreams E = (Measure.infinitePi (fun _ : ℕ => μ.prod ν)) E
  have hM : MeasurableSet E := hE ▸ MeasurableSet.pi S.countable_toSet
    (fun i _ => measurableSet_singleton (z i))
  rw [Measure.map_apply measurable_zipStreams hM, hPre, hE]
  dsimp only [P, L, R]
  rw [Measure.prod_prod, Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _),
    Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _),
    Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Set.singleton_prod_singleton, Measure.prod_prod]

end Rhone.MarkovChain
