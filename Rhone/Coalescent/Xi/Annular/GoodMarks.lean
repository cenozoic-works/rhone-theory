/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.Annular.MarkSelection
public import Rhone.Coalescent.Xi.SharedClock.MeshPairedRows

/-! # Independent and merged source-specific mark laws on every good mesh word -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent.ExchangeablePartition

open Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

private theorem pi_map_source_rows {I J X : Type*} [Fintype J] [MeasurableSpace X]
    (μ : I → Measure X) [∀ i, IsProbabilityMeasure (μ i)] (q : J → I) :
    (Measure.pi (fun _ : J => Measure.infinitePi μ)).map (fun (z : J → I → X) j => z j (q j)) =
      Measure.pi (fun j => μ (q j)) := by
  rw [Measure.pi_map_pi (fun j => (measurable_pi_apply (q j)).aemeasurable)]
  simp_rw [Measure.infinitePi_map_eval]

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem poissonGoodWord_map_selected_sourceSpecific_colours
    {I X : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace I]
    [MeasurableSingletonClass I] [MeasurableSpace X]
    {k : ℕ} (w : Fin k → Option I) (r : I → ℝ≥0) (dt : Fin k → ℝ≥0)
    (τ : Measure I) [IsProbabilityMeasure τ] (μ : I → Measure X)
    [∀ i, IsProbabilityMeasure (μ i)]
    (hr : 0 < ∑ i, r i) (hτ : ∀ i, τ.real {i} = (r i : ℝ) / (∑ j, (r j : ℝ))) :
    (((Measure.pi (fun j => Measure.pi (fun i => poissonMeasure (r i * dt j)))).prod
        (Measure.infinitePi (fun i => Measure.infinitePi (fun _ : ℕ => μ i)))).restrict
        ({poissonGoodWordCounts w} ×ˢ Set.univ)).map
        (fun u (j : {j // (w j).isSome}) =>
          u.2 (poissonGoodWordSourceIndex w j).1 (poissonGoodWordSourceIndex w j).2) =
      (((Measure.pi (fun j => poissonMeasure ((∑ i, r i) * dt j))).prod
        (Measure.infinitePi (fun _ : ℕ => τ.prod (Measure.infinitePi μ)))).restrict
        ({poissonGoodWordTickCounts w} ×ˢ {z | ∀ j : {j // (w j).isSome},
          (z (poissonGoodWordTickIndex w j)).1 = (w j).get j.property})).map
        (fun u (j : {j // (w j).isSome}) =>
          (u.2 (poissonGoodWordTickIndex w j)).2 ((w j).get j.property)) := by
  let J := {j // (w j).isSome}
  let h (j : J) := poissonGoodWordTickIndex w j
  let q (j : J) := (w j).get j.property
  let A := Measure.pi (fun j => Measure.pi (fun i => poissonMeasure (r i * dt j)))
  let D := Measure.pi (fun j => poissonMeasure ((∑ i, r i) * dt j))
  let E := Measure.infinitePi (fun _ : ℕ => τ)
  let Z := Measure.infinitePi (fun i => Measure.infinitePi (fun _ : ℕ => μ i))
  let W := Measure.infinitePi (fun _ : ℕ => τ.prod (Measure.infinitePi μ))
  let C : Set (ℕ → I × (I → X)) := {z | ∀ j : J, (z (h j)).1 = q j}
  let f (z : I → ℕ → X) (j : J) :=
    z (poissonGoodWordSourceIndex w j).1 (poissonGoodWordSourceIndex w j).2
  let g (z : ℕ → I × (I → X)) (j : J) := (z (h j)).2
  let v (z : J → I → X) (j : J) := z j (q j)
  have hf : Measurable f := Measurable.of_eval fun j =>
    (measurable_pi_apply (poissonGoodWordSourceIndex w j).2).comp
      (measurable_pi_apply (poissonGoodWordSourceIndex w j).1)
  have hg : Measurable g := Measurable.of_eval fun j =>
    measurable_snd.comp (measurable_pi_apply (h j))
  have hv : Measurable v := Measurable.of_eval fun j =>
    (measurable_pi_apply (q j)).comp (measurable_pi_apply j)
  have hA := poissonGoodWord_map_sourceSpecific_marks w μ
  have hW := iidPairedStream_restrict_map_rows τ (Measure.infinitePi μ) h
    (poissonGoodWordTickIndex_injective w) q
  have hprod : E (poissonGoodWordTagEvent w) = ∏ j : J, τ {q j} := by
    let H (z : ℕ → I) (j : J) := z (h j)
    have hH : Measurable H := Measurable.of_eval fun j => measurable_pi_apply (h j)
    change E (H ⁻¹' {q}) = _
    rw [← Measure.map_apply hH (measurableSet_singleton _),
      show E.map H = _ from infinitePi_map_injective_selection _ h
        (poissonGoodWordTickIndex_injective w)]
    have heq : ({q} : Set (J → I)) = Set.pi Set.univ (fun j => {q j}) := by
      ext z
      simp only [Set.mem_singleton_iff, Set.mem_pi, Set.mem_univ, true_implies]
      exact ⟨fun hz => congrFun hz, funext⟩
    rw [heq, Measure.infinitePi_eq_pi, Measure.pi_pi]
  have hmass : A {poissonGoodWordCounts w} =
      D {poissonGoodWordTickCounts w} * ∏ j : J, τ {q j} := by
    have he := poissonGoodWord_independent_eq_merged w r dt τ hr hτ
    change (A {poissonGoodWordCounts w}).toReal =
      ((D.prod E) ({poissonGoodWordTickCounts w} ×ˢ poissonGoodWordTagEvent w)).toReal at he
    rw [Measure.prod_prod, hprod] at he
    have hfinite : (∏ j : J, τ {q j}) ≠ ∞ := ENNReal.prod_ne_top (fun _ _ => measure_ne_top _ _)
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
      (ENNReal.mul_ne_top (measure_ne_top _ _) hfinite)).mp he
  change ((A.prod Z).restrict ({poissonGoodWordCounts w} ×ˢ Set.univ)).map (f ∘ Prod.snd) =
    ((D.prod W).restrict ({poissonGoodWordTickCounts w} ×ˢ C)).map ((v ∘ g) ∘ Prod.snd)
  rw [← Measure.restrict_prod_eq_prod_univ, ← Measure.prod_restrict,
    ← Measure.map_map hf measurable_snd, Measure.map_snd_prod, Measure.restrict_apply_univ,
    Measure.map_smul _ hf.aemeasurable, show Z.map f = _ from hA, Measure.infinitePi_eq_pi,
    ← Measure.map_map (hv.comp hg) measurable_snd, Measure.map_snd_prod,
    Measure.restrict_apply_univ, Measure.map_smul _ (hv.comp hg).aemeasurable,
    ← Measure.map_map hv hg, show (W.restrict C).map g = _ from hW,
    Measure.map_smul _ hv.aemeasurable,
    show (Measure.pi (fun _ : J => Measure.infinitePi μ)).map v = _ from pi_map_source_rows μ q,
    smul_smul, hmass]

end Rhone.Coalescent.ExchangeablePartition
