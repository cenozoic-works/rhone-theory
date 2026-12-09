/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.SharedClock.MeshPairedRows

/-! # Matching the paint coordinates in the two good-word laws -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent.ExchangeablePartition

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

private theorem iidPi_select {U J B : Type*} [Fintype U] [Fintype J]
    [MeasurableSpace B] (μ : Measure B) [IsProbabilityMeasure μ] (e : U → J)
    (he : Function.Injective e) :
    (Measure.pi (fun _ : J => μ)).map (fun (z : J → B) (j : U) => z (e j)) =
      Measure.pi (fun _ : U => μ) := by
  have h : iIndepFun (fun j : U => fun z : J → B => z (e j)) (Measure.pi (fun _ : J => μ)) :=
    (iIndepFun_pi (X := fun _ : J => id) (fun _ => measurable_id.aemeasurable)).precomp he
  rw [h.map_fun_eq_pi_map (fun j => (measurable_pi_apply (e j)).aemeasurable)]
  congr 1
  funext j
  exact (measurePreserving_eval (fun _ : J => μ) (e j)).map_eq

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem poissonGoodWord_map_selected_colours
    {I U B : Type*} [Fintype I] [Finite U] [DecidableEq I]
    [MeasurableSpace I] [MeasurableSingletonClass I] [MeasurableSpace B]
    {k : ℕ} (w : Fin k → Option I) (r : I → ℝ≥0) (dt : Fin k → ℝ≥0)
    (τ : Measure I) [IsProbabilityMeasure τ] (μ : Measure B) [IsProbabilityMeasure μ]
    (hr : 0 < ∑ i, r i) (hτ : ∀ i, τ.real {i} = (r i : ℝ) / (∑ j, (r j : ℝ)))
    (e : U → ℕ) (he : Function.Injective e) (s : U → {j // (w j).isSome})
    (hs : Function.Injective s) :
    (((Measure.pi (fun j => Measure.pi (fun i => poissonMeasure (r i * dt j)))).prod
        (Measure.infinitePi (fun _ : ℕ => μ))).restrict
        ({poissonGoodWordCounts w} ×ˢ Set.univ)).map (fun u j => u.2 (e j)) =
      (((Measure.pi (fun j => poissonMeasure ((∑ i, r i) * dt j))).prod
        (Measure.infinitePi (fun _ : ℕ => τ.prod μ))).restrict
        ({poissonGoodWordTickCounts w} ×ˢ {z | ∀ j : {j // (w j).isSome},
          (z (poissonGoodWordTickIndex w j)).1 = (w j).get j.property})).map
        (fun u j => (u.2 (poissonGoodWordTickIndex w (s j))).2) := by
  let _ := Fintype.ofFinite U
  let J := {j : Fin k // (w j).isSome}
  let h (j : J) := poissonGoodWordTickIndex w j
  let q (j : J) := (w j).get j.property
  let A := Measure.pi (fun j => Measure.pi (fun i => poissonMeasure (r i * dt j)))
  let D := Measure.pi (fun j => poissonMeasure ((∑ i, r i) * dt j))
  let E := Measure.infinitePi (fun _ : ℕ => τ)
  let Z := Measure.infinitePi (fun _ : ℕ => μ)
  let W := Measure.infinitePi (fun _ : ℕ => τ.prod μ)
  let C : Set (ℕ → I × B) := {z | ∀ j : J, (z (h j)).1 = q j}
  let f (z : ℕ → B) (j : U) := z (e j)
  let g (z : ℕ → I × B) (j : J) := (z (h j)).2
  let v (z : J → B) (j : U) := z (s j)
  have hf : Measurable f := Measurable.of_eval fun j => measurable_pi_apply _
  have hg : Measurable g := Measurable.of_eval fun j =>
    measurable_snd.comp (measurable_pi_apply _)
  have hv : Measurable v := Measurable.of_eval fun j => measurable_pi_apply _
  have hA := iidStream_map_injective_selection μ e he
  have hW := iidPairedStream_restrict_map_rows τ μ h (poissonGoodWordTickIndex_injective w) q
  have hprod : E (poissonGoodWordTagEvent w) = ∏ j : J, τ {q j} := by
    let H (z : ℕ → I) (j : J) := z (h j)
    have hH : Measurable H := Measurable.of_eval fun j => measurable_pi_apply _
    change E (H ⁻¹' {q}) = _
    rw [← Measure.map_apply hH (measurableSet_singleton _),
      show E.map H = _ from iidStream_map_injective_selection τ h
        (poissonGoodWordTickIndex_injective w)]
    have heq : ({q} : Set (J → I)) = Set.pi Set.univ (fun j => {q j}) := by
      ext z
      simp only [Set.mem_singleton_iff, Set.mem_pi, Set.mem_univ, true_implies]
      exact ⟨fun hz => congrFun hz, funext⟩
    rw [heq, Measure.infinitePi_eq_pi, Measure.pi_pi]
  have hmass : A {poissonGoodWordCounts w} =
      D {poissonGoodWordTickCounts w} * ∏ j : J, τ {q j} := by
    have h := poissonGoodWord_independent_eq_merged w r dt τ hr hτ
    change (A {poissonGoodWordCounts w}).toReal =
      ((D.prod E) ({poissonGoodWordTickCounts w} ×ˢ poissonGoodWordTagEvent w)).toReal at h
    rw [Measure.prod_prod, hprod] at h
    have hfinite : (∏ j : J, τ {q j}) ≠ ∞ := ENNReal.prod_ne_top (fun _ _ => measure_ne_top _ _)
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
      (ENNReal.mul_ne_top (measure_ne_top _ _) hfinite)).mp h
  change ((A.prod Z).restrict ({poissonGoodWordCounts w} ×ˢ Set.univ)).map (f ∘ Prod.snd) =
    ((D.prod W).restrict ({poissonGoodWordTickCounts w} ×ˢ C)).map ((v ∘ g) ∘ Prod.snd)
  rw [← Measure.restrict_prod_eq_prod_univ, ← Measure.prod_restrict,
    ← Measure.map_map hf measurable_snd, Measure.map_snd_prod, Measure.restrict_apply_univ,
    Measure.map_smul _ hf.aemeasurable, show Z.map f = _ from hA, Measure.infinitePi_eq_pi,
    ← Measure.map_map (hv.comp hg) measurable_snd, Measure.map_snd_prod,
    Measure.restrict_apply_univ, Measure.map_smul _ (hv.comp hg).aemeasurable,
    ← Measure.map_map hv hg, show (W.restrict C).map g = _ from hW,
    Measure.map_smul _ hv.aemeasurable, show (Measure.pi (fun _ : J => μ)).map v = _
      from iidPi_select μ s hs, smul_smul, hmass]

end Rhone.Coalescent.ExchangeablePartition
