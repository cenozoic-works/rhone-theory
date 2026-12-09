/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.JumpProcesses.JumpClockCoupling
public import Rhone.Probability.ProcessConstruction.NatClockHeadTail

/-! # Joint head and independent remainder of the common jump clock -/

@[expose] public section

namespace Rhone.MarkovChain

open MeasureTheory ProbabilityTheory Finset

private theorem measurePreserving_prod_middle_swap
    {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    [MeasurableSpace D] (μA : Measure A) (μB : Measure B) (μC : Measure C) (μD : Measure D)
    [IsProbabilityMeasure μA] [IsProbabilityMeasure μB] [IsProbabilityMeasure μC]
    [IsProbabilityMeasure μD] :
    MeasurePreserving (fun w : (A × B) × (C × D) => ((w.1.1, w.2.1), (w.1.2, w.2.2)))
      ((μA.prod μB).prod (μC.prod μD)) ((μA.prod μC).prod (μB.prod μD)) := by
  have h1 := measurePreserving_prodAssoc μA μB (μC.prod μD)
  have h2 := (MeasurePreserving.id μA).prod
    (MeasurePreserving.symm MeasurableEquiv.prodAssoc (measurePreserving_prodAssoc μB μC μD))
  have h3 := (MeasurePreserving.id μA).prod
    ((Measure.measurePreserving_swap (μ := μB) (ν := μC)).prod (MeasurePreserving.id μD))
  have h4 := (MeasurePreserving.id μA).prod (measurePreserving_prodAssoc μC μB μD)
  have h5 := MeasurePreserving.symm MeasurableEquiv.prodAssoc
    (measurePreserving_prodAssoc μA μC (μB.prod μD))
  exact h5.comp (h4.comp (h3.comp (h2.comp h1)))

theorem measurePreserving_jumpClockMeasure_headTail :
    MeasurePreserving
      (fun w : (ℕ → ℝ) × (ℕ → ℝ) => ((w.1 0, w.2 0),
        (fun j : ℕ => w.1 (j + 1), fun j : ℕ => w.2 (j + 1))))
      jumpClockMeasure ((uniformClock.prod (expMeasure 1)).prod jumpClockMeasure) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let U := Measure.infinitePi (fun _ : ℕ => uniformClock)
  let E := Measure.infinitePi (fun _ : ℕ => expMeasure 1)
  have hU := Rhone.Probability.measurePreserving_natHeadTail_infinitePi uniformClock
  have hE := Rhone.Probability.measurePreserving_natHeadTail_infinitePi (expMeasure 1)
  exact (measurePreserving_prod_middle_swap uniformClock U (expMeasure 1) E).comp (hU.prod hE)

theorem FinChain.integral_uniformClock_cdfChoice {n : ℕ} (C : FinChain (Fin (n + 1)))
    (x : Fin (n + 1)) (G : Fin (n + 1) → ℝ) :
    (∫ u, G (cdfChoice (cumulativeMass (C.P x)) u) ∂uniformClock) = ∑ y, C.P x y * G y := by
  let next (u : ℝ) := cdfChoice (cumulativeMass (C.P x)) u
  let A (y : Fin (n + 1)) := {u : ℝ | next u = y}
  have hA (y : Fin (n + 1)) : MeasurableSet (A y) :=
    measurableSet_eq_fun (measurable_cdfChoice _) measurable_const
  have hμ (y : Fin (n + 1)) : uniformClock.real (A y) = C.P x y := by
    rw [Measure.real, uniformClock, restrict_volume_cdfChoice_cumulativeMass
      (C.P x) (C.nonneg x) (C.row_sum x), ENNReal.toReal_ofReal (C.nonneg x y)]
  have he (u : ℝ) : G (next u) = ∑ y, (A y).indicator (fun _ => G y) u := by
    simp [A, Set.indicator_apply]
  change (∫ u, G (next u) ∂uniformClock) = _
  simp_rw [he]
  rw [integral_finsetSum _ (fun y _ => (integrable_const (G y)).indicator (hA y))]
  apply sum_congr rfl
  intro y _
  rw [integral_indicator (hA y), setIntegral_const, hμ, smul_eq_mul]

theorem FinChain.integral_jumpClockMeasure_restart {n : ℕ} (C : FinChain (Fin (n + 1)))
    (x : Fin (n + 1)) (F : ℝ × (Fin (n + 1) × ((ℕ → ℝ) × (ℕ → ℝ))) → ℝ)
    (hF : Measurable F) (B : ℝ) (hB : ∀ w, ‖F w‖ ≤ B) :
    (∫ w, F (w.2 0, (C.categoricalPath w.1 x 1,
      (fun j => w.1 (j + 1), fun j => w.2 (j + 1)))) ∂jumpClockMeasure) =
      ∫ e, ∑ y, C.P x y * (∫ w, F (e, (y, w)) ∂jumpClockMeasure) ∂expMeasure 1 := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let Ω := (ℕ → ℝ) × (ℕ → ℝ)
  let G (v : (ℝ × ℝ) × Ω) := F (v.1.2, (cdfChoice (cumulativeMass (C.P x)) v.1.1, v.2))
  have hG : Measurable G := hF.comp (measurable_fst.snd.prodMk
    (((measurable_cdfChoice _).comp measurable_fst.fst).prodMk measurable_snd))
  have hGi : Integrable G ((uniformClock.prod (expMeasure 1)).prod jumpClockMeasure) :=
    Integrable.of_bound hG.aestronglyMeasurable B (ae_of_all _ fun _ => hB _)
  have hI := measurePreserving_jumpClockMeasure_headTail
  calc
    _ = ∫ v, G v ∂(uniformClock.prod (expMeasure 1)).prod jumpClockMeasure := by
      rw [← hI.map_eq, integral_map hI.measurable.aemeasurable hG.aestronglyMeasurable]
      rfl
    _ = ∫ v, (∫ w, G (v, w) ∂jumpClockMeasure) ∂uniformClock.prod (expMeasure 1) :=
      integral_prod G hGi
    _ = ∫ e, ∫ u, (∫ w, G ((u, e), w) ∂jumpClockMeasure) ∂uniformClock ∂expMeasure 1 :=
      integral_prod_symm _ hGi.integral_prod_left
    _ = _ := by
      apply integral_congr_ae
      exact ae_of_all _ fun e =>
        C.integral_uniformClock_cdfChoice x (fun y => ∫ w, F (e, (y, w)) ∂jumpClockMeasure)

end Rhone.MarkovChain
