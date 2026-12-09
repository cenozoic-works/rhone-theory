/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.BirthDeathGlobalPath
public import Rhone.Diffusion.WrightFisher.BirthDeathPathLaw

/-! # Joint compact windows and global finite-dimensional laws of the birth/death trajectory -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Rhone.MarkovChain
open External.RandomTrees.Skorokhod
open scoped NNReal

variable (b a : ℝ) (hb : 0 < b) (ha : 0 ≤ a) (x : ℕ)

theorem wfDualTrajectory_real_cylinder {r : ℕ} (v : Fin (r + 1) → ℝ≥0)
    (hv : Monotone v) (y : Fin (r + 1) → ℕ) :
    jumpClockMeasure.real {w | ∀ i, wfDualTrajectory b a hb ha x w (v i) = y i} =
      wfUnboundedTransition b a hb.le ha (v 0) x (y 0) *
      ∏ j : Fin r, wfUnboundedTransition b a hb.le ha
        ((v j.succ : ℝ) - v j.castSucc) (y j.castSucc) (y j.succ) := by
  have hRaw := wfDualRawObservation_real_cylinder b a hb ha x
    (fun i => (v i : ℝ)) (v 0).property (fun _ _ h => hv h) y
  refine (congrArg ENNReal.toReal (measure_congr ?_)).trans hRaw
  filter_upwards [ae_wfDualClock_inputs, ae_wfDualTrajectory_rawObservation b a hb ha x]
    with w hw hObs
  apply propext
  exact ⟨fun h i => h i ▸ hObs (v i), fun h i =>
    wfDualRawObservation_unique b a hb ha x w hw.2 (hObs (v i)) (h i)⟩

variable {I : Type*} [Countable I] (T : I → ℝ) (hT : ∀ i, 0 < T i)

theorem ae_wfDualTrajectory_compact_restriction_family :
    ∀ᵐ w ∂jumpClockMeasure, ∀ (i : I) (t : Set.Icc (0 : ℝ) (T i)),
      wfDualTrajectory b a hb ha x w ⟨t, t.property.1⟩ =
        wfDualCompactPath b a hb ha x (hT i) w t :=
  ae_all_iff.mpr fun i => ae_wfDualTrajectory_compact_restriction b a hb ha x (hT i)

variable [∀ i, MeasurableSpace (D (T i) ℕ)] [∀ i, BorelSpace (D (T i) ℕ)]

theorem aemeasurable_wfDualCompactPath_family :
    AEMeasurable (fun (w : DualClockStream) i => wfDualCompactPath b a hb ha x (hT i) w)
      jumpClockMeasure :=
  AEMeasurable.of_eval fun i => aemeasurable_wfDualCompactPath b a hb ha x (hT i)

noncomputable def wfDualJointPathLaw : ProbabilityMeasure ((i : I) → D (T i) ℕ) :=
  ⟨jumpClockMeasure.map (fun w i => wfDualCompactPath b a hb ha x (hT i) w),
    (Measure.isProbabilityMeasure_map_iff
      (aemeasurable_wfDualCompactPath_family b a hb ha x T hT)).2 inferInstance⟩

theorem map_eval_wfDualJointPathLaw (i : I) :
    (wfDualJointPathLaw b a hb ha x T hT : Measure ((i : I) → D (T i) ℕ)).map
        (fun p => p i) =
      (wfDualCompactPathLaw b a hb ha x (hT i) : Measure (D (T i) ℕ)) :=
  AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply i).aemeasurable
    (aemeasurable_wfDualCompactPath_family b a hb ha x T hT)

end Rhone.Diffusion
