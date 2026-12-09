/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.TwoLocus.HillRobertson
public import Rhone.MarkovChain.LinkedSelection.HillRobertsonDiploid
public import Rhone.MarkovChain.LinkedSelection.HillRobertsonDiploidEqualEffect

/-! # Finite four-copy diploid fixation compared with the Hill–Robertson diffusion

Source: durrett2008, §8.3, equation (8.12), p. 335. -/

@[expose] public section

namespace Rhone.Diffusion

open Rhone.MarkovChain

/-- Source: durrett2008, §8.3, equation (8.12), for the diffusion comparison. -/
theorem diploid_hillRobertson_four_copy_strictly_below_diffusion :
    let C := diploidSelectedCountChain 2 2 (3 / 2) 1 (by norm_num) (by norm_num) (by norm_num)
    ((equalEffectCountChain C).pathLaw ⟨2, 1⟩).real
      {ω | ∃ n, ω n = equalEffectAllFocal 4} < hillRobertsonFixation 2 (1 / 4) (1 / 2) := by
  dsimp only
  let C := diploidSelectedCountChain 2 2 (3 / 2) 1 (by norm_num) (by norm_num) (by norm_num)
  have hC : C.IsAbsorbingSet (fixationBoundary 4) :=
    (diploidSelectedCountChain_boundary (N := 2) (by norm_num) 2 (3 / 2) 1
      (by norm_num) (by norm_num) (by norm_num)).1
  have h0 : C.IsAbsorbing 0 := hC _ (by simp [mem_fixationBoundary])
  have h1 : C.IsAbsorbing (Fin.last 4) := hC _ (by simp [mem_fixationBoundary])
  have hpos (i : Fin 5) : 0 < C.P i 0 ∨ 0 < C.P i (Fin.last 4) := by
    fin_cases i <;> norm_num [C, diploidSelectedCountChain, binomRow, Rhone.Dynamics.selStep,
      Rhone.Dynamics.meanFit, Fin.val_last]
  have hclass := (fixation_prob_wf_diploid_selection 2 (by norm_num) 2 (3 / 2) 1
    (by norm_num) (by norm_num) (by norm_num)).1 (2 : Fin 5)
  have hpin : C.enterProb {Fin.last 4} 2 = 5583405498293 / 7002097508698 := by
    calc
      _ = (C.pathLaw 2).real {ω | ∃ n, ω n = Fin.last 4} := by
        simpa only [Finset.mem_singleton] using hclass.symm
      _ = _ := diploid_equalEffectClass_fixation_eq
  change ((equalEffectCountChain C).pathLaw ⟨2, 1⟩).real _ < _
  rw [equalEffectCountChain_focal_fixation (by norm_num) C h0 h1 hpos ⟨2, 1⟩, hpin]
  refine lt_trans ?_ two_favored_singletons_hillRobertson_diffusion
  norm_num [equalEffectRatio]

end Rhone.Diffusion
