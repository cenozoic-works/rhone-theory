/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.Diploid.WrightFisherAbsorption

/-! # Fixation of the equal-effect class in the four-copy additive diploid chain

Source: durrett2008, §8.3, pp. 334–336, for the diffusion comparison. -/

@[expose] public section

namespace Rhone.MarkovChain

private noncomputable def equalEffectClassFixationProb (i : Fin 5) : ℝ :=
  if i = 0 then 0 else if i = 1 then 7638880663193 / 14004195017396 else
  if i = 2 then 5583405498293 / 7002097508698 else
  if i = 3 then 12991075428915 / 14004195017396 else 1

/-- Additive genotype fitness `(2, 3/2, 1)` with two copies of each allelic class. -/
theorem diploid_equalEffectClass_fixation_eq :
    let C := diploidSelectedCountChain 2 2 (3 / 2) 1
      (by norm_num) (by norm_num) (by norm_num)
    (C.pathLaw 2).real {ω | ∃ n, ω n = Fin.last 4} = 5583405498293 / 7002097508698 := by
  dsimp only
  let C := diploidSelectedCountChain 2 2 (3 / 2) 1
    (by norm_num) (by norm_num) (by norm_num)
  have hspec := fixation_prob_wf_diploid_selection 2 (by decide) 2 (3 / 2) 1
    (by norm_num) (by norm_num) (by norm_num)
  change FixationProbSpec C {Fin.last 4} {0} at hspec
  have hchoose : Nat.choose 4 2 = 6 := by decide
  have hsolution : IsFixationSolution C {Fin.last 4} {0} equalEffectClassFixationProb := by
    refine ⟨?_, ?_, ?_⟩
    · funext i
      rw [FinChain.expect_apply]
      fin_cases i <;> norm_num [C, diploidSelectedCountChain, binomRow, Rhone.Dynamics.selStep,
        Rhone.Dynamics.meanFit, Fin.sum_univ_succ, equalEffectClassFixationProb,
        Fin.isValue, Fin.val_succ, Fin.val_zero, hchoose]
    · intro i hi
      obtain rfl := Finset.mem_singleton.mp hi
      norm_num [equalEffectClassFixationProb, Fin.ext_iff]
    · intro i hi
      obtain rfl := Finset.mem_singleton.mp hi
      simp [equalEffectClassFixationProb]
  have heq := congrFun (hspec.2.2 _ hsolution) (2 : Fin 5)
  have hprob := hspec.1 (2 : Fin 5)
  simpa [C, equalEffectClassFixationProb] using hprob.trans heq.symm

end Rhone.MarkovChain
