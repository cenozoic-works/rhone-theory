/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Rhone.Computation.AbsorptionProof

/-! # Kernel arrays give the transition entries of the WF and Moran chains -/

@[expose] public section
namespace Rhone.Computation.Absorption
open MarkovChain

theorem wfKernel_getD_eq (n : Nat) (i j : Fin (n + 1)) :
    (((wfKernel n).getD i #[]).getD j 0 : Real) = (wfChain n).P i j := by
  have hrow : (wfKernel n).getD i #[] = Drift.wfTransition n i := by
    simp [wfKernel, Array.getD, i.isLt, List.getElem_toArray,
      List.getElem_map, List.getElem_range]
  rw [hrow]
  exact Drift.wfTransition_getD_eq n i j

theorem moranKernel_getD_eq (n : Nat) (r : Rat) (hr : 0 < (r : Real))
    (i j : Fin (n + 1)) :
    (((moranKernel n r).getD i #[]).getD j 0 : Real) =
      (moranChain n (r : Real) hr).P i j := by
  have hrow : (moranKernel n r).getD i #[] = Drift.moranTransition n r i := by
    simp [moranKernel, Array.getD, i.isLt, List.getElem_toArray,
      List.getElem_map, List.getElem_range]
  rw [hrow]
  exact Drift.moranTransition_getD_eq n r hr i j

end Rhone.Computation.Absorption
