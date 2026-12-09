/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.ExchangeablePartition.EwensPartitionRestriction

/-! # Finite exchangeability of labelled Ewens partitions -/

@[expose] public section

namespace Rhone.Coalescent

open Finset Rhone.Probability Rhone.Combinatorics

/-- Source: berestycki2009, sec. 1.1, Definition 1.1. -/
noncomputable def relabelPartition {n : ℕ} (e : Equiv.Perm (Fin n))
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    Finpartition (Finset.univ : Finset (Fin n)) :=
  finpartitionOfSetPartition (ζ := mapPartitionFamily e.toEmbedding P.parts) (by
    simpa only [Finset.map_univ_equiv] using
      isSetPartition_mapPartitionFamily e.toEmbedding (isSetPartition_parts P))

/-- Source: berestycki2009, sec. 1.1, Definition 1.1. -/
theorem parts_relabelPartition {n : ℕ} (e : Equiv.Perm (Fin n))
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    (relabelPartition e P).parts = mapPartitionFamily e.toEmbedding P.parts := rfl

/-- Source: berestycki2009, sec. 1.3.1, Theorems 1.5–1.6, pp. 17–19. -/
theorem crpPartition_relabel {θ : ℝ} (hθ : 0 < θ) (n : ℕ) (e : Equiv.Perm (Fin n)) :
    (crpPartition hθ n).map (relabelPartition e) = crpPartition hθ n := by
  classical
  have hparts :
      ((crpPartition hθ n).map (relabelPartition e)).map (fun P => P.parts) =
        (crpPartition hθ n).map (fun P => P.parts) := by
    rw [PMF.map_comp]
    change (crpPartition hθ n).map
      (fun P => mapPartitionFamily e.toEmbedding P.parts) = _
    rw [crpPartition_map_embedding hθ e.toEmbedding le_rfl
      (by simp only [Finset.map_univ_equiv, initSeg_self]), crpPartition_map_parts]
  have hsum (μ : PMF (Finpartition (Finset.univ : Finset (Fin n))))
      (P : Finpartition (Finset.univ : Finset (Fin n))) :
      μ.map (fun Q => Q.parts) P.parts = μ P := by
    rw [PMF.map_apply, tsum_eq_single P]
    · rw [ite_eq_left rfl]
    · intro Q hQP
      rw [ite_eq_right]
      intro h
      exact hQP (Finpartition.ext h.symm)
  ext P
  simpa only [hsum] using congrArg (fun μ => μ P.parts) hparts

end Rhone.Coalescent
