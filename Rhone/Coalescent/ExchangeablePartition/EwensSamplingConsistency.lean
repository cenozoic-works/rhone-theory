/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.ExchangeablePartition.EwensExchangeability
public import Mathlib.Logic.Equiv.Fintype

/-! # Ewens sampling consistency under finite injections -/

@[expose] public section

namespace Rhone.Coalescent

open Finset Rhone.Probability Rhone.Combinatorics

/-- Source: berestycki2009, sec. 1.3.1, eq. (8), p. 17. -/
noncomputable def pullbackPartition {n N : ℕ} (e : Fin n ↪ Fin N)
    (P : Finpartition (Finset.univ : Finset (Fin N))) :
    Finpartition (Finset.univ : Finset (Fin n)) :=
  finpartitionOfSetPartition (isSetPartition_pullbackPartitionFamily e
    (isSetPartition_parts P) (fun _ => Finset.mem_univ _))

/-- Source: berestycki2009, sec. 1.3.1, eq. (8), p. 17. -/
theorem part_pullbackPartition {n N : ℕ} (e : Fin n ↪ Fin N)
    (P : Finpartition (Finset.univ : Finset (Fin N))) (a : Fin n) :
    (pullbackPartition e P).part a = (P.part (e a)).preimage e e.injective.injOn := by
  classical
  apply Finpartition.part_eq_of_mem
  · change (P.part (e a)).preimage e e.injective.injOn ∈
      pullbackPartitionFamily e P.parts
    apply Finset.mem_erase.mpr
    refine ⟨Finset.nonempty_iff_ne_empty.mp ⟨a, ?_⟩, ?_⟩
    · exact Finset.mem_preimage.mpr (P.mem_part (Finset.mem_univ _))
    · exact Finset.mem_image.mpr ⟨P.part (e a), P.part_mem.mpr (Finset.mem_univ _), rfl⟩
  · exact Finset.mem_preimage.mpr (P.mem_part (Finset.mem_univ _))

/-- Source: berestycki2009, sec. 1.3.1, eq. (8), p. 17. -/
theorem pullbackPartition_refl {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    pullbackPartition (Function.Embedding.refl (Fin n)) P = P := by
  classical
  apply eq_of_part_eq
  intro a
  rw [part_pullbackPartition]
  ext x
  simp only [Finset.mem_preimage, Function.Embedding.refl_apply]

/-- Source: berestycki2009, sec. 1.3.1, eq. (8), p. 17. -/
theorem pullbackPartition_comp {n N M : ℕ} (e : Fin n ↪ Fin N) (f : Fin N ↪ Fin M)
    (P : Finpartition (Finset.univ : Finset (Fin M))) :
    pullbackPartition e (pullbackPartition f P) = pullbackPartition (e.trans f) P := by
  classical
  apply eq_of_part_eq
  intro a
  rw [part_pullbackPartition, part_pullbackPartition, part_pullbackPartition]
  ext x
  simp only [Finset.mem_preimage, Function.Embedding.trans_apply]

/-- Source: berestycki2009, sec. 1.3.1, eq. (8), p. 17. -/
theorem pullbackPartition_castSucc {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin (n + 1)))) :
    pullbackPartition Fin.castSuccEmb P = restrictLast P := by
  change restrictLastPartition P = restrictLast P
  exact restrictLastPartition_eq_restrictLast P

/-- Source: berestycki2009, sec. 1.1, Definition 1.1. -/
theorem pullbackPartition_relabel {n N : ℕ} (e f : Fin n ↪ Fin N)
    (σ : Equiv.Perm (Fin N)) (hσ : ∀ a, σ (f a) = e a)
    (P : Finpartition (Finset.univ : Finset (Fin N))) :
    pullbackPartition e (relabelPartition σ P) = pullbackPartition f P := by
  classical
  have hpre (B : Finset (Fin N)) :
      (B.map σ.toEmbedding).preimage e e.injective.injOn =
        B.preimage f f.injective.injOn := by
    ext x
    simp only [Finset.mem_preimage, Finset.mem_map_equiv]
    rw [← hσ x]
    simp only [Equiv.symm_apply_apply]
  apply Finpartition.ext
  change pullbackPartitionFamily e (mapPartitionFamily σ.toEmbedding P.parts) =
    pullbackPartitionFamily f P.parts
  unfold pullbackPartitionFamily mapPartitionFamily
  rw [Finset.image_image]
  simp only [Function.comp_def, hpre]

/-- Source: berestycki2009, sec. 1.3.1, eq. (8), p. 17. -/
theorem crpPartition_pullback_castLE {θ : ℝ} (hθ : 0 < θ) {n N : ℕ} (h : n ≤ N) :
    (crpPartition hθ N).map (pullbackPartition (Fin.castLEEmb h)) = crpPartition hθ n := by
  induction N, h using Nat.le_induction with
  | base =>
    have he : Fin.castLEEmb (Nat.le_refl n) = Function.Embedding.refl (Fin n) := by
      ext i
      rfl
    have hf : pullbackPartition (Function.Embedding.refl (Fin n)) =
        (id : Finpartition (Finset.univ : Finset (Fin n)) → _) :=
      funext pullbackPartition_refl
    rw [he, hf, PMF.map_id]
  | succ N hN ih =>
    have he : (Fin.castLEEmb hN).trans Fin.castSuccEmb =
        Fin.castLEEmb (Nat.le.step hN) := by
      ext i
      rfl
    have hf : pullbackPartition (Fin.castLEEmb (Nat.le.step hN)) =
        pullbackPartition (Fin.castLEEmb hN) ∘ restrictLast := by
      funext P
      change pullbackPartition (Fin.castLEEmb (Nat.le.step hN)) P =
        pullbackPartition (Fin.castLEEmb hN) (restrictLast P)
      rw [← he, ← pullbackPartition_comp, pullbackPartition_castSucc]
    rw [hf, ← PMF.map_comp, crpPartition_restrictLast_canonical]
    exact ih

/-- Source: berestycki2009, sec. 1.3.1, eq. (8), Theorems 1.5–1.6, pp. 17–19. -/
theorem crpPartition_pullback {θ : ℝ} (hθ : 0 < θ) {n N : ℕ} (e : Fin n ↪ Fin N) :
    (crpPartition hθ N).map (pullbackPartition e) = crpPartition hθ n := by
  classical
  have hn : n ≤ N := by simpa using Fintype.card_le_of_injective e e.injective
  let f : Fin n ↪ Fin N := Fin.castLEEmb hn
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair
    (f : Fin n → Fin N) (e : Fin n → Fin N) f.injective e.injective
  have hf : pullbackPartition e ∘ relabelPartition σ = pullbackPartition f := by
    funext P
    exact pullbackPartition_relabel e f σ hσ P
  calc
    _ = ((crpPartition hθ N).map (relabelPartition σ)).map (pullbackPartition e) := by
      rw [crpPartition_relabel]
    _ = (crpPartition hθ N).map (pullbackPartition f) := by rw [PMF.map_comp, hf]
    _ = crpPartition hθ n := crpPartition_pullback_castLE hθ hn

end Rhone.Coalescent
