/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Probability.Skorokhod.TimeMeshJ1

/-! # Compact finite-state path families with separated jump times -/

@[expose] public section

namespace Rhone.MarkovChain

open External.RandomTrees.Skorokhod

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem isCompact_separated_timeMeshPaths_of_isCompact {T δ : ℝ} {S : Type*} [MetricSpace S]
    (hδ : 0 < δ) (K : ℕ) {B : Set S} (hB : IsCompact B) :
    IsCompact {f : D T S | ∃ n ≤ K, ∃ a : StrictTimeMesh n T,
      ∃ z : Fin (n + 2) → S,
        (∀ i, z i ∈ B) ∧ (∀ i j, i < j → (a.val i : ℝ) + δ ≤ (a.val j : ℝ)) ∧ f = timeMeshPath a z} := by
  let A (n : ℕ) : Set (Fin (n + 2) → Set.Icc (0 : ℝ) T) :=
    {a | (a 0 : ℝ) = 0 ∧ (a (Fin.last (n + 1)) : ℝ) = T ∧
      ∀ i j, i < j → (a i : ℝ) + δ ≤ (a j : ℝ)}
  have hclosed (n : ℕ) : IsClosed (A n) := by
    let G : Set (Fin (n + 2) → Set.Icc (0 : ℝ) T) :=
      {a | ∀ i j, i < j → (a i : ℝ) + δ ≤ (a j : ℝ)}
    have hG : IsClosed G := by
      have hset : G = ⋂ i : Fin (n + 2), ⋂ j : Fin (n + 2), ⋂ (_ : i < j),
          {a : Fin (n + 2) → Set.Icc (0 : ℝ) T | (a i : ℝ) + δ ≤ (a j : ℝ)} := by
        ext a
        simp [G]
      rw [hset]
      exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_le ((continuous_subtype_val.comp (continuous_apply i)).add continuous_const)
          (continuous_subtype_val.comp (continuous_apply j))
    change IsClosed ({a | (a 0 : ℝ) = 0} ∩ ({a | (a (Fin.last (n + 1)) : ℝ) = T} ∩ G))
    exact (isClosed_eq (continuous_subtype_val.comp (continuous_apply 0)) continuous_const).inter
      ((isClosed_eq (continuous_subtype_val.comp (continuous_apply _)) continuous_const).inter hG)
  let toMesh (n : ℕ) (a : A n) : StrictTimeMesh n T :=
    ⟨a.val, (fun i j hij => by
      change (a.val i : ℝ) < (a.val j : ℝ)
      exact lt_of_lt_of_le (lt_add_of_pos_right _ hδ) (a.property.2.2 i j hij)),
      a.property.1, a.property.2.1⟩
  let path (n : ℕ) (p : A n × (Fin (n + 2) → B)) := timeMeshPath (toMesh n p.1) (fun i => (p.2 i).val)
  have hcompact (n : ℕ) : IsCompact (Set.range (path n)) := by
    have : CompactSpace (A n) := isCompact_iff_compactSpace.mp (hclosed n).isCompact
    have : CompactSpace B := isCompact_iff_compactSpace.mp hB
    have hmesh : Continuous (toMesh n) := continuous_subtype_val.subtype_mk _
    exact isCompact_range (continuous_timeMeshPath.comp
      ((hmesh.comp continuous_fst).prodMk
        (continuous_pi fun i => continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))))
  have he : {f : D T S | ∃ n ≤ K, ∃ a : StrictTimeMesh n T,
      ∃ z : Fin (n + 2) → S,
        (∀ i, z i ∈ B) ∧ (∀ i j, i < j → (a.val i : ℝ) + δ ≤ (a.val j : ℝ)) ∧ f = timeMeshPath a z} =
        ⋃ n : Fin (K + 1), Set.range (path n.val) := by
    ext f
    constructor
    · rintro ⟨n, hn, a, z, hzB, hz, rfl⟩
      exact Set.mem_iUnion.mpr ⟨⟨n, Nat.lt_succ_of_le hn⟩,
        ⟨(⟨a.val, a.property.2.1, a.property.2.2, hz⟩, fun i => ⟨z i,hzB i⟩), rfl⟩⟩
    · intro hf
      obtain ⟨n, ⟨⟨a, z⟩, ha⟩⟩ := Set.mem_iUnion.mp hf
      exact ⟨n.val, Nat.lt_succ_iff.mp n.isLt, toMesh n.val a, (fun i => (z i).val), (fun i => (z i).property), a.property.2.2, ha.symm⟩
  rw [he]
  exact isCompact_iUnion fun n => hcompact n.val

theorem isCompact_separated_timeMeshPaths {T δ : ℝ} {S : Type*} [MetricSpace S] [Finite S]
    (hδ : 0 < δ) (K : ℕ) :
    IsCompact {f : D T S | ∃ n ≤ K, ∃ a : StrictTimeMesh n T,
      ∃ z : Fin (n + 2) → S,
        (∀ i j, i < j → (a.val i : ℝ) + δ ≤ (a.val j : ℝ)) ∧ f = timeMeshPath a z} := by
  simpa using isCompact_separated_timeMeshPaths_of_isCompact hδ K
    (Set.finite_univ.isCompact : IsCompact (Set.univ : Set S))

end Rhone.MarkovChain
