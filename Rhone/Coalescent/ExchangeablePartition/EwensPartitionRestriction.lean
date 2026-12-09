/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.ExchangeablePartition.EwensPartitions
public import Rhone.Coalescent.KingmanSamplingConsistency

/-! # Projective consistency of labelled Ewens laws -/

@[expose] public section

namespace Rhone.Coalescent

open Finset Rhone.Probability Rhone.Combinatorics

/-- Source: berestycki2009, sec. 1.3.1, eq. (8), p. 17. -/
def mapPartitionFamily {n N : ℕ} (e : Fin n ↪ Fin N) (ζ : Finset (Finset (Fin n))) :
    Finset (Finset (Fin N)) := ζ.image (Finset.map e)

/-- Source: berestycki2009, sec. 1.3.1, eq. (8), p. 17. -/
noncomputable def pullbackPartitionFamily {n N : ℕ} (e : Fin n ↪ Fin N)
    (η : Finset (Finset (Fin N))) : Finset (Finset (Fin n)) :=
  (η.image (fun B => B.preimage e e.injective.injOn)).erase ∅

/-- Source: berestycki2009, sec. 1.3.1, eq. (8), p. 17. -/
theorem isSetPartition_mapPartitionFamily {n N : ℕ} (e : Fin n ↪ Fin N)
    {s : Finset (Fin n)} {ζ : Finset (Finset (Fin n))} (hζ : IsSetPartition s ζ) :
    IsSetPartition (s.map e) (mapPartitionFamily e ζ) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro h
    obtain ⟨B, hB, hBe⟩ := Finset.mem_image.mp h
    have : B = ∅ := Finset.map_injective e (by simpa using hBe)
    exact hζ.1 (this ▸ hB)
  · intro B hB
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hB
    exact Finset.map_subset_map.mpr (hζ.2.1 C hC)
  · intro B hB C hC hBC
    obtain ⟨B', hB', rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨C', hC', rfl⟩ := Finset.mem_image.mp hC
    exact (Finset.disjoint_map e).mpr
      (hζ.2.2.1 B' hB' C' hC' (fun h => hBC (congrArg (Finset.map e) h)))
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨B, hB, hyB⟩ := hζ.2.2.2 y hy
    exact ⟨B.map e, Finset.mem_image.mpr ⟨B, hB, rfl⟩, Finset.mem_map.mpr ⟨y, hyB, rfl⟩⟩

/-- Source: berestycki2009, sec. 1.3.1, eq. (8), p. 17. -/
theorem isSetPartition_pullbackPartitionFamily {n N : ℕ} (e : Fin n ↪ Fin N)
    {s : Finset (Fin N)} {η : Finset (Finset (Fin N))} (hη : IsSetPartition s η)
    (he : ∀ x, e x ∈ s) :
    IsSetPartition (Finset.univ : Finset (Fin n)) (pullbackPartitionFamily e η) := by
  classical
  refine ⟨Finset.notMem_erase _ _, fun B _ => Finset.subset_univ B, ?_, ?_⟩
  · intro B hB C hC hBC
    obtain ⟨B', hB', rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hB)
    obtain ⟨C', hC', rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hC)
    have hne : B' ≠ C' := fun h => hBC (congrArg (fun D => D.preimage e e.injective.injOn) h)
    exact Finset.disjoint_left.mpr fun x hxB hxC =>
      Finset.disjoint_left.mp (hη.2.2.1 B' hB' C' hC' hne)
        (Finset.mem_preimage.mp hxB) (Finset.mem_preimage.mp hxC)
  · intro x _
    obtain ⟨B, hB, hxB⟩ := hη.2.2.2 (e x) (he x)
    have hx : x ∈ B.preimage e e.injective.injOn := Finset.mem_preimage.mpr hxB
    refine ⟨B.preimage e e.injective.injOn, ?_, hx⟩
    exact Finset.mem_erase.mpr ⟨(Finset.nonempty_iff_ne_empty.mp ⟨x, hx⟩),
      Finset.mem_image.mpr ⟨B, hB, rfl⟩⟩

/-- Source: berestycki2009, sec. 1.3.1, eq. (8), p. 17. -/
theorem pullbackPartitionFamily_map {n N : ℕ} (e : Fin n ↪ Fin N)
    (ζ : Finset (Finset (Fin n))) :
    pullbackPartitionFamily e (mapPartitionFamily e ζ) = ζ.erase ∅ := by
  classical
  unfold pullbackPartitionFamily mapPartitionFamily
  simp only [Finset.image_image, Function.comp_def, Finset.preimage_map]
  change (ζ.image id).erase ∅ = ζ.erase ∅
  rw [Finset.image_id]

/-- Source: berestycki2009, sec. 1.3.1, eq. (8), p. 17. -/
theorem mapPartitionFamily_pullback {n N : ℕ} (e : Fin n ↪ Fin N)
    {η : Finset (Finset (Fin N))} (h0 : ∅ ∉ η)
    (he : ∀ B ∈ η, ∀ y ∈ B, ∃ x, e x = y) :
    mapPartitionFamily e (pullbackPartitionFamily e η) = η := by
  classical
  have hmap (B : Finset (Fin N)) (hB : B ∈ η) :
      (B.preimage e e.injective.injOn).map e = B := by
    ext y
    constructor
    · intro hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
      exact Finset.mem_preimage.mp hx
    · intro hy
      obtain ⟨x, rfl⟩ := he B hB y hy
      exact Finset.mem_map.mpr ⟨x, Finset.mem_preimage.mpr hy, rfl⟩
  have hn : ∅ ∉ η.image (fun B => B.preimage e e.injective.injOn) := by
    rintro h
    obtain ⟨B, hB, hBe⟩ := Finset.mem_image.mp h
    have : B = ∅ := by rw [← hmap B hB, hBe, Finset.map_empty]
    exact h0 (this ▸ hB)
  unfold mapPartitionFamily pullbackPartitionFamily
  rw [Finset.erase_eq_of_notMem hn, Finset.image_image]
  have : η.image (fun B => (B.preimage e e.injective.injOn).map e) = η.image id :=
    Finset.image_congr fun B hB => hmap B hB
  simpa only [Function.comp_def, Finset.image_id] using this

/-- Source: berestycki2009, sec. 1.3.1, eq. (8), p. 17. -/
theorem ewensSetWeight_mapPartitionFamily {n N : ℕ} (e : Fin n ↪ Fin N)
    (θ : ℝ) (m : ℕ) (ζ : Finset (Finset (Fin n))) :
    ewensSetWeight θ m (mapPartitionFamily e ζ) = ewensSetWeight θ m ζ := by
  classical
  unfold ewensSetWeight mapPartitionFamily
  rw [Finset.card_image_of_injective _ (Finset.map_injective e),
    Finset.prod_image (fun B _ C _ h => Finset.map_injective e h)]
  simp only [Finset.card_map]

/-- Source: berestycki2009, sec. 1.3.1, eq. (8), p. 17. -/
theorem crpPartition_map_embedding {θ : ℝ} (hθ : 0 < θ) {n N : ℕ}
    (e : Fin n ↪ Fin N) (hn : n ≤ N)
    (he : (Finset.univ : Finset (Fin n)).map e = initSeg N n) :
    (crpPartition hθ n).map (fun P => mapPartitionFamily e P.parts) = crp θ N n := by
  classical
  have hvalid (P : Finpartition (Finset.univ : Finset (Fin n))) :
      IsSetPartition (initSeg N n) (mapPartitionFamily e P.parts) := by
    rw [← he]
    exact isSetPartition_mapPartitionFamily e (isSetPartition_parts P)
  ext η
  by_cases hη : IsSetPartition (initSeg N n) η
  · have hcover (x : Fin n) : e x ∈ initSeg N n := by
      rw [← he]
      exact Finset.mem_map.mpr ⟨x, Finset.mem_univ _, rfl⟩
    let Q : Finpartition (Finset.univ : Finset (Fin n)) :=
      finpartitionOfSetPartition (isSetPartition_pullbackPartitionFamily e hη hcover)
    have hQE : mapPartitionFamily e Q.parts = η := by
      apply mapPartitionFamily_pullback e hη.1
      intro B hB y hy
      have hy' := hη.2.1 B hB hy
      rw [← he] at hy'
      obtain ⟨x, _, hx⟩ := Finset.mem_map.mp hy'
      exact ⟨x, hx⟩
    rw [← hQE, PMF.map_apply, tsum_eq_single Q]
    · rw [ite_eq_left rfl]
      change crp θ n n Q.parts = crp θ N n (mapPartitionFamily e Q.parts)
      rw [crp_apply hθ n le_rfl, initSeg_self, ite_eq_left (isSetPartition_parts Q),
        crp_apply hθ N hn, ite_eq_left (hvalid Q), ewensSetWeight_mapPartitionFamily]
    · intro P hPQ
      rw [ite_eq_right]
      intro h
      apply hPQ
      exact Finpartition.ext ((Finset.image_injective (Finset.map_injective e)) h.symm)
  · rw [crp_apply hθ N hn, ite_eq_right hη, PMF.map_apply]
    rw [ENNReal.tsum_eq_zero]
    intro P
    rw [ite_eq_right]
    intro h
    exact hη (h.symm ▸ hvalid P)

/-- Source: berestycki2009, sec. 1.3.1, eq. (8), p. 17. -/
theorem crpPartition_map_parts {θ : ℝ} (hθ : 0 < θ) (n : ℕ) :
    (crpPartition hθ n).map (fun P => P.parts) = crp θ n n := by
  have hmap : Finset.map (Function.Embedding.refl (Fin n)) =
      (id : Finset (Fin n) → Finset (Fin n)) := by
    funext B
    exact Finset.map_refl
  simpa only [mapPartitionFamily, hmap, Finset.image_id] using
    crpPartition_map_embedding hθ (Function.Embedding.refl (Fin n)) le_rfl
      (by simp [initSeg_self])

/-- Source: berestycki2009, sec. 1.3.1, eq. (8), p. 17. -/
theorem pullbackPartitionFamily_dropLast {n : ℕ} (η : Finset (Finset (Fin (n + 1)))) :
    pullbackPartitionFamily Fin.castSuccEmb (dropElem (Fin.last n) η) =
      pullbackPartitionFamily Fin.castSuccEmb η := by
  classical
  have hpre (B : Finset (Fin (n + 1))) :
      (B.erase (Fin.last n)).preimage Fin.castSuccEmb Fin.castSuccEmb.injective.injOn =
        B.preimage Fin.castSuccEmb Fin.castSuccEmb.injective.injOn := by
    ext x
    simp [Finset.mem_preimage]
  ext B
  simp only [pullbackPartitionFamily, dropElem, Finset.mem_erase, Finset.mem_image]
  constructor
  · rintro ⟨hB, C, ⟨_, D, hD, rfl⟩, hC⟩
    exact ⟨hB, D, hD, (hpre D).symm.trans hC⟩
  · rintro ⟨hB, D, hD, hC⟩
    refine ⟨hB, D.erase (Fin.last n), ⟨?_, D, hD, rfl⟩, (hpre D).trans hC⟩
    intro hD0
    apply hB
    calc
      B = D.preimage Fin.castSuccEmb Fin.castSuccEmb.injective.injOn := hC.symm
      _ = (D.erase (Fin.last n)).preimage Fin.castSuccEmb Fin.castSuccEmb.injective.injOn :=
        (hpre D).symm
      _ = ∅ := by rw [hD0]; simp

/-- Source: berestycki2009, sec. 1.3.1, eq. (8), p. 17. -/
noncomputable def restrictLastPartition {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin (n + 1)))) :
    Finpartition (Finset.univ : Finset (Fin n)) :=
  finpartitionOfSetPartition (isSetPartition_pullbackPartitionFamily Fin.castSuccEmb
    (isSetPartition_parts P) (fun _ => Finset.mem_univ _))

/-- Source: berestycki2009, sec. 1.3.1, eq. (8), p. 17. -/
theorem crpPartition_restrictLast {θ : ℝ} (hθ : 0 < θ) (n : ℕ) :
    (crpPartition hθ (n + 1)).map restrictLastPartition = crpPartition hθ n := by
  classical
  have he : (Finset.univ : Finset (Fin n)).map Fin.castSuccEmb = initSeg (n + 1) n := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, mem_initSeg]
    constructor
    · rintro ⟨y, rfl⟩
      exact y.isLt
    · intro hx
      exact ⟨⟨x, hx⟩, Fin.ext rfl⟩
  have hparts :
      ((crpPartition hθ (n + 1)).map restrictLastPartition).map (fun P => P.parts) =
        (crpPartition hθ n).map (fun P => P.parts) := by
    rw [PMF.map_comp]
    change (crpPartition hθ (n + 1)).map
      (fun P => pullbackPartitionFamily Fin.castSuccEmb P.parts) = _
    calc
      _ = ((crpPartition hθ (n + 1)).map (fun P => P.parts)).map
          (pullbackPartitionFamily Fin.castSuccEmb) := by rw [PMF.map_comp]; rfl
      _ = (crp θ (n + 1) (n + 1)).map
          (pullbackPartitionFamily Fin.castSuccEmb) := by rw [crpPartition_map_parts]
      _ = ((crp θ (n + 1) (n + 1)).map (dropElem (Fin.last n))).map
          (pullbackPartitionFamily Fin.castSuccEmb) := by
        rw [PMF.map_comp]
        congr 1
        funext η
        exact (pullbackPartitionFamily_dropLast η).symm
      _ = (crp θ (n + 1) n).map
          (pullbackPartitionFamily Fin.castSuccEmb) := by
        simpa only [Fin.last] using congrArg
          (fun μ => μ.map (pullbackPartitionFamily Fin.castSuccEmb))
          (crp_dropElem hθ (Nat.lt_succ_self n))
      _ = ((crpPartition hθ n).map (fun P => mapPartitionFamily Fin.castSuccEmb P.parts)).map
          (pullbackPartitionFamily Fin.castSuccEmb) := by
        rw [crpPartition_map_embedding hθ Fin.castSuccEmb (Nat.le_succ n) he]
      _ = (crpPartition hθ n).map (fun P => P.parts) := by
        rw [PMF.map_comp]
        congr 1
        funext P
        change pullbackPartitionFamily Fin.castSuccEmb (mapPartitionFamily Fin.castSuccEmb
          P.parts) = P.parts
        rw [pullbackPartitionFamily_map, Finset.erase_eq_of_notMem (isSetPartition_parts P).1]
  ext P
  have hsum (μ : PMF (Finpartition (Finset.univ : Finset (Fin n)))) :
      μ.map (fun Q => Q.parts) P.parts = μ P := by
    rw [PMF.map_apply, tsum_eq_single P]
    · rw [ite_eq_left rfl]
    · intro Q hQP
      rw [ite_eq_right]
      intro h
      exact hQP (Finpartition.ext h.symm)
  have hP := congrArg (fun μ => μ P.parts) hparts
  simpa only [hsum] using hP

/-- Source: berestycki2009, sec. 1.3.1, eq. (8), p. 17. -/
theorem restrictLastPartition_eq_restrictLast {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin (n + 1)))) :
    restrictLastPartition P = restrictLast P := by
  classical
  apply eq_of_part_eq
  intro a
  rw [part_restrictLast]
  have ha : a ∈ restrictBlock (P.part (Fin.castSucc a)) :=
    mem_restrictBlock.mpr (P.mem_part (Finset.mem_univ _))
  have hpre : (P.part (Fin.castSucc a)).preimage Fin.castSuccEmb
      Fin.castSuccEmb.injective.injOn = restrictBlock (P.part (Fin.castSucc a)) := by
    ext b
    simp only [Finset.mem_preimage, mem_restrictBlock]
    rfl
  apply Finpartition.part_eq_of_mem
  · change restrictBlock (P.part (Fin.castSucc a)) ∈
      pullbackPartitionFamily Fin.castSuccEmb P.parts
    apply Finset.mem_erase.mpr
    refine ⟨Finset.nonempty_iff_ne_empty.mp ⟨a, ha⟩, ?_⟩
    exact Finset.mem_image.mpr ⟨P.part (Fin.castSucc a),
      P.part_mem.mpr (Finset.mem_univ _), hpre⟩
  · exact ha

/-- Source: berestycki2009, sec. 1.3.1, eq. (8), p. 17. -/
theorem crpPartition_restrictLast_canonical {θ : ℝ} (hθ : 0 < θ) (n : ℕ) :
    (crpPartition hθ (n + 1)).map restrictLast = crpPartition hθ n := by
  have hrestrict : (restrictLastPartition :
      Finpartition (Finset.univ : Finset (Fin (n + 1))) →
        Finpartition (Finset.univ : Finset (Fin n))) = restrictLast :=
    funext restrictLastPartition_eq_restrictLast
  rw [← hrestrict]
  exact crpPartition_restrictLast hθ n

end Rhone.Coalescent
