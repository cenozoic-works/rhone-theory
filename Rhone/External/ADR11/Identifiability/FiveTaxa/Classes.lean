/-
Provenance:
  source: https://github.com/vltanh/lean4-adr11
  commit: 2db7f81359758bc49f52bc13c51f2640f8f2a7fd
  path: ADR11/Identifiability/FiveTaxa/Classes.lean
  license: Apache-2.0
  authors: The-Anh Vu-Le
  bib: vu_le2026_adr11
  declarations: Rhone.ADR11.cls_leastClass <- ADR11.cls_leastClass, Rhone.ADR11.cls_secondClass <-
    ADR11.cls_secondClass, Rhone.ADR11.cls_mostProbable <- ADR11.cls_mostProbable,
    Rhone.ADR11.cls_u_congr <- ADR11.cls_u_congr, Rhone.ADR11.cls_leastClass_congr <-
    ADR11.cls_leastClass_congr, Rhone.ADR11.cls_secondClass_congr <- ADR11.cls_secondClass_congr,
    Rhone.ADR11.cls_mostProbable_congr <- ADR11.cls_mostProbable_congr, Rhone.ADR11.cls_u_relabel
    <- ADR11.cls_u_relabel, Rhone.ADR11.cls_cherries <- ADR11.cls_cherries,
    Rhone.ADR11.cls_partners <- ADR11.cls_partners, Rhone.ADR11.cls_mem_leastClass <-
    ADR11.cls_mem_leastClass, Rhone.ADR11.cls_mem_secondClass <- ADR11.cls_mem_secondClass,
    Rhone.ADR11.cls_mem_mostProbable <- ADR11.cls_mem_mostProbable, Rhone.ADR11.cls_u_relabel_symm
    <- ADR11.cls_u_relabel_symm, Rhone.ADR11.cls_mem_leastClass_relabel_iff <-
    ADR11.cls_mem_leastClass_relabel_iff, Rhone.ADR11.cls_leastClass_relabel <-
    ADR11.cls_leastClass_relabel, Rhone.ADR11.cls_secondClass_relabel <-
    ADR11.cls_secondClass_relabel, Rhone.ADR11.cls_mostProbable_relabel <-
    ADR11.cls_mostProbable_relabel, Rhone.ADR11.cls_not_mem_leastClass_iff <-
    ADR11.cls_not_mem_leastClass_iff, Rhone.ADR11.cls_secondClass_eq_filter <-
    ADR11.cls_secondClass_eq_filter
  changes: namespace renamed to Rhone.ADR11; module imports relocated; seven Unicode helper names
    made ASCII; citing docstrings added; tactics restyled
-/
module

public import Rhone.External.ADR11.SmallTrees
public import Rhone.External.ADR11.MSC.Relabel

/-! # ADR11 source port -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

@[expose] public section

namespace Rhone.ADR11

open Finset

open scoped Classical in
/-- Source: vu_le2026_adr11, “ADR11/Identifiability/FiveTaxa/Classes.lean:44 ADR11.cls_leastClass”.
-/
noncomputable def cls_leastClass (τ : SpeciesTree (Fin 5)) : Finset ℕ :=
  {i ∈ Icc 1 15 | ∀ j ∈ Icc 1 15, u τ i ≤ u τ j}

open scoped Classical in
/-- Source: vu_le2026_adr11, “ADR11/Identifiability/FiveTaxa/Classes.lean:50 ADR11.cls_secondClass”.
-/
noncomputable def cls_secondClass (τ : SpeciesTree (Fin 5)) : Finset ℕ :=
  {i ∈ Icc 1 15 | i ∉ cls_leastClass τ ∧ ∀ j ∈ Icc 1 15, j ∉ cls_leastClass τ → u τ i ≤ u τ j}

open scoped Classical in
/--
Source: vu_le2026_adr11, “ADR11/Identifiability/FiveTaxa/Classes.lean:55 ADR11.cls_mostProbable”. -/
noncomputable def cls_mostProbable (τ : SpeciesTree (Fin 5)) : Finset ℕ :=
  {i ∈ Icc 1 15 | ∀ j ∈ Icc 1 15, u τ j ≤ u τ i}

/-- Source: vu_le2026_adr11, “ADR11/Identifiability/FiveTaxa/Classes.lean:58 ADR11.cls_u_congr”. -/
theorem cls_u_congr {τ τ' : SpeciesTree (Fin 5)}
    (h : τ.unrootedDist id = τ'.unrootedDist id) (i : ℕ) : u τ i = u τ' i := by
  unfold u
  rw [h]

/-- Source: vu_le2026_adr11, “ADR11/Identifiability/FiveTaxa/Classes.lean:63
ADR11.cls_leastClass_congr”. -/
theorem cls_leastClass_congr {τ τ' : SpeciesTree (Fin 5)}
    (h : τ.unrootedDist id = τ'.unrootedDist id) : cls_leastClass τ = cls_leastClass τ' := by
  ext i
  simp only [cls_leastClass, mem_filter, cls_u_congr h]

/-- Source: vu_le2026_adr11, “ADR11/Identifiability/FiveTaxa/Classes.lean:68
ADR11.cls_secondClass_congr”. -/
theorem cls_secondClass_congr {τ τ' : SpeciesTree (Fin 5)}
    (h : τ.unrootedDist id = τ'.unrootedDist id) : cls_secondClass τ = cls_secondClass τ' := by
  ext i
  simp only [cls_secondClass, mem_filter, cls_leastClass_congr h, cls_u_congr h]

/-- Source: vu_le2026_adr11, “ADR11/Identifiability/FiveTaxa/Classes.lean:73
ADR11.cls_mostProbable_congr”. -/
theorem cls_mostProbable_congr {τ τ' : SpeciesTree (Fin 5)}
    (h : τ.unrootedDist id = τ'.unrootedDist id) : cls_mostProbable τ = cls_mostProbable τ' := by
  ext i
  simp only [cls_mostProbable, mem_filter, cls_u_congr h]

/-- Source: vu_le2026_adr11, “ADR11/Identifiability/FiveTaxa/Classes.lean:80 ADR11.cls_u_relabel”.
-/
theorem cls_u_relabel (τ : SpeciesTree (Fin 5)) (π : Fin 5 ≃ Fin 5) {i j : ℕ}
    (h : relabelFamily π (T5 i) = T5 j) : u (τ.relabel π) j = u τ i := by
  unfold u
  rw [← h, SpeciesTree.unrootedDist_relabel]

/-- Source: vu_le2026_adr11, “ADR11/Identifiability/FiveTaxa/Classes.lean:86 ADR11.cls_cherries”. -/
def cls_cherries (T : Finset (Finset (Fin 5))) : Finset (Finset (Fin 5)) :=
  T.filter fun A => #A = 2

/-- Source: vu_le2026_adr11, “ADR11/Identifiability/FiveTaxa/Classes.lean:90 ADR11.cls_partners”. -/
def cls_partners (c : Fin 5) (S : Finset ℕ) : Finset (Fin 5) :=
  univ.filter fun x => x ≠ c ∧ ∃ i ∈ S, ({c, x} : Finset (Fin 5)) ∈ cls_cherries (T5 i)

/--
Source: vu_le2026_adr11, “ADR11/Identifiability/FiveTaxa/Classes.lean:95 ADR11.cls_mem_leastClass”.
-/
theorem cls_mem_leastClass {τ : SpeciesTree (Fin 5)} {i : ℕ} :
    i ∈ cls_leastClass τ ↔ i ∈ Icc 1 15 ∧ ∀ j ∈ Icc 1 15, u τ i ≤ u τ j := by
  simp only [cls_leastClass, mem_filter]

/--
Source: vu_le2026_adr11, “ADR11/Identifiability/FiveTaxa/Classes.lean:99 ADR11.cls_mem_secondClass”.
-/
theorem cls_mem_secondClass {τ : SpeciesTree (Fin 5)} {i : ℕ} :
    i ∈ cls_secondClass τ ↔ i ∈ Icc 1 15 ∧ i ∉ cls_leastClass τ ∧
      ∀ j ∈ Icc 1 15, j ∉ cls_leastClass τ → u τ i ≤ u τ j := by
  simp only [cls_secondClass, mem_filter]

/-- Source: vu_le2026_adr11, “ADR11/Identifiability/FiveTaxa/Classes.lean:104
ADR11.cls_mem_mostProbable”. -/
theorem cls_mem_mostProbable {τ : SpeciesTree (Fin 5)} {i : ℕ} :
    i ∈ cls_mostProbable τ ↔ i ∈ Icc 1 15 ∧ ∀ j ∈ Icc 1 15, u τ j ≤ u τ i := by
  simp only [cls_mostProbable, mem_filter]

/--
Source: vu_le2026_adr11, “ADR11/Identifiability/FiveTaxa/Classes.lean:112 ADR11.cls_u_relabel_symm”.
-/
theorem cls_u_relabel_symm (τ : SpeciesTree (Fin 5)) (π : Fin 5 ≃ Fin 5) {i j : ℕ}
    (h : relabelFamily π (T5 i) = T5 j) : u τ j = u (τ.relabel π.symm) i := by
  have := cls_u_relabel (τ.relabel π.symm) π h
  rwa [show (τ.relabel π.symm).relabel π = τ by simpa using τ.relabel_relabel_symm π.symm]
    at this

section IndexMap

variable (τ : SpeciesTree (Fin 5)) (π : Fin 5 ≃ Fin 5) {p : ℕ → ℕ}
  (hp : ∀ i ∈ Icc 1 15, p i ∈ Icc 1 15 ∧ relabelFamily π (T5 i) = T5 (p i))
  (hs : ∀ j ∈ Icc 1 15, ∃ i ∈ Icc 1 15, p i = j)

include hp hs in
/-- Source: vu_le2026_adr11, “ADR11/Identifiability/FiveTaxa/Classes.lean:130
ADR11.cls_mem_leastClass_relabel_iff”. -/
theorem cls_mem_leastClass_relabel_iff {i : ℕ} (hi : i ∈ Icc 1 15) :
    p i ∈ cls_leastClass τ ↔ i ∈ cls_leastClass (τ.relabel π.symm) := by
  have hu : ∀ k ∈ Icc 1 15, u τ (p k) = u (τ.relabel π.symm) k := fun k hk =>
    cls_u_relabel_symm τ π (hp k hk).2
  rw [cls_mem_leastClass, cls_mem_leastClass]
  constructor
  · rintro ⟨-, h⟩
    refine ⟨hi, fun l hl => ?_⟩
    rw [← hu i hi, ← hu l hl]
    exact h _ (hp l hl).1
  · rintro ⟨-, h⟩
    refine ⟨(hp i hi).1, fun k hk => ?_⟩
    obtain ⟨l, hl, rfl⟩ := hs k hk
    rw [hu i hi, hu l hl]
    exact h l hl

include hp hs in
/-- Source: vu_le2026_adr11, “ADR11/Identifiability/FiveTaxa/Classes.lean:148
ADR11.cls_leastClass_relabel”. -/
theorem cls_leastClass_relabel :
    cls_leastClass τ = (cls_leastClass (τ.relabel π.symm)).image p := by
  ext j
  rw [mem_image]
  constructor
  · intro hj
    obtain ⟨i, hi, rfl⟩ := hs j (cls_mem_leastClass.1 hj).1
    exact ⟨i, (cls_mem_leastClass_relabel_iff τ π hp hs hi).1 hj, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact (cls_mem_leastClass_relabel_iff τ π hp hs (cls_mem_leastClass.1 hi).1).2 hi

include hp hs in
/-- Source: vu_le2026_adr11, “ADR11/Identifiability/FiveTaxa/Classes.lean:162
ADR11.cls_secondClass_relabel”. -/
theorem cls_secondClass_relabel :
    cls_secondClass τ = (cls_secondClass (τ.relabel π.symm)).image p := by
  have hu : ∀ k ∈ Icc 1 15, u τ (p k) = u (τ.relabel π.symm) k := fun k hk =>
    cls_u_relabel_symm τ π (hp k hk).2
  have hL : ∀ i ∈ Icc 1 15,
      (p i ∈ cls_leastClass τ ↔ i ∈ cls_leastClass (τ.relabel π.symm)) := fun i hi =>
    cls_mem_leastClass_relabel_iff τ π hp hs hi
  ext j
  rw [mem_image]
  simp only [cls_mem_secondClass]
  constructor
  · rintro ⟨hj, hjL, h⟩
    obtain ⟨i, hi, rfl⟩ := hs j hj
    refine ⟨i, ⟨hi, fun hiL => hjL ((hL i hi).2 hiL), fun l hl hlL => ?_⟩, rfl⟩
    rw [← hu i hi, ← hu l hl]
    exact h _ (hp l hl).1 fun h' => hlL ((hL l hl).1 h')
  · rintro ⟨i, ⟨hi, hiL, h⟩, rfl⟩
    refine ⟨(hp i hi).1, fun h' => hiL ((hL i hi).1 h'), fun k hk hkL => ?_⟩
    obtain ⟨l, hl, rfl⟩ := hs k hk
    rw [hu i hi, hu l hl]
    exact h l hl fun h' => hkL ((hL l hl).2 h')

include hp hs in
/-- Source: vu_le2026_adr11, “ADR11/Identifiability/FiveTaxa/Classes.lean:187
ADR11.cls_mostProbable_relabel”. -/
theorem cls_mostProbable_relabel :
    cls_mostProbable τ = (cls_mostProbable (τ.relabel π.symm)).image p := by
  have hu : ∀ k ∈ Icc 1 15, u τ (p k) = u (τ.relabel π.symm) k := fun k hk =>
    cls_u_relabel_symm τ π (hp k hk).2
  ext j
  rw [mem_image]
  simp only [cls_mem_mostProbable]
  constructor
  · rintro ⟨hj, h⟩
    obtain ⟨i, hi, rfl⟩ := hs j hj
    refine ⟨i, ⟨hi, fun l hl => ?_⟩, rfl⟩
    rw [← hu i hi, ← hu l hl]
    exact h _ (hp l hl).1
  · rintro ⟨i, ⟨hi, h⟩, rfl⟩
    refine ⟨(hp i hi).1, fun k hk => ?_⟩
    obtain ⟨l, hl, rfl⟩ := hs k hk
    rw [hu i hi, hu l hl]
    exact h l hl

end IndexMap

/-- Source: vu_le2026_adr11, “ADR11/Identifiability/FiveTaxa/Classes.lean:211
ADR11.cls_not_mem_leastClass_iff”. -/
theorem cls_not_mem_leastClass_iff {τ : SpeciesTree (Fin 5)} {m i : ℕ}
    (hm : m ∈ cls_leastClass τ) (hi : i ∈ Icc 1 15) :
    i ∉ cls_leastClass τ ↔ u τ m < u τ i := by
  rw [cls_mem_leastClass] at hm ⊢
  constructor
  · intro h
    by_contra hle
    exact h ⟨hi, fun j hj => (not_lt.1 hle).trans (hm.2 j hj)⟩
  · rintro hlt ⟨-, h⟩
    exact absurd (h m hm.1) (not_le.2 hlt)

open scoped Classical in
/-- Source: vu_le2026_adr11, “ADR11/Identifiability/FiveTaxa/Classes.lean:225
ADR11.cls_secondClass_eq_filter”. -/
theorem cls_secondClass_eq_filter {τ : SpeciesTree (Fin 5)} {m : ℕ}
    (hm : m ∈ cls_leastClass τ) :
    cls_secondClass τ =
      {i ∈ Icc 1 15 | u τ m < u τ i ∧ ∀ j ∈ Icc 1 15, u τ m < u τ j → u τ i ≤ u τ j} := by
  ext i
  simp only [cls_mem_secondClass, mem_filter]
  constructor
  · rintro ⟨hi, hni, h⟩
    exact ⟨hi, (cls_not_mem_leastClass_iff hm hi).1 hni,
      fun j hj hj' => h j hj ((cls_not_mem_leastClass_iff hm hj).2 hj')⟩
  · rintro ⟨hi, hlt, h⟩
    exact ⟨hi, (cls_not_mem_leastClass_iff hm hi).2 hlt,
      fun j hj hj' => h j hj ((cls_not_mem_leastClass_iff hm hj).1 hj')⟩

end Rhone.ADR11
