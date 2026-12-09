/-
Provenance:
  source: https://github.com/vltanh/lean4-adr11
  commit: 2db7f81359758bc49f52bc13c51f2640f8f2a7fd
  path: ADR11/External/Quartets/Steel.lean
  license: Apache-2.0
  authors: The-Anh Vu-Le
  bib: vu_le2026_adr11
  declarations: Rhone.ADR11.port_external_quartets_steel_steel_mem_unroot <-
    ADR11.steel_mem_unroot, Rhone.ADR11.port_external_quartets_steel_steel_compl_mem_unroot <-
    ADR11.steel_compl_mem_unroot,
    Rhone.ADR11.port_external_quartets_steel_steel_nonempty_of_mem_unroot <-
    ADR11.steel_nonempty_of_mem_unroot,
    Rhone.ADR11.port_external_quartets_steel_steel_laminar_avoid <- ADR11.steel_laminar_avoid,
    Rhone.ADR11.mem_unroot_iff_quartets <- ADR11.mem_unroot_iff_quartets,
    Rhone.ADR11.port_external_quartets_steel_steel_exists_pair <- ADR11.steel_exists_pair,
    Rhone.ADR11.port_external_quartets_steel_steel_distinguishing_of_mem_clusters <-
    ADR11.steel_distinguishing_of_mem_clusters, Rhone.ADR11.exists_distinguishing_quartet <-
    ADR11.exists_distinguishing_quartet
  changes: namespace renamed to Rhone.ADR11; module imports relocated; seven Unicode helper names
    made ASCII; citing docstrings added; tactics restyled;
    private theorem helpers exposed with source-module prefixes
-/
module

public import Rhone.External.ADR11.Trees.Hierarchy

/-! # ADR11 source port -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

@[expose] public section

namespace Rhone.ADR11

open Finset

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Source: vu_le2026_adr11, “ADR11/External/Quartets/Steel.lean:46 ADR11.steel_mem_unroot”. -/
theorem port_external_quartets_steel_steel_mem_unroot {G : Finset (Finset X)} {A : Finset X} :
    A ∈ unroot G ↔ (A ∈ G ∧ A ≠ univ) ∨ (Aᶜ ∈ G ∧ Aᶜ ≠ univ) := by
  unfold unroot
  rw [mem_union, mem_erase, mem_image]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨B, hB, rfl⟩)
    · exact Or.inl ⟨h2, h1⟩
    · rw [mem_erase] at hB
      right
      rw [compl_compl]
      exact ⟨hB.2, hB.1⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr ⟨Aᶜ, mem_erase.2 ⟨h2, h1⟩, compl_compl A⟩

/-- Source: vu_le2026_adr11, “ADR11/External/Quartets/Steel.lean:62 ADR11.steel_compl_mem_unroot”.
-/
theorem port_external_quartets_steel_steel_compl_mem_unroot {G : Finset (Finset X)} {A : Finset X}
    (h : A ∈ unroot G) : Aᶜ ∈ unroot G := by
  rw [port_external_quartets_steel_steel_mem_unroot] at h ⊢
  rw [compl_compl]
  exact h.symm

/--
Source: vu_le2026_adr11, “ADR11/External/Quartets/Steel.lean:69 ADR11.steel_nonempty_of_mem_unroot”.
-/
theorem port_external_quartets_steel_steel_nonempty_of_mem_unroot (σ : SpeciesTree X) {A : Finset X}
    (h : A ∈ unroot σ.clusters) : A.Nonempty := by
  rcases port_external_quartets_steel_steel_mem_unroot.1 h with ⟨h1, _⟩ | ⟨_, h2⟩
  · exact σ.nonempty_of_mem A h1
  · rw [nonempty_iff_ne_empty]
    rintro rfl
    exact h2 compl_empty

/-- Source: vu_le2026_adr11, “ADR11/External/Quartets/Steel.lean:78 ADR11.steel_laminar_avoid”. -/
theorem port_external_quartets_steel_steel_laminar_avoid (σ : SpeciesTree X) {b₀ : X} {C D :
    Finset X}
    (hC : C ∈ unroot σ.clusters) (hD : D ∈ unroot σ.clusters) (hC₀ : b₀ ∉ C)
    (hD₀ : b₀ ∉ D) : C ⊆ D ∨ D ⊆ C ∨ Disjoint C D := by
  rcases port_external_quartets_steel_steel_mem_unroot.1 hC with ⟨hC1, -⟩ | ⟨hC1, -⟩ <;>
    rcases port_external_quartets_steel_steel_mem_unroot.1 hD with ⟨hD1, -⟩ | ⟨hD1, -⟩
  · exact σ.laminar C hC1 D hD1
  · rcases σ.laminar C hC1 Dᶜ hD1 with h | h | h
    · exact Or.inr (Or.inr (subset_compl_iff_disjoint_right.1 h))
    · exact absurd (h (mem_compl.2 hD₀)) hC₀
    · left
      intro x hx
      by_contra hxD
      exact disjoint_left.1 h hx (mem_compl.2 hxD)
  · rcases σ.laminar Cᶜ hC1 D hD1 with h | h | h
    · exact absurd (h (mem_compl.2 hC₀)) hD₀
    · exact Or.inr (Or.inr (subset_compl_iff_disjoint_right.1 h).symm)
    · right; left
      intro x hx
      by_contra hxC
      exact disjoint_left.1 h (mem_compl.2 hxC) hx
  · rcases σ.laminar Cᶜ hC1 Dᶜ hD1 with h | h | h
    · exact Or.inr (Or.inl (compl_subset_compl.1 h))
    · exact Or.inl (compl_subset_compl.1 h)
    · exact absurd (mem_compl.2 hD₀) (disjoint_left.1 h (mem_compl.2 hC₀))

/-- Source: vu_le2026_adr11, “ADR11/External/Quartets/Steel.lean:106 ADR11.mem_unroot_iff_quartets”.
-/
theorem mem_unroot_iff_quartets (σ : SpeciesTree X) {A : Finset X} (hA : 2 ≤ #A)
    (hA' : 2 ≤ #Aᶜ) :
    A ∈ unroot σ.clusters ↔
      ∀ a ∈ A, ∀ a' ∈ A, ∀ b ∈ Aᶜ, ∀ b' ∈ Aᶜ, a ≠ a' → b ≠ b' →
        ∃ C ∈ unroot σ.clusters, a ∈ C ∧ a' ∈ C ∧ b ∉ C ∧ b' ∉ C := by
  constructor
  · intro h a ha a' ha' b hb b' hb' _ _
    exact ⟨A, h, ha, ha', mem_compl.1 hb, mem_compl.1 hb'⟩
  intro hq
  obtain ⟨b₀, hb₀⟩ : Aᶜ.Nonempty := card_pos.1 (by omega)
  have hb₀A : b₀ ∉ A := mem_compl.1 hb₀
  obtain ⟨b₁, hb₁, hb₁₀⟩ := exists_mem_ne (show 1 < #Aᶜ by omega) b₀
  have hAne : A.Nonempty := card_pos.1 (by omega)
  set F := (unroot σ.clusters).filter fun C => b₀ ∉ C
  set H := insert univ (insert {b₀} F)
  have hsing : ∀ x : X, {x} ∈ H := by
    intro x
    by_cases hx : x = b₀
    · subst hx
      exact mem_insert_of_mem (mem_insert_self _ _)
    · by_cases hu : ({x} : Finset X) = univ
      · rw [hu]
        exact mem_insert_self _ _
      · refine mem_insert_of_mem (mem_insert_of_mem (mem_filter.2 ⟨?_, ?_⟩))
        · exact port_external_quartets_steel_steel_mem_unroot.2 (Or.inl ⟨σ.singleton_mem x, hu⟩)
        · rw [mem_singleton]
          exact Ne.symm hx
  have hne : ∀ C ∈ H, C.Nonempty := by
    intro C hC
    rcases mem_insert.1 hC with rfl | hC
    · exact ⟨b₀, mem_univ _⟩
    rcases mem_insert.1 hC with rfl | hC
    · exact singleton_nonempty _
    exact port_external_quartets_steel_steel_nonempty_of_mem_unroot σ (mem_filter.1 hC).1
  have hlam : ∀ C ∈ H, ∀ D ∈ H, C ⊆ D ∨ D ⊆ C ∨ Disjoint C D := by
    intro C hC D hD
    rcases mem_insert.1 hC with rfl | hC
    · exact Or.inr (Or.inl (subset_univ _))
    rcases mem_insert.1 hD with rfl | hD
    · exact Or.inl (subset_univ _)
    rcases mem_insert.1 hC with rfl | hC <;> rcases mem_insert.1 hD with rfl | hD
    · exact Or.inl (subset_refl _)
    · exact Or.inr (Or.inr (disjoint_singleton_left.2 (mem_filter.1 hD).2))
    · exact Or.inr (Or.inr (disjoint_singleton_right.2 (mem_filter.1 hC).2))
    · exact port_external_quartets_steel_steel_laminar_avoid σ (mem_filter.1 hC).1 (mem_filter.1
      hD).1 (mem_filter.1 hC).2
        (mem_filter.1 hD).2
  let τ : SpeciesTree X :=
    { clusters := H
      univ_mem := mem_insert_self _ _
      singleton_mem := hsing
      nonempty_of_mem := hne
      laminar := hlam
      length := fun _ => 1
      length_pos := fun _ _ _ => one_pos }
  have key : A ∈ H := by
    refine τ.mem_clusters_of_triples hAne ?_
    intro a ha a' ha' b hb
    by_cases haa : a = a'
    · subst haa
      refine ⟨{a}, hsing a, mem_singleton_self a, mem_singleton_self a, ?_⟩
      rw [mem_singleton]
      rintro rfl
      exact hb ha
    · by_cases hbb : b = b₀
      · subst hbb
        obtain ⟨C, hC, h1, h2, -, h4⟩ := hq a ha a' ha' b₁ hb₁ b hb₀ haa hb₁₀
        exact ⟨C, mem_insert_of_mem (mem_insert_of_mem (mem_filter.2 ⟨hC, h4⟩)), h1, h2, h4⟩
      · obtain ⟨C, hC, h1, h2, h3, h4⟩ := hq a ha a' ha' b (mem_compl.2 hb) b₀ hb₀ haa hbb
        exact ⟨C, mem_insert_of_mem (mem_insert_of_mem (mem_filter.2 ⟨hC, h4⟩)), h1, h2, h3⟩
  rcases mem_insert.1 key with h | h
  · exact absurd (h ▸ mem_univ b₀) hb₀A
  rcases mem_insert.1 h with h | h
  · exact absurd (h ▸ mem_singleton_self b₀) hb₀A
  exact (mem_filter.1 h).1

/-- Source: vu_le2026_adr11, “ADR11/External/Quartets/Steel.lean:184 ADR11.steel_exists_pair”. -/
theorem port_external_quartets_steel_steel_exists_pair (σ : SpeciesTree X) {N : Finset X} (hN : 2
    ≤ #N) :
    ∃ x ∈ N, ∃ y ∈ N, x ≠ y ∧ ∀ C ∈ σ.clusters, x ∈ C → y ∈ C → ¬ C ⊂ N := by
  obtain ⟨x, hx⟩ : N.Nonempty := card_pos.1 (by omega)
  have hxN : ({x} : Finset X) ⊂ N := by
    refine Finset.ssubset_iff_subset_ne.2 ⟨singleton_subset_iff.2 hx, ?_⟩
    rintro h
    rw [← h, card_singleton] at hN
    omega
  obtain ⟨M, hM, hMmax⟩ := exists_max_image (σ.clusters.filter fun C => x ∈ C ∧ C ⊂ N) card
    ⟨{x}, mem_filter.2 ⟨σ.singleton_mem x, mem_singleton_self x, hxN⟩⟩
  obtain ⟨hMc, hxM, hMN⟩ := mem_filter.1 hM
  obtain ⟨y, hyN, hyM⟩ := exists_of_ssubset hMN
  refine ⟨x, hx, y, hyN, ?_, ?_⟩
  · rintro rfl
    exact hyM hxM
  · intro C hC hxC hyC hCN
    have hle := hMmax C (mem_filter.2 ⟨hC, hxC, hCN⟩)
    rcases σ.laminar C hC M hMc with h | h | h
    · exact hyM (h hyC)
    · rw [eq_of_subset_of_card_le h hle] at hyM
      exact hyM hyC
    · exact disjoint_left.1 h hxC hxM

/-- Source: vu_le2026_adr11, “ADR11/External/Quartets/Steel.lean:208
ADR11.steel_distinguishing_of_mem_clusters”. -/
theorem port_external_quartets_steel_steel_distinguishing_of_mem_clusters (σ : SpeciesTree X) {A :
    Finset X}
    (hA : A ∈ σ.clusters) (hAu : A ≠ univ) (hA₁ : 2 ≤ #A) (hA₂ : 2 ≤ #Aᶜ) :
    ∃ a ∈ A, ∃ a' ∈ A, ∃ b ∈ Aᶜ, ∃ b' ∈ Aᶜ, a ≠ a' ∧ b ≠ b' ∧
      ∀ C ∈ unroot σ.clusters, a ∈ C → a' ∈ C → b ∉ C → b' ∉ C → C = A := by
  obtain ⟨z, hz⟩ : A.Nonempty := card_pos.1 (by omega)
  obtain ⟨a, ha, a', ha', haa, hpair⟩ := port_external_quartets_steel_steel_exists_pair σ hA₁
  have hup : ∀ C ∈ σ.clusters, a ∈ C → a' ∈ C → A ⊆ C := by
    intro C hC h1 h2
    rcases σ.laminar C hC A hA with h | h | h
    · have hCA : C = A := by
        by_contra hne
        exact hpair C hC h1 h2 (Finset.ssubset_iff_subset_ne.2 ⟨h, hne⟩)
      rw [hCA]
    · exact h
    · exact absurd ha (disjoint_left.1 h h1)
  obtain ⟨P, hP, hPmin⟩ := exists_min_image (σ.clusters.filter fun C => A ⊂ C) card
    ⟨univ, mem_filter.2 ⟨σ.univ_mem, ssubset_univ_iff.2 hAu⟩⟩
  obtain ⟨hPc, hAP⟩ := mem_filter.1 hP
  have hPle : ∀ C ∈ σ.clusters, A ⊂ C → P ⊆ C := by
    intro C hC hAC
    have hle := hPmin C (mem_filter.2 ⟨hC, hAC⟩)
    rcases σ.laminar C hC P hPc with h | h | h
    · rw [eq_of_subset_of_card_le h hle]
    · exact h
    · exact absurd (hAP.1 hz) (disjoint_left.1 h (hAC.1 hz))
  obtain ⟨b, hb, b', hb', hbb, hP1, hP2⟩ : ∃ b ∈ Aᶜ, ∃ b' ∈ Aᶜ, b ≠ b' ∧
      (∀ C ∈ σ.clusters, A ⊂ C → b ∈ C ∨ b' ∈ C) ∧
      (∀ D ∈ σ.clusters, b ∈ D → b' ∈ D → ¬ D ⊂ Aᶜ) := by
    by_cases hPu : P = univ
    · obtain ⟨b, hb, b', hb', hbb, h⟩ := port_external_quartets_steel_steel_exists_pair σ hA₂
      refine ⟨b, hb, b', hb', hbb, fun C hC hAC => Or.inl ?_, h⟩
      have := hPle C hC hAC
      rw [hPu] at this
      exact this (mem_univ b)
    · obtain ⟨b, hbP, hbA⟩ := exists_of_ssubset hAP
      obtain ⟨b', hb'⟩ : Pᶜ.Nonempty := by
        rw [nonempty_iff_ne_empty, Ne, compl_eq_empty_iff]
        exact hPu
      rw [mem_compl] at hb'
      refine ⟨b, mem_compl.2 hbA, b', mem_compl.2 (fun h => hb' (hAP.1 h)), ?_, ?_, ?_⟩
      · rintro rfl
        exact hb' hbP
      · intro C hC hAC
        exact Or.inl (hPle C hC hAC hbP)
      · intro D hD hbD hb'D hDA
        rcases σ.laminar D hD P hPc with h | h | h
        · exact hb' (h hb'D)
        · exact mem_compl.1 (hDA.1 (h (hAP.1 hz))) hz
        · exact disjoint_left.1 h hbD hbP
  refine ⟨a, ha, a', ha', b, hb, b', hb', haa, hbb, ?_⟩
  intro C hC haC ha'C hbC hb'C
  rcases port_external_quartets_steel_steel_mem_unroot.1 hC with ⟨hC1, -⟩ | ⟨hC1, -⟩
  · have hAC := hup C hC1 haC ha'C
    by_contra hne
    rcases hP1 C hC1 (Finset.ssubset_iff_subset_ne.2 ⟨hAC, Ne.symm hne⟩) with h | h
    · exact hbC h
    · exact hb'C h
  · have hbD : b ∈ Cᶜ := mem_compl.2 hbC
    have hb'D : b' ∈ Cᶜ := mem_compl.2 hb'C
    have hDA : Cᶜ ⊆ Aᶜ := by
      rcases σ.laminar Cᶜ hC1 A hA with h | h | h
      · exact absurd (h hbD) (mem_compl.1 hb)
      · exact absurd haC (mem_compl.1 (h ha))
      · exact subset_compl_iff_disjoint_right.2 h
    have hEq : Cᶜ = Aᶜ := by
      by_contra hne
      exact hP2 Cᶜ hC1 hbD hb'D (Finset.ssubset_iff_subset_ne.2 ⟨hDA, hne⟩)
    exact compl_injective hEq

/-- Source: vu_le2026_adr11, “ADR11/External/Quartets/Steel.lean:282
ADR11.exists_distinguishing_quartet”. -/
theorem exists_distinguishing_quartet (σ : SpeciesTree X) {A : Finset X}
    (hA : A ∈ unroot σ.clusters) (hA₁ : 2 ≤ #A) (hA₂ : 2 ≤ #Aᶜ) :
    ∃ a ∈ A, ∃ a' ∈ A, ∃ b ∈ Aᶜ, ∃ b' ∈ Aᶜ, a ≠ a' ∧ b ≠ b' ∧
      ∀ C ∈ unroot σ.clusters, a ∈ C → a' ∈ C → b ∉ C → b' ∉ C → C = A := by
  rcases port_external_quartets_steel_steel_mem_unroot.1 hA with ⟨hA1, hA2⟩ | ⟨hA1, hA2⟩
  · exact port_external_quartets_steel_steel_distinguishing_of_mem_clusters σ hA1 hA2 hA₁ hA₂
  · obtain ⟨a, ha, a', ha', b, hb, b', hb', haa, hbb, h⟩ :=
      port_external_quartets_steel_steel_distinguishing_of_mem_clusters σ hA1 hA2 hA₂ (by rwa
        [compl_compl])
    rw [compl_compl] at hb hb'
    refine ⟨b, hb, b', hb', a, ha, a', ha', hbb, haa, ?_⟩
    intro C hC hbC hb'C haC ha'C
    have := h Cᶜ (port_external_quartets_steel_steel_compl_mem_unroot hC) (mem_compl.2 haC)
      (mem_compl.2 ha'C)
      (fun h' => mem_compl.1 h' hbC) (fun h' => mem_compl.1 h' hb'C)
    exact compl_injective this

end Rhone.ADR11
