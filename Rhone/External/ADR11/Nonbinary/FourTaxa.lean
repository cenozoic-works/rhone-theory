/-
Provenance:
  source: https://github.com/vltanh/lean4-adr11
  commit: 2db7f81359758bc49f52bc13c51f2640f8f2a7fd
  path: ADR11/Nonbinary/FourTaxa.lean
  license: Apache-2.0
  authors: The-Anh Vu-Le
  bib: vu_le2026_adr11
  declarations: Rhone.ADR11.port_nonbinary_fourtaxa_n4_isBinary_of_clusters <-
    ADR11.n4_isBinary_of_clusters, Rhone.ADR11.port_nonbinary_fourtaxa_n4_unrootedLength <-
    ADR11.n4_unrootedLength, Rhone.ADR11.port_nonbinary_fourtaxa_n4_dist_relabel <-
    ADR11.n4_dist_relabel, Rhone.ADR11.port_nonbinary_fourtaxa_n4_perm <- ADR11.n4_perm,
    Rhone.ADR11.port_nonbinary_fourtaxa_n4_U4_one <- ADR11.n4_U4_one,
    Rhone.ADR11.port_nonbinary_fourtaxa_n4_third <- ADR11.n4_third,
    Rhone.ADR11.port_nonbinary_fourtaxa_n4_U4_zero <- ADR11.n4_U4_zero,
    Rhone.ADR11.n4_unrootedDist_of_mem <- ADR11.n4_unrootedDist_of_mem,
    Rhone.ADR11.n4_unrootedDist_of_ne <- ADR11.n4_unrootedDist_of_ne,
    Rhone.ADR11.four_unrootedDist_of_star <- ADR11.four_unrootedDist_of_star,
    Rhone.ADR11.port_nonbinary_fourtaxa_n4_mem_unroot_iff <- ADR11.n4_mem_unroot_iff,
    Rhone.ADR11.port_nonbinary_fourtaxa_n4_mem_unroot_of_unrootedDist_eq <-
    ADR11.n4_mem_unroot_of_unrootedDist_eq, Rhone.ADR11.unrootedDist_eq_iff_four <-
    ADR11.unrootedDist_eq_iff_four
  changes: namespace renamed to Rhone.ADR11; module imports relocated; seven Unicode helper names
    made ASCII; citing docstrings added; tactics restyled;
    private helpers exposed with source-module prefixes
-/
module

public import Rhone.External.ADR11.Identifiability.FourTaxaAnalysis
public import Rhone.External.ADR11.Nonbinary

/-! # ADR11 source port -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

@[expose] public section

namespace Rhone.ADR11

open Finset Real

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/FourTaxa.lean:39 ADR11.n4_isBinary_of_clusters”. -/
theorem port_nonbinary_fourtaxa_n4_isBinary_of_clusters {τ : SpeciesTree (Fin 4)} {H : Finset
    (Finset (Fin 4))}
    (hc : τ.clusters = H)
    (hH : ∀ A ∈ H, 2 ≤ #A → ∃ B ∈ H, ∃ C ∈ H, Disjoint B C ∧ B ∪ C = A) : τ.IsBinary := by
  intro A hA h2
  rw [hc] at hA ⊢
  exact hH A hA h2

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/FourTaxa.lean:47 ADR11.n4_unrootedLength”. -/
theorem port_nonbinary_fourtaxa_n4_unrootedLength (τ : SpeciesTree (Fin 4)) {C : Finset (Fin 4)}
    (hS : τ.clusters.filter (fun D => D ≠ univ ∧ (D = {0, 1} ∨ D = ({0, 1} : Finset (Fin 4))ᶜ)) =
      {C}) :
    τ.unrootedLength {0, 1} = τ.length C := by
  unfold SpeciesTree.unrootedLength
  rw [hS, sum_singleton]

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/FourTaxa.lean:56 ADR11.n4_dist_relabel”. -/
theorem port_nonbinary_fourtaxa_n4_dist_relabel (τ : SpeciesTree (Fin 4)) (g : Fin 4 ≃ Fin 4)
    {T T' : Finset (Finset (Fin 4))} (h : relabelFamily g T = T') :
    τ.unrootedDist id T = (τ.relabel g).unrootedDist id T' := by
  rw [← h, SpeciesTree.unrootedDist_relabel]

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/FourTaxa.lean:62 ADR11.n4_perm”. -/
def port_nonbinary_fourtaxa_n4_perm : Fin 4 ≃ Fin 4 := (Equiv.swap 0 2).trans (Equiv.swap 1 3)

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/FourTaxa.lean:68 ADR11.n4_U4_one”. -/
theorem port_nonbinary_fourtaxa_n4_U4_one (τ : SpeciesTree (Fin 4)) (hτ : ¬ τ.IsBinary)
    (h : unroot τ.clusters = U4 1) :
    τ.unrootedDist id (treeOfClusters {{0, 1}}) = 1 - 2 / 3 * exp (-τ.unrootedLength {0, 1}) ∧
    τ.unrootedDist id (treeOfClusters {{0, 2}}) = 1 / 3 * exp (-τ.unrootedLength {0, 1}) ∧
    τ.unrootedDist id (treeOfClusters {{0, 3}}) = 1 / 3 * exp (-τ.unrootedLength {0, 1}) := by
  have hm := mem_rootings4 τ 1 (by decide) h
  simp only [rootings4, mem_insert, mem_singleton] at hm
  rcases hm with hc | hc | hc | hc | hc | hc | hc
  · exact absurd (port_nonbinary_fourtaxa_n4_isBinary_of_clusters hc (by decide)) hτ
  · exact absurd (port_nonbinary_fourtaxa_n4_isBinary_of_clusters hc (by decide)) hτ
  · exact absurd (port_nonbinary_fourtaxa_n4_isBinary_of_clusters hc (by decide)) hτ
  · exact absurd (port_nonbinary_fourtaxa_n4_isBinary_of_clusters hc (by decide)) hτ
  · exact absurd (port_nonbinary_fourtaxa_n4_isBinary_of_clusters hc (by decide)) hτ
  · obtain ⟨h1, h2, h3⟩ := lim_fourTaxa_quartets τ (by rw [hc]; decide)
    have h01 : ({0, 1} : Finset (Fin 4)) ∈ τ.clusters := by rw [hc]; decide
    rw [ite_eq_left h01] at h1 h2 h3
    rw [port_nonbinary_fourtaxa_n4_unrootedLength τ (C := {0, 1}) (by rw [hc]; decide)]
    exact ⟨h1, h2, h3⟩
  · have hc' : (τ.relabel port_nonbinary_fourtaxa_n4_perm).clusters = hierarchyOf {{0, 1}} := by
      rw [SpeciesTree.relabel_clusters, hc]
      decide
    obtain ⟨h1, h2, h3⟩ := lim_fourTaxa_quartets (τ.relabel port_nonbinary_fourtaxa_n4_perm) (by
      rw [hc']
      decide)
    have h01 : ({0, 1} : Finset (Fin 4)) ∈ (τ.relabel port_nonbinary_fourtaxa_n4_perm).clusters :=
      by rw [hc']; decide
    have hl : (τ.relabel port_nonbinary_fourtaxa_n4_perm).length {0, 1} = τ.length {2, 3} := by
      rw [SpeciesTree.relabel_length,
        show ({0, 1} : Finset (Fin 4)).map port_nonbinary_fourtaxa_n4_perm.symm.toEmbedding = {2,
          3} by decide]
    rw [ite_eq_left h01, hl] at h1 h2 h3
    rw [port_nonbinary_fourtaxa_n4_unrootedLength τ (C := {2, 3}) (by rw [hc]; decide),
      port_nonbinary_fourtaxa_n4_dist_relabel τ port_nonbinary_fourtaxa_n4_perm (T' :=
        treeOfClusters {{0, 1}})
        (by decide : relabelFamily port_nonbinary_fourtaxa_n4_perm (treeOfClusters {{0, 1}}) =
          treeOfClusters {{0, 1}}),
      port_nonbinary_fourtaxa_n4_dist_relabel τ port_nonbinary_fourtaxa_n4_perm (T' :=
        treeOfClusters {{0, 2}})
        (by decide : relabelFamily port_nonbinary_fourtaxa_n4_perm (treeOfClusters {{0, 2}}) =
          treeOfClusters {{0, 2}}),
      port_nonbinary_fourtaxa_n4_dist_relabel τ port_nonbinary_fourtaxa_n4_perm (T' :=
        treeOfClusters {{0, 3}})
        (by decide : relabelFamily port_nonbinary_fourtaxa_n4_perm (treeOfClusters {{0, 3}}) =
          treeOfClusters {{0, 3}})]
    exact ⟨h1, h2, h3⟩

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/FourTaxa.lean:110 ADR11.n4_third”. -/
theorem port_nonbinary_fourtaxa_n4_third (τ : SpeciesTree (Fin 4)) (hsub : τ.clusters ⊆
    caterpillar4)
    (h01 : ({0, 1} : Finset (Fin 4)) ∉ τ.clusters) :
    τ.unrootedDist id (treeOfClusters {{0, 1}}) = 1 / 3 ∧
    τ.unrootedDist id (treeOfClusters {{0, 2}}) = 1 / 3 ∧
    τ.unrootedDist id (treeOfClusters {{0, 3}}) = 1 / 3 := by
  obtain ⟨h1, h2, h3⟩ := lim_fourTaxa_quartets τ hsub
  rw [ite_eq_right h01, neg_zero, exp_zero] at h1 h2 h3
  refine ⟨?_, ?_, ?_⟩
  · rw [h1]
    norm_num
  · rw [h2, mul_one]
  · rw [h3, mul_one]

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/FourTaxa.lean:125 ADR11.n4_U4_zero”. -/
theorem port_nonbinary_fourtaxa_n4_U4_zero (τ : SpeciesTree (Fin 4)) (h : unroot τ.clusters = U4
    0) :
    τ.unrootedDist id (treeOfClusters {{0, 1}}) = 1 / 3 ∧
    τ.unrootedDist id (treeOfClusters {{0, 2}}) = 1 / 3 ∧
    τ.unrootedDist id (treeOfClusters {{0, 3}}) = 1 / 3 := by
  have hm := mem_rootings4 τ 0 (by decide) h
  simp only [rootings4, mem_insert, mem_singleton] at hm
  rcases hm with hc | hc | hc | hc | hc
  · exact port_nonbinary_fourtaxa_n4_third τ (by rw [hc]; decide) (by rw [hc]; decide)
  · exact port_nonbinary_fourtaxa_n4_third τ (by rw [hc]; decide) (by rw [hc]; decide)
  · obtain ⟨h1, h2, h3⟩ := port_nonbinary_fourtaxa_n4_third (τ.relabel (Equiv.swap 2 3))
      (by rw [SpeciesTree.relabel_clusters, hc]; decide)
      (by rw [SpeciesTree.relabel_clusters, hc]; decide)
    rw [port_nonbinary_fourtaxa_n4_dist_relabel τ (Equiv.swap 2 3) (T' := treeOfClusters {{0, 1}})
        (by decide : relabelFamily (Equiv.swap (2 : Fin 4) 3) (treeOfClusters {{0, 1}}) =
          treeOfClusters {{0, 1}}),
      port_nonbinary_fourtaxa_n4_dist_relabel τ (Equiv.swap 2 3) (T' := treeOfClusters {{0, 3}})
        (by decide : relabelFamily (Equiv.swap (2 : Fin 4) 3) (treeOfClusters {{0, 2}}) =
          treeOfClusters {{0, 3}}),
      port_nonbinary_fourtaxa_n4_dist_relabel τ (Equiv.swap 2 3) (T' := treeOfClusters {{0, 2}})
        (by decide : relabelFamily (Equiv.swap (2 : Fin 4) 3) (treeOfClusters {{0, 3}}) =
          treeOfClusters {{0, 2}})]
    exact ⟨h1, h3, h2⟩
  · obtain ⟨h1, h2, h3⟩ := port_nonbinary_fourtaxa_n4_third (τ.relabel (Equiv.swap 1 3))
      (by rw [SpeciesTree.relabel_clusters, hc]; decide)
      (by rw [SpeciesTree.relabel_clusters, hc]; decide)
    rw [port_nonbinary_fourtaxa_n4_dist_relabel τ (Equiv.swap 1 3) (T' := treeOfClusters {{0, 3}})
        (by decide : relabelFamily (Equiv.swap (1 : Fin 4) 3) (treeOfClusters {{0, 1}}) =
          treeOfClusters {{0, 3}}),
      port_nonbinary_fourtaxa_n4_dist_relabel τ (Equiv.swap 1 3) (T' := treeOfClusters {{0, 2}})
        (by decide : relabelFamily (Equiv.swap (1 : Fin 4) 3) (treeOfClusters {{0, 2}}) =
          treeOfClusters {{0, 2}}),
      port_nonbinary_fourtaxa_n4_dist_relabel τ (Equiv.swap 1 3) (T' := treeOfClusters {{0, 1}})
        (by decide : relabelFamily (Equiv.swap (1 : Fin 4) 3) (treeOfClusters {{0, 3}}) =
          treeOfClusters {{0, 1}})]
    exact ⟨h3, h2, h1⟩
  · obtain ⟨h1, h2, h3⟩ := port_nonbinary_fourtaxa_n4_third (τ.relabel (Equiv.swap 0 3))
      (by rw [SpeciesTree.relabel_clusters, hc]; decide)
      (by rw [SpeciesTree.relabel_clusters, hc]; decide)
    rw [port_nonbinary_fourtaxa_n4_dist_relabel τ (Equiv.swap 0 3) (T' := treeOfClusters {{0, 2}})
        (by decide : relabelFamily (Equiv.swap (0 : Fin 4) 3) (treeOfClusters {{0, 1}}) =
          treeOfClusters {{0, 2}}),
      port_nonbinary_fourtaxa_n4_dist_relabel τ (Equiv.swap 0 3) (T' := treeOfClusters {{0, 1}})
        (by decide : relabelFamily (Equiv.swap (0 : Fin 4) 3) (treeOfClusters {{0, 2}}) =
          treeOfClusters {{0, 1}}),
      port_nonbinary_fourtaxa_n4_dist_relabel τ (Equiv.swap 0 3) (T' := treeOfClusters {{0, 3}})
        (by decide : relabelFamily (Equiv.swap (0 : Fin 4) 3) (treeOfClusters {{0, 3}}) =
          treeOfClusters {{0, 3}})]
    exact ⟨h2, h1, h3⟩

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/FourTaxa.lean:184 ADR11.n4_unrootedDist_of_mem”. -/
theorem n4_unrootedDist_of_mem (hX : Fintype.card X = 4) (σ : SpeciesTree X) {A : Finset X}
    (hA : A ∈ unroot σ.clusters) (hA2 : #A = 2) :
    σ.unrootedDist id (treeOfClusters {A}) = 1 - 2 / 3 * exp (-σ.unrootedLength A) := by
  by_cases hσ : σ.IsBinary
  · exact four_unrootedDist_of_mem hX σ hσ hA hA2
  · exact four_unrootedDist_of_mem_of_U4 hX σ hA hA2 fun e he =>
      (port_nonbinary_fourtaxa_n4_U4_one _ (fun hb => hσ ((SpeciesTree.isBinary_relabel_iff σ
        e.symm).1 hb)) he).1

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/FourTaxa.lean:196 ADR11.n4_unrootedDist_of_ne”. -/
theorem n4_unrootedDist_of_ne (hX : Fintype.card X = 4) (σ : SpeciesTree X) {A B : Finset X}
    (hA : A ∈ unroot σ.clusters) (hA2 : #A = 2) (hB2 : #B = 2) (hBA : B ≠ A) (hBA' : B ≠ Aᶜ) :
    σ.unrootedDist id (treeOfClusters {B}) = 1 / 3 * exp (-σ.unrootedLength A) := by
  by_cases hσ : σ.IsBinary
  · exact four_unrootedDist_of_ne_of_isBinary hX σ hσ hA hA2 hB2 hBA hBA'
  · exact four_unrootedDist_of_ne_of_U4 hX σ hA hA2 hB2 hBA hBA' fun e he =>
      (port_nonbinary_fourtaxa_n4_U4_one _ (fun hb => hσ ((SpeciesTree.isBinary_relabel_iff σ
        e.symm).1 hb)) he).2

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/FourTaxa.lean:208 ADR11.four_unrootedDist_of_star”. -/
theorem four_unrootedDist_of_star (hX : Fintype.card X = 4) (σ : SpeciesTree X)
    (hσ : ∀ A ∈ unroot σ.clusters, #A ≠ 2) {B : Finset X} (hB2 : #B = 2) :
    σ.unrootedDist id (treeOfClusters {B}) = 1 / 3 :=
  four_unrootedDist_of_star_of_U4 hX σ hσ hB2 fun _ he => port_nonbinary_fourtaxa_n4_U4_zero _ he

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/FourTaxa.lean:217 ADR11.n4_mem_unroot_iff”. -/
theorem port_nonbinary_fourtaxa_n4_mem_unroot_iff (hX : Fintype.card X = 4) (σ : SpeciesTree X) {A
    : Finset X}
    (hA : #A ≠ 2) : A ∈ unroot σ.clusters ↔ #A = 1 ∨ #A = 3 := by
  have hAc : #Aᶜ = 4 - #A := by rw [card_compl, hX]
  have hle : #A ≤ 4 := hX ▸ card_le_univ A
  have hne : ∀ C : Finset X, C ≠ univ → #C ≠ 4 := fun C hC h4 =>
    hC ((card_eq_iff_eq_univ C).1 (h4.trans hX.symm))
  have hne' : ∀ C : Finset X, #C ≠ 4 → C ≠ univ := fun C h hu =>
    h (by rw [hu, card_univ, hX])
  rw [mem_unroot]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have := (σ.nonempty_of_mem A h1).card_pos
      have := hne A h2
      omega
    · have := (σ.nonempty_of_mem _ h1).card_pos
      have := hne _ h2
      omega
  · rintro (h | h)
    · obtain ⟨x, rfl⟩ := card_eq_one.1 h
      exact Or.inl ⟨σ.singleton_mem x, hne' _ (by
        rw [card_singleton]
        omega)⟩
    · obtain ⟨x, hx⟩ := card_eq_one.1 (show #Aᶜ = 1 by omega)
      exact Or.inr ⟨hx ▸ σ.singleton_mem x, hne' _ (by omega)⟩

/--
Source: vu_le2026_adr11, “ADR11/Nonbinary/FourTaxa.lean:242 ADR11.n4_mem_unroot_of_unrootedDist_eq”.
-/
theorem port_nonbinary_fourtaxa_n4_mem_unroot_of_unrootedDist_eq (hX : Fintype.card X = 4)
    {σ σ' : SpeciesTree X} (h : σ.unrootedDist id = σ'.unrootedDist id) {A : Finset X}
    (hA : A ∈ unroot σ.clusters) (hA2 : #A = 2) :
    A ∈ unroot σ'.clusters ∧ σ.unrootedLength A = σ'.unrootedLength A := by
  have h1 := n4_unrootedDist_of_mem hX σ hA hA2
  have hlt : exp (-σ.unrootedLength A) < 1 :=
    exp_lt_one_iff.2 (neg_lt_zero.2 (four_unrootedLength_pos σ hA))
  rw [h] at h1
  by_cases hA' : A ∈ unroot σ'.clusters
  · refine ⟨hA', ?_⟩
    rw [n4_unrootedDist_of_mem hX σ' hA' hA2] at h1
    have : exp (-σ'.unrootedLength A) = exp (-σ.unrootedLength A) := by linarith
    rw [exp_eq_exp, neg_inj] at this
    exact this.symm
  · exfalso
    by_cases hex : ∃ A' ∈ unroot σ'.clusters, #A' = 2
    · obtain ⟨A', hA'm, hA'2⟩ := hex
      have hne1 : A ≠ A' := fun e => hA' (e ▸ hA'm)
      have hne2 : A ≠ A'ᶜ := fun e => hA' (e ▸ compl_mem_unroot.2 hA'm)
      rw [n4_unrootedDist_of_ne hX σ' hA'm hA'2 hA2 hne1 hne2] at h1
      have : exp (-σ'.unrootedLength A') < 1 :=
        exp_lt_one_iff.2 (neg_lt_zero.2 (four_unrootedLength_pos σ' hA'm))
      linarith
    · push Not at hex
      rw [four_unrootedDist_of_star hX σ' hex hA2] at h1
      linarith

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/FourTaxa.lean:275 ADR11.unrootedDist_eq_iff_four”. -/
theorem unrootedDist_eq_iff_four (hX : Fintype.card X = 4) (σ σ' : SpeciesTree X) :
    σ.unrootedDist id = σ'.unrootedDist id ↔ σ.SameUnrootedMetricTree σ' := by
  have hcard : ∀ A : Finset X, #Aᶜ = 4 - #A := fun A => by rw [card_compl, hX]
  have hle : ∀ A : Finset X, #A ≤ 4 := fun A => hX ▸ card_le_univ A
  constructor
  · intro h
    refine ⟨?_, fun A hA h2 h2' => (port_nonbinary_fourtaxa_n4_mem_unroot_of_unrootedDist_eq hX h hA
      (by have := hcard A; have := hle A; omega)).2⟩
    ext A
    by_cases hA2 : #A = 2
    · exact ⟨fun hA => (port_nonbinary_fourtaxa_n4_mem_unroot_of_unrootedDist_eq hX h hA hA2).1,
        fun hA => (port_nonbinary_fourtaxa_n4_mem_unroot_of_unrootedDist_eq hX h.symm hA hA2).1⟩
    · rw [port_nonbinary_fourtaxa_n4_mem_unroot_iff hX σ hA2,
      port_nonbinary_fourtaxa_n4_mem_unroot_iff hX σ' hA2]
  · rintro ⟨hU, hL⟩
    have hlen : ∀ A ∈ unroot σ.clusters, #A = 2 → σ.unrootedLength A = σ'.unrootedLength A :=
      fun A hA hA2 => hL A hA (by omega) (by
        rw [hcard]
        omega)
    refine four_unrootedDist_ext hX fun B hB2 => ?_
    by_cases hB : B ∈ unroot σ.clusters
    · rw [n4_unrootedDist_of_mem hX σ hB hB2, n4_unrootedDist_of_mem hX σ' (hU ▸ hB) hB2,
        hlen B hB hB2]
    · by_cases hex : ∃ A ∈ unroot σ.clusters, #A = 2
      · obtain ⟨A, hA, hA2⟩ := hex
        have hne1 : B ≠ A := fun e => hB (e ▸ hA)
        have hne2 : B ≠ Aᶜ := fun e => hB (e ▸ compl_mem_unroot.2 hA)
        rw [n4_unrootedDist_of_ne hX σ hA hA2 hB2 hne1 hne2,
          n4_unrootedDist_of_ne hX σ' (hU ▸ hA) hA2 hB2 hne1 hne2, hlen A hA hA2]
      · push Not at hex
        rw [four_unrootedDist_of_star hX σ hex hB2,
          four_unrootedDist_of_star hX σ' (hU ▸ hex) hB2]

end Rhone.ADR11
