/-
Provenance:
  source: https://github.com/vltanh/lean4-adr11
  commit: 2db7f81359758bc49f52bc13c51f2640f8f2a7fd
  path: ADR11/Identifiability/Theorem9.lean
  license: Apache-2.0
  authors: The-Anh Vu-Le
  bib: vu_le2026_adr11
  declarations: Rhone.ADR11.rl_exists_five_not_rootOn_pendant <-
    ADR11.rl_exists_five_not_rootOn_pendant, Rhone.ADR11.rl_exists_five_not_rootOn <-
    ADR11.rl_exists_five_not_rootOn, Rhone.ADR11.rl_rootOn_iff <- ADR11.rl_rootOn_iff,
    Rhone.ADR11.theorem9 <- ADR11.theorem9, Rhone.ADR11.theorem9_four <- ADR11.theorem9_four
  changes: namespace renamed to Rhone.ADR11; module imports relocated; seven Unicode helper names
    made ASCII; citing docstrings added; tactics restyled
-/
module

public import Rhone.External.ADR11.Identifiability.Corollary6
public import Rhone.External.ADR11.Identifiability.Proposition3
public import Rhone.External.ADR11.Identifiability.Proposition8
public import Rhone.External.ADR11.Trees.RootLocation

/-! # ADR11 source port -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

@[expose] public section

namespace Rhone.ADR11

open Finset

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Source: vu_le2026_adr11, “ADR11/Identifiability/Theorem9.lean:45
ADR11.rl_exists_five_not_rootOn_pendant”. -/
theorem rl_exists_five_not_rootOn_pendant (hX : 5 ≤ Fintype.card X) (σ : SpeciesTree X)
    {A₁ : Finset X} (hA₁ : A₁ ∈ σ.clusters) (hA₁c : A₁ᶜ ∈ σ.clusters) {ℓ : X}
    (hne : ({ℓ} : Finset X) ≠ A₁) (hne' : ({ℓ} : Finset X) ≠ A₁ᶜ) :
    ∃ S : Finset X, ∃ hS : S.Nonempty, #S = 5 ∧ ({ℓ} ∩ S).Nonempty ∧ ({ℓ}ᶜ ∩ S).Nonempty ∧
      ¬ (({ℓ} : Finset X).subtype (· ∈ S) ∈ (σ.restrict S hS).clusters ∧
        (({ℓ} : Finset X).subtype (· ∈ S))ᶜ ∈ (σ.restrict S hS).clusters) := by
  obtain ⟨R, hR, hRc, hℓR, hRℓ⟩ : ∃ R ∈ σ.clusters, Rᶜ ∈ σ.clusters ∧ ℓ ∈ R ∧ R ≠ {ℓ} := by
    by_cases h : ℓ ∈ A₁
    · exact ⟨A₁, hA₁, hA₁c, h, Ne.symm hne⟩
    · exact ⟨A₁ᶜ, hA₁c, by rwa [compl_compl], mem_compl.2 h, Ne.symm hne'⟩
  obtain ⟨m, hmR, hmℓ⟩ : ∃ m ∈ R, m ≠ ℓ := by
    by_contra hcon
    exact hRℓ (eq_singleton_iff_unique_mem.2 ⟨hℓR, fun y hy =>
      Classical.byContradiction fun hyℓ => hcon ⟨y, hy, hyℓ⟩⟩)
  obtain ⟨r, hr⟩ := σ.nonempty_of_mem _ hRc
  obtain ⟨S, hTS, hS5⟩ := rl_exists_five hX (T := {ℓ, m, r}) (card_le_three.trans (by norm_num))
  have hℓS : ℓ ∈ S := hTS (by simp)
  have hmS : m ∈ S := hTS (by simp)
  have hrS : r ∈ S := hTS (by simp)
  have hS : S.Nonempty := ⟨ℓ, hℓS⟩
  refine ⟨S, hS, hS5, ⟨ℓ, mem_inter.2 ⟨mem_singleton_self ℓ, hℓS⟩⟩,
    ⟨m, mem_inter.2 ⟨mem_compl.2 (by simpa using hmℓ), hmS⟩⟩, fun ⟨h1, h2⟩ => ?_⟩
  obtain ⟨hR1, hR2⟩ := rl_restrict_compl_mem σ hR hRc ⟨ℓ, mem_inter.2 ⟨hℓR, hℓS⟩⟩
    ⟨r, mem_inter.2 ⟨hr, hrS⟩⟩ hS
  rcases rl_eq_or_eq_compl (σ.restrict S hS).isHierarchy hR1 hR2 h1 h2 with h | h
  · exact hmℓ (mem_singleton.1 ((rl_mem_iff_of_subtype_eq h hmS).2 hmR))
  · rw [← subtype_compl] at h
    exact mem_compl.1 ((rl_mem_iff_of_subtype_eq h hℓS).1 (mem_singleton_self ℓ)) hℓR

/--
Source: vu_le2026_adr11, “ADR11/Identifiability/Theorem9.lean:95 ADR11.rl_exists_five_not_rootOn”.
-/
theorem rl_exists_five_not_rootOn (hX : 5 ≤ Fintype.card X) (σ : SpeciesTree X)
    {A₁ A : Finset X} (hA₁ : A₁ ∈ σ.clusters) (hA₁c : A₁ᶜ ∈ σ.clusters)
    (hA : A ∈ unroot σ.clusters) (hne : A ≠ A₁) (hne' : A ≠ A₁ᶜ) :
    ∃ S : Finset X, ∃ hS : S.Nonempty, #S = 5 ∧ (A ∩ S).Nonempty ∧ (Aᶜ ∩ S).Nonempty ∧
      ¬ (A.subtype (· ∈ S) ∈ (σ.restrict S hS).clusters ∧
        (A.subtype (· ∈ S))ᶜ ∈ (σ.restrict S hS).clusters) := by
  obtain ⟨hAne, hAu⟩ := counts_nonempty_of_mem_unroot σ.isHierarchy hA
  have hAcne := rl_compl_nonempty hAu
  have hA₁u : A₁ ≠ univ := fun e => by
    have := σ.nonempty_of_mem _ hA₁c
    rw [e, compl_univ] at this
    exact not_nonempty_empty this
  by_cases hA1 : #A = 1
  · obtain ⟨ℓ, rfl⟩ := card_eq_one.1 hA1
    exact rl_exists_five_not_rootOn_pendant hX σ hA₁ hA₁c hne hne'
  by_cases hAc1 : #Aᶜ = 1
  · obtain ⟨ℓ, hℓ⟩ := card_eq_one.1 hAc1
    have h1 : ({ℓ} : Finset X) ≠ A₁ := by
      rw [← hℓ]
      intro e
      exact hne' (by rw [← e, compl_compl])
    have h2 : ({ℓ} : Finset X) ≠ A₁ᶜ := by
      rw [← hℓ]
      intro e
      exact hne (compl_injective e)
    obtain ⟨S, hS, hS5, hS1, hS2, hnot⟩ := rl_exists_five_not_rootOn_pendant hX σ hA₁ hA₁c h1 h2
    rw [← hℓ] at hS1 hS2 hnot
    rw [compl_compl] at hS2
    rw [subtype_compl, compl_compl] at hnot
    exact ⟨S, hS, hS5, hS2, hS1, fun ⟨h1, h2⟩ => hnot ⟨h2, h1⟩⟩
  have hA2 : 2 ≤ #A := by
    have := card_pos.2 hAne
    omega
  have hAc2 : 2 ≤ #Aᶜ := by
    have := card_pos.2 hAcne
    omega
  obtain ⟨a, ha, a', ha', b, hb, b', hb', haa, hbb, hQ⟩ :=
    exists_distinguishing_quartet σ hA hA2 hAc2
  rw [mem_compl] at hb hb'
  have hab : a ≠ b := by rintro rfl; exact hb ha
  have hab' : a ≠ b' := by rintro rfl; exact hb' ha
  have ha'b : a' ≠ b := by rintro rfl; exact hb ha'
  have ha'b' : a' ≠ b' := by rintro rfl; exact hb' ha'
  have hQ4 : #({a, a', b, b'} : Finset X) = 4 := by
    rw [card_insert_of_notMem (by simp [haa, hab, hab']),
      card_insert_of_notMem (by simp [ha'b, ha'b']), card_pair hbb]
  obtain ⟨x, hxQ, hS1, hS2⟩ := rl_exists_insert_meets hX hQ4 (σ.nonempty_of_mem _ hA₁)
    (σ.nonempty_of_mem _ hA₁c)
  set S : Finset X := insert x {a, a', b, b'} with hSdef
  have hS : S.Nonempty := insert_nonempty _ _
  have hS5 : #S = 5 := by rw [hSdef, card_insert_of_notMem hxQ, hQ4]
  have haS : a ∈ S := by simp [hSdef]
  have ha'S : a' ∈ S := by simp [hSdef]
  have hbS : b ∈ S := by simp [hSdef]
  have hb'S : b' ∈ S := by simp [hSdef]
  refine ⟨S, hS, hS5, ⟨a, mem_inter.2 ⟨ha, haS⟩⟩, ⟨b, mem_inter.2 ⟨mem_compl.2 hb, hbS⟩⟩,
    fun ⟨h1, h2⟩ => ?_⟩
  obtain ⟨hR1, hR2⟩ := rl_restrict_compl_mem σ hA₁ hA₁c hS1 hS2 hS
  have hsep : ∀ C ∈ unroot σ.clusters, C.subtype (· ∈ S) = A.subtype (· ∈ S) → C = A := by
    intro C hC hCA
    have hmem : ∀ y ∈ S, y ∈ C ↔ y ∈ A := fun y hy => rl_mem_iff_of_subtype_eq hCA hy
    exact hQ C hC ((hmem a haS).2 ha) ((hmem a' ha'S).2 ha') (fun h => hb ((hmem b hbS).1 h))
      (fun h => hb' ((hmem b' hb'S).1 h))
  rcases rl_eq_or_eq_compl (σ.restrict S hS).isHierarchy hR1 hR2 h1 h2 with h | h
  · exact hne (hsep A₁ (mem_unroot.2 (Or.inl ⟨hA₁, hA₁u⟩)) h.symm).symm
  · rw [← subtype_compl] at h
    exact hne' (hsep A₁ᶜ (compl_mem_unroot.2 (mem_unroot.2 (Or.inl ⟨hA₁, hA₁u⟩))) h.symm).symm

/-- Source: vu_le2026_adr11, “ADR11/Identifiability/Theorem9.lean:177 ADR11.rl_rootOn_iff”. -/
theorem rl_rootOn_iff (hX : 5 ≤ Fintype.card X) (σ : SpeciesTree X)
    (hσ : ∃ A₁ ∈ σ.clusters, A₁ᶜ ∈ σ.clusters) {A : Finset X} (hA : A ∈ unroot σ.clusters) :
    (A ∈ σ.clusters ∧ Aᶜ ∈ σ.clusters) ↔
      ∀ S : Finset X, ∀ hS : S.Nonempty, #S = 5 → (A ∩ S).Nonempty → (Aᶜ ∩ S).Nonempty →
        A.subtype (· ∈ S) ∈ (σ.restrict S hS).clusters ∧
          (A.subtype (· ∈ S))ᶜ ∈ (σ.restrict S hS).clusters := by
  constructor
  · rintro ⟨h1, h2⟩ S hS - hAS hAcS
    exact rl_restrict_compl_mem σ h1 h2 hAS hAcS hS
  · intro h
    by_contra hnot
    obtain ⟨A₁, hA₁, hA₁c⟩ := hσ
    have hne : A ≠ A₁ := fun e => hnot ⟨e ▸ hA₁, e ▸ hA₁c⟩
    have hne' : A ≠ A₁ᶜ := fun e => hnot ⟨e ▸ hA₁c, by rw [e, compl_compl]; exact hA₁⟩
    obtain ⟨S, hS, hS5, hAS, hAcS, hS'⟩ := rl_exists_five_not_rootOn hX σ hA₁ hA₁c hA hne hne'
    exact hS' (h S hS hS5 hAS hAcS)

/-- Source: vu_le2026_adr11, “ADR11/Identifiability/Theorem9.lean:201 ADR11.theorem9”. -/
theorem theorem9 (hX : 5 ≤ Fintype.card X) (σ σ' : SpeciesTree X) (hσ : σ.IsBinary)
    (hσ' : σ'.IsBinary) (h : σ.unrootedDist id = σ'.unrootedDist id) :
    σ.SameRootedMetricTree σ' := by
  have hU : σ.SameUnrootedMetricTree σ' := corollary6 σ σ' hσ hσ' h
  have h5 : ∀ S : Finset X, ∀ hS : S.Nonempty, #S = 5 →
      (σ.restrict S hS).SameRootedMetricTree (σ'.restrict S hS) := fun S hS hS5 =>
    proposition8 (by simpa using hS5) _ _ (SpeciesTree.restrict_isBinary hσ S hS)
      (SpeciesTree.restrict_isBinary hσ' S hS) (unrootedDist_restrict_eq h S hS)
  have h2 : 2 ≤ Fintype.card X := by omega
  obtain ⟨A, hA, hAc⟩ := rl_exists_compl_mem hσ h2
  have hAu : A ≠ univ := fun e => by
    have := σ.nonempty_of_mem _ hAc
    rw [e, compl_univ] at this
    exact not_nonempty_empty this
  have hAU : A ∈ unroot σ.clusters := mem_unroot.2 (Or.inl ⟨hA, hAu⟩)
  have hA' : A ∈ σ'.clusters ∧ Aᶜ ∈ σ'.clusters := by
    refine (rl_rootOn_iff hX σ' (rl_exists_compl_mem hσ' h2) (hU.1 ▸ hAU)).2
      fun S hS hS5 hAS hAcS => ?_
    rw [← (h5 S hS hS5).1]
    exact (rl_rootOn_iff hX σ ⟨A, hA, hAc⟩ hAU).1 ⟨hA, hAc⟩ S hS hS5 hAS hAcS
  have hcl : σ.clusters = σ'.clusters := by
    rw [← counts_reroot_unroot σ.isHierarchy hA hAu hAc,
      ← counts_reroot_unroot σ'.isHierarchy hA'.1 hAu hA'.2, hU.1]
  exact rl_sameRootedMetricTree_of_clusters_eq hX hcl hU h5

/-- Source: vu_le2026_adr11, “ADR11/Identifiability/Theorem9.lean:241 ADR11.theorem9_four”. -/
theorem theorem9_four (hX : Fintype.card X = 4) (σ σ' : SpeciesTree X) (hσ : σ.IsBinary)
    (hσ' : σ'.IsBinary) :
    σ.unrootedDist id = σ'.unrootedDist id ↔ σ.SameUnrootedMetricTree σ' :=
  ⟨(proposition3 hX).1 σ σ' hσ hσ', four_unrootedDist_eq_of_sameUnrootedMetricTree hX hσ hσ'⟩

end Rhone.ADR11
