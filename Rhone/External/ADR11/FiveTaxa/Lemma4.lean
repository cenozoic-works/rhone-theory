/-
Provenance:
  source: https://github.com/vltanh/lean4-adr11
  commit: 2db7f81359758bc49f52bc13c51f2640f8f2a7fd
  path: ADR11/FiveTaxa/Lemma4.lean
  license: Apache-2.0
  authors: The-Anh Vu-Le
  bib: vu_le2026_adr11
  declarations: Rhone.ADR11.f1_relabelFamily_singletonForest <-
    ADR11.f1_relabelFamily_singletonForest, Rhone.ADR11.f1_unrootedOutcome_relabelFamily <-
    ADR11.f1_unrootedOutcome_relabelFamily, Rhone.ADR11.f1_perm5 <- ADR11.f1_perm5,
    Rhone.ADR11.f1_relabelFamily_perm_T5 <- ADR11.f1_relabelFamily_perm_T5,
    Rhone.ADR11.port_fivetaxa_lemma4_f1_T5_injective <- ADR11.f1_T5_injective,
    Rhone.ADR11.port_fivetaxa_lemma4_f1_unroot_mem_T5 <- ADR11.f1_unroot_mem_T5,
    Rhone.ADR11.f1_sum_unrootedOutcome_T5 <- ADR11.f1_sum_unrootedOutcome_T5, Rhone.ADR11.lemma4
    <- ADR11.lemma4, Rhone.ADR11.unrootedOutcome_singletonForest_five <-
    ADR11.unrootedOutcome_singletonForest_five,
    Rhone.ADR11.absorb_unrootedOutcome_of_card_roots_eq_six <-
    ADR11.absorb_unrootedOutcome_of_card_roots_eq_six, Rhone.ADR11.port_fivetaxa_lemma4_f1_counts6
    <- ADR11.f1_counts6, Rhone.ADR11.port_fivetaxa_lemma4_f1_merges_six <- ADR11.f1_merges_six,
    Rhone.ADR11.port_fivetaxa_lemma4_f1_counts6_01 <- ADR11.f1_counts6_01,
    Rhone.ADR11.port_fivetaxa_lemma4_f1_counts6_02 <- ADR11.f1_counts6_02,
    Rhone.ADR11.port_fivetaxa_lemma4_f1_counts6_03 <- ADR11.f1_counts6_03,
    Rhone.ADR11.port_fivetaxa_lemma4_f1_counts6_04 <- ADR11.f1_counts6_04,
    Rhone.ADR11.port_fivetaxa_lemma4_f1_counts6_05 <- ADR11.f1_counts6_05,
    Rhone.ADR11.port_fivetaxa_lemma4_f1_counts6_12 <- ADR11.f1_counts6_12,
    Rhone.ADR11.port_fivetaxa_lemma4_f1_counts6_13 <- ADR11.f1_counts6_13,
    Rhone.ADR11.port_fivetaxa_lemma4_f1_counts6_14 <- ADR11.f1_counts6_14,
    Rhone.ADR11.port_fivetaxa_lemma4_f1_counts6_15 <- ADR11.f1_counts6_15,
    Rhone.ADR11.port_fivetaxa_lemma4_f1_counts6_23 <- ADR11.f1_counts6_23,
    Rhone.ADR11.port_fivetaxa_lemma4_f1_counts6_24 <- ADR11.f1_counts6_24,
    Rhone.ADR11.port_fivetaxa_lemma4_f1_counts6_25 <- ADR11.f1_counts6_25,
    Rhone.ADR11.port_fivetaxa_lemma4_f1_counts6_34 <- ADR11.f1_counts6_34,
    Rhone.ADR11.port_fivetaxa_lemma4_f1_counts6_35 <- ADR11.f1_counts6_35,
    Rhone.ADR11.port_fivetaxa_lemma4_f1_counts6_45 <- ADR11.f1_counts6_45,
    Rhone.ADR11.port_fivetaxa_lemma4_absorb_count_six <- ADR11.absorb_count_six,
    Rhone.ADR11.lemma4_six <- ADR11.lemma4_six
  changes: namespace renamed to Rhone.ADR11; module imports relocated; seven Unicode helper names
    made ASCII; citing docstrings added; tactics restyled;
    private helpers exposed with source-module prefixes
-/
module

public import Rhone.External.ADR11.SmallTrees
public import Rhone.External.ADR11.Coalescent.Outcome
public import Rhone.External.ADR11.MSC.Relabel

/-! # ADR11 source port -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

@[expose] public section

namespace Rhone.ADR11

open Finset

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Lemma4.lean:59 ADR11.f1_relabelFamily_singletonForest”.
-/
theorem f1_relabelFamily_singletonForest {n : ℕ} (π : Equiv.Perm (Fin n)) :
    relabelFamily π (singletonForest n) = singletonForest n := by
  unfold relabelFamily singletonForest
  rw [image_image]
  ext A
  simp only [mem_image, mem_univ, true_and, Function.comp_apply, Finset.map_singleton,
    Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨l, rfl⟩
    exact ⟨π l, rfl⟩
  · rintro ⟨l, rfl⟩
    exact ⟨π.symm l, by rw [Equiv.apply_symm_apply]⟩

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Lemma4.lean:76 ADR11.f1_unrootedOutcome_relabelFamily”.
-/
theorem f1_unrootedOutcome_relabelFamily {n : ℕ} (π : Equiv.Perm (Fin n))
    (T : Finset (Finset (Fin n))) :
    unrootedOutcome (singletonForest n) (relabelFamily π T) =
      unrootedOutcome (singletonForest n) T := by
  unfold unrootedOutcome
  rw [← Equiv.sum_comp (relabelFamilyEquiv π)]
  refine sum_congr rfl fun G _ => ?_
  have hK := kingmanAbsorption_relabelFamily π (singletonForest n) G
  rw [f1_relabelFamily_singletonForest] at hK
  rw [relabelFamilyEquiv_apply, unroot_relabelFamily]
  exact if_congr (relabelFamily_injective π).eq_iff hK rfl

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Lemma4.lean:91 ADR11.f1_perm5”. -/
noncomputable def f1_perm5 (f : Fin 5 → Fin 5) (hf : Function.Bijective f) :
    Equiv.Perm (Fin 5) :=
  Equiv.ofBijective f hf

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Lemma4.lean:99 ADR11.f1_relabelFamily_perm_T5”. -/
theorem f1_relabelFamily_perm_T5 :
    ∀ i ∈ Icc 1 15, ∃ π : Equiv.Perm (Fin 5), relabelFamily π (T5 1) = T5 i := by
  intro i hi
  rw [mem_Icc] at hi
  obtain ⟨h1, h15⟩ := hi
  interval_cases i
  · exact ⟨f1_perm5 ![0, 1, 2, 3, 4] (by decide), by decide⟩
  · exact ⟨f1_perm5 ![0, 1, 3, 2, 4] (by decide), by decide⟩
  · exact ⟨f1_perm5 ![0, 1, 4, 2, 3] (by decide), by decide⟩
  · exact ⟨f1_perm5 ![0, 2, 1, 3, 4] (by decide), by decide⟩
  · exact ⟨f1_perm5 ![0, 2, 3, 1, 4] (by decide), by decide⟩
  · exact ⟨f1_perm5 ![0, 2, 4, 1, 3] (by decide), by decide⟩
  · exact ⟨f1_perm5 ![0, 3, 1, 2, 4] (by decide), by decide⟩
  · exact ⟨f1_perm5 ![0, 3, 2, 1, 4] (by decide), by decide⟩
  · exact ⟨f1_perm5 ![0, 3, 4, 1, 2] (by decide), by decide⟩
  · exact ⟨f1_perm5 ![0, 4, 1, 2, 3] (by decide), by decide⟩
  · exact ⟨f1_perm5 ![0, 4, 2, 1, 3] (by decide), by decide⟩
  · exact ⟨f1_perm5 ![0, 4, 3, 1, 2] (by decide), by decide⟩
  · exact ⟨f1_perm5 ![1, 2, 0, 3, 4] (by decide), by decide⟩
  · exact ⟨f1_perm5 ![1, 3, 0, 2, 4] (by decide), by decide⟩
  · exact ⟨f1_perm5 ![1, 4, 0, 2, 3] (by decide), by decide⟩

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Lemma4.lean:124 ADR11.f1_T5_injective”. -/
theorem port_fivetaxa_lemma4_f1_T5_injective : ∀ i ∈ Icc 1 15, ∀ j ∈ Icc 1 15, T5 i = T5 j → i = j
    := by
  decide

attribute [-instance] Fintype.decidableForallFintype Fintype.decidableExistsFintype in
set_option synthInstance.maxSize 1000 in
/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Lemma4.lean:132 ADR11.f1_unroot_mem_T5”. -/
theorem port_fivetaxa_lemma4_f1_unroot_mem_T5 : ∀ F' ∈ merges (singletonForest 5), ∀ F'' ∈ merges
    F',
    ∃ i ∈ Icc 1 15, unroot F'' = T5 i := by
  decide +kernel

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Lemma4.lean:138 ADR11.f1_sum_unrootedOutcome_T5”. -/
theorem f1_sum_unrootedOutcome_T5 :
    ∑ i ∈ Icc 1 15, unrootedOutcome (singletonForest 5) (T5 i) = 1 := by
  have hF := absorb_isForest_singletonForest 5
  have himage : ∑ T ∈ (Icc 1 15).image T5, unrootedOutcome (singletonForest 5) T =
      ∑ i ∈ Icc 1 15, unrootedOutcome (singletonForest 5) (T5 i) :=
    sum_image fun i hi j hj h => port_fivetaxa_lemma4_f1_T5_injective i hi j hj h
  rw [← himage, ← unrootedOutcome_sum hF]
  refine sum_subset (subset_univ ((Icc 1 15).image T5)) fun T _ hT => ?_
  rw [unrootedOutcome_of_card_roots_eq_five hF (absorb_lineages_singletonForest 5)
    (absorb_card_roots_singletonForest 5)]
  have h0 : ∀ F' ∈ merges (singletonForest 5), #{F'' ∈ merges F' | unroot F'' = T} = 0 := by
    intro F' hF'
    rw [card_eq_zero, filter_eq_empty_iff]
    intro F'' hF'' hT''
    obtain ⟨i, hi, hi'⟩ := port_fivetaxa_lemma4_f1_unroot_mem_T5 F' hF' F'' hF''
    exact hT (mem_image.2 ⟨i, hi, hi'.symm.trans hT''⟩)
  rw [sum_congr rfl h0, sum_const_zero, Nat.cast_zero, mul_zero]

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Lemma4.lean:167 ADR11.lemma4”. -/
theorem lemma4 (i : ℕ) (hi : i ∈ Icc 1 15) :
    ∑ G, (if unroot G = T5 i then kingmanAbsorption (singletonForest 5) G else 0) = 1 / 15 := by
  change unrootedOutcome (singletonForest 5) (T5 i) = 1 / 15
  have heq : ∀ j ∈ Icc 1 15, unrootedOutcome (singletonForest 5) (T5 j) =
      unrootedOutcome (singletonForest 5) (T5 1) := by
    intro j hj
    obtain ⟨π, hπ⟩ := f1_relabelFamily_perm_T5 j hj
    rw [← hπ, f1_unrootedOutcome_relabelFamily]
  have hsum := f1_sum_unrootedOutcome_T5
  rw [sum_congr rfl heq, sum_const, Nat.card_Icc, nsmul_eq_mul] at hsum
  rw [heq i hi]
  norm_num at hsum ⊢
  linarith

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Lemma4.lean:184
ADR11.unrootedOutcome_singletonForest_five”. -/
theorem unrootedOutcome_singletonForest_five (i : ℕ) (hi : i ∈ Icc 1 15) :
    unrootedOutcome (singletonForest 5) (T5 i) = 1 / 15 :=
  lemma4 i hi

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Lemma4.lean:193
ADR11.absorb_unrootedOutcome_of_card_roots_eq_six”. -/
theorem absorb_unrootedOutcome_of_card_roots_eq_six {L : Type*} [Fintype L] [DecidableEq L]
    {F : Finset (Finset L)} (hF : IsForest F) (hcov : lineages F = univ) (h₆ : #(roots F) = 6)
    (T : Finset (Finset L)) :
    unrootedOutcome F T =
      (900 : ℝ)⁻¹ * ((∑ F₁ ∈ merges F, ∑ F₂ ∈ merges F₁,
        #{F₃ ∈ merges F₂ | unroot F₃ = T} : ℕ) : ℝ) := by
  rw [unrootedOutcome_first_step hF (by omega), h₆]
  have h : ∀ F₁ ∈ merges F, unrootedOutcome F₁ T =
      (60 : ℝ)⁻¹ * ((∑ F₂ ∈ merges F₁, #{F₃ ∈ merges F₂ | unroot F₃ = T} : ℕ) : ℝ) := by
    intro F₁ hF₁
    obtain ⟨hF₁f, hcard, -, -, hlin⟩ := hF.of_mem_merges hF₁
    exact unrootedOutcome_of_card_roots_eq_five hF₁f (hlin.trans hcov) (by omega) T
  rw [sum_congr rfl h, ← mul_sum, Nat.cast_sum, ← mul_assoc]
  norm_num [Nat.choose]

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Lemma4.lean:211 ADR11.f1_counts6”. -/
def port_fivetaxa_lemma4_f1_counts6 (F₁ : Finset (Finset (Fin 6))) : ℕ × ℕ :=
  ∑ F₂ ∈ merges F₁, ∑ F₃ ∈ merges F₂,
    ((if unroot F₃ = treeOfClusters {{0, 1}, {2, 3}, {4, 5}} then 1 else 0 : ℕ),
      (if unroot F₃ = treeOfClusters {{0, 1}, {0, 1, 2}, {0, 1, 2, 3}} then 1 else 0 : ℕ))

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Lemma4.lean:217 ADR11.f1_merges_six”. -/
theorem port_fivetaxa_lemma4_f1_merges_six : merges (singletonForest 6) =
    {insert {0, 1} (singletonForest 6), insert {0, 2} (singletonForest 6),
     insert {0, 3} (singletonForest 6), insert {0, 4} (singletonForest 6),
     insert {0, 5} (singletonForest 6), insert {1, 2} (singletonForest 6),
     insert {1, 3} (singletonForest 6), insert {1, 4} (singletonForest 6),
     insert {1, 5} (singletonForest 6), insert {2, 3} (singletonForest 6),
     insert {2, 4} (singletonForest 6), insert {2, 5} (singletonForest 6),
     insert {3, 4} (singletonForest 6), insert {3, 5} (singletonForest 6),
     insert {4, 5} (singletonForest 6)} := by
  decide +kernel

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Lemma4.lean:231 ADR11.f1_counts6_01”. -/
theorem port_fivetaxa_lemma4_f1_counts6_01 :
    port_fivetaxa_lemma4_f1_counts6 (insert {0, 1} (singletonForest 6)) = (4, 4) := by
  decide +kernel

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Lemma4.lean:235 ADR11.f1_counts6_02”. -/
theorem port_fivetaxa_lemma4_f1_counts6_02 :
    port_fivetaxa_lemma4_f1_counts6 (insert {0, 2} (singletonForest 6)) = (0, 0) := by
  decide +kernel

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Lemma4.lean:239 ADR11.f1_counts6_03”. -/
theorem port_fivetaxa_lemma4_f1_counts6_03 :
    port_fivetaxa_lemma4_f1_counts6 (insert {0, 3} (singletonForest 6)) = (0, 0) := by
  decide +kernel

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Lemma4.lean:243 ADR11.f1_counts6_04”. -/
theorem port_fivetaxa_lemma4_f1_counts6_04 :
    port_fivetaxa_lemma4_f1_counts6 (insert {0, 4} (singletonForest 6)) = (0, 0) := by
  decide +kernel

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Lemma4.lean:247 ADR11.f1_counts6_05”. -/
theorem port_fivetaxa_lemma4_f1_counts6_05 :
    port_fivetaxa_lemma4_f1_counts6 (insert {0, 5} (singletonForest 6)) = (0, 0) := by
  decide +kernel

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Lemma4.lean:251 ADR11.f1_counts6_12”. -/
theorem port_fivetaxa_lemma4_f1_counts6_12 :
    port_fivetaxa_lemma4_f1_counts6 (insert {1, 2} (singletonForest 6)) = (0, 0) := by
  decide +kernel

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Lemma4.lean:255 ADR11.f1_counts6_13”. -/
theorem port_fivetaxa_lemma4_f1_counts6_13 :
    port_fivetaxa_lemma4_f1_counts6 (insert {1, 3} (singletonForest 6)) = (0, 0) := by
  decide +kernel

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Lemma4.lean:259 ADR11.f1_counts6_14”. -/
theorem port_fivetaxa_lemma4_f1_counts6_14 :
    port_fivetaxa_lemma4_f1_counts6 (insert {1, 4} (singletonForest 6)) = (0, 0) := by
  decide +kernel

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Lemma4.lean:263 ADR11.f1_counts6_15”. -/
theorem port_fivetaxa_lemma4_f1_counts6_15 :
    port_fivetaxa_lemma4_f1_counts6 (insert {1, 5} (singletonForest 6)) = (0, 0) := by
  decide +kernel

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Lemma4.lean:267 ADR11.f1_counts6_23”. -/
theorem port_fivetaxa_lemma4_f1_counts6_23 :
    port_fivetaxa_lemma4_f1_counts6 (insert {2, 3} (singletonForest 6)) = (4, 0) := by
  decide +kernel

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Lemma4.lean:271 ADR11.f1_counts6_24”. -/
theorem port_fivetaxa_lemma4_f1_counts6_24 :
    port_fivetaxa_lemma4_f1_counts6 (insert {2, 4} (singletonForest 6)) = (0, 0) := by
  decide +kernel

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Lemma4.lean:275 ADR11.f1_counts6_25”. -/
theorem port_fivetaxa_lemma4_f1_counts6_25 :
    port_fivetaxa_lemma4_f1_counts6 (insert {2, 5} (singletonForest 6)) = (0, 0) := by
  decide +kernel

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Lemma4.lean:279 ADR11.f1_counts6_34”. -/
theorem port_fivetaxa_lemma4_f1_counts6_34 :
    port_fivetaxa_lemma4_f1_counts6 (insert {3, 4} (singletonForest 6)) = (0, 0) := by
  decide +kernel

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Lemma4.lean:283 ADR11.f1_counts6_35”. -/
theorem port_fivetaxa_lemma4_f1_counts6_35 :
    port_fivetaxa_lemma4_f1_counts6 (insert {3, 5} (singletonForest 6)) = (0, 0) := by
  decide +kernel

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Lemma4.lean:287 ADR11.f1_counts6_45”. -/
theorem port_fivetaxa_lemma4_f1_counts6_45 :
    port_fivetaxa_lemma4_f1_counts6 (insert {4, 5} (singletonForest 6)) = (4, 4) := by
  decide +kernel

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Lemma4.lean:295 ADR11.absorb_count_six”. -/
theorem port_fivetaxa_lemma4_absorb_count_six :
    (∑ F₁ ∈ merges (singletonForest 6), ∑ F₂ ∈ merges F₁, ∑ F₃ ∈ merges F₂,
      ((if unroot F₃ = treeOfClusters {{0, 1}, {2, 3}, {4, 5}} then 1 else 0 : ℕ),
        (if unroot F₃ = treeOfClusters {{0, 1}, {0, 1, 2}, {0, 1, 2, 3}} then 1 else 0 : ℕ))) =
      (12, 8) := by
  change ∑ F₁ ∈ merges (singletonForest 6), port_fivetaxa_lemma4_f1_counts6 F₁ = (12, 8)
  rw [port_fivetaxa_lemma4_f1_merges_six, sum_insert, sum_insert, sum_insert, sum_insert,
    sum_insert, sum_insert,
    sum_insert, sum_insert, sum_insert, sum_insert, sum_insert, sum_insert, sum_insert, sum_insert,
    sum_singleton, port_fivetaxa_lemma4_f1_counts6_01, port_fivetaxa_lemma4_f1_counts6_02,
      port_fivetaxa_lemma4_f1_counts6_03, port_fivetaxa_lemma4_f1_counts6_04,
      port_fivetaxa_lemma4_f1_counts6_05,
    port_fivetaxa_lemma4_f1_counts6_12, port_fivetaxa_lemma4_f1_counts6_13,
      port_fivetaxa_lemma4_f1_counts6_14, port_fivetaxa_lemma4_f1_counts6_15,
      port_fivetaxa_lemma4_f1_counts6_23,
    port_fivetaxa_lemma4_f1_counts6_24, port_fivetaxa_lemma4_f1_counts6_25,
      port_fivetaxa_lemma4_f1_counts6_34, port_fivetaxa_lemma4_f1_counts6_35,
      port_fivetaxa_lemma4_f1_counts6_45]
  · rfl
  all_goals decide

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Lemma4.lean:314 ADR11.lemma4_six”. -/
theorem lemma4_six :
    ∑ G, (if unroot G = treeOfClusters {{0, 1}, {2, 3}, {4, 5}}
        then kingmanAbsorption (singletonForest 6) G else 0) ≠
      ∑ G, (if unroot G = treeOfClusters {{0, 1}, {0, 1, 2}, {0, 1, 2, 3}}
        then kingmanAbsorption (singletonForest 6) G else 0) := by
  have key : ∀ T : Finset (Finset (Fin 6)),
      ∑ G, (if unroot G = T then kingmanAbsorption (singletonForest 6) G else 0) =
        (900 : ℝ)⁻¹ * ((∑ F₁ ∈ merges (singletonForest 6), ∑ F₂ ∈ merges F₁,
          #{F₃ ∈ merges F₂ | unroot F₃ = T} : ℕ) : ℝ) :=
    absorb_unrootedOutcome_of_card_roots_eq_six (absorb_isForest_singletonForest 6)
      (absorb_lineages_singletonForest 6) (absorb_card_roots_singletonForest 6)
  have h₁ := congrArg Prod.fst port_fivetaxa_lemma4_absorb_count_six
  have h₂ := congrArg Prod.snd port_fivetaxa_lemma4_absorb_count_six
  simp only [Prod.fst_sum, Prod.snd_sum] at h₁ h₂
  rw [key, key]
  simp only [card_filter]
  rw [h₁, h₂]
  norm_num

end Rhone.ADR11
