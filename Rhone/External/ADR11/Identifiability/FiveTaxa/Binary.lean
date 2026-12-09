/-
Provenance:
  source: https://github.com/vltanh/lean4-adr11
  commit: 2db7f81359758bc49f52bc13c51f2640f8f2a7fd
  path: ADR11/Identifiability/FiveTaxa/Binary.lean
  license: Apache-2.0
  authors: The-Anh Vu-Le
  bib: vu_le2026_adr11
  declarations: Rhone.ADR11.p78_swap <- ADR11.p78_swap, Rhone.ADR11.p78_flip <- ADR11.p78_flip,
    Rhone.ADR11.p78_swapIdx <- ADR11.p78_swapIdx, Rhone.ADR11.p78_flipIdx <- ADR11.p78_flipIdx,
    Rhone.ADR11.p78_swapIdx_spec <- ADR11.p78_swapIdx_spec, Rhone.ADR11.p78_swapIdx_surj <-
    ADR11.p78_swapIdx_surj, Rhone.ADR11.p78_flipIdx_spec <- ADR11.p78_flipIdx_spec,
    Rhone.ADR11.p78_flipIdx_surj <- ADR11.p78_flipIdx_surj, Rhone.ADR11.p78_swap_cat0 <-
    ADR11.p78_swap_cat0, Rhone.ADR11.p78_flip_cat0 <- ADR11.p78_flip_cat0,
    Rhone.ADR11.p78_flip_cat1 <- ADR11.p78_flip_cat1, Rhone.ADR11.p78_flip_bal0 <-
    ADR11.p78_flip_bal0, Rhone.ADR11.p78_relabel_symm_clusters <- ADR11.p78_relabel_symm_clusters,
    Rhone.ADR11.p78_caterpillars <- ADR11.p78_caterpillars, Rhone.ADR11.p78_balanced <-
    ADR11.p78_balanced, Rhone.ADR11.p78_shapes <- ADR11.p78_shapes, Rhone.ADR11.p78_classes_cat0
    <- ADR11.p78_classes_cat0, Rhone.ADR11.p78_classes_cat1 <- ADR11.p78_classes_cat1,
    Rhone.ADR11.p78_classes_cat2 <- ADR11.p78_classes_cat2, Rhone.ADR11.p78_classes_cat3 <-
    ADR11.p78_classes_cat3, Rhone.ADR11.p78_classes_bal0 <- ADR11.p78_classes_bal0,
    Rhone.ADR11.p78_classes_bal1 <- ADR11.p78_classes_bal1, Rhone.ADR11.p78_leastClass_pse <-
    ADR11.p78_leastClass_pse, Rhone.ADR11.p78_card_caterpillar <- ADR11.p78_card_caterpillar,
    Rhone.ADR11.p78_card_balanced <- ADR11.p78_card_balanced,
    Rhone.ADR11.p78_card_pseudocaterpillar <- ADR11.p78_card_pseudocaterpillar,
    Rhone.ADR11.p78_mem_leastClass_seven_iff <- ADR11.p78_mem_leastClass_seven_iff,
    Rhone.ADR11.p78_balanced_eq <- ADR11.p78_balanced_eq, Rhone.ADR11.p78_twoClade <-
    ADR11.p78_twoClade, Rhone.ADR11.p78_sign_cat0 <- ADR11.p78_sign_cat0,
    Rhone.ADR11.p78_sign_cat1 <- ADR11.p78_sign_cat1, Rhone.ADR11.p78_sign_cat2 <-
    ADR11.p78_sign_cat2, Rhone.ADR11.p78_sign_cat3 <- ADR11.p78_sign_cat3,
    Rhone.ADR11.p78_caterpillar_eq <- ADR11.p78_caterpillar_eq, Rhone.ADR11.p78_exists_relabel_rep
    <- ADR11.p78_exists_relabel_rep
  changes: namespace renamed to Rhone.ADR11; module imports relocated; seven Unicode helper names
    made ASCII; citing docstrings added; tactics restyled
-/
module

public import Rhone.External.ADR11.Identifiability.FiveTaxa.Classes
public import Rhone.External.ADR11.Trees.Classify
public import Rhone.External.ADR11.FiveTaxa.Balanced
public import Rhone.External.ADR11.FiveTaxa.Caterpillar
public import Rhone.External.ADR11.FiveTaxa.Pseudocaterpillar

/-! # ADR11 source port -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

@[expose] public section

namespace Rhone.ADR11

open Finset

/-- Source: vu_le2026_adr11, “ADR11/Identifiability/FiveTaxa/Binary.lean:54 ADR11.p78_swap”. -/
def p78_swap : Fin 5 ≃ Fin 5 := Equiv.swap 3 4

/-- Source: vu_le2026_adr11, “ADR11/Identifiability/FiveTaxa/Binary.lean:57 ADR11.p78_flip”. -/
def p78_flip : Fin 5 ≃ Fin 5 := (Equiv.swap 0 4).trans (Equiv.swap 1 3)

/-- Source: vu_le2026_adr11, “ADR11/Identifiability/FiveTaxa/Binary.lean:61 ADR11.p78_swapIdx”. -/
def p78_swapIdx : ℕ → ℕ
  | 2 => 3 | 3 => 2 | 5 => 6 | 6 => 5 | 7 => 10 | 10 => 7 | 8 => 11 | 11 => 8 | 9 => 12
  | 12 => 9 | 14 => 15 | 15 => 14 | i => i

/-- Source: vu_le2026_adr11, “ADR11/Identifiability/FiveTaxa/Binary.lean:67 ADR11.p78_flipIdx”. -/
def p78_flipIdx : ℕ → ℕ
  | 2 => 4 | 4 => 2 | 3 => 13 | 13 => 3 | 5 => 7 | 7 => 5 | 6 => 14 | 14 => 6 | 9 => 15
  | 15 => 9 | 10 => 12 | 12 => 10 | i => i

/-- Source: vu_le2026_adr11, “ADR11/Identifiability/FiveTaxa/Binary.lean:71 ADR11.p78_swapIdx_spec”.
-/
theorem p78_swapIdx_spec : ∀ i ∈ Icc 1 15, p78_swapIdx i ∈ Icc 1 15 ∧
    relabelFamily p78_swap (T5 i) = T5 (p78_swapIdx i) := by
  decide +kernel

/-- Source: vu_le2026_adr11, “ADR11/Identifiability/FiveTaxa/Binary.lean:75 ADR11.p78_swapIdx_surj”.
-/
theorem p78_swapIdx_surj : ∀ j ∈ Icc 1 15, ∃ i ∈ Icc 1 15, p78_swapIdx i = j := by
  decide

/-- Source: vu_le2026_adr11, “ADR11/Identifiability/FiveTaxa/Binary.lean:78 ADR11.p78_flipIdx_spec”.
-/
theorem p78_flipIdx_spec : ∀ i ∈ Icc 1 15, p78_flipIdx i ∈ Icc 1 15 ∧
    relabelFamily p78_flip (T5 i) = T5 (p78_flipIdx i) := by
  decide +kernel

/-- Source: vu_le2026_adr11, “ADR11/Identifiability/FiveTaxa/Binary.lean:82 ADR11.p78_flipIdx_surj”.
-/
theorem p78_flipIdx_surj : ∀ j ∈ Icc 1 15, ∃ i ∈ Icc 1 15, p78_flipIdx i = j := by
  decide

/-- Source: vu_le2026_adr11, “ADR11/Identifiability/FiveTaxa/Binary.lean:86 ADR11.p78_swap_cat0”. -/
theorem p78_swap_cat0 :
    relabelFamily p78_swap caterpillar5 = hierarchyOf {{0, 1}, {0, 1, 2}, {0, 1, 2, 4}} := by
  decide +kernel

/-- Source: vu_le2026_adr11, “ADR11/Identifiability/FiveTaxa/Binary.lean:91 ADR11.p78_flip_cat0”. -/
theorem p78_flip_cat0 :
    relabelFamily p78_flip caterpillar5 = hierarchyOf {{3, 4}, {2, 3, 4}, {1, 2, 3, 4}} := by
  decide +kernel

/-- Source: vu_le2026_adr11, “ADR11/Identifiability/FiveTaxa/Binary.lean:96 ADR11.p78_flip_cat1”. -/
theorem p78_flip_cat1 : relabelFamily p78_flip (hierarchyOf {{0, 1}, {0, 1, 2}, {0, 1, 2, 4}}) =
    hierarchyOf {{3, 4}, {2, 3, 4}, {0, 2, 3, 4}} := by
  decide +kernel

/-- Source: vu_le2026_adr11, “ADR11/Identifiability/FiveTaxa/Binary.lean:101 ADR11.p78_flip_bal0”.
-/
theorem p78_flip_bal0 :
    relabelFamily p78_flip balanced5 = hierarchyOf {{0, 1}, {3, 4}, {2, 3, 4}} := by
  decide +kernel

/-- Source: vu_le2026_adr11, “ADR11/Identifiability/FiveTaxa/Binary.lean:107
ADR11.p78_relabel_symm_clusters”. -/
theorem p78_relabel_symm_clusters {τ : SpeciesTree (Fin 5)} {π : Fin 5 ≃ Fin 5}
    {H : Finset (Finset (Fin 5))} (hτ : τ.clusters = relabelFamily π H) :
    (τ.relabel π.symm).clusters = H := by
  rw [SpeciesTree.relabel_clusters, hτ, relabelFamily_symm]

/--
Source: vu_le2026_adr11, “ADR11/Identifiability/FiveTaxa/Binary.lean:116 ADR11.p78_caterpillars”. -/
def p78_caterpillars : Finset (Finset (Finset (Fin 5))) :=
  {hierarchyOf {{0, 1}, {0, 1, 2}, {0, 1, 2, 3}}, hierarchyOf {{0, 1}, {0, 1, 2}, {0, 1, 2, 4}},
   hierarchyOf {{3, 4}, {2, 3, 4}, {1, 2, 3, 4}}, hierarchyOf {{3, 4}, {2, 3, 4}, {0, 2, 3, 4}}}

/-- Source: vu_le2026_adr11, “ADR11/Identifiability/FiveTaxa/Binary.lean:121 ADR11.p78_balanced”. -/
def p78_balanced : Finset (Finset (Finset (Fin 5))) :=
  {hierarchyOf {{0, 1}, {0, 1, 2}, {3, 4}}, hierarchyOf {{0, 1}, {3, 4}, {2, 3, 4}}}

/-- Source: vu_le2026_adr11, “ADR11/Identifiability/FiveTaxa/Binary.lean:126 ADR11.p78_shapes”. -/
theorem p78_shapes {H : Finset (Finset (Fin 5))} (hH : H ∈ binaryRootings5) :
    H ∈ p78_caterpillars ∨ H ∈ p78_balanced ∨ H = pseudocaterpillar5 := by
  simp only [binaryRootings5, mem_insert, mem_singleton] at hH
  rcases hH with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (by simp [p78_caterpillars])
  · exact Or.inl (by simp [p78_caterpillars])
  · exact Or.inl (by simp [p78_caterpillars])
  · exact Or.inl (by simp [p78_caterpillars])
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inl (by simp [p78_balanced]))
  · exact Or.inr (Or.inl (by simp [p78_balanced]))

variable {τ : SpeciesTree (Fin 5)}

/--
Source: vu_le2026_adr11, “ADR11/Identifiability/FiveTaxa/Binary.lean:145 ADR11.p78_classes_cat0”. -/
theorem p78_classes_cat0 (hτ : τ.clusters = caterpillar5) :
    cls_leastClass τ = {7, 8, 10, 11, 14, 15} ∧ cls_secondClass τ = {5, 12} := by
  obtain ⟨h1, h2⟩ := caterpillar_extremeClasses τ hτ
  have hL : cls_leastClass τ = {7, 8, 10, 11, 14, 15} := h1
  refine ⟨hL, ?_⟩
  rw [cls_secondClass_eq_filter (m := 7) (by rw [hL]; decide)]
  exact h2

/--
Source: vu_le2026_adr11, “ADR11/Identifiability/FiveTaxa/Binary.lean:155 ADR11.p78_classes_cat1”. -/
theorem p78_classes_cat1 (hτ : τ.clusters = hierarchyOf {{0, 1}, {0, 1, 2}, {0, 1, 2, 4}}) :
    cls_leastClass τ = {7, 8, 10, 11, 14, 15} ∧ cls_secondClass τ = {6, 9} := by
  have hρ := p78_classes_cat0 (p78_relabel_symm_clusters (hτ.trans p78_swap_cat0.symm))
  rw [cls_leastClass_relabel τ p78_swap p78_swapIdx_spec p78_swapIdx_surj,
    cls_secondClass_relabel τ p78_swap p78_swapIdx_spec p78_swapIdx_surj, hρ.1, hρ.2]
  decide

/--
Source: vu_le2026_adr11, “ADR11/Identifiability/FiveTaxa/Binary.lean:164 ADR11.p78_classes_cat2”. -/
theorem p78_classes_cat2 (hτ : τ.clusters = hierarchyOf {{3, 4}, {2, 3, 4}, {1, 2, 3, 4}}) :
    cls_leastClass τ = {5, 6, 8, 9, 11, 12} ∧ cls_secondClass τ = {7, 10} := by
  have hρ := p78_classes_cat0 (p78_relabel_symm_clusters (hτ.trans p78_flip_cat0.symm))
  rw [cls_leastClass_relabel τ p78_flip p78_flipIdx_spec p78_flipIdx_surj,
    cls_secondClass_relabel τ p78_flip p78_flipIdx_spec p78_flipIdx_surj, hρ.1, hρ.2]
  decide

/--
Source: vu_le2026_adr11, “ADR11/Identifiability/FiveTaxa/Binary.lean:173 ADR11.p78_classes_cat3”. -/
theorem p78_classes_cat3 (hτ : τ.clusters = hierarchyOf {{3, 4}, {2, 3, 4}, {0, 2, 3, 4}}) :
    cls_leastClass τ = {5, 6, 8, 9, 11, 12} ∧ cls_secondClass τ = {14, 15} := by
  have hρ := p78_classes_cat1 (p78_relabel_symm_clusters (hτ.trans p78_flip_cat1.symm))
  rw [cls_leastClass_relabel τ p78_flip p78_flipIdx_spec p78_flipIdx_surj,
    cls_secondClass_relabel τ p78_flip p78_flipIdx_spec p78_flipIdx_surj, hρ.1, hρ.2]
  decide

/--
Source: vu_le2026_adr11, “ADR11/Identifiability/FiveTaxa/Binary.lean:183 ADR11.p78_classes_bal0”. -/
theorem p78_classes_bal0 (hτ : τ.clusters = balanced5) :
    cls_leastClass τ = {7, 8, 10, 11, 14, 15} ∧ cls_secondClass τ = {5, 6, 9, 12} := by
  obtain ⟨h1, h2, -⟩ := balanced_extremeClasses τ hτ
  have hL : cls_leastClass τ = {7, 8, 10, 11, 14, 15} := h1
  refine ⟨hL, ?_⟩
  rw [cls_secondClass_eq_filter (m := 7) (by rw [hL]; decide)]
  exact h2

/--
Source: vu_le2026_adr11, “ADR11/Identifiability/FiveTaxa/Binary.lean:193 ADR11.p78_classes_bal1”. -/
theorem p78_classes_bal1 (hτ : τ.clusters = hierarchyOf {{0, 1}, {3, 4}, {2, 3, 4}}) :
    cls_leastClass τ = {5, 6, 8, 9, 11, 12} ∧ cls_secondClass τ = {7, 10, 14, 15} := by
  have hρ := p78_classes_bal0 (p78_relabel_symm_clusters (hτ.trans p78_flip_bal0.symm))
  rw [cls_leastClass_relabel τ p78_flip p78_flipIdx_spec p78_flipIdx_surj,
    cls_secondClass_relabel τ p78_flip p78_flipIdx_spec p78_flipIdx_surj, hρ.1, hρ.2]
  decide

/--
Source: vu_le2026_adr11, “ADR11/Identifiability/FiveTaxa/Binary.lean:202 ADR11.p78_leastClass_pse”.
-/
theorem p78_leastClass_pse (hτ : τ.clusters = pseudocaterpillar5) :
    cls_leastClass τ = {5, 6, 7, 9, 10, 12, 14, 15} :=
  pseudocaterpillar_minClass τ hτ

/-- Source: vu_le2026_adr11, “ADR11/Identifiability/FiveTaxa/Binary.lean:210
ADR11.p78_card_caterpillar”. -/
theorem p78_card_caterpillar (hτ : τ.clusters ∈ p78_caterpillars) :
    #(cls_leastClass τ) = 6 ∧ #(cls_secondClass τ) = 2 := by
  simp only [p78_caterpillars, mem_insert, mem_singleton] at hτ
  rcases hτ with h | h | h | h
  · rw [(p78_classes_cat0 h).1, (p78_classes_cat0 h).2]; decide
  · rw [(p78_classes_cat1 h).1, (p78_classes_cat1 h).2]; decide
  · rw [(p78_classes_cat2 h).1, (p78_classes_cat2 h).2]; decide
  · rw [(p78_classes_cat3 h).1, (p78_classes_cat3 h).2]; decide

/--
Source: vu_le2026_adr11, “ADR11/Identifiability/FiveTaxa/Binary.lean:221 ADR11.p78_card_balanced”.
-/
theorem p78_card_balanced (hτ : τ.clusters ∈ p78_balanced) :
    #(cls_leastClass τ) = 6 ∧ #(cls_secondClass τ) = 4 := by
  simp only [p78_balanced, mem_insert, mem_singleton] at hτ
  rcases hτ with h | h
  · rw [(p78_classes_bal0 h).1, (p78_classes_bal0 h).2]; decide
  · rw [(p78_classes_bal1 h).1, (p78_classes_bal1 h).2]; decide

/-- Source: vu_le2026_adr11, “ADR11/Identifiability/FiveTaxa/Binary.lean:229
ADR11.p78_card_pseudocaterpillar”. -/
theorem p78_card_pseudocaterpillar (hτ : τ.clusters = pseudocaterpillar5) :
    #(cls_leastClass τ) = 8 := by
  rw [p78_leastClass_pse hτ]
  decide

/-- Source: vu_le2026_adr11, “ADR11/Identifiability/FiveTaxa/Binary.lean:238
ADR11.p78_mem_leastClass_seven_iff”. -/
theorem p78_mem_leastClass_seven_iff (hτ : τ.clusters ∈ p78_balanced) :
    7 ∈ cls_leastClass τ ↔ τ.clusters = balanced5 := by
  simp only [p78_balanced, mem_insert, mem_singleton] at hτ
  rcases hτ with h | h
  · rw [(p78_classes_bal0 h).1]
    exact ⟨fun _ => h, fun _ => by decide⟩
  · rw [(p78_classes_bal1 h).1, h]
    exact ⟨fun h7 => absurd h7 (by decide), fun h' => absurd h' (by decide +kernel)⟩

/-- Source: vu_le2026_adr11, “ADR11/Identifiability/FiveTaxa/Binary.lean:249 ADR11.p78_balanced_eq”.
-/
theorem p78_balanced_eq {τ τ' : SpeciesTree (Fin 5)} (hb : τ.clusters ∈ p78_balanced)
    (hb' : τ'.clusters ∈ p78_balanced) (hL : cls_leastClass τ = cls_leastClass τ') :
    τ.clusters = τ'.clusters := by
  have h7 := (p78_mem_leastClass_seven_iff hb).symm.trans
    ((iff_of_eq (congrArg (7 ∈ ·) hL)).trans (p78_mem_leastClass_seven_iff hb'))
  simp only [p78_balanced, mem_insert, mem_singleton] at hb hb'
  rcases hb with h | h <;> rcases hb' with h' | h'
  · rw [h, h']
  · exact absurd (h7.1 h) (by rw [h']; decide +kernel)
  · exact absurd (h7.2 h') (by rw [h]; decide +kernel)
  · rw [h, h']

/-- Source: vu_le2026_adr11, “ADR11/Identifiability/FiveTaxa/Binary.lean:266 ADR11.p78_twoClade”. -/
theorem p78_twoClade (hτ : τ.clusters ∈ p78_caterpillars) :
    (cls_partners 2 (cls_secondClass τ) = {0, 1} ∧
        (τ.clusters = hierarchyOf {{0, 1}, {0, 1, 2}, {0, 1, 2, 3}} ∨
          τ.clusters = hierarchyOf {{0, 1}, {0, 1, 2}, {0, 1, 2, 4}})) ∨
      (cls_partners 2 (cls_secondClass τ) = {3, 4} ∧
        (τ.clusters = hierarchyOf {{3, 4}, {2, 3, 4}, {1, 2, 3, 4}} ∨
          τ.clusters = hierarchyOf {{3, 4}, {2, 3, 4}, {0, 2, 3, 4}})) := by
  simp only [p78_caterpillars, mem_insert, mem_singleton] at hτ
  rcases hτ with h | h | h | h
  · exact Or.inl ⟨by rw [(p78_classes_cat0 h).2]; decide, Or.inl h⟩
  · exact Or.inl ⟨by rw [(p78_classes_cat1 h).2]; decide, Or.inr h⟩
  · exact Or.inr ⟨by rw [(p78_classes_cat2 h).2]; decide, Or.inl h⟩
  · exact Or.inr ⟨by rw [(p78_classes_cat3 h).2]; decide, Or.inr h⟩

/-- Source: vu_le2026_adr11, “ADR11/Identifiability/FiveTaxa/Binary.lean:281 ADR11.p78_sign_cat0”.
-/
theorem p78_sign_cat0 (hτ : τ.clusters = caterpillar5) : u τ 2 < u τ 3 :=
  (equation5 τ hτ).2.2.2.2.2.1

/-- Source: vu_le2026_adr11, “ADR11/Identifiability/FiveTaxa/Binary.lean:286 ADR11.p78_sign_cat1”.
-/
theorem p78_sign_cat1 (hτ : τ.clusters = hierarchyOf {{0, 1}, {0, 1, 2}, {0, 1, 2, 4}}) :
    u τ 3 < u τ 2 := by
  have hρ := p78_sign_cat0 (p78_relabel_symm_clusters (hτ.trans p78_swap_cat0.symm))
  rwa [cls_u_relabel_symm τ p78_swap (i := 2) (j := 3) (by decide +kernel),
    cls_u_relabel_symm τ p78_swap (i := 3) (j := 2) (by decide +kernel)]

/-- Source: vu_le2026_adr11, “ADR11/Identifiability/FiveTaxa/Binary.lean:294 ADR11.p78_sign_cat2”.
-/
theorem p78_sign_cat2 (hτ : τ.clusters = hierarchyOf {{3, 4}, {2, 3, 4}, {1, 2, 3, 4}}) :
    u τ 4 < u τ 13 := by
  have hρ := p78_sign_cat0 (p78_relabel_symm_clusters (hτ.trans p78_flip_cat0.symm))
  rwa [cls_u_relabel_symm τ p78_flip (i := 2) (j := 4) (by decide +kernel),
    cls_u_relabel_symm τ p78_flip (i := 3) (j := 13) (by decide +kernel)]

/-- Source: vu_le2026_adr11, “ADR11/Identifiability/FiveTaxa/Binary.lean:302 ADR11.p78_sign_cat3”.
-/
theorem p78_sign_cat3 (hτ : τ.clusters = hierarchyOf {{3, 4}, {2, 3, 4}, {0, 2, 3, 4}}) :
    u τ 13 < u τ 4 := by
  have hρ := p78_sign_cat1 (p78_relabel_symm_clusters (hτ.trans p78_flip_cat1.symm))
  rwa [cls_u_relabel_symm τ p78_flip (i := 2) (j := 4) (by decide +kernel),
    cls_u_relabel_symm τ p78_flip (i := 3) (j := 13) (by decide +kernel)]

/--
Source: vu_le2026_adr11, “ADR11/Identifiability/FiveTaxa/Binary.lean:312 ADR11.p78_caterpillar_eq”.
-/
theorem p78_caterpillar_eq {τ τ' : SpeciesTree (Fin 5)} (hc : τ.clusters ∈ p78_caterpillars)
    (hc' : τ'.clusters ∈ p78_caterpillars) (hS : cls_secondClass τ = cls_secondClass τ')
    (hu : ∀ i, u τ i = u τ' i) : τ.clusters = τ'.clusters := by
  rcases p78_twoClade hc with ⟨hP, h | h⟩ | ⟨hP, h | h⟩ <;>
    rcases p78_twoClade hc' with ⟨hP', h' | h'⟩ | ⟨hP', h' | h'⟩ <;>
    first
      | exact h.trans h'.symm
      | (rw [hS, hP'] at hP; exact absurd hP (by decide))
      | (have := p78_sign_cat0 h; have := p78_sign_cat1 h'; linarith [hu 2, hu 3])
      | (have := p78_sign_cat1 h; have := p78_sign_cat0 h'; linarith [hu 2, hu 3])
      | (have := p78_sign_cat2 h; have := p78_sign_cat3 h'; linarith [hu 4, hu 13])
      | (have := p78_sign_cat3 h; have := p78_sign_cat2 h'; linarith [hu 4, hu 13])

/-- Source: vu_le2026_adr11, “ADR11/Identifiability/FiveTaxa/Binary.lean:330
ADR11.p78_exists_relabel_rep”. -/
theorem p78_exists_relabel_rep {X : Type*} [Fintype X] [DecidableEq X] (hX : Fintype.card X = 5)
    (σ : SpeciesTree X) (hσ : σ.IsBinary) :
    ∃ e : X ≃ Fin 5, (σ.relabel e).clusters = balanced5 ∨ (σ.relabel e).clusters = caterpillar5 ∨
      (σ.relabel e).clusters = pseudocaterpillar5 := by
  obtain ⟨e, he⟩ := exists_equiv_unroot_eq_U5_two_of_isBinary hX σ hσ
  have hR := mem_binaryRootings5 _ ((σ.isBinary_relabel_iff e.symm).2 hσ) he
  have key : ∀ (π : Fin 5 ≃ Fin 5) (H : Finset (Finset (Fin 5))),
      (σ.relabel e.symm).clusters = relabelFamily π H →
        (σ.relabel (e.symm.trans π.symm)).clusters = H := by
    intro π H h
    rw [SpeciesTree.relabel_clusters, ← classify_relabelFamily_trans,
      ← SpeciesTree.relabel_clusters, h, relabelFamily_symm]
  have h3 : relabelFamily (p78_swap.trans p78_flip) caterpillar5 =
      hierarchyOf {{3, 4}, {2, 3, 4}, {0, 2, 3, 4}} := by
    rw [← classify_relabelFamily_trans, p78_swap_cat0, p78_flip_cat1]
  simp only [binaryRootings5, mem_insert, mem_singleton] at hR
  rcases hR with h | h | h | h | h | h | h
  · exact ⟨e.symm, Or.inr (Or.inl h)⟩
  · exact ⟨_, Or.inr (Or.inl (key _ _ (h.trans p78_swap_cat0.symm)))⟩
  · exact ⟨_, Or.inr (Or.inl (key _ _ (h.trans p78_flip_cat0.symm)))⟩
  · exact ⟨_, Or.inr (Or.inl (key _ _ (h.trans h3.symm)))⟩
  · exact ⟨e.symm, Or.inr (Or.inr h)⟩
  · exact ⟨e.symm, Or.inl h⟩
  · exact ⟨_, Or.inl (key _ _ (h.trans p78_flip_bal0.symm))⟩

end Rhone.ADR11
