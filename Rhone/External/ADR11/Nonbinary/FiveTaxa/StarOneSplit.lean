/-
Provenance:
  source: https://github.com/vltanh/lean4-adr11
  commit: 2db7f81359758bc49f52bc13c51f2640f8f2a7fd
  path: ADR11/Nonbinary/FiveTaxa/StarOneSplit.lean
  license: Apache-2.0
  authors: The-Anh Vu-Le
  bib: vu_le2026_adr11
  declarations: Rhone.ADR11.ac1_threeCherries <- ADR11.ac1_threeCherries, Rhone.ADR11.ac1_topSix
    <- ADR11.ac1_topSix, Rhone.ADR11.ac1_solveZ <- ADR11.ac1_solveZ, Rhone.ADR11.ac1_fin5 <-
    ADR11.ac1_fin5, Rhone.ADR11.ac1_P3_outgroup <- ADR11.ac1_P3_outgroup,
    Rhone.ADR11.ac1_P7_outgroup <- ADR11.ac1_P7_outgroup, Rhone.ADR11.ac1_P9_distinguished <-
    ADR11.ac1_P9_distinguished, Rhone.ADR11.ac1_P9_outgroup <- ADR11.ac1_P9_outgroup,
    Rhone.ADR11.ac1_P4_P8_rule <- ADR11.ac1_P4_P8_rule, Rhone.ADR11.ac1_topologyZero <-
    ADR11.ac1_topologyZero, Rhone.ADR11.ac1_topologyOne <- ADR11.ac1_topologyOne,
    Rhone.ADR11.ac1_topologyZero_congr <- ADR11.ac1_topologyZero_congr,
    Rhone.ADR11.ac1_topologyOne_congr <- ADR11.ac1_topologyOne_congr,
    Rhone.ADR11.ac1_topologyZero_eq <- ADR11.ac1_topologyZero_eq, Rhone.ADR11.ac1_topologyOne_eq
    <- ADR11.ac1_topologyOne_eq, Rhone.ADR11.ac1_solve_one <- ADR11.ac1_solve_one,
    Rhone.ADR11.ac1_lengths_0_1 <- ADR11.ac1_lengths_0_1, Rhone.ADR11.ac1_lengths_0_2 <-
    ADR11.ac1_lengths_0_2, Rhone.ADR11.ac1_lengths_0_3 <- ADR11.ac1_lengths_0_3,
    Rhone.ADR11.ac1_lengths_0_4 <- ADR11.ac1_lengths_0_4, Rhone.ADR11.ac1_lengths_0_5 <-
    ADR11.ac1_lengths_0_5, Rhone.ADR11.ac1_lengths_1_0 <- ADR11.ac1_lengths_1_0,
    Rhone.ADR11.ac1_lengths_1_1 <- ADR11.ac1_lengths_1_1, Rhone.ADR11.ac1_lengths_1_2 <-
    ADR11.ac1_lengths_1_2, Rhone.ADR11.ac1_lengths_1_3 <- ADR11.ac1_lengths_1_3,
    Rhone.ADR11.ac1_lengths_1_4 <- ADR11.ac1_lengths_1_4, Rhone.ADR11.ac1_lengths_1_5 <-
    ADR11.ac1_lengths_1_5, Rhone.ADR11.ac1_lengths_1_6 <- ADR11.ac1_lengths_1_6,
    Rhone.ADR11.ac1_lengths_1_7 <- ADR11.ac1_lengths_1_7, Rhone.ADR11.ac1_rootings_zero <-
    ADR11.ac1_rootings_zero, Rhone.ADR11.ac1_rootings_one <- ADR11.ac1_rootings_one
  changes: namespace renamed to Rhone.ADR11; module imports relocated; seven Unicode helper names
    made ASCII; citing docstrings added; tactics restyled
-/
module

public import Rhone.External.ADR11.Nonbinary.FiveTaxa.Shapes

/-! # ADR11 source port -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

@[expose] public section

namespace Rhone.ADR11

open Finset Real

/--
Source: vu_le2026_adr11, “ADR11/Nonbinary/FiveTaxa/StarOneSplit.lean:43 ADR11.ac1_threeCherries”. -/
def ac1_threeCherries (D : Finset (Fin 5)) (S : Finset ℕ) : Finset (Fin 5) :=
  univ.filter fun y => ∃ d ∈ D, y ≠ d ∧
    #(S.filter fun i => ({d, y} : Finset (Fin 5)) ∈ cls_cherries (T5 i)) = 3

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/FiveTaxa/StarOneSplit.lean:50 ADR11.ac1_topSix”. -/
noncomputable def ac1_topSix (τ : SpeciesTree (Fin 5)) : Finset ℕ :=
  Icc 1 15 \ (cls_leastClass τ ∪ cls_secondClass τ)

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/FiveTaxa/StarOneSplit.lean:56 ADR11.ac1_solveZ”. -/
noncomputable def ac1_solveZ (τ : SpeciesTree (Fin 5)) : ℝ :=
  √((6 * u τ 4 + 9 * u τ 5) ^ 3 / (15 * u τ 5))

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/FiveTaxa/StarOneSplit.lean:60 ADR11.ac1_fin5”. -/
theorem ac1_fin5 (x : Fin 5) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by
  fin_cases x <;> simp

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/FiveTaxa/StarOneSplit.lean:68 ADR11.ac1_P3_outgroup”.
-/
theorem ac1_P3_outgroup (τ : SpeciesTree (Fin 5)) (x : Fin 5)
    (h : τ.clusters = hierarchyOf {univ.erase x}) :
    #(cls_secondClass τ) = 3 ∧ sh_noCherry (cls_secondClass τ) = {x} := by
  rcases ac1_fin5 x with rfl | rfl | rfl | rfl | rfl
  · rw [(ac1_classes_0_1 τ (h.trans (by decide))).2]; decide
  · rw [(ac1_classes_0_2 τ (h.trans (by decide))).2]; decide
  · rw [(ac1_classes_0_3 τ (h.trans (by decide))).2]; decide
  · rw [(ac1_classes_0_4 τ (h.trans (by decide))).2]; decide
  · rw [(ac1_classes_0_5 τ (h.trans (by decide))).2]; decide

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/FiveTaxa/StarOneSplit.lean:82 ADR11.ac1_P7_outgroup”.
-/
theorem ac1_P7_outgroup (τ : SpeciesTree (Fin 5)) (x : Fin 5)
    (hx : x ∈ ({2, 3, 4} : Finset (Fin 5))) (h : τ.clusters = hierarchyOf {{0, 1}, univ.erase x}) :
    #(cls_mostProbable τ) = 1 ∧ sh_noCherry (cls_mostProbable τ) = {x} := by
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · rw [(ac1_classes_1_5 τ (h.trans (by decide))).2]; decide
  · rw [(ac1_classes_1_6 τ (h.trans (by decide))).2]; decide
  · rw [(ac1_classes_1_7 τ (h.trans (by decide))).2]; decide

/--
Source: vu_le2026_adr11, “ADR11/Nonbinary/FiveTaxa/StarOneSplit.lean:95 ADR11.ac1_P9_distinguished”.
-/
theorem ac1_P9_distinguished (τ : SpeciesTree (Fin 5)) (d o : Fin 5)
    (hdo : d = 1 ∧ o = 0 ∨ d = 0 ∧ o = 1)
    (h : τ.clusters = hierarchyOf {univ \ {d, o}, univ.erase o}) :
    sh_noCherry (cls_secondClass τ) = {d} := by
  rcases hdo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [(ac1_classes_1_3 τ (h.trans (by decide))).2]; decide
  · rw [(ac1_classes_1_4 τ (h.trans (by decide))).2]; decide

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/FiveTaxa/StarOneSplit.lean:106 ADR11.ac1_P9_outgroup”.
-/
theorem ac1_P9_outgroup (τ : SpeciesTree (Fin 5)) (d o : Fin 5)
    (hdo : d = 1 ∧ o = 0 ∨ d = 0 ∧ o = 1)
    (h : τ.clusters = hierarchyOf {univ \ {d, o}, univ.erase o}) :
    #(ac1_topSix τ) = 6 ∧ ac1_threeCherries {d} (ac1_topSix τ) = {o} := by
  rcases hdo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨e1, e2⟩ := ac1_classes_1_3 τ (h.trans (by decide))
    rw [ac1_topSix, e1, e2]; decide
  · obtain ⟨e1, e2⟩ := ac1_classes_1_4 τ (h.trans (by decide))
    rw [ac1_topSix, e1, e2]; decide

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/FiveTaxa/StarOneSplit.lean:121 ADR11.ac1_P4_P8_rule”.
-/
theorem ac1_P4_P8_rule (τ : SpeciesTree (Fin 5)) :
    (τ.clusters = hierarchyOf {{0, 1}, {2, 3, 4}} →
      ac1_solveZ τ = exp (-τ.length {0, 1}) ∧ ac1_solveZ τ < 1) ∧
    (τ.clusters = hierarchyOf {{2, 3, 4}} → ac1_solveZ τ = 1) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨-, -, -, h4, h5, -⟩ := rootingDist5_1_2 τ h
    obtain ⟨z0, z1⟩ := five_exp_bounds τ (A := {0, 1}) (by rw [h]; decide) (by decide)
    obtain ⟨y0, -⟩ := five_exp_bounds τ (A := {2, 3, 4}) (by rw [h]; decide) (by decide)
    have key : (6 * u τ 4 + 9 * u τ 5) ^ 3 / (15 * u τ 5) = exp (-τ.length {0, 1}) ^ 2 := by
      rw [h4, h5]
      have := z0.ne'
      have := y0.ne'
      field_simp
      ring
    have e : ac1_solveZ τ = exp (-τ.length {0, 1}) := by
      rw [ac1_solveZ, key, Real.sqrt_sq z0.le]
    exact ⟨e, e ▸ z1⟩
  · obtain ⟨-, -, -, h4, h5, -⟩ := rootingDist5_1_1 τ h
    obtain ⟨y0, -⟩ := five_exp_bounds τ (A := {2, 3, 4}) (by rw [h]; decide) (by decide)
    have key : (6 * u τ 4 + 9 * u τ 5) ^ 3 / (15 * u τ 5) = 1 := by
      rw [h4, h5]
      have := y0.ne'
      field_simp
      ring
    rw [ac1_solveZ, key, Real.sqrt_one]

/--
Source: vu_le2026_adr11, “ADR11/Nonbinary/FiveTaxa/StarOneSplit.lean:152 ADR11.ac1_topologyZero”. -/
noncomputable def ac1_topologyZero (g : sh_Group) (τ : SpeciesTree (Fin 5)) :
    Finset (Finset (Fin 5)) :=
  match g with
  | .p1 => hierarchyOf ∅
  | .p3 => hierarchyOf {univ \ sh_noCherry (cls_secondClass τ)}
  | _ => ∅

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/FiveTaxa/StarOneSplit.lean:167 ADR11.ac1_topologyOne”.
-/
noncomputable def ac1_topologyOne (g : sh_Group) (τ : SpeciesTree (Fin 5)) :
    Finset (Finset (Fin 5)) :=
  match g with
  | .p2 => hierarchyOf {{0, 1}}
  | .p7 => hierarchyOf {{0, 1}, univ \ sh_noCherry (cls_mostProbable τ)}
  | .p9 => hierarchyOf {univ \ (sh_noCherry (cls_secondClass τ) ∪
        ac1_threeCherries (sh_noCherry (cls_secondClass τ)) (ac1_topSix τ)),
      univ \ ac1_threeCherries (sh_noCherry (cls_secondClass τ)) (ac1_topSix τ)}
  | .p48 => if ac1_solveZ τ < 1 then hierarchyOf {{0, 1}, {2, 3, 4}} else hierarchyOf {{2, 3, 4}}
  | _ => ∅

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/FiveTaxa/StarOneSplit.lean:179
ADR11.ac1_topologyZero_congr”. -/
theorem ac1_topologyZero_congr (g : sh_Group) {τ τ' : SpeciesTree (Fin 5)}
    (h : τ.unrootedDist id = τ'.unrootedDist id) :
    ac1_topologyZero g τ = ac1_topologyZero g τ' := by
  cases g <;> simp only [ac1_topologyZero, cls_secondClass_congr h]

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/FiveTaxa/StarOneSplit.lean:185
ADR11.ac1_topologyOne_congr”. -/
theorem ac1_topologyOne_congr (g : sh_Group) {τ τ' : SpeciesTree (Fin 5)}
    (h : τ.unrootedDist id = τ'.unrootedDist id) : ac1_topologyOne g τ = ac1_topologyOne g τ' := by
  have hZ : ac1_solveZ τ = ac1_solveZ τ' := by
    rw [ac1_solveZ, ac1_solveZ, cls_u_congr h 4, cls_u_congr h 5]
  cases g <;> simp only [ac1_topologyOne, ac1_topSix, cls_leastClass_congr h,
    cls_secondClass_congr h, cls_mostProbable_congr h, hZ]

/--
Source: vu_le2026_adr11, “ADR11/Nonbinary/FiveTaxa/StarOneSplit.lean:194 ADR11.ac1_topologyZero_eq”.
-/
theorem ac1_topologyZero_eq (τ : SpeciesTree (Fin 5)) (hk : unroot τ.clusters = U5 0) :
    ac1_topologyZero (sh_groupOf τ.clusters) τ = τ.clusters := by
  have P3 : ∀ x : Fin 5, τ.clusters = hierarchyOf {univ.erase x} →
      ac1_topologyZero (sh_groupOf τ.clusters) τ = τ.clusters := fun x hx => by
    have hg : sh_groupOf τ.clusters = .p3 := by
      rw [hx]
      rcases ac1_fin5 x with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    rw [hg]
    simp only [ac1_topologyZero]
    rw [(ac1_P3_outgroup τ x hx).2, hx, sdiff_singleton_eq_erase]
  have hR := classify_mem_rootings5 τ 0 (by decide) hk
  simp only [rootings5, mem_insert, mem_singleton] at hR
  rcases hR with h | h | h | h | h | h
  · have hg : sh_groupOf τ.clusters = .p1 := by rw [h]; decide +kernel
    rw [hg, h]
    simp only [ac1_topologyZero]
  · exact P3 0 (h.trans (by decide))
  · exact P3 1 (h.trans (by decide))
  · exact P3 2 (h.trans (by decide))
  · exact P3 3 (h.trans (by decide))
  · exact P3 4 (h.trans (by decide))

/--
Source: vu_le2026_adr11, “ADR11/Nonbinary/FiveTaxa/StarOneSplit.lean:222 ADR11.ac1_topologyOne_eq”.
-/
theorem ac1_topologyOne_eq (τ : SpeciesTree (Fin 5)) (hk : unroot τ.clusters = U5 1) :
    ac1_topologyOne (sh_groupOf τ.clusters) τ = τ.clusters := by
  have P7 : ∀ x ∈ ({2, 3, 4} : Finset (Fin 5)),
      τ.clusters = hierarchyOf {{0, 1}, univ.erase x} →
        ac1_topologyOne (sh_groupOf τ.clusters) τ = τ.clusters := fun x hx h => by
    have hg : sh_groupOf τ.clusters = .p7 := by
      rw [h]
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> decide +kernel
    rw [hg]
    simp only [ac1_topologyOne]
    rw [(ac1_P7_outgroup τ x hx h).2, h, sdiff_singleton_eq_erase]
  have P9 : ∀ d o : Fin 5, d = 1 ∧ o = 0 ∨ d = 0 ∧ o = 1 →
      τ.clusters = hierarchyOf {univ \ {d, o}, univ.erase o} →
        ac1_topologyOne (sh_groupOf τ.clusters) τ = τ.clusters := fun d o hdo h => by
    have hg : sh_groupOf τ.clusters = .p9 := by
      rw [h]
      rcases hdo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide +kernel
    rw [hg]
    simp only [ac1_topologyOne]
    rw [ac1_P9_distinguished τ d o hdo h, (ac1_P9_outgroup τ d o hdo h).2, h,
      sdiff_singleton_eq_erase, ← insert_eq]
  have hR := classify_mem_rootings5 τ 1 (by decide) hk
  simp only [rootings5, mem_insert, mem_singleton] at hR
  rcases hR with h | h | h | h | h | h | h | h
  · have hg : sh_groupOf τ.clusters = .p2 := by rw [h]; decide +kernel
    rw [hg, h]
    simp only [ac1_topologyOne]
  · have hg : sh_groupOf τ.clusters = .p48 := by rw [h]; decide +kernel
    have hZ : ¬ ac1_solveZ τ < 1 := by rw [(ac1_P4_P8_rule τ).2 h]; exact lt_irrefl 1
    rw [hg]
    simp only [ac1_topologyOne]
    rw [ite_eq_right hZ, h]
  · have hg : sh_groupOf τ.clusters = .p48 := by rw [h]; decide +kernel
    rw [hg]
    simp only [ac1_topologyOne]
    rw [ite_eq_left ((ac1_P4_P8_rule τ).1 h).2, h]
  · exact P9 1 0 (Or.inl ⟨rfl, rfl⟩) (h.trans (by decide))
  · exact P9 0 1 (Or.inr ⟨rfl, rfl⟩) (h.trans (by decide))
  · exact P7 2 (by decide) (h.trans (by decide))
  · exact P7 3 (by decide) (h.trans (by decide))
  · exact P7 4 (by decide) (h.trans (by decide))

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/FiveTaxa/StarOneSplit.lean:275 ADR11.ac1_solve_one”.
-/
theorem ac1_solve_one {τ τ' : SpeciesTree (Fin 5)} {C : Finset (Fin 5)} {i n : ℕ} {A B : ℝ}
    (h : τ.clusters = hierarchyOf {C}) (h' : τ'.clusters = hierarchyOf {C}) (hn : n ≠ 0)
    (hA : A ≠ 0) (hu : u τ i = u τ' i) (f : u τ i = A * exp (-τ.length C) ^ n + B)
    (f' : u τ' i = A * exp (-τ'.length C) ^ n + B) : τ.SameRootedMetricTree τ' :=
  five_sameRootedMetricTree_of_lengths h h' fun D hD => by
    rw [mem_singleton.1 hD]
    exact five_length_eq hn hA (hu.symm.trans f) f'

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/FiveTaxa/StarOneSplit.lean:284 ADR11.ac1_lengths_0_1”.
-/
theorem ac1_lengths_0_1 {τ τ' : SpeciesTree (Fin 5)} (hu : ∀ i, u τ i = u τ' i)
    (h : τ.clusters = hierarchyOf {{1, 2, 3, 4}}) (h' : τ'.clusters = hierarchyOf {{1, 2, 3, 4}}) :
    τ.SameRootedMetricTree τ' := by
  obtain ⟨f, -⟩ := rootingDist5_0_1 τ h
  obtain ⟨f', -⟩ := rootingDist5_0_1 τ' h'
  exact ac1_solve_one h h' (by norm_num) (by norm_num) (hu 1) f f'

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/FiveTaxa/StarOneSplit.lean:292 ADR11.ac1_lengths_0_2”.
-/
theorem ac1_lengths_0_2 {τ τ' : SpeciesTree (Fin 5)} (hu : ∀ i, u τ i = u τ' i)
    (h : τ.clusters = hierarchyOf {{0, 2, 3, 4}}) (h' : τ'.clusters = hierarchyOf {{0, 2, 3, 4}}) :
    τ.SameRootedMetricTree τ' := by
  obtain ⟨f, -⟩ := rootingDist5_0_2 τ h
  obtain ⟨f', -⟩ := rootingDist5_0_2 τ' h'
  exact ac1_solve_one h h' (by norm_num) (by norm_num) (hu 1) f f'

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/FiveTaxa/StarOneSplit.lean:300 ADR11.ac1_lengths_0_3”.
-/
theorem ac1_lengths_0_3 {τ τ' : SpeciesTree (Fin 5)} (hu : ∀ i, u τ i = u τ' i)
    (h : τ.clusters = hierarchyOf {{0, 1, 3, 4}}) (h' : τ'.clusters = hierarchyOf {{0, 1, 3, 4}}) :
    τ.SameRootedMetricTree τ' := by
  obtain ⟨-, f, -⟩ := rootingDist5_0_3 τ h
  obtain ⟨-, f', -⟩ := rootingDist5_0_3 τ' h'
  exact ac1_solve_one h h' (by norm_num) (by norm_num) (hu 2) f f'

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/FiveTaxa/StarOneSplit.lean:308 ADR11.ac1_lengths_0_4”.
-/
theorem ac1_lengths_0_4 {τ τ' : SpeciesTree (Fin 5)} (hu : ∀ i, u τ i = u τ' i)
    (h : τ.clusters = hierarchyOf {{0, 1, 2, 4}}) (h' : τ'.clusters = hierarchyOf {{0, 1, 2, 4}}) :
    τ.SameRootedMetricTree τ' := by
  obtain ⟨f, -⟩ := rootingDist5_0_4 τ h
  obtain ⟨f', -⟩ := rootingDist5_0_4 τ' h'
  exact ac1_solve_one h h' (by norm_num) (by norm_num) (hu 1) f f'

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/FiveTaxa/StarOneSplit.lean:316 ADR11.ac1_lengths_0_5”.
-/
theorem ac1_lengths_0_5 {τ τ' : SpeciesTree (Fin 5)} (hu : ∀ i, u τ i = u τ' i)
    (h : τ.clusters = hierarchyOf {{0, 1, 2, 3}}) (h' : τ'.clusters = hierarchyOf {{0, 1, 2, 3}}) :
    τ.SameRootedMetricTree τ' := by
  obtain ⟨f, -⟩ := rootingDist5_0_5 τ h
  obtain ⟨f', -⟩ := rootingDist5_0_5 τ' h'
  exact ac1_solve_one h h' (by norm_num) (by norm_num) (hu 1) f f'

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/FiveTaxa/StarOneSplit.lean:324 ADR11.ac1_lengths_1_0”.
-/
theorem ac1_lengths_1_0 {τ τ' : SpeciesTree (Fin 5)} (hu : ∀ i, u τ i = u τ' i)
    (h : τ.clusters = hierarchyOf {{0, 1}}) (h' : τ'.clusters = hierarchyOf {{0, 1}}) :
    τ.SameRootedMetricTree τ' := by
  obtain ⟨-, -, -, f, -⟩ := rootingDist5_1_0 τ h
  obtain ⟨-, -, -, f', -⟩ := rootingDist5_1_0 τ' h'
  exact ac1_solve_one (n := 1) (A := 1 / 15) (B := 0) h h' one_ne_zero (by norm_num) (hu 4)
    (by rw [f]; ring) (by rw [f']; ring)

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/FiveTaxa/StarOneSplit.lean:333 ADR11.ac1_lengths_1_1”.
-/
theorem ac1_lengths_1_1 {τ τ' : SpeciesTree (Fin 5)} (hu : ∀ i, u τ i = u τ' i)
    (h : τ.clusters = hierarchyOf {{2, 3, 4}}) (h' : τ'.clusters = hierarchyOf {{2, 3, 4}}) :
    τ.SameRootedMetricTree τ' := by
  obtain ⟨-, -, -, -, f, -⟩ := rootingDist5_1_1 τ h
  obtain ⟨-, -, -, -, f', -⟩ := rootingDist5_1_1 τ' h'
  exact ac1_solve_one (n := 3) (A := 1 / 15) (B := 0) h h' (by norm_num) (by norm_num) (hu 5)
    (by rw [f]; ring) (by rw [f']; ring)

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/FiveTaxa/StarOneSplit.lean:343 ADR11.ac1_lengths_1_2”.
-/
theorem ac1_lengths_1_2 {τ τ' : SpeciesTree (Fin 5)} (hu : ∀ i, u τ i = u τ' i)
    (h : τ.clusters = hierarchyOf {{0, 1}, {2, 3, 4}})
    (h' : τ'.clusters = hierarchyOf {{0, 1}, {2, 3, 4}}) : τ.SameRootedMetricTree τ' := by
  have hz : τ.length {0, 1} = τ'.length {0, 1} := by
    have e : ac1_solveZ τ = ac1_solveZ τ' := by rw [ac1_solveZ, ac1_solveZ, hu 4, hu 5]
    rw [((ac1_P4_P8_rule τ).1 h).1, ((ac1_P4_P8_rule τ').1 h').1] at e
    exact neg_inj.1 (Real.exp_injective e)
  obtain ⟨-, -, -, -, f, -⟩ := rootingDist5_1_2 τ h
  obtain ⟨-, -, -, -, f', -⟩ := rootingDist5_1_2 τ' h'
  have hy : τ.length {2, 3, 4} = τ'.length {2, 3, 4} :=
    five_length_eq (n := 3) (v := u τ' 5) (A := 1 / 15 * exp (-τ'.length {0, 1})) (B := 0)
      (by norm_num) (by positivity) (by rw [← hu 5, f, hz]; ring) (by rw [f']; ring)
  refine five_sameRootedMetricTree_of_lengths h h' ?_
  simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
  exact ⟨hz, hy⟩

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/FiveTaxa/StarOneSplit.lean:361 ADR11.ac1_lengths_1_3”.
-/
theorem ac1_lengths_1_3 {τ τ' : SpeciesTree (Fin 5)} (hu : ∀ i, u τ i = u τ' i)
    (h : τ.clusters = hierarchyOf {{2, 3, 4}, {1, 2, 3, 4}})
    (h' : τ'.clusters = hierarchyOf {{2, 3, 4}, {1, 2, 3, 4}}) : τ.SameRootedMetricTree τ' := by
  obtain ⟨f1, -, -, -, f5, -⟩ := rootingDist5_1_3 τ h
  obtain ⟨f1', -, -, -, f5', -⟩ := rootingDist5_1_3 τ' h'
  have hy : τ.length {2, 3, 4} = τ'.length {2, 3, 4} :=
    five_length_eq (n := 1) (v := u τ' 1 - u τ' 5) (A := -1 / 3) (B := 1 / 3) one_ne_zero
      (by norm_num) (by rw [← hu 1, ← hu 5, f1, f5]; ring) (by rw [f1', f5']; ring)
  have hz : τ.length {1, 2, 3, 4} = τ'.length {1, 2, 3, 4} :=
    five_length_eq (n := 6) (v := u τ' 5) (A := 1 / 90 * exp (-τ'.length {2, 3, 4}) ^ 3)
      (B := 1 / 18 * exp (-τ'.length {2, 3, 4}) ^ 3) (by norm_num) (by positivity)
      (by rw [← hu 5, f5, hy]) (by rw [f5'])
  refine five_sameRootedMetricTree_of_lengths h h' ?_
  simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
  exact ⟨hy, hz⟩

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/FiveTaxa/StarOneSplit.lean:379 ADR11.ac1_lengths_1_4”.
-/
theorem ac1_lengths_1_4 {τ τ' : SpeciesTree (Fin 5)} (hu : ∀ i, u τ i = u τ' i)
    (h : τ.clusters = hierarchyOf {{2, 3, 4}, {0, 2, 3, 4}})
    (h' : τ'.clusters = hierarchyOf {{2, 3, 4}, {0, 2, 3, 4}}) : τ.SameRootedMetricTree τ' := by
  obtain ⟨f1, -, -, -, f5, -⟩ := rootingDist5_1_4 τ h
  obtain ⟨f1', -, -, -, f5', -⟩ := rootingDist5_1_4 τ' h'
  have hy : τ.length {2, 3, 4} = τ'.length {2, 3, 4} :=
    five_length_eq (n := 1) (v := u τ' 1 - u τ' 5) (A := -1 / 3) (B := 1 / 3) one_ne_zero
      (by norm_num) (by rw [← hu 1, ← hu 5, f1, f5]; ring) (by rw [f1', f5']; ring)
  have hz : τ.length {0, 2, 3, 4} = τ'.length {0, 2, 3, 4} :=
    five_length_eq (n := 6) (v := u τ' 5) (A := 1 / 90 * exp (-τ'.length {2, 3, 4}) ^ 3)
      (B := 1 / 18 * exp (-τ'.length {2, 3, 4}) ^ 3) (by norm_num) (by positivity)
      (by rw [← hu 5, f5, hy]) (by rw [f5'])
  refine five_sameRootedMetricTree_of_lengths h h' ?_
  simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
  exact ⟨hy, hz⟩

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/FiveTaxa/StarOneSplit.lean:397 ADR11.ac1_lengths_1_5”.
-/
theorem ac1_lengths_1_5 {τ τ' : SpeciesTree (Fin 5)} (hu : ∀ i, u τ i = u τ' i)
    (h : τ.clusters = hierarchyOf {{0, 1}, {0, 1, 3, 4}})
    (h' : τ'.clusters = hierarchyOf {{0, 1}, {0, 1, 3, 4}}) : τ.SameRootedMetricTree τ' := by
  obtain ⟨-, -, -, f4, -, -, -, f8, -⟩ := rootingDist5_1_5 τ h
  obtain ⟨-, -, -, f4', -, -, -, f8', -⟩ := rootingDist5_1_5 τ' h'
  have hx : τ.length {0, 1} = τ'.length {0, 1} :=
    five_length_eq (n := 1) (v := u τ' 8 + 4 * u τ' 4) (A := 1 / 3) (B := 0) one_ne_zero
      (by norm_num) (by rw [← hu 8, ← hu 4, f8, f4]; ring) (by rw [f8', f4']; ring)
  have hz : τ.length {0, 1, 3, 4} = τ'.length {0, 1, 3, 4} :=
    five_length_eq (n := 6) (v := u τ' 4) (A := 1 / 90 * exp (-τ'.length {0, 1}))
      (B := 1 / 18 * exp (-τ'.length {0, 1})) (by norm_num) (by positivity)
      (by rw [← hu 4, f4, hx]) (by rw [f4'])
  refine five_sameRootedMetricTree_of_lengths h h' ?_
  simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
  exact ⟨hx, hz⟩

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/FiveTaxa/StarOneSplit.lean:415 ADR11.ac1_lengths_1_6”.
-/
theorem ac1_lengths_1_6 {τ τ' : SpeciesTree (Fin 5)} (hu : ∀ i, u τ i = u τ' i)
    (h : τ.clusters = hierarchyOf {{0, 1}, {0, 1, 2, 4}})
    (h' : τ'.clusters = hierarchyOf {{0, 1}, {0, 1, 2, 4}}) : τ.SameRootedMetricTree τ' := by
  obtain ⟨-, -, -, f4, f5, -⟩ := rootingDist5_1_6 τ h
  obtain ⟨-, -, -, f4', f5', -⟩ := rootingDist5_1_6 τ' h'
  have hx : τ.length {0, 1} = τ'.length {0, 1} :=
    five_length_eq (n := 1) (v := u τ' 5 + 4 * u τ' 4) (A := 1 / 3) (B := 0) one_ne_zero
      (by norm_num) (by rw [← hu 5, ← hu 4, f5, f4]; ring) (by rw [f5', f4']; ring)
  have hz : τ.length {0, 1, 2, 4} = τ'.length {0, 1, 2, 4} :=
    five_length_eq (n := 6) (v := u τ' 4) (A := 1 / 90 * exp (-τ'.length {0, 1}))
      (B := 1 / 18 * exp (-τ'.length {0, 1})) (by norm_num) (by positivity)
      (by rw [← hu 4, f4, hx]) (by rw [f4'])
  refine five_sameRootedMetricTree_of_lengths h h' ?_
  simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
  exact ⟨hx, hz⟩

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/FiveTaxa/StarOneSplit.lean:433 ADR11.ac1_lengths_1_7”.
-/
theorem ac1_lengths_1_7 {τ τ' : SpeciesTree (Fin 5)} (hu : ∀ i, u τ i = u τ' i)
    (h : τ.clusters = hierarchyOf {{0, 1}, {0, 1, 2, 3}})
    (h' : τ'.clusters = hierarchyOf {{0, 1}, {0, 1, 2, 3}}) : τ.SameRootedMetricTree τ' := by
  obtain ⟨-, -, -, f4, -, f6, -⟩ := rootingDist5_1_7 τ h
  obtain ⟨-, -, -, f4', -, f6', -⟩ := rootingDist5_1_7 τ' h'
  have hx : τ.length {0, 1} = τ'.length {0, 1} :=
    five_length_eq (n := 1) (v := u τ' 6 + 4 * u τ' 4) (A := 1 / 3) (B := 0) one_ne_zero
      (by norm_num) (by rw [← hu 6, ← hu 4, f6, f4]; ring) (by rw [f6', f4']; ring)
  have hz : τ.length {0, 1, 2, 3} = τ'.length {0, 1, 2, 3} :=
    five_length_eq (n := 6) (v := u τ' 4) (A := 1 / 90 * exp (-τ'.length {0, 1}))
      (B := 1 / 18 * exp (-τ'.length {0, 1})) (by norm_num) (by positivity)
      (by rw [← hu 4, f4, hx]) (by rw [f4'])
  refine five_sameRootedMetricTree_of_lengths h h' ?_
  simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
  exact ⟨hx, hz⟩

/--
Source: vu_le2026_adr11, “ADR11/Nonbinary/FiveTaxa/StarOneSplit.lean:457 ADR11.ac1_rootings_zero”.
-/
theorem ac1_rootings_zero (τ τ' : SpeciesTree (Fin 5)) (hk : unroot τ.clusters = U5 0)
    (hk' : unroot τ'.clusters = U5 0) (hg : sh_groupOf τ.clusters = sh_groupOf τ'.clusters)
    (h : τ.unrootedDist id = τ'.unrootedDist id) : τ.SameRootedMetricTree τ' := by
  have hc : τ.clusters = τ'.clusters := by
    rw [← ac1_topologyZero_eq τ hk, ← ac1_topologyZero_eq τ' hk', hg, ac1_topologyZero_congr _ h]
  have hu := cls_u_congr h
  have hR := classify_mem_rootings5 τ 0 (by decide) hk
  simp only [rootings5, mem_insert, mem_singleton] at hR
  rcases hR with h0 | h0 | h0 | h0 | h0 | h0
  · exact five_sameRootedMetricTree_of_lengths h0 (hc.symm.trans h0) (by simp)
  · exact ac1_lengths_0_1 hu h0 (hc.symm.trans h0)
  · exact ac1_lengths_0_2 hu h0 (hc.symm.trans h0)
  · exact ac1_lengths_0_3 hu h0 (hc.symm.trans h0)
  · exact ac1_lengths_0_4 hu h0 (hc.symm.trans h0)
  · exact ac1_lengths_0_5 hu h0 (hc.symm.trans h0)

/--
Source: vu_le2026_adr11, “ADR11/Nonbinary/FiveTaxa/StarOneSplit.lean:482 ADR11.ac1_rootings_one”. -/
theorem ac1_rootings_one (τ τ' : SpeciesTree (Fin 5)) (hk : unroot τ.clusters = U5 1)
    (hk' : unroot τ'.clusters = U5 1) (hg : sh_groupOf τ.clusters = sh_groupOf τ'.clusters)
    (h : τ.unrootedDist id = τ'.unrootedDist id) : τ.SameRootedMetricTree τ' := by
  have hc : τ.clusters = τ'.clusters := by
    rw [← ac1_topologyOne_eq τ hk, ← ac1_topologyOne_eq τ' hk', hg, ac1_topologyOne_congr _ h]
  have hu := cls_u_congr h
  have hR := classify_mem_rootings5 τ 1 (by decide) hk
  simp only [rootings5, mem_insert, mem_singleton] at hR
  rcases hR with h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0
  · exact ac1_lengths_1_0 hu h0 (hc.symm.trans h0)
  · exact ac1_lengths_1_1 hu h0 (hc.symm.trans h0)
  · exact ac1_lengths_1_2 hu h0 (hc.symm.trans h0)
  · exact ac1_lengths_1_3 hu h0 (hc.symm.trans h0)
  · exact ac1_lengths_1_4 hu h0 (hc.symm.trans h0)
  · exact ac1_lengths_1_5 hu h0 (hc.symm.trans h0)
  · exact ac1_lengths_1_6 hu h0 (hc.symm.trans h0)
  · exact ac1_lengths_1_7 hu h0 (hc.symm.trans h0)

end Rhone.ADR11
