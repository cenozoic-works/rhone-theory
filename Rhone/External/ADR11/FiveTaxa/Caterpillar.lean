/-
Provenance:
  source: https://github.com/vltanh/lean4-adr11
  commit: 2db7f81359758bc49f52bc13c51f2640f8f2a7fd
  path: ADR11/FiveTaxa/Caterpillar.lean
  license: Apache-2.0
  authors: The-Anh Vu-Le
  bib: vu_le2026_adr11
  declarations: Rhone.ADR11.equation12 <- ADR11.equation12, Rhone.ADR11.table2Basis <-
    ADR11.table2Basis, Rhone.ADR11.tables_cat_bounds <- ADR11.tables_cat_bounds,
    Rhone.ADR11.port_fivetaxa_caterpillar_tables_cat_formulas <- ADR11.tables_cat_formulas,
    Rhone.ADR11.port_fivetaxa_caterpillar_tables_cat_at <- ADR11.tables_cat_at,
    Rhone.ADR11.port_fivetaxa_caterpillar_tables_sum15 <- ADR11.tables_sum15,
    Rhone.ADR11.port_fivetaxa_caterpillar_tables_mem_linearInvariants <-
    ADR11.tables_mem_linearInvariants, Rhone.ADR11.port_fivetaxa_caterpillar_tables_cat_li <-
    ADR11.tables_cat_li, Rhone.ADR11.ex_caterpillar_rows <- ADR11.ex_caterpillar_rows,
    Rhone.ADR11.port_fivetaxa_caterpillar_ex_catS <- ADR11.ex_catS,
    Rhone.ADR11.port_fivetaxa_caterpillar_ex_catS_nonempty <- ADR11.ex_catS_nonempty,
    Rhone.ADR11.port_fivetaxa_caterpillar_ex_catQ <- ADR11.ex_catQ,
    Rhone.ADR11.port_fivetaxa_caterpillar_ex_cat_lemma5 <- ADR11.ex_cat_lemma5,
    Rhone.ADR11.caterpillar_marginalization <- ADR11.caterpillar_marginalization,
    Rhone.ADR11.port_fivetaxa_caterpillar_tables_cat_mem <- ADR11.tables_cat_mem,
    Rhone.ADR11.port_fivetaxa_caterpillar_tables_cat_sums <- ADR11.tables_cat_sums,
    Rhone.ADR11.port_fivetaxa_caterpillar_tables_cat_repr <- ADR11.tables_cat_repr,
    Rhone.ADR11.table2 <- ADR11.table2, Rhone.ADR11.caterpillarClass <- ADR11.caterpillarClass,
    Rhone.ADR11.port_fivetaxa_caterpillar_tables_cat_cls <- ADR11.tables_cat_cls,
    Rhone.ADR11.port_fivetaxa_caterpillar_tables_cat_rep <- ADR11.tables_cat_rep,
    Rhone.ADR11.port_fivetaxa_caterpillar_tables_cat_distinct <- ADR11.tables_cat_distinct,
    Rhone.ADR11.caterpillar_classes <- ADR11.caterpillar_classes, Rhone.ADR11.equation5 <-
    ADR11.equation5, Rhone.ADR11.caterpillarOrder <- ADR11.caterpillarOrder,
    Rhone.ADR11.port_fivetaxa_caterpillar_tables_cat_order <- ADR11.tables_cat_order,
    Rhone.ADR11.equation5_exhaustive <- ADR11.equation5_exhaustive,
    Rhone.ADR11.caterpillar_extremeClasses <- ADR11.caterpillar_extremeClasses
  changes: namespace renamed to Rhone.ADR11; module imports relocated; seven Unicode helper names
    made ASCII; citing docstrings added; tactics restyled;
    private helpers exposed with source-module prefixes
-/
module

public import Rhone.External.ADR11.FiveTaxa.Basic
public import Rhone.External.ADR11.Computation.FiveTaxa
public import Rhone.External.ADR11.FiveTaxa.Explanations

/-! # ADR11 source port -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

@[expose] public section

namespace Rhone.ADR11

open Finset Real

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Caterpillar.lean:31 ADR11.equation12”. -/
theorem equation12 (σ : SpeciesTree (Fin 5)) (hσ : σ.clusters = caterpillar5) :
    let X := exp (-σ.length {0, 1})
    let Y := exp (-σ.length {0, 1, 2})
    let Z := exp (-σ.length {0, 1, 2, 3})
    u σ 1 = 1 - 2 / 3 * X - 2 / 3 * Y + 1 / 3 * X * Y + 1 / 18 * X * Y ^ 3 +
        1 / 90 * X * Y ^ 3 * Z ^ 6 ∧
    u σ 2 = 1 / 3 * Y - 1 / 6 * X * Y - 1 / 9 * X * Y ^ 3 + 1 / 90 * X * Y ^ 3 * Z ^ 6 ∧
    u σ 3 = 1 / 3 * Y - 1 / 6 * X * Y - 1 / 18 * X * Y ^ 3 - 2 / 45 * X * Y ^ 3 * Z ^ 6 ∧
    u σ 4 = 1 / 3 * X - 1 / 3 * X * Y + 1 / 18 * X * Y ^ 3 + 1 / 90 * X * Y ^ 3 * Z ^ 6 ∧
      u σ 13 = u σ 4 ∧
    u σ 5 = 1 / 6 * X * Y - 1 / 9 * X * Y ^ 3 + 1 / 90 * X * Y ^ 3 * Z ^ 6 ∧ u σ 12 = u σ 5 ∧
    u σ 6 = 1 / 6 * X * Y - 1 / 18 * X * Y ^ 3 - 2 / 45 * X * Y ^ 3 * Z ^ 6 ∧ u σ 9 = u σ 6 ∧
    u σ 7 = 1 / 18 * X * Y ^ 3 + 1 / 90 * X * Y ^ 3 * Z ^ 6 ∧ u σ 8 = u σ 7 ∧
      u σ 10 = u σ 7 ∧ u σ 11 = u σ 7 ∧ u σ 14 = u σ 7 ∧ u σ 15 = u σ 7 := by
  have h (i : ℕ) (hi : i ∈ Icc 1 15) :
      u σ i = Computation.evalPoly σ.length (Computation.cat5Poly i) :=
    Computation.u_cat5 σ hσ hi
  dsimp only
  rw [h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide), h 5 (by decide),
    h 6 (by decide), h 7 (by decide), h 8 (by decide), h 9 (by decide), h 10 (by decide),
    h 11 (by decide), h 12 (by decide), h 13 (by decide), h 14 (by decide), h 15 (by decide)]
  simp only [Computation.cat5Poly, Computation.evalPoly_cons, Computation.evalPoly_nil,
    Computation.monoVal_cons, Computation.monoVal_nil, Computation.decC_5_3,
    Computation.decC_5_7, Computation.decC_5_15]
  push_cast
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | trivial | ring

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Caterpillar.lean:59 ADR11.table2Basis”. -/
def table2Basis : Fin 9 → Fin 15 → ℝ :=
  ![ue 14 - ue 15, ue 11 - ue 15, ue 10 - ue 15, ue 8 - ue 15, ue 7 - ue 15, ue 6 - ue 9,
    ue 5 - ue 12, ue 4 - ue 13, ue 2 - ue 3 + ue 9 - ue 12]

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Caterpillar.lean:66 ADR11.tables_cat_bounds”. -/
theorem tables_cat_bounds (σ : SpeciesTree (Fin 5)) (hσ : σ.clusters = caterpillar5) :
    0 < exp (-σ.length {0, 1}) ∧ exp (-σ.length {0, 1}) < 1 ∧
    0 < exp (-σ.length {0, 1, 2}) ∧ exp (-σ.length {0, 1, 2}) < 1 ∧
    0 < exp (-σ.length {0, 1, 2, 3}) ∧ exp (-σ.length {0, 1, 2, 3}) < 1 := by
  have h : ∀ A ∈ caterpillar5, A ≠ univ → exp (-σ.length A) < 1 := fun A hA hne =>
    Real.exp_lt_one_iff.2 (neg_lt_zero.2 (σ.length_pos A (hσ ▸ hA) hne))
  exact ⟨exp_pos _, h _ (by decide) (by decide), exp_pos _, h _ (by decide) (by decide),
    exp_pos _, h _ (by decide) (by decide)⟩

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Caterpillar.lean:76 ADR11.tables_cat_formulas”. -/
theorem port_fivetaxa_caterpillar_tables_cat_formulas (σ : SpeciesTree (Fin 5)) (hσ : σ.clusters =
    caterpillar5) :
    ∃ X Y Z : ℝ, 0 < X ∧ X < 1 ∧ 0 < Y ∧ Y < 1 ∧ 0 < Z ∧ Z < 1 ∧
      u σ 1 = 1 - 2 / 3 * X - 2 / 3 * Y + 1 / 3 * X * Y + 1 / 18 * X * Y ^ 3 +
        1 / 90 * X * Y ^ 3 * Z ^ 6 ∧
      u σ 2 = 1 / 3 * Y - 1 / 6 * X * Y - 1 / 9 * X * Y ^ 3 + 1 / 90 * X * Y ^ 3 * Z ^ 6 ∧
      u σ 3 = 1 / 3 * Y - 1 / 6 * X * Y - 1 / 18 * X * Y ^ 3 - 2 / 45 * X * Y ^ 3 * Z ^ 6 ∧
      u σ 4 = 1 / 3 * X - 1 / 3 * X * Y + 1 / 18 * X * Y ^ 3 + 1 / 90 * X * Y ^ 3 * Z ^ 6 ∧
      u σ 5 = 1 / 6 * X * Y - 1 / 9 * X * Y ^ 3 + 1 / 90 * X * Y ^ 3 * Z ^ 6 ∧
      u σ 6 = 1 / 6 * X * Y - 1 / 18 * X * Y ^ 3 - 2 / 45 * X * Y ^ 3 * Z ^ 6 ∧
      u σ 7 = 1 / 18 * X * Y ^ 3 + 1 / 90 * X * Y ^ 3 * Z ^ 6 := by
  obtain ⟨h1, h2, h3, h4, -, h5, -, h6, -, h7, -⟩ := equation12 σ hσ
  obtain ⟨a, b, c, d, e, f⟩ := tables_cat_bounds σ hσ
  exact ⟨_, _, _, a, b, c, d, e, f, h1, h2, h3, h4, h5, h6, h7⟩

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Caterpillar.lean:91 ADR11.tables_cat_at”. -/
theorem port_fivetaxa_caterpillar_tables_cat_at (X Y Z : ℝ) (hX : 0 < X) (hX1 : X < 1) (hY : 0 <
    Y) (hY1 : Y < 1)
    (hZ : 0 < Z) (hZ1 : Z < 1) :
    ∃ σ : SpeciesTree (Fin 5), σ.clusters = caterpillar5 ∧
      u σ 1 = 1 - 2 / 3 * X - 2 / 3 * Y + 1 / 3 * X * Y + 1 / 18 * X * Y ^ 3 +
        1 / 90 * X * Y ^ 3 * Z ^ 6 ∧
      u σ 2 = 1 / 3 * Y - 1 / 6 * X * Y - 1 / 9 * X * Y ^ 3 + 1 / 90 * X * Y ^ 3 * Z ^ 6 ∧
      u σ 3 = 1 / 3 * Y - 1 / 6 * X * Y - 1 / 18 * X * Y ^ 3 - 2 / 45 * X * Y ^ 3 * Z ^ 6 ∧
      u σ 4 = 1 / 3 * X - 1 / 3 * X * Y + 1 / 18 * X * Y ^ 3 + 1 / 90 * X * Y ^ 3 * Z ^ 6 ∧
      u σ 5 = 1 / 6 * X * Y - 1 / 9 * X * Y ^ 3 + 1 / 90 * X * Y ^ 3 * Z ^ 6 ∧
      u σ 6 = 1 / 6 * X * Y - 1 / 18 * X * Y ^ 3 - 2 / 45 * X * Y ^ 3 * Z ^ 6 ∧
      u σ 7 = 1 / 18 * X * Y ^ 3 + 1 / 90 * X * Y ^ 3 * Z ^ 6 := by
  have e1 : ({0, 1, 2} : Finset (Fin 5)) ≠ {0, 1} := by decide
  have e2 : ({0, 1, 2, 3} : Finset (Fin 5)) ≠ {0, 1} := by decide
  have e3 : ({0, 1, 2, 3} : Finset (Fin 5)) ≠ {0, 1, 2} := by decide
  let σ : SpeciesTree (Fin 5) := SpeciesTree.ofLengths caterpillar5
    (fun A => if A = {0, 1} then -log X else if A = {0, 1, 2} then -log Y else -log Z)
    (by decide) (by decide) (by decide) (by decide) (fun A _ _ _ => by
      split_ifs
      exacts [neg_pos.2 (log_neg hX hX1), neg_pos.2 (log_neg hY hY1),
        neg_pos.2 (log_neg hZ hZ1)])
  have hx : exp (-σ.length {0, 1}) = X := by simp [σ, SpeciesTree.ofLengths, exp_log hX]
  have hy : exp (-σ.length {0, 1, 2}) = Y := by
    simp [σ, SpeciesTree.ofLengths, e1, exp_log hY]
  have hz : exp (-σ.length {0, 1, 2, 3}) = Z := by
    simp [σ, SpeciesTree.ofLengths, e2, e3, exp_log hZ]
  obtain ⟨h1, h2, h3, h4, -, h5, -, h6, -, h7, -⟩ := equation12 σ rfl
  simp only [hx, hy, hz] at h1 h2 h3 h4 h5 h6 h7
  exact ⟨σ, rfl, h1, h2, h3, h4, h5, h6, h7⟩

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Caterpillar.lean:121 ADR11.tables_sum15”. -/
theorem port_fivetaxa_caterpillar_tables_sum15 (c : Fin 15 → ℝ) (σ : SpeciesTree (Fin 5)) :
    ∑ i, c i * uVec σ i = c 0 * u σ 1 + c 1 * u σ 2 + c 2 * u σ 3 + c 3 * u σ 4 + c 4 * u σ 5 +
      c 5 * u σ 6 + c 6 * u σ 7 + c 7 * u σ 8 + c 8 * u σ 9 + c 9 * u σ 10 + c 10 * u σ 11 +
      c 11 * u σ 12 + c 12 * u σ 13 + c 13 * u σ 14 + c 14 * u σ 15 := by
  simp [Fin.sum_univ_succ, uVec]
  ring

/--
Source: vu_le2026_adr11, “ADR11/FiveTaxa/Caterpillar.lean:128 ADR11.tables_mem_linearInvariants”. -/
theorem port_fivetaxa_caterpillar_tables_mem_linearInvariants {H : Finset (Finset (Fin 5))} {c :
    Fin 15 → ℝ} :
    c ∈ linearInvariants H ↔
      ∀ σ : SpeciesTree (Fin 5), σ.clusters = H → ∑ i, c i * uVec σ i = 0 :=
  Iff.rfl

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Caterpillar.lean:135 ADR11.tables_cat_li”. -/
theorem port_fivetaxa_caterpillar_tables_cat_li : LinearIndependent ℝ table2Basis := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h : ∀ k, (∑ i, g i • table2Basis i) k = 0 := fun k => congrFun hg k
  have h13 := h 13
  have h10 := h 10
  have h9 := h 9
  have h7 := h 7
  have h6 := h 6
  have h5 := h 5
  have h4 := h 4
  have h3 := h 3
  have h1 := h 1
  simp [Fin.sum_univ_succ, table2Basis, ue] at h13 h10 h9 h7 h6 h5 h4 h3 h1
  intro i
  fin_cases i <;> assumption

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Caterpillar.lean:163 ADR11.ex_caterpillar_rows”. -/
theorem ex_caterpillar_rows (σ : SpeciesTree (Fin 5)) (hσ : σ.clusters = caterpillar5) :
    u σ 14 = u σ 15 ∧ u σ 11 = u σ 15 ∧ u σ 10 = u σ 15 ∧ u σ 8 = u σ 15 ∧ u σ 7 = u σ 15 ∧
      u σ 6 = u σ 9 ∧ u σ 5 = u σ 12 ∧ u σ 4 = u σ 13 := by
  have ab : ∀ {i j : ℕ}, relabelFamily (Equiv.swap (0 : Fin 5) 1) (T5 i) = T5 j →
      u σ i = u σ j := fun h => ex_u_eq_of_perm σ hσ _ (by decide) (by decide) h
  have near : ∀ {i j : ℕ} (g : Equiv.Perm (Fin 5)), g 4 = 4 → i ∈ Icc 1 15 → j ∈ Icc 1 15 →
      relabelFamily g (T5 i) = T5 j →
      (∀ B ∈ caterpillar5, B ⊂ {4}ᶜ → ∀ P ∈ T5 i, #P = 2 → ¬ P ⊆ B) →
      (∀ B ∈ caterpillar5, B ⊂ {4}ᶜ → ∀ P ∈ T5 j, #P = 2 → ¬ P ⊆ B) → u σ i = u σ j := by
    intro i j g hg hi hj hij hTi hTj
    rw [← hσ] at hTi hTj
    exact ex_u_eq_nearRoot σ (by rw [hσ]; decide) g hg hi hj hij hTi hTj
  exact ⟨near (Equiv.swap 1 2) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide),
    near ((Equiv.swap 1 2).trans (Equiv.swap 0 1)) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide),
    ab (by decide),
    near (Equiv.swap 0 2) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide),
    near ((Equiv.swap 0 2).trans (Equiv.swap 0 1)) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide),
    ab (by decide), ab (by decide), ab (by decide)⟩

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Caterpillar.lean:189 ADR11.ex_catS”. -/
abbrev port_fivetaxa_caterpillar_ex_catS : Finset (Fin 5) := {1, 2, 3, 4}

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Caterpillar.lean:191 ADR11.ex_catS_nonempty”. -/
theorem port_fivetaxa_caterpillar_ex_catS_nonempty : port_fivetaxa_caterpillar_ex_catS.Nonempty :=
    ⟨1, by decide⟩

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Caterpillar.lean:194 ADR11.ex_catQ”. -/
def port_fivetaxa_caterpillar_ex_catQ (A : Finset (Fin 5)) : Finset
    port_fivetaxa_caterpillar_ex_catS := A.subtype (· ∈ port_fivetaxa_caterpillar_ex_catS)

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Caterpillar.lean:199 ADR11.ex_cat_lemma5”. -/
theorem port_fivetaxa_caterpillar_ex_cat_lemma5 (σ : SpeciesTree (Fin 5)) (P : Finset (Fin 5)) (s
    : Finset ℕ)
    (hs : (Icc 1 15).filter (fun i => restrictSplits port_fivetaxa_caterpillar_ex_catS (T5 i) =
      treeOfClusters {port_fivetaxa_caterpillar_ex_catQ P}) = s) :
    (σ.restrict port_fivetaxa_caterpillar_ex_catS
      port_fivetaxa_caterpillar_ex_catS_nonempty).unrootedDist id (treeOfClusters
      {port_fivetaxa_caterpillar_ex_catQ P}) =
      ∑ i ∈ s, u σ i := by
  rw [ex_lemma5_T5, ← sum_filter, hs]

/--
Source: vu_le2026_adr11, “ADR11/FiveTaxa/Caterpillar.lean:218 ADR11.caterpillar_marginalization”. -/
theorem caterpillar_marginalization (σ : SpeciesTree (Fin 5)) (hσ : σ.clusters = caterpillar5) :
    u σ 2 + u σ 6 + u σ 7 + u σ 11 + u σ 14 = u σ 3 + u σ 5 + u σ 8 + u σ 10 + u σ 15 ∧
      u σ 2 - u σ 3 + u σ 9 - u σ 12 = 0 := by
  have hBD := port_fivetaxa_caterpillar_ex_cat_lemma5 σ {1, 3} {2, 6, 7, 11, 14} (by decide +kernel)
  have hBE := port_fivetaxa_caterpillar_ex_cat_lemma5 σ {1, 4} {3, 5, 8, 10, 15} (by decide +kernel)
  have h4 : Fintype.card port_fivetaxa_caterpillar_ex_catS = 4 := by decide
  have hA : port_fivetaxa_caterpillar_ex_catQ {1, 2} ∈ unroot (σ.restrict
    port_fivetaxa_caterpillar_ex_catS port_fivetaxa_caterpillar_ex_catS_nonempty).clusters := by
    change port_fivetaxa_caterpillar_ex_catQ {1, 2} ∈ unroot (restrictClusters
      port_fivetaxa_caterpillar_ex_catS σ.clusters)
    rw [hσ]
    decide +kernel
  have hb : (σ.restrict port_fivetaxa_caterpillar_ex_catS
    port_fivetaxa_caterpillar_ex_catS_nonempty).IsBinary :=
    SpeciesTree.restrict_isBinary (fun A hA h2 => by
      rw [hσ] at hA ⊢
      exact (by decide : ∀ A ∈ caterpillar5, 2 ≤ #A →
        ∃ B ∈ caterpillar5, ∃ C ∈ caterpillar5, Disjoint B C ∧ B ∪ C = A) A hA h2) _ _
  rw [four_unrootedDist_of_ne_of_isBinary h4 _ hb hA (by decide) (by decide) (by decide)
    (by decide)] at hBD hBE
  have hmarg : u σ 2 + u σ 6 + u σ 7 + u σ 11 + u σ 14 =
      u σ 3 + u σ 5 + u σ 8 + u σ 10 + u σ 15 := by
    rw [hBD] at hBE
    simpa [sum_insert, add_assoc] using hBE
  obtain ⟨r14, r11, r10, r8, r7, r6, r5, -⟩ := ex_caterpillar_rows σ hσ
  exact ⟨hmarg, by linarith⟩

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Caterpillar.lean:248 ADR11.tables_cat_mem”. -/
theorem port_fivetaxa_caterpillar_tables_cat_mem (k : Fin 9) : table2Basis k ∈ linearInvariants
    caterpillar5 := by
  rw [port_fivetaxa_caterpillar_tables_mem_linearInvariants]
  intro σ hσ
  obtain ⟨r14, r11, r10, r8, r7, r6, r5, r4⟩ := ex_caterpillar_rows σ hσ
  have r2 := (caterpillar_marginalization σ hσ).2
  rw [port_fivetaxa_caterpillar_tables_sum15]
  fin_cases k <;> simp [table2Basis, ue] <;> linarith

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Caterpillar.lean:260 ADR11.tables_cat_sums”. -/
theorem port_fivetaxa_caterpillar_tables_cat_sums {c : Fin 15 → ℝ} (hc : c ∈ linearInvariants
    caterpillar5) :
    c 0 = 0 ∧ c 1 + c 2 = 0 ∧ c 3 + c 12 = 0 ∧ c 1 + c 4 + c 11 = 0 ∧ c 5 + c 8 - c 1 = 0 ∧
      c 6 + c 7 + c 9 + c 10 + c 13 + c 14 = 0 := by
  rw [port_fivetaxa_caterpillar_tables_mem_linearInvariants] at hc
  have E : ∀ σ : SpeciesTree (Fin 5), σ.clusters = caterpillar5 →
      c 0 * u σ 1 + c 1 * u σ 2 + c 2 * u σ 3 + (c 3 + c 12) * u σ 4 + (c 4 + c 11) * u σ 5 +
        (c 5 + c 8) * u σ 6 + (c 6 + c 7 + c 9 + c 10 + c 13 + c 14) * u σ 7 = 0 := by
    intro σ hσ
    obtain ⟨-, -, -, -, e13, -, e12, -, e9, -, e8, e10, e11, e14, e15⟩ := equation12 σ hσ
    have := hc σ hσ
    rw [port_fivetaxa_caterpillar_tables_sum15, e13, e12, e9, e8, e10, e11, e14, e15] at this
    linear_combination this
  obtain ⟨σ₁, hσ₁, a1, a2, a3, a4, a5, a6, a7⟩ := port_fivetaxa_caterpillar_tables_cat_at (1 / 4)
    (1 / 4) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨σ₂, hσ₂, b1, b2, b3, b4, b5, b6, b7⟩ := port_fivetaxa_caterpillar_tables_cat_at (1 / 2)
    (1 / 4) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨σ₃, hσ₃, d1, d2, d3, d4, d5, d6, d7⟩ := port_fivetaxa_caterpillar_tables_cat_at (1 / 2)
    (1 / 2) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨σ₄, hσ₄, f1, f2, f3, f4, f5, f6, f7⟩ := port_fivetaxa_caterpillar_tables_cat_at (1 / 4)
    (1 / 2) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨σ₅, hσ₅, g1, g2, g3, g4, g5, g6, g7⟩ := port_fivetaxa_caterpillar_tables_cat_at (1 / 2)
    (1 / 2) (1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨σ₆, hσ₆, k1, k2, k3, k4, k5, k6, k7⟩ := port_fivetaxa_caterpillar_tables_cat_at (1 / 2)
    (3 / 4) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have E₁ := E σ₁ hσ₁
  have E₂ := E σ₂ hσ₂
  have E₃ := E σ₃ hσ₃
  have E₄ := E σ₄ hσ₄
  have E₅ := E σ₅ hσ₅
  have E₆ := E σ₆ hσ₆
  rw [a1, a2, a3, a4, a5, a6, a7] at E₁
  rw [b1, b2, b3, b4, b5, b6, b7] at E₂
  rw [d1, d2, d3, d4, d5, d6, d7] at E₃
  rw [f1, f2, f3, f4, f5, f6, f7] at E₄
  rw [g1, g2, g3, g4, g5, g6, g7] at E₅
  rw [k1, k2, k3, k4, k5, k6, k7] at E₆
  norm_num at E₁ E₂ E₃ E₄ E₅ E₆
  clear E hc a1 a2 a3 a4 a5 a6 a7 b1 b2 b3 b4 b5 b6 b7 d1 d2 d3 d4 d5 d6 d7 f1 f2 f3 f4 f5 f6 f7
    g1 g2 g3 g4 g5 g6 g7 k1 k2 k3 k4 k5 k6 k7
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Caterpillar.lean:303 ADR11.tables_cat_repr”. -/
theorem port_fivetaxa_caterpillar_tables_cat_repr {c : Fin 15 → ℝ}
    (h : c 0 = 0 ∧ c 1 + c 2 = 0 ∧ c 3 + c 12 = 0 ∧ c 1 + c 4 + c 11 = 0 ∧ c 5 + c 8 - c 1 = 0 ∧
      c 6 + c 7 + c 9 + c 10 + c 13 + c 14 = 0) :
    ∑ i, ![c 13, c 10, c 9, c 7, c 6, c 5, c 4, c 3, c 1] i • table2Basis i = c := by
  obtain ⟨s1, s2, s4, s5, s6, s7⟩ := h
  funext k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_succ, Fin.sum_univ_zero]
  fin_cases k <;> simp [table2Basis, ue] <;> linarith

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Caterpillar.lean:314 ADR11.table2”. -/
theorem table2 :
    LinearIndependent ℝ table2Basis ∧
      Submodule.span ℝ (Set.range table2Basis) = linearInvariants caterpillar5 := by
  refine ⟨port_fivetaxa_caterpillar_tables_cat_li, le_antisymm ?_ fun c hc => ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact port_fivetaxa_caterpillar_tables_cat_mem k
  · rw [Submodule.mem_span_range_iff_exists_fun]
    exact ⟨_, port_fivetaxa_caterpillar_tables_cat_repr (port_fivetaxa_caterpillar_tables_cat_sums
      hc)⟩

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Caterpillar.lean:326 ADR11.caterpillarClass”. -/
def caterpillarClass : ℕ → ℕ
  | 13 => 4 | 12 => 5 | 9 => 6
  | 8 => 7 | 10 => 7 | 11 => 7 | 14 => 7 | 15 => 7 | i => i

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Caterpillar.lean:332 ADR11.tables_cat_cls”. -/
theorem port_fivetaxa_caterpillar_tables_cat_cls (σ : SpeciesTree (Fin 5)) (hσ : σ.clusters =
    caterpillar5) :
    ∀ k ∈ Icc 1 15, u σ k = u σ (caterpillarClass k) := by
  obtain ⟨r14, r11, r10, r8, r7, r6, r5, r4⟩ := ex_caterpillar_rows σ hσ
  intro k hk
  obtain ⟨hk1, hk2⟩ := mem_Icc.1 hk
  interval_cases k <;> simp only [caterpillarClass] <;> linarith

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Caterpillar.lean:340 ADR11.tables_cat_rep”. -/
theorem port_fivetaxa_caterpillar_tables_cat_rep :
    ∀ k ∈ Icc 1 15, caterpillarClass k ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ) := by
  decide

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Caterpillar.lean:345 ADR11.tables_cat_distinct”. -/
theorem port_fivetaxa_caterpillar_tables_cat_distinct : ∃ σ : SpeciesTree (Fin 5), σ.clusters =
    caterpillar5 ∧
    ∀ a ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ), ∀ b ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ),
      u σ a = u σ b → a = b := by
  obtain ⟨σ, hσ, a1, a2, a3, a4, a5, a6, a7⟩ := port_fivetaxa_caterpillar_tables_cat_at (1 / 4) (1
    / 4) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at a1 a2 a3 a4 a5 a6 a7
  refine ⟨σ, hσ, ?_⟩
  intro a ha b hb e
  simp only [mem_insert, mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | (exfalso; linarith)

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Caterpillar.lean:359 ADR11.caterpillar_classes”. -/
theorem caterpillar_classes (i j : ℕ) (hi : i ∈ Icc 1 15) (hj : j ∈ Icc 1 15) :
    (∀ σ : SpeciesTree (Fin 5), σ.clusters = caterpillar5 → u σ i = u σ j) ↔
      caterpillarClass i = caterpillarClass j := by
  constructor
  · intro h
    obtain ⟨σ, hσ, hd⟩ := port_fivetaxa_caterpillar_tables_cat_distinct
    refine hd _ (port_fivetaxa_caterpillar_tables_cat_rep i hi) _
      (port_fivetaxa_caterpillar_tables_cat_rep j hj) ?_
    rw [← port_fivetaxa_caterpillar_tables_cat_cls σ hσ i hi, ←
      port_fivetaxa_caterpillar_tables_cat_cls σ hσ j hj]
    exact h σ hσ
  · intro h σ hσ
    rw [port_fivetaxa_caterpillar_tables_cat_cls σ hσ i hi,
      port_fivetaxa_caterpillar_tables_cat_cls σ hσ j hj, h]

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Caterpillar.lean:373 ADR11.equation5”. -/
theorem equation5 (σ : SpeciesTree (Fin 5)) (hσ : σ.clusters = caterpillar5) :
    u σ 1 > u σ 2 ∧ u σ 1 > u σ 4 ∧ u σ 2 > u σ 5 ∧ u σ 4 > u σ 5 ∧ u σ 5 > u σ 7 ∧
      u σ 3 > u σ 2 ∧ u σ 3 > u σ 6 ∧ u σ 6 > u σ 5 := by
  obtain ⟨X, Y, Z, hX, hX1, hY, hY1, hZ, hZ1, h1, h2, h3, h4, h5, h6, h7⟩ :=
    port_fivetaxa_caterpillar_tables_cat_formulas σ hσ
  rw [h1, h2, h3, h4, h5, h6, h7]
  have hX' : 0 < 1 - X := by linarith
  have hY' : 0 < 1 - Y := by linarith
  have hY3 : Y ^ 3 < 1 := pow_lt_one₀ hY.le hY1 (by norm_num)
  have hZ6 : Z ^ 6 < 1 := pow_lt_one₀ hZ.le hZ1 (by norm_num)
  have hY2 : 0 < 1 - Y ^ 2 := by nlinarith
  have k1 : 0 < (1 - X) * (4 - 3 * Y - Y ^ 3) := mul_pos hX' (by linarith)
  have k2 : 0 < (1 - Y) ^ 2 * (2 + Y) := by positivity
  have k3 : 0 < (1 - X) * (1 - 2 / 3 * Y) := mul_pos hX' (by linarith)
  have k4 : 0 < Y * (1 - X) := by positivity
  have k5 : 0 < X * ((1 - Y) ^ 2 * (2 + Y)) := by positivity
  have k6 : 0 < X * Y * (1 - Y ^ 2) := by positivity
  have k7 : 0 < X * Y ^ 3 * (1 - Z ^ 6) := mul_pos (by positivity) (by linarith)
  exact ⟨by linarith only [k1, k2], by linarith only [k3], by linarith only [k4],
    by linarith only [k5], by linarith only [k6], by linarith only [k7], by linarith only [k4],
    by linarith only [k7]⟩

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Caterpillar.lean:402 ADR11.caterpillarOrder”. -/
def caterpillarOrder : Finset (ℕ × ℕ) :=
  {(1, 2), (1, 4), (1, 5), (1, 7), (3, 2), (3, 6), (3, 5), (3, 7), (2, 5), (2, 7), (4, 5), (4, 7),
    (6, 5), (6, 7), (5, 7)}

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Caterpillar.lean:409 ADR11.tables_cat_order”. -/
theorem port_fivetaxa_caterpillar_tables_cat_order : ∀ a ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ),
    ∀ b ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ),
      ((∀ σ : SpeciesTree (Fin 5), σ.clusters = caterpillar5 → u σ a > u σ b) ↔
        (a, b) ∈ caterpillarOrder) := by
  obtain ⟨σ₁, hσ₁, a1, a2, a3, a4, a5, a6, a7⟩ := port_fivetaxa_caterpillar_tables_cat_at (1 / 4)
    (1 / 4) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨σ₂, hσ₂, b1, b2, b3, b4, b5, b6, b7⟩ := port_fivetaxa_caterpillar_tables_cat_at (1 / 2)
    (1 / 4) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨σ₃, hσ₃, d1, d2, d3, d4, d5, d6, d7⟩ := port_fivetaxa_caterpillar_tables_cat_at (19 /
    20) (19 / 20) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at a1 a2 a3 a4 a5 a6 a7 b1 b2 b3 b4 b5 b6 b7 d1 d2 d3 d4 d5 d6 d7
  intro a ha b hb
  simp only [mem_insert, mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    constructor <;>
    first
      | (intro _; decide)
      | (intro hm; exact absurd hm (by decide))
      | (intro h; have h₁ := h σ₁ hσ₁; have h₂ := h σ₂ hσ₂; have h₃ := h σ₃ hσ₃; exfalso;
          linarith)
      | (intro _ σ hσ; obtain ⟨_, _, _, _, _, _, _, _⟩ := equation5 σ hσ; linarith)

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Caterpillar.lean:434 ADR11.equation5_exhaustive”. -/
theorem equation5_exhaustive (i j : ℕ) (hi : i ∈ Icc 1 15) (hj : j ∈ Icc 1 15) :
    (∀ σ : SpeciesTree (Fin 5), σ.clusters = caterpillar5 → u σ i > u σ j) ↔
      (caterpillarClass i, caterpillarClass j) ∈ caterpillarOrder := by
  rw [← port_fivetaxa_caterpillar_tables_cat_order _ (port_fivetaxa_caterpillar_tables_cat_rep i
    hi) _ (port_fivetaxa_caterpillar_tables_cat_rep j hj)]
  refine forall_congr' fun σ => imp_congr_right fun hσ => ?_
  rw [← port_fivetaxa_caterpillar_tables_cat_cls σ hσ i hi, ←
    port_fivetaxa_caterpillar_tables_cat_cls σ hσ j hj]

open scoped Classical in
/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Caterpillar.lean:444 ADR11.caterpillar_extremeClasses”.
-/
theorem caterpillar_extremeClasses (σ : SpeciesTree (Fin 5)) (hσ : σ.clusters = caterpillar5) :
    {i ∈ Icc 1 15 | ∀ j ∈ Icc 1 15, u σ i ≤ u σ j} = {7, 8, 10, 11, 14, 15} ∧
    {i ∈ Icc 1 15 | u σ 7 < u σ i ∧ ∀ j ∈ Icc 1 15, u σ 7 < u σ j → u σ i ≤ u σ j} =
      {5, 12} := by
  obtain ⟨h12, h14, h25, h45, h57, h32, h36, h65⟩ := equation5 σ hσ
  obtain ⟨-, -, -, -, e13, -, e12, -, e9, -, e8, e10, e11, e14, e15⟩ := equation12 σ hσ
  have K1 : ∀ j ∈ Icc 1 15, u σ 7 ≤ u σ j := by
    intro j hj
    obtain ⟨hj1, hj2⟩ := mem_Icc.1 hj
    interval_cases j <;> linarith
  have K2 : ∀ j ∈ Icc 1 15, u σ 7 < u σ j → u σ 5 ≤ u σ j := by
    intro j hj hj7
    obtain ⟨hj1, hj2⟩ := mem_Icc.1 hj
    interval_cases j <;> linarith
  refine ⟨?_, ?_⟩
  · ext i
    simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hi, h⟩
      have h7 := h 7 (by simp)
      obtain ⟨hi1, hi2⟩ := mem_Icc.1 hi
      interval_cases i <;> first | (exfalso; linarith) | simp
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;>
        exact ⟨by simp, fun j hj => by linarith [K1 j hj]⟩
  · ext i
    simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hi, hlt, h⟩
      have h5 := h 5 (by simp) h57
      obtain ⟨hi1, hi2⟩ := mem_Icc.1 hi
      interval_cases i <;> first | (exfalso; linarith) | simp
    · rintro (rfl | rfl) <;>
        exact ⟨by simp, by linarith, fun j hj hj7 => by linarith [K2 j hj hj7]⟩

end Rhone.ADR11
