/-
Provenance:
  source: https://github.com/vltanh/lean4-adr11
  commit: 2db7f81359758bc49f52bc13c51f2640f8f2a7fd
  path: ADR11/FiveTaxa/Balanced.lean
  license: Apache-2.0
  authors: The-Anh Vu-Le
  bib: vu_le2026_adr11
  declarations: Rhone.ADR11.equation11 <- ADR11.equation11, Rhone.ADR11.tables_bal_bounds <-
    ADR11.tables_bal_bounds, Rhone.ADR11.port_fivetaxa_balanced_tables_bal_formulas <-
    ADR11.tables_bal_formulas, Rhone.ADR11.port_fivetaxa_balanced_tables_bal_at <-
    ADR11.tables_bal_at, Rhone.ADR11.port_fivetaxa_balanced_tables_bal_distinct <-
    ADR11.tables_bal_distinct, Rhone.ADR11.port_fivetaxa_balanced_tables_sum15 <-
    ADR11.tables_sum15, Rhone.ADR11.port_fivetaxa_balanced_tables_mem_linearInvariants <-
    ADR11.tables_mem_linearInvariants, Rhone.ADR11.table1Basis <- ADR11.table1Basis,
    Rhone.ADR11.port_fivetaxa_balanced_tables_bal_li <- ADR11.tables_bal_li,
    Rhone.ADR11.ex_balanced_rows <- ADR11.ex_balanced_rows,
    Rhone.ADR11.port_fivetaxa_balanced_tables_bal_mem <- ADR11.tables_bal_mem,
    Rhone.ADR11.port_fivetaxa_balanced_tables_bal_sums <- ADR11.tables_bal_sums,
    Rhone.ADR11.port_fivetaxa_balanced_tables_bal_repr <- ADR11.tables_bal_repr,
    Rhone.ADR11.table1 <- ADR11.table1, Rhone.ADR11.balancedClass <- ADR11.balancedClass,
    Rhone.ADR11.port_fivetaxa_balanced_tables_bal_cls <- ADR11.tables_bal_cls,
    Rhone.ADR11.port_fivetaxa_balanced_tables_bal_rep <- ADR11.tables_bal_rep,
    Rhone.ADR11.balanced_classes <- ADR11.balanced_classes, Rhone.ADR11.equation4 <-
    ADR11.equation4, Rhone.ADR11.balancedOrder <- ADR11.balancedOrder,
    Rhone.ADR11.port_fivetaxa_balanced_tables_bal_order <- ADR11.tables_bal_order,
    Rhone.ADR11.equation4_exhaustive <- ADR11.equation4_exhaustive,
    Rhone.ADR11.balanced_extremeClasses <- ADR11.balanced_extremeClasses,
    Rhone.ADR11.balanced_degenerate <- ADR11.balanced_degenerate
  changes: namespace renamed to Rhone.ADR11; module imports relocated; seven Unicode helper names
    made ASCII; citing docstrings added; tactics restyled;
    private theorem helpers exposed with source-module prefixes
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

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Balanced.lean:29 ADR11.equation11”. -/
theorem equation11 (σ : SpeciesTree (Fin 5)) (hσ : σ.clusters = balanced5) :
    let X := exp (-σ.length {0, 1})
    let Y := exp (-σ.length {0, 1, 2})
    let Z := exp (-σ.length {3, 4})
    u σ 1 = 1 - 2 / 3 * X - 2 / 3 * Y * Z + 1 / 3 * X * Y * Z + 1 / 15 * X * Y ^ 3 * Z ∧
    u σ 2 = 1 / 3 * Y * Z - 1 / 6 * X * Y * Z - 1 / 10 * X * Y ^ 3 * Z ∧ u σ 3 = u σ 2 ∧
    u σ 4 = 1 / 3 * X - 1 / 3 * X * Y * Z + 1 / 15 * X * Y ^ 3 * Z ∧ u σ 13 = u σ 4 ∧
    u σ 5 = 1 / 6 * X * Y * Z - 1 / 10 * X * Y ^ 3 * Z ∧ u σ 6 = u σ 5 ∧ u σ 9 = u σ 5 ∧
      u σ 12 = u σ 5 ∧
    u σ 7 = 1 / 15 * X * Y ^ 3 * Z ∧ u σ 8 = u σ 7 ∧ u σ 10 = u σ 7 ∧ u σ 11 = u σ 7 ∧
      u σ 14 = u σ 7 ∧ u σ 15 = u σ 7 := by
  have h (i : ℕ) (hi : i ∈ Icc 1 15) :
      u σ i = Computation.evalPoly σ.length (Computation.bal5Poly i) :=
    Computation.u_bal5 σ hσ hi
  dsimp only
  rw [h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide), h 5 (by decide),
    h 6 (by decide), h 7 (by decide), h 8 (by decide), h 9 (by decide), h 10 (by decide),
    h 11 (by decide), h 12 (by decide), h 13 (by decide), h 14 (by decide), h 15 (by decide)]
  simp only [Computation.bal5Poly, Computation.evalPoly_cons, Computation.evalPoly_nil,
    Computation.monoVal_cons, Computation.monoVal_nil, Computation.decC_5_3,
    Computation.decC_5_7, Computation.decC_5_24]
  push_cast
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | trivial | ring

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Balanced.lean:56 ADR11.tables_bal_bounds”. -/
theorem tables_bal_bounds (σ : SpeciesTree (Fin 5)) (hσ : σ.clusters = balanced5) :
    0 < exp (-σ.length {0, 1}) ∧ exp (-σ.length {0, 1}) < 1 ∧
    0 < exp (-σ.length {0, 1, 2}) ∧ exp (-σ.length {0, 1, 2}) < 1 ∧
    0 < exp (-σ.length {3, 4}) ∧ exp (-σ.length {3, 4}) < 1 := by
  have h : ∀ A ∈ balanced5, A ≠ univ → exp (-σ.length A) < 1 := fun A hA hne =>
    Real.exp_lt_one_iff.2 (neg_lt_zero.2 (σ.length_pos A (hσ ▸ hA) hne))
  exact ⟨exp_pos _, h _ (by decide) (by decide), exp_pos _, h _ (by decide) (by decide),
    exp_pos _, h _ (by decide) (by decide)⟩

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Balanced.lean:66 ADR11.tables_bal_formulas”. -/
theorem port_fivetaxa_balanced_tables_bal_formulas (σ : SpeciesTree (Fin 5)) (hσ : σ.clusters =
    balanced5) :
    ∃ X Y Z : ℝ, 0 < X ∧ X < 1 ∧ 0 < Y ∧ Y < 1 ∧ 0 < Z ∧ Z < 1 ∧
      u σ 1 = 1 - 2 / 3 * X - 2 / 3 * Y * Z + 1 / 3 * X * Y * Z + 1 / 15 * X * Y ^ 3 * Z ∧
      u σ 2 = 1 / 3 * Y * Z - 1 / 6 * X * Y * Z - 1 / 10 * X * Y ^ 3 * Z ∧
      u σ 4 = 1 / 3 * X - 1 / 3 * X * Y * Z + 1 / 15 * X * Y ^ 3 * Z ∧
      u σ 5 = 1 / 6 * X * Y * Z - 1 / 10 * X * Y ^ 3 * Z ∧
      u σ 7 = 1 / 15 * X * Y ^ 3 * Z := by
  obtain ⟨h1, h2, -, h4, -, h5, -, -, -, h7, -⟩ := equation11 σ hσ
  obtain ⟨a, b, c, d, e, f⟩ := tables_bal_bounds σ hσ
  exact ⟨_, _, _, a, b, c, d, e, f, h1, h2, h4, h5, h7⟩

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Balanced.lean:78 ADR11.tables_bal_at”. -/
theorem port_fivetaxa_balanced_tables_bal_at (X Y Z : ℝ) (hX : 0 < X) (hX1 : X < 1) (hY : 0 < Y)
    (hY1 : Y < 1)
    (hZ : 0 < Z) (hZ1 : Z < 1) :
    ∃ σ : SpeciesTree (Fin 5), σ.clusters = balanced5 ∧
      u σ 1 = 1 - 2 / 3 * X - 2 / 3 * Y * Z + 1 / 3 * X * Y * Z + 1 / 15 * X * Y ^ 3 * Z ∧
      u σ 2 = 1 / 3 * Y * Z - 1 / 6 * X * Y * Z - 1 / 10 * X * Y ^ 3 * Z ∧
      u σ 4 = 1 / 3 * X - 1 / 3 * X * Y * Z + 1 / 15 * X * Y ^ 3 * Z ∧
      u σ 5 = 1 / 6 * X * Y * Z - 1 / 10 * X * Y ^ 3 * Z ∧
      u σ 7 = 1 / 15 * X * Y ^ 3 * Z := by
  have e1 : ({0, 1, 2} : Finset (Fin 5)) ≠ {0, 1} := by decide
  have e2 : ({3, 4} : Finset (Fin 5)) ≠ {0, 1} := by decide
  have e3 : ({3, 4} : Finset (Fin 5)) ≠ {0, 1, 2} := by decide
  let σ : SpeciesTree (Fin 5) := SpeciesTree.ofLengths balanced5
    (fun A => if A = {0, 1} then -log X else if A = {0, 1, 2} then -log Y else -log Z)
    (by decide) (by decide) (by decide) (by decide) (fun A _ _ _ => by
      split_ifs
      exacts [neg_pos.2 (log_neg hX hX1), neg_pos.2 (log_neg hY hY1),
        neg_pos.2 (log_neg hZ hZ1)])
  have hx : exp (-σ.length {0, 1}) = X := by simp [σ, SpeciesTree.ofLengths, exp_log hX]
  have hy : exp (-σ.length {0, 1, 2}) = Y := by
    simp [σ, SpeciesTree.ofLengths, e1, exp_log hY]
  have hz : exp (-σ.length {3, 4}) = Z := by
    simp [σ, SpeciesTree.ofLengths, e2, e3, exp_log hZ]
  obtain ⟨h1, h2, -, h4, -, h5, -, -, -, h7, -⟩ := equation11 σ rfl
  simp only [hx, hy, hz] at h1 h2 h4 h5 h7
  exact ⟨σ, rfl, h1, h2, h4, h5, h7⟩

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Balanced.lean:105 ADR11.tables_bal_distinct”. -/
theorem port_fivetaxa_balanced_tables_bal_distinct : ∃ σ : SpeciesTree (Fin 5), σ.clusters =
    balanced5 ∧
    ∀ a ∈ ({1, 2, 4, 5, 7} : Finset ℕ), ∀ b ∈ ({1, 2, 4, 5, 7} : Finset ℕ),
      u σ a = u σ b → a = b := by
  obtain ⟨σ, hσ, a1, a2, a4, a5, a7⟩ := port_fivetaxa_balanced_tables_bal_at (1 / 4) (1 / 4) (1 /
    2) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at a1 a2 a4 a5 a7
  refine ⟨σ, hσ, ?_⟩
  intro a ha b hb e
  simp only [mem_insert, mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | (exfalso; linarith)

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Balanced.lean:118 ADR11.tables_sum15”. -/
theorem port_fivetaxa_balanced_tables_sum15 (c : Fin 15 → ℝ) (σ : SpeciesTree (Fin 5)) :
    ∑ i, c i * uVec σ i = c 0 * u σ 1 + c 1 * u σ 2 + c 2 * u σ 3 + c 3 * u σ 4 + c 4 * u σ 5 +
      c 5 * u σ 6 + c 6 * u σ 7 + c 7 * u σ 8 + c 8 * u σ 9 + c 9 * u σ 10 + c 10 * u σ 11 +
      c 11 * u σ 12 + c 12 * u σ 13 + c 13 * u σ 14 + c 14 * u σ 15 := by
  simp [Fin.sum_univ_succ, uVec]
  ring

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Balanced.lean:125 ADR11.tables_mem_linearInvariants”.
-/
theorem port_fivetaxa_balanced_tables_mem_linearInvariants {H : Finset (Finset (Fin 5))} {c : Fin
    15 → ℝ} :
    c ∈ linearInvariants H ↔
      ∀ σ : SpeciesTree (Fin 5), σ.clusters = H → ∑ i, c i * uVec σ i = 0 :=
  Iff.rfl

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Balanced.lean:131 ADR11.table1Basis”. -/
def table1Basis : Fin 10 → Fin 15 → ℝ :=
  ![ue 14 - ue 15, ue 11 - ue 15, ue 10 - ue 15, ue 9 - ue 12, ue 8 - ue 15, ue 7 - ue 15,
    ue 6 - ue 12, ue 5 - ue 12, ue 4 - ue 13, ue 2 - ue 3]

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Balanced.lean:137 ADR11.tables_bal_li”. -/
theorem port_fivetaxa_balanced_tables_bal_li : LinearIndependent ℝ table1Basis := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h : ∀ k, (∑ i, g i • table1Basis i) k = 0 := fun k => congrFun hg k
  have h13 := h 13
  have h10 := h 10
  have h9 := h 9
  have h8 := h 8
  have h7 := h 7
  have h6 := h 6
  have h5 := h 5
  have h4 := h 4
  have h3 := h 3
  have h1 := h 1
  simp [Fin.sum_univ_succ, table1Basis, ue] at h13 h10 h9 h8 h7 h6 h5 h4 h3 h1
  intro i
  fin_cases i <;> assumption

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Balanced.lean:165 ADR11.ex_balanced_rows”. -/
theorem ex_balanced_rows (σ : SpeciesTree (Fin 5)) (hσ : σ.clusters = balanced5) :
    u σ 14 = u σ 15 ∧ u σ 11 = u σ 15 ∧ u σ 10 = u σ 15 ∧ u σ 9 = u σ 12 ∧ u σ 8 = u σ 15 ∧
      u σ 7 = u σ 15 ∧ u σ 6 = u σ 12 ∧ u σ 5 = u σ 12 ∧ u σ 4 = u σ 13 ∧ u σ 2 = u σ 3 := by
  have ab : ∀ {i j : ℕ}, relabelFamily (Equiv.swap (0 : Fin 5) 1) (T5 i) = T5 j →
      u σ i = u σ j := fun h => ex_u_eq_of_perm σ hσ _ (by decide) (by decide) h
  have de : ∀ {i j : ℕ}, relabelFamily (Equiv.swap (3 : Fin 5) 4) (T5 i) = T5 j →
      u σ i = u σ j := fun h => ex_u_eq_of_perm σ hσ _ (by decide) (by decide) h
  have abde : ∀ {i j : ℕ},
      relabelFamily ((Equiv.swap (0 : Fin 5) 1).trans (Equiv.swap 3 4)) (T5 i) = T5 j →
      u σ i = u σ j := fun h => ex_u_eq_of_perm σ hσ _ (by decide) (by decide) h
  have root : ∀ {i j : ℕ}, i ∈ Icc 1 15 → j ∈ Icc 1 15 →
      (∀ B ∈ balanced5, B ≠ univ → ∀ P ∈ T5 i, #P = 2 → ¬ P ⊆ B) →
      (∀ B ∈ balanced5, B ≠ univ → ∀ P ∈ T5 j, #P = 2 → ¬ P ⊆ B) → u σ i = u σ j := by
    intro i j hi hj hTi hTj
    rw [← hσ] at hTi hTj
    exact ex_u_eq_aboveRoot σ hi hj hTi hTj
  exact ⟨de (by decide), root (by decide) (by decide) (by decide) (by decide), ab (by decide),
    de (by decide), root (by decide) (by decide) (by decide) (by decide), abde (by decide),
    abde (by decide), ab (by decide), ab (by decide), de (by decide)⟩

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Balanced.lean:189 ADR11.tables_bal_mem”. -/
theorem port_fivetaxa_balanced_tables_bal_mem (k : Fin 10) : table1Basis k ∈ linearInvariants
    balanced5 := by
  rw [port_fivetaxa_balanced_tables_mem_linearInvariants]
  intro σ hσ
  obtain ⟨r14, r11, r10, r9, r8, r7, r6, r5, r4, r2⟩ := ex_balanced_rows σ hσ
  rw [port_fivetaxa_balanced_tables_sum15]
  fin_cases k <;> simp [table1Basis, ue] <;> linarith

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Balanced.lean:200 ADR11.tables_bal_sums”. -/
theorem port_fivetaxa_balanced_tables_bal_sums {c : Fin 15 → ℝ} (hc : c ∈ linearInvariants
    balanced5) :
    c 0 = 0 ∧ c 1 + c 2 = 0 ∧ c 3 + c 12 = 0 ∧ c 4 + c 5 + c 8 + c 11 = 0 ∧
      c 6 + c 7 + c 9 + c 10 + c 13 + c 14 = 0 := by
  rw [port_fivetaxa_balanced_tables_mem_linearInvariants] at hc
  have E : ∀ σ : SpeciesTree (Fin 5), σ.clusters = balanced5 →
      c 0 * u σ 1 + (c 1 + c 2) * u σ 2 + (c 3 + c 12) * u σ 4 +
        (c 4 + c 5 + c 8 + c 11) * u σ 5 + (c 6 + c 7 + c 9 + c 10 + c 13 + c 14) * u σ 7 =
          0 := by
    intro σ hσ
    obtain ⟨-, -, e3, -, e13, -, e6, e9, e12, -, e8, e10, e11, e14, e15⟩ := equation11 σ hσ
    have := hc σ hσ
    rw [port_fivetaxa_balanced_tables_sum15, e3, e13, e6, e9, e12, e8, e10, e11, e14, e15] at this
    linear_combination this
  obtain ⟨σ₁, hσ₁, a1, a2, a4, a5, a7⟩ := port_fivetaxa_balanced_tables_bal_at (1 / 4) (1 / 4) (1
    / 2) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨σ₂, hσ₂, b1, b2, b4, b5, b7⟩ := port_fivetaxa_balanced_tables_bal_at (1 / 4) (1 / 2) (1
    / 2) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨σ₃, hσ₃, d1, d2, d4, d5, d7⟩ := port_fivetaxa_balanced_tables_bal_at (1 / 2) (1 / 2) (1
    / 2) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨σ₄, hσ₄, f1, f2, f4, f5, f7⟩ := port_fivetaxa_balanced_tables_bal_at (1 / 2) (1 / 4) (1
    / 2) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨σ₅, hσ₅, g1, g2, g4, g5, g7⟩ := port_fivetaxa_balanced_tables_bal_at (1 / 2) (1 / 2) (1
    / 4) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have E₁ := E σ₁ hσ₁
  have E₂ := E σ₂ hσ₂
  have E₃ := E σ₃ hσ₃
  have E₄ := E σ₄ hσ₄
  have E₅ := E σ₅ hσ₅
  rw [a1, a2, a4, a5, a7] at E₁
  rw [b1, b2, b4, b5, b7] at E₂
  rw [d1, d2, d4, d5, d7] at E₃
  rw [f1, f2, f4, f5, f7] at E₄
  rw [g1, g2, g4, g5, g7] at E₅
  norm_num at E₁ E₂ E₃ E₄ E₅
  clear E hc a1 a2 a4 a5 a7 b1 b2 b4 b5 b7 d1 d2 d4 d5 d7 f1 f2 f4 f5 f7 g1 g2 g4 g5 g7
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Balanced.lean:239 ADR11.tables_bal_repr”. -/
theorem port_fivetaxa_balanced_tables_bal_repr {c : Fin 15 → ℝ}
    (h : c 0 = 0 ∧ c 1 + c 2 = 0 ∧ c 3 + c 12 = 0 ∧ c 4 + c 5 + c 8 + c 11 = 0 ∧
      c 6 + c 7 + c 9 + c 10 + c 13 + c 14 = 0) :
    ∑ i, ![c 13, c 10, c 9, c 8, c 7, c 6, c 5, c 4, c 3, c 1] i • table1Basis i = c := by
  obtain ⟨s1, s2, s4, s5, s7⟩ := h
  funext k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_succ, Fin.sum_univ_zero]
  fin_cases k <;> simp [table1Basis, ue] <;> linarith

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Balanced.lean:250 ADR11.table1”. -/
theorem table1 :
    LinearIndependent ℝ table1Basis ∧
      Submodule.span ℝ (Set.range table1Basis) = linearInvariants balanced5 := by
  refine ⟨port_fivetaxa_balanced_tables_bal_li, le_antisymm ?_ fun c hc => ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact port_fivetaxa_balanced_tables_bal_mem k
  · rw [Submodule.mem_span_range_iff_exists_fun]
    exact ⟨_, port_fivetaxa_balanced_tables_bal_repr (port_fivetaxa_balanced_tables_bal_sums hc)⟩

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Balanced.lean:262 ADR11.balancedClass”. -/
def balancedClass : ℕ → ℕ
  | 3 => 2 | 13 => 4 | 6 => 5 | 9 => 5 | 12 => 5
  | 8 => 7 | 10 => 7 | 11 => 7 | 14 => 7 | 15 => 7 | i => i

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Balanced.lean:268 ADR11.tables_bal_cls”. -/
theorem port_fivetaxa_balanced_tables_bal_cls (σ : SpeciesTree (Fin 5)) (hσ : σ.clusters =
    balanced5) :
    ∀ k ∈ Icc 1 15, u σ k = u σ (balancedClass k) := by
  obtain ⟨r14, r11, r10, r9, r8, r7, r6, r5, r4, r2⟩ := ex_balanced_rows σ hσ
  intro k hk
  obtain ⟨hk1, hk2⟩ := mem_Icc.1 hk
  interval_cases k <;> simp only [balancedClass] <;> linarith

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Balanced.lean:276 ADR11.tables_bal_rep”. -/
theorem port_fivetaxa_balanced_tables_bal_rep :
    ∀ k ∈ Icc 1 15, balancedClass k ∈ ({1, 2, 4, 5, 7} : Finset ℕ) := by
  decide

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Balanced.lean:282 ADR11.balanced_classes”. -/
theorem balanced_classes (i j : ℕ) (hi : i ∈ Icc 1 15) (hj : j ∈ Icc 1 15) :
    (∀ σ : SpeciesTree (Fin 5), σ.clusters = balanced5 → u σ i = u σ j) ↔
      balancedClass i = balancedClass j := by
  constructor
  · intro h
    obtain ⟨σ, hσ, hd⟩ := port_fivetaxa_balanced_tables_bal_distinct
    refine hd _ (port_fivetaxa_balanced_tables_bal_rep i hi) _
      (port_fivetaxa_balanced_tables_bal_rep j hj) ?_
    rw [← port_fivetaxa_balanced_tables_bal_cls σ hσ i hi, ← port_fivetaxa_balanced_tables_bal_cls
      σ hσ j hj]
    exact h σ hσ
  · intro h σ hσ
    rw [port_fivetaxa_balanced_tables_bal_cls σ hσ i hi, port_fivetaxa_balanced_tables_bal_cls σ
      hσ j hj, h]

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Balanced.lean:295 ADR11.equation4”. -/
theorem equation4 (σ : SpeciesTree (Fin 5)) (hσ : σ.clusters = balanced5) :
    u σ 1 > u σ 2 ∧ u σ 1 > u σ 4 ∧ u σ 2 > u σ 5 ∧ u σ 4 > u σ 5 ∧ u σ 5 > u σ 7 := by
  obtain ⟨X, Y, Z, hX, hX1, hY, hY1, hZ, hZ1, h1, h2, h4, h5, h7⟩ :=
    port_fivetaxa_balanced_tables_bal_formulas σ hσ
  rw [h1, h2, h4, h5, h7]
  have hX' : 0 < 1 - X := by linarith
  have hZ' : 0 < 1 - Z := by linarith
  have hYZ : Y * Z < 1 := by nlinarith
  have hY3 : Y ^ 3 < 1 := pow_lt_one₀ hY.le hY1 (by norm_num)
  have hY3Z : Y ^ 3 * Z < 1 := by nlinarith [pow_pos hY 3]
  have hY2 : 0 < 1 - Y ^ 2 := by nlinarith
  have k1 : 0 < (1 - X) * (4 - 3 * (Y * Z) - Y ^ 3 * Z) := mul_pos hX' (by linarith)
  have k2 : 0 ≤ Z * ((1 - Y) ^ 2 * (2 + Y)) := by positivity
  have k3 : 0 < (1 - X) * (1 - 2 / 3 * (Y * Z)) := mul_pos hX' (by linarith)
  have k4 : 0 < Y * Z * (1 - X) := by positivity
  have k5 : 0 < X * (2 * (1 - Z) + Z * ((1 - Y) ^ 2 * (2 + Y))) := mul_pos hX (by positivity)
  have k6 : 0 < X * Y * Z * (1 - Y ^ 2) := by positivity
  exact ⟨by linarith only [k1, k2, hZ'], by linarith only [k3], by linarith only [k4],
    by linarith only [k5], by linarith only [k6]⟩

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Balanced.lean:320 ADR11.balancedOrder”. -/
def balancedOrder : Finset (ℕ × ℕ) :=
  {(1, 2), (1, 4), (1, 5), (1, 7), (2, 5), (2, 7), (4, 5), (4, 7), (5, 7)}

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Balanced.lean:326 ADR11.tables_bal_order”. -/
theorem port_fivetaxa_balanced_tables_bal_order : ∀ a ∈ ({1, 2, 4, 5, 7} : Finset ℕ),
    ∀ b ∈ ({1, 2, 4, 5, 7} : Finset ℕ),
      ((∀ σ : SpeciesTree (Fin 5), σ.clusters = balanced5 → u σ a > u σ b) ↔
        (a, b) ∈ balancedOrder) := by
  obtain ⟨σ₁, hσ₁, a1, a2, a4, a5, a7⟩ := port_fivetaxa_balanced_tables_bal_at (1 / 4) (1 / 4) (1
    / 2) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨σ₂, hσ₂, b1, b2, b4, b5, b7⟩ := port_fivetaxa_balanced_tables_bal_at (1 / 4) (1 / 2) (1
    / 2) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at a1 a2 a4 a5 a7 b1 b2 b4 b5 b7
  intro a ha b hb
  simp only [mem_insert, mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl | rfl <;>
    constructor <;>
    first
      | (intro _; decide)
      | (intro hm; exact absurd hm (by decide))
      | (intro h; have h₁ := h σ₁ hσ₁; have h₂ := h σ₂ hσ₂; exfalso; linarith)
      | (intro _ σ hσ; obtain ⟨_, _, _, _, _⟩ := equation4 σ hσ; linarith)

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Balanced.lean:347 ADR11.equation4_exhaustive”. -/
theorem equation4_exhaustive (i j : ℕ) (hi : i ∈ Icc 1 15) (hj : j ∈ Icc 1 15) :
    (∀ σ : SpeciesTree (Fin 5), σ.clusters = balanced5 → u σ i > u σ j) ↔
      (balancedClass i, balancedClass j) ∈ balancedOrder := by
  rw [← port_fivetaxa_balanced_tables_bal_order _ (port_fivetaxa_balanced_tables_bal_rep i hi) _
    (port_fivetaxa_balanced_tables_bal_rep j hj)]
  refine forall_congr' fun σ => imp_congr_right fun hσ => ?_
  rw [← port_fivetaxa_balanced_tables_bal_cls σ hσ i hi, ← port_fivetaxa_balanced_tables_bal_cls σ
    hσ j hj]

open scoped Classical in
/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Balanced.lean:358 ADR11.balanced_extremeClasses”. -/
theorem balanced_extremeClasses (σ : SpeciesTree (Fin 5)) (hσ : σ.clusters = balanced5) :
    {i ∈ Icc 1 15 | ∀ j ∈ Icc 1 15, u σ i ≤ u σ j} = {7, 8, 10, 11, 14, 15} ∧
    {i ∈ Icc 1 15 | u σ 7 < u σ i ∧ ∀ j ∈ Icc 1 15, u σ 7 < u σ j → u σ i ≤ u σ j} =
      {5, 6, 9, 12} ∧
    {i ∈ Icc 1 15 | ∀ j ∈ Icc 1 15, u σ j ≤ u σ i} = {1} := by
  obtain ⟨h12, h14, h25, h45, h57⟩ := equation4 σ hσ
  obtain ⟨-, -, e3, -, e13, -, e6, e9, e12, -, e8, e10, e11, e14, e15⟩ := equation11 σ hσ
  have K1 : ∀ j ∈ Icc 1 15, u σ 7 ≤ u σ j := by
    intro j hj
    obtain ⟨hj1, hj2⟩ := mem_Icc.1 hj
    interval_cases j <;> linarith
  have K2 : ∀ j ∈ Icc 1 15, u σ 7 < u σ j → u σ 5 ≤ u σ j := by
    intro j hj hj7
    obtain ⟨hj1, hj2⟩ := mem_Icc.1 hj
    interval_cases j <;> linarith
  have K3 : ∀ j ∈ Icc 1 15, u σ j ≤ u σ 1 := by
    intro j hj
    obtain ⟨hj1, hj2⟩ := mem_Icc.1 hj
    interval_cases j <;> linarith
  refine ⟨?_, ?_, ?_⟩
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
    · rintro (rfl | rfl | rfl | rfl) <;>
        exact ⟨by simp, by linarith, fun j hj hj7 => by linarith [K2 j hj hj7]⟩
  · ext i
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hi, h⟩
      have h1 := h 1 (by simp)
      obtain ⟨hi1, hi2⟩ := mem_Icc.1 hi
      interval_cases i <;> first | (exfalso; linarith) | rfl
    · rintro rfl
      exact ⟨by simp, K3⟩

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Balanced.lean:407 ADR11.balanced_degenerate”. -/
theorem balanced_degenerate :
    ∃ σ : SpeciesTree (Fin 5), σ.clusters = balanced5 ∧ u σ 2 = u σ 4 := by
  obtain ⟨σ, hσ, -, h2, h4, -, -⟩ := port_fivetaxa_balanced_tables_bal_at (1 / 4) (1 / 2) (16 /
    35) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨σ, hσ, by rw [h2, h4]; norm_num⟩

end Rhone.ADR11
