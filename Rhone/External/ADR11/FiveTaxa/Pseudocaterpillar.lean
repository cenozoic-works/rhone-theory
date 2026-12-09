/-
Provenance:
  source: https://github.com/vltanh/lean4-adr11
  commit: 2db7f81359758bc49f52bc13c51f2640f8f2a7fd
  path: ADR11/FiveTaxa/Pseudocaterpillar.lean
  license: Apache-2.0
  authors: The-Anh Vu-Le
  bib: vu_le2026_adr11
  declarations: Rhone.ADR11.equation13 <- ADR11.equation13, Rhone.ADR11.table3Basis <-
    ADR11.table3Basis, Rhone.ADR11.tables_pse_bounds <- ADR11.tables_pse_bounds,
    Rhone.ADR11.port_fivetaxa_pseudocaterpillar_tables_pse_formulas <- ADR11.tables_pse_formulas,
    Rhone.ADR11.port_fivetaxa_pseudocaterpillar_tables_pse_at <- ADR11.tables_pse_at,
    Rhone.ADR11.port_fivetaxa_pseudocaterpillar_tables_sum15 <- ADR11.tables_sum15,
    Rhone.ADR11.port_fivetaxa_pseudocaterpillar_tables_mem_linearInvariants <-
    ADR11.tables_mem_linearInvariants, Rhone.ADR11.port_fivetaxa_pseudocaterpillar_tables_pse_li
    <- ADR11.tables_pse_li, Rhone.ADR11.ex_pseudocaterpillar_rows <-
    ADR11.ex_pseudocaterpillar_rows, Rhone.ADR11.port_fivetaxa_pseudocaterpillar_tables_pse_mem <-
    ADR11.tables_pse_mem, Rhone.ADR11.port_fivetaxa_pseudocaterpillar_tables_pse_sums <-
    ADR11.tables_pse_sums, Rhone.ADR11.port_fivetaxa_pseudocaterpillar_tables_pse_repr <-
    ADR11.tables_pse_repr, Rhone.ADR11.table3 <- ADR11.table3, Rhone.ADR11.pseudocaterpillarClass
    <- ADR11.pseudocaterpillarClass, Rhone.ADR11.port_fivetaxa_pseudocaterpillar_tables_pse_cls <-
    ADR11.tables_pse_cls, Rhone.ADR11.port_fivetaxa_pseudocaterpillar_tables_pse_rep <-
    ADR11.tables_pse_rep, Rhone.ADR11.port_fivetaxa_pseudocaterpillar_tables_pse_distinct <-
    ADR11.tables_pse_distinct, Rhone.ADR11.pseudocaterpillar_classes <-
    ADR11.pseudocaterpillar_classes, Rhone.ADR11.equation6 <- ADR11.equation6,
    Rhone.ADR11.pseudocaterpillarOrder <- ADR11.pseudocaterpillarOrder,
    Rhone.ADR11.port_fivetaxa_pseudocaterpillar_tables_pse_order <- ADR11.tables_pse_order,
    Rhone.ADR11.equation6_exhaustive <- ADR11.equation6_exhaustive,
    Rhone.ADR11.pseudocaterpillar_minClass <- ADR11.pseudocaterpillar_minClass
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

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Pseudocaterpillar.lean:30 ADR11.equation13”. -/
theorem equation13 (σ : SpeciesTree (Fin 5)) (hσ : σ.clusters = pseudocaterpillar5) :
    let X := exp (-σ.length {0, 1})
    let Y := exp (-σ.length {3, 4})
    let Z := exp (-σ.length {0, 1, 3, 4})
    u σ 1 = 1 - 2 / 3 * X - 2 / 3 * Y + 4 / 9 * X * Y - 2 / 45 * X * Y * Z ^ 6 ∧
    u σ 2 = 1 / 3 * Y - 5 / 18 * X * Y + 1 / 90 * X * Y * Z ^ 6 ∧ u σ 3 = u σ 2 ∧
    u σ 4 = 1 / 3 * X - 5 / 18 * X * Y + 1 / 90 * X * Y * Z ^ 6 ∧ u σ 13 = u σ 4 ∧
    u σ 5 = 1 / 18 * X * Y + 1 / 90 * X * Y * Z ^ 6 ∧ u σ 6 = u σ 5 ∧ u σ 7 = u σ 5 ∧
      u σ 9 = u σ 5 ∧ u σ 10 = u σ 5 ∧ u σ 12 = u σ 5 ∧ u σ 14 = u σ 5 ∧ u σ 15 = u σ 5 ∧
    u σ 8 = 1 / 9 * X * Y - 2 / 45 * X * Y * Z ^ 6 ∧ u σ 11 = u σ 8 := by
  have h (i : ℕ) (hi : i ∈ Icc 1 15) :
      u σ i = Computation.evalPoly σ.length (Computation.pseudo5Poly i) :=
    Computation.u_pseudo5 σ hσ hi
  dsimp only
  rw [h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide), h 5 (by decide),
    h 6 (by decide), h 7 (by decide), h 8 (by decide), h 9 (by decide), h 10 (by decide),
    h 11 (by decide), h 12 (by decide), h 13 (by decide), h 14 (by decide), h 15 (by decide)]
  simp only [Computation.pseudo5Poly, Computation.evalPoly_cons, Computation.evalPoly_nil,
    Computation.monoVal_cons, Computation.monoVal_nil, Computation.decC_5_3,
    Computation.decC_5_24, Computation.decC_5_27]
  push_cast
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | trivial | ring

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Pseudocaterpillar.lean:54 ADR11.table3Basis”. -/
def table3Basis : Fin 10 → Fin 15 → ℝ :=
  ![ue 14 - ue 15, ue 12 - ue 15, ue 10 - ue 15, ue 9 - ue 15, ue 8 - ue 11, ue 7 - ue 15,
    ue 6 - ue 15, ue 5 - ue 15, ue 4 - ue 13, ue 2 - ue 3]

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Pseudocaterpillar.lean:61 ADR11.tables_pse_bounds”. -/
theorem tables_pse_bounds (σ : SpeciesTree (Fin 5)) (hσ : σ.clusters = pseudocaterpillar5) :
    0 < exp (-σ.length {0, 1}) ∧ exp (-σ.length {0, 1}) < 1 ∧
    0 < exp (-σ.length {3, 4}) ∧ exp (-σ.length {3, 4}) < 1 ∧
    0 < exp (-σ.length {0, 1, 3, 4}) ∧ exp (-σ.length {0, 1, 3, 4}) < 1 := by
  have h : ∀ A ∈ pseudocaterpillar5, A ≠ univ → exp (-σ.length A) < 1 := fun A hA hne =>
    Real.exp_lt_one_iff.2 (neg_lt_zero.2 (σ.length_pos A (hσ ▸ hA) hne))
  exact ⟨exp_pos _, h _ (by decide) (by decide), exp_pos _, h _ (by decide) (by decide),
    exp_pos _, h _ (by decide) (by decide)⟩

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Pseudocaterpillar.lean:71 ADR11.tables_pse_formulas”.
-/
theorem port_fivetaxa_pseudocaterpillar_tables_pse_formulas (σ : SpeciesTree (Fin 5))
    (hσ : σ.clusters = pseudocaterpillar5) :
    ∃ X Y Z : ℝ, 0 < X ∧ X < 1 ∧ 0 < Y ∧ Y < 1 ∧ 0 < Z ∧ Z < 1 ∧
      u σ 1 = 1 - 2 / 3 * X - 2 / 3 * Y + 4 / 9 * X * Y - 2 / 45 * X * Y * Z ^ 6 ∧
      u σ 2 = 1 / 3 * Y - 5 / 18 * X * Y + 1 / 90 * X * Y * Z ^ 6 ∧
      u σ 4 = 1 / 3 * X - 5 / 18 * X * Y + 1 / 90 * X * Y * Z ^ 6 ∧
      u σ 5 = 1 / 18 * X * Y + 1 / 90 * X * Y * Z ^ 6 ∧
      u σ 8 = 1 / 9 * X * Y - 2 / 45 * X * Y * Z ^ 6 := by
  obtain ⟨h1, h2, -, h4, -, h5, -, -, -, -, -, -, -, h8, -⟩ := equation13 σ hσ
  obtain ⟨a, b, c, d, e, f⟩ := tables_pse_bounds σ hσ
  exact ⟨_, _, _, a, b, c, d, e, f, h1, h2, h4, h5, h8⟩

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Pseudocaterpillar.lean:84 ADR11.tables_pse_at”. -/
theorem port_fivetaxa_pseudocaterpillar_tables_pse_at (X Y Z : ℝ) (hX : 0 < X) (hX1 : X < 1) (hY :
    0 < Y) (hY1 : Y < 1)
    (hZ : 0 < Z) (hZ1 : Z < 1) :
    ∃ σ : SpeciesTree (Fin 5), σ.clusters = pseudocaterpillar5 ∧
      u σ 1 = 1 - 2 / 3 * X - 2 / 3 * Y + 4 / 9 * X * Y - 2 / 45 * X * Y * Z ^ 6 ∧
      u σ 2 = 1 / 3 * Y - 5 / 18 * X * Y + 1 / 90 * X * Y * Z ^ 6 ∧
      u σ 4 = 1 / 3 * X - 5 / 18 * X * Y + 1 / 90 * X * Y * Z ^ 6 ∧
      u σ 5 = 1 / 18 * X * Y + 1 / 90 * X * Y * Z ^ 6 ∧
      u σ 8 = 1 / 9 * X * Y - 2 / 45 * X * Y * Z ^ 6 := by
  have e1 : ({3, 4} : Finset (Fin 5)) ≠ {0, 1} := by decide
  have e2 : ({0, 1, 3, 4} : Finset (Fin 5)) ≠ {0, 1} := by decide
  have e3 : ({0, 1, 3, 4} : Finset (Fin 5)) ≠ {3, 4} := by decide
  let σ : SpeciesTree (Fin 5) := SpeciesTree.ofLengths pseudocaterpillar5
    (fun A => if A = {0, 1} then -log X else if A = {3, 4} then -log Y else -log Z)
    (by decide) (by decide) (by decide) (by decide) (fun A _ _ _ => by
      split_ifs
      exacts [neg_pos.2 (log_neg hX hX1), neg_pos.2 (log_neg hY hY1),
        neg_pos.2 (log_neg hZ hZ1)])
  have hx : exp (-σ.length {0, 1}) = X := by simp [σ, SpeciesTree.ofLengths, exp_log hX]
  have hy : exp (-σ.length {3, 4}) = Y := by
    simp [σ, SpeciesTree.ofLengths, e1, exp_log hY]
  have hz : exp (-σ.length {0, 1, 3, 4}) = Z := by
    simp [σ, SpeciesTree.ofLengths, e2, e3, exp_log hZ]
  obtain ⟨h1, h2, -, h4, -, h5, -, -, -, -, -, -, -, h8, -⟩ := equation13 σ rfl
  simp only [hx, hy, hz] at h1 h2 h4 h5 h8
  exact ⟨σ, rfl, h1, h2, h4, h5, h8⟩

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Pseudocaterpillar.lean:111 ADR11.tables_sum15”. -/
theorem port_fivetaxa_pseudocaterpillar_tables_sum15 (c : Fin 15 → ℝ) (σ : SpeciesTree (Fin 5)) :
    ∑ i, c i * uVec σ i = c 0 * u σ 1 + c 1 * u σ 2 + c 2 * u σ 3 + c 3 * u σ 4 + c 4 * u σ 5 +
      c 5 * u σ 6 + c 6 * u σ 7 + c 7 * u σ 8 + c 8 * u σ 9 + c 9 * u σ 10 + c 10 * u σ 11 +
      c 11 * u σ 12 + c 12 * u σ 13 + c 13 * u σ 14 + c 14 * u σ 15 := by
  simp [Fin.sum_univ_succ, uVec]
  ring

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Pseudocaterpillar.lean:118
ADR11.tables_mem_linearInvariants”. -/
theorem port_fivetaxa_pseudocaterpillar_tables_mem_linearInvariants {H : Finset (Finset (Fin 5))}
    {c : Fin 15 → ℝ} :
    c ∈ linearInvariants H ↔
      ∀ σ : SpeciesTree (Fin 5), σ.clusters = H → ∑ i, c i * uVec σ i = 0 :=
  Iff.rfl

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Pseudocaterpillar.lean:125 ADR11.tables_pse_li”. -/
theorem port_fivetaxa_pseudocaterpillar_tables_pse_li : LinearIndependent ℝ table3Basis := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h : ∀ k, (∑ i, g i • table3Basis i) k = 0 := fun k => congrFun hg k
  have h13 := h 13
  have h11 := h 11
  have h9 := h 9
  have h8 := h 8
  have h7 := h 7
  have h6 := h 6
  have h5 := h 5
  have h4 := h 4
  have h3 := h 3
  have h1 := h 1
  simp [Fin.sum_univ_succ, table3Basis, ue] at h13 h11 h9 h8 h7 h6 h5 h4 h3 h1
  intro i
  fin_cases i <;> assumption

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Pseudocaterpillar.lean:157
ADR11.ex_pseudocaterpillar_rows”. -/
theorem ex_pseudocaterpillar_rows (σ : SpeciesTree (Fin 5))
    (hσ : σ.clusters = pseudocaterpillar5) :
    u σ 14 = u σ 15 ∧ u σ 12 = u σ 15 ∧ u σ 10 = u σ 15 ∧ u σ 9 = u σ 15 ∧ u σ 8 = u σ 11 ∧
      u σ 7 = u σ 15 ∧ u σ 6 = u σ 15 ∧ u σ 5 = u σ 15 ∧ u σ 4 = u σ 13 ∧ u σ 2 = u σ 3 := by
  have ab : ∀ {i j : ℕ}, relabelFamily (Equiv.swap (0 : Fin 5) 1) (T5 i) = T5 j →
      u σ i = u σ j := fun h => ex_u_eq_of_perm σ hσ _ (by decide) (by decide) h
  have de : ∀ {i j : ℕ}, relabelFamily (Equiv.swap (3 : Fin 5) 4) (T5 i) = T5 j →
      u σ i = u σ j := fun h => ex_u_eq_of_perm σ hσ _ (by decide) (by decide) h
  have abde : ∀ {i j : ℕ},
      relabelFamily ((Equiv.swap (0 : Fin 5) 1).trans (Equiv.swap 3 4)) (T5 i) = T5 j →
      u σ i = u σ j := fun h => ex_u_eq_of_perm σ hσ _ (by decide) (by decide) h
  have near : ∀ {i j : ℕ} (g : Equiv.Perm (Fin 5)), g 2 = 2 → i ∈ Icc 1 15 → j ∈ Icc 1 15 →
      relabelFamily g (T5 i) = T5 j →
      (∀ B ∈ pseudocaterpillar5, B ⊂ {2}ᶜ → ∀ P ∈ T5 i, #P = 2 → ¬ P ⊆ B) →
      (∀ B ∈ pseudocaterpillar5, B ⊂ {2}ᶜ → ∀ P ∈ T5 j, #P = 2 → ¬ P ⊆ B) → u σ i = u σ j := by
    intro i j g hg hi hj hij hTi hTj
    rw [← hσ] at hTi hTj
    exact ex_u_eq_nearRoot σ (by rw [hσ]; decide) g hg hi hj hij hTi hTj
  exact ⟨de (by decide),
    near ((Equiv.swap 1 3).trans (Equiv.swap 0 1)) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide),
    ab (by decide),
    near ((Equiv.swap 0 4).trans (Equiv.swap 1 3)) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide),
    ab (by decide), abde (by decide),
    near ((Equiv.swap 3 4).trans (Equiv.swap 0 3)) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide),
    near (Equiv.swap 0 3) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide),
    ab (by decide), de (by decide)⟩

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Pseudocaterpillar.lean:192 ADR11.tables_pse_mem”. -/
theorem port_fivetaxa_pseudocaterpillar_tables_pse_mem (k : Fin 10) :
    table3Basis k ∈ linearInvariants pseudocaterpillar5 := by
  rw [port_fivetaxa_pseudocaterpillar_tables_mem_linearInvariants]
  intro σ hσ
  obtain ⟨r14, r12, r10, r9, r8, r7, r6, r5, r4, r2⟩ := ex_pseudocaterpillar_rows σ hσ
  rw [port_fivetaxa_pseudocaterpillar_tables_sum15]
  fin_cases k <;> simp [table3Basis, ue] <;> linarith

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Pseudocaterpillar.lean:204 ADR11.tables_pse_sums”. -/
theorem port_fivetaxa_pseudocaterpillar_tables_pse_sums {c : Fin 15 → ℝ} (hc : c ∈
    linearInvariants pseudocaterpillar5) :
    c 0 = 0 ∧ c 1 + c 2 = 0 ∧ c 3 + c 12 = 0 ∧
      c 4 + c 5 + c 6 + c 8 + c 9 + c 11 + c 13 + c 14 = 0 ∧ c 7 + c 10 = 0 := by
  rw [port_fivetaxa_pseudocaterpillar_tables_mem_linearInvariants] at hc
  have E : ∀ σ : SpeciesTree (Fin 5), σ.clusters = pseudocaterpillar5 →
      c 0 * u σ 1 + (c 1 + c 2) * u σ 2 + (c 3 + c 12) * u σ 4 +
        (c 4 + c 5 + c 6 + c 8 + c 9 + c 11 + c 13 + c 14) * u σ 5 + (c 7 + c 10) * u σ 8 =
          0 := by
    intro σ hσ
    obtain ⟨-, -, e3, -, e13, -, e6, e7, e9, e10, e12, e14, e15, -, e11⟩ := equation13 σ hσ
    have := hc σ hσ
    rw [port_fivetaxa_pseudocaterpillar_tables_sum15, e3, e13, e6, e7, e9, e10, e12, e14, e15,
      e11] at this
    linear_combination this
  obtain ⟨σ₁, hσ₁, a1, a2, a4, a5, a8⟩ := port_fivetaxa_pseudocaterpillar_tables_pse_at (1 / 4) (1
    / 4) (1 / 2) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨σ₂, hσ₂, b1, b2, b4, b5, b8⟩ := port_fivetaxa_pseudocaterpillar_tables_pse_at (1 / 2) (1
    / 4) (1 / 2) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨σ₃, hσ₃, d1, d2, d4, d5, d8⟩ := port_fivetaxa_pseudocaterpillar_tables_pse_at (1 / 4) (1
    / 2) (1 / 2) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨σ₄, hσ₄, f1, f2, f4, f5, f8⟩ := port_fivetaxa_pseudocaterpillar_tables_pse_at (1 / 2) (1
    / 2) (1 / 2) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨σ₅, hσ₅, g1, g2, g4, g5, g8⟩ := port_fivetaxa_pseudocaterpillar_tables_pse_at (1 / 2) (1
    / 2) (1 / 4) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have E₁ := E σ₁ hσ₁
  have E₂ := E σ₂ hσ₂
  have E₃ := E σ₃ hσ₃
  have E₄ := E σ₄ hσ₄
  have E₅ := E σ₅ hσ₅
  rw [a1, a2, a4, a5, a8] at E₁
  rw [b1, b2, b4, b5, b8] at E₂
  rw [d1, d2, d4, d5, d8] at E₃
  rw [f1, f2, f4, f5, f8] at E₄
  rw [g1, g2, g4, g5, g8] at E₅
  norm_num at E₁ E₂ E₃ E₄ E₅
  clear E hc a1 a2 a4 a5 a8 b1 b2 b4 b5 b8 d1 d2 d4 d5 d8 f1 f2 f4 f5 f8 g1 g2 g4 g5 g8
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Pseudocaterpillar.lean:243 ADR11.tables_pse_repr”. -/
theorem port_fivetaxa_pseudocaterpillar_tables_pse_repr {c : Fin 15 → ℝ}
    (h : c 0 = 0 ∧ c 1 + c 2 = 0 ∧ c 3 + c 12 = 0 ∧
      c 4 + c 5 + c 6 + c 8 + c 9 + c 11 + c 13 + c 14 = 0 ∧ c 7 + c 10 = 0) :
    ∑ i, ![c 13, c 11, c 9, c 8, c 7, c 6, c 5, c 4, c 3, c 1] i • table3Basis i = c := by
  obtain ⟨s1, s2, s4, s5, s8⟩ := h
  funext k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_succ, Fin.sum_univ_zero]
  fin_cases k <;> simp [table3Basis, ue] <;> linarith

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Pseudocaterpillar.lean:254 ADR11.table3”. -/
theorem table3 :
    LinearIndependent ℝ table3Basis ∧
      Submodule.span ℝ (Set.range table3Basis) = linearInvariants pseudocaterpillar5 := by
  refine ⟨port_fivetaxa_pseudocaterpillar_tables_pse_li, le_antisymm ?_ fun c hc => ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact port_fivetaxa_pseudocaterpillar_tables_pse_mem k
  · rw [Submodule.mem_span_range_iff_exists_fun]
    exact ⟨_, port_fivetaxa_pseudocaterpillar_tables_pse_repr
      (port_fivetaxa_pseudocaterpillar_tables_pse_sums hc)⟩

/--
Source: vu_le2026_adr11, “ADR11/FiveTaxa/Pseudocaterpillar.lean:266 ADR11.pseudocaterpillarClass”.
-/
def pseudocaterpillarClass : ℕ → ℕ
  | 3 => 2 | 13 => 4 | 11 => 8
  | 6 => 5 | 7 => 5 | 9 => 5 | 10 => 5 | 12 => 5 | 14 => 5 | 15 => 5 | i => i

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Pseudocaterpillar.lean:272 ADR11.tables_pse_cls”. -/
theorem port_fivetaxa_pseudocaterpillar_tables_pse_cls (σ : SpeciesTree (Fin 5)) (hσ : σ.clusters
    = pseudocaterpillar5) :
    ∀ k ∈ Icc 1 15, u σ k = u σ (pseudocaterpillarClass k) := by
  obtain ⟨r14, r12, r10, r9, r8, r7, r6, r5, r4, r2⟩ := ex_pseudocaterpillar_rows σ hσ
  intro k hk
  obtain ⟨hk1, hk2⟩ := mem_Icc.1 hk
  interval_cases k <;> simp only [pseudocaterpillarClass] <;> linarith

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Pseudocaterpillar.lean:280 ADR11.tables_pse_rep”. -/
theorem port_fivetaxa_pseudocaterpillar_tables_pse_rep :
    ∀ k ∈ Icc 1 15, pseudocaterpillarClass k ∈ ({1, 2, 4, 5, 8} : Finset ℕ) := by
  decide

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Pseudocaterpillar.lean:285 ADR11.tables_pse_distinct”.
-/
theorem port_fivetaxa_pseudocaterpillar_tables_pse_distinct :
    ∃ σ : SpeciesTree (Fin 5), σ.clusters = pseudocaterpillar5 ∧
      ∀ a ∈ ({1, 2, 4, 5, 8} : Finset ℕ), ∀ b ∈ ({1, 2, 4, 5, 8} : Finset ℕ),
        u σ a = u σ b → a = b := by
  obtain ⟨σ, hσ, a1, a2, a4, a5, a8⟩ := port_fivetaxa_pseudocaterpillar_tables_pse_at (9 / 10) (1
    / 4) (1 / 2) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at a1 a2 a4 a5 a8
  refine ⟨σ, hσ, ?_⟩
  intro a ha b hb e
  simp only [mem_insert, mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | (exfalso; linarith)

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Pseudocaterpillar.lean:299
ADR11.pseudocaterpillar_classes”. -/
theorem pseudocaterpillar_classes (i j : ℕ) (hi : i ∈ Icc 1 15) (hj : j ∈ Icc 1 15) :
    (∀ σ : SpeciesTree (Fin 5), σ.clusters = pseudocaterpillar5 → u σ i = u σ j) ↔
      pseudocaterpillarClass i = pseudocaterpillarClass j := by
  constructor
  · intro h
    obtain ⟨σ, hσ, hd⟩ := port_fivetaxa_pseudocaterpillar_tables_pse_distinct
    refine hd _ (port_fivetaxa_pseudocaterpillar_tables_pse_rep i hi) _
      (port_fivetaxa_pseudocaterpillar_tables_pse_rep j hj) ?_
    rw [← port_fivetaxa_pseudocaterpillar_tables_pse_cls σ hσ i hi, ←
      port_fivetaxa_pseudocaterpillar_tables_pse_cls σ hσ j hj]
    exact h σ hσ
  · intro h σ hσ
    rw [port_fivetaxa_pseudocaterpillar_tables_pse_cls σ hσ i hi,
      port_fivetaxa_pseudocaterpillar_tables_pse_cls σ hσ j hj, h]

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Pseudocaterpillar.lean:313 ADR11.equation6”. -/
theorem equation6 (σ : SpeciesTree (Fin 5)) (hσ : σ.clusters = pseudocaterpillar5) :
    u σ 1 > u σ 2 ∧ u σ 1 > u σ 4 ∧ u σ 1 > u σ 8 ∧ u σ 2 > u σ 5 ∧ u σ 4 > u σ 5 ∧
      u σ 8 > u σ 5 := by
  obtain ⟨X, Y, Z, hX, hX1, hY, hY1, hZ, hZ1, h1, h2, h4, h5, h8⟩ :=
    port_fivetaxa_pseudocaterpillar_tables_pse_formulas σ hσ
  rw [h1, h2, h4, h5, h8]
  have hX' : 0 < 1 - X := by linarith
  have hY' : 0 < 1 - Y := by linarith
  have hZ6 : Z ^ 6 < 1 := pow_lt_one₀ hZ.le hZ1 (by norm_num)
  have k1 : 0 < (1 - Y) * (1 - 2 / 3 * X) := mul_pos hY' (by linarith)
  have k2 : 0 < (1 - X) * (1 - 2 / 3 * Y) := mul_pos hX' (by linarith)
  have k3 : 0 < (1 - X) * (1 - Y) := mul_pos hX' hY'
  have k4 : 0 < Y * (1 - X) := mul_pos hY hX'
  have k5 : 0 < X * (1 - Y) := mul_pos hX hY'
  have k8 : 0 < X * Y * (1 - Z ^ 6) := mul_pos (mul_pos hX hY) (by linarith)
  exact ⟨by linarith only [k1, k8], by linarith only [k2, k8], by linarith only [k3, k4, k5],
    by linarith only [k4], by linarith only [k5], by linarith only [k8]⟩

/--
Source: vu_le2026_adr11, “ADR11/FiveTaxa/Pseudocaterpillar.lean:333 ADR11.pseudocaterpillarOrder”.
-/
def pseudocaterpillarOrder : Finset (ℕ × ℕ) :=
  {(1, 2), (1, 4), (1, 8), (1, 5), (2, 5), (4, 5), (8, 5)}

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Pseudocaterpillar.lean:339 ADR11.tables_pse_order”. -/
theorem port_fivetaxa_pseudocaterpillar_tables_pse_order : ∀ a ∈ ({1, 2, 4, 5, 8} : Finset ℕ),
    ∀ b ∈ ({1, 2, 4, 5, 8} : Finset ℕ),
      ((∀ σ : SpeciesTree (Fin 5), σ.clusters = pseudocaterpillar5 → u σ a > u σ b) ↔
        (a, b) ∈ pseudocaterpillarOrder) := by
  obtain ⟨σ₁, hσ₁, a1, a2, a4, a5, a8⟩ := port_fivetaxa_pseudocaterpillar_tables_pse_at (1 / 4) (1
    / 4) (1 / 2) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨σ₂, hσ₂, b1, b2, b4, b5, b8⟩ := port_fivetaxa_pseudocaterpillar_tables_pse_at (9 / 10)
    (1 / 4) (1 / 2) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨σ₃, hσ₃, d1, d2, d4, d5, d8⟩ := port_fivetaxa_pseudocaterpillar_tables_pse_at (1 / 4) (9
    / 10) (1 / 2) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at a1 a2 a4 a5 a8 b1 b2 b4 b5 b8 d1 d2 d4 d5 d8
  intro a ha b hb
  simp only [mem_insert, mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl | rfl <;>
    constructor <;>
    first
      | (intro _; decide)
      | (intro hm; exact absurd hm (by decide))
      | (intro h; have h₁ := h σ₁ hσ₁; have h₂ := h σ₂ hσ₂; have h₃ := h σ₃ hσ₃; exfalso;
          linarith)
      | (intro _ σ hσ; obtain ⟨_, _, _, _, _, _⟩ := equation6 σ hσ; linarith)

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Pseudocaterpillar.lean:363 ADR11.equation6_exhaustive”.
-/
theorem equation6_exhaustive (i j : ℕ) (hi : i ∈ Icc 1 15) (hj : j ∈ Icc 1 15) :
    (∀ σ : SpeciesTree (Fin 5), σ.clusters = pseudocaterpillar5 → u σ i > u σ j) ↔
      (pseudocaterpillarClass i, pseudocaterpillarClass j) ∈ pseudocaterpillarOrder := by
  rw [← port_fivetaxa_pseudocaterpillar_tables_pse_order _
    (port_fivetaxa_pseudocaterpillar_tables_pse_rep i hi) _
    (port_fivetaxa_pseudocaterpillar_tables_pse_rep j hj)]
  refine forall_congr' fun σ => imp_congr_right fun hσ => ?_
  rw [← port_fivetaxa_pseudocaterpillar_tables_pse_cls σ hσ i hi, ←
    port_fivetaxa_pseudocaterpillar_tables_pse_cls σ hσ j hj]

open scoped Classical in
/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Pseudocaterpillar.lean:372
ADR11.pseudocaterpillar_minClass”. -/
theorem pseudocaterpillar_minClass (σ : SpeciesTree (Fin 5))
    (hσ : σ.clusters = pseudocaterpillar5) :
    {i ∈ Icc 1 15 | ∀ j ∈ Icc 1 15, u σ i ≤ u σ j} = {5, 6, 7, 9, 10, 12, 14, 15} := by
  obtain ⟨h12, h14, h18, h25, h45, h85⟩ := equation6 σ hσ
  obtain ⟨-, -, e3, -, e13, -, e6, e7, e9, e10, e12, e14, e15, -, e11⟩ := equation13 σ hσ
  have K : ∀ j ∈ Icc 1 15, u σ 5 ≤ u σ j := by
    intro j hj
    obtain ⟨hj1, hj2⟩ := mem_Icc.1 hj
    interval_cases j <;> linarith
  ext i
  simp only [mem_filter, mem_insert, mem_singleton]
  constructor
  · rintro ⟨hi, h⟩
    have h5 := h 5 (by simp)
    obtain ⟨hi1, hi2⟩ := mem_Icc.1 hi
    interval_cases i <;> first | (exfalso; linarith) | simp
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      exact ⟨by simp, fun j hj => by linarith [K j hj]⟩

end Rhone.ADR11
