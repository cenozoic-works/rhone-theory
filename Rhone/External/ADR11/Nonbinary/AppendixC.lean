/-
Provenance:
  source: https://github.com/vltanh/lean4-adr11
  commit: 2db7f81359758bc49f52bc13c51f2640f8f2a7fd
  path: ADR11/Nonbinary/AppendixC.lean
  license: Apache-2.0
  authors: The-Anh Vu-Le
  bib: vu_le2026_adr11
  declarations: Rhone.ADR11.port_nonbinary_appendixc_lim_balF <- ADR11.lim_balF,
    Rhone.ADR11.port_nonbinary_appendixc_lim_catF <- ADR11.lim_catF,
    Rhone.ADR11.port_nonbinary_appendixc_lim_pseF <- ADR11.lim_pseF,
    Rhone.ADR11.port_nonbinary_appendixc_lim_balF_eq <- ADR11.lim_balF_eq,
    Rhone.ADR11.port_nonbinary_appendixc_lim_catF_eq <- ADR11.lim_catF_eq,
    Rhone.ADR11.port_nonbinary_appendixc_lim_pseF_eq <- ADR11.lim_pseF_eq,
    Rhone.ADR11.port_nonbinary_appendixc_lim_u_eq <- ADR11.lim_u_eq,
    Rhone.ADR11.port_nonbinary_appendixc_lim_u_bal <- ADR11.lim_u_bal,
    Rhone.ADR11.port_nonbinary_appendixc_lim_u_cat <- ADR11.lim_u_cat,
    Rhone.ADR11.port_nonbinary_appendixc_lim_u_pse <- ADR11.lim_u_pse, Rhone.ADR11.table7 <-
    ADR11.table7, Rhone.ADR11.polytomyClass <- ADR11.polytomyClass,
    Rhone.ADR11.port_nonbinary_appendixc_appc_bounds <- ADR11.appc_bounds,
    Rhone.ADR11.port_nonbinary_appendixc_appc_exists <- ADR11.appc_exists,
    Rhone.ADR11.port_nonbinary_appendixc_appc_vals2 <- ADR11.appc_vals2,
    Rhone.ADR11.port_nonbinary_appendixc_appc_vals3 <- ADR11.appc_vals3,
    Rhone.ADR11.port_nonbinary_appendixc_appc_vals4 <- ADR11.appc_vals4,
    Rhone.ADR11.port_nonbinary_appendixc_appc_vals5 <- ADR11.appc_vals5,
    Rhone.ADR11.port_nonbinary_appendixc_appc_vals6 <- ADR11.appc_vals6,
    Rhone.ADR11.port_nonbinary_appendixc_appc_vals7 <- ADR11.appc_vals7,
    Rhone.ADR11.port_nonbinary_appendixc_appc_vals8 <- ADR11.appc_vals8,
    Rhone.ADR11.port_nonbinary_appendixc_appc_vals9 <- ADR11.appc_vals9,
    Rhone.ADR11.port_nonbinary_appendixc_appc_cls_mem <- ADR11.appc_cls_mem,
    Rhone.ADR11.port_nonbinary_appendixc_appc_cls <- ADR11.appc_cls,
    Rhone.ADR11.port_nonbinary_appendixc_appc_distinct <- ADR11.appc_distinct,
    Rhone.ADR11.port_nonbinary_appendixc_appc_C_eq <- ADR11.appc_C_eq,
    Rhone.ADR11.port_nonbinary_appendixc_appc_C2_eq <- ADR11.appc_C2_eq,
    Rhone.ADR11.port_nonbinary_appendixc_appc_cat_cls <- ADR11.appc_cat_cls,
    Rhone.ADR11.port_nonbinary_appendixc_appc_bal_cls <- ADR11.appc_bal_cls,
    Rhone.ADR11.port_nonbinary_appendixc_appc_pse_cls <- ADR11.appc_pse_cls, Rhone.ADR11.table6 <-
    ADR11.table6, Rhone.ADR11.table7_classes <- ADR11.table7_classes,
    Rhone.ADR11.appendixC_leastClass <- ADR11.appendixC_leastClass,
    Rhone.ADR11.appendixC_degenerate <- ADR11.appendixC_degenerate
  changes: namespace renamed to Rhone.ADR11; module imports relocated; seven Unicode helper names
    made ASCII; citing docstrings added; tactics restyled;
    private helpers exposed with source-module prefixes
-/
module

public import Rhone.External.ADR11.FiveTaxa.Balanced
public import Rhone.External.ADR11.FiveTaxa.Caterpillar
public import Rhone.External.ADR11.FiveTaxa.Pseudocaterpillar
public import Rhone.External.ADR11.Nonbinary

/-! # ADR11 source port -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

@[expose] public section

namespace Rhone.ADR11

open Finset Real

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/AppendixC.lean:46 ADR11.lim_balF”. -/
noncomputable def port_nonbinary_appendixc_lim_balF (i : ℕ) (X Y Z : ℝ) : ℝ :=
  if i = 1 then 1 - 2 / 3 * X - 2 / 3 * Y * Z + 1 / 3 * X * Y * Z + 1 / 15 * X * Y ^ 3 * Z
  else if i ∈ ({2, 3} : Finset ℕ) then 1 / 3 * Y * Z - 1 / 6 * X * Y * Z - 1 / 10 * X * Y ^ 3 * Z
  else if i ∈ ({4, 13} : Finset ℕ) then 1 / 3 * X - 1 / 3 * X * Y * Z + 1 / 15 * X * Y ^ 3 * Z
  else if i ∈ ({5, 6, 9, 12} : Finset ℕ) then 1 / 6 * X * Y * Z - 1 / 10 * X * Y ^ 3 * Z
  else 1 / 15 * X * Y ^ 3 * Z

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/AppendixC.lean:55 ADR11.lim_catF”. -/
noncomputable def port_nonbinary_appendixc_lim_catF (i : ℕ) (X Y Z : ℝ) : ℝ :=
  if i = 1 then
    1 - 2 / 3 * X - 2 / 3 * Y + 1 / 3 * X * Y + 1 / 18 * X * Y ^ 3 + 1 / 90 * X * Y ^ 3 * Z ^ 6
  else if i = 2 then 1 / 3 * Y - 1 / 6 * X * Y - 1 / 9 * X * Y ^ 3 + 1 / 90 * X * Y ^ 3 * Z ^ 6
  else if i = 3 then 1 / 3 * Y - 1 / 6 * X * Y - 1 / 18 * X * Y ^ 3 - 2 / 45 * X * Y ^ 3 * Z ^ 6
  else if i ∈ ({4, 13} : Finset ℕ) then
    1 / 3 * X - 1 / 3 * X * Y + 1 / 18 * X * Y ^ 3 + 1 / 90 * X * Y ^ 3 * Z ^ 6
  else if i ∈ ({5, 12} : Finset ℕ) then
    1 / 6 * X * Y - 1 / 9 * X * Y ^ 3 + 1 / 90 * X * Y ^ 3 * Z ^ 6
  else if i ∈ ({6, 9} : Finset ℕ) then
    1 / 6 * X * Y - 1 / 18 * X * Y ^ 3 - 2 / 45 * X * Y ^ 3 * Z ^ 6
  else 1 / 18 * X * Y ^ 3 + 1 / 90 * X * Y ^ 3 * Z ^ 6

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/AppendixC.lean:70 ADR11.lim_pseF”. -/
noncomputable def port_nonbinary_appendixc_lim_pseF (i : ℕ) (X Y Z : ℝ) : ℝ :=
  if i = 1 then 1 - 2 / 3 * X - 2 / 3 * Y + 4 / 9 * X * Y - 2 / 45 * X * Y * Z ^ 6
  else if i ∈ ({2, 3} : Finset ℕ) then 1 / 3 * Y - 5 / 18 * X * Y + 1 / 90 * X * Y * Z ^ 6
  else if i ∈ ({4, 13} : Finset ℕ) then 1 / 3 * X - 5 / 18 * X * Y + 1 / 90 * X * Y * Z ^ 6
  else if i ∈ ({8, 11} : Finset ℕ) then 1 / 9 * X * Y - 2 / 45 * X * Y * Z ^ 6
  else 1 / 18 * X * Y + 1 / 90 * X * Y * Z ^ 6

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/AppendixC.lean:78 ADR11.lim_balF_eq”. -/
theorem port_nonbinary_appendixc_lim_balF_eq (τ : SpeciesTree (Fin 5)) (hτ : τ.clusters =
    balanced5) {i : ℕ}
    (hi : i ∈ Icc 1 15) :
    u τ i = port_nonbinary_appendixc_lim_balF i (exp (-τ.length {0, 1})) (exp (-τ.length {0, 1, 2}))
      (exp (-τ.length {3, 4})) := by
  obtain ⟨h1, h2, h3, h4, h13, h5, h6, h9, h12, h7, h8, h10, h11, h14, h15⟩ := equation11 τ hτ
  obtain ⟨hi1, hi15⟩ := mem_Icc.1 hi
  interval_cases i <;>
    simp only [port_nonbinary_appendixc_lim_balF, h1, h2, h3, h4, h13, h5, h6, h9, h12, h7, h8,
      h10, h11, h14, h15,
      Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff, or_false, or_true, ↓reduceIte]

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/AppendixC.lean:89 ADR11.lim_catF_eq”. -/
theorem port_nonbinary_appendixc_lim_catF_eq (τ : SpeciesTree (Fin 5)) (hτ : τ.clusters =
    caterpillar5) {i : ℕ}
    (hi : i ∈ Icc 1 15) :
    u τ i = port_nonbinary_appendixc_lim_catF i (exp (-τ.length {0, 1})) (exp (-τ.length {0, 1, 2}))
      (exp (-τ.length {0, 1, 2, 3})) := by
  obtain ⟨h1, h2, h3, h4, h13, h5, h12, h6, h9, h7, h8, h10, h11, h14, h15⟩ := equation12 τ hτ
  obtain ⟨hi1, hi15⟩ := mem_Icc.1 hi
  interval_cases i <;>
    simp only [port_nonbinary_appendixc_lim_catF, h1, h2, h3, h4, h13, h5, h12, h6, h9, h7, h8,
      h10, h11, h14, h15,
      Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff, or_false, or_true, ↓reduceIte]

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/AppendixC.lean:100 ADR11.lim_pseF_eq”. -/
theorem port_nonbinary_appendixc_lim_pseF_eq (τ : SpeciesTree (Fin 5)) (hτ : τ.clusters =
    pseudocaterpillar5)
    {i : ℕ} (hi : i ∈ Icc 1 15) :
    u τ i = port_nonbinary_appendixc_lim_pseF i (exp (-τ.length {0, 1})) (exp (-τ.length {3, 4}))
      (exp (-τ.length {0, 1, 3, 4})) := by
  obtain ⟨h1, h2, h3, h4, h13, h5, h6, h7, h9, h10, h12, h14, h15, h8, h11⟩ := equation13 τ hτ
  obtain ⟨hi1, hi15⟩ := mem_Icc.1 hi
  interval_cases i <;>
    simp only [port_nonbinary_appendixc_lim_pseF, h1, h2, h3, h4, h13, h5, h6, h7, h9, h10, h12,
      h14, h15, h8, h11,
      Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff, or_false, or_true, ↓reduceIte]

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/AppendixC.lean:115 ADR11.lim_u_eq”. -/
theorem port_nonbinary_appendixc_lim_u_eq (σ : SpeciesTree (Fin 5)) {H : Finset (Finset (Fin 5))}
    (hH : IsHierarchy H) (hsub : σ.clusters ⊆ H) (i : ℕ) (A B C : Finset (Fin 5))
    (F : ℝ → ℝ → ℝ → ℝ) (hF : Continuous fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2)
    (hτ : ∀ τ : SpeciesTree (Fin 5), τ.clusters = H →
      u τ i = F (exp (-τ.length A)) (exp (-τ.length B)) (exp (-τ.length C))) :
    u σ i = F (exp (-if A ∈ σ.clusters then σ.length A else 0))
      (exp (-if B ∈ σ.clusters then σ.length B else 0))
      (exp (-if C ∈ σ.clusters then σ.length C else 0)) :=
  lim_unrootedDist_eq σ hH hsub (T5 i) (fun ℓ => F (exp (-ℓ A)) (exp (-ℓ B)) (exp (-ℓ C))) hτ
    (hF.comp ((lim_continuous_length σ A).neg.rexp.prodMk
      ((lim_continuous_length σ B).neg.rexp.prodMk
        (lim_continuous_length σ C).neg.rexp))).continuousAt

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/AppendixC.lean:130 ADR11.lim_u_bal”. -/
theorem port_nonbinary_appendixc_lim_u_bal (σ : SpeciesTree (Fin 5)) (hσ : σ.clusters ⊆ balanced5)
    {i : ℕ}
    (hi : i ∈ Icc 1 15) :
    u σ i = port_nonbinary_appendixc_lim_balF i
      (exp (-if ({0, 1} : Finset (Fin 5)) ∈ σ.clusters then σ.length {0, 1} else 0))
      (exp (-if ({0, 1, 2} : Finset (Fin 5)) ∈ σ.clusters then σ.length {0, 1, 2} else 0))
      (exp (-if ({3, 4} : Finset (Fin 5)) ∈ σ.clusters then σ.length {3, 4} else 0)) :=
  port_nonbinary_appendixc_lim_u_eq σ ⟨by decide, by decide, by decide, by decide⟩ hσ i _ _ _
    (port_nonbinary_appendixc_lim_balF i)
    (by unfold port_nonbinary_appendixc_lim_balF; split_ifs <;> fun_prop) fun τ hτ =>
      port_nonbinary_appendixc_lim_balF_eq τ hτ hi

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/AppendixC.lean:141 ADR11.lim_u_cat”. -/
theorem port_nonbinary_appendixc_lim_u_cat (σ : SpeciesTree (Fin 5)) (hσ : σ.clusters ⊆
    caterpillar5) {i : ℕ}
    (hi : i ∈ Icc 1 15) :
    u σ i = port_nonbinary_appendixc_lim_catF i
      (exp (-if ({0, 1} : Finset (Fin 5)) ∈ σ.clusters then σ.length {0, 1} else 0))
      (exp (-if ({0, 1, 2} : Finset (Fin 5)) ∈ σ.clusters then σ.length {0, 1, 2} else 0))
      (exp (-if ({0, 1, 2, 3} : Finset (Fin 5)) ∈ σ.clusters then σ.length {0, 1, 2, 3}
        else 0)) :=
  port_nonbinary_appendixc_lim_u_eq σ ⟨by decide, by decide, by decide, by decide⟩ hσ i _ _ _
    (port_nonbinary_appendixc_lim_catF i)
    (by unfold port_nonbinary_appendixc_lim_catF; split_ifs <;> fun_prop) fun τ hτ =>
      port_nonbinary_appendixc_lim_catF_eq τ hτ hi

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/AppendixC.lean:153 ADR11.lim_u_pse”. -/
theorem port_nonbinary_appendixc_lim_u_pse (σ : SpeciesTree (Fin 5)) (hσ : σ.clusters ⊆
    pseudocaterpillar5)
    {i : ℕ} (hi : i ∈ Icc 1 15) :
    u σ i = port_nonbinary_appendixc_lim_pseF i
      (exp (-if ({0, 1} : Finset (Fin 5)) ∈ σ.clusters then σ.length {0, 1} else 0))
      (exp (-if ({3, 4} : Finset (Fin 5)) ∈ σ.clusters then σ.length {3, 4} else 0))
      (exp (-if ({0, 1, 3, 4} : Finset (Fin 5)) ∈ σ.clusters then σ.length {0, 1, 3, 4}
        else 0)) :=
  port_nonbinary_appendixc_lim_u_eq σ ⟨by decide, by decide, by decide, by decide⟩ hσ i _ _ _
    (port_nonbinary_appendixc_lim_pseF i)
    (by unfold port_nonbinary_appendixc_lim_pseF; split_ifs <;> fun_prop) fun τ hτ =>
      port_nonbinary_appendixc_lim_pseF_eq τ hτ hi

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/AppendixC.lean:175 ADR11.table7”. -/
theorem table7 (σ : SpeciesTree (Fin 5)) (i : ℕ) (hi : i ∈ Icc 1 15) :
    (σ.clusters = polytomy5 1 → u σ i = 1 / 15) ∧
    (σ.clusters = polytomy5 2 →
      let Z := exp (-σ.length {3, 4})
      u σ i = if i ∈ ({1, 4, 13} : Finset ℕ) then 1 / 3 - 4 / 15 * Z else 1 / 15 * Z) ∧
    (σ.clusters = polytomy5 3 →
      let Z := exp (-σ.length {0, 1, 2, 3})
      u σ i = if i ∈ ({3, 6, 9} : Finset ℕ) then 1 / 9 - 2 / 45 * Z ^ 6
        else 1 / 18 + 1 / 90 * Z ^ 6) ∧
    (σ.clusters = polytomy5 4 →
      let Y := exp (-σ.length {0, 1, 2})
      u σ i = if i ∈ ({1, 4, 13} : Finset ℕ) then 1 / 3 - 1 / 3 * Y + 1 / 15 * Y ^ 3
        else if i ∈ ({2, 3, 5, 6, 9, 12} : Finset ℕ) then 1 / 6 * Y - 1 / 10 * Y ^ 3
        else 1 / 15 * Y ^ 3) ∧
    (σ.clusters = polytomy5 5 →
      let X := exp (-σ.length {0, 1})
      let Y := exp (-σ.length {3, 4})
      u σ i = if i = 1 then 1 - 2 / 3 * X - 2 / 3 * Y + 2 / 5 * X * Y
        else if i ∈ ({2, 3} : Finset ℕ) then 1 / 3 * Y - 4 / 15 * X * Y
        else if i ∈ ({4, 13} : Finset ℕ) then 1 / 3 * X - 4 / 15 * X * Y
        else 1 / 15 * X * Y) ∧
    (σ.clusters = polytomy5 6 →
      let X := exp (-σ.length {0, 1})
      let Y := exp (-σ.length {0, 1, 2})
      u σ i = if i = 1 then 1 - 2 / 3 * X - 2 / 3 * Y + 1 / 3 * X * Y + 1 / 15 * X * Y ^ 3
        else if i ∈ ({2, 3} : Finset ℕ) then 1 / 3 * Y - 1 / 6 * X * Y - 1 / 10 * X * Y ^ 3
        else if i ∈ ({4, 13} : Finset ℕ) then 1 / 3 * X - 1 / 3 * X * Y + 1 / 15 * X * Y ^ 3
        else if i ∈ ({5, 6, 9, 12} : Finset ℕ) then 1 / 6 * X * Y - 1 / 10 * X * Y ^ 3
        else 1 / 15 * X * Y ^ 3) ∧
    (σ.clusters = polytomy5 7 →
      let X := exp (-σ.length {0, 1})
      let Z := exp (-σ.length {0, 1, 3, 4})
      u σ i = if i = 1 then 1 / 3 - 2 / 9 * X - 2 / 45 * X * Z ^ 6
        else if i ∈ ({2, 3} : Finset ℕ) then 1 / 3 - 5 / 18 * X + 1 / 90 * X * Z ^ 6
        else if i ∈ ({8, 11} : Finset ℕ) then 1 / 9 * X - 2 / 45 * X * Z ^ 6
        else 1 / 18 * X + 1 / 90 * X * Z ^ 6) ∧
    (σ.clusters = polytomy5 8 →
      let Y := exp (-σ.length {0, 1, 2})
      let Z := exp (-σ.length {3, 4})
      u σ i = if i ∈ ({1, 4, 13} : Finset ℕ) then 1 / 3 - 1 / 3 * Y * Z + 1 / 15 * Y ^ 3 * Z
        else if i ∈ ({2, 3, 5, 6, 9, 12} : Finset ℕ) then 1 / 6 * Y * Z - 1 / 10 * Y ^ 3 * Z
        else 1 / 15 * Y ^ 3 * Z) ∧
    (σ.clusters = polytomy5 9 →
      let Y := exp (-σ.length {0, 1, 2})
      let Z := exp (-σ.length {0, 1, 2, 3})
      u σ i = if i ∈ ({1, 4, 13} : Finset ℕ) then
          1 / 3 - 1 / 3 * Y + 1 / 18 * Y ^ 3 + 1 / 90 * Y ^ 3 * Z ^ 6
        else if i ∈ ({2, 5, 12} : Finset ℕ) then
          1 / 6 * Y - 1 / 9 * Y ^ 3 + 1 / 90 * Y ^ 3 * Z ^ 6
        else if i ∈ ({3, 6, 9} : Finset ℕ) then
          1 / 6 * Y - 1 / 18 * Y ^ 3 - 2 / 45 * Y ^ 3 * Z ^ 6
        else 1 / 18 * Y ^ 3 + 1 / 90 * Y ^ 3 * Z ^ 6) := by
  obtain ⟨hi1, hi15⟩ := Finset.mem_Icc.1 hi
  refine ⟨fun hσ => ?_, fun hσ => ?_, fun hσ => ?_, fun hσ => ?_, fun hσ => ?_, fun hσ => ?_,
    fun hσ => ?_, fun hσ => ?_, fun hσ => ?_⟩ <;> (try dsimp only)
  on_goal 1 =>
    rw [port_nonbinary_appendixc_lim_u_bal σ (by rw [hσ]; decide) hi, hσ]
    simp only [show ({0, 1} : Finset (Fin 5)) ∉ polytomy5 1 by decide,
      show ({0, 1, 2} : Finset (Fin 5)) ∉ polytomy5 1 by decide,
      show ({3, 4} : Finset (Fin 5)) ∉ polytomy5 1 by decide, ↓reduceIte, neg_zero,
      exp_zero]
  on_goal 2 =>
    rw [port_nonbinary_appendixc_lim_u_bal σ (by rw [hσ]; decide) hi, hσ]
    simp only [show ({0, 1} : Finset (Fin 5)) ∉ polytomy5 2 by decide,
      show ({0, 1, 2} : Finset (Fin 5)) ∉ polytomy5 2 by decide,
      show ({3, 4} : Finset (Fin 5)) ∈ polytomy5 2 by decide, ↓reduceIte, neg_zero,
      exp_zero]
  on_goal 3 =>
    rw [port_nonbinary_appendixc_lim_u_cat σ (by rw [hσ]; decide) hi, hσ]
    simp only [show ({0, 1} : Finset (Fin 5)) ∉ polytomy5 3 by decide,
      show ({0, 1, 2} : Finset (Fin 5)) ∉ polytomy5 3 by decide,
      show ({0, 1, 2, 3} : Finset (Fin 5)) ∈ polytomy5 3 by decide, ↓reduceIte, neg_zero,
      exp_zero]
  on_goal 4 =>
    rw [port_nonbinary_appendixc_lim_u_bal σ (by rw [hσ]; decide) hi, hσ]
    simp only [show ({0, 1} : Finset (Fin 5)) ∉ polytomy5 4 by decide,
      show ({0, 1, 2} : Finset (Fin 5)) ∈ polytomy5 4 by decide,
      show ({3, 4} : Finset (Fin 5)) ∉ polytomy5 4 by decide, ↓reduceIte, neg_zero,
      exp_zero]
  on_goal 5 =>
    rw [port_nonbinary_appendixc_lim_u_pse σ (by rw [hσ]; decide) hi, hσ]
    simp only [show ({0, 1} : Finset (Fin 5)) ∈ polytomy5 5 by decide,
      show ({3, 4} : Finset (Fin 5)) ∈ polytomy5 5 by decide,
      show ({0, 1, 3, 4} : Finset (Fin 5)) ∉ polytomy5 5 by decide, ↓reduceIte, neg_zero,
      exp_zero]
  on_goal 6 =>
    rw [port_nonbinary_appendixc_lim_u_bal σ (by rw [hσ]; decide) hi, hσ]
    simp only [show ({0, 1} : Finset (Fin 5)) ∈ polytomy5 6 by decide,
      show ({0, 1, 2} : Finset (Fin 5)) ∈ polytomy5 6 by decide,
      show ({3, 4} : Finset (Fin 5)) ∉ polytomy5 6 by decide, ↓reduceIte, neg_zero,
      exp_zero]
  on_goal 7 =>
    rw [port_nonbinary_appendixc_lim_u_pse σ (by rw [hσ]; decide) hi, hσ]
    simp only [show ({0, 1} : Finset (Fin 5)) ∈ polytomy5 7 by decide,
      show ({3, 4} : Finset (Fin 5)) ∉ polytomy5 7 by decide,
      show ({0, 1, 3, 4} : Finset (Fin 5)) ∈ polytomy5 7 by decide, ↓reduceIte, neg_zero,
      exp_zero]
  on_goal 8 =>
    rw [port_nonbinary_appendixc_lim_u_bal σ (by rw [hσ]; decide) hi, hσ]
    simp only [show ({0, 1} : Finset (Fin 5)) ∉ polytomy5 8 by decide,
      show ({0, 1, 2} : Finset (Fin 5)) ∈ polytomy5 8 by decide,
      show ({3, 4} : Finset (Fin 5)) ∈ polytomy5 8 by decide, ↓reduceIte, neg_zero,
      exp_zero]
  on_goal 9 =>
    rw [port_nonbinary_appendixc_lim_u_cat σ (by rw [hσ]; decide) hi, hσ]
    simp only [show ({0, 1} : Finset (Fin 5)) ∉ polytomy5 9 by decide,
      show ({0, 1, 2} : Finset (Fin 5)) ∈ polytomy5 9 by decide,
      show ({0, 1, 2, 3} : Finset (Fin 5)) ∈ polytomy5 9 by decide, ↓reduceIte, neg_zero,
      exp_zero]
  all_goals
    interval_cases i <;>
      simp only [port_nonbinary_appendixc_lim_balF, port_nonbinary_appendixc_lim_catF,
        port_nonbinary_appendixc_lim_pseF, Finset.mem_insert, Finset.mem_singleton,
        Nat.reduceEqDiff, or_false, or_true, ↓reduceIte] <;>
      ring

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/AppendixC.lean:295 ADR11.polytomyClass”. -/
def polytomyClass : ℕ → ℕ → ℕ
  | 1, _ => 1
  | 2, i => if i ∈ ({1, 4, 13} : Finset ℕ) then 1 else 2
  | 3, i => if i ∈ ({3, 6, 9} : Finset ℕ) then 3 else 1
  | 4, i => if i ∈ ({1, 4, 13} : Finset ℕ) then 1
      else if i ∈ ({2, 3, 5, 6, 9, 12} : Finset ℕ) then 2 else 7
  | 5, i => if i = 1 then 1 else if i ∈ ({2, 3} : Finset ℕ) then 2
      else if i ∈ ({4, 13} : Finset ℕ) then 4 else 5
  | 6, i => if i = 1 then 1 else if i ∈ ({2, 3} : Finset ℕ) then 2
      else if i ∈ ({4, 13} : Finset ℕ) then 4 else if i ∈ ({5, 6, 9, 12} : Finset ℕ) then 5 else 7
  | 7, i => if i = 1 then 1 else if i ∈ ({2, 3} : Finset ℕ) then 2
      else if i ∈ ({8, 11} : Finset ℕ) then 8 else 4
  | 8, i => if i ∈ ({1, 4, 13} : Finset ℕ) then 1
      else if i ∈ ({2, 3, 5, 6, 9, 12} : Finset ℕ) then 2 else 7
  | 9, i => if i ∈ ({1, 4, 13} : Finset ℕ) then 1 else if i ∈ ({2, 5, 12} : Finset ℕ) then 2
      else if i ∈ ({3, 6, 9} : Finset ℕ) then 3 else 7
  | _, i => i

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/AppendixC.lean:316 ADR11.appc_bounds”. -/
theorem port_nonbinary_appendixc_appc_bounds (σ : SpeciesTree (Fin 5)) {A : Finset (Fin 5)}
    (hA : A ∈ σ.clusters) (hne : A ≠ univ) : 0 < exp (-σ.length A) ∧ exp (-σ.length A) < 1 :=
  ⟨exp_pos _, Real.exp_lt_one_iff.2 (neg_lt_zero.2 (σ.length_pos A hA hne))⟩

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/AppendixC.lean:322 ADR11.appc_exists”. -/
theorem port_nonbinary_appendixc_appc_exists (H : Finset (Finset (Fin 5))) (h₁ : univ ∈ H)
    (h₂ : ∀ x : Fin 5, {x} ∈ H) (h₃ : ∀ A ∈ H, A.Nonempty)
    (h₄ : ∀ A ∈ H, ∀ B ∈ H, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B) (A B : Finset (Fin 5))
    (hA : 2 ≤ #A) (hB : 2 ≤ #B) (hAB : A ≠ B) (a b : ℝ) (ha : 0 < a) (ha1 : a < 1)
    (hb : 0 < b) (hb1 : b < 1) :
    ∃ σ : SpeciesTree (Fin 5), σ.clusters = H ∧ exp (-σ.length A) = a ∧
      exp (-σ.length B) = b := by
  refine ⟨SpeciesTree.ofLengths H (fun C => if C = A then -log a else -log b) h₁ h₂ h₃ h₄
    (fun C _ _ _ => ?_), rfl, ?_, ?_⟩
  · split_ifs
    exacts [neg_pos.2 (log_neg ha ha1), neg_pos.2 (log_neg hb hb1)]
  · simp [SpeciesTree.ofLengths, show ¬ #A ≤ 1 by omega, exp_log ha]
  · simp [SpeciesTree.ofLengths, show ¬ #B ≤ 1 by omega, hAB.symm, exp_log hb]

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/AppendixC.lean:337 ADR11.appc_vals2”. -/
theorem port_nonbinary_appendixc_appc_vals2 (σ : SpeciesTree (Fin 5)) (h : σ.clusters = polytomy5
    2) :
    let Z := exp (-σ.length {3, 4})
    0 < Z ∧ Z < 1 ∧ u σ 1 = 1 / 3 - 4 / 15 * Z ∧ u σ 2 = 1 / 15 * Z := by
  obtain ⟨hZ, hZ1⟩ := port_nonbinary_appendixc_appc_bounds σ (A := {3, 4}) (by rw [h]; decide) (by
    decide)
  have e1 := (table7 σ 1 (by decide)).2.1 h
  have e2 := (table7 σ 2 (by decide)).2.1 h
  simp only at e1 e2 ⊢
  norm_num at e1 e2
  exact ⟨hZ, hZ1, by linarith, by linarith⟩

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/AppendixC.lean:348 ADR11.appc_vals3”. -/
theorem port_nonbinary_appendixc_appc_vals3 (σ : SpeciesTree (Fin 5)) (h : σ.clusters = polytomy5
    3) :
    let Z := exp (-σ.length {0, 1, 2, 3})
    0 < Z ∧ Z < 1 ∧ u σ 1 = 1 / 18 + 1 / 90 * Z ^ 6 ∧ u σ 3 = 1 / 9 - 2 / 45 * Z ^ 6 := by
  obtain ⟨hZ, hZ1⟩ := port_nonbinary_appendixc_appc_bounds σ (A := {0, 1, 2, 3}) (by
    rw [h]
    decide) (by decide)
  have e1 := (table7 σ 1 (by decide)).2.2.1 h
  have e3 := (table7 σ 3 (by decide)).2.2.1 h
  simp only at e1 e3 ⊢
  norm_num at e1 e3
  exact ⟨hZ, hZ1, by linarith, by linarith⟩

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/AppendixC.lean:359 ADR11.appc_vals4”. -/
theorem port_nonbinary_appendixc_appc_vals4 (σ : SpeciesTree (Fin 5)) (h : σ.clusters = polytomy5
    4) :
    let Y := exp (-σ.length {0, 1, 2})
    0 < Y ∧ Y < 1 ∧ u σ 1 = 1 / 3 - 1 / 3 * Y + 1 / 15 * Y ^ 3 ∧
      u σ 2 = 1 / 6 * Y - 1 / 10 * Y ^ 3 ∧ u σ 7 = 1 / 15 * Y ^ 3 := by
  obtain ⟨hY, hY1⟩ := port_nonbinary_appendixc_appc_bounds σ (A := {0, 1, 2}) (by rw [h]; decide)
    (by decide)
  have e1 := (table7 σ 1 (by decide)).2.2.2.1 h
  have e2 := (table7 σ 2 (by decide)).2.2.2.1 h
  have e7 := (table7 σ 7 (by decide)).2.2.2.1 h
  simp only at e1 e2 e7 ⊢
  norm_num at e1 e2 e7
  exact ⟨hY, hY1, by linarith, by linarith, by linarith⟩

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/AppendixC.lean:372 ADR11.appc_vals5”. -/
theorem port_nonbinary_appendixc_appc_vals5 (σ : SpeciesTree (Fin 5)) (h : σ.clusters = polytomy5
    5) :
    let X := exp (-σ.length {0, 1})
    let Y := exp (-σ.length {3, 4})
    0 < X ∧ X < 1 ∧ 0 < Y ∧ Y < 1 ∧ u σ 1 = 1 - 2 / 3 * X - 2 / 3 * Y + 2 / 5 * X * Y ∧
      u σ 2 = 1 / 3 * Y - 4 / 15 * X * Y ∧ u σ 4 = 1 / 3 * X - 4 / 15 * X * Y ∧
      u σ 5 = 1 / 15 * X * Y := by
  obtain ⟨hX, hX1⟩ := port_nonbinary_appendixc_appc_bounds σ (A := {0, 1}) (by rw [h]; decide) (by
    decide)
  obtain ⟨hY, hY1⟩ := port_nonbinary_appendixc_appc_bounds σ (A := {3, 4}) (by rw [h]; decide) (by
    decide)
  have e1 := (table7 σ 1 (by decide)).2.2.2.2.1 h
  have e2 := (table7 σ 2 (by decide)).2.2.2.2.1 h
  have e4 := (table7 σ 4 (by decide)).2.2.2.2.1 h
  have e5 := (table7 σ 5 (by decide)).2.2.2.2.1 h
  simp only at e1 e2 e4 e5 ⊢
  norm_num at e1 e2 e4 e5
  exact ⟨hX, hX1, hY, hY1, by linarith, by linarith, by linarith, by linarith⟩

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/AppendixC.lean:389 ADR11.appc_vals6”. -/
theorem port_nonbinary_appendixc_appc_vals6 (σ : SpeciesTree (Fin 5)) (h : σ.clusters = polytomy5
    6) :
    let X := exp (-σ.length {0, 1})
    let Y := exp (-σ.length {0, 1, 2})
    0 < X ∧ X < 1 ∧ 0 < Y ∧ Y < 1 ∧
      u σ 1 = 1 - 2 / 3 * X - 2 / 3 * Y + 1 / 3 * X * Y + 1 / 15 * X * Y ^ 3 ∧
      u σ 2 = 1 / 3 * Y - 1 / 6 * X * Y - 1 / 10 * X * Y ^ 3 ∧
      u σ 4 = 1 / 3 * X - 1 / 3 * X * Y + 1 / 15 * X * Y ^ 3 ∧
      u σ 5 = 1 / 6 * X * Y - 1 / 10 * X * Y ^ 3 ∧ u σ 7 = 1 / 15 * X * Y ^ 3 := by
  obtain ⟨hX, hX1⟩ := port_nonbinary_appendixc_appc_bounds σ (A := {0, 1}) (by rw [h]; decide) (by
    decide)
  obtain ⟨hY, hY1⟩ := port_nonbinary_appendixc_appc_bounds σ (A := {0, 1, 2}) (by rw [h]; decide)
    (by decide)
  have e1 := (table7 σ 1 (by decide)).2.2.2.2.2.1 h
  have e2 := (table7 σ 2 (by decide)).2.2.2.2.2.1 h
  have e4 := (table7 σ 4 (by decide)).2.2.2.2.2.1 h
  have e5 := (table7 σ 5 (by decide)).2.2.2.2.2.1 h
  have e7 := (table7 σ 7 (by decide)).2.2.2.2.2.1 h
  simp only at e1 e2 e4 e5 e7 ⊢
  norm_num at e1 e2 e4 e5 e7
  exact ⟨hX, hX1, hY, hY1, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/AppendixC.lean:409 ADR11.appc_vals7”. -/
theorem port_nonbinary_appendixc_appc_vals7 (σ : SpeciesTree (Fin 5)) (h : σ.clusters = polytomy5
    7) :
    let X := exp (-σ.length {0, 1})
    let Z := exp (-σ.length {0, 1, 3, 4})
    0 < X ∧ X < 1 ∧ 0 < Z ∧ Z < 1 ∧ u σ 1 = 1 / 3 - 2 / 9 * X - 2 / 45 * X * Z ^ 6 ∧
      u σ 2 = 1 / 3 - 5 / 18 * X + 1 / 90 * X * Z ^ 6 ∧
      u σ 4 = 1 / 18 * X + 1 / 90 * X * Z ^ 6 ∧ u σ 8 = 1 / 9 * X - 2 / 45 * X * Z ^ 6 := by
  obtain ⟨hX, hX1⟩ := port_nonbinary_appendixc_appc_bounds σ (A := {0, 1}) (by rw [h]; decide) (by
    decide)
  obtain ⟨hZ, hZ1⟩ := port_nonbinary_appendixc_appc_bounds σ (A := {0, 1, 3, 4}) (by
    rw [h]
    decide) (by decide)
  have e1 := (table7 σ 1 (by decide)).2.2.2.2.2.2.1 h
  have e2 := (table7 σ 2 (by decide)).2.2.2.2.2.2.1 h
  have e4 := (table7 σ 4 (by decide)).2.2.2.2.2.2.1 h
  have e8 := (table7 σ 8 (by decide)).2.2.2.2.2.2.1 h
  simp only at e1 e2 e4 e8 ⊢
  norm_num at e1 e2 e4 e8
  exact ⟨hX, hX1, hZ, hZ1, by linarith, by linarith, by linarith, by linarith⟩

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/AppendixC.lean:426 ADR11.appc_vals8”. -/
theorem port_nonbinary_appendixc_appc_vals8 (σ : SpeciesTree (Fin 5)) (h : σ.clusters = polytomy5
    8) :
    let Y := exp (-σ.length {0, 1, 2})
    let Z := exp (-σ.length {3, 4})
    0 < Y ∧ Y < 1 ∧ 0 < Z ∧ Z < 1 ∧ u σ 1 = 1 / 3 - 1 / 3 * Y * Z + 1 / 15 * Y ^ 3 * Z ∧
      u σ 2 = 1 / 6 * Y * Z - 1 / 10 * Y ^ 3 * Z ∧ u σ 7 = 1 / 15 * Y ^ 3 * Z := by
  obtain ⟨hY, hY1⟩ := port_nonbinary_appendixc_appc_bounds σ (A := {0, 1, 2}) (by rw [h]; decide)
    (by decide)
  obtain ⟨hZ, hZ1⟩ := port_nonbinary_appendixc_appc_bounds σ (A := {3, 4}) (by rw [h]; decide) (by
    decide)
  have e1 := (table7 σ 1 (by decide)).2.2.2.2.2.2.2.1 h
  have e2 := (table7 σ 2 (by decide)).2.2.2.2.2.2.2.1 h
  have e7 := (table7 σ 7 (by decide)).2.2.2.2.2.2.2.1 h
  simp only at e1 e2 e7 ⊢
  norm_num at e1 e2 e7
  exact ⟨hY, hY1, hZ, hZ1, by linarith, by linarith, by linarith⟩

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/AppendixC.lean:441 ADR11.appc_vals9”. -/
theorem port_nonbinary_appendixc_appc_vals9 (σ : SpeciesTree (Fin 5)) (h : σ.clusters = polytomy5
    9) :
    let Y := exp (-σ.length {0, 1, 2})
    let Z := exp (-σ.length {0, 1, 2, 3})
    0 < Y ∧ Y < 1 ∧ 0 < Z ∧ Z < 1 ∧
      u σ 1 = 1 / 3 - 1 / 3 * Y + 1 / 18 * Y ^ 3 + 1 / 90 * Y ^ 3 * Z ^ 6 ∧
      u σ 2 = 1 / 6 * Y - 1 / 9 * Y ^ 3 + 1 / 90 * Y ^ 3 * Z ^ 6 ∧
      u σ 3 = 1 / 6 * Y - 1 / 18 * Y ^ 3 - 2 / 45 * Y ^ 3 * Z ^ 6 ∧
      u σ 7 = 1 / 18 * Y ^ 3 + 1 / 90 * Y ^ 3 * Z ^ 6 := by
  obtain ⟨hY, hY1⟩ := port_nonbinary_appendixc_appc_bounds σ (A := {0, 1, 2}) (by rw [h]; decide)
    (by decide)
  obtain ⟨hZ, hZ1⟩ := port_nonbinary_appendixc_appc_bounds σ (A := {0, 1, 2, 3}) (by
    rw [h]
    decide) (by decide)
  have e1 := (table7 σ 1 (by decide)).2.2.2.2.2.2.2.2 h
  have e2 := (table7 σ 2 (by decide)).2.2.2.2.2.2.2.2 h
  have e3 := (table7 σ 3 (by decide)).2.2.2.2.2.2.2.2 h
  have e7 := (table7 σ 7 (by decide)).2.2.2.2.2.2.2.2 h
  simp only at e1 e2 e3 e7 ⊢
  norm_num at e1 e2 e3 e7
  exact ⟨hY, hY1, hZ, hZ1, by linarith, by linarith, by linarith, by linarith⟩

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/AppendixC.lean:461 ADR11.appc_cls_mem”. -/
theorem port_nonbinary_appendixc_appc_cls_mem : ∀ k ∈ Icc 1 9, ∀ i ∈ Icc 1 15, polytomyClass k i ∈
    Icc 1 15 := by
  decide

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/AppendixC.lean:465 ADR11.appc_cls”. -/
theorem port_nonbinary_appendixc_appc_cls (k : ℕ) (hk : k ∈ Icc 1 9) (σ : SpeciesTree (Fin 5))
    (hσ : σ.clusters = polytomy5 k) (i : ℕ) (hi : i ∈ Icc 1 15) :
    u σ i = u σ (polytomyClass k i) := by
  have a := table7 σ i hi
  have b := table7 σ _ (port_nonbinary_appendixc_appc_cls_mem k hk i hi)
  obtain ⟨hi1, hi2⟩ := mem_Icc.1 hi
  obtain ⟨hk1, hk2⟩ := mem_Icc.1 hk
  interval_cases k
  · rw [a.1 hσ, b.1 hσ]
  · rw [a.2.1 hσ, b.2.1 hσ]
    interval_cases i <;> simp [polytomyClass]
  · rw [a.2.2.1 hσ, b.2.2.1 hσ]
    interval_cases i <;> simp [polytomyClass]
  · rw [a.2.2.2.1 hσ, b.2.2.2.1 hσ]
    interval_cases i <;> simp [polytomyClass]
  · rw [a.2.2.2.2.1 hσ, b.2.2.2.2.1 hσ]
    interval_cases i <;> simp [polytomyClass]
  · rw [a.2.2.2.2.2.1 hσ, b.2.2.2.2.2.1 hσ]
    interval_cases i <;> simp [polytomyClass]
  · rw [a.2.2.2.2.2.2.1 hσ, b.2.2.2.2.2.2.1 hσ]
    interval_cases i <;> simp [polytomyClass]
  · rw [a.2.2.2.2.2.2.2.1 hσ, b.2.2.2.2.2.2.2.1 hσ]
    interval_cases i <;> simp [polytomyClass]
  · rw [a.2.2.2.2.2.2.2.2 hσ, b.2.2.2.2.2.2.2.2 hσ]
    interval_cases i <;> simp [polytomyClass]

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/AppendixC.lean:494 ADR11.appc_distinct”. -/
theorem port_nonbinary_appendixc_appc_distinct (k : ℕ) (hk : k ∈ Icc 1 9) :
    ∃ σ : SpeciesTree (Fin 5), σ.clusters = polytomy5 k ∧
      ∀ a ∈ (Icc 1 15).image (polytomyClass k), ∀ b ∈ (Icc 1 15).image (polytomyClass k),
        u σ a = u σ b → a = b := by
  obtain ⟨hk1, hk2⟩ := mem_Icc.1 hk
  interval_cases k
  · obtain ⟨σ, hσ, -, -⟩ := port_nonbinary_appendixc_appc_exists (polytomy5 1) (by decide) (by
    decide) (by decide)
      (by decide) {0, 1} {0, 1, 2} (by decide) (by decide) (by decide) (1 / 2) (1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine ⟨σ, hσ, ?_⟩
    rw [show (Icc 1 15).image (polytomyClass 1) = {1} by decide]
    intro a ha b hb _
    rw [mem_singleton.1 ha, mem_singleton.1 hb]
  · obtain ⟨σ, hσ, hz, -⟩ := port_nonbinary_appendixc_appc_exists (polytomy5 2) (by decide) (by
    decide) (by decide)
      (by decide) {3, 4} {0, 1} (by decide) (by decide) (by decide) (1 / 2) (1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨-, -, e1, e2⟩ := port_nonbinary_appendixc_appc_vals2 σ hσ
    rw [hz] at e1 e2
    norm_num at e1 e2
    refine ⟨σ, hσ, ?_⟩
    rw [show (Icc 1 15).image (polytomyClass 2) = {1, 2} by decide]
    intro a ha b hb e
    fin_cases ha <;> fin_cases hb <;> first | rfl | (exfalso; linarith)
  · obtain ⟨σ, hσ, hz, -⟩ := port_nonbinary_appendixc_appc_exists (polytomy5 3) (by decide) (by
    decide) (by decide)
      (by decide) {0, 1, 2, 3} {0, 1} (by decide) (by decide) (by decide) (1 / 2) (1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨-, -, e1, e3⟩ := port_nonbinary_appendixc_appc_vals3 σ hσ
    rw [hz] at e1 e3
    norm_num at e1 e3
    refine ⟨σ, hσ, ?_⟩
    rw [show (Icc 1 15).image (polytomyClass 3) = {1, 3} by decide]
    intro a ha b hb e
    fin_cases ha <;> fin_cases hb <;> first | rfl | (exfalso; linarith)
  · obtain ⟨σ, hσ, hy, -⟩ := port_nonbinary_appendixc_appc_exists (polytomy5 4) (by decide) (by
    decide) (by decide)
      (by decide) {0, 1, 2} {0, 1} (by decide) (by decide) (by decide) (1 / 2) (1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨-, -, e1, e2, e7⟩ := port_nonbinary_appendixc_appc_vals4 σ hσ
    rw [hy] at e1 e2 e7
    norm_num at e1 e2 e7
    refine ⟨σ, hσ, ?_⟩
    rw [show (Icc 1 15).image (polytomyClass 4) = {1, 2, 7} by decide]
    intro a ha b hb e
    fin_cases ha <;> fin_cases hb <;> first | rfl | (exfalso; linarith)
  · obtain ⟨σ, hσ, hx, hy⟩ := port_nonbinary_appendixc_appc_exists (polytomy5 5) (by decide) (by
    decide) (by decide)
      (by decide) {0, 1} {3, 4} (by decide) (by decide) (by decide) (1 / 2) (1 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨-, -, -, -, e1, e2, e4, e5⟩ := port_nonbinary_appendixc_appc_vals5 σ hσ
    rw [hx, hy] at e1 e2 e4 e5
    norm_num at e1 e2 e4 e5
    refine ⟨σ, hσ, ?_⟩
    rw [show (Icc 1 15).image (polytomyClass 5) = {1, 2, 4, 5} by decide]
    intro a ha b hb e
    fin_cases ha <;> fin_cases hb <;> first | rfl | (exfalso; linarith)
  · obtain ⟨σ, hσ, hx, hy⟩ := port_nonbinary_appendixc_appc_exists (polytomy5 6) (by decide) (by
    decide) (by decide)
      (by decide) {0, 1} {0, 1, 2} (by decide) (by decide) (by decide) (1 / 2) (1 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨-, -, -, -, e1, e2, e4, e5, e7⟩ := port_nonbinary_appendixc_appc_vals6 σ hσ
    rw [hx, hy] at e1 e2 e4 e5 e7
    norm_num at e1 e2 e4 e5 e7
    refine ⟨σ, hσ, ?_⟩
    rw [show (Icc 1 15).image (polytomyClass 6) = {1, 2, 4, 5, 7} by decide]
    intro a ha b hb e
    fin_cases ha <;> fin_cases hb <;> first | rfl | (exfalso; linarith)
  · obtain ⟨σ, hσ, hx, hz⟩ := port_nonbinary_appendixc_appc_exists (polytomy5 7) (by decide) (by
    decide) (by decide)
      (by decide) {0, 1} {0, 1, 3, 4} (by decide) (by decide) (by decide) (1 / 2) (1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨-, -, -, -, e1, e2, e4, e8⟩ := port_nonbinary_appendixc_appc_vals7 σ hσ
    rw [hx, hz] at e1 e2 e4 e8
    norm_num at e1 e2 e4 e8
    refine ⟨σ, hσ, ?_⟩
    rw [show (Icc 1 15).image (polytomyClass 7) = {1, 2, 4, 8} by decide]
    intro a ha b hb e
    fin_cases ha <;> fin_cases hb <;> first | rfl | (exfalso; linarith)
  · obtain ⟨σ, hσ, hy, hz⟩ := port_nonbinary_appendixc_appc_exists (polytomy5 8) (by decide) (by
    decide) (by decide)
      (by decide) {0, 1, 2} {3, 4} (by decide) (by decide) (by decide) (1 / 2) (1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨-, -, -, -, e1, e2, e7⟩ := port_nonbinary_appendixc_appc_vals8 σ hσ
    rw [hy, hz] at e1 e2 e7
    norm_num at e1 e2 e7
    refine ⟨σ, hσ, ?_⟩
    rw [show (Icc 1 15).image (polytomyClass 8) = {1, 2, 7} by decide]
    intro a ha b hb e
    fin_cases ha <;> fin_cases hb <;> first | rfl | (exfalso; linarith)
  · obtain ⟨σ, hσ, hy, hz⟩ := port_nonbinary_appendixc_appc_exists (polytomy5 9) (by decide) (by
    decide) (by decide)
      (by decide) {0, 1, 2} {0, 1, 2, 3} (by decide) (by decide) (by decide) (1 / 2) (1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨-, -, -, -, e1, e2, e3, e7⟩ := port_nonbinary_appendixc_appc_vals9 σ hσ
    rw [hy, hz] at e1 e2 e3 e7
    norm_num at e1 e2 e3 e7
    refine ⟨σ, hσ, ?_⟩
    rw [show (Icc 1 15).image (polytomyClass 9) = {1, 2, 3, 7} by decide]
    intro a ha b hb e
    fin_cases ha <;> fin_cases hb <;> first | rfl | (exfalso; linarith)

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/AppendixC.lean:593 ADR11.appc_C_eq”. -/
theorem port_nonbinary_appendixc_appc_C_eq (f : ℕ → ℝ) (cls : ℕ → ℕ) (m : ℕ) (R : Finset ℕ)
    (hcls : ∀ i ∈ Icc 1 15, f i = f (cls i)) (hm : m ∈ Icc 1 15)
    (hR : ∀ i ∈ Icc 1 15, cls i = m ∨ cls i ∈ R) (hmin : ∀ r ∈ R, f m < f r)
    (C : Finset ℕ) (hC : ∀ i, i ∈ C ↔ i ∈ Icc 1 15 ∧ ∀ j ∈ Icc 1 15, f i ≤ f j) :
    C = {i ∈ Icc 1 15 | cls i = m} := by
  have key : ∀ j ∈ Icc 1 15, cls j ≠ m → f m < f j := by
    intro j hj hne
    rw [hcls j hj]
    exact hmin _ ((hR j hj).resolve_left hne)
  ext i
  rw [hC, mem_filter]
  constructor
  · rintro ⟨hi, h⟩
    exact ⟨hi, by_contra fun hne => absurd (h m hm) (not_le.2 (key i hi hne))⟩
  · rintro ⟨hi, hc⟩
    refine ⟨hi, fun j hj => ?_⟩
    rw [hcls i hi, hc]
    by_cases hj' : cls j = m
    · rw [hcls j hj, hj']
    · exact (key j hj hj').le

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/AppendixC.lean:617 ADR11.appc_C2_eq”. -/
theorem port_nonbinary_appendixc_appc_C2_eq (f : ℕ → ℝ) (cls : ℕ → ℕ) (m m₂ : ℕ) (R : Finset ℕ)
    (hcls : ∀ i ∈ Icc 1 15, f i = f (cls i)) (hm₂ : m₂ ∈ Icc 1 15) (hcm₂ : cls m₂ = m₂)
    (hne : m₂ ≠ m) (hR : ∀ i ∈ Icc 1 15, cls i = m ∨ cls i = m₂ ∨ cls i ∈ R)
    (hmin : ∀ r ∈ R, f m₂ < f r) (C C₂ : Finset ℕ) (hC : C = {i ∈ Icc 1 15 | cls i = m})
    (hC₂ : ∀ i, i ∈ C₂ ↔ i ∈ Icc 1 15 ∧ i ∉ C ∧ ∀ j ∈ Icc 1 15, j ∉ C → f i ≤ f j) :
    C₂ = {i ∈ Icc 1 15 | cls i = m₂} := by
  subst hC
  have key : ∀ j ∈ Icc 1 15, cls j ≠ m → cls j ≠ m₂ → f m₂ < f j := by
    intro j hj h1 h2
    rw [hcls j hj]
    exact hmin _ (((hR j hj).resolve_left h1).resolve_left h2)
  ext i
  simp only [hC₂, mem_filter, not_and]
  constructor
  · rintro ⟨hi, hiC, h⟩
    refine ⟨hi, by_contra fun hne₂ => ?_⟩
    exact absurd (h m₂ hm₂ (fun _ => by rw [hcm₂]; exact hne))
      (not_le.2 (key i hi (hiC hi) hne₂))
  · rintro ⟨hi, hc⟩
    refine ⟨hi, fun _ => by rw [hc]; exact hne, fun j hj hjC => ?_⟩
    rw [hcls i hi, hc]
    by_cases hj' : cls j = m₂
    · rw [hcls j hj, hj']
    · exact (key j hj (hjC hj) hj').le

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/AppendixC.lean:643 ADR11.appc_cat_cls”. -/
theorem port_nonbinary_appendixc_appc_cat_cls (σ : SpeciesTree (Fin 5)) (hσ : σ.clusters =
    caterpillar5) :
    ∀ k ∈ Icc 1 15, u σ k = u σ (caterpillarClass k) := by
  obtain ⟨-, -, -, -, e13, -, e12, -, e9, -, e8, e10, e11, e14, e15⟩ := equation12 σ hσ
  intro k hk
  obtain ⟨hk1, hk2⟩ := mem_Icc.1 hk
  interval_cases k <;> simp only [caterpillarClass, e13, e12, e9, e8, e10, e11, e14, e15]

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/AppendixC.lean:651 ADR11.appc_bal_cls”. -/
theorem port_nonbinary_appendixc_appc_bal_cls (σ : SpeciesTree (Fin 5)) (hσ : σ.clusters =
    balanced5) :
    ∀ k ∈ Icc 1 15, u σ k = u σ (balancedClass k) := by
  obtain ⟨-, -, e3, -, e13, -, e6, e9, e12, -, e8, e10, e11, e14, e15⟩ := equation11 σ hσ
  intro k hk
  obtain ⟨hk1, hk2⟩ := mem_Icc.1 hk
  interval_cases k <;> simp only [balancedClass, e3, e13, e6, e9, e12, e8, e10, e11, e14, e15]

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/AppendixC.lean:659 ADR11.appc_pse_cls”. -/
theorem port_nonbinary_appendixc_appc_pse_cls (σ : SpeciesTree (Fin 5)) (hσ : σ.clusters =
    pseudocaterpillar5) :
    ∀ k ∈ Icc 1 15, u σ k = u σ (pseudocaterpillarClass k) := by
  obtain ⟨-, -, e3, -, e13, -, e6, e7, e9, e10, e12, e14, e15, -, e11⟩ := equation13 σ hσ
  intro k hk
  obtain ⟨hk1, hk2⟩ := mem_Icc.1 hk
  interval_cases k <;>
    simp only [pseudocaterpillarClass, e3, e13, e6, e7, e9, e10, e12, e14, e15, e11]

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/AppendixC.lean:671 ADR11.table6”. -/
theorem table6 (σ : SpeciesTree (Fin 5)) :
    (σ.clusters = polytomy5 2 → u σ 1 > u σ 2) ∧
    (σ.clusters = polytomy5 3 → u σ 3 > u σ 1) ∧
    (σ.clusters = polytomy5 4 → u σ 1 > u σ 2 ∧ u σ 2 > u σ 7) ∧
    (σ.clusters = polytomy5 5 → u σ 1 > u σ 2 ∧ u σ 1 > u σ 4 ∧ u σ 2 > u σ 5 ∧ u σ 4 > u σ 5) ∧
    (σ.clusters = polytomy5 6 → u σ 1 > u σ 2 ∧ u σ 1 > u σ 4 ∧ u σ 2 > u σ 5 ∧ u σ 4 > u σ 5 ∧
      u σ 5 > u σ 7) ∧
    (σ.clusters = polytomy5 7 → u σ 1 > u σ 2 ∧ u σ 1 > u σ 8 ∧ u σ 2 > u σ 4 ∧ u σ 8 > u σ 4) ∧
    (σ.clusters = polytomy5 8 → u σ 1 > u σ 2 ∧ u σ 2 > u σ 7) ∧
    (σ.clusters = polytomy5 9 → u σ 1 > u σ 2 ∧ u σ 3 > u σ 2 ∧ u σ 2 > u σ 7) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_,
    fun h => ?_, fun h => ?_⟩
  · obtain ⟨hZ, hZ1, e1, e2⟩ := port_nonbinary_appendixc_appc_vals2 σ h
    linarith
  · obtain ⟨hZ, hZ1, e1, e3⟩ := port_nonbinary_appendixc_appc_vals3 σ h
    have hZ6 := pow_lt_one₀ hZ.le hZ1 (by norm_num : (6 : ℕ) ≠ 0)
    linarith
  · obtain ⟨hY, hY1, e1, e2, e7⟩ := port_nonbinary_appendixc_appc_vals4 σ h
    generalize exp (-σ.length {0, 1, 2}) = Y at hY hY1 e1 e2 e7
    have k1 : 0 < (1 - Y) ^ 2 * (2 + Y) := mul_pos (pow_pos (by linarith) 2) (by linarith)
    have k2 : 0 < Y * (1 - Y ^ 2) := mul_pos hY (by nlinarith)
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨hX, hX1, hY, hY1, e1, e2, e4, e5⟩ := port_nonbinary_appendixc_appc_vals5 σ h
    generalize exp (-σ.length {0, 1}) = X at hX hX1 e1 e2 e4 e5
    generalize exp (-σ.length {3, 4}) = Y at hY hY1 e1 e2 e4 e5
    have k1 : 0 < (1 - Y) * (1 - 2 / 3 * X) := mul_pos (by linarith) (by linarith)
    have k2 : 0 < (1 - X) * (1 - 2 / 3 * Y) := mul_pos (by linarith) (by linarith)
    have k3 : 0 < Y * (1 - X) := mul_pos hY (by linarith)
    have k4 : 0 < X * (1 - Y) := mul_pos hX (by linarith)
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · obtain ⟨hX, hX1, hY, hY1, e1, e2, e4, e5, e7⟩ := port_nonbinary_appendixc_appc_vals6 σ h
    generalize exp (-σ.length {0, 1}) = X at hX hX1 e1 e2 e4 e5 e7
    generalize exp (-σ.length {0, 1, 2}) = Y at hY hY1 e1 e2 e4 e5 e7
    have hY3 : Y ^ 3 < 1 := pow_lt_one₀ hY.le hY1 (by norm_num)
    have hY2 : 0 < 1 - Y ^ 2 := by nlinarith
    have k1 : 0 < (1 - X) * (4 - 3 * Y - Y ^ 3) := mul_pos (by linarith) (by linarith)
    have k2 : 0 < (1 - Y) ^ 2 * (2 + Y) := mul_pos (pow_pos (by linarith) 2) (by linarith)
    have k3 : 0 < (1 - X) * (1 - 2 / 3 * Y) := mul_pos (by linarith) (by linarith)
    have k4 : 0 < Y * (1 - X) := mul_pos hY (by linarith)
    have k5 : 0 < X * ((1 - Y) ^ 2 * (2 + Y)) := mul_pos hX k2
    have k6 : 0 < X * Y * (1 - Y ^ 2) := mul_pos (mul_pos hX hY) hY2
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · obtain ⟨hX, hX1, hZ, hZ1, e1, e2, e4, e8⟩ := port_nonbinary_appendixc_appc_vals7 σ h
    generalize exp (-σ.length {0, 1}) = X at hX hX1 e1 e2 e4 e8
    generalize exp (-σ.length {0, 1, 3, 4}) = Z at hZ hZ1 e1 e2 e4 e8
    have hZ6 : Z ^ 6 < 1 := pow_lt_one₀ hZ.le hZ1 (by norm_num)
    have k1 : 0 < X * (1 - Z ^ 6) := mul_pos hX (by linarith)
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · obtain ⟨hY, hY1, hZ, hZ1, e1, e2, e7⟩ := port_nonbinary_appendixc_appc_vals8 σ h
    generalize exp (-σ.length {0, 1, 2}) = Y at hY hY1 e1 e2 e7
    generalize exp (-σ.length {3, 4}) = Z at hZ hZ1 e1 e2 e7
    have hY2 : 0 < 1 - Y ^ 2 := by nlinarith
    have k1 : 0 < Z * ((1 - Y) ^ 2 * (2 + Y)) :=
      mul_pos hZ (mul_pos (pow_pos (by linarith) 2) (by linarith))
    have k2 : 0 < Y * Z * (1 - Y ^ 2) := mul_pos (mul_pos hY hZ) hY2
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨hY, hY1, hZ, hZ1, e1, e2, e3, e7⟩ := port_nonbinary_appendixc_appc_vals9 σ h
    generalize exp (-σ.length {0, 1, 2}) = Y at hY hY1 e1 e2 e3 e7
    generalize exp (-σ.length {0, 1, 2, 3}) = Z at hZ hZ1 e1 e2 e3 e7
    have hZ6 : Z ^ 6 < 1 := pow_lt_one₀ hZ.le hZ1 (by norm_num)
    have hY2 : 0 < 1 - Y ^ 2 := by nlinarith
    have k1 : 0 < (1 - Y) ^ 2 * (2 + Y) := mul_pos (pow_pos (by linarith) 2) (by linarith)
    have k2 : 0 < Y ^ 3 * (1 - Z ^ 6) := mul_pos (pow_pos hY 3) (by linarith)
    have k3 : 0 < Y * (1 - Y ^ 2) := mul_pos hY hY2
    exact ⟨by linarith, by linarith, by linarith⟩

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/AppendixC.lean:749 ADR11.table7_classes”. -/
theorem table7_classes (k : ℕ) (hk : k ∈ Icc 1 9) (i j : ℕ) (hi : i ∈ Icc 1 15)
    (hj : j ∈ Icc 1 15) :
    (∀ σ : SpeciesTree (Fin 5), σ.clusters = polytomy5 k → u σ i = u σ j) ↔
      polytomyClass k i = polytomyClass k j := by
  constructor
  · intro h
    obtain ⟨σ, hσ, hd⟩ := port_nonbinary_appendixc_appc_distinct k hk
    refine hd _ (mem_image_of_mem _ hi) _ (mem_image_of_mem _ hj) ?_
    rw [← port_nonbinary_appendixc_appc_cls k hk σ hσ i hi, ← port_nonbinary_appendixc_appc_cls k
      hk σ hσ j hj]
    exact h σ hσ
  · intro h σ hσ
    rw [port_nonbinary_appendixc_appc_cls k hk σ hσ i hi, port_nonbinary_appendixc_appc_cls k hk σ
      hσ j hj, h]

open scoped Classical in
/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/AppendixC.lean:770 ADR11.appendixC_leastClass”. -/
theorem appendixC_leastClass (σ : SpeciesTree (Fin 5)) :
    let C := {i ∈ Icc 1 15 | ∀ j ∈ Icc 1 15, u σ i ≤ u σ j}
    let C₂ := {i ∈ Icc 1 15 | i ∉ C ∧ ∀ j ∈ Icc 1 15, j ∉ C → u σ i ≤ u σ j}
    (σ.clusters = polytomy5 1 → #C = 15) ∧
    (σ.clusters = polytomy5 2 → #C = 12) ∧ (σ.clusters = polytomy5 3 → #C = 12) ∧
    (σ.clusters = polytomy5 5 → #C = 10) ∧ (σ.clusters = polytomy5 7 → #C = 10) ∧
    (σ.clusters = pseudocaterpillar5 → #C = 8) ∧
    (σ.clusters = caterpillar5 → #C = 6 ∧ #C₂ = 2) ∧
    (σ.clusters = balanced5 → #C = 6 ∧ #C₂ = 4) ∧
    (σ.clusters = polytomy5 4 → #C = 6 ∧ #C₂ = 6) ∧
    (σ.clusters = polytomy5 6 → #C = 6 ∧ #C₂ = 4) ∧
    (σ.clusters = polytomy5 8 → #C = 6 ∧ #C₂ = 6) ∧
    (σ.clusters = polytomy5 9 → #C = 6 ∧ #C₂ = 3) := by
  intro C C₂
  have hCm : ∀ i, i ∈ C ↔ i ∈ Icc 1 15 ∧ ∀ j ∈ Icc 1 15, u σ i ≤ u σ j := fun _ => by
    simp only [C, mem_filter]
  have hC₂m : ∀ i, i ∈ C₂ ↔ i ∈ Icc 1 15 ∧ i ∉ C ∧ ∀ j ∈ Icc 1 15, j ∉ C → u σ i ≤ u σ j :=
    fun _ => by simp only [C₂, mem_filter]
  obtain ⟨t2, t3, t4, t5, t6, t7, t8, t9⟩ := table6 σ
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_,
    fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [port_nonbinary_appendixc_appc_C_eq (u σ) (polytomyClass 1) 1 ∅
    (port_nonbinary_appendixc_appc_cls 1 (by decide) σ h) (by decide)
      (by decide) (by simp) C hCm]
    decide
  · have := t2 h
    rw [port_nonbinary_appendixc_appc_C_eq (u σ) (polytomyClass 2) 2 {1}
      (port_nonbinary_appendixc_appc_cls 2 (by decide) σ h) (by decide)
      (by decide) (fun r hr => by rw [mem_singleton.1 hr]; linarith) C hCm]
    decide
  · have := t3 h
    rw [port_nonbinary_appendixc_appc_C_eq (u σ) (polytomyClass 3) 1 {3}
      (port_nonbinary_appendixc_appc_cls 3 (by decide) σ h) (by decide)
      (by decide) (fun r hr => by rw [mem_singleton.1 hr]; linarith) C hCm]
    decide
  · obtain ⟨h12, h14, h25, h45⟩ := t5 h
    rw [port_nonbinary_appendixc_appc_C_eq (u σ) (polytomyClass 5) 5 {1, 2, 4}
      (port_nonbinary_appendixc_appc_cls 5 (by decide) σ h) (by decide)
      (by decide) (fun r hr => by fin_cases hr <;> linarith) C hCm]
    decide
  · obtain ⟨h12, h18, h24, h84⟩ := t7 h
    rw [port_nonbinary_appendixc_appc_C_eq (u σ) (polytomyClass 7) 4 {1, 2, 8}
      (port_nonbinary_appendixc_appc_cls 7 (by decide) σ h) (by decide)
      (by decide) (fun r hr => by fin_cases hr <;> linarith) C hCm]
    decide
  · obtain ⟨h12, h14, h18, h25, h45, h85⟩ := equation6 σ h
    rw [port_nonbinary_appendixc_appc_C_eq (u σ) pseudocaterpillarClass 5 {1, 2, 4, 8}
      (port_nonbinary_appendixc_appc_pse_cls σ h) (by decide)
      (by decide) (fun r hr => by fin_cases hr <;> linarith) C hCm]
    decide
  · obtain ⟨h12, h14, h25, h45, h57, h32, h36, h65⟩ := equation5 σ h
    have hc := port_nonbinary_appendixc_appc_C_eq (u σ) caterpillarClass 7 {1, 2, 3, 4, 5, 6}
      (port_nonbinary_appendixc_appc_cat_cls σ h)
      (by decide) (by decide) (fun r hr => by fin_cases hr <;> linarith) C hCm
    rw [port_nonbinary_appendixc_appc_C2_eq (u σ) caterpillarClass 7 5 {1, 2, 3, 4, 6}
      (port_nonbinary_appendixc_appc_cat_cls σ h) (by decide)
      (by decide) (by decide) (by decide) (fun r hr => by fin_cases hr <;> linarith) C C₂ hc
      hC₂m, hc]
    decide
  · obtain ⟨h12, h14, h25, h45, h57⟩ := equation4 σ h
    have hc := port_nonbinary_appendixc_appc_C_eq (u σ) balancedClass 7 {1, 2, 4, 5}
      (port_nonbinary_appendixc_appc_bal_cls σ h)
      (by decide) (by decide) (fun r hr => by fin_cases hr <;> linarith) C hCm
    rw [port_nonbinary_appendixc_appc_C2_eq (u σ) balancedClass 7 5 {1, 2, 4}
      (port_nonbinary_appendixc_appc_bal_cls σ h) (by decide)
      (by decide) (by decide) (by decide) (fun r hr => by fin_cases hr <;> linarith) C C₂ hc
      hC₂m, hc]
    decide
  · obtain ⟨h12, h27⟩ := t4 h
    have hc := port_nonbinary_appendixc_appc_C_eq (u σ) (polytomyClass 4) 7 {1, 2}
      (port_nonbinary_appendixc_appc_cls 4 (by decide) σ h)
      (by decide) (by decide) (fun r hr => by fin_cases hr <;> linarith) C hCm
    rw [port_nonbinary_appendixc_appc_C2_eq (u σ) (polytomyClass 4) 7 2 {1}
      (port_nonbinary_appendixc_appc_cls 4 (by decide) σ h) (by decide)
      (by decide) (by decide) (by decide) (fun r hr => by rw [mem_singleton.1 hr]; linarith) C C₂
      hc hC₂m, hc]
    decide
  · obtain ⟨h12, h14, h25, h45, h57⟩ := t6 h
    have hc := port_nonbinary_appendixc_appc_C_eq (u σ) (polytomyClass 6) 7 {1, 2, 4, 5}
      (port_nonbinary_appendixc_appc_cls 6 (by decide) σ h)
      (by decide) (by decide) (fun r hr => by fin_cases hr <;> linarith) C hCm
    rw [port_nonbinary_appendixc_appc_C2_eq (u σ) (polytomyClass 6) 7 5 {1, 2, 4}
      (port_nonbinary_appendixc_appc_cls 6 (by decide) σ h)
      (by decide) (by decide) (by decide) (by decide) (fun r hr => by fin_cases hr <;> linarith)
      C C₂ hc hC₂m, hc]
    decide
  · obtain ⟨h12, h27⟩ := t8 h
    have hc := port_nonbinary_appendixc_appc_C_eq (u σ) (polytomyClass 8) 7 {1, 2}
      (port_nonbinary_appendixc_appc_cls 8 (by decide) σ h)
      (by decide) (by decide) (fun r hr => by fin_cases hr <;> linarith) C hCm
    rw [port_nonbinary_appendixc_appc_C2_eq (u σ) (polytomyClass 8) 7 2 {1}
      (port_nonbinary_appendixc_appc_cls 8 (by decide) σ h) (by decide)
      (by decide) (by decide) (by decide) (fun r hr => by rw [mem_singleton.1 hr]; linarith) C C₂
      hc hC₂m, hc]
    decide
  · obtain ⟨h12, h32, h27⟩ := t9 h
    have hc := port_nonbinary_appendixc_appc_C_eq (u σ) (polytomyClass 9) 7 {1, 2, 3}
      (port_nonbinary_appendixc_appc_cls 9 (by decide) σ h)
      (by decide) (by decide) (fun r hr => by fin_cases hr <;> linarith) C hCm
    rw [port_nonbinary_appendixc_appc_C2_eq (u σ) (polytomyClass 9) 7 2 {1, 3}
      (port_nonbinary_appendixc_appc_cls 9 (by decide) σ h) (by decide)
      (by decide) (by decide) (by decide) (fun r hr => by fin_cases hr <;> linarith) C C₂ hc
      hC₂m, hc]
    decide

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/AppendixC.lean:871 ADR11.appendixC_degenerate”. -/
theorem appendixC_degenerate :
    (∃ σ : SpeciesTree (Fin 5), σ.clusters = polytomy5 5 ∧ u σ 2 = u σ 4) ∧
      ∃ σ : SpeciesTree (Fin 5), σ.clusters = polytomy5 7 ∧ u σ 2 = u σ 8 := by
  constructor
  · obtain ⟨σ, hσ, hx, hy⟩ := port_nonbinary_appendixc_appc_exists (polytomy5 5) (by decide) (by
    decide) (by decide)
      (by decide) {0, 1} {3, 4} (by decide) (by decide) (by decide) (1 / 2) (1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨-, -, -, -, -, e2, e4, -⟩ := port_nonbinary_appendixc_appc_vals5 σ hσ
    refine ⟨σ, hσ, ?_⟩
    rw [e2, e4, hx, hy]
  · obtain ⟨σ, hσ, hx, hz⟩ := port_nonbinary_appendixc_appc_exists (polytomy5 7) (by decide) (by
    decide) (by decide)
      (by decide) {0, 1} {0, 1, 3, 4} (by decide) (by decide) (by decide) (128 / 149) (1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨-, -, -, -, -, e2, -, e8⟩ := port_nonbinary_appendixc_appc_vals7 σ hσ
    refine ⟨σ, hσ, ?_⟩
    rw [e2, e8, hx, hz]
    norm_num

end Rhone.ADR11
