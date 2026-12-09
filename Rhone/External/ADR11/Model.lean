/-
Provenance:
  source: https://github.com/vltanh/lean4-adr11
  commit: 2db7f81359758bc49f52bc13c51f2640f8f2a7fd
  path: ADR11/Model.lean
  license: Apache-2.0
  authors: The-Anh Vu-Le
  bib: vu_le2026_adr11
  declarations: Rhone.ADR11.rootedDist_nonneg <- ADR11.rootedDist_nonneg,
    Rhone.ADR11.rootedDist_sum <- ADR11.rootedDist_sum, Rhone.ADR11.unrootedDist_nonneg <-
    ADR11.unrootedDist_nonneg, Rhone.ADR11.unrootedDist_sum <- ADR11.unrootedDist_sum,
    Rhone.ADR11.equation2 <- ADR11.equation2, Rhone.ADR11.coalescenceProb_nonneg <-
    ADR11.coalescenceProb_nonneg, Rhone.ADR11.coalescenceProb_sum <- ADR11.coalescenceProb_sum,
    Rhone.ADR11.tendsto_coalescenceProb_one <- ADR11.tendsto_coalescenceProb_one,
    Rhone.ADR11.tendsto_coalescenceProb_self <- ADR11.tendsto_coalescenceProb_self,
    Rhone.ADR11.coalescenceProb_self <- ADR11.coalescenceProb_self, Rhone.ADR11.section3_example1
    <- ADR11.section3_example1, Rhone.ADR11.section3_example2 <- ADR11.section3_example2,
    Rhone.ADR11.equation3 <- ADR11.equation3, Rhone.ADR11.section3_polynomial <-
    ADR11.section3_polynomial, Rhone.ADR11.rootedDist_eq_of_sameRootedMetricTree <-
    ADR11.rootedDist_eq_of_sameRootedMetricTree, Rhone.ADR11.rootedDist_support <-
    ADR11.rootedDist_support
  changes: namespace renamed to Rhone.ADR11; module imports relocated; seven Unicode helper names
    made ASCII; citing docstrings added; tactics restyled
-/
module

public import Rhone.External.ADR11.SmallTrees
public import Rhone.External.ADR11.MSC.Basic
public import Rhone.External.ADR11.Model.History
public import Rhone.External.ADR11.Computation.Caterpillar5

/-! # ADR11 source port -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

@[expose] public section

namespace Rhone.ADR11

open Finset Real Filter Topology

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Source: vu_le2026_adr11, “ADR11/Model.lean:40 ADR11.rootedDist_nonneg”. -/
theorem rootedDist_nonneg {L : Type*} [Fintype L] [DecidableEq L] (σ : SpeciesTree X)
    (s : L → X) (G : Finset (Finset L)) : 0 ≤ σ.rootedDist s G :=
  σ.forestDist_nonneg_of_mem s σ.univ_mem G

/-- Source: vu_le2026_adr11, “ADR11/Model.lean:46 ADR11.rootedDist_sum”. -/
theorem rootedDist_sum {L : Type*} [Fintype L] [DecidableEq L] (σ : SpeciesTree X) (s : L → X) :
    ∑ G, σ.rootedDist s G = 1 :=
  σ.forestDist_sum_eq_one s σ.univ_mem

/-- Source: vu_le2026_adr11, “ADR11/Model.lean:52 ADR11.unrootedDist_nonneg”. -/
theorem unrootedDist_nonneg {L : Type*} [Fintype L] [DecidableEq L] (σ : SpeciesTree X)
    (s : L → X) (T : Finset (Finset L)) : 0 ≤ σ.unrootedDist s T :=
  unrootedDistOf_nonneg σ.isHierarchy (fun A hA hAu => (σ.length_pos A hA hAu).le) s T

/-- Source: vu_le2026_adr11, “ADR11/Model.lean:57 ADR11.unrootedDist_sum”. -/
theorem unrootedDist_sum {L : Type*} [Fintype L] [DecidableEq L] (σ : SpeciesTree X)
    (s : L → X) : ∑ T, σ.unrootedDist s T = 1 :=
  unrootedDistOf_sum σ.isHierarchy σ.length s

/-- Source: vu_le2026_adr11, “ADR11/Model.lean:64 ADR11.equation2”. -/
theorem equation2 (i j : ℕ) (hj : 1 ≤ j) (hji : j ≤ i) (t : ℝ) :
    coalescenceProb i j t =
      ∑ k ∈ Icc j i, exp (-((k.choose 2 : ℕ) : ℝ) * t) *
        ((2 * k - 1) * (-1) ^ (k - j) / ((j.factorial : ℝ) * (k - j).factorial * (j + k - 1))) *
          ∏ m ∈ range k, (((j : ℝ) + m) * ((i : ℝ) - m) / ((i : ℝ) + m)) := by
  rw [coalescenceProb_eq_deathProb, deathProb_eq_tavare i j hj hji t]
  refine sum_congr rfl fun k _ => ?_
  rw [tavareCoeff, neg_mul]
  exact (mul_assoc _ _ _).symm

/-- Source: vu_le2026_adr11, “ADR11/Model.lean:75 ADR11.coalescenceProb_nonneg”. -/
theorem coalescenceProb_nonneg (i j : ℕ) (t : ℝ) (ht : 0 < t) : 0 ≤ coalescenceProb i j t := by
  rw [coalescenceProb_eq_deathProb]
  exact deathProb_nonneg i j ht.le

/-- Source: vu_le2026_adr11, “ADR11/Model.lean:80 ADR11.coalescenceProb_sum”. -/
theorem coalescenceProb_sum (i : ℕ) (hi : 1 < i) (t : ℝ) :
    ∑ j ∈ Icc 1 i, coalescenceProb i j t = 1 := by
  simp_rw [coalescenceProb_eq_deathProb]
  exact deathProb_sum_Icc hi.le t

/-- Source: vu_le2026_adr11, “ADR11/Model.lean:86 ADR11.tendsto_coalescenceProb_one”. -/
theorem tendsto_coalescenceProb_one (i : ℕ) (hi : 1 < i) :
    Tendsto (coalescenceProb i 1) atTop (𝓝 1) := by
  have h := tendsto_deathProb i 1 hi.le
  rw [ite_eq_left rfl] at h
  have e : coalescenceProb i 1 = deathProb i 1 :=
    funext fun t => coalescenceProb_eq_deathProb i 1 t
  rw [e]
  exact h

/-- Source: vu_le2026_adr11, “ADR11/Model.lean:96 ADR11.tendsto_coalescenceProb_self”. -/
theorem tendsto_coalescenceProb_self (i : ℕ) :
    Tendsto (coalescenceProb i i) (𝓝[>] 0) (𝓝 1) := by
  have e : coalescenceProb i i = fun t => exp (-(((i.choose 2 : ℕ) : ℝ) * t)) :=
    funext fun t => by rw [coalescenceProb_eq_deathProb, deathProb_self]
  rw [e]
  refine tendsto_nhdsWithin_of_tendsto_nhds ?_
  have hc : Continuous fun t : ℝ => exp (-(((i.choose 2 : ℕ) : ℝ) * t)) := by fun_prop
  simpa using hc.tendsto 0

/-- Source: vu_le2026_adr11, “ADR11/Model.lean:106 ADR11.coalescenceProb_self”. -/
theorem coalescenceProb_self (i : ℕ) (t : ℝ) :
    coalescenceProb i i t = exp (-((i : ℝ) * (i - 1) * t / 2)) := by
  rw [coalescenceProb_eq_deathProb, deathProb_self, Nat.cast_choose_two]
  ring_nf

/-- Source: vu_le2026_adr11, “ADR11/Model.lean:114 ADR11.section3_example1”. -/
theorem section3_example1 (σ : SpeciesTree (Fin 5)) (hσ : σ.clusters = caterpillar5) :
    σ.rootedDist id (hierarchyOf {{1, 4}, {0, 1, 4}, {0, 1, 2, 4}}) =
      exp (-σ.length {0, 1}) * exp (-σ.length {0, 1, 2}) ^ 3 *
        exp (-σ.length {0, 1, 2, 3}) ^ 6 / 180 :=
  Computation.rootedDist_cat5_example1 σ hσ

/-- Source: vu_le2026_adr11, “ADR11/Model.lean:122 ADR11.section3_example2”. -/
theorem section3_example2 (σ : SpeciesTree (Fin 5)) (hσ : σ.clusters = caterpillar5) :
    σ.rootedDist id (hierarchyOf {{1, 4}, {0, 1, 4}, {2, 3}}) =
      exp (-σ.length {0, 1}) * exp (-σ.length {0, 1, 2}) ^ 3 *
          exp (-σ.length {0, 1, 2, 3}) ^ 3 / 54 -
        exp (-σ.length {0, 1}) * exp (-σ.length {0, 1, 2}) ^ 3 *
          exp (-σ.length {0, 1, 2, 3}) ^ 6 / 540 :=
  Computation.rootedDist_cat5_example2 σ hσ

/-- Source: vu_le2026_adr11, “ADR11/Model.lean:136 ADR11.equation3”. -/
theorem equation3 (H : Finset (Finset X)) (G : Finset (Finset X)) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℚ) (i j : ι → Finset X → ℕ),
      (∀ h, 0 < c h) ∧
      (∀ h, ∀ b ∈ H, b ≠ univ → 2 ≤ #b → 1 ≤ j h b ∧ j h b ≤ i h b ∧ i h b ≤ #b) ∧
      ∀ σ : SpeciesTree X, σ.clusters = H →
        σ.rootedDist id G =
          ∑ h : ι, (c h : ℝ) * ∏ b ∈ H with b ≠ univ ∧ 2 ≤ #b,
            coalescenceProb (i h b) (j h b) (σ.length b) :=
  model_equation3 H G

/-- Source: vu_le2026_adr11, “ADR11/Model.lean:148 ADR11.section3_polynomial”. -/
theorem section3_polynomial (H : Finset (Finset X)) (G T : Finset (Finset X)) :
    ∃ p q : MvPolynomial (Finset X) ℚ,
      ∀ σ : SpeciesTree X, σ.clusters = H →
        σ.rootedDist id G = MvPolynomial.aeval (fun b => exp (-σ.length b)) p ∧
        σ.unrootedDist id T = MvPolynomial.aeval (fun b => exp (-σ.length b)) q :=
  model_section3_polynomial H G T

/-- Source: vu_le2026_adr11, “ADR11/Model.lean:158 ADR11.rootedDist_eq_of_sameRootedMetricTree”. -/
theorem rootedDist_eq_of_sameRootedMetricTree {σ σ' : SpeciesTree X}
    (h : σ.SameRootedMetricTree σ') : σ.rootedDist id = σ'.rootedDist id :=
  model_rootedDist_eq_of_sameRootedMetricTree h

/-- Source: vu_le2026_adr11, “ADR11/Model.lean:165 ADR11.rootedDist_support”. -/
theorem rootedDist_support {L : Type*} [Fintype L] [DecidableEq L] [Nonempty L]
    (σ : SpeciesTree X) (s : L → X) {G : Finset (Finset L)} (hG : σ.rootedDist s G ≠ 0) :
    IsHierarchy G ∧ ∀ A ∈ G, 2 ≤ #A → ∃ B ∈ G, ∃ C ∈ G, Disjoint B C ∧ B ∪ C = A :=
  model_rootedDist_support σ s hG

end Rhone.ADR11
