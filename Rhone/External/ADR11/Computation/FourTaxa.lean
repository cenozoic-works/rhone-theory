/-
Provenance:
  source: https://github.com/vltanh/lean4-adr11
  commit: 2db7f81359758bc49f52bc13c51f2640f8f2a7fd
  path: ADR11/Computation/FourTaxa.lean
  license: Apache-2.0
  authors: The-Anh Vu-Le
  bib: vu_le2026_adr11
  declarations: Rhone.ADR11.Computation.quartetCode <- ADR11.Computation.quartetCode,
    Rhone.ADR11.Computation.decF_quartetCode_3 <- ADR11.Computation.decF_quartetCode_3,
    Rhone.ADR11.Computation.decF_quartetCode_5 <- ADR11.Computation.decF_quartetCode_5,
    Rhone.ADR11.Computation.decF_quartetCode_9 <- ADR11.Computation.decF_quartetCode_9,
    Rhone.ADR11.Computation.quartet_ne_01_02 <- ADR11.Computation.quartet_ne_01_02,
    Rhone.ADR11.Computation.quartet_ne_01_03 <- ADR11.Computation.quartet_ne_01_03,
    Rhone.ADR11.Computation.quartet_ne_02_03 <- ADR11.Computation.quartet_ne_02_03,
    Rhone.ADR11.Computation.unrootedDist_eq_quartets <-
    ADR11.Computation.unrootedDist_eq_quartets, Rhone.ADR11.Computation.unrootedDist_bal4 <-
    ADR11.Computation.unrootedDist_bal4, Rhone.ADR11.Computation.unrootedDist_cat4_0123 <-
    ADR11.Computation.unrootedDist_cat4_0123, Rhone.ADR11.Computation.unrootedDist_cat4_0132 <-
    ADR11.Computation.unrootedDist_cat4_0132, Rhone.ADR11.Computation.unrootedDist_cat4_2301 <-
    ADR11.Computation.unrootedDist_cat4_2301, Rhone.ADR11.Computation.unrootedDist_cat4_2310 <-
    ADR11.Computation.unrootedDist_cat4_2310, Rhone.ADR11.Computation.unrootedDist_star4 <-
    ADR11.Computation.unrootedDist_star4, Rhone.ADR11.Computation.unrootedDist_cherry4 <-
    ADR11.Computation.unrootedDist_cherry4, Rhone.ADR11.Computation.unrootedDist_triple4 <-
    ADR11.Computation.unrootedDist_triple4, Rhone.ADR11.Computation.pairCode <-
    ADR11.Computation.pairCode, Rhone.ADR11.Computation.qCode <- ADR11.Computation.qCode,
    Rhone.ADR11.Computation.decF_qCode <- ADR11.Computation.decF_qCode,
    Rhone.ADR11.Computation.decC_pairCode <- ADR11.Computation.decC_pairCode,
    Rhone.ADR11.Computation.quartets_ne <- ADR11.Computation.quartets_ne,
    Rhone.ADR11.Computation.ne_of_nodup4 <- ADR11.Computation.ne_of_nodup₄,
    Rhone.ADR11.Computation.cat4Shape <- ADR11.Computation.cat4Shape,
    Rhone.ADR11.Computation.bal4Shape <- ADR11.Computation.bal4Shape,
    Rhone.ADR11.Computation.cherry4Shape <- ADR11.Computation.cherry4Shape,
    Rhone.ADR11.Computation.triple4Shape <- ADR11.Computation.triple4Shape,
    Rhone.ADR11.Computation.cat4Shape_wfB <- ADR11.Computation.cat4Shape_wfB,
    Rhone.ADR11.Computation.cat4_cert <- ADR11.Computation.cat4_cert,
    Rhone.ADR11.Computation.bal4Shape_wfB <- ADR11.Computation.bal4Shape_wfB,
    Rhone.ADR11.Computation.bal4_cert <- ADR11.Computation.bal4_cert,
    Rhone.ADR11.Computation.cherry4Shape_wfB <- ADR11.Computation.cherry4Shape_wfB,
    Rhone.ADR11.Computation.cherry4_cert <- ADR11.Computation.cherry4_cert,
    Rhone.ADR11.Computation.triple4Shape_wfB <- ADR11.Computation.triple4Shape_wfB,
    Rhone.ADR11.Computation.triple4_cert <- ADR11.Computation.triple4_cert,
    Rhone.ADR11.Computation.unrootedDist_cat4 <- ADR11.Computation.unrootedDist_cat4,
    Rhone.ADR11.Computation.unrootedDist_bal4' <- ADR11.Computation.unrootedDist_bal4',
    Rhone.ADR11.Computation.unrootedDist_cherry4' <- ADR11.Computation.unrootedDist_cherry4',
    Rhone.ADR11.Computation.unrootedDist_triple4' <- ADR11.Computation.unrootedDist_triple4'
  changes: namespace renamed to Rhone.ADR11; module imports relocated; seven Unicode helper names
    made ASCII; citing docstrings added; tactics restyled
-/
module

public import Rhone.External.ADR11.Computation.Toolkit

/-! # ADR11 source port -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

@[expose] public section

namespace Rhone.ADR11.Computation

open Finset Real

/-- Source: vu_le2026_adr11, “ADR11/Computation/FourTaxa.lean:33 ADR11.Computation.quartetCode”. -/
def quartetCode (a : ℕ) : List ℕ := unrootL 4 [1, 2, 4, 8, a, 15]

/--
Source: vu_le2026_adr11, “ADR11/Computation/FourTaxa.lean:35 ADR11.Computation.decF_quartetCode_3”.
-/
theorem decF_quartetCode_3 : decF 4 (quartetCode 3) = treeOfClusters {{0, 1}} := by
  decide +kernel

/--
Source: vu_le2026_adr11, “ADR11/Computation/FourTaxa.lean:38 ADR11.Computation.decF_quartetCode_5”.
-/
theorem decF_quartetCode_5 : decF 4 (quartetCode 5) = treeOfClusters {{0, 2}} := by
  decide +kernel

/--
Source: vu_le2026_adr11, “ADR11/Computation/FourTaxa.lean:41 ADR11.Computation.decF_quartetCode_9”.
-/
theorem decF_quartetCode_9 : decF 4 (quartetCode 9) = treeOfClusters {{0, 3}} := by
  decide +kernel

/--
Source: vu_le2026_adr11, “ADR11/Computation/FourTaxa.lean:44 ADR11.Computation.quartet_ne_01_02”. -/
theorem quartet_ne_01_02 :
    (treeOfClusters {{0, 1}} : Finset (Finset (Fin 4))) ≠ treeOfClusters {{0, 2}} := by
  decide +kernel

/--
Source: vu_le2026_adr11, “ADR11/Computation/FourTaxa.lean:48 ADR11.Computation.quartet_ne_01_03”. -/
theorem quartet_ne_01_03 :
    (treeOfClusters {{0, 1}} : Finset (Finset (Fin 4))) ≠ treeOfClusters {{0, 3}} := by
  decide +kernel

/--
Source: vu_le2026_adr11, “ADR11/Computation/FourTaxa.lean:52 ADR11.Computation.quartet_ne_02_03”. -/
theorem quartet_ne_02_03 :
    (treeOfClusters {{0, 2}} : Finset (Finset (Fin 4))) ≠ treeOfClusters {{0, 3}} := by
  decide +kernel

/-- Source: vu_le2026_adr11, “ADR11/Computation/FourTaxa.lean:58
ADR11.Computation.unrootedDist_eq_quartets”. -/
theorem unrootedDist_eq_quartets (σ : SpeciesTree (Fin 4)) {H : Finset (Finset (Fin 4))}
    (hσ : σ.clusters = H) (T : PTree) (hwf : T.wfB 4 H = true) (htop : T.code = 15)
    {P₁ P₂ P₃ : List (ℚ × List (ℕ × ℕ))}
    (hc : certAllB 4 (T.unrootedL 4 4 id)
      [(quartetCode 3, P₁), (quartetCode 5, P₂), (quartetCode 9, P₃)] = true)
    (U : Finset (Finset (Fin 4))) :
    σ.unrootedDist id U =
      if U = treeOfClusters {{0, 1}} then evalPoly σ.length P₁
      else if U = treeOfClusters {{0, 2}} then evalPoly σ.length P₂
      else if U = treeOfClusters {{0, 3}} then evalPoly σ.length P₃ else 0 :=
  unrootedDist_eq_ite3 σ hσ T hwf htop hc decF_quartetCode_3 decF_quartetCode_5
    decF_quartetCode_9 quartet_ne_01_02 quartet_ne_01_03 quartet_ne_02_03 U

/--
Source: vu_le2026_adr11, “ADR11/Computation/FourTaxa.lean:72 ADR11.Computation.unrootedDist_bal4”.
-/
theorem unrootedDist_bal4 (σ : SpeciesTree (Fin 4)) (hσ : σ.clusters = balanced4)
    (U : Finset (Finset (Fin 4))) :
    σ.unrootedDist id U =
      if U = treeOfClusters {{0, 1}} then
        1 - 2 / 3 * exp (-(σ.length {0, 1} + σ.length {2, 3}))
      else if U = treeOfClusters {{0, 2}} then
        1 / 3 * exp (-(σ.length {0, 1} + σ.length {2, 3}))
      else if U = treeOfClusters {{0, 3}} then
        1 / 3 * exp (-(σ.length {0, 1} + σ.length {2, 3}))
      else 0 := by
  rw [unrootedDist_eq_quartets σ hσ (.node 15 [.node 3 [.leaf 0, .leaf 1], .node 12 [.leaf 2,
    .leaf 3]])
    (by decide +kernel) rfl (P₁ := [(1, []), (-2 / 3, [(3, 1), (12, 1)])])
    (P₂ := [(1 / 3, [(3, 1), (12, 1)])]) (P₃ := [(1 / 3, [(3, 1), (12, 1)])]) (by decide +kernel)]
  have h3 : decC 4 3 = {0, 1} := by decide +kernel
  have h12 : decC 4 12 = {2, 3} := by decide +kernel
  simp only [evalPoly_cons, evalPoly_nil, monoVal_cons, monoVal_nil, h3, h12, neg_add,
    Real.exp_add]
  push_cast
  split_ifs <;> ring

/-- Source: vu_le2026_adr11, “ADR11/Computation/FourTaxa.lean:93
ADR11.Computation.unrootedDist_cat4_0123”. -/
theorem unrootedDist_cat4_0123 (σ : SpeciesTree (Fin 4)) (hσ : σ.clusters = caterpillar4)
    (U : Finset (Finset (Fin 4))) :
    σ.unrootedDist id U =
      if U = treeOfClusters {{0, 1}} then 1 - 2 / 3 * exp (-σ.length {0, 1})
      else if U = treeOfClusters {{0, 2}} then 1 / 3 * exp (-σ.length {0, 1})
      else if U = treeOfClusters {{0, 3}} then 1 / 3 * exp (-σ.length {0, 1})
      else 0 := by
  rw [unrootedDist_eq_quartets σ hσ (.node 15 [.node 7 [.node 3 [.leaf 0, .leaf 1], .leaf 2],
    .leaf 3])
    (by decide +kernel) rfl (P₁ := [(1, []), (-2 / 3, [(3, 1)])]) (P₂ := [(1 / 3, [(3, 1)])])
    (P₃ := [(1 / 3, [(3, 1)])]) (by decide +kernel)]
  have h3 : decC 4 3 = {0, 1} := by decide +kernel
  simp only [evalPoly_cons, evalPoly_nil, monoVal_cons, monoVal_nil, h3]
  push_cast
  split_ifs <;> ring

/-- Source: vu_le2026_adr11, “ADR11/Computation/FourTaxa.lean:109
ADR11.Computation.unrootedDist_cat4_0132”. -/
theorem unrootedDist_cat4_0132 (σ : SpeciesTree (Fin 4))
    (hσ : σ.clusters = hierarchyOf {{0, 1}, {0, 1, 3}}) (U : Finset (Finset (Fin 4))) :
    σ.unrootedDist id U =
      if U = treeOfClusters {{0, 1}} then 1 - 2 / 3 * exp (-σ.length {0, 1})
      else if U = treeOfClusters {{0, 2}} then 1 / 3 * exp (-σ.length {0, 1})
      else if U = treeOfClusters {{0, 3}} then 1 / 3 * exp (-σ.length {0, 1})
      else 0 := by
  rw [unrootedDist_eq_quartets σ hσ (.node 15 [.node 11 [.node 3 [.leaf 0, .leaf 1], .leaf 3],
    .leaf 2])
    (by decide +kernel) rfl (P₁ := [(1, []), (-2 / 3, [(3, 1)])]) (P₂ := [(1 / 3, [(3, 1)])])
    (P₃ := [(1 / 3, [(3, 1)])]) (by decide +kernel)]
  have h3 : decC 4 3 = {0, 1} := by decide +kernel
  simp only [evalPoly_cons, evalPoly_nil, monoVal_cons, monoVal_nil, h3]
  push_cast
  split_ifs <;> ring

/-- Source: vu_le2026_adr11, “ADR11/Computation/FourTaxa.lean:125
ADR11.Computation.unrootedDist_cat4_2301”. -/
theorem unrootedDist_cat4_2301 (σ : SpeciesTree (Fin 4))
    (hσ : σ.clusters = hierarchyOf {{2, 3}, {0, 2, 3}}) (U : Finset (Finset (Fin 4))) :
    σ.unrootedDist id U =
      if U = treeOfClusters {{0, 1}} then 1 - 2 / 3 * exp (-σ.length {2, 3})
      else if U = treeOfClusters {{0, 2}} then 1 / 3 * exp (-σ.length {2, 3})
      else if U = treeOfClusters {{0, 3}} then 1 / 3 * exp (-σ.length {2, 3})
      else 0 := by
  rw [unrootedDist_eq_quartets σ hσ (.node 15 [.node 13 [.node 12 [.leaf 2, .leaf 3], .leaf 0],
    .leaf 1])
    (by decide +kernel) rfl (P₁ := [(1, []), (-2 / 3, [(12, 1)])]) (P₂ := [(1 / 3, [(12, 1)])])
    (P₃ := [(1 / 3, [(12, 1)])]) (by decide +kernel)]
  have h12 : decC 4 12 = {2, 3} := by decide +kernel
  simp only [evalPoly_cons, evalPoly_nil, monoVal_cons, monoVal_nil, h12]
  push_cast
  split_ifs <;> ring

/-- Source: vu_le2026_adr11, “ADR11/Computation/FourTaxa.lean:141
ADR11.Computation.unrootedDist_cat4_2310”. -/
theorem unrootedDist_cat4_2310 (σ : SpeciesTree (Fin 4))
    (hσ : σ.clusters = hierarchyOf {{2, 3}, {1, 2, 3}}) (U : Finset (Finset (Fin 4))) :
    σ.unrootedDist id U =
      if U = treeOfClusters {{0, 1}} then 1 - 2 / 3 * exp (-σ.length {2, 3})
      else if U = treeOfClusters {{0, 2}} then 1 / 3 * exp (-σ.length {2, 3})
      else if U = treeOfClusters {{0, 3}} then 1 / 3 * exp (-σ.length {2, 3})
      else 0 := by
  rw [unrootedDist_eq_quartets σ hσ (.node 15 [.node 14 [.node 12 [.leaf 2, .leaf 3], .leaf 1],
    .leaf 0])
    (by decide +kernel) rfl (P₁ := [(1, []), (-2 / 3, [(12, 1)])]) (P₂ := [(1 / 3, [(12, 1)])])
    (P₃ := [(1 / 3, [(12, 1)])]) (by decide +kernel)]
  have h12 : decC 4 12 = {2, 3} := by decide +kernel
  simp only [evalPoly_cons, evalPoly_nil, monoVal_cons, monoVal_nil, h12]
  push_cast
  split_ifs <;> ring

/--
Source: vu_le2026_adr11, “ADR11/Computation/FourTaxa.lean:157 ADR11.Computation.unrootedDist_star4”.
-/
theorem unrootedDist_star4 (σ : SpeciesTree (Fin 4)) (hσ : σ.clusters = hierarchyOf ∅)
    (U : Finset (Finset (Fin 4))) :
    σ.unrootedDist id U =
      if U = treeOfClusters {{0, 1}} then 1 / 3 else if U = treeOfClusters {{0, 2}} then 1 / 3
      else if U = treeOfClusters {{0, 3}} then 1 / 3 else 0 := by
  rw [unrootedDist_eq_quartets σ hσ (.node 15 [.leaf 0, .leaf 1, .leaf 2, .leaf 3])
    (by decide +kernel) rfl (P₁ := [(1 / 3, [])]) (P₂ := [(1 / 3, [])]) (P₃ := [(1 / 3, [])])
    (by decide +kernel)]
  simp only [evalPoly_cons, evalPoly_nil, monoVal_nil]
  push_cast
  split_ifs <;> ring

/-- Source: vu_le2026_adr11, “ADR11/Computation/FourTaxa.lean:170
ADR11.Computation.unrootedDist_cherry4”. -/
theorem unrootedDist_cherry4 (σ : SpeciesTree (Fin 4)) (hσ : σ.clusters = hierarchyOf {{0, 1}})
    (U : Finset (Finset (Fin 4))) :
    σ.unrootedDist id U =
      if U = treeOfClusters {{0, 1}} then 1 - 2 / 3 * exp (-σ.length {0, 1})
      else if U = treeOfClusters {{0, 2}} then 1 / 3 * exp (-σ.length {0, 1})
      else if U = treeOfClusters {{0, 3}} then 1 / 3 * exp (-σ.length {0, 1})
      else 0 := by
  rw [unrootedDist_eq_quartets σ hσ (.node 15 [.node 3 [.leaf 0, .leaf 1], .leaf 2, .leaf 3])
    (by decide +kernel) rfl (P₁ := [(1, []), (-2 / 3, [(3, 1)])]) (P₂ := [(1 / 3, [(3, 1)])])
    (P₃ := [(1 / 3, [(3, 1)])]) (by decide +kernel)]
  have h3 : decC 4 3 = {0, 1} := by decide +kernel
  simp only [evalPoly_cons, evalPoly_nil, monoVal_cons, monoVal_nil, h3]
  push_cast
  split_ifs <;> ring

/-- Source: vu_le2026_adr11, “ADR11/Computation/FourTaxa.lean:186
ADR11.Computation.unrootedDist_triple4”. -/
theorem unrootedDist_triple4 (σ : SpeciesTree (Fin 4)) (hσ : σ.clusters = hierarchyOf {{0, 1, 2}})
    (U : Finset (Finset (Fin 4))) :
    σ.unrootedDist id U =
      if U = treeOfClusters {{0, 1}} then 1 / 3 else if U = treeOfClusters {{0, 2}} then 1 / 3
      else if U = treeOfClusters {{0, 3}} then 1 / 3 else 0 := by
  rw [unrootedDist_eq_quartets σ hσ (.node 15 [.node 7 [.leaf 0, .leaf 1, .leaf 2], .leaf 3])
    (by decide +kernel) rfl (P₁ := [(1 / 3, [])]) (P₂ := [(1 / 3, [])]) (P₃ := [(1 / 3, [])])
    (by decide +kernel)]
  simp only [evalPoly_cons, evalPoly_nil, monoVal_nil]
  push_cast
  split_ifs <;> ring

/-- Source: vu_le2026_adr11, “ADR11/Computation/FourTaxa.lean:206 ADR11.Computation.pairCode”. -/
def pairCode (a b : Fin 4) : ℕ := 2 ^ (a : ℕ) + 2 ^ (b : ℕ)

/-- Source: vu_le2026_adr11, “ADR11/Computation/FourTaxa.lean:209 ADR11.Computation.qCode”. -/
def qCode (a b : Fin 4) : List ℕ := unrootL 4 [1, 2, 4, 8, pairCode a b, 15]

/-- Source: vu_le2026_adr11, “ADR11/Computation/FourTaxa.lean:211 ADR11.Computation.decF_qCode”. -/
theorem decF_qCode : ∀ a b : Fin 4, a ≠ b → decF 4 (qCode a b) = treeOfClusters {{a, b}} := by
  decide +kernel

/-- Source: vu_le2026_adr11, “ADR11/Computation/FourTaxa.lean:214 ADR11.Computation.decC_pairCode”.
-/
theorem decC_pairCode : ∀ a b : Fin 4, a ≠ b → decC 4 (pairCode a b) = {a, b} := by
  decide +kernel

/-- Source: vu_le2026_adr11, “ADR11/Computation/FourTaxa.lean:217 ADR11.Computation.quartets_ne”. -/
theorem quartets_ne : ∀ a b c d : Fin 4, [a, b, c, d].Nodup →
    (treeOfClusters {{a, b}} : Finset (Finset (Fin 4))) ≠ treeOfClusters {{a, c}} ∧
      (treeOfClusters {{a, b}} : Finset (Finset (Fin 4))) ≠ treeOfClusters {{a, d}} ∧
      (treeOfClusters {{a, c}} : Finset (Finset (Fin 4))) ≠ treeOfClusters {{a, d}} := by
  decide +kernel

/-- Source: vu_le2026_adr11, “ADR11/Computation/FourTaxa.lean:223 ADR11.Computation.ne_of_nodup₄”.
-/
theorem ne_of_nodup4 {a b c d : Fin 4} (h : [a, b, c, d].Nodup) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true] at h
  exact ⟨h.1.1, h.1.2.1, h.1.2.2, h.2.1.1, h.2.1.2, h.2.2⟩

/-- Source: vu_le2026_adr11, “ADR11/Computation/FourTaxa.lean:230 ADR11.Computation.cat4Shape”. -/
def cat4Shape (a b c d : Fin 4) : PTree :=
  .node 15 [.node (pairCode a b + 2 ^ (c : ℕ)) [.node (pairCode a b) [.leaf a, .leaf b], .leaf c],
    .leaf d]

/-- Source: vu_le2026_adr11, “ADR11/Computation/FourTaxa.lean:235 ADR11.Computation.bal4Shape”. -/
def bal4Shape (a b c d : Fin 4) : PTree :=
  .node 15 [.node (pairCode a b) [.leaf a, .leaf b], .node (pairCode c d) [.leaf c, .leaf d]]

/-- Source: vu_le2026_adr11, “ADR11/Computation/FourTaxa.lean:239 ADR11.Computation.cherry4Shape”.
-/
def cherry4Shape (a b c d : Fin 4) : PTree :=
  .node 15 [.node (pairCode a b) [.leaf a, .leaf b], .leaf c, .leaf d]

/-- Source: vu_le2026_adr11, “ADR11/Computation/FourTaxa.lean:243 ADR11.Computation.triple4Shape”.
-/
def triple4Shape (a b c d : Fin 4) : PTree :=
  .node 15 [.node (pairCode a b + 2 ^ (c : ℕ)) [.leaf a, .leaf b, .leaf c], .leaf d]

/-- Source: vu_le2026_adr11, “ADR11/Computation/FourTaxa.lean:246 ADR11.Computation.cat4Shape_wfB”.
-/
theorem cat4Shape_wfB : ∀ a b c d : Fin 4, [a, b, c, d].Nodup →
    (cat4Shape a b c d).wfB 4 (hierarchyOf {{a, b}, {a, b, c}}) = true := by decide +kernel

/-- Source: vu_le2026_adr11, “ADR11/Computation/FourTaxa.lean:249 ADR11.Computation.cat4_cert”. -/
theorem cat4_cert : ∀ a b c d : Fin 4, [a, b, c, d].Nodup →
    certAllB 4 ((cat4Shape a b c d).unrootedL 4 4 id)
      [(qCode a b, [(1, []), (-2/3, [(pairCode a b, 1)])]), (qCode a c, [(1/3, [(pairCode a b,
        1)])]),
        (qCode a d, [(1/3, [(pairCode a b, 1)])])] = true := by decide +kernel

/-- Source: vu_le2026_adr11, “ADR11/Computation/FourTaxa.lean:254 ADR11.Computation.bal4Shape_wfB”.
-/
theorem bal4Shape_wfB : ∀ a b c d : Fin 4, [a, b, c, d].Nodup →
    (bal4Shape a b c d).wfB 4 (hierarchyOf {{a, b}, {c, d}}) = true := by decide +kernel

/-- Source: vu_le2026_adr11, “ADR11/Computation/FourTaxa.lean:257 ADR11.Computation.bal4_cert”. -/
theorem bal4_cert : ∀ a b c d : Fin 4, [a, b, c, d].Nodup →
    certAllB 4 ((bal4Shape a b c d).unrootedL 4 4 id)
      [(qCode a b, [(1, []), (-2/3, [(pairCode a b, 1), (pairCode c d, 1)])]),
        (qCode a c, [(1/3, [(pairCode a b, 1), (pairCode c d, 1)])]),
        (qCode a d, [(1/3, [(pairCode a b, 1), (pairCode c d, 1)])])] = true := by decide +kernel

/--
Source: vu_le2026_adr11, “ADR11/Computation/FourTaxa.lean:263 ADR11.Computation.cherry4Shape_wfB”.
-/
theorem cherry4Shape_wfB : ∀ a b c d : Fin 4, [a, b, c, d].Nodup →
    (cherry4Shape a b c d).wfB 4 (hierarchyOf {{a, b}}) = true := by decide +kernel

/-- Source: vu_le2026_adr11, “ADR11/Computation/FourTaxa.lean:266 ADR11.Computation.cherry4_cert”.
-/
theorem cherry4_cert : ∀ a b c d : Fin 4, [a, b, c, d].Nodup →
    certAllB 4 ((cherry4Shape a b c d).unrootedL 4 4 id)
      [(qCode a b, [(1, []), (-2/3, [(pairCode a b, 1)])]), (qCode a c, [(1/3, [(pairCode a b,
        1)])]),
        (qCode a d, [(1/3, [(pairCode a b, 1)])])] = true := by decide +kernel

/--
Source: vu_le2026_adr11, “ADR11/Computation/FourTaxa.lean:271 ADR11.Computation.triple4Shape_wfB”.
-/
theorem triple4Shape_wfB : ∀ a b c d : Fin 4, [a, b, c, d].Nodup →
    (triple4Shape a b c d).wfB 4 (hierarchyOf {{a, b, c}}) = true := by decide +kernel

/-- Source: vu_le2026_adr11, “ADR11/Computation/FourTaxa.lean:274 ADR11.Computation.triple4_cert”.
-/
theorem triple4_cert : ∀ a b c d : Fin 4, [a, b, c, d].Nodup →
    certAllB 4 ((triple4Shape a b c d).unrootedL 4 4 id)
      [(qCode a b, [(1/3, [])]), (qCode a c, [(1/3, [])]), (qCode a d, [(1/3, [])])] = true := by
  decide +kernel

/--
Source: vu_le2026_adr11, “ADR11/Computation/FourTaxa.lean:280 ADR11.Computation.unrootedDist_cat4”.
-/
theorem unrootedDist_cat4 (a b c d : Fin 4) (h : [a, b, c, d].Nodup) (σ : SpeciesTree (Fin 4))
    (hσ : σ.clusters = hierarchyOf {{a, b}, {a, b, c}}) (U : Finset (Finset (Fin 4))) :
    σ.unrootedDist id U =
      if U = treeOfClusters {{a, b}} then 1 - 2 / 3 * exp (-σ.length {a, b})
      else if U = treeOfClusters {{a, c}} then 1 / 3 * exp (-σ.length {a, b})
      else if U = treeOfClusters {{a, d}} then 1 / 3 * exp (-σ.length {a, b})
      else 0 := by
  obtain ⟨hab, hac, had, -, -, -⟩ := ne_of_nodup4 h
  obtain ⟨h₁₂, h₁₃, h₂₃⟩ := quartets_ne a b c d h
  rw [unrootedDist_eq_ite3 σ hσ (cat4Shape a b c d) (cat4Shape_wfB a b c d h) rfl
    (cat4_cert a b c d h) (decF_qCode a b hab) (decF_qCode a c hac) (decF_qCode a d had) h₁₂ h₁₃
    h₂₃ U]
  simp only [evalPoly_cons, evalPoly_nil, monoVal_cons, monoVal_nil, decC_pairCode a b hab]
  push_cast
  split_ifs <;> ring

/--
Source: vu_le2026_adr11, “ADR11/Computation/FourTaxa.lean:297 ADR11.Computation.unrootedDist_bal4'”.
-/
theorem unrootedDist_bal4' (a b c d : Fin 4) (h : [a, b, c, d].Nodup) (σ : SpeciesTree (Fin 4))
    (hσ : σ.clusters = hierarchyOf {{a, b}, {c, d}}) (U : Finset (Finset (Fin 4))) :
    σ.unrootedDist id U =
      if U = treeOfClusters {{a, b}} then 1 - 2 / 3 * exp (-(σ.length {a, b} + σ.length {c, d}))
      else if U = treeOfClusters {{a, c}} then 1 / 3 * exp (-(σ.length {a, b} + σ.length {c, d}))
      else if U = treeOfClusters {{a, d}} then 1 / 3 * exp (-(σ.length {a, b} + σ.length {c, d}))
      else 0 := by
  obtain ⟨hab, hac, had, -, -, hcd⟩ := ne_of_nodup4 h
  obtain ⟨h₁₂, h₁₃, h₂₃⟩ := quartets_ne a b c d h
  rw [unrootedDist_eq_ite3 σ hσ (bal4Shape a b c d) (bal4Shape_wfB a b c d h) rfl
    (bal4_cert a b c d h) (decF_qCode a b hab) (decF_qCode a c hac) (decF_qCode a d had) h₁₂ h₁₃
    h₂₃ U]
  simp only [evalPoly_cons, evalPoly_nil, monoVal_cons, monoVal_nil, decC_pairCode a b hab,
    decC_pairCode c d hcd, neg_add, Real.exp_add]
  push_cast
  split_ifs <;> ring

/-- Source: vu_le2026_adr11, “ADR11/Computation/FourTaxa.lean:315
ADR11.Computation.unrootedDist_cherry4'”. -/
theorem unrootedDist_cherry4' (a b c d : Fin 4) (h : [a, b, c, d].Nodup) (σ : SpeciesTree (Fin 4))
    (hσ : σ.clusters = hierarchyOf {{a, b}}) (U : Finset (Finset (Fin 4))) :
    σ.unrootedDist id U =
      if U = treeOfClusters {{a, b}} then 1 - 2 / 3 * exp (-σ.length {a, b})
      else if U = treeOfClusters {{a, c}} then 1 / 3 * exp (-σ.length {a, b})
      else if U = treeOfClusters {{a, d}} then 1 / 3 * exp (-σ.length {a, b})
      else 0 := by
  obtain ⟨hab, hac, had, -, -, -⟩ := ne_of_nodup4 h
  obtain ⟨h₁₂, h₁₃, h₂₃⟩ := quartets_ne a b c d h
  rw [unrootedDist_eq_ite3 σ hσ (cherry4Shape a b c d) (cherry4Shape_wfB a b c d h) rfl
    (cherry4_cert a b c d h) (decF_qCode a b hab) (decF_qCode a c hac) (decF_qCode a d had) h₁₂
    h₁₃ h₂₃ U]
  simp only [evalPoly_cons, evalPoly_nil, monoVal_cons, monoVal_nil, decC_pairCode a b hab]
  push_cast
  split_ifs <;> ring

/-- Source: vu_le2026_adr11, “ADR11/Computation/FourTaxa.lean:333
ADR11.Computation.unrootedDist_triple4'”. -/
theorem unrootedDist_triple4' (a b c d : Fin 4) (h : [a, b, c, d].Nodup) (σ : SpeciesTree (Fin 4))
    (hσ : σ.clusters = hierarchyOf {{a, b, c}}) (U : Finset (Finset (Fin 4))) :
    σ.unrootedDist id U =
      if U = treeOfClusters {{a, b}} then 1 / 3 else if U = treeOfClusters {{a, c}} then 1 / 3
      else if U = treeOfClusters {{a, d}} then 1 / 3 else 0 := by
  obtain ⟨hab, hac, had, -, -, -⟩ := ne_of_nodup4 h
  obtain ⟨h₁₂, h₁₃, h₂₃⟩ := quartets_ne a b c d h
  rw [unrootedDist_eq_ite3 σ hσ (triple4Shape a b c d) (triple4Shape_wfB a b c d h) rfl
    (triple4_cert a b c d h) (decF_qCode a b hab) (decF_qCode a c hac) (decF_qCode a d had) h₁₂
    h₁₃ h₂₃ U]
  simp only [evalPoly_cons, evalPoly_nil, monoVal_nil]
  push_cast
  split_ifs <;> ring

end Rhone.ADR11.Computation
