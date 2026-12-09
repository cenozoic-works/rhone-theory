/-
Provenance:
  source: https://github.com/vltanh/lean4-adr11
  commit: 2db7f81359758bc49f52bc13c51f2640f8f2a7fd
  path: ADR11/Computation/FiveTaxa.lean
  license: Apache-2.0
  authors: The-Anh Vu-Le
  bib: vu_le2026_adr11
  declarations: Rhone.ADR11.Computation.t5Code <- ADR11.Computation.t5Code,
    Rhone.ADR11.Computation.T5code <- ADR11.Computation.T5code,
    Rhone.ADR11.Computation.decF_T5code <- ADR11.Computation.decF_T5code,
    Rhone.ADR11.Computation.valid_T5code <- ADR11.Computation.valid_T5code,
    Rhone.ADR11.Computation.T5code_sameSet <- ADR11.Computation.T5code_sameSet,
    Rhone.ADR11.Computation.T5_inj <- ADR11.Computation.T5_inj, Rhone.ADR11.Computation.T5targets
    <- ADR11.Computation.T5targets, Rhone.ADR11.Computation.u_eq_evalPoly_of_certAllB <-
    ADR11.Computation.u_eq_evalPoly_of_certAllB, Rhone.ADR11.Computation.unrootedDist_eq_sum_T5 <-
    ADR11.Computation.unrootedDist_eq_sum_T5,
    Rhone.ADR11.Computation.unrootedDist_eq_zero_of_ne_T5 <-
    ADR11.Computation.unrootedDist_eq_zero_of_ne_T5, Rhone.ADR11.Computation.decC_5_3 <-
    ADR11.Computation.decC_5_3, Rhone.ADR11.Computation.decC_5_7 <- ADR11.Computation.decC_5_7,
    Rhone.ADR11.Computation.decC_5_15 <- ADR11.Computation.decC_5_15,
    Rhone.ADR11.Computation.decC_5_24 <- ADR11.Computation.decC_5_24,
    Rhone.ADR11.Computation.decC_5_27 <- ADR11.Computation.decC_5_27,
    Rhone.ADR11.Computation.bal5Shape <- ADR11.Computation.bal5Shape,
    Rhone.ADR11.Computation.pseudo5Shape <- ADR11.Computation.pseudo5Shape,
    Rhone.ADR11.Computation.polytomy5Shape <- ADR11.Computation.polytomy5Shape,
    Rhone.ADR11.Computation.bal5Shape_wfB <- ADR11.Computation.bal5Shape_wfB,
    Rhone.ADR11.Computation.pseudo5Shape_wfB <- ADR11.Computation.pseudo5Shape_wfB,
    Rhone.ADR11.Computation.polytomy5Shape_wfB <- ADR11.Computation.polytomy5Shape_wfB,
    Rhone.ADR11.Computation.polytomy5Shape_code <- ADR11.Computation.polytomy5Shape_code,
    Rhone.ADR11.Computation.bal5Poly <- ADR11.Computation.bal5Poly,
    Rhone.ADR11.Computation.cat5Poly <- ADR11.Computation.cat5Poly,
    Rhone.ADR11.Computation.pseudo5Poly <- ADR11.Computation.pseudo5Poly,
    Rhone.ADR11.Computation.bal5_cert <- ADR11.Computation.bal5_cert,
    Rhone.ADR11.Computation.cat5_cert <- ADR11.Computation.cat5_cert,
    Rhone.ADR11.Computation.pseudo5_cert <- ADR11.Computation.pseudo5_cert,
    Rhone.ADR11.Computation.u_bal5 <- ADR11.Computation.u_bal5, Rhone.ADR11.Computation.u_cat5 <-
    ADR11.Computation.u_cat5, Rhone.ADR11.Computation.u_pseudo5 <- ADR11.Computation.u_pseudo5,
    Rhone.ADR11.Computation.polytomy5Poly₁ <- ADR11.Computation.polytomy5Poly₁,
    Rhone.ADR11.Computation.polytomy5Poly₂ <- ADR11.Computation.polytomy5Poly₂,
    Rhone.ADR11.Computation.polytomy5Poly₃ <- ADR11.Computation.polytomy5Poly₃,
    Rhone.ADR11.Computation.polytomy5Poly₄ <- ADR11.Computation.polytomy5Poly₄,
    Rhone.ADR11.Computation.polytomy5Poly₅ <- ADR11.Computation.polytomy5Poly₅,
    Rhone.ADR11.Computation.polytomy5Poly₆ <- ADR11.Computation.polytomy5Poly₆,
    Rhone.ADR11.Computation.polytomy5Poly₇ <- ADR11.Computation.polytomy5Poly₇,
    Rhone.ADR11.Computation.polytomy5Poly₈ <- ADR11.Computation.polytomy5Poly₈,
    Rhone.ADR11.Computation.polytomy5Poly₉ <- ADR11.Computation.polytomy5Poly₉,
    Rhone.ADR11.Computation.polytomy5Poly <- ADR11.Computation.polytomy5Poly,
    Rhone.ADR11.Computation.polytomy5_cert <- ADR11.Computation.polytomy5_cert,
    Rhone.ADR11.Computation.u_polytomy5 <- ADR11.Computation.u_polytomy5
  changes: namespace renamed to Rhone.ADR11; module imports relocated; seven Unicode helper names
    made ASCII; citing docstrings added; tactics restyled
-/
module

public import Rhone.External.ADR11.Computation.Caterpillar5

/-! # ADR11 source port -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

@[expose] public section

namespace Rhone.ADR11.Computation

open Finset Real

/-- Source: vu_le2026_adr11, “ADR11/Computation/FiveTaxa.lean:41 ADR11.Computation.t5Code”. -/
def t5Code (b c : ℕ) : List ℕ := unrootL 5 [1, 2, 4, 8, 16, b, c, 31]

/-- Source: vu_le2026_adr11, “ADR11/Computation/FiveTaxa.lean:44 ADR11.Computation.T5code”. -/
def T5code : ℕ → List ℕ
  | 1 => t5Code 3 7 | 2 => t5Code 3 11 | 3 => t5Code 3 19 | 4 => t5Code 5 7
  | 5 => t5Code 5 13 | 6 => t5Code 5 21 | 7 => t5Code 9 11 | 8 => t5Code 9 13
  | 9 => t5Code 9 25 | 10 => t5Code 17 19 | 11 => t5Code 17 21 | 12 => t5Code 17 25
  | 13 => t5Code 6 7 | 14 => t5Code 10 11 | 15 => t5Code 18 19
  | _ => []

/-- Source: vu_le2026_adr11, “ADR11/Computation/FiveTaxa.lean:51 ADR11.Computation.decF_T5code”. -/
theorem decF_T5code : ∀ i ∈ Icc 1 15, decF 5 (T5code i) = T5 i := by decide +kernel

/-- Source: vu_le2026_adr11, “ADR11/Computation/FiveTaxa.lean:53 ADR11.Computation.valid_T5code”. -/
theorem valid_T5code : ∀ i ∈ Icc 1 15, Valid 5 (T5code i) := by decide +kernel

/-- Source: vu_le2026_adr11, “ADR11/Computation/FiveTaxa.lean:55 ADR11.Computation.T5code_sameSet”.
-/
theorem T5code_sameSet : ∀ i ∈ Icc 1 15, ∀ j ∈ Icc 1 15,
    sameSet (T5code i) (T5code j) = true → i = j := by decide +kernel

/-- Source: vu_le2026_adr11, “ADR11/Computation/FiveTaxa.lean:59 ADR11.Computation.T5_inj”. -/
theorem T5_inj {i j : ℕ} (hi : i ∈ Icc 1 15) (hj : j ∈ Icc 1 15) (h : T5 i = T5 j) : i = j := by
  rw [← decF_T5code i hi, ← decF_T5code j hj,
    decF_eq_iff_sameSet (valid_T5code i hi) (valid_T5code j hj)] at h
  exact T5code_sameSet i hi j hj h

/-- Source: vu_le2026_adr11, “ADR11/Computation/FiveTaxa.lean:65 ADR11.Computation.T5targets”. -/
def T5targets (P : ℕ → List (ℚ × List (ℕ × ℕ))) : List (List ℕ × List (ℚ × List (ℕ × ℕ))) :=
  (List.range' 1 15).map fun i => (T5code i, P i)

/-- Source: vu_le2026_adr11, “ADR11/Computation/FiveTaxa.lean:71
ADR11.Computation.u_eq_evalPoly_of_certAllB”. -/
theorem u_eq_evalPoly_of_certAllB (σ : SpeciesTree (Fin 5)) {H : Finset (Finset (Fin 5))}
    (hσ : σ.clusters = H) (T : PTree) (hwf : T.wfB 5 H = true) (htop : T.code = 31)
    (P : ℕ → List (ℚ × List (ℕ × ℕ)))
    (hc : certAllB 5 (T.unrootedL 5 5 id) (T5targets P) = true) {i : ℕ} (hi : i ∈ Icc 1 15) :
    u σ i = evalPoly σ.length (P i) := by
  have hmem : ∀ j ∈ List.range' 1 15, j ∈ Icc 1 15 := by
    intro j hj
    rw [List.mem_range'_1] at hj
    rw [mem_Icc]
    omega
  rw [u, unrootedDist_eq_sum_targets σ hσ T hwf htop hc, T5targets, List.map_map]
  rw [show ((fun t : List ℕ × List (ℚ × List (ℕ × ℕ)) =>
      if decF 5 t.1 = T5 i then evalPoly σ.length t.2 else 0) ∘ fun j => (T5code j, P j)) =
      fun j => if decF 5 (T5code j) = T5 i then evalPoly σ.length (P j) else 0 from rfl]
  have hterm : ∀ j ∈ List.range' 1 15,
      (if decF 5 (T5code j) = T5 i then evalPoly σ.length (P j) else 0) =
        if j = i then evalPoly σ.length (P j) else 0 := by
    intro j hj
    rw [decF_T5code j (hmem j hj)]
    by_cases h : j = i
    · subst h
      simp
    · rw [ite_eq_right (fun h' => h (T5_inj (hmem j hj) hi h')), ite_eq_right h]
  rw [List.map_congr_left hterm, ← List.sum_toFinset _ List.nodup_range', Finset.sum_ite_eq',
    ite_eq_left (List.mem_toFinset.2 (List.mem_range'_1.2 (by rw [mem_Icc] at hi; omega)))]

/-- Source: vu_le2026_adr11, “ADR11/Computation/FiveTaxa.lean:99
ADR11.Computation.unrootedDist_eq_sum_T5”. -/
theorem unrootedDist_eq_sum_T5 (σ : SpeciesTree (Fin 5)) {H : Finset (Finset (Fin 5))}
    (hσ : σ.clusters = H) (T : PTree) (hwf : T.wfB 5 H = true) (htop : T.code = 31)
    (P : ℕ → List (ℚ × List (ℕ × ℕ)))
    (hc : certAllB 5 (T.unrootedL 5 5 id) (T5targets P) = true) (U : Finset (Finset (Fin 5))) :
    σ.unrootedDist id U = ∑ i ∈ Icc 1 15, if T5 i = U then evalPoly σ.length (P i) else 0 := by
  have hmem : ∀ j ∈ List.range' 1 15, j ∈ Icc 1 15 := by
    intro j hj
    rw [List.mem_range'_1] at hj
    rw [mem_Icc]
    omega
  rw [unrootedDist_eq_sum_targets σ hσ T hwf htop hc U, T5targets, List.map_map]
  rw [show ((fun t : List ℕ × List (ℚ × List (ℕ × ℕ)) =>
      if decF 5 t.1 = U then evalPoly σ.length t.2 else 0) ∘ fun j => (T5code j, P j)) =
      fun j => if decF 5 (T5code j) = U then evalPoly σ.length (P j) else 0 from rfl]
  rw [List.map_congr_left (fun j hj => by rw [decF_T5code j (hmem j hj)]),
    ← List.sum_toFinset _ List.nodup_range']
  congr 1

/-- Source: vu_le2026_adr11, “ADR11/Computation/FiveTaxa.lean:119
ADR11.Computation.unrootedDist_eq_zero_of_ne_T5”. -/
theorem unrootedDist_eq_zero_of_ne_T5 (σ : SpeciesTree (Fin 5)) {H : Finset (Finset (Fin 5))}
    (hσ : σ.clusters = H) (T : PTree) (hwf : T.wfB 5 H = true) (htop : T.code = 31)
    (P : ℕ → List (ℚ × List (ℕ × ℕ)))
    (hc : certAllB 5 (T.unrootedL 5 5 id) (T5targets P) = true) {U : Finset (Finset (Fin 5))}
    (hU : ∀ i ∈ Icc 1 15, T5 i ≠ U) : σ.unrootedDist id U = 0 := by
  rw [unrootedDist_eq_sum_T5 σ hσ T hwf htop P hc U]
  exact Finset.sum_eq_zero fun i hi => ite_eq_right (hU i hi)

/-- Source: vu_le2026_adr11, “ADR11/Computation/FiveTaxa.lean:129 ADR11.Computation.decC_5_3”. -/
theorem decC_5_3 : decC 5 3 = {0, 1} := by decide +kernel

/-- Source: vu_le2026_adr11, “ADR11/Computation/FiveTaxa.lean:131 ADR11.Computation.decC_5_7”. -/
theorem decC_5_7 : decC 5 7 = {0, 1, 2} := by decide +kernel

/-- Source: vu_le2026_adr11, “ADR11/Computation/FiveTaxa.lean:133 ADR11.Computation.decC_5_15”. -/
theorem decC_5_15 : decC 5 15 = {0, 1, 2, 3} := by decide +kernel

/-- Source: vu_le2026_adr11, “ADR11/Computation/FiveTaxa.lean:135 ADR11.Computation.decC_5_24”. -/
theorem decC_5_24 : decC 5 24 = {3, 4} := by decide +kernel

/-- Source: vu_le2026_adr11, “ADR11/Computation/FiveTaxa.lean:137 ADR11.Computation.decC_5_27”. -/
theorem decC_5_27 : decC 5 27 = {0, 1, 3, 4} := by decide +kernel

/-- Source: vu_le2026_adr11, “ADR11/Computation/FiveTaxa.lean:142 ADR11.Computation.bal5Shape”. -/
def bal5Shape : PTree :=
  .node 31 [.node 7 [.node 3 [.leaf 0, .leaf 1], .leaf 2], .node 24 [.leaf 3, .leaf 4]]

/-- Source: vu_le2026_adr11, “ADR11/Computation/FiveTaxa.lean:146 ADR11.Computation.pseudo5Shape”.
-/
def pseudo5Shape : PTree :=
  .node 31 [.node 27 [.node 3 [.leaf 0, .leaf 1], .node 24 [.leaf 3, .leaf 4]], .leaf 2]

/-- Source: vu_le2026_adr11, “ADR11/Computation/FiveTaxa.lean:150 ADR11.Computation.polytomy5Shape”.
-/
def polytomy5Shape : ℕ → PTree
  | 1 => .node 31 [.leaf 0, .leaf 1, .leaf 2, .leaf 3, .leaf 4]
  | 2 => .node 31 [.leaf 0, .leaf 1, .leaf 2, .node 24 [.leaf 3, .leaf 4]]
  | 3 => .node 31 [.node 15 [.leaf 0, .leaf 1, .leaf 2, .leaf 3], .leaf 4]
  | 4 => .node 31 [.node 7 [.leaf 0, .leaf 1, .leaf 2], .leaf 3, .leaf 4]
  | 5 => .node 31 [.node 3 [.leaf 0, .leaf 1], .node 24 [.leaf 3, .leaf 4], .leaf 2]
  | 6 => .node 31 [.node 7 [.node 3 [.leaf 0, .leaf 1], .leaf 2], .leaf 3, .leaf 4]
  | 7 => .node 31 [.node 27 [.node 3 [.leaf 0, .leaf 1], .leaf 3, .leaf 4], .leaf 2]
  | 8 => .node 31 [.node 7 [.leaf 0, .leaf 1, .leaf 2], .node 24 [.leaf 3, .leaf 4]]
  | 9 => .node 31 [.node 15 [.node 7 [.leaf 0, .leaf 1, .leaf 2], .leaf 3], .leaf 4]
  | _ => .node 31 []

/-- Source: vu_le2026_adr11, “ADR11/Computation/FiveTaxa.lean:162 ADR11.Computation.bal5Shape_wfB”.
-/
theorem bal5Shape_wfB : bal5Shape.wfB 5 balanced5 = true := by decide +kernel

/--
Source: vu_le2026_adr11, “ADR11/Computation/FiveTaxa.lean:164 ADR11.Computation.pseudo5Shape_wfB”.
-/
theorem pseudo5Shape_wfB : pseudo5Shape.wfB 5 pseudocaterpillar5 = true := by decide +kernel

/--
Source: vu_le2026_adr11, “ADR11/Computation/FiveTaxa.lean:166 ADR11.Computation.polytomy5Shape_wfB”.
-/
theorem polytomy5Shape_wfB : ∀ k ∈ Icc 1 9, (polytomy5Shape k).wfB 5 (polytomy5 k) = true := by
  decide +kernel

/-- Source: vu_le2026_adr11, “ADR11/Computation/FiveTaxa.lean:169
ADR11.Computation.polytomy5Shape_code”. -/
theorem polytomy5Shape_code (k : ℕ) : (polytomy5Shape k).code = 31 := by
  unfold polytomy5Shape
  split <;> rfl

/-- Source: vu_le2026_adr11, “ADR11/Computation/FiveTaxa.lean:177 ADR11.Computation.bal5Poly”. -/
def bal5Poly : ℕ → List (ℚ × List (ℕ × ℕ))
  | 1 => [(1, []), (-2/3, [(3, 1)]), (-2/3, [(7, 1), (24, 1)]), (1/3, [(3, 1), (7, 1), (24, 1)]),
      (1/15, [(3, 1), (7, 3), (24, 1)])]
  | 2 | 3 => [(1/3, [(7, 1), (24, 1)]), (-1/6, [(3, 1), (7, 1), (24, 1)]),
      (-1/10, [(3, 1), (7, 3), (24, 1)])]
  | 4 | 13 => [(1/3, [(3, 1)]), (-1/3, [(3, 1), (7, 1), (24, 1)]),
      (1/15, [(3, 1), (7, 3), (24, 1)])]
  | 5 | 6 | 9 | 12 => [(1/6, [(3, 1), (7, 1), (24, 1)]), (-1/10, [(3, 1), (7, 3), (24, 1)])]
  | _ => [(1/15, [(3, 1), (7, 3), (24, 1)])]

/-- Source: vu_le2026_adr11, “ADR11/Computation/FiveTaxa.lean:189 ADR11.Computation.cat5Poly”. -/
def cat5Poly : ℕ → List (ℚ × List (ℕ × ℕ))
  | 1 => [(1, []), (-2/3, [(3, 1)]), (-2/3, [(7, 1)]), (1/3, [(3, 1), (7, 1)]),
      (1/18, [(3, 1), (7, 3)]), (1/90, [(3, 1), (7, 3), (15, 6)])]
  | 2 => [(1/3, [(7, 1)]), (-1/6, [(3, 1), (7, 1)]), (-1/9, [(3, 1), (7, 3)]),
      (1/90, [(3, 1), (7, 3), (15, 6)])]
  | 3 => [(1/3, [(7, 1)]), (-1/6, [(3, 1), (7, 1)]), (-1/18, [(3, 1), (7, 3)]),
      (-2/45, [(3, 1), (7, 3), (15, 6)])]
  | 4 | 13 => [(1/3, [(3, 1)]), (-1/3, [(3, 1), (7, 1)]), (1/18, [(3, 1), (7, 3)]),
      (1/90, [(3, 1), (7, 3), (15, 6)])]
  | 5 | 12 => [(1/6, [(3, 1), (7, 1)]), (-1/9, [(3, 1), (7, 3)]),
      (1/90, [(3, 1), (7, 3), (15, 6)])]
  | 6 | 9 => [(1/6, [(3, 1), (7, 1)]), (-1/18, [(3, 1), (7, 3)]),
      (-2/45, [(3, 1), (7, 3), (15, 6)])]
  | _ => [(1/18, [(3, 1), (7, 3)]), (1/90, [(3, 1), (7, 3), (15, 6)])]

/-- Source: vu_le2026_adr11, “ADR11/Computation/FiveTaxa.lean:206 ADR11.Computation.pseudo5Poly”. -/
def pseudo5Poly : ℕ → List (ℚ × List (ℕ × ℕ))
  | 1 => [(1, []), (-2/3, [(3, 1)]), (-2/3, [(24, 1)]), (4/9, [(3, 1), (24, 1)]),
      (-2/45, [(3, 1), (24, 1), (27, 6)])]
  | 2 | 3 => [(1/3, [(24, 1)]), (-5/18, [(3, 1), (24, 1)]), (1/90, [(3, 1), (24, 1), (27, 6)])]
  | 4 | 13 => [(1/3, [(3, 1)]), (-5/18, [(3, 1), (24, 1)]), (1/90, [(3, 1), (24, 1), (27, 6)])]
  | 8 | 11 => [(1/9, [(3, 1), (24, 1)]), (-2/45, [(3, 1), (24, 1), (27, 6)])]
  | _ => [(1/18, [(3, 1), (24, 1)]), (1/90, [(3, 1), (24, 1), (27, 6)])]

/-- Source: vu_le2026_adr11, “ADR11/Computation/FiveTaxa.lean:214 ADR11.Computation.bal5_cert”. -/
theorem bal5_cert : certAllB 5 (bal5Shape.unrootedL 5 5 id) (T5targets bal5Poly) = true := by
  decide +kernel

/-- Source: vu_le2026_adr11, “ADR11/Computation/FiveTaxa.lean:217 ADR11.Computation.cat5_cert”. -/
theorem cat5_cert : certAllB 5 (cat5Shape.unrootedL 5 5 id) (T5targets cat5Poly) = true := by
  decide +kernel

/-- Source: vu_le2026_adr11, “ADR11/Computation/FiveTaxa.lean:220 ADR11.Computation.pseudo5_cert”.
-/
theorem pseudo5_cert :
    certAllB 5 (pseudo5Shape.unrootedL 5 5 id) (T5targets pseudo5Poly) = true := by
  decide +kernel

/-- Source: vu_le2026_adr11, “ADR11/Computation/FiveTaxa.lean:225 ADR11.Computation.u_bal5”. -/
theorem u_bal5 (σ : SpeciesTree (Fin 5)) (hσ : σ.clusters = balanced5) {i : ℕ}
    (hi : i ∈ Icc 1 15) : u σ i = evalPoly σ.length (bal5Poly i) :=
  u_eq_evalPoly_of_certAllB σ hσ bal5Shape bal5Shape_wfB rfl bal5Poly bal5_cert hi

/-- Source: vu_le2026_adr11, “ADR11/Computation/FiveTaxa.lean:230 ADR11.Computation.u_cat5”. -/
theorem u_cat5 (σ : SpeciesTree (Fin 5)) (hσ : σ.clusters = caterpillar5) {i : ℕ}
    (hi : i ∈ Icc 1 15) : u σ i = evalPoly σ.length (cat5Poly i) :=
  u_eq_evalPoly_of_certAllB σ hσ cat5Shape cat5Shape_wfB rfl cat5Poly cat5_cert hi

/-- Source: vu_le2026_adr11, “ADR11/Computation/FiveTaxa.lean:235 ADR11.Computation.u_pseudo5”. -/
theorem u_pseudo5 (σ : SpeciesTree (Fin 5)) (hσ : σ.clusters = pseudocaterpillar5) {i : ℕ}
    (hi : i ∈ Icc 1 15) : u σ i = evalPoly σ.length (pseudo5Poly i) :=
  u_eq_evalPoly_of_certAllB σ hσ pseudo5Shape pseudo5Shape_wfB rfl pseudo5Poly pseudo5_cert hi

/-- Source: vu_le2026_adr11, “ADR11/Computation/FiveTaxa.lean:242 ADR11.Computation.polytomy5Poly₁”.
-/
def polytomy5Poly₁ : ℕ → List (ℚ × List (ℕ × ℕ))
  | _ => [(1/15, [])]

/-- Source: vu_le2026_adr11, “ADR11/Computation/FiveTaxa.lean:246 ADR11.Computation.polytomy5Poly₂”.
-/
def polytomy5Poly₂ : ℕ → List (ℚ × List (ℕ × ℕ))
  | 1 | 4 | 13 => [(1/3, []), (-4/15, [(24, 1)])]
  | _ => [(1/15, [(24, 1)])]

/-- Source: vu_le2026_adr11, “ADR11/Computation/FiveTaxa.lean:251 ADR11.Computation.polytomy5Poly₃”.
-/
def polytomy5Poly₃ : ℕ → List (ℚ × List (ℕ × ℕ))
  | 3 | 6 | 9 => [(1/9, []), (-2/45, [(15, 6)])]
  | _ => [(1/18, []), (1/90, [(15, 6)])]

/-- Source: vu_le2026_adr11, “ADR11/Computation/FiveTaxa.lean:256 ADR11.Computation.polytomy5Poly₄”.
-/
def polytomy5Poly₄ : ℕ → List (ℚ × List (ℕ × ℕ))
  | 1 | 4 | 13 => [(1/3, []), (-1/3, [(7, 1)]), (1/15, [(7, 3)])]
  | 2 | 3 | 5 | 6 | 9 | 12 => [(1/6, [(7, 1)]), (-1/10, [(7, 3)])]
  | _ => [(1/15, [(7, 3)])]

/-- Source: vu_le2026_adr11, “ADR11/Computation/FiveTaxa.lean:262 ADR11.Computation.polytomy5Poly₅”.
-/
def polytomy5Poly₅ : ℕ → List (ℚ × List (ℕ × ℕ))
  | 1 => [(1, []), (-2/3, [(3, 1)]), (-2/3, [(24, 1)]), (2/5, [(3, 1), (24, 1)])]
  | 2 | 3 => [(1/3, [(24, 1)]), (-4/15, [(3, 1), (24, 1)])]
  | 4 | 13 => [(1/3, [(3, 1)]), (-4/15, [(3, 1), (24, 1)])]
  | _ => [(1/15, [(3, 1), (24, 1)])]

/-- Source: vu_le2026_adr11, “ADR11/Computation/FiveTaxa.lean:269 ADR11.Computation.polytomy5Poly₆”.
-/
def polytomy5Poly₆ : ℕ → List (ℚ × List (ℕ × ℕ))
  | 1 => [(1, []), (-2/3, [(3, 1)]), (-2/3, [(7, 1)]), (1/3, [(3, 1), (7, 1)]),
      (1/15, [(3, 1), (7, 3)])]
  | 2 | 3 => [(1/3, [(7, 1)]), (-1/6, [(3, 1), (7, 1)]), (-1/10, [(3, 1), (7, 3)])]
  | 4 | 13 => [(1/3, [(3, 1)]), (-1/3, [(3, 1), (7, 1)]), (1/15, [(3, 1), (7, 3)])]
  | 5 | 6 | 9 | 12 => [(1/6, [(3, 1), (7, 1)]), (-1/10, [(3, 1), (7, 3)])]
  | _ => [(1/15, [(3, 1), (7, 3)])]

/-- Source: vu_le2026_adr11, “ADR11/Computation/FiveTaxa.lean:278 ADR11.Computation.polytomy5Poly₇”.
-/
def polytomy5Poly₇ : ℕ → List (ℚ × List (ℕ × ℕ))
  | 1 => [(1/3, []), (-2/9, [(3, 1)]), (-2/45, [(3, 1), (27, 6)])]
  | 2 | 3 => [(1/3, []), (-5/18, [(3, 1)]), (1/90, [(3, 1), (27, 6)])]
  | 8 | 11 => [(1/9, [(3, 1)]), (-2/45, [(3, 1), (27, 6)])]
  | _ => [(1/18, [(3, 1)]), (1/90, [(3, 1), (27, 6)])]

/-- Source: vu_le2026_adr11, “ADR11/Computation/FiveTaxa.lean:285 ADR11.Computation.polytomy5Poly₈”.
-/
def polytomy5Poly₈ : ℕ → List (ℚ × List (ℕ × ℕ))
  | 1 | 4 | 13 => [(1/3, []), (-1/3, [(7, 1), (24, 1)]), (1/15, [(7, 3), (24, 1)])]
  | 2 | 3 | 5 | 6 | 9 | 12 => [(1/6, [(7, 1), (24, 1)]), (-1/10, [(7, 3), (24, 1)])]
  | _ => [(1/15, [(7, 3), (24, 1)])]

/-- Source: vu_le2026_adr11, “ADR11/Computation/FiveTaxa.lean:291 ADR11.Computation.polytomy5Poly₉”.
-/
def polytomy5Poly₉ : ℕ → List (ℚ × List (ℕ × ℕ))
  | 1 | 4 | 13 => [(1/3, []), (-1/3, [(7, 1)]), (1/18, [(7, 3)]), (1/90, [(7, 3), (15, 6)])]
  | 2 | 5 | 12 => [(1/6, [(7, 1)]), (-1/9, [(7, 3)]), (1/90, [(7, 3), (15, 6)])]
  | 3 | 6 | 9 => [(1/6, [(7, 1)]), (-1/18, [(7, 3)]), (-2/45, [(7, 3), (15, 6)])]
  | _ => [(1/18, [(7, 3)]), (1/90, [(7, 3), (15, 6)])]

/-- Source: vu_le2026_adr11, “ADR11/Computation/FiveTaxa.lean:298 ADR11.Computation.polytomy5Poly”.
-/
def polytomy5Poly : ℕ → ℕ → List (ℚ × List (ℕ × ℕ))
  | 1 => polytomy5Poly₁ | 2 => polytomy5Poly₂ | 3 => polytomy5Poly₃ | 4 => polytomy5Poly₄
  | 5 => polytomy5Poly₅ | 6 => polytomy5Poly₆ | 7 => polytomy5Poly₇ | 8 => polytomy5Poly₈
  | 9 => polytomy5Poly₉ | _ => fun _ => []

/-- Source: vu_le2026_adr11, “ADR11/Computation/FiveTaxa.lean:303 ADR11.Computation.polytomy5_cert”.
-/
theorem polytomy5_cert : ∀ k ∈ Icc 1 9,
    certAllB 5 ((polytomy5Shape k).unrootedL 5 5 id) (T5targets (polytomy5Poly k)) = true := by
  decide +kernel

/-- Source: vu_le2026_adr11, “ADR11/Computation/FiveTaxa.lean:309 ADR11.Computation.u_polytomy5”. -/
theorem u_polytomy5 {k : ℕ} (hk : k ∈ Icc 1 9) (σ : SpeciesTree (Fin 5))
    (hσ : σ.clusters = polytomy5 k) {i : ℕ} (hi : i ∈ Icc 1 15) :
    u σ i = evalPoly σ.length (polytomy5Poly k i) :=
  u_eq_evalPoly_of_certAllB σ hσ (polytomy5Shape k) (polytomy5Shape_wfB k hk)
    (polytomy5Shape_code k) (polytomy5Poly k) (polytomy5_cert k hk) hi

end Rhone.ADR11.Computation
