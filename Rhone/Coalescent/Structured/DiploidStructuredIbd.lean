/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.IdentityByDescent.WrightFisherIslandFounderIbd
public import Rhone.MarkovChain.InbreedingEffectiveSampling

/-! # Diploid founder IBD under spatial and mating-system structure

IBD recursions for diploid Wright–Fisher with structure, in two senses:
1. Spatial structure (diploid Wright–Fisher island): deme `u` holds `N u` diploid individuals
   (`2 * N u` gene copies) with random union of gametes drawn from source deme `u` with
   symmetric migration mass `symmetricMigration m k u`, uniform parent individual `1 / N u`,
   and uniform homolog `1 / 2`. This parent kernel coincides with `islandParentKernel (2 * N)`
   and obeys the island class recursion at every generation.
2. Mating-system structure (no selfing): each of `N ≥ 2` diploid newborns independently chooses
   an ordered pair of distinct parent individuals uniformly and one uniform homolog from each.
   Within-individual identity `f` and between-individual identity `F_b` obey the exact coupled
   two-class recursion `f' = F_b` and `F_b' = 1 / (2 * N) + (1 / N - 1 / (2 * N)) * f +
   (1 - 1 / N) * F_b`, whereas the panmictic scalar recursion fails (witness at `N = 2`).
-/

@[expose] public section
noncomputable section

namespace Rhone.Coalescent.DiploidStructuredIbd

open Finset Matrix Rhone.MarkovChain
open Rhone.MarkovChain.StructuredIbd
open Rhone.Coalescent.WrightFisherIslandIbd

section SpatialDiploidIsland

variable {D A : Type} [Fintype D] [DecidableEq D] [DecidableEq A]

/-- Individual-level diploid island parent mass: migrate from `k` to `p.1`, pick one of `N p.1`
diploid individuals uniformly, and pick one of its two homologs uniformly. -/
def diploidIslandParentMass (m : ℝ) (N : D → ℕ) (k : D) (p : Slot (fun u => 2 * N u)) : ℝ :=
  symmetricMigration m k p.1 * (1 / (N p.1 : ℝ)) * (1 / 2)

theorem diploidIslandParentMass_eq (m : ℝ) (N : D → ℕ) (k : D)
    (p : Slot (fun u => 2 * N u)) :
    diploidIslandParentMass m N k p =
      parentMass (symmetricMigration m) (uniformWithin (fun u => 2 * N u)) k p := by
  unfold diploidIslandParentMass parentMass uniformWithin
  push_cast
  ring

/-- Parent kernel of the diploid Wright–Fisher island with `N u` individuals per deme. -/
def diploidIslandKernel (N : D → ℕ) (hN : ∀ u, 0 < N u) (hd : 2 ≤ Fintype.card D)
    (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    ParentKernel (Slot (fun u => 2 * N u)) :=
  islandParentKernel (fun u => 2 * N u) (fun u => by have := hN u; omega) hd m hm0 hm1

/-- Reading (i) one-generation class recursion for the diploid Wright–Fisher island.
Source: durrett2008, sec. 5.2, proof of Thm. 5.4, pp. 165–166; sec. 1.2, Thm. 1.3, p. 7. -/
theorem diploid_island_ibd_step [Fintype A] {N : D → ℕ} (hN : ∀ u, 0 < N u)
    (hd : 2 ≤ Fintype.card D) (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (g : Slot (fun u => 2 * N u) → A) {x y : Slot (fun u => 2 * N u)} (hxy : x ≠ y) :
    (forwardChain (diploidIslandKernel N hN hd m hm0 hm1)).expect
      (fun roster => founderAgreement roster (x, y)) g =
      classStep (fun u => 2 * N u) (symmetricMigration m) (distinctSourceIbd g) x.1 y.1 :=
  haploid_island_ibd_step (fun u => by have := hN u; omega) hd m hm0 hm1 g hxy

/-- Reading (i) multi-generation class recursion for the diploid Wright–Fisher island. -/
theorem diploid_island_ibd_generations [Fintype A] {N : D → ℕ} (hN : ∀ u, 0 < N u)
    (hd : 2 ≤ Fintype.card D) (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (g : Slot (fun u => 2 * N u) → A) (t : ℕ)
    {x y : Slot (fun u => 2 * N u)} (hxy : x ≠ y) :
    let C := forwardChain (A := A) (diploidIslandKernel N hN hd m hm0 hm1)
    C.expectN (t + 1) (fun roster => founderAgreement roster (x, y)) g =
      classStep (fun u => 2 * N u) (symmetricMigration m)
        (fun u v => C.expectN t (fun roster => distinctSourceIbd roster u v) g) x.1 y.1 :=
  structured_island_ibd_generations (fun u => by have := hN u; omega) hd m hm0 hm1 g t hxy

/-- Reading (i) global distinct-copy IBD average in the diploid Wright–Fisher island. -/
theorem diploid_global_island_ibd_generations [Fintype A] {N : D → ℕ} (hN : ∀ u, 0 < N u)
    (hd : 2 ≤ Fintype.card D) (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (g : Slot (fun u => 2 * N u) → A) (t : ℕ) :
    let C := forwardChain (A := A) (diploidIslandKernel N hN hd m hm0 hm1)
    let F := fun u v => C.expectN t (fun roster => distinctSourceIbd roster u v) g
    C.expectN (t + 1) globalRosterIbd g =
      (∑ z : DistinctPair (fun u => 2 * N u),
        classStep (fun u => 2 * N u) (symmetricMigration m) F z.val.1.1 z.val.2.1) /
        Fintype.card (DistinctPair (fun u => 2 * N u)) :=
  global_island_ibd_generations (fun u => by have := hN u; omega) hd m hm0 hm1 g t

end SpatialDiploidIsland

section NoSelfingMating

abbrev DiploidCopy (N : ℕ) := Fin N × Fin 2
abbrev DistinctParents (N : ℕ) := {q : Fin N × Fin N // q.1 ≠ q.2}
abbrev NoSelfingDraw (N : ℕ) := DistinctParents N × (Fin 2 × Fin 2)

/-- Uniform probability of one newborn's distinct-parent and homolog draw under no selfing. -/
def noSelfingDrawWeight (N : ℕ) : ℝ := 1 / ((N : ℝ) * (N - 1 : ℕ) * 4)

/-- Product weight of `N` independent no-selfing newborn draws. -/
def noSelfingGenWeight (N : ℕ) (_ : Fin N → NoSelfingDraw N) : ℝ :=
  ∏ _j : Fin N, noSelfingDrawWeight N

/-- Parent copy in `Fin N × Fin 2` inherited by homolog `h` under draw `d`. -/
def noSelfingParent {N : ℕ} (d : NoSelfingDraw N) (h : Fin 2) : DiploidCopy N :=
  if h = 0 then (d.1.1.1, d.2.1) else (d.1.1.2, d.2.2)

/-- Apply one generation of no-selfing reproduction to a diploid founder roster. -/
def noSelfingInherit {N : ℕ} {A : Type*} (ω : Fin N → NoSelfingDraw N)
    (g : DiploidCopy N → A) : DiploidCopy N → A :=
  fun jh => g (noSelfingParent (ω jh.1) jh.2)

private theorem card_distinctParents (N : ℕ) (hN : 2 ≤ N) :
    Fintype.card (DistinctParents N) = N * (N - 1) := by
  have hpart :
      (univ.filter fun q : Fin N × Fin N => q.1 ≠ q.2).card +
      (univ.filter fun q : Fin N × Fin N => q.1 = q.2).card = N * N := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (univ : Finset (Fin N × Fin N))) (p := fun q => q.1 = q.2)
    simpa [add_comm, Fintype.card_prod, Fintype.card_fin] using h
  have hdiag : (univ.filter fun q : Fin N × Fin N => q.1 = q.2).card = N := by
    have hbij : (univ.filter fun q : Fin N × Fin N => q.1 = q.2).card =
        (univ : Finset (Fin N)).card := by
      refine Finset.card_bij (fun q _ => q.1) (fun _ _ => mem_univ _) ?_ ?_
      · intro q1 hq1 q2 hq2 hEq
        have e1 : q1.1 = q1.2 := (mem_filter.mp hq1).2
        have e2 : q2.1 = q2.2 := (mem_filter.mp hq2).2
        exact Prod.ext hEq (e1.symm.trans (hEq.trans e2))
      · intro i _
        exact ⟨(i, i), mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
    simpa using hbij
  rw [Fintype.card_subtype]
  have hmul : N * (N - 1) + N = N * N := by
    cases N with
    | zero => omega
    | succ m => simp [Nat.mul_succ]
  omega

private theorem sum_noSelfingDrawWeight {N : ℕ} (hN : 2 ≤ N) :
    (∑ _d : NoSelfingDraw N, noSelfingDrawWeight N) = 1 := by
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  have hNm0 : ((N - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show N - 1 ≠ 0 by omega)
  simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
    card_distinctParents N hN, nsmul_eq_mul, noSelfingDrawWeight]
  push_cast
  field_simp [hN0, hNm0]

private theorem sum_noSelfingGenWeight {N : ℕ} (hN : 2 ≤ N) :
    (∑ ω : Fin N → NoSelfingDraw N, noSelfingGenWeight N ω) = 1 := by
  unfold noSelfingGenWeight
  rw [← Fintype.prod_sum (fun (_ : Fin N) (_ : NoSelfingDraw N) => noSelfingDrawWeight N)]
  simp [sum_noSelfingDrawWeight hN]

/-- The no-selfing diploid Wright–Fisher founder-label chain. -/
def noSelfingChain {N : ℕ} {A : Type*} [Fintype A] [DecidableEq A] (hN : 2 ≤ N) :
    FinChain (DiploidCopy N → A) where
  P g h := ∑ ω : Fin N → NoSelfingDraw N,
    if noSelfingInherit ω g = h then noSelfingGenWeight N ω else 0
  nonneg _ _ := sum_nonneg fun ω _ => by
    split_ifs
    · exact prod_nonneg fun _ _ => div_nonneg zero_le_one (by positivity)
    · exact le_rfl
  row_sum g := by
    rw [sum_comm]
    simpa using sum_noSelfingGenWeight hN

theorem noSelfingChain_expect {N : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    (hN : 2 ≤ N) (f : (DiploidCopy N → A) → ℝ) (g : DiploidCopy N → A) :
    (noSelfingChain hN).expect f g =
      ∑ ω : Fin N → NoSelfingDraw N, noSelfingGenWeight N ω * f (noSelfingInherit ω g) := by
  rw [FinChain.expect_apply]
  simp only [noSelfingChain, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp

/-- Within-individual founder identity `f(g)`. -/
def withinIndIbd {A : Type*} [DecidableEq A] (N : ℕ) (g : DiploidCopy N → A) : ℝ :=
  (∑ i : Fin N, if g (i, 0) = g (i, 1) then (1 : ℝ) else 0) / (N : ℝ)

/-- Between-individual founder identity `F_between(g)`. -/
def betweenIndIbd {A : Type*} [DecidableEq A] (N : ℕ) (g : DiploidCopy N → A) : ℝ :=
  (∑ i : Fin N, ∑ j : Fin N,
    if i ≠ j then
      ∑ a : Fin 2, ∑ b : Fin 2, if g (i, a) = g (j, b) then (1 : ℝ) else 0
    else 0) / (4 * (N : ℝ) * (N - 1 : ℕ))

/-- Overall distinct-copy founder identity on the `2 * N` diploid gene copies. -/
def allDistinctIbd {A : Type*} [DecidableEq A] (N : ℕ) (g : DiploidCopy N → A) : ℝ :=
  (∑ x : DiploidCopy N, ∑ y : DiploidCopy N,
    if x ≠ y ∧ g x = g y then (1 : ℝ) else 0) / ((2 * (N : ℝ)) * (2 * (N : ℝ) - 1))

/-- Exact decomposition of overall distinct-copy IBD into within- and between-individual classes. -/
theorem allDistinctIbd_eq {A : Type*} [DecidableEq A] {N : ℕ} (hN : 2 ≤ N)
    (g : DiploidCopy N → A) :
    allDistinctIbd N g =
      (withinIndIbd N g + (2 * (N : ℝ) - 2) * betweenIndIbd N g) / (2 * (N : ℝ) - 1) := by
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  have hNm : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hNm0 : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have h2Nm0 : 2 * (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hsplit :
      (∑ x : DiploidCopy N, ∑ y : DiploidCopy N, if x ≠ y ∧ g x = g y then (1 : ℝ) else 0) =
      2 * (∑ i : Fin N, if g (i, 0) = g (i, 1) then (1 : ℝ) else 0) +
      (∑ i : Fin N, ∑ j : Fin N,
        if i ≠ j then ∑ a : Fin 2, ∑ b : Fin 2, if g (i, a) = g (j, b) then (1 : ℝ) else 0
        else 0) := by
    simp only [Fintype.sum_prod_type]
    have hreorder :
        (∑ i : Fin N, ∑ a : Fin 2, ∑ j : Fin N, ∑ b : Fin 2,
          if (i, a) ≠ (j, b) ∧ g (i, a) = g (j, b) then (1 : ℝ) else 0) =
        ∑ i : Fin N, ∑ j : Fin N, ∑ a : Fin 2, ∑ b : Fin 2,
          if (i, a) ≠ (j, b) ∧ g (i, a) = g (j, b) then (1 : ℝ) else 0 := by
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
    rw [hreorder]
    have hcase (i j : Fin N) :
        (∑ a : Fin 2, ∑ b : Fin 2,
          if (i, a) ≠ (j, b) ∧ g (i, a) = g (j, b) then (1 : ℝ) else 0) =
        (if i = j then 2 * (if g (i, 0) = g (i, 1) then (1 : ℝ) else 0) else 0) +
        (if i ≠ j then
          ∑ a : Fin 2, ∑ b : Fin 2, if g (i, a) = g (j, b) then (1 : ℝ) else 0 else 0) := by
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, ne_eq, not_true_eq_false, add_zero, Fin.sum_univ_two]
        by_cases h01 : g (i, 0) = g (i, 1)
        · simp [h01]; ring
        · simp [h01, Ne.symm h01]
      · simp only [hij, ↓reduceIte, ne_eq, not_false_eq_true, zero_add]
        refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
        have hne : (i, a) ≠ (j, b) := fun h => hij (Prod.mk.inj h).1
        simp [hne]
    simp_rw [hcase, sum_add_distrib]
    congr 1
    simp only [sum_ite_eq, mem_univ, ite_true, ← mul_sum]
  unfold allDistinctIbd withinIndIbd betweenIndIbd
  rw [hsplit, hNm]
  field_simp [hN0, hNm0, h2Nm0]
  ring

private theorem noSelfingGenWeight_one {N : ℕ} (hN : 2 ≤ N) (j : Fin N)
    (φ : NoSelfingDraw N → ℝ) :
    (∑ ω : Fin N → NoSelfingDraw N, noSelfingGenWeight N ω * φ (ω j)) =
      ∑ d : NoSelfingDraw N, noSelfingDrawWeight N * φ d := by
  let term (k : Fin N) (d : NoSelfingDraw N) : ℝ :=
    noSelfingDrawWeight N * (if k = j then φ d else 1)
  have he (ω : Fin N → NoSelfingDraw N) :
      noSelfingGenWeight N ω * φ (ω j) = ∏ k, term k (ω k) := by
    unfold noSelfingGenWeight term
    simp only [Finset.prod_mul_distrib, Finset.prod_ite_eq', mem_univ, ite_true]
  rw [sum_congr rfl fun ω _ => he ω, ← Fintype.prod_sum term, Finset.prod_eq_single j]
  · simp [term]
  · intro k _ hk
    simp [term, hk, sum_noSelfingDrawWeight hN]
  · simp

private theorem noSelfingGenWeight_two {N : ℕ} (hN : 2 ≤ N) {i j : Fin N} (hij : i ≠ j)
    (φ : NoSelfingDraw N → NoSelfingDraw N → ℝ) :
    (∑ ω : Fin N → NoSelfingDraw N, noSelfingGenWeight N ω * φ (ω i) (ω j)) =
      ∑ di : NoSelfingDraw N, ∑ dj : NoSelfingDraw N,
        noSelfingDrawWeight N * noSelfingDrawWeight N * φ di dj := by
  have hsum := sum_noSelfingDrawWeight hN
  have hsep (f g : NoSelfingDraw N → ℝ) :
      (∑ ω : Fin N → NoSelfingDraw N, noSelfingGenWeight N ω * (f (ω i) * g (ω j))) =
        (∑ di, noSelfingDrawWeight N * f di) * (∑ dj, noSelfingDrawWeight N * g dj) := by
    let term (k : Fin N) (d : NoSelfingDraw N) : ℝ :=
      noSelfingDrawWeight N * (if k = i then f d else 1) * (if k = j then g d else 1)
    have he (ω : Fin N → NoSelfingDraw N) :
        noSelfingGenWeight N ω * (f (ω i) * g (ω j)) = ∏ k, term k (ω k) := by
      unfold noSelfingGenWeight term
      simp only [Finset.prod_mul_distrib, Finset.prod_ite_eq', mem_univ, ite_true]
      ring
    rw [sum_congr rfl fun ω _ => he ω, ← Fintype.prod_sum term, Finset.prod_eq_mul i j hij]
    · simp [term, hij, hij.symm]
    · intro k _ hk
      simp [term, hk.1, hk.2, hsum]
    · simp
    · simp
  have hdecomp (di dj : NoSelfingDraw N) :
      φ di dj = ∑ a : NoSelfingDraw N, ∑ b : NoSelfingDraw N,
        φ a b * ((if di = a then 1 else 0) * (if dj = b then 1 else 0)) := by
    simp [mul_ite]
  calc
    _ = ∑ ω, ∑ a : NoSelfingDraw N, ∑ b : NoSelfingDraw N,
        φ a b * (noSelfingGenWeight N ω *
          ((if ω i = a then 1 else 0) * (if ω j = b then 1 else 0))) := by
      refine sum_congr rfl fun ω _ => ?_
      rw [hdecomp (ω i) (ω j), mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun b _ => by ring
    _ = ∑ a : NoSelfingDraw N, ∑ b : NoSelfingDraw N,
        φ a b * (∑ ω, noSelfingGenWeight N ω *
          ((if ω i = a then 1 else 0) * (if ω j = b then 1 else 0))) := by
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun b _ => by rw [mul_sum]
    _ = _ := by
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      rw [hsep (fun d => if d = a then 1 else 0) (fun d => if d = b then 1 else 0)]
      simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
      ring

private theorem noSelfingParent_marginal {N : ℕ} (hN : 2 ≤ N) (h : Fin 2)
    (q : DiploidCopy N) :
    (∑ d : NoSelfingDraw N, if noSelfingParent d h = q then noSelfingDrawWeight N else 0) =
      1 / (2 * (N : ℝ)) := by
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  have hNm0 : ((N - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show N - 1 ≠ 0 by omega)
  rcases q with ⟨p, bp⟩
  have hcard_ne (u : Fin N) : (univ.filter fun v : Fin N => u ≠ v).card = N - 1 := by
    have h1 : (univ.filter fun v : Fin N => u ≠ v) = univ.erase u := by
      ext v; simp [ne_comm]
    rw [h1, Finset.card_erase_of_mem (mem_univ u), card_univ, Fintype.card_fin]
  have hsum_sub (P : Fin N × Fin N → Prop) [DecidablePred P] :
      (∑ pair : DistinctParents N, if P pair.1 then (1 : ℝ) else 0) =
      ∑ u : Fin N, ∑ v : Fin N, if u ≠ v ∧ P (u, v) then (1 : ℝ) else 0 := by
    rw [← Finset.sum_subtype (univ.filter fun uv : Fin N × Fin N => uv.1 ≠ uv.2)
      (by intro uv; simp) (fun uv => if P uv then (1 : ℝ) else 0),
      Finset.sum_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    by_cases h1 : u ≠ v <;> by_cases h2 : P (u, v) <;> simp [h1, h2]
  have hcount : (∑ d : NoSelfingDraw N, if noSelfingParent d h = (p, bp) then (1 : ℝ) else 0) =
      2 * ((N - 1 : ℕ) : ℝ) := by
    have hcases : h = 0 ∨ h = 1 := by fin_cases h <;> simp
    rcases hcases with rfl | rfl
    · simp only [Fintype.sum_prod_type, noSelfingParent, ite_true, Prod.mk.injEq]
      have h1 : (∑ pair : DistinctParents N, ∑ b1 : Fin 2, ∑ _b2 : Fin 2,
          if pair.1.1 = p ∧ b1 = bp then (1 : ℝ) else 0) =
        2 * ∑ pair : DistinctParents N, if pair.1.1 = p then (1 : ℝ) else 0 := by
        rw [mul_sum]
        refine sum_congr rfl fun pair _ => ?_
        by_cases hp : pair.1.1 = p
        · simp [hp, nsmul_eq_mul]
        · simp [hp]
      rw [h1, hsum_sub (fun uv => uv.1 = p)]
      have h2 : (∑ u : Fin N, ∑ v : Fin N, if u ≠ v ∧ u = p then (1 : ℝ) else 0) =
          ((N - 1 : ℕ) : ℝ) := by
        have hrew (u v : Fin N) :
            (if u ≠ v ∧ u = p then (1 : ℝ) else 0) =
              if u = p then (if p ≠ v then (1 : ℝ) else 0) else 0 := by
          by_cases hu : u = p <;> simp [hu]
        simp_rw [hrew, sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, ite_true]
        rw [Finset.sum_boole, hcard_ne p]
      rw [h2]
    · simp only [Fintype.sum_prod_type, noSelfingParent,
        ite_eq_right (by decide : (1 : Fin 2) ≠ 0), Prod.mk.injEq]
      have h1 : (∑ pair : DistinctParents N, ∑ _b1 : Fin 2, ∑ b2 : Fin 2,
          if pair.1.2 = p ∧ b2 = bp then (1 : ℝ) else 0) =
        2 * ∑ pair : DistinctParents N, if pair.1.2 = p then (1 : ℝ) else 0 := by
        rw [mul_sum]
        refine sum_congr rfl fun pair _ => ?_
        by_cases hp : pair.1.2 = p
        · simp [hp, nsmul_eq_mul]
        · simp [hp]
      rw [h1, hsum_sub (fun uv => uv.2 = p)]
      have h2 : (∑ u : Fin N, ∑ v : Fin N, if u ≠ v ∧ v = p then (1 : ℝ) else 0) =
          ((N - 1 : ℕ) : ℝ) := by
        rw [sum_comm]
        have hrew (v u : Fin N) :
            (if u ≠ v ∧ v = p then (1 : ℝ) else 0) =
              if v = p then (if p ≠ u then (1 : ℝ) else 0) else 0 := by
          by_cases hv : v = p
          · subst hv; simp [ne_comm]
          · simp [hv]
        simp_rw [hrew, sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, ite_true]
        rw [Finset.sum_boole, hcard_ne p]
      rw [h2]
  have hpull : (∑ d : NoSelfingDraw N,
      if noSelfingParent d h = (p, bp) then noSelfingDrawWeight N else 0) =
      noSelfingDrawWeight N *
        (∑ d : NoSelfingDraw N, if noSelfingParent d h = (p, bp) then (1 : ℝ) else 0) := by
    rw [mul_sum]
    exact sum_congr rfl fun d _ => by split_ifs <;> simp
  rw [hpull, hcount, noSelfingDrawWeight]
  field_simp [hN0, hNm0]
  ring

/-- Reading (ii) one-step within-individual IBD under no selfing: `E[f'] = F_between(g)`. -/
theorem noSelfing_within_step {N : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    (hN : 2 ≤ N) (g : DiploidCopy N → A) :
    (noSelfingChain hN).expect (withinIndIbd N) g = betweenIndIbd N g := by
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  rw [noSelfingChain_expect]
  unfold withinIndIbd
  have hpull (ω : Fin N → NoSelfingDraw N) :
      noSelfingGenWeight N ω *
        ((∑ j : Fin N, if noSelfingInherit ω g (j, 0) = noSelfingInherit ω g (j, 1)
            then (1 : ℝ) else 0) / (N : ℝ)) =
      (∑ j : Fin N, noSelfingGenWeight N ω *
        (if noSelfingInherit ω g (j, 0) = noSelfingInherit ω g (j, 1) then (1 : ℝ) else 0)) /
        (N : ℝ) := by
    rw [← mul_div_assoc, mul_sum]
  simp_rw [hpull, ← sum_div]
  rw [sum_comm]
  have hj (j : Fin N) :
      (∑ ω : Fin N → NoSelfingDraw N, noSelfingGenWeight N ω *
        (if noSelfingInherit ω g (j, 0) = noSelfingInherit ω g (j, 1) then (1 : ℝ) else 0)) =
        betweenIndIbd N g := by
    have h1 := noSelfingGenWeight_one hN j
      (fun d => if g (d.1.1.1, d.2.1) = g (d.1.1.2, d.2.2) then (1 : ℝ) else 0)
    change (∑ ω : Fin N → NoSelfingDraw N, noSelfingGenWeight N ω *
      (if g ((ω j).1.1.1, (ω j).2.1) = g ((ω j).1.1.2, (ω j).2.2) then (1 : ℝ) else 0)) = _
    rw [h1, ← mul_sum]
    simp only [Fintype.sum_prod_type]
    have hsub :
        (∑ pair : DistinctParents N, ∑ a : Fin 2, ∑ b : Fin 2,
          if g (pair.1.1, a) = g (pair.1.2, b) then (1 : ℝ) else 0) =
        ∑ u : Fin N, ∑ v : Fin N, if u ≠ v then
          ∑ a : Fin 2, ∑ b : Fin 2, if g (u, a) = g (v, b) then (1 : ℝ) else 0 else 0 := by
      rw [← Finset.sum_subtype (univ.filter fun uv : Fin N × Fin N => uv.1 ≠ uv.2)
        (by intro uv; simp)
        (fun uv => ∑ a : Fin 2, ∑ b : Fin 2, if g (uv.1, a) = g (uv.2, b) then (1 : ℝ) else 0),
        Finset.sum_filter, Fintype.sum_prod_type]
    rw [hsub, noSelfingDrawWeight, betweenIndIbd]
    ring
  simp_rw [hj, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ hN0

/-- Reading (ii) one-step between-individual IBD under no selfing:
`E[F_between'] = 1 / (2 * N) + (1 / N - 1 / (2 * N)) * f + (1 - 1 / N) * F_between`. -/
theorem noSelfing_between_step {N : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    (hN : 2 ≤ N) (g : DiploidCopy N → A) :
    (noSelfingChain hN).expect (betweenIndIbd N) g =
      1 / (2 * (N : ℝ)) + (1 / (N : ℝ) - 1 / (2 * (N : ℝ))) * withinIndIbd N g +
        (1 - 1 / (N : ℝ)) * betweenIndIbd N g := by
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  have hNm : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hNm0 : ((N - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show N - 1 ≠ 0 by omega)
  let rhs : ℝ := 1 / (2 * (N : ℝ)) + (1 / (N : ℝ) - 1 / (2 * (N : ℝ))) * withinIndIbd N g +
    (1 - 1 / (N : ℝ)) * betweenIndIbd N g
  have hpair_val :
      (∑ x : DiploidCopy N, ∑ y : DiploidCopy N,
        (1 / (2 * (N : ℝ))) * (1 / (2 * (N : ℝ))) * (if g x = g y then (1 : ℝ) else 0)) = rhs := by
    have hsum_all :
        (∑ x : DiploidCopy N, ∑ y : DiploidCopy N, if g x = g y then (1 : ℝ) else 0) =
        2 * (N : ℝ) + 2 * (N : ℝ) * withinIndIbd N g +
          4 * (N : ℝ) * ((N - 1 : ℕ) : ℝ) * betweenIndIbd N g := by
      have hdiag :
          (∑ x : DiploidCopy N, ∑ y : DiploidCopy N,
            if g x = g y then (1 : ℝ) else 0) =
          (∑ x : DiploidCopy N, (1 : ℝ)) +
            ∑ x : DiploidCopy N, ∑ y : DiploidCopy N,
              if x ≠ y ∧ g x = g y then (1 : ℝ) else 0 := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun x _ => ?_
        rw [← Finset.add_sum_erase _ _ (mem_univ x), ite_eq_left rfl]
        congr 1
        rw [← Finset.add_sum_erase _ _ (mem_univ x), ite_eq_right (fun h => h.1 rfl), zero_add]
        refine sum_congr rfl fun y hy => ?_
        have hxy : x ≠ y := Ne.symm (mem_erase.mp hy).1
        simp [hxy]
      rw [hdiag]
      have hcard : (∑ _x : DiploidCopy N, (1 : ℝ)) = 2 * (N : ℝ) := by
        simp [Fintype.card_prod, Fintype.card_fin, mul_comm]
      have hoff : (∑ x : DiploidCopy N, ∑ y : DiploidCopy N,
          if x ≠ y ∧ g x = g y then (1 : ℝ) else 0) =
          (2 * (N : ℝ)) * (2 * (N : ℝ) - 1) * allDistinctIbd N g := by
        unfold allDistinctIbd
        have h2Nm0 : 2 * (N : ℝ) - 1 ≠ 0 := by
          have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          linarith
        field_simp [hN0, h2Nm0]
      rw [hcard, hoff, allDistinctIbd_eq hN g]
      have h2Nm0 : 2 * (N : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        linarith
      rw [hNm]
      field_simp [hN0, h2Nm0]
      ring
    have hpull :
        (∑ x : DiploidCopy N, ∑ y : DiploidCopy N,
          (1 / (2 * (N : ℝ))) * (1 / (2 * (N : ℝ))) * (if g x = g y then (1 : ℝ) else 0)) =
        (1 / (2 * (N : ℝ))) * (1 / (2 * (N : ℝ))) *
          (∑ x : DiploidCopy N, ∑ y : DiploidCopy N, if g x = g y then (1 : ℝ) else 0) := by
      rw [mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum]
    rw [hpull, hsum_all, hNm]
    dsimp [rhs]
    field_simp [hN0]
    ring
  have hsingle {i j : Fin N} (hij : i ≠ j) (a b : Fin 2) :
      (∑ ω : Fin N → NoSelfingDraw N, noSelfingGenWeight N ω *
        (if noSelfingInherit ω g (i, a) = noSelfingInherit ω g (j, b) then (1 : ℝ) else 0)) =
        rhs := by
    change (∑ ω : Fin N → NoSelfingDraw N, noSelfingGenWeight N ω *
      (if g (noSelfingParent (ω i) a) = g (noSelfingParent (ω j) b) then (1 : ℝ) else 0)) = rhs
    rw [noSelfingGenWeight_two hN hij
      (fun di dj => if g (noSelfingParent di a) = g (noSelfingParent dj b) then (1 : ℝ) else 0)]
    have hpush (h : Fin 2) (f : DiploidCopy N → ℝ) :
        (∑ d : NoSelfingDraw N, noSelfingDrawWeight N * f (noSelfingParent d h)) =
        ∑ x : DiploidCopy N, (1 / (2 * (N : ℝ))) * f x := by
      have hsplit (d : NoSelfingDraw N) :
          noSelfingDrawWeight N * f (noSelfingParent d h) =
          ∑ x : DiploidCopy N,
            (if noSelfingParent d h = x then noSelfingDrawWeight N else 0) * f x := by
        simp
      simp_rw [hsplit]
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_mul, noSelfingParent_marginal hN h x]
    calc
      _ = ∑ di : NoSelfingDraw N, noSelfingDrawWeight N *
          (∑ dj : NoSelfingDraw N, noSelfingDrawWeight N *
            (if g (noSelfingParent di a) = g (noSelfingParent dj b) then (1 : ℝ) else 0)) := by
        refine sum_congr rfl fun di _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun dj _ => by ring
      _ = ∑ di : NoSelfingDraw N, noSelfingDrawWeight N *
          (∑ y : DiploidCopy N, (1 / (2 * (N : ℝ))) *
            (if g (noSelfingParent di a) = g y then (1 : ℝ) else 0)) := by
        refine sum_congr rfl fun di _ => ?_
        rw [hpush b (fun y => if g (noSelfingParent di a) = g y then (1 : ℝ) else 0)]
      _ = ∑ x : DiploidCopy N, (1 / (2 * (N : ℝ))) *
          (∑ y : DiploidCopy N, (1 / (2 * (N : ℝ))) *
            (if g x = g y then (1 : ℝ) else 0)) := by
        rw [hpush a (fun x => ∑ y : DiploidCopy N, (1 / (2 * (N : ℝ))) *
          (if g x = g y then (1 : ℝ) else 0))]
      _ = _ := by
        rw [← hpair_val]
        refine sum_congr rfl fun x _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun y _ => by ring
  rw [noSelfingChain_expect]
  change (∑ ω : Fin N → NoSelfingDraw N, noSelfingGenWeight N ω *
    betweenIndIbd N (noSelfingInherit ω g)) = rhs
  unfold betweenIndIbd
  have hdiv (ω : Fin N → NoSelfingDraw N) :
      noSelfingGenWeight N ω *
        ((∑ i : Fin N, ∑ j : Fin N, if i ≠ j then
          ∑ a : Fin 2, ∑ b : Fin 2,
            if noSelfingInherit ω g (i, a) = noSelfingInherit ω g (j, b) then (1 : ℝ) else 0
          else 0) / (4 * (N : ℝ) * (N - 1 : ℕ))) =
      (∑ i : Fin N, ∑ j : Fin N, if i ≠ j then
        ∑ a : Fin 2, ∑ b : Fin 2, noSelfingGenWeight N ω *
          (if noSelfingInherit ω g (i, a) = noSelfingInherit ω g (j, b) then (1 : ℝ) else 0)
        else 0) / (4 * (N : ℝ) * (N - 1 : ℕ)) := by
    rw [← mul_div_assoc, mul_sum]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · simp [hij]
    · rw [ite_eq_left hij, ite_eq_left hij, mul_sum]
      exact sum_congr rfl fun _ _ => mul_sum ..
  simp_rw [hdiv, ← sum_div]
  rw [sum_comm]
  have hswap1 :
      (∑ i : Fin N, ∑ ω : Fin N → NoSelfingDraw N, ∑ j : Fin N,
        if i ≠ j then ∑ a : Fin 2, ∑ b : Fin 2, noSelfingGenWeight N ω *
          (if noSelfingInherit ω g (i, a) = noSelfingInherit ω g (j, b) then (1 : ℝ) else 0)
        else 0) =
      ∑ i : Fin N, ∑ j : Fin N, if i ≠ j then 4 * rhs else 0 := by
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · simp [hij]
    · rw [ite_eq_left hij]
      simp_rw [ite_eq_left hij]
      rw [sum_comm]
      have ha : (∑ a : Fin 2, ∑ ω : Fin N → NoSelfingDraw N, ∑ b : Fin 2,
          noSelfingGenWeight N ω *
            (if noSelfingInherit ω g (i, a) = noSelfingInherit ω g (j, b) then (1 : ℝ) else 0)) =
          ∑ a : Fin 2, ∑ b : Fin 2, rhs := by
        refine sum_congr rfl fun a _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun b _ => hsingle hij a b
      rw [ha]
      simp
      ring
  rw [hswap1]
  have hcount_ne : (∑ i : Fin N, ∑ j : Fin N, if i ≠ j then 4 * rhs else 0) =
      4 * (N : ℝ) * ((N - 1 : ℕ) : ℝ) * rhs := by
    have hi (i : Fin N) : (∑ j : Fin N, if i ≠ j then 4 * rhs else 0) =
        ((N - 1 : ℕ) : ℝ) * (4 * rhs) := by
      have h1 : (∑ j : Fin N, if i ≠ j then 4 * rhs else 0) =
          ∑ j ∈ univ.erase i, (4 * rhs) := by
        rw [← Finset.add_sum_erase _ _ (mem_univ i)]
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
        exact sum_congr rfl fun j hj => ite_eq_left (Ne.symm (mem_erase.mp hj).1)
      rw [h1, sum_const, Finset.card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    simp_rw [hi, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hcount_ne]
  exact mul_div_cancel_left₀ rhs (mul_ne_zero (mul_ne_zero (by norm_num) hN0) hNm0)

/-- Reading (ii) multi-generation coupled two-class recursion under no selfing. -/
theorem noSelfing_generations {N : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    (hN : 2 ≤ N) (g : DiploidCopy N → A) (t : ℕ) :
    let C := noSelfingChain (A := A) hN
    C.expectN (t + 1) (withinIndIbd N) g = C.expectN t (betweenIndIbd N) g ∧
    C.expectN (t + 1) (betweenIndIbd N) g =
      1 / (2 * (N : ℝ)) +
        (1 / (N : ℝ) - 1 / (2 * (N : ℝ))) * C.expectN t (withinIndIbd N) g +
        (1 - 1 / (N : ℝ)) * C.expectN t (betweenIndIbd N) g := by
  let C := noSelfingChain (A := A) hN
  have hw : C.expect (withinIndIbd N) = betweenIndIbd N :=
    funext (noSelfing_within_step hN)
  have hb : C.expect (betweenIndIbd N) =
      fun h => 1 / (2 * (N : ℝ)) + (1 / (N : ℝ) - 1 / (2 * (N : ℝ))) * withinIndIbd N h +
        (1 - 1 / (N : ℝ)) * betweenIndIbd N h :=
    funext (noSelfing_between_step hN)
  refine ⟨?_, ?_⟩
  · change C.expectN (t + 1) (withinIndIbd N) g = C.expectN t (betweenIndIbd N) g
    rw [FinChain.expectN_succ', hw]
  · change C.expectN (t + 1) (betweenIndIbd N) g = _
    rw [FinChain.expectN_succ', hb, FinChain.expectN_apply]
    simp_rw [mul_add, sum_add_distrib, ← sum_mul, C.stepN_row_sum, one_mul]
    have h1 : (∑ h, C.stepN t g h * ((1 / (N : ℝ) - 1 / (2 * (N : ℝ))) * withinIndIbd N h)) =
        (1 / (N : ℝ) - 1 / (2 * (N : ℝ))) * C.expectN t (withinIndIbd N) g := by
      rw [FinChain.expectN_apply, mul_sum]
      exact sum_congr rfl fun h _ => by ring
    have h2 : (∑ h, C.stepN t g h * ((1 - 1 / (N : ℝ)) * betweenIndIbd N h)) =
        (1 - 1 / (N : ℝ)) * C.expectN t (betweenIndIbd N) g := by
      rw [FinChain.expectN_apply, mul_sum]
      exact sum_congr rfl fun h _ => by ring
    rw [h1, h2]

/-- Reading (ii) witness at `N = 2` that the panmictic scalar IBD recursion fails under no selfing:
for homozygous distinct individuals `g (i, _) = i`, `allDistinctIbd 2 g = 1 / 3` and
`E[allDistinctIbd'] = 1 / 3`, whereas `1 / 4 + (3 / 4) * (1 / 3) = 1 / 2`. -/
theorem noSelfing_scalar_recursion_fails :
    let g : DiploidCopy 2 → Fin 2 := fun ih => ih.1
    allDistinctIbd 2 g = 1 / 3 ∧
      (noSelfingChain (N := 2) (by decide)).expect (allDistinctIbd 2) g = 1 / 3 ∧
      1 / (2 * (2 : ℝ)) + (1 - 1 / (2 * (2 : ℝ))) * allDistinctIbd 2 g = 1 / 2 := by
  dsimp only
  let g : DiploidCopy 2 → Fin 2 := fun ih => ih.1
  have hfw : withinIndIbd 2 g = 1 := by
    unfold withinIndIbd g
    simp
  have hfb : betweenIndIbd 2 g = 0 := by
    unfold betweenIndIbd g
    simp [Fin.sum_univ_two]
  have hall : allDistinctIbd 2 g = 1 / 3 := by
    rw [allDistinctIbd_eq (N := 2) (by decide) g, hfw, hfb]
    norm_num
  have hexp : (noSelfingChain (N := 2) (by decide)).expect (allDistinctIbd 2) g = 1 / 3 := by
    have hfun : allDistinctIbd (A := Fin 2) 2 =
        fun h => (withinIndIbd 2 h + (2 * (2 : ℝ) - 2) * betweenIndIbd 2 h) / (2 * (2 : ℝ) - 1) :=
      funext (allDistinctIbd_eq (N := 2) (by decide))
    rw [hfun, FinChain.expect_apply]
    have hlin : (∑ h, (noSelfingChain (N := 2) (by decide)).P g h *
        ((withinIndIbd 2 h + (2 * (2 : ℝ) - 2) * betweenIndIbd 2 h) / (2 * (2 : ℝ) - 1))) =
        ((noSelfingChain (N := 2) (by decide)).expect (withinIndIbd 2) g +
          (2 * (2 : ℝ) - 2) * (noSelfingChain (N := 2) (by decide)).expect (betweenIndIbd 2) g) /
          (2 * (2 : ℝ) - 1) := by
      rw [FinChain.expect_apply, FinChain.expect_apply, mul_sum, ← sum_add_distrib, sum_div]
      refine sum_congr rfl fun h _ => ?_
      ring
    rw [hlin, noSelfing_within_step (by decide), noSelfing_between_step (by decide), hfw, hfb]
    norm_num
  refine ⟨hall, hexp, ?_⟩
  rw [hall]
  norm_num

end NoSelfingMating

end Rhone.Coalescent.DiploidStructuredIbd
