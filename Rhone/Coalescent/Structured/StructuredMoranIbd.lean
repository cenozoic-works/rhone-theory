/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.Duality
public import Rhone.MarkovChain.Trajectory
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Tactic.FieldSimp

/-! # Finite labelled island Moran identity by descent

One step is one death and its replacement. The dying copy is uniform over all occupied
positions. Its parent is uniform within its deme with probability `1 - m`, and is
uniform within a uniformly selected other deme with probability `m`. Self-parent
events are included. A migrant can land directly on a tracked ancestral copy.

This neutral event law is a finite specialization of the parent-assignment argument cited in
Durrett (2008), §5.2, proof of Theorem 5.4, and §1.2, proof of Theorem 1.3.
-/

@[expose] public section

namespace Rhone.Coalescent.StructuredMoranIbd

open Finset MeasureTheory Rhone.MarkovChain

/-- A parent chosen from a row indexed by the uniformly sampled dying copy. -/
structure ParentLaw (ι : Type*) [Fintype ι] where
  census_pos : 0 < Fintype.card ι
  parentWeight : ι → ι → ℝ
  nonneg : ∀ d p, 0 ≤ parentWeight d p
  sum_parentWeight : ∀ d, ∑ p, parentWeight d p = 1

/-- Occupied positions, with arbitrary positive census in each deme. -/
abbrev Copy {D : Type*} (sizes : D → ℕ) := (a : D) × Fin (sizes a)

section Island

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- The destination deme of the parent, conditional on the deme of the death. -/
noncomputable def destinationWeight (m : ℝ) (a b : D) : ℝ :=
  if b = a then 1 - m else m / ((Fintype.card D : ℝ) - 1)

omit [DecidableEq D] in
private theorem one_lt_demeCard (hD : 2 ≤ Fintype.card D) :
    (1 : ℝ) < (Fintype.card D : ℝ) := by
  have h : (2 : ℝ) ≤ (Fintype.card D : ℝ) := by exact_mod_cast hD
  linarith

theorem sum_destinationWeight (hD : 2 ≤ Fintype.card D) (m : ℝ) (a : D) :
    ∑ b, destinationWeight m a b = 1 := by
  have hcard : ((univ.erase a).card : ℝ) = (Fintype.card D : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Nat.cast_sub (by omega : 1 ≤ Fintype.card D), Nat.cast_one]
  have hrest : (∑ b ∈ univ.erase a, destinationWeight m a b) =
      ((Fintype.card D : ℝ) - 1) * (m / ((Fintype.card D : ℝ) - 1)) := by
    calc
      _ = ∑ _b ∈ univ.erase a, m / ((Fintype.card D : ℝ) - 1) := by
        apply Finset.sum_congr rfl
        intro b hb
        simp [destinationWeight, Finset.ne_of_mem_erase hb]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
  have hdiag : destinationWeight m a a = 1 - m := by simp [destinationWeight]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a), hrest, hdiag]
  field_simp [ne_of_gt (sub_pos.mpr (one_lt_demeCard hD))]
  ring

/-- The destination choice followed by a uniform draw from the chosen deme. -/
noncomputable def islandParentWeight (sizes : D → ℕ) (m : ℝ)
    (death parent : Copy sizes) : ℝ :=
  destinationWeight m death.1 parent.1 / (sizes parent.1 : ℝ)

omit [DecidableEq D] in
theorem two_le_islandCensus (sizes : D → ℕ) (hsize : ∀ a, 0 < sizes a)
    (hD : 2 ≤ Fintype.card D) : 2 ≤ Fintype.card (Copy sizes) := by
  let first : D → Copy sizes := fun a => ⟨a, ⟨0, hsize a⟩⟩
  exact hD.trans (Fintype.card_le_of_injective first fun _ _ h => congrArg Sigma.fst h)

/-- The normalized finite parent law of the island Moran event. -/
noncomputable def islandParentLaw (sizes : D → ℕ) (hsize : ∀ a, 0 < sizes a)
    (hD : 2 ≤ Fintype.card D) (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    ParentLaw (Copy sizes) where
  census_pos := by
    have hc := two_le_islandCensus sizes hsize hD
    omega
  parentWeight := islandParentWeight sizes m
  nonneg := by
    intro d p
    change 0 ≤ destinationWeight m d.1 p.1 / (sizes p.1 : ℝ)
    apply div_nonneg _ (Nat.cast_nonneg _)
    unfold destinationWeight
    split
    · exact sub_nonneg.mpr hm1
    · exact div_nonneg hm0 (sub_pos.mpr (one_lt_demeCard hD)).le
  sum_parentWeight := by
    intro d
    unfold islandParentWeight
    rw [Fintype.sum_sigma]
    calc
      _ = ∑ b : D, destinationWeight m d.1 b := by
        apply Finset.sum_congr rfl
        intro b _
        have hb : (sizes b : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (hsize b))
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hb]
      _ = 1 := sum_destinationWeight hD m d.1

end Island

section Events

variable {ι : Type*} [Fintype ι]

/-- Joint mass of the uniform death and its conditional parent. -/
noncomputable def eventWeight (law : ParentLaw ι) (death parent : ι) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * law.parentWeight death parent

theorem eventWeight_nonneg (law : ParentLaw ι) (death parent : ι) :
    0 ≤ eventWeight law death parent :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (law.nonneg death parent)

theorem sum_eventWeight (law : ParentLaw ι) :
    ∑ death, ∑ parent, eventWeight law death parent = 1 := by
  have hN : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt law.census_pos)
  calc
    _ = ∑ _death : ι, (Fintype.card ι : ℝ)⁻¹ := by
      apply Finset.sum_congr rfl
      intro d _
      simp only [eventWeight, ← Finset.mul_sum, law.sum_parentWeight, mul_one]
    _ = 1 := by simp [nsmul_eq_mul, hN]

end Events

section Pedigree

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The child's parent position in a realized (death, parent) event. -/
def parentOf (e : ι × ι) (x : ι) : ι :=
  if x = e.1 then e.2 else x

/-- The labelled offspring roster copies the parent at the dying position. -/
def inherit {A : Type*} (e : ι × ι) (labels : ι → A) : ι → A :=
  fun x => labels (parentOf e x)

/-- Trace both sampled positions through the same realized event. -/
def tracePair (e z : ι × ι) : ι × ι :=
  (parentOf e z.1, parentOf e z.2)

/-- The transition obtained by applying one event to the current state. -/
noncomputable def eventChain {S : Type*} [Fintype S] [DecidableEq S]
    (law : ParentLaw ι) (jump : ι × ι → S → S) : FinChain S where
  P x y := ∑ e : ι × ι, if jump e x = y then eventWeight law e.1 e.2 else 0
  nonneg _ _ := Finset.sum_nonneg fun e _ => by
    split_ifs
    · exact eventWeight_nonneg law e.1 e.2
    · exact le_rfl
  row_sum x := by
    rw [Finset.sum_comm]
    simpa [Fintype.sum_prod_type] using sum_eventWeight law

omit [DecidableEq ι] in
private theorem eventChain_expect {S : Type*} [Fintype S] [DecidableEq S]
    (law : ParentLaw ι) (jump : ι × ι → S → S) (f : S → ℝ) (x : S) :
    (eventChain law jump).expect f x =
      ∑ e : ι × ι, eventWeight law e.1 e.2 * f (jump e x) := by
  rw [FinChain.expect_apply]
  simp only [eventChain, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

/-- Forward chain on actual labelled rosters. The labels can index the founder copies. -/
noncomputable def forwardChain {A : Type*} [Fintype A] [DecidableEq A]
    (law : ParentLaw ι) : FinChain (ι → A) :=
  eventChain law inherit

/-- Backward chain on ordered ancestral positions, including the coalesced diagonal. -/
noncomputable def ancestralChain (law : ParentLaw ι) : FinChain (ι × ι) :=
  eventChain law tracePair

/-- An arbitrary founder identity relation, evaluated on the inherited labels. -/
noncomputable def founderPair {A : Type*} (R : A → A → Prop) (labels : ι → A)
    (z : ι × ι) : ℝ := by
  classical
  exact if R (labels z.1) (labels z.2) then 1 else 0

omit [Fintype ι] in
/-- The same literal event advances founder labels and traces both ancestors. -/
theorem founderPair_inherit {A : Type*} (R : A → A → Prop) (labels : ι → A)
    (e z : ι × ι) :
    founderPair R (inherit e labels) z = founderPair R labels (tracePair e z) :=
  rfl

/-- Forward label evolution and backward pair ancestry have identical IBD expectations
at each event count for any relation on the founder labels. -/
theorem founderPair_duality {A : Type*} [Fintype A] [DecidableEq A]
    (law : ParentLaw ι) (R : A → A → Prop) :
    (forwardChain (A := A) law).MomentDuality
      (ancestralChain law) (fun labels z => founderPair R labels z) := by
  let H : Matrix (ι → A) (ι × ι) ℝ := fun labels z => founderPair R labels z
  change (forwardChain (A := A) law).MomentDuality (ancestralChain law) H
  apply FinChain.MomentDuality.of_step
  ext labels z
  have hforward := FinChain.expectN_col (forwardChain (A := A) law) H 1 labels z
  have hbackward := FinChain.expectN_row (ancestralChain law) H 1 labels z
  rw [FinChain.expectN_one, FinChain.stepN_one] at hforward hbackward
  calc
    _ = (forwardChain law).expect (fun g => H g z) labels := hforward.symm
    _ = (ancestralChain law).expect (fun w => H labels w) z := by
      simp only [forwardChain, ancestralChain, eventChain_expect, H, founderPair_inherit]
    _ = _ := hbackward

/-- Exact backward IBD after `t` events, started from a pair of present-day copies. -/
noncomputable def pairIbdAt {A : Type*} (law : ParentLaw ι) (R : A → A → Prop)
    (founder : ι → A) (t : ℕ) : ι × ι → ℝ :=
  (ancestralChain law).expectN t (founderPair R founder)

theorem expected_founderPair_eq {A : Type*} [Fintype A] [DecidableEq A]
    (law : ParentLaw ι) (R : A → A → Prop) (founder : ι → A) (t : ℕ) (z : ι × ι) :
    (forwardChain law).expectN t (fun labels => founderPair R labels z) founder =
      pairIbdAt law R founder t z :=
  (founderPair_duality law R).expectN_eq t founder z

/-- Track the founder positions as the roster labels. This treats an arbitrary
founder label type and relation without needing a finite label alphabet. -/
theorem expected_originPair_eq {A : Type*} (law : ParentLaw ι) (R : A → A → Prop)
    (founder : ι → A) (t : ℕ) (z : ι × ι) :
    (forwardChain (A := ι) law).expectN t
        (fun origin => founderPair (fun x y => R (founder x) (founder y)) origin z) id =
      pairIbdAt law R founder t z := by
  rw [expected_founderPair_eq]
  rfl

/-- The exact pair recursion evaluates founder identity under the forward pedigree's
probability law, for any event count and any founder identity relation. -/
theorem integral_originPair_eq {A : Type*} [MeasurableSpace (ι → ι)]
    [DiscreteMeasurableSpace (ι → ι)] (law : ParentLaw ι) (R : A → A → Prop)
    (founder : ι → A) (t : ℕ) (z : ι × ι) :
    ∫ history, founderPair (fun x y => R (founder x) (founder y)) (history t) z
        ∂(forwardChain (A := ι) law).pathLaw id =
      pairIbdAt law R founder t z := by
  let observe : (ι → ι) → ℝ :=
    fun origin => founderPair (fun x y => R (founder x) (founder y)) origin z
  calc
    _ = (forwardChain (A := ι) law).expectN t observe id :=
      FinChain.integral_eval (forwardChain (A := ι) law) t observe id
    _ = _ := expected_originPair_eq law R founder t z

@[simp] theorem pairIbdAt_zero {A : Type*} (law : ParentLaw ι) (R : A → A → Prop)
    (founder : ι → A) :
    pairIbdAt law R founder 0 = founderPair R founder := by
  simp [pairIbdAt]

private theorem ancestral_expect_diagonal (law : ParentLaw ι) (f : ι × ι → ℝ) (c : ℝ)
    (hf : ∀ x, f (x, x) = c) (x : ι) :
    (ancestralChain law).expect f (x, x) = c := by
  rw [ancestralChain, eventChain_expect, Fintype.sum_prod_type]
  change (∑ d, ∑ p, eventWeight law d p * f (parentOf (d, p) x, parentOf (d, p) x)) = c
  simp only [hf, ← Finset.sum_mul, sum_eventWeight, one_mul]

/-- Once both ancestral positions coincide they remain coincident. -/
theorem pairIbdAt_diagonal {A : Type*} (law : ParentLaw ι) (R : A → A → Prop)
    (hR : ∀ a, R a a) (founder : ι → A) (t : ℕ) (x : ι) :
    pairIbdAt law R founder t (x, x) = 1 := by
  induction t generalizing x with
  | zero => simp [founderPair, hR (founder x)]
  | succ t ih =>
    unfold pairIbdAt
    rw [FinChain.expectN_succ]
    exact ancestral_expect_diagonal law (pairIbdAt law R founder t) 1 ih x

/-- Split one event into neither, first, or second sampled copy dying. The parent
draw in each death case includes the other sampled copy. -/
theorem ancestral_expect_distinct (law : ParentLaw ι) (f : ι × ι → ℝ)
    (x y : ι) (hxy : x ≠ y) :
    (ancestralChain law).expect f (x, y) =
      (((Fintype.card ι : ℝ) - 2) * f (x, y) +
        (∑ p, law.parentWeight x p * f (p, y)) +
        (∑ p, law.parentWeight y p * f (x, p))) / (Fintype.card ι : ℝ) := by
  rw [ancestralChain, eventChain_expect, Fintype.sum_prod_type, div_eq_mul_inv]
  change (∑ d, ∑ p, eventWeight law d p * f (tracePair (d, p) (x, y))) = _
  let base := f (x, y)
  let first := ∑ p, law.parentWeight x p * f (p, y)
  let second := ∑ p, law.parentWeight y p * f (x, p)
  have hs (d : ι) :
      (∑ p, law.parentWeight d p * f (tracePair (d, p) (x, y))) =
        base + (if d = x then first - base else 0) +
          (if d = y then second - base else 0) := by
    by_cases hx : d = x
    · subst d
      simp [tracePair, parentOf, hxy, Ne.symm hxy, first]
    · by_cases hy : d = y
      · subst d
        simp [tracePair, parentOf, hxy, Ne.symm hxy, second]
      · simp [tracePair, parentOf, hx, hy, Ne.symm hx, Ne.symm hy, base,
          ← Finset.sum_mul, law.sum_parentWeight]
  calc
    _ = (Fintype.card ι : ℝ)⁻¹ *
        (∑ d, ∑ p, law.parentWeight d p * f (tracePair (d, p) (x, y))) := by
      simp only [eventWeight, mul_assoc, ← Finset.mul_sum]
    _ = _ := by
      simp only [hs, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      dsimp [base, first, second]
      ring

/-- The many-event IBD recursion on distinct ordered positions, with the founder
identity as initial data. The diagonal value is one for reflexive identities. -/
theorem pairIbdAt_succ_distinct {A : Type*} (law : ParentLaw ι) (R : A → A → Prop)
    (founder : ι → A) (t : ℕ) (x y : ι) (hxy : x ≠ y) :
    pairIbdAt law R founder (t + 1) (x, y) =
      (((Fintype.card ι : ℝ) - 2) * pairIbdAt law R founder t (x, y) +
        (∑ p, law.parentWeight x p * pairIbdAt law R founder t (p, y)) +
        (∑ p, law.parentWeight y p * pairIbdAt law R founder t (x, p))) /
        (Fintype.card ι : ℝ) := by
  unfold pairIbdAt
  rw [FinChain.expectN_succ]
  exact ancestral_expect_distinct law _ x y hxy

/-- Indicator of coincidence of the two reference positions. -/
def coincidence (z : ι × ι) : ℝ :=
  if z.1 = z.2 then 1 else 0

/-- A direct merger happens precisely when the replacement chooses the surviving
tracked copy as parent. This includes mergers across demes. -/
theorem immediate_coalescence (law : ParentLaw ι) (x y : ι) (hxy : x ≠ y) :
    (ancestralChain law).expect coincidence (x, y) =
      (law.parentWeight x y + law.parentWeight y x) / (Fintype.card ι : ℝ) := by
  rw [ancestral_expect_distinct law _ x y hxy]
  simp only [coincidence, hxy, ite_false, mul_zero, zero_add, mul_ite, mul_one,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Mass of an ordered pair in the uniform distinct-position sample. -/
noncomputable def distinctPairWeight (z : ι × ι) : ℝ :=
  if z.1 = z.2 then 0 else
    ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1))⁻¹

theorem sum_distinctPairWeight (hN : 2 ≤ Fintype.card ι) :
    ∑ z : ι × ι, distinctPairWeight z = 1 := by
  have hNreal : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hN
  have hpos : (0 : ℝ) < (Fintype.card ι : ℝ) := by linarith
  have hpos' : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by linarith
  let w := ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1))⁻¹
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ _x : ι, ((Fintype.card ι : ℝ) - 1) * w := by
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x)]
      have hx : (∑ y ∈ univ.erase x, distinctPairWeight (x, y)) =
          ∑ _y ∈ univ.erase x, w := by
        apply Finset.sum_congr rfl
        intro y hy
        simp [distinctPairWeight, w, Ne.symm (Finset.ne_of_mem_erase hy)]
      have hdiag : distinctPairWeight (x, x) = 0 := by simp [distinctPairWeight]
      rw [hx, hdiag, add_zero]
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Nat.cast_sub (by omega : 1 ≤ Fintype.card ι), Nat.cast_one]
    _ = 1 := by
      unfold w
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
        mul_inv_cancel₀ (mul_ne_zero (ne_of_gt hpos) (ne_of_gt hpos'))]

/-- Average the IBD observable over the uniform ordered distinct-position sample. -/
noncomputable def distinctPairMean (f : ι × ι → ℝ) : ℝ :=
  ∑ z : ι × ι, distinctPairWeight z * f z

/-- Global IBD is the distinct-position average of the exact many-event recurrence. -/
theorem expected_globalIbd_eq {A : Type*} [Fintype A] [DecidableEq A]
    (law : ParentLaw ι) (R : A → A → Prop) (founder : ι → A) (t : ℕ) :
    (forwardChain law).expectN t (fun labels => distinctPairMean (founderPair R labels)) founder =
      distinctPairMean (pairIbdAt law R founder t) := by
  unfold distinctPairMean
  rw [FinChain.expectN_apply]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  calc
    _ = distinctPairWeight z * ∑ labels, (forwardChain law).stepN t founder labels *
        founderPair R labels z := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro labels _
      ring
    _ = _ := by
      rw [← FinChain.expectN_apply, expected_founderPair_eq]

end Pedigree

section Island

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- Source: durrett2008, sec. 5.2, proof of Thm. 5.4, pp. 165–166; sec. 1.2,
proof of Thm. 1.3, p. 7 (finite island Moran specialization).
The path law starts with each position carrying its own founder ID. An arbitrary
map and relation on those IDs supply the initial identity, and newborn copies
inherit the recorded parent ID. -/
theorem islandMoran_integral_globalIbd {A : Type*} (sizes : D → ℕ)
    [MeasurableSpace (Copy sizes → Copy sizes)]
    [DiscreteMeasurableSpace (Copy sizes → Copy sizes)]
    (hsize : ∀ a, 0 < sizes a) (hD : 2 ≤ Fintype.card D)
    (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (R : A → A → Prop)
    (founder : Copy sizes → A) (t : ℕ) :
    ∫ history,
        distinctPairMean (founderPair (fun x y => R (founder x) (founder y)) (history t))
        ∂(forwardChain (A := Copy sizes) (islandParentLaw sizes hsize hD m hm0 hm1)).pathLaw id =
      distinctPairMean (pairIbdAt (islandParentLaw sizes hsize hD m hm0 hm1) R founder t) := by
  let law := islandParentLaw sizes hsize hD m hm0 hm1
  let observe : (Copy sizes → Copy sizes) → ℝ :=
    fun origin => distinctPairMean (founderPair (fun x y => R (founder x) (founder y)) origin)
  calc
    _ = (forwardChain (A := Copy sizes) law).expectN t observe id :=
      FinChain.integral_eval (forwardChain (A := Copy sizes) law) t observe id
    _ = _ := expected_globalIbd_eq law (fun x y => R (founder x) (founder y)) id t

/-- The immediate cross-deme merger probability in the island Moran event law. -/
theorem island_crossDeme_coalescence (sizes : D → ℕ) (hsize : ∀ a, 0 < sizes a)
    (hD : 2 ≤ Fintype.card D) (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (x y : Copy sizes) (hxy : x.1 ≠ y.1) :
    (ancestralChain (islandParentLaw sizes hsize hD m hm0 hm1)).expect coincidence (x, y) =
      ((m / ((Fintype.card D : ℝ) - 1)) / (sizes y.1 : ℝ) +
        (m / ((Fintype.card D : ℝ) - 1)) / (sizes x.1 : ℝ)) /
          (Fintype.card (Copy sizes) : ℝ) := by
  have hne : x ≠ y := fun h => hxy (congrArg Sigma.fst h)
  rw [immediate_coalescence _ _ _ hne]
  simp [islandParentLaw, islandParentWeight, destinationWeight, hxy, Ne.symm hxy]

end Island

end Rhone.Coalescent.StructuredMoranIbd
