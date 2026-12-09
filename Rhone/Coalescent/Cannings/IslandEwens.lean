/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Cannings.FiniteNotEwens
public import Rhone.MarkovChain.StationaryLaw

/-! # A labelled two-deme Cannings counterexample to universal Ewens sampling -/

@[expose] public section
noncomputable section

namespace Rhone.Coalescent.CanningsIslandEwens

open Finset Matrix Rhone.MarkovChain

abbrev Slot := Fin 3
abbrev Label := Fin 2 × Slot
abbrev Pair := Label × Label
abbrev State := Finpartition (univ : Finset Label)
abbrev LocalMark := Fin 18
abbrev SwapMark := Fin 12
abbrev Mutation := Label → Bool
abbrev Event := SwapMark × (LocalMark × LocalMark) × Mutation

/-- A uniformly chosen doubled parent, a uniformly chosen singleton child slot,
and a uniform choice of the singleton parent among the other two parents. -/
def localParent (r : LocalMark) (i : Slot) : Slot :=
  if (i : ℕ) = (r.val / 3) % 3 then
    ⟨(r.val % 3 + 1 + r.val / 9) % 3, Nat.mod_lt _ (by decide)⟩
  else ⟨r.val % 3, Nat.mod_lt _ (by decide)⟩

/-- Three marks leave the offspring in place. The other nine marks exchange a
different ordered selection of one child from each deme. -/
def preExchange (e : SwapMark) (i : Label) : Label :=
  if h : 3 ≤ e.val then
    let a : Label := (0, ⟨(e.val - 3) / 3, by have := e.isLt; omega⟩)
    let b : Label := (1, ⟨(e.val - 3) % 3, Nat.mod_lt _ (by decide)⟩)
    if i = a then b else if i = b then a else i
  else i

def localMap (l r : LocalMark) (i : Label) : Label :=
  (i.1, localParent (if i.1 = 0 then l else r) i.2)

def ancestry (e : SwapMark) (l r : LocalMark) (i : Label) : Label :=
  localMap l r (preExchange e i)

def inside (p : Pair) : Bool := decide (p.1.1 = p.2.1 ∧ p.1 ≠ p.2)

def apart (p : Pair) : Bool := decide (p.1.1 ≠ p.2.1)

def diagonal (p : Pair) : Bool := decide (p.1 = p.2)

def score (s : Pair → Bool) (f : Pair → ℝ) : ℝ :=
  ∑ p, if s p then f p else 0

def pullback {Ω : Type*} [Fintype Ω] (g : Ω → Pair → Pair) (f : Pair → ℝ) (p : Pair) : ℝ :=
  ∑ e, f (g e p)

def pairCount {Ω : Type*} [Fintype Ω] (g : Ω → Pair → Pair) (s : Pair → Bool) (q : Pair) : ℕ :=
  ∑ e, ∑ p, if s p = true ∧ g e p = q then 1 else 0

private theorem score_pullback {Ω : Type*} [Fintype Ω]
    (g : Ω → Pair → Pair) (s : Pair → Bool) (f : Pair → ℝ) :
    score s (pullback g f) = ∑ q, (pairCount g s q : ℝ) * f q := by
  classical
  unfold score pullback pairCount
  have hd (p : Pair) (e : Ω) :
      (if s p then f (g e p) else 0) =
        ∑ q : Pair, if s p = true ∧ g e p = q then f q else 0 := by
    cases h : s p <;> simp [eq_comm]
  calc
    _ = ∑ p : Pair, ∑ e : Ω, if s p then f (g e p) else 0 := by
      refine sum_congr rfl fun p _ => ?_
      cases h : s p <;> simp
    _ = ∑ p : Pair, ∑ e : Ω, ∑ q : Pair, if s p = true ∧ g e p = q then f q else 0 := by
      simp only [hd]
    _ = ∑ e : Ω, ∑ p : Pair, ∑ q : Pair, if s p = true ∧ g e p = q then f q else 0 :=
      sum_comm
    _ = ∑ e : Ω, ∑ q : Pair, ∑ p : Pair, if s p = true ∧ g e p = q then f q else 0 :=
      sum_congr rfl fun _ _ => sum_comm
    _ = ∑ q : Pair, ∑ e : Ω, ∑ p : Pair, if s p = true ∧ g e p = q then f q else 0 :=
      sum_comm
    _ = _ := by
      push_cast
      simp only [sum_mul, ite_mul, one_mul, zero_mul]

def exchangePair (e : SwapMark) (p : Pair) : Pair :=
  (preExchange e p.1, preExchange e p.2)

def sameMarkPair (r : LocalMark) (p : Pair) : Pair :=
  ((p.1.1, localParent r p.1.2), (p.2.1, localParent r p.2.2))

def independentParentSlots (i : Slot × Slot) (p : Pair) : Pair :=
  ((p.1.1, i.1), (p.2.1, i.2))

set_option maxHeartbeats 4000000 in
theorem exchange_within_counts : ∀ q : Pair,
    pairCount exchangePair inside q = (if inside q then 6 else 0) + (if apart q then 4 else 0) := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem exchange_split_counts : ∀ q : Pair,
    pairCount exchangePair apart q = (if inside q then 6 else 0) + (if apart q then 8 else 0) := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem reproduction_within_counts : ∀ q : Pair,
    pairCount sameMarkPair inside q =
      (if diagonal q then 12 else 0) + (if inside q then 12 else 0) := by
  decide +kernel

theorem independent_split_counts : ∀ q : Pair,
    pairCount independentParentSlots apart q = if apart q then 9 else 0 := by
  decide +kernel

theorem localParent_uniform : ∀ i a : Slot,
    (∑ r : LocalMark, if localParent r i = a then (1 : ℕ) else 0) = 6 := by
  decide +kernel

theorem each_child_migration_count : ∀ i : Label,
    (∑ e : SwapMark, if (preExchange e i).1 ≠ i.1 then (1 : ℕ) else 0) = 3 := by
  decide +kernel

/-- The local offspring profile has one parental count of each size. -/
theorem localParent_profile : ∀ r : LocalMark, ∀ k : Fin 3,
    (∑ i : Slot, if (∑ j : Slot, if localParent r j = i then (1 : ℕ) else 0) = k.val
      then (1 : ℕ) else 0) = 1 := by
  decide +kernel

/-- Each labelled choice of doubled and singleton parents has the same mass.
The three matching marks specify the three possible positions of the singleton child. -/
theorem localParent_profile_uniform : ∀ a b : Slot, a ≠ b →
    (∑ r : LocalMark,
      if (∑ i : Slot, if localParent r i = a then (1 : ℕ) else 0) = 2 ∧
        (∑ i : Slot, if localParent r i = b then (1 : ℕ) else 0) = 1 then 1 else 0) = 3 := by
  decide +kernel

def exchangeMean (f : Pair → ℝ) (p : Pair) : ℝ := pullback exchangePair f p / 12

def localMean (f : Pair → ℝ) (p : Pair) : ℝ :=
  (∑ lr : LocalMark × LocalMark, f (localMap lr.1 lr.2 p.1, localMap lr.1 lr.2 p.2)) / 324

private theorem score_div (s : Pair → Bool) (f : Pair → ℝ) (d : ℝ) :
    score s (fun p => f p / d) = score s f / d := by
  simp [score, sum_div, ite_div]

private theorem score_two_masks (r s : Pair → Bool) (a b : ℝ) (f : Pair → ℝ) :
    (∑ p : Pair, ((if r p then a else 0) + (if s p then b else 0)) * f p) =
      a * score r f + b * score s f := by
  simp only [score, add_mul, sum_add_distrib, mul_sum]
  congr 1 <;> apply sum_congr rfl <;> intro p _ <;> split <;> simp

theorem exchangeMean_inside (f : Pair → ℝ) :
    score inside (exchangeMean f) = (6 * score inside f + 4 * score apart f) / 12 := by
  change score inside (fun p => pullback exchangePair f p / 12) = _
  rw [score_div, score_pullback]
  simp only [exchange_within_counts, Nat.cast_add, Nat.cast_ite, Nat.cast_ofNat,
    Nat.cast_zero, score_two_masks]

theorem exchangeMean_apart (f : Pair → ℝ) :
    score apart (exchangeMean f) = (6 * score inside f + 8 * score apart f) / 12 := by
  change score apart (fun p => pullback exchangePair f p / 12) = _
  rw [score_div, score_pullback]
  simp only [exchange_split_counts, Nat.cast_add, Nat.cast_ite, Nat.cast_ofNat,
    Nat.cast_zero, score_two_masks]

private theorem localParent_expect (i : Slot) (f : Slot → ℝ) :
    (∑ r : LocalMark, f (localParent r i)) = 6 * ∑ a, f a := by
  have hc (a : Slot) :
      (∑ r : LocalMark, if localParent r i = a then (1 : ℝ) else 0) = 6 := by
    exact_mod_cast localParent_uniform i a
  calc
    _ = ∑ r : LocalMark, ∑ a : Slot, if localParent r i = a then f a else 0 := by
      simp
    _ = ∑ a : Slot, ∑ r : LocalMark, if localParent r i = a then f a else 0 := sum_comm
    _ = _ := by
      rw [mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [← hc a, sum_mul]
      exact sum_congr rfl fun r _ => by split <;> simp

private theorem localMean_same (f : Pair → ℝ) (p : Pair) (h : p.1.1 = p.2.1) :
    localMean f p = pullback sameMarkPair f p / 18 := by
  unfold localMean pullback sameMarkPair
  rw [Fintype.sum_prod_type]
  by_cases h0 : p.1.1 = 0
  · simp only [localMap, h0, ← h, ite_true, sum_const, Fintype.card_fin, card_univ,
      nsmul_eq_mul, ← mul_sum]
    ring
  · simp only [localMap, ← h, h0, ite_false, sum_const, Fintype.card_fin, card_univ, nsmul_eq_mul]
    ring

private theorem localParent_product_expect (i j : Slot) (f : Slot → Slot → ℝ) :
    (∑ l : LocalMark, ∑ r : LocalMark, f (localParent l i) (localParent r j)) / 324 =
      (∑ a : Slot, ∑ b : Slot, f a b) / 9 := by
  have h :
      (∑ l : LocalMark, ∑ r : LocalMark, f (localParent l i) (localParent r j)) =
        ∑ l : LocalMark, 6 * ∑ b : Slot, f (localParent l i) b :=
    sum_congr rfl fun l _ => localParent_expect j (f (localParent l i))
  rw [h, ← mul_sum, localParent_expect i (fun a => ∑ b : Slot, f a b)]
  ring

private theorem localMean_split (f : Pair → ℝ) (p : Pair) (h : p.1.1 ≠ p.2.1) :
    localMean f p = pullback independentParentSlots f p / 9 := by
  unfold localMean pullback independentParentSlots
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hzero : p.1.1 = 0 ∨ p.2.1 = 0 := by
    by_contra! hh
    apply h
    have h1 := p.1.1.isLt
    have h2 := p.2.1.isLt
    have h3 := Fin.val_ne_of_ne hh.1
    have h4 := Fin.val_ne_of_ne hh.2
    apply Fin.ext
    omega
  rcases hzero with h0 | h0
  · have h1 : p.2.1 ≠ 0 := fun e => h (h0.trans e.symm)
    simp only [localMap, h0, h1, ite_true, ite_false]
    exact localParent_product_expect p.1.2 p.2.2 (fun a b => f ((0, a), p.2.1, b))
  · have h1 : p.1.1 ≠ 0 := fun e => h (e.trans h0.symm)
    simp only [localMap, h0, h1, ite_true, ite_false]
    rw [sum_comm (s := (univ : Finset LocalMark)) (t := (univ : Finset LocalMark))]
    exact localParent_product_expect p.1.2 p.2.2 (fun a b => f ((p.1.1, a), 0, b))

theorem localMean_inside (f : Pair → ℝ) :
    score inside (localMean f) = (12 * score diagonal f + 12 * score inside f) / 18 := by
  have hf : score inside (localMean f) =
      score inside (fun p => pullback sameMarkPair f p / 18) := by
    apply sum_congr rfl
    intro p _
    cases h : inside p
    · simp
    · simp only [ite_true]
      exact localMean_same f p ((decide_eq_true_eq.mp h).1)
  rw [hf, score_div, score_pullback]
  simp only [reproduction_within_counts, Nat.cast_add, Nat.cast_ite, Nat.cast_ofNat, Nat.cast_zero,
    score_two_masks]

theorem localMean_apart (f : Pair → ℝ) :
    score apart (localMean f) = score apart f := by
  have hf : score apart (localMean f) =
      score apart (fun p => pullback independentParentSlots f p / 9) := by
    apply sum_congr rfl
    intro p _
    cases h : apart p
    · simp
    · simp only [ite_true]
      exact localMean_split f p (decide_eq_true_eq.mp h)
  rw [hf, score_div, score_pullback]
  have h :
      (∑ q, (pairCount independentParentSlots apart q : ℝ) * f q) =
        9 * score apart f := by
    unfold score
    rw [mul_sum]
    apply sum_congr rfl
    intro q _
    cases ha : apart q <;> simp [independent_split_counts, ha]
  rw [h]
  ring

/-- An integer mass with a factor of nine for each nonmutated child and a
factor of one for each fresh mutation. -/
def mutationCount (m : Mutation) : ℕ := ∏ i, if m i then 1 else 9

def mutationMass (m : Mutation) : ℝ := mutationCount m / 1000000

theorem mutationCount_sum : ∑ m : Mutation, mutationCount m = 1000000 := by decide +kernel

theorem mutationCount_two_survive : ∀ p : Pair, p.1 ≠ p.2 →
    (∑ m : Mutation, if m p.1 = false ∧ m p.2 = false then mutationCount m else 0) =
      810000 := by decide +kernel

theorem mutationMass_sum : ∑ m, mutationMass m = 1 := by
  unfold mutationMass
  rw [← sum_div]
  norm_num [← Nat.cast_sum, mutationCount_sum]

def eventMass (e : Event) : ℝ := mutationMass e.2.2 / 3888

theorem eventMass_sum : ∑ e, eventMass e = 1 := by
  simp only [eventMass, Fintype.sum_prod_type, ← sum_div, mutationMass_sum, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

def inheritedLabels (X : State) (e : Event) (i : Label) : Finset Label ⊕ Label :=
  if e.2.2 i then Sum.inr i else Sum.inl (X.part (ancestry e.1 e.2.1.1 e.2.1.2 i))

def physicalUpdate (X : State) (e : Event) : State := by
  classical
  exact Finpartition.ofSetoid (Setoid.ker (inheritedLabels X e))

/-- The finite chain of partitions under independent local Cannings reproduction,
a Bernoulli reciprocal child exchange, and independent fresh mutations. -/
def chain : FinChain State :=
  FinChain.ofWeightedUpdate eventMass (by intro e; unfold eventMass mutationMass; positivity)
    eventMass_sum physicalUpdate

def agreement (X : State) (p : Pair) : ℝ :=
  if p.2 ∈ X.part p.1 then 1 else 0

private theorem part_equal_iff (X : State) (i j : Label) :
    X.part i = X.part j ↔ j ∈ X.part i := by
  constructor
  · intro e
    rw [e]
    exact X.mem_part (mem_univ j)
  · intro h
    exact (X.part_eq_of_mem (X.part_mem.mpr (mem_univ i)) h).symm

private theorem update_agreement (X : State) (e : Event) (p : Pair) (h : p.1 ≠ p.2) :
    agreement (physicalUpdate X e) p =
      if e.2.2 p.1 = false ∧ e.2.2 p.2 = false then
        agreement X (ancestry e.1 e.2.1.1 e.2.1.2 p.1, ancestry e.1 e.2.1.1 e.2.1.2 p.2)
      else 0 := by
  classical
  unfold agreement physicalUpdate
  simp only [Finpartition.mem_part_ofSetoid_iff_rel, Setoid.ker_def]
  cases h1 : e.2.2 p.1 <;> cases h2 : e.2.2 p.2 <;>
    simp [inheritedLabels, h1, h2, h, part_equal_iff]

private theorem mutation_agreement (X : State) (e : SwapMark) (lr : LocalMark × LocalMark)
    (p : Pair) (h : p.1 ≠ p.2) :
    (∑ m : Mutation, mutationMass m * agreement (physicalUpdate X (e, lr, m)) p) =
      (81 / 100 : ℝ) * agreement X (ancestry e lr.1 lr.2 p.1, ancestry e lr.1 lr.2 p.2) := by
  have hn : (∑ m : Mutation,
      if m p.1 = false ∧ m p.2 = false then (mutationCount m : ℝ) else 0) = 810000 := by
    exact_mod_cast mutationCount_two_survive p h
  simp_rw [update_agreement X _ p h, mutationMass]
  set v := agreement X (ancestry e lr.1 lr.2 p.1, ancestry e lr.1 lr.2 p.2)
  calc
    _ = (∑ m : Mutation, if m p.1 = false ∧ m p.2 = false then (mutationCount m : ℝ) else 0) *
        (v / 1000000) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro m _
      split_ifs <;> ring
    _ = _ := by rw [hn]; ring

theorem chain_expect_pair (X : State) (p : Pair) (h : p.1 ≠ p.2) :
    chain.expect (fun Y => agreement Y p) X = (81 / 100 : ℝ) *
      exchangeMean (localMean (agreement X)) p := by
  rw [chain, FinChain.expect_ofWeightedUpdate]
  unfold eventMass exchangeMean pullback localMean
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  simp only [div_mul_eq_mul_div, ← sum_div]
  simp_rw [mutation_agreement X _ _ p h]
  simp only [exchangePair, ancestry, ← mul_sum]
  ring

private theorem score_mul (s : Pair → Bool) (f : Pair → ℝ) (c : ℝ) :
    score s (fun p => c * f p) = c * score s f := by
  simp [score, mul_sum, mul_ite]

private theorem expect_score (s : Pair → Bool) (X : State) :
    chain.expect (fun Y => score s (agreement Y)) X =
      score s (fun p => chain.expect (fun Y => agreement Y p) X) := by
  simp only [FinChain.expect_apply, score, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  cases h : s p <;> simp

private theorem expect_score_reproduction (s : Pair → Bool) (X : State)
    (h : ∀ p, s p = true → p.1 ≠ p.2) :
    chain.expect (fun Y => score s (agreement Y)) X =
      (81 / 100 : ℝ) * score s (exchangeMean (localMean (agreement X))) := by
  rw [expect_score, ← score_mul]
  apply sum_congr rfl
  intro p _
  cases hp : s p
  · simp
  · simpa only [ite_true] using chain_expect_pair X p (h p hp)

private theorem score_diagonal_agreement (X : State) : score diagonal (agreement X) = 6 := by
  have hd : (∑ p : Pair, if diagonal p then (1 : ℕ) else 0) = 6 := by decide +kernel
  have hr : (∑ p : Pair, if diagonal p then (1 : ℝ) else 0) = 6 := by exact_mod_cast hd
  rw [← hr]
  apply sum_congr rfl
  intro p _
  by_cases he : p.1 = p.2
  · simp [diagonal, agreement, he, X.mem_part (mem_univ p.2)]
  · simp [diagonal, he]

def within (X : State) : ℝ := score inside (agreement X) / 12

def between (X : State) : ℝ := score apart (agreement X) / 18

theorem chain_expect_within (X : State) :
    chain.expect within X = (81 / 100 : ℝ) *
      (1 / 6 + within X / 3 + between X / 2) := by
  have hi (p : Pair) (h : inside p = true) : p.1 ≠ p.2 :=
    (show p.1.1 = p.2.1 ∧ p.1 ≠ p.2 from decide_eq_true_eq.mp h).2
  have hf : chain.expect within X = chain.expect (fun Y => score inside (agreement Y)) X / 12 := by
    simp [FinChain.expect_apply, within, mul_div_assoc, sum_div]
  rw [hf, expect_score_reproduction inside X hi, exchangeMean_inside, localMean_inside,
    localMean_apart, score_diagonal_agreement]
  unfold within between
  ring

theorem chain_expect_between (X : State) :
    chain.expect between X = (81 / 100 : ℝ) *
      (1 / 9 + 2 * within X / 9 + 2 * between X / 3) := by
  have ha (p : Pair) (h : apart p = true) : p.1 ≠ p.2 :=
    fun he => (show p.1.1 ≠ p.2.1 from decide_eq_true_eq.mp h) (congrArg Prod.fst he)
  have hf : chain.expect between X = chain.expect (fun Y => score apart (agreement Y)) X / 18 := by
    simp [FinChain.expect_apply, between, mul_div_assoc, sum_div]
  rw [hf, expect_score_reproduction apart X ha, exchangeMean_apart, localMean_inside,
    localMean_apart, score_diagonal_agreement]
  unfold within between
  ring

private theorem stationary_expectation (π f : State → ℝ) (h : π ᵥ* chain.P = π) :
    (∑ X, π X * chain.expect f X) = ∑ X, π X * f X := by
  simp only [FinChain.expect_apply, mul_sum, ← mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro X _
  rw [← sum_mul]
  exact congrArg (· * f X) (congrFun h X)

def expectedWithin (π : State → ℝ) : ℝ := ∑ X, π X * within X

def expectedBetween (π : State → ℝ) : ℝ := ∑ X, π X * between X

private theorem expectation_affine (π : State → ℝ) (hπ : ∑ X, π X = 1) (a b c : ℝ) :
    (∑ X, π X * (a + b * within X + c * between X)) =
      a + b * expectedWithin π + c * expectedBetween π := by
  have hconst : (∑ X, π X * a) = a := by rw [← sum_mul, hπ, one_mul]
  have hw : (∑ X, π X * (b * within X)) = b * expectedWithin π := by
    rw [expectedWithin, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have hb : (∑ X, π X * (c * between X)) = c * expectedBetween π := by
    rw [expectedBetween, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp only [mul_add, sum_add_distrib, hconst, hw, hb]

theorem stationary_pair_probabilities (π : State → ℝ) (hπ : ∑ X, π X = 1)
    (hstat : π ᵥ* chain.P = π) :
    expectedWithin π = 1971 / 5258 ∧ expectedBetween π = 900 / 2629 := by
  have hx := stationary_expectation π within hstat
  have hy := stationary_expectation π between hstat
  simp_rw [chain_expect_within] at hx
  simp_rw [chain_expect_between] at hy
  have hxRaw : (∑ X, π X * ((81 / 100 : ℝ) * (1 / 6 + within X / 3 + between X / 2))) =
      (81 / 100 : ℝ) * (1 / 6 + expectedWithin π / 3 + expectedBetween π / 2) := by
    have h (X : State) : π X * ((81 / 100 : ℝ) * (1 / 6 + within X / 3 + between X / 2)) =
        (81 / 100 : ℝ) * (π X * (1 / 6 + (1 / 3 : ℝ) * within X + (1 / 2 : ℝ) * between X)) := by
      ring
    simp_rw [h, ← mul_sum, expectation_affine π hπ]
    ring
  have hyRaw : (∑ X, π X * ((81 / 100 : ℝ) * (1 / 9 + 2 * within X / 9 + 2 * between X / 3))) =
      (81 / 100 : ℝ) * (1 / 9 + 2 * expectedWithin π / 9 + 2 * expectedBetween π / 3) := by
    have h (X : State) : π X * ((81 / 100 : ℝ) * (1 / 9 + 2 * within X / 9 + 2 * between X / 3)) =
        (81 / 100 : ℝ) * (π X * (1 / 9 + (2 / 9 : ℝ) * within X + (2 / 3 : ℝ) * between X)) := by
      ring
    simp_rw [h, ← mul_sum, expectation_affine π hπ]
    ring
  have hx' : (81 / 100 : ℝ) *
      (1 / 6 + expectedWithin π / 3 + expectedBetween π / 2) = expectedWithin π :=
    hxRaw.symm.trans hx
  have hy' : (81 / 100 : ℝ) *
      (1 / 9 + 2 * expectedWithin π / 9 + 2 * expectedBetween π / 3) = expectedBetween π :=
    hyRaw.symm.trans hy
  constructor <;> linarith

/-- The two sample layouts under this stationary neutral Cannings model cannot
have the same two-sample Ewens agreement probability for any positive parameter. -/
theorem physical_structured_cannings_no_universal_ewens :
    ∃ π : State → ℝ, (∀ X, 0 ≤ π X) ∧ (∑ X, π X = 1) ∧ π ᵥ* chain.P = π ∧
      ¬ ∃ θ : ℝ, 0 < θ ∧
        expectedWithin π = CanningsFiniteEwens.ewensOneBlockMass θ 2 ∧
        expectedBetween π = CanningsFiniteEwens.ewensOneBlockMass θ 2 := by
  obtain ⟨π, hn, ht, hs⟩ := chain.exists_stationary_probability
  refine ⟨π, hn, ht, hs, ?_⟩
  rintro ⟨θ, _, hx, hy⟩
  have hp := stationary_pair_probabilities π ht hs
  have he := hx.trans hy.symm
  rw [hp.1, hp.2] at he
  norm_num at he

end Rhone.Coalescent.CanningsIslandEwens

end
