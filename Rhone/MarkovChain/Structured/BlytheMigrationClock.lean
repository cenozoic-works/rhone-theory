/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.Structured.IslandFixation

/-! # The finite founder process on Blythe's extreme slow-migration clock

A copying arrow points a descendant deme to its parental source. The forward
founder-colour observation and the backward occupied set use the same arrow.
Blythe (2007), equations (13)–(15). -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain.BlytheMigrationClock

open Finset
variable {D J S : Type*} [DecidableEq D]

def parent (target source : D) (i : D) : D := if i = target then source else i

def copy (target source : D) (colours : D → Bool) : D → Bool :=
  colours ∘ parent target source

def ancestors (target source : D) (occupied : Finset D) : Finset D :=
  occupied.image (parent target source)

def allMutant (colours : D → Bool) (occupied : Finset D) : ℝ :=
  if ∀ i ∈ occupied, colours i = true then 1 else 0

theorem copy_observation (target source : D) (colours : D → Bool) (occupied : Finset D) :
    allMutant (copy target source colours) occupied =
      allMutant colours (ancestors target source occupied) := by
  have equiv : (∀ i ∈ occupied, copy target source colours i = true) ↔
      ∀ i ∈ ancestors target source occupied, colours i = true := by
    simp [ancestors, copy]
  unfold allMutant
  split <;> split
  · rfl
  · rename_i h hn
    exact False.elim (hn (equiv.mp h))
  · rename_i hn h
    exact False.elim (hn (equiv.mpr h))
  · rfl

variable [Fintype J]

/-- Expectation after a specified number of independent choices of copying arrow. -/
def expectation (move : J → S → S) (w : J → ℝ) : ℕ → (S → ℝ) → S → ℝ
  | 0, f, x => f x
  | k+1, f, x => ∑ j, w j * expectation move w k f (move j x)

theorem expectation_last (move : J → S → S) (w : J → ℝ) (k : ℕ) (f : S → ℝ) (x : S) :
    expectation move w (k+1) f x = expectation move w k (fun y => ∑ j, w j * f (move j y)) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    unfold expectation
    exact sum_congr rfl fun j _ => congrArg (fun z => w j * z) (ih (move j x))

theorem expectation_weighted_sum {K : Type*} [Fintype K] (move : J → S → S)
    (w : J → ℝ) (a : K → ℝ) (k : ℕ) (f : K → S → ℝ) (x : S) :
    expectation move w k (fun y => ∑ j, a j * f j y) x =
      ∑ j, a j * expectation move w k (f j) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [expectation, ih, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring

/-- Equality for every incident graph, source colouring and observed subset.
The input weights can be the rates divided by their sum for a Poisson clock. -/
theorem fixed_arrow_count_duality (target source : J → D) (w : J → ℝ) (k : ℕ)
    (colours : D → Bool) (occupied : Finset D) :
    expectation (fun j => copy (target j) (source j)) w k (fun x => allMutant x occupied) colours =
      expectation (fun j => ancestors (target j) (source j)) w k (allMutant colours) occupied := by
  induction k generalizing colours occupied with
  | zero => rfl
  | succ k ih =>
    let move := fun j => ancestors (target j) (source j)
    rw [expectation_last move w k (allMutant colours) occupied]
    simp only [expectation, ih]
    simpa only [move, ← copy_observation] using
      (expectation_weighted_sum move w w k
        (fun j => allMutant (copy (target j) (source j) colours)) occupied).symm

/-- Randomizing the number of arrows with a common clock preserves duality,
including the Poisson count at any observation time under uniformization. -/
theorem clock_duality (target source : J → D) (w : J → ℝ) (clock : ℕ → ℝ)
    (colours : D → Bool) (occupied : Finset D) :
    (∑' k, clock k * expectation (fun j => copy (target j) (source j)) w k
        (fun x => allMutant x occupied) colours) =
    ∑' k, clock k * expectation (fun j => ancestors (target j) (source j)) w k
        (allMutant colours) occupied := by
  exact tsum_congr fun k => congrArg (fun z => clock k*z)
    (fixed_arrow_count_duality target source w k colours occupied)

variable [Fintype D]

/-- Founders are sampled independently within each deme after the fast local phase. -/
def colourMass (χ : D → ℝ) (i : D) (b : Bool) : ℝ := if b then χ i else 1 - χ i

def founderWeight (χ : D → ℝ) (x : D → Bool) : ℝ := ∏ i, colourMass χ i (x i)

def polynomial (χ : D → ℝ) (A : Finset D) : ℝ := ∏ i ∈ A, χ i

omit [DecidableEq D] in
theorem founderWeight_nonneg {χ : D → ℝ} (hx : ∀ i, χ i ∈ Set.Icc 0 1) (x : D → Bool) :
    0 ≤ founderWeight χ x := by
  apply prod_nonneg
  intro i _
  cases x i <;> simp [colourMass, (hx i).1, (hx i).2]

theorem founder_polynomial (χ : D → ℝ) (A : Finset D) :
    ∑ x : D → Bool, founderWeight χ x * allMutant x A = polynomial χ A := by
  classical
  let f (i : D) (b : Bool) : ℝ :=
    if i ∈ A ∧ b = false then 0 else colourMass χ i b
  have factor (x : D → Bool) : founderWeight χ x * allMutant x A = ∏ i, f i (x i) := by
    unfold allMutant
    split
    · rename_i h
      rw [mul_one]
      unfold founderWeight
      apply prod_congr rfl
      intro i _
      by_cases hi : i ∈ A
      · simp [f, h i hi]
      · simp [f, hi]
    · rename_i h
      rw [mul_zero]
      obtain ⟨i,hi,hn⟩ : ∃ i ∈ A, x i ≠ true := by simpa using h
      have hf : x i = false := by cases b : x i <;> simp_all
      rw [Finset.prod_eq_zero (mem_univ i) (show f i (x i) = 0 by simp [f,hi,hf])]
  simp_rw [factor]
  have ht := Finset.prod_univ_sum (fun _ : D => (univ : Finset Bool)) f
  rw [show (∑ x : D → Bool, ∏ i, f i (x i)) = ∏ i, ∑ b : Bool, f i b by
    simpa only [Fintype.piFinset_univ] using ht.symm]
  have each (i : D) : ∑ b : Bool, f i b = if i ∈ A then χ i else 1 := by
    by_cases h : i ∈ A <;> simp [f, colourMass, h]
  simp_rw [each]
  simp [polynomial]

theorem founderWeight_sum (χ : D → ℝ) : ∑ x, founderWeight χ x = 1 := by
  simpa [allMutant, polynomial] using founder_polynomial χ ∅

/-- Equation (14) coefficient by coefficient in the number of migration
arrows. The sum averages over founder colourings; its dual evaluates the
initial frequency polynomial on the ancestors of the whole population. -/
theorem founder_fixation_polynomial (target source : J → D) (w : J → ℝ) (k : ℕ)
    (χ : D → ℝ) :
    (∑ x, founderWeight χ x * expectation (fun j => copy (target j) (source j)) w k
      (fun y => allMutant y univ) x) =
    expectation (fun j => ancestors (target j) (source j)) w k (polynomial χ) univ := by
  simp_rw [fixed_arrow_count_duality]
  rw [← expectation_weighted_sum]
  simp_rw [founder_polynomial]

end Rhone.MarkovChain.BlytheMigrationClock
