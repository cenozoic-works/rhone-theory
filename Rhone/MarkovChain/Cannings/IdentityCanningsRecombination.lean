/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.Diploid.HeterozygosityFactorFailure

/-! # Marginal heterozygosity in a two-locus identity Cannings event -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain.IdentityCanningsRecombination

open Finset
variable {N : ℕ}

abbrev Roster (N : ℕ) := Fin N → Bool × Bool

/-- Relabel the joint roster by the first permutation, then permute its second locus. -/
def offspring (first second : Equiv.Perm (Fin N)) (g : Roster N) : Roster N :=
  fun i => ((g (first i)).1, (g (first (second i))).2)

def firstCount (g : Roster N) : ℕ := ∑ i, if (g i).1 then 1 else 0

def secondCount (g : Roster N) : ℕ := ∑ i, if (g i).2 then 1 else 0

theorem permutation_offspring_count (σ : Equiv.Perm (Fin N)) (k : Fin N) :
    (∑ i, if σ i = k then (1 : ℕ) else 0) = (identityCanningsModel N).ν () k := by
  rw [show (∑ i, if σ i = k then (1 : ℕ) else 0) =
      ∑ i, if i = k then (1 : ℕ) else 0 from Equiv.sum_comp σ (fun i : Fin N => if i = k then (1 : ℕ) else 0)]
  simp [identityCanningsModel]

@[simp] theorem firstCount_offspring (σ τ : Equiv.Perm (Fin N)) (g : Roster N) :
    firstCount (offspring σ τ g) = firstCount g :=
  Equiv.sum_comp σ (fun i => if (g i).1 then (1 : ℕ) else 0)

@[simp] theorem secondCount_offspring (σ τ : Equiv.Perm (Fin N)) (g : Roster N) :
    secondCount (offspring σ τ g) = secondCount g :=
  Equiv.sum_comp (τ.trans σ) (fun i => if (g i).2 then (1 : ℕ) else 0)

/-- The first permutation is uniform, and an independent uniform second permutation is
    applied with probability r. The complementary event uses the identity at the second locus. -/
def expectation (r : ℝ) (g : Roster N) (f : Roster N → ℝ) : ℝ :=
  let d : ℝ := Fintype.card (Equiv.Perm (Fin N))
  (1 - r) * ((∑ σ : Equiv.Perm (Fin N), f (offspring σ (Equiv.refl _) g)) / d) +
    r * ((∑ σ : Equiv.Perm (Fin N), ∑ τ : Equiv.Perm (Fin N), f (offspring σ τ g)) / d ^ 2)

theorem expectation_of_invariant (r : ℝ) (g : Roster N) (f : Roster N → ℝ)
    (hf : ∀ σ τ, f (offspring σ τ g) = f g) : expectation r g f = f g := by
  unfold expectation
  simp only [hf, sum_const, card_univ, nsmul_eq_mul]
  have hd : (Fintype.card (Equiv.Perm (Fin N)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  field_simp; ring

theorem firstHeterozygosity (r : ℝ) (g : Roster N) :
    expectation r g (fun labels => het N (firstCount labels)) = het N (firstCount g) :=
  expectation_of_invariant r g _ (fun σ τ => by rw [firstCount_offspring])

theorem secondHeterozygosity (r : ℝ) (g : Roster N) :
    expectation r g (fun labels => het N (secondCount labels)) = het N (secondCount g) :=
  expectation_of_invariant r g _ (fun σ τ => by rw [secondCount_offspring])

/-- Heterozygosity for a uniformly sampled ordered pair of distinct gene copies. -/
def withoutReplacementHet (n count : ℕ) : ℝ :=
  2 * (count : ℝ) * ((n : ℝ) - (count : ℝ)) / ((n : ℝ) * ((n : ℝ) - 1))

theorem firstHeterozygosity_withoutReplacement (r : ℝ) (g : Roster N) :
    expectation r g (fun labels => withoutReplacementHet N (firstCount labels)) =
      withoutReplacementHet N (firstCount g) :=
  expectation_of_invariant r g _ (fun σ τ => by rw [firstCount_offspring])

theorem secondHeterozygosity_withoutReplacement (r : ℝ) (g : Roster N) :
    expectation r g (fun labels => withoutReplacementHet N (secondCount labels)) =
      withoutReplacementHet N (secondCount g) :=
  expectation_of_invariant r g _ (fun σ τ => by rw [secondCount_offspring])

theorem literal_diploid_factor_fails (hN : 0 < N) (r : ℝ) (g : Roster N)
    (hH : 0 < het N (firstCount g)) :
    expectation r g (fun labels => het N (firstCount labels)) ≠
      (1 - 1 / (2 * (N : ℝ))) * het N (firstCount g) := by
  rw [firstHeterozygosity]
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hdiv : 0 < 1 / (2 * (N : ℝ)) := by positivity
  intro h
  nlinarith [mul_pos hdiv hH]

/-- Probability of a specified pair of permutations on the re-permutation branch. -/
def recombinationEventMass (N : ℕ) (r : ℝ) : ℝ :=
  r / (Fintype.card (Equiv.Perm (Fin N)) : ℝ) ^ 2

theorem recombinationEventMass_pos (N : ℕ) {r : ℝ} (hr : 0 < r) :
    0 < recombinationEventMass N r := by
  have hc : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin N)) :=
    Nat.cast_pos.mpr Fintype.card_pos
  exact div_pos hr (by positivity)

/-- The unique double-focal copy is initially at position zero. -/
def exampleRoster : Roster 4 := fun i => (decide (i = 0), decide (i = 0))

def doubleFocalCount (g : Roster N) : ℕ := ∑ i, if g i = (true, true) then 1 else 0

theorem example_changes_haplotypes :
    doubleFocalCount (offspring (Equiv.refl _) (Equiv.swap 0 1) exampleRoster) = 0 ∧
      doubleFocalCount exampleRoster = 1 := by
  constructor
  · have h : ∀ i : Fin 4,
        offspring (Equiv.refl _) (Equiv.swap 0 1) exampleRoster i ≠ (true, true) := by
      intro i
      fin_cases i <;> decide
    simp [doubleFocalCount, h]
  · norm_num [doubleFocalCount, exampleRoster, Fin.sum_univ_succ]

theorem positive_recombination_counterexample :
    0 < recombinationEventMass 4 (1 / 2) ∧
      doubleFocalCount (offspring (Equiv.refl _) (Equiv.swap 0 1) exampleRoster) ≠
        doubleFocalCount exampleRoster ∧
      expectation (1 / 2) exampleRoster (fun labels => het 4 (firstCount labels)) ≠
        (1 - 1 / (2 * (4 : ℝ))) * het 4 (firstCount exampleRoster) := by
  refine ⟨recombinationEventMass_pos 4 (by norm_num), ?_, ?_⟩
  · rw [example_changes_haplotypes.1, example_changes_haplotypes.2]
    decide
  · apply literal_diploid_factor_fails (by decide)
    norm_num [het, firstCount, exampleRoster, Fin.sum_univ_succ]

theorem positive_recombination_counterexample_withoutReplacement :
    0 < recombinationEventMass 4 (1 / 2) ∧
      expectation (1 / 2) exampleRoster (fun labels => withoutReplacementHet 4 (firstCount labels)) ≠
        (1 - 1 / (2 * (4 : ℝ))) * withoutReplacementHet 4 (firstCount exampleRoster) := by
  refine ⟨recombinationEventMass_pos 4 (by norm_num), ?_⟩
  rw [firstHeterozygosity_withoutReplacement]
  norm_num [withoutReplacementHet, firstCount, exampleRoster, Fin.sum_univ_succ]

end Rhone.MarkovChain.IdentityCanningsRecombination
