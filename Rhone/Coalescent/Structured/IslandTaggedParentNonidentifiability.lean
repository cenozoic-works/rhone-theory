/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.IdentityByDescent.WrightFisherIslandFounderIbd

/-! # A tagged ancestry cannot identify pair survival in two finite demes

Both populations have two gene copies in each of two demes. One samples each
parent independently. The other alternates at random between within-deme
permutations and independent parents with twice the migration probability.
-/

@[expose] public section
noncomputable section
namespace Rhone.Coalescent.IslandTaggedParentNonidentifiability

open Finset MeasureTheory Rhone.MarkovChain WrightFisherIslandIbd

abbrev Copy := Fin 2 × Fin 2

/-- The physical parent is uniform within its source deme. -/
def wfRow (m : ℝ) (h0 : 0 ≤ m) (h1 : m ≤ 1) : ParentKernel Copy where
  mass x p := (if p.1 = x.1 then 1 - m else m) / 2
  nonneg x p := by split_ifs <;> positivity
  normalized x := by
    rcases x with ⟨i,j⟩
    fin_cases i <;> simp [Fintype.sum_prod_type, Fin.sum_univ_two]

/-- Two fair bits choose independent uniform permutations of the two demes. -/
def permute (b x : Copy) : Copy :=
  (x.1, x.2 + if x.1 = 0 then b.1 else b.2)

private theorem permute_injective (b : Copy) : Function.Injective (permute b) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ e
  have e1 : i = k := congrArg Prod.fst e
  subst k
  have e2 := congrArg Prod.snd e
  simpa [permute] using e2

/-- The law of the permutation stage, observed through any finite state update. -/
def permutationChain {S : Type} [Fintype S] [DecidableEq S] (act : (Copy → Copy) → S → S) :
    FinChain S where
  P x y := ∑ b : Copy, if act (permute b) x = y then 1 / 4 else 0
  nonneg _ _ := sum_nonneg fun _ _ => by split_ifs <;> norm_num
  row_sum x := by
    rw [sum_comm]
    simp [Fintype.card_prod]

def fairMix {S : Type} [Fintype S] (A B : FinChain S) : FinChain S where
  P x y := (A.P x y + B.P x y) / 2
  nonneg x y := div_nonneg (add_nonneg (A.nonneg x y) (B.nonneg x y)) (by norm_num)
  row_sum x := by rw [← sum_div, sum_add_distrib, A.row_sum, B.row_sum]; norm_num

def taggedWF (K : ParentKernel Copy) : FinChain Copy :=
  assignmentChain K (fun e x => e x)

private theorem taggedWF_entry (K : ParentKernel Copy) (x p : Copy) :
    (taggedWF K).P x p = K.mass x p := by
  let term (i j : Copy) := K.mass i j * (if i = x then (if j = p then 1 else 0) else 1)
  have he (e : Copy → Copy) : (if e x = p then assignmentMass K e else 0) =
      ∏ i, term i (e i) := by
    simp only [term, prod_mul_distrib, prod_ite_eq', mem_univ, ite_true, assignmentMass]
    split <;> simp_all
  change (∑ e : Copy → Copy, if e x = p then assignmentMass K e else 0) = _
  rw [sum_congr rfl (fun e _ => he e), ← Fintype.prod_sum term, prod_eq_single x]
  · simp [term, mul_ite]
  · intro i _ hi
    simp [term, hi, K.normalized]
  · simp

def independentParent := wfRow (1 / 8) (by norm_num) (by norm_num)
def activeParent := wfRow (1 / 4) (by norm_num) (by norm_num)

def taggedMixture : FinChain Copy :=
  fairMix (permutationChain (fun e x => e x)) (taggedWF activeParent)

def pairMixture : FinChain (Copy × Copy) :=
  fairMix (permutationChain ancestralPair) (backwardChain activeParent)

/-- Every physical entry agrees, including within-deme copy identities. -/
theorem tagged_entry_eq (x p : Copy) : taggedMixture.P x p = (taggedWF independentParent).P x p := by
  change ((permutationChain (fun e i => e i)).P x p + (taggedWF activeParent).P x p) / 2 = _
  rw [taggedWF_entry, taggedWF_entry]
  rcases x with ⟨i,j⟩
  rcases p with ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [permutationChain, Fintype.sum_prod_type, Fin.sum_univ_two, permute,
      activeParent, independentParent, wfRow, Prod.ext_iff]

/-- The *entire path law* of a single tagged copy agrees from each starting copy. -/
theorem tagged_path_eq (x : Copy) : taggedMixture.pathLaw x = (taggedWF independentParent).pathLaw x := by
  have he : taggedMixture = taggedWF independentParent := by
    cases h : taggedMixture with
    | mk A a b =>
      cases h' : taggedWF independentParent with
      | mk B c d =>
        have eq : A = B := funext fun i => funext fun j => by
          simpa [h,h'] using tagged_entry_eq i j
        cases eq
        rfl
  rw [he]

/-- The probability of coalescing in one generation, read from the actual pair chain. -/
def pairCollision (K : FinChain (Copy × Copy)) (x y : Copy) : ℝ :=
  ∑ p : Copy, K.P (x,y) (p,p)

private theorem permute_pair_diagonal {x y : Copy} (h : x ≠ y) (p : Copy) :
    (permutationChain ancestralPair).P (x,y) (p,p) = 0 := by
  change (∑ b : Copy, if ancestralPair (permute b) (x,y) = (p,p) then (1 / 4 : ℝ) else 0) = 0
  apply sum_eq_zero
  intro b _
  apply ite_eq_right
  intro he
  have e : permute b x = permute b y := (congrArg Prod.fst he).trans (congrArg Prod.snd he).symm
  exact h (permute_injective b e)

private theorem wf_collision (K : ParentKernel Copy) {x y : Copy} (h : x ≠ y) :
    pairCollision (backwardChain K) x y = ∑ p, K.mass x p * K.mass y p := by
  unfold pairCollision
  simp only [backward_distinct_row K h]

private theorem mixture_collision {x y : Copy} (h : x ≠ y) :
    pairCollision pairMixture x y = (∑ p, activeParent.mass x p * activeParent.mass y p) / 2 := by
  unfold pairCollision pairMixture fairMix
  simp only [permute_pair_diagonal h, zero_add, backward_distinct_row activeParent h, ← sum_div]

/-- Complete one-lineage observations coincide but the same-deme pair survival
differs at the first generation. Both probabilities use the same labelled starting pair. -/
theorem tagged_law_does_not_identify_pair_survival :
    (∀ x, taggedMixture.pathLaw x = (taggedWF independentParent).pathLaw x) ∧
    1 - pairCollision (backwardChain independentParent) (0,0) (0,1) = 39 / 64 ∧
    1 - pairCollision pairMixture (0,0) (0,1) = 27 / 32 := by
  refine ⟨tagged_path_eq, ?_, ?_⟩
  · rw [wf_collision independentParent (by decide)]
    norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, independentParent, wfRow]
  · rw [mixture_collision (by decide)]
    norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, activeParent, wfRow]

/-- No statistic of the tagged path laws from all possible starting copies recovers
both populations' same-deme pair survival probabilities. -/
theorem no_pair_survival_statistic_of_tagged_law :
    ¬ ∃ F : (Copy → Measure (ℕ → Copy)) → ℝ,
      F (taggedWF independentParent).pathLaw =
        1 - pairCollision (backwardChain independentParent) (0,0) (0,1) ∧
      F taggedMixture.pathLaw = 1 - pairCollision pairMixture (0,0) (0,1) := by
  rintro ⟨F, ha, hb⟩
  obtain ⟨he, h1, h2⟩ := tagged_law_does_not_identify_pair_survival
  rw [h1] at ha
  rw [funext he, h2, ha] at hb
  norm_num at hb

end Rhone.Coalescent.IslandTaggedParentNonidentifiability
