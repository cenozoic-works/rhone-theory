/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.IdentityByDescent.CanningsFounderIbd
public import Rhone.Coalescent.IdentityByDescent.CanningsMutationIbd
public import Rhone.Coalescent.ScalingLimits.WrightFisherGenealogyLimit
public import Rhone.MarkovChain.DriftHeterozygosity
public import Rhone.MarkovChain.FluctuatingSizeHeterozygosity
public import Rhone.MarkovChain.WrightFisherDiploid

/-!
# Heterozygosity and identity recursions for Wright–Fisher gene copies

Source: durrett2008, sec. 1.2, Thm. 1.3, p. 7; durrett2008, sec. 8.2, Lem. 8.1, pp. 322–323. -/

@[expose] public section

namespace Rhone.MarkovChain

/-- Source: durrett2008, sec. 1.2, Thm. 1.3, p. 7. -/
theorem heterozygosity_decay_wf_diploid_neutral (N t : ℕ) (i : Fin (2 * N + 1)) :
    (wfDiploid N).expectIter t (fun j => het (2 * N) j) i =
      (1 - 1 / (2 * (N : ℝ))) ^ t * het (2 * N) i := by
  rw [wfDiploid_eq_haploid, wf_expectIter_het]
  push_cast
  rfl

/-- Source: durrett2008, sec. 1.2, Thm. 1.3, p. 7. -/
theorem heterozygosity_decay_wf_diploid_varying (N : ℕ → ℕ) (t : ℕ)
    (hpos : ∀ s, s < t → 0 < N (s + 1)) (i : Fin (2 * N 0 + 1)) :
    wfVarExpect (fun s => 2 * N s) t (fun j => het (2 * N t) j) i =
      (∏ s ∈ Finset.range t, (1 - 1 / (2 * (N (s + 1) : ℝ)))) * het (2 * N 0) i := by
  have h := wfVarExpect_het (fun s => 2 * N s) t (fun s hs => by have := hpos s hs; omega) i
  push_cast at h
  exact h

end Rhone.MarkovChain

namespace Rhone.MarkovChain.WrightFisherCopyRecursions

open Finset Coalescent Coalescent.EffectiveSize Coalescent.CanningsMutationIbd
open Rhone.MarkovChain.EffectiveSize

/-- Source: ewens2004, sec. 3.2. -/
theorem haploid_founder_ibd {A : Type*} [Fintype A] [DecidableEq A]
    {N : ℕ} (hN : 2 ≤ N) (g : Fin N → A) (t : ℕ) :
    let C := founderLabelChain (wfModel N)
    C.expect (distinctCopyIbd N) g =
      1 / (N : ℝ) + (1 - 1 / (N : ℝ)) * distinctCopyIbd N g ∧
    C.expectN t (distinctCopyIbd N) g =
      1 - (1 - 1 / (N : ℝ)) ^ t * (1 - distinctCopyIbd N g) := by
  have hp := wfModel_pairCoalProb N hN
  exact ⟨by rw [founderLabelChain_expect_ibd _ hN, hp],
    by rw [founderLabelChain_expectN_ibd _ hN, hp]⟩

/-- Source: ewens2004, sec. 3.2. -/
theorem haploid_founder_ibd_fresh_mutation {A : Type*} [DecidableEq A]
    {N : ℕ} (hN : 2 ≤ N) (g : Fin N → A) (u : ℝ) :
    postMutationIbd (wfModel N) g u =
      (1 - u) ^ 2 * (1 / (N : ℝ) + (1 - 1 / (N : ℝ)) * distinctCopyIbd N g) := by
  rw [postMutationIbd_recursion _ hN, wfModel_pairCoalProb N hN]

/-- Source: ewens2004, sec. 3.2. -/
theorem diploid_founder_ibd_fresh_mutation {A : Type*} [DecidableEq A]
    (N : ℕ) (hN : 0 < N) (g : Fin (2 * N) → A) (u : ℝ) :
    postMutationIbd (wfModel (2 * N)) g u =
      (1 - u) ^ 2 * (1 / (2 * (N : ℝ)) + (1 - 1 / (2 * (N : ℝ))) *
        distinctCopyIbd (2 * N) g) := by
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using
    haploid_founder_ibd_fresh_mutation (by omega : 2 ≤ 2 * N) g u

def newbornAlleleWeight (x : ℝ) (b : Bool) : ℝ := if b then x else 1 - x

def newbornGenotypeWeight (x : ℝ) (b : Bool × Bool) : ℝ :=
  newbornAlleleWeight x b.1 * newbornAlleleWeight x b.2

/-- Source: ewens2004, sec. 3.2. -/
theorem newborn_genotype_heterozygote (x : ℝ) :
    (∑ b : Bool × Bool, newbornGenotypeWeight x b * if b.1 ≠ b.2 then 1 else 0) =
      2 * x * (1 - x) := by
  simp [newbornGenotypeWeight, newbornAlleleWeight, Fintype.sum_prod_type]
  ring

section IndependentAssignments

variable {β : Type*} [Fintype β]

omit [Fintype β] in
noncomputable def assignmentWeight {C : ℕ} (w : β → ℝ) (ω : Fin C → β) : ℝ := ∏ i, w (ω i)

private theorem sum_assignment_product {C : ℕ} (f : Fin C → β → ℝ) :
    ∑ ω : Fin C → β, ∏ i, f i (ω i) = ∏ i, ∑ b, f i b := by
  have h := Finset.prod_univ_sum (fun _ : Fin C => (univ : Finset β)) f
  rw [Fintype.piFinset_univ] at h
  exact h.symm

theorem assignmentWeight_sum {C : ℕ} (w : β → ℝ) (hw : ∑ b, w b = 1) :
    ∑ ω : Fin C → β, assignmentWeight w ω = 1 := by
  unfold assignmentWeight
  rw [sum_assignment_product (fun _ b => w b)]
  simp [hw]

private theorem assignment_one {C : ℕ} (w : β → ℝ) (hw : ∑ b, w b = 1)
    (φ : β → ℝ) (j : Fin C) :
    ∑ ω : Fin C → β, assignmentWeight w ω * φ (ω j) = ∑ b, w b * φ b := by
  classical
  have e (ω : Fin C → β) : assignmentWeight w ω * φ (ω j) =
      ∏ i, (w (ω i) * (if i = j then φ (ω i) else 1)) := by
    rw [assignmentWeight, Finset.prod_mul_distrib]
    simp
  rw [sum_congr rfl (fun ω _ => e ω),
    sum_assignment_product (fun i b => w b * (if i = j then φ b else 1))]
  have hi (i : Fin C) : (∑ b, w b * (if i = j then φ b else 1)) =
      if i = j then ∑ b, w b * φ b else 1 := by
    by_cases hij : i = j <;> simp [hij, hw]
  rw [prod_congr rfl (fun i _ => hi i)]
  simp

private theorem assignment_two {C : ℕ} (w : β → ℝ) (hw : ∑ b, w b = 1)
    (φ ψ : β → ℝ) {j k : Fin C} (hjk : j ≠ k) :
    ∑ ω : Fin C → β, assignmentWeight w ω * (φ (ω j) * ψ (ω k)) =
      (∑ b, w b * φ b) * ∑ b, w b * ψ b := by
  classical
  have e (ω : Fin C → β) : assignmentWeight w ω * (φ (ω j) * ψ (ω k)) =
      ∏ i, (w (ω i) * ((if i = j then φ (ω i) else 1) * (if i = k then ψ (ω i) else 1))) := by
    rw [assignmentWeight, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    simp
  rw [Finset.sum_congr rfl (fun ω _ => e ω),
    sum_assignment_product (fun i b => w b * ((if i = j then φ b else 1) *
      (if i = k then ψ b else 1)))]
  rw [Finset.prod_eq_mul j k hjk]
  · simp [hjk, hjk.symm]
  · intro c _ hc
    simp [hc.1, hc.2, hw]
  · simp
  · simp

theorem assignment_pair_mass [DecidableEq β] {C : ℕ} (w : β → ℝ)
    (hw : ∑ b, w b = 1) {j k : Fin C} (hjk : j ≠ k) (a b : β) :
    (∑ ω : Fin C → β, if ω j = a ∧ ω k = b then assignmentWeight w ω else 0) =
      w a * w b := by
  have h := assignment_two w hw (fun x => if x = a then 1 else 0)
    (fun x => if x = b then 1 else 0) hjk
  have hterm (ω : Fin C → β) :
      assignmentWeight w ω *
        ((if ω j = a then (1 : ℝ) else 0) * (if ω k = b then 1 else 0)) =
      if ω j = a ∧ ω k = b then assignmentWeight w ω else 0 := by
    by_cases ha : ω j = a <;> by_cases hb : ω k = b <;> simp [ha, hb]
  simp_rw [hterm] at h
  simpa only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true] using h

variable {A : Type*} [DecidableEq A]

theorem assignment_label_match {C : ℕ} (w : β → ℝ)
    (hw : ∑ b, w b = 1) (g : β → A) {j k : Fin C} (hjk : j ≠ k) :
    (∑ ω : Fin C → β, if g (ω j) = g (ω k) then assignmentWeight w ω else 0) =
      ∑ a : β, ∑ b : β, if g a = g b then w a * w b else 0 := by
  classical
  have hterm (ω : Fin C → β) :
      (if g (ω j) = g (ω k) then assignmentWeight w ω else 0) =
        ∑ a : β, ∑ b : β, if ω j = a ∧ ω k = b ∧ g a = g b
          then assignmentWeight w ω else 0 := by
    rw [sum_eq_single (ω j)]
    · rw [sum_eq_single (ω k)]
      · simp
      · intro b _ hb
        simp [Ne.symm hb]
      · simp
    · intro a _ ha
      exact sum_eq_zero fun _ _ => by simp [Ne.symm ha]
    · simp
  simp_rw [hterm]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  by_cases hg : g a = g b
  · simpa only [hg, and_true, ite_true] using assignment_pair_mass w hw hjk a b
  · simp [hg]

theorem assignment_distinct_ibd {C : ℕ} (hC : 2 ≤ C)
    (w : β → ℝ) (hw : ∑ b, w b = 1) (g : β → A) :
    (∑ ω : Fin C → β, assignmentWeight w ω * distinctCopyIbd C (g ∘ ω)) =
      ∑ a : β, ∑ b : β, if g a = g b then w a * w b else 0 := by
  simp_rw [distinct_copy_ibd_pushforward, Function.comp_apply, mul_sum]
  rw [sum_comm]
  let F := ∑ a : β, ∑ b : β, if g a = g b then w a * w b else 0
  have hterm (p : Fin C × Fin C) :
      ∑ ω : Fin C → β, assignmentWeight w ω *
        (if g (ω p.1) = g (ω p.2) then distinctCopyPairMass C p else 0) =
      distinctCopyPairMass C p * F := by
    by_cases hp : p.1 = p.2
    · simp [distinctCopyPairMass, hp]
    · change _ = distinctCopyPairMass C p * (∑ a : β, ∑ b : β,
        if g a = g b then w a * w b else 0)
      rw [← assignment_label_match w hw g hp, mul_sum]
      apply sum_congr rfl
      intro ω _
      split <;> simp [mul_comm]
  simp_rw [hterm]
  rw [← sum_mul, distinct_copy_pair_mass_sum C hC, one_mul]

end IndependentAssignments

private theorem label_pair_split {β A : Type*} [Fintype β] [DecidableEq β] [DecidableEq A]
    (w : β → ℝ) (g : β → A) :
    (∑ i, ∑ j, if g i = g j then w i * w j else 0) =
      (∑ i, w i ^ 2) + ∑ i, ∑ j, if i ≠ j ∧ g i = g j then w i * w j else 0 := by
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have hdiag : (∑ j, if j = i then w i ^ 2 else 0) = w i ^ 2 := by simp
  rw [← hdiag, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases hij : i = j
  · subst j
    simp [pow_two]
  · simp [hij, Ne.symm hij]

noncomputable def fertilityWeights (N : ℕ) (f : Fin N → ℝ) (i : Fin N) : ℝ :=
  f i / (∑ j, f j)

/-- Source: ewens2004, sec. 3.2. -/
theorem haploid_fertility_founder_ibd {A : Type*} [DecidableEq A] {N : ℕ} (hN : 2 ≤ N)
    (f : Fin N → ℝ) (hf : ∀ i, 0 < f i) (g : Fin N → A) :
    let w := fertilityWeights N f
    (∑ ω : Fin N → Fin N, assignmentWeight w ω * distinctCopyIbd N (g ∘ ω)) =
      (∑ i, w i ^ 2) + ∑ i, ∑ j, if i ≠ j ∧ g i = g j then w i * w j else 0 := by
  dsimp only
  have htotal : 0 < ∑ j, f j := by
    have hn : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
    exact sum_pos (fun j _ => hf j) univ_nonempty
  have hw : ∑ j, fertilityWeights N f j = 1 := by
    unfold fertilityWeights
    rw [← sum_div, div_self htotal.ne']
  rw [assignment_distinct_ibd hN _ hw g, label_pair_split]

noncomputable def diploidFertilityWeights (N : ℕ) (f : Fin N → ℝ) (i : Fin N × Fin 2) : ℝ :=
  f i.1 / (2 * ∑ j, f j)

/-- Source: ewens2004, sec. 3.2. -/
theorem diploid_fertility_founder_ibd {A : Type*} [DecidableEq A] {N : ℕ} (hN : 0 < N)
    (f : Fin N → ℝ) (hf : ∀ i, 0 < f i) (g : Fin N × Fin 2 → A) :
    let w := diploidFertilityWeights N f
    (∑ ω : Fin (2 * N) → Fin N × Fin 2, assignmentWeight w ω *
      distinctCopyIbd (2 * N) (g ∘ ω)) =
      (∑ i, w i ^ 2) + ∑ i, ∑ j, if i ≠ j ∧ g i = g j then w i * w j else 0 := by
  dsimp only
  have htotal : 0 < ∑ j, f j := by
    have hn : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    exact sum_pos (fun j _ => hf j) univ_nonempty
  have hw : ∑ j, diploidFertilityWeights N f j = 1 := by
    unfold diploidFertilityWeights
    rw [← sum_div, Fintype.sum_prod_type]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
    change (2 * ∑ j, f j) / (2 * ∑ j, f j) = 1
    exact div_self (by positivity)
  rw [assignment_distinct_ibd (by omega) _ hw g, label_pair_split]

/-- Source: ewens2004, sec. 3.2. -/
theorem newborn_observed_heterozygote_fraction (N : ℕ) (hN : 0 < N) (x : ℝ) :
    (∑ ω : Fin N → Bool × Bool, assignmentWeight (newbornGenotypeWeight x) ω *
      ((∑ i, if (ω i).1 ≠ (ω i).2 then (1 : ℝ) else 0) / N)) = 2 * x * (1 - x) := by
  have hw : ∑ b, newbornGenotypeWeight x b = 1 := by
    simp [newbornGenotypeWeight, newbornAlleleWeight, Fintype.sum_prod_type]
    ring
  have h (ω : Fin N → Bool × Bool) :
      assignmentWeight (newbornGenotypeWeight x) ω *
        ((∑ i, if (ω i).1 ≠ (ω i).2 then (1 : ℝ) else 0) / N) =
      (∑ i, assignmentWeight (newbornGenotypeWeight x) ω *
        (if (ω i).1 ≠ (ω i).2 then (1 : ℝ) else 0)) / N := by
    rw [← mul_div_assoc, mul_sum]
  simp_rw [h]
  rw [← sum_div, sum_comm]
  simp only [assignment_one (newbornGenotypeWeight x) hw
    (fun b => if b.1 ≠ b.2 then (1 : ℝ) else 0), newborn_genotype_heterozygote,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast hN.ne' : (N : ℝ) ≠ 0)

noncomputable def uniformParentWeights (P : ℕ) (_ : Fin P) : ℝ := 1 / (P : ℝ)

theorem uniformParentWeights_sum (P : ℕ) (hP : 0 < P) :
    ∑ a, uniformParentWeights P a = 1 := by
  simp [uniformParentWeights, Nat.cast_ne_zero.mpr hP.ne']

/-- Source: ewens2004, sec. 3.2. -/
theorem resized_haploid_founder_ibd {A : Type*} [DecidableEq A]
    {P C : ℕ} (hP : 2 ≤ P) (hC : 2 ≤ C) (g : Fin P → A) :
    let w := uniformParentWeights P
    ((∑ ω : Fin C → Fin P, assignmentWeight w ω * distinctCopyIbd C (g ∘ ω)) =
      1 / (P : ℝ) + (1 - 1 / (P : ℝ)) * distinctCopyIbd P g) ∧
    ((∑ ω : Fin C → Fin P, assignmentWeight w ω * offspringCopyIbd C (g ∘ ω)) =
      1 / (C : ℝ) + (1 - 1 / (C : ℝ)) * offspringCopyIbd P g) := by
  dsimp only
  set w := uniformParentWeights P
  have hw : ∑ a, w a = 1 := uniformParentWeights_sum P (by omega)
  have hd : (∑ ω : Fin C → Fin P, assignmentWeight w ω * distinctCopyIbd C (g ∘ ω)) =
      offspringCopyIbd P g := by
    rw [assignment_distinct_ibd hC w hw g, offspringCopyIbd, Fintype.sum_prod_type]
    simp only [w, uniformParentWeights, uniformCopyPairMass, div_mul_div_comm, one_mul, pow_two]
  refine ⟨hd.trans (offspring_copy_ibd_recursion P hP g), ?_⟩
  have hsum := assignmentWeight_sum (C := C) w hw
  simp_rw [offspring_copy_ibd_recursion C hC]
  simp only [mul_add, sum_add_distrib, ← sum_mul]
  rw [hsum, one_mul]
  have he (ω : Fin C → Fin P) : assignmentWeight w ω *
      ((1 - 1 / (C : ℝ)) * distinctCopyIbd C (g ∘ ω)) =
      (1 - 1 / (C : ℝ)) * (assignmentWeight w ω * distinctCopyIbd C (g ∘ ω)) := by ring
  simp_rw [he, ← mul_sum, hd]

/-- Source: ewens2004, sec. 3.2. -/
theorem resized_diploid_founder_ibd {A : Type*} [DecidableEq A]
    {N₀ N₁ : ℕ} (h₀ : 0 < N₀) (h₁ : 0 < N₁) (g : Fin (2 * N₀) → A) :
    let w := uniformParentWeights (2 * N₀)
    ((∑ ω : Fin (2 * N₁) → Fin (2 * N₀),
        assignmentWeight w ω * distinctCopyIbd (2 * N₁) (g ∘ ω)) =
      1 / (2 * (N₀ : ℝ)) + (1 - 1 / (2 * (N₀ : ℝ))) * distinctCopyIbd (2 * N₀) g) ∧
    ((∑ ω : Fin (2 * N₁) → Fin (2 * N₀),
        assignmentWeight w ω * offspringCopyIbd (2 * N₁) (g ∘ ω)) =
      1 / (2 * (N₁ : ℝ)) + (1 - 1 / (2 * (N₁ : ℝ))) * offspringCopyIbd (2 * N₀) g) := by
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using
    resized_haploid_founder_ibd (P := 2 * N₀) (C := 2 * N₁) (by omega) (by omega) g

end Rhone.MarkovChain.WrightFisherCopyRecursions
namespace Rhone.MarkovChain

open Finset

noncomputable def distinctGeneCopyHet (M : ℕ) (i : Fin (M + 1)) : ℝ :=
  ((M : ℝ) / ((M : ℝ) - 1)) * het M i

theorem distinctGeneCopyHet_eq_ordered_fraction (M : ℕ) (hM : 2 ≤ M) (i : Fin (M + 1)) :
    distinctGeneCopyHet M i =
      (2 * (i : ℝ) * ((M : ℝ) - i)) / ((M : ℝ) * ((M : ℝ) - 1)) := by
  have hm : (2 : ℝ) ≤ M := by exact_mod_cast hM
  unfold distinctGeneCopyHet het
  field_simp

theorem wfResize_expect_distinctGeneCopyHet {M N : ℕ} (hM : 2 ≤ M) (hN : 2 ≤ N)
    (i : Fin (M + 1)) :
    ∑ j, wfResize M N i j * distinctGeneCopyHet N j =
      (1 - 1 / (M : ℝ)) * distinctGeneCopyHet M i := by
  have hm : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have cancel (x : ℝ) (hx : 2 ≤ x) : (x / (x - 1)) * (1 - 1 / x) = 1 := by
    have hx0 : x ≠ 0 := by linarith
    have hx1 : x - 1 ≠ 0 := by linarith
    field_simp [hx0, hx1]
  unfold distinctGeneCopyHet
  have e (j : Fin (N + 1)) :
      wfResize M N i j * ((N : ℝ) / ((N : ℝ) - 1) * het N j) =
        (N : ℝ) / ((N : ℝ) - 1) * (wfResize M N i j * het N j) := by ring
  simp_rw [e, ← mul_sum, wfResize_expect_het M (by omega : 0 < N) i]
  rw [← mul_assoc, cancel (N : ℝ) hn, one_mul, ← mul_assoc, mul_comm (1 - 1 / (M : ℝ)),
    cancel (M : ℝ) hm, one_mul]

/-- Source: durrett2008, sec. 1.2, Thm. 1.3, p. 7. -/
theorem diploid_distinct_heterozygosity_decay_parent_census (N : ℕ → ℕ) (t : ℕ)
    (hpos : ∀ s, s ≤ t → 0 < N s) (i : Fin (2 * N 0 + 1)) :
    wfVarExpect (fun s => 2 * N s) t (fun j => distinctGeneCopyHet (2 * N t) j) i =
      (∏ s ∈ range t, (1 - 1 / (2 * (N s : ℝ)))) * distinctGeneCopyHet (2 * N 0) i := by
  induction t with
  | zero => simp [wfVarExpect]
  | succ t ih =>
    have h (k : Fin (2 * N t + 1)) :
        (∑ j, wfResize (2 * N t) (2 * N (t + 1)) k j *
          distinctGeneCopyHet (2 * N (t + 1)) j) =
        (1 - 1 / (2 * (N t : ℝ))) * distinctGeneCopyHet (2 * N t) k := by
      have hM : 2 ≤ 2 * N t := by have := hpos t (by omega); omega
      have hN : 2 ≤ 2 * N (t + 1) := by have := hpos (t + 1) le_rfl; omega
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using wfResize_expect_distinctGeneCopyHet hM hN k
    simp only [wfVarExpect]
    simp_rw [h, wfVarExpect_const_mul]
    rw [ih (fun s hs => hpos s (by omega)), prod_range_succ]
    ring

theorem diploid_gene_copy_heterozygosity_parent_clock_counterexample :
    let N : ℕ → ℕ := fun t => if t = 0 then 2 else 3
    let i : Fin (2 * N 0 + 1) := ⟨2, by decide⟩
    wfVarExpect (fun s => 2 * N s) 1 (fun j => het (2 * N 1) j) i = (5 / 12 : ℝ) ∧
      (1 - 1 / (2 * (N 0 : ℝ))) * het (2 * N 0) i = (3 / 8 : ℝ) := by
  dsimp only
  rw [heterozygosity_decay_wf_diploid_varying _ _ (by intro s hs; split <;> decide)]
  norm_num [het, Finset.prod_range_succ]

end Rhone.MarkovChain
namespace Rhone.MarkovChain.WrightFisherCopyRecursions

open Finset

private def toggleStartingHomolog (flip : Bool) : Bool ≃ Bool where
  toFun b := Bool.xor b flip
  invFun b := Bool.xor b flip
  left_inv b := by cases b <;> cases flip <;> decide
  right_inv b := by cases b <;> cases flip <;> decide

noncomputable def uniformDiploidParentWeight (N : ℕ) (_ : Fin N × Bool) : ℝ :=
  1 / (2 * (N : ℝ))

/-- Source: durrett2008, sec. 8.2, Lem. 8.1, pp. 322–323. -/
theorem focal_marker_law_fixed_switch_parities {A : Type*} (N C : ℕ)
    (g : Fin N × Bool → A) (flips : Fin C → Bool) (f : (Fin C → A) → ℝ) :
    (∑ ω : Fin C → Fin N × Bool, assignmentWeight (uniformDiploidParentWeight N) ω *
      f (fun j => g ((ω j).1, Bool.xor (ω j).2 (flips j)))) =
    (∑ ω : Fin C → Fin N × Bool, assignmentWeight (uniformDiploidParentWeight N) ω *
      f (g ∘ ω)) := by
  let E : (Fin C → Fin N × Bool) ≃ (Fin C → Fin N × Bool) :=
    Equiv.piCongrRight fun j => (Equiv.refl (Fin N)).prodCongr (toggleStartingHomolog (flips j))
  exact Equiv.sum_comp E (fun ω => assignmentWeight (uniformDiploidParentWeight N) ω * f (g ∘ ω))

/-- Source: durrett2008, sec. 8.2, Lem. 8.1, pp. 322–323. -/
theorem focal_marker_law_independent_crossover {A Ω : Type*} [Fintype Ω] (N C : ℕ)
    (g : Fin N × Bool → A) (switchParities : Ω → Fin C → Bool)
    (w : Ω → ℝ) (hw : ∑ s, w s = 1) (f : (Fin C → A) → ℝ) :
    (∑ s, w s * ∑ ω : Fin C → Fin N × Bool,
      assignmentWeight (uniformDiploidParentWeight N) ω *
        f (fun j => g ((ω j).1, Bool.xor (ω j).2 (switchParities s j)))) =
    (∑ ω : Fin C → Fin N × Bool, assignmentWeight (uniformDiploidParentWeight N) ω *
      f (g ∘ ω)) := by
  simp_rw [focal_marker_law_fixed_switch_parities]
  rw [← sum_mul, hw, one_mul]

end Rhone.MarkovChain.WrightFisherCopyRecursions
