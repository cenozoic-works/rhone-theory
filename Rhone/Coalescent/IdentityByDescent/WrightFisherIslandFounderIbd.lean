/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.Duality
public import Rhone.MarkovChain.Structured.StructuredIbd
public import Rhone.MarkovChain.Trajectory

/-! # Founder IBD for simultaneous Wright–Fisher island reproduction

Every offspring independently chooses a parent copy from its own migration row.
Tracing two copies through a common assignment makes conditioning on parent
deme and distinguishing copy collision from distinct-parent IBD exact. -/

@[expose] public section
namespace Rhone.Coalescent.WrightFisherIslandIbd

open Finset Matrix MeasureTheory Rhone.MarkovChain
open Rhone.MarkovChain.StructuredIbd

section Pedigree

variable {I : Type} [Fintype I]

structure ParentKernel (I : Type) [Fintype I] where
  mass : I → I → ℝ
  nonneg : ∀ x p, 0 ≤ mass x p
  normalized : ∀ x, ∑ p, mass x p = 1

/-- One full generation of independent parent choices, one per offspring position. -/
noncomputable def assignmentMass (K : ParentKernel I) (e : I → I) : ℝ :=
  ∏ x, K.mass x (e x)

variable [DecidableEq I]

theorem assignment_normalized (K : ParentKernel I) : ∑ e, assignmentMass K e = 1 := by
  unfold assignmentMass
  rw [← Fintype.prod_sum K.mass]
  simp [K.normalized]

/-- Apply a realized parent map to a founder roster. -/
def inherit {A : Type} (e : I → I) (g : I → A) : I → A := g ∘ e

/-- Trace the two copies through the same realized parent map. -/
def ancestralPair (e : I → I) (z : I × I) : I × I := (e z.1, e z.2)

noncomputable def assignmentChain {S : Type} [Fintype S] [DecidableEq S]
    (K : ParentKernel I) (update : (I → I) → S → S) : FinChain S where
  P x y := ∑ e, if update e x = y then assignmentMass K e else 0
  nonneg x y := sum_nonneg fun e _ => by
    split_ifs
    · exact prod_nonneg fun b _ => K.nonneg b (e b)
    · exact le_rfl
  row_sum x := by
    rw [sum_comm]
    simpa using assignment_normalized K

private theorem assignmentChain_expect {S : Type} [Fintype S] [DecidableEq S]
    (K : ParentKernel I) (update : (I → I) → S → S) (f : S → ℝ) (x : S) :
    (assignmentChain K update).expect f x = ∑ e, assignmentMass K e * f (update e x) := by
  rw [FinChain.expect_apply]
  simp only [assignmentChain, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp

/-- The forward state records the actual founder of each extant copy. -/
noncomputable def forwardChain {A : Type} [Fintype A] [DecidableEq A] (K : ParentKernel I) :
    FinChain (I → A) := assignmentChain K inherit

/-- The backward state records ordered physical positions, including the coalesced diagonal. -/
noncomputable def backwardChain (K : ParentKernel I) : FinChain (I × I) :=
  assignmentChain K ancestralPair

omit [Fintype I] [DecidableEq I] in
/-- Agreement in the founder labels, after mapping each extant copy to its founder. -/
def founderAgreement {A : Type} [DecidableEq A] (g : I → A) (z : I × I) : ℝ :=
  if g z.1 = g z.2 then 1 else 0

theorem pedigree_duality {A : Type} [Fintype A] [DecidableEq A]
    (K : ParentKernel I) (f : A × A → ℝ) :
    (forwardChain (A := A) K).MomentDuality (backwardChain K)
      (fun roster z => f (roster z.1, roster z.2)) := by
  let H : Matrix (I → A) (I × I) ℝ := fun roster z => f (roster z.1, roster z.2)
  change (forwardChain (A := A) K).MomentDuality (backwardChain K) H
  apply FinChain.MomentDuality.of_step
  ext roster z
  have hforward := FinChain.expectN_col (forwardChain (A := A) K) H 1 roster z
  have hbackward := FinChain.expectN_row (backwardChain K) H 1 roster z
  rw [FinChain.expectN_one, FinChain.stepN_one] at hforward hbackward
  calc
    _ = (forwardChain K).expect (fun g => H g z) roster := hforward.symm
    _ = (backwardChain K).expect (fun w => H roster w) z := by
      simp only [forwardChain, backwardChain, assignmentChain_expect]
      rfl
    _ = _ := hbackward

/-- A physical pair traced over any finite number of synchronous generations
has the same founder identity as the corresponding forward roster observation. -/
theorem founder_path_identity {A : Type} [DecidableEq A] [MeasurableSpace (I → I)]
    [DiscreteMeasurableSpace (I → I)] (K : ParentKernel I) (g : I → A) (t : ℕ) (z : I × I) :
    ∫ history, founderAgreement (g ∘ history t) z ∂(forwardChain (A := I) K).pathLaw id =
      (backwardChain K).expectN t (founderAgreement g) z := by
  calc
    _ = (forwardChain (A := I) K).expectN t (fun origin => founderAgreement (g ∘ origin) z) id :=
      FinChain.integral_eval (forwardChain (A := I) K) t
        (fun origin => founderAgreement (g ∘ origin) z) id
    _ = _ := (pedigree_duality K (founderAgreement g)).expectN_eq t id z

private theorem assignment_two_tests (K : ParentKernel I) (φ ψ : I → ℝ) {x y : I}
    (hxy : x ≠ y) :
    (∑ e, assignmentMass K e * (φ (e x) * ψ (e y))) =
      (∑ p, K.mass x p * φ p) * ∑ q, K.mass y q * ψ q := by
  let term (i p : I) := K.mass i p * ((if i = x then φ p else 1) * (if i = y then ψ p else 1))
  have he (e : I → I) : assignmentMass K e * (φ (e x) * ψ (e y)) =
      ∏ i, term i (e i) := by
    simp only [assignmentMass, term, prod_mul_distrib]
    simp
  rw [sum_congr rfl (fun e _ => he e), ← Fintype.prod_sum term, prod_eq_mul x y hxy]
  · simp [term, hxy, hxy.symm]
  · intro z _ hz
    simp [term, hz.1, hz.2, K.normalized]
  · simp
  · simp

theorem assignment_pair_marginal (K : ParentKernel I) {x y : I} (hxy : x ≠ y) (p q : I) :
    (∑ e : I → I, if e x = p ∧ e y = q then assignmentMass K e else 0) =
      K.mass x p * K.mass y q := by
  have h := assignment_two_tests K (fun b => if b = p then 1 else 0)
    (fun b => if b = q then 1 else 0) hxy
  have he (e : I → I) :
      assignmentMass K e *
          ((if e x = p then (1 : ℝ) else 0) * (if e y = q then 1 else 0)) =
        if e x = p ∧ e y = q then assignmentMass K e else 0 := by
    by_cases hp : e x = p <;> by_cases hq : e y = q <;> simp [hp, hq]
  simp_rw [he] at h
  simpa only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true] using h

theorem backward_distinct_row (K : ParentKernel I) {x y : I} (hxy : x ≠ y) (p q : I) :
    (backwardChain K).P (x,y) (p,q) = K.mass x p * K.mass y q := by
  simpa only [backwardChain, assignmentChain, ancestralPair, Prod.mk.injEq] using
    assignment_pair_marginal K hxy p q

theorem coalesced_stays_coalesced (K : ParentKernel I) (x p q : I) (hpq : p ≠ q) :
    (backwardChain K).P (x,x) (p,q) = 0 := by
  change (∑ e : I → I, if (e x, e x) = (p,q) then assignmentMass K e else 0) = 0
  refine sum_eq_zero fun e _ => ?_
  have h : (e x, e x) ≠ (p,q) := fun he =>
    hpq ((Prod.mk.inj he).1.symm.trans (Prod.mk.inj he).2)
  simp [h]

end Pedigree

section Island

variable {D A : Type} [Fintype D] [DecidableEq D] [DecidableEq A]

/-- The exact migration row followed by a uniform copy draw within the chosen deme. -/
noncomputable def islandParentKernel (n : D → ℕ) (hn : ∀ u, 0 < n u)
    (hd : 2 ≤ Fintype.card D) (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    ParentKernel (Slot n) where
  mass x p := parentMass (symmetricMigration m) (uniformWithin n) x.1 p
  nonneg x p :=
    parent_mass_nonnegative (fun i => (symmetric_migration_probability hd hm0 hm1 i).1)
      (fun u q => by unfold uniformWithin; positivity) x.1 p
  normalized x :=
    parent_mass_normalized (symmetricMigration m)
      (fun i => (symmetric_migration_probability hd hm0 hm1 i).2)
      (uniformWithin n) (uniform_within_normalized hn) x.1

/-- Affine update on the identity probabilities conditional on two distinct copies. -/
noncomputable def classStep (n : D → ℕ) (a : D → D → ℝ) (F : D → D → ℝ)
    (i j : D) : ℝ :=
  ∑ u, ∑ v, a i u * a j v * (sourceCoincidence n u v + (1 - sourceCoincidence n u v) * F u v)

private theorem expect_pair_distinct {I : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (K : ParentKernel I) (g : I → A) {x y : I} (hxy : x ≠ y) :
    (forwardChain K).expect (fun h => founderAgreement h (x,y)) g =
      ∑ p, ∑ q, K.mass x p * K.mass y q * founderAgreement g (p,q) := by
  let f : A × A → ℝ := fun z => if z.1 = z.2 then 1 else 0
  have h := (pedigree_duality (A := A) K f).expectN_eq 1 g (x,y)
  simp only [FinChain.expectN_one] at h
  change (forwardChain K).expect (fun roster => founderAgreement roster (x,y)) g =
    (backwardChain K).expect (founderAgreement g) (x,y) at h
  rw [h, FinChain.expect_apply, Fintype.sum_prod_type]
  simp only [backward_distinct_row K hxy]

/-- The source-class recurrence from a full haploid Wright–Fisher draw.
The two sampled newborn positions are distinct. Their parents may coincide. -/
theorem haploid_island_ibd_step [Fintype A] {n : D → ℕ} (hn : ∀ u, 0 < n u)
    (hd : 2 ≤ Fintype.card D) (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (g : Slot n → A) {x y : Slot n} (hxy : x ≠ y) :
    (forwardChain (islandParentKernel n hn hd m hm0 hm1)).expect
      (fun roster => founderAgreement roster (x,y)) g =
      classStep n (symmetricMigration m) (distinctSourceIbd g) x.1 y.1 := by
  rw [expect_pair_distinct _ _ hxy]
  exact resized_island_recursion hn m g x y

/-- Exact class update at any generation of the neutral finite structured pedigree. -/
theorem structured_island_ibd_generations [Fintype A] {n : D → ℕ} (hn : ∀ u, 0 < n u)
    (hd : 2 ≤ Fintype.card D) (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (g : Slot n → A) (t : ℕ) {x y : Slot n} (hxy : x ≠ y) :
    let C := forwardChain (A := A) (islandParentKernel n hn hd m hm0 hm1)
    C.expectN (t+1) (fun roster => founderAgreement roster (x,y)) g =
      classStep n (symmetricMigration m)
        (fun u v => C.expectN t (fun roster => distinctSourceIbd roster u v) g) x.1 y.1 := by
  let a : D → D → ℝ := symmetricMigration m
  let C := forwardChain (A := A) (islandParentKernel n hn hd m hm0 hm1)
  change C.expectN (t+1) (fun roster => founderAgreement roster (x,y)) g =
    classStep n a (fun u v => C.expectN t (fun roster => distinctSourceIbd roster u v) g) x.1 y.1
  have hstep : C.expect (fun roster => founderAgreement roster (x,y)) =
      fun roster => classStep n a (distinctSourceIbd roster) x.1 y.1 :=
    funext fun roster => haploid_island_ibd_step hn hd m hm0 hm1 roster hxy
  rw [FinChain.expectN_succ', hstep, FinChain.expectN_apply]
  simp only [classStep, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  let c := sourceCoincidence n u v
  let w := a x.1 u * a y.1 v
  let f := fun roster : Slot n → A => distinctSourceIbd roster u v
  change (∑ roster, C.stepN t g roster * (w * (c + (1-c) * f roster))) =
    w * (c + (1-c) * C.expectN t f g)
  simp_rw [mul_left_comm _ w]
  rw [← mul_sum]
  congr 1
  simp_rw [mul_add, mul_left_comm _ (1-c)]
  rw [sum_add_distrib, ← sum_mul, C.stepN_row_sum, one_mul, ← mul_sum, ← FinChain.expectN_apply]

/-- Two independently traced copies can merge directly even from different demes. -/
theorem one_generation_merge_probability {n : D → ℕ} (hn : ∀ u, 0 < n u)
    (hd : 2 ≤ Fintype.card D) (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    {x y : Slot n} (hxy : x ≠ y) :
    (backwardChain (islandParentKernel n hn hd m hm0 hm1)).expect
      (fun pq => if pq.1 = pq.2 then 1 else 0) (x,y) =
      ∑ u, symmetricMigration m x.1 u * symmetricMigration m y.1 u / (n u : ℝ) := by
  rw [FinChain.expect_apply, Fintype.sum_prod_type]
  simp only [backward_distinct_row _ hxy, mul_ite, mul_one, mul_zero, sum_ite_eq,
    mem_univ, ite_true]
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun u _ => ?_
  simp only [islandParentKernel, parentMass, uniformWithin, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hnu : (n u : ℝ) ≠ 0 := by exact_mod_cast (hn u).ne'
  field_simp

/-- Global founder identity for a sample uniform over ordered distinct positions. -/
noncomputable def globalRosterIbd {n : D → ℕ} (g : Slot n → A) : ℝ :=
  (∑ z : DistinctPair n, founderAgreement g z.val) / Fintype.card (DistinctPair n)

/-- The unconditioned identity is the distinct-position average of the class update. -/
theorem global_island_ibd_generations [Fintype A] {n : D → ℕ} (hn : ∀ u, 0 < n u)
    (hd : 2 ≤ Fintype.card D) (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (g : Slot n → A) (t : ℕ) :
    let C := forwardChain (A := A) (islandParentKernel n hn hd m hm0 hm1)
    let F := fun u v => C.expectN t (fun roster => distinctSourceIbd roster u v) g
    C.expectN (t+1) globalRosterIbd g =
      (∑ z : DistinctPair n, classStep n (symmetricMigration m) F z.val.1.1 z.val.2.1) /
        Fintype.card (DistinctPair n) := by
  let C := forwardChain (A := A) (islandParentKernel n hn hd m hm0 hm1)
  let F := fun u v => C.expectN t (fun roster => distinctSourceIbd roster u v) g
  change C.expectN (t+1) globalRosterIbd g =
    (∑ z : DistinctPair n, classStep n (symmetricMigration m) F z.val.1.1 z.val.2.1) /
      Fintype.card (DistinctPair n)
  simp only [FinChain.expectN_apply, globalRosterIbd, ← mul_div_assoc]
  rw [← sum_div]
  congr 1
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [← FinChain.expectN_apply]
  exact structured_island_ibd_generations hn hd m hm0 hm1 g t z.property

end Island
end Rhone.Coalescent.WrightFisherIslandIbd
