/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.StationaryLaw
public import Mathlib.Data.Fintype.Powerset

/-! # Stationary samples of a finite haploid Wright–Fisher island -/

@[expose] public section
namespace Rhone.Statistics.WrightFisherIslandEwens

open Finset Matrix Rhone.MarkovChain

abbrev Site := Fin 6
abbrev Sample := Finset Site
abbrev Birth := Option Site
abbrev Event := Site → Birth
abbrev Roster := Site → Site

/-- The three sites of each deme have consecutive indices. -/
def sameDeme (i j : Site) : Bool := decide (i.val / 3 = j.val / 3)

/-- A mutation has probability one tenth. An unmutated offspring chooses
its parental deme with probabilities three quarters and one quarter,
then chooses one of its three physical parents uniformly. -/
def birthWeight (i : Site) : Birth → ℚ
  | none => 1 / 10
  | some j => if sameDeme i j then 9 / 40 else 3 / 40

theorem birthWeight_nonneg (i : Site) (b : Birth) : 0 ≤ birthWeight i b := by
  cases b with
  | none => norm_num [birthWeight]
  | some j =>
    change 0 ≤ (if sameDeme i j then 9 / 40 else 3 / 40 : ℚ)
    split <;> norm_num

theorem birthWeight_sum (i : Site) : ∑ b : Birth, birthWeight i b = 1 := by
  revert i
  decide +kernel

/-- All offspring choose independently and use the same old generation. -/
def weight (e : Event) : ℚ := ∏ i, birthWeight i (e i)

theorem weight_nonneg (e : Event) : 0 ≤ weight e :=
  prod_nonneg fun i _ => birthWeight_nonneg i (e i)

theorem weight_sum : ∑ e : Event, weight e = 1 := by
  unfold weight
  rw [← Fintype.prod_sum (fun i b => birthWeight i b)]
  simp only [birthWeight_sum, prod_const_one]

/-- Tags separate new mutants from inherited alleles and distinguish
simultaneous mutants by their physical positions. -/
def childLabel (z : Roster) (e : Event) (i : Site) : Site ⊕ Site :=
  (e i).elim (.inr i) fun j => .inl (z j)

def matching (a : Site → Site ⊕ Site) (i : Site) : Finset Site :=
  univ.filter fun j => a j = a i

theorem matching_nonempty (a : Site → Site ⊕ Site) (i : Site) :
    (matching a i).Nonempty :=
  ⟨i, by simp [matching]⟩

/-- Recode each allele by its least occupied site. Roster equality patterns
represent the entire partition space, with no bound on distinct extant types
other than the six physical positions. -/
def nextRoster (e : Event) (z : Roster) (i : Site) : Site :=
  (matching (childLabel z e) i).min' (matching_nonempty _ _)

theorem nextRoster_eq_iff (e : Event) (z : Roster) (i j : Site) :
    nextRoster e z i = nextRoster e z j ↔ childLabel z e i = childLabel z e j := by
  constructor
  · intro h
    have member (k : Site) : childLabel z e (nextRoster e z k) = childLabel z e k := by
      have hmem := min'_mem (matching (childLabel z e) k) (matching_nonempty _ _)
      simpa only [nextRoster, matching, mem_filter, mem_univ, true_and] using hmem
    exact (member i).symm.trans ((congrArg (childLabel z e) h).trans (member j))
  · intro h
    have hm : matching (childLabel z e) i = matching (childLabel z e) j := by
      simp [matching, h]
    unfold nextRoster
    congr 1


noncomputable def chain : FinChain Roster where
  P z y := ∑ e : Event, if nextRoster e z = y then (weight e : ℝ) else 0
  nonneg z y := sum_nonneg fun e _ => by
    split
    · exact_mod_cast weight_nonneg e
    · rfl
  row_sum z := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, mem_univ, ite_true]
    exact_mod_cast weight_sum

theorem chain_exists_stationary :
    ∃ π : Roster → ℝ, (∀ z, 0 ≤ π z) ∧ (∑ z, π z = 1) ∧ π ᵥ* chain.P = π :=
  chain.exists_stationary_probability

theorem event_expectation (z : Roster) (f : Roster → ℝ) :
    chain.expect f z = ∑ e : Event, (weight e : ℝ) * f (nextRoster e z) := by
  rw [FinChain.expect_apply]
  change (∑ y, (∑ e : Event, if nextRoster e z = y then (weight e : ℝ) else 0) * f y) = _
  simp_rw [sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, mem_univ, ite_true]

/-- Retain only independent birth choices at the sampled physical sites. -/
def sampleWeight (s : Sample) (e : s → Birth) : ℚ :=
  ∏ i : s, birthWeight i (e i)

private theorem marginal (s : Sample) (f : (s → Birth) → ℝ) :
    (∑ e : Event, (weight e : ℝ) * f (fun i => e i)) =
      ∑ e : s → Birth, (sampleWeight s e : ℝ) * f e := by
  let E := Equiv.piEquivPiSubtypeProd (· ∈ s) (fun _ => Birth)
  rw [← Equiv.sum_comp E.symm, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  have hcomp :
      (∑ b : { i : Site // i ∉ s } → Birth, ∏ i : { i : Site // i ∉ s },
          (birthWeight i (b i) : ℝ)) = 1 := by
    rw [← Fintype.prod_sum (fun (i : { i : Site // i ∉ s }) b => (birthWeight i b : ℝ))]
    have h (i : Site) : ∑ b : Birth, (birthWeight i b : ℝ) = 1 := by
      exact_mod_cast birthWeight_sum i
    simp only [h, prod_const_one]
  have he (b : { i : Site // i ∉ s } → Birth) :
      (weight (E.symm (a, b)) : ℝ) * f (fun i : s => E.symm (a, b) i) =
        ((sampleWeight s a : ℝ) * f a) *
          ∏ i : { i : Site // i ∉ s }, (birthWeight i (b i) : ℝ) := by
    have h₁ (i : s) : E.symm (a, b) i = a i := by
      simp [E, i.property]
    have h₂ (i : { i : Site // i ∉ s }) : E.symm (a, b) i = b i := by
      simp [E, i.property]
    unfold weight sampleWeight
    push_cast
    have hsplit (g : Site → ℝ) :
        ((∏ i : s, g i) * ∏ i : { i : Site // i ∉ s }, g i) = ∏ i, g i := by
      rw [prod_coe_sort, ← Finset.prod_subtype sᶜ (fun i => by simp)]
      exact prod_mul_prod_compl s g
    rw [← hsplit (fun i => (birthWeight i (E.symm (a, b) i) : ℝ))]
    simp only [h₁, h₂]
    ring
  simp_rw [he, ← mul_sum, hcomp, mul_one]

/-- A mutant at an active site rules out agreement while two or more
lineages are present. Otherwise all lineages move to their physical parents,
merging immediately when parent sites coincide. -/
def trace (s : Sample) (e : s → Birth) : Option Sample :=
  if s.card ≤ 1 then some s
  else if ∃ i : s, e i = none then none
  else some (univ.image fun i : s => (e i).getD 0)

def Agree (z : Roster) (s : Sample) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, z i = z j

local instance (z : Roster) (s : Sample) : Decidable (Agree z s) :=
  by unfold Agree; infer_instance

theorem agree_of_small (z : Roster) (s : Sample) (hs : s.card ≤ 1) :
    Agree z s := fun i hi j hj => congrArg z (Finset.card_le_one.mp hs i hi j hj)

theorem agree_event (z : Roster) (s : Sample) (e : Event) :
    Agree (nextRoster e z) s ↔ (trace s (fun i => e i)).elim False (Agree z) := by
  by_cases hs : s.card ≤ 1
  · simp only [trace, ite_eq_left hs, Option.elim_some]
    exact ⟨fun _ => agree_of_small _ _ hs, fun _ => agree_of_small _ _ hs⟩
  · by_cases hm : ∃ i : s, e i = none
    · obtain ⟨i, hi⟩ := hm
      simp only [trace, ite_eq_right hs, ite_eq_left (show ∃ i : s, e i = none from ⟨i, hi⟩),
        Option.elim_none, iff_false]
      intro h
      obtain ⟨j, hj, hne⟩ := Finset.exists_mem_ne (by omega : 1 < s.card) i.val
      have he := (nextRoster_eq_iff _ _ _ _).mp (h i i.property j hj)
      rw [childLabel, hi] at he
      cases hj' : e j with
      | none => exact hne (by simpa [childLabel, hj'] using he.symm)
      | some p => simp [childLabel, hj'] at he
    · simp only [trace, ite_eq_right hs, ite_eq_right hm, Option.elim_some]
      have he (i : s) : childLabel z e i = .inl (z ((e i).getD 0)) := by
        cases hi : e i with
        | none => exact (hm ⟨i, hi⟩).elim
        | some p => simp [childLabel, hi]
      constructor
      · intro h i hi j hj
        obtain ⟨a, _, rfl⟩ := mem_image.mp hi
        obtain ⟨b, _, rfl⟩ := mem_image.mp hj
        have hab := (nextRoster_eq_iff _ _ _ _).mp (h a a.property b b.property)
        simpa only [he, Sum.inl.injEq] using hab
      · intro h i hi j hj
        rw [nextRoster_eq_iff, he (⟨i, hi⟩ : s), he (⟨j, hj⟩ : s), Sum.inl.injEq]
        exact h _ (mem_image_of_mem _ (mem_univ (⟨i, hi⟩ : s))) _
          (mem_image_of_mem _ (mem_univ (⟨j, hj⟩ : s)))

noncomputable def indicator (z : Roster) (s : Option Sample) : ℝ :=
  s.elim 0 fun active => if Agree z active then 1 else 0

theorem indicator_event (z : Roster) (e : Event) (s : Sample) :
    indicator (nextRoster e z) (some s) = indicator z (trace s (fun i => e i)) := by
  have he := agree_event z s e
  cases ht : trace s (fun i => e i) with
  | none =>
    rw [ht] at he
    exact ite_eq_right he.mp
  | some active =>
    rw [ht] at he
    change (if Agree (nextRoster e z) s then 1 else 0) = if Agree z active then 1 else 0
    by_cases ha : Agree z active <;> simp [he, ha]

private theorem stationary_expectation (π f : Roster → ℝ) (hπ : π ᵥ* chain.P = π) :
    (∑ z, π z * chain.expect f z) = ∑ y, π y * f y := by
  simp only [FinChain.expect_apply, mul_sum, ← mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [← sum_mul]
  exact congrArg (· * f y) (congrFun hπ y)

noncomputable def equilibriumAgreement (π : Roster → ℝ) (s : Option Sample) : ℝ :=
  ∑ z, π z * indicator z s

theorem equilibrium_recursion (π : Roster → ℝ) (hπ : π ᵥ* chain.P = π) (s : Sample) :
    equilibriumAgreement π (some s) =
      ∑ e : s → Birth, (sampleWeight s e : ℝ) * equilibriumAgreement π (trace s e) := by
  calc
    _ = ∑ z, π z * chain.expect (fun y => indicator y (some s)) z :=
      (stationary_expectation _ _ hπ).symm
    _ = _ := by
      have hstep (z : Roster) :
          chain.expect (fun y => indicator y (some s)) z =
            ∑ e : s → Birth, (sampleWeight s e : ℝ) * indicator z (trace s e) := by
        rw [event_expectation]
        simp_rw [indicator_event]
        exact marginal s (fun e : s → Birth => indicator z (trace s e))
      simp only [hstep, equilibriumAgreement, mul_sum]
      rw [Finset.sum_comm]
      congr 1
      ext e
      congr 1
      ext z
      ring

theorem trace_card_le (s : Sample) (e : s → Birth) (t : Sample)
    (h : trace s e = some t) : t.card ≤ s.card := by
  unfold trace at h
  split at h
  · cases h
    rfl
  · split at h
    · contradiction
    · cases h
      exact card_image_le.trans_eq (by simp)

def agreement (s : Sample) : ℚ :=
  match s.card with
  | 0 | 1 => 1
  | 2 => if (s.filter (fun i => i.val < 3)).card = 1 then 2025 / 5312 else 4563 / 10624
  | 3 => if (s.filter (fun i => i.val < 3)).card ∈ ({0, 3} : Finset ℕ)
         then 1526283567 / 5884984192 else 1336919175 / 5884984192
  | _ => 0

private def birthNumerator (i : Site) : Birth → ℕ
  | none => 4
  | some j => if sameDeme i j then 9 else 3

private theorem birthWeight_eq_count (i : Site) (b : Birth) :
    birthWeight i b = (birthNumerator i b : ℚ) / 40 := by
  revert i b
  decide +kernel

private def agreementNumerator (s : Sample) : ℕ :=
  match s.card with
  | 0 | 1 => 5884984192
  | 2 => if (s.filter (fun i => i.val < 3)).card = 1 then 2243428650 else 2527596279
  | 3 => if (s.filter (fun i => i.val < 3)).card ∈ ({0, 3} : Finset ℕ)
         then 1526283567 else 1336919175
  | _ => 0

private theorem agreement_eq_count (s : Sample) :
    agreement s = (agreementNumerator s : ℚ) / 5884984192 := by
  revert s
  decide +kernel

private def agreementCount (s : Sample) (e : s → Birth) : ℕ :=
  (∏ i : s, birthNumerator i (e i)) * (trace s e).elim 0 agreementNumerator

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
/-- Exact integer certificate after clearing the common birth and observation
denominators. -/
private theorem agreementCount_recursion_by_membership (left right : Bool) (s : Sample)
    (hs : s.card ≤ 3) (hl : decide ((0 : Site) ∈ s) = left)
    (hr : decide ((3 : Site) ∈ s) = right) :
    40 ^ s.card * agreementNumerator s = ∑ e : s → Birth, agreementCount s e := by
  cases left <;> cases right <;> revert s <;> decide +kernel

theorem agreement_recursion (s : Sample) (hs : s.card ≤ 3) :
    agreement s = ∑ e : s → Birth, sampleWeight s e * ((trace s e).elim 0 agreement) := by
  have he (e : s → Birth) :
      sampleWeight s e * ((trace s e).elim 0 agreement) =
        (agreementCount s e : ℚ) / (40 ^ s.card * 5884984192) := by
    have ht : (trace s e).elim 0 agreement =
        ((trace s e).elim 0 agreementNumerator : ℕ) / (5884984192 : ℚ) := by
      cases h : trace s e with
      | none => simp
      | some t => exact agreement_eq_count t
    rw [ht]
    unfold sampleWeight agreementCount
    simp_rw [birthWeight_eq_count, prod_div_distrib, prod_const, card_univ, Fintype.card_coe,
      Nat.cast_mul, Nat.cast_prod]
    rw [div_mul_div_comm]
  simp_rw [he]
  rw [← sum_div, ← Nat.cast_sum,
    ← agreementCount_recursion_by_membership _ _ s hs rfl rfl, agreement_eq_count]
  push_cast
  have h : (40 : ℚ) ^ s.card ≠ 0 := by positivity
  field_simp

private theorem sampleWeight_nonneg (s : Sample) (e : s → Birth) :
    0 ≤ sampleWeight s e :=
  prod_nonneg fun i _ => birthWeight_nonneg i (e i)

private theorem sampleWeight_sum (s : Sample) : ∑ e : s → Birth, sampleWeight s e = 1 := by
  unfold sampleWeight
  rw [← Fintype.prod_sum (fun (i : s) b => birthWeight i b)]
  simp only [birthWeight_sum, prod_const_one]

private theorem agreeValue_small (s : Sample) (hs : s.card ≤ 1) :
    agreement s = 1 := by
  unfold agreement
  have h : s.card = 0 ∨ s.card = 1 := by omega
  rcases h with h | h <;> simp [h]

/-- Any normalized stationary roster law gives the same sample agreement.
Uniqueness follows from the positive one-step mutation chance at an active
sample position, which sends the discrepancy to zero. -/
theorem equilibriumAgreement_eq (π : Roster → ℝ) (hπ : π ᵥ* chain.P = π)
    (hsum : ∑ z, π z = 1) (s : Sample) (hs : s.card ≤ 3) :
    equilibriumAgreement π (some s) = (agreement s : ℝ) := by
  let gap : Option Sample → ℝ :=
    fun active => equilibriumAgreement π active - (active.elim 0 agreement : ℚ)
  have hgap_none : gap none = 0 := by simp [gap, equilibriumAgreement, indicator]
  have hgap_small (t : Sample) (ht : t.card ≤ 1) : gap (some t) = 0 := by
    simp only [gap, Option.elim_some, agreeValue_small t ht, Rat.cast_one, equilibriumAgreement,
      indicator, ite_eq_left (agree_of_small _ t ht), mul_one, hsum, sub_self]
  have hrec (t : Sample) (ht : t.card ≤ 3) :
      gap (some t) = ∑ e : t → Birth, (sampleWeight t e : ℝ) * gap (trace t e) := by
    have hcast : (agreement t : ℝ) =
        ∑ e : t → Birth,
          (sampleWeight t e : ℝ) * (Option.elim (trace t e) (0 : ℚ) agreement : ℚ) := by
      exact_mod_cast agreement_recursion t ht
    simp only [gap, Option.elim_some, mul_sub, sum_sub_distrib]
    rw [← hcast, ← equilibrium_recursion π hπ]
  let domain := (univ : Finset Sample).filter fun t => t.card ≤ 3
  have hdomain : domain.Nonempty := ⟨∅, by simp [domain]⟩
  obtain ⟨q, hq, hmax⟩ := exists_max_image domain (fun t => |gap (some t)|) hdomain
  have hqcard : q.card ≤ 3 := (mem_filter.mp hq).2
  set M : ℝ := |gap (some q)| with hm
  have hM : 0 ≤ M := abs_nonneg _
  have hbound (e : q → Birth) : |gap (trace q e)| ≤ M := by
    cases ht : trace q e with
    | none => simpa only [hgap_none, abs_zero] using hM
    | some t =>
      exact hmax t (mem_filter.mpr ⟨mem_univ _, (trace_card_le q e t ht).trans hqcard⟩)
  have hzero : M = 0 := by
    by_cases hsmall : q.card ≤ 1
    · rw [hm, hgap_small q hsmall, abs_zero]
    · obtain ⟨d, hd⟩ := card_pos.mp (show 0 < q.card by omega)
      let fatal : q → Birth := fun _ => none
      have hkill : trace q fatal = none := by
        unfold trace
        rw [ite_eq_right hsmall, ite_eq_left (show ∃ i : q, fatal i = none from ⟨⟨d, hd⟩, rfl⟩)]
      have hfatal : 0 < (sampleWeight q fatal : ℝ) := by
        have hp : 0 < sampleWeight q fatal := prod_pos fun i _ => by
          norm_num [fatal, birthWeight]
        exact_mod_cast hp
      have hnorm : ∑ e : q → Birth, (sampleWeight q e : ℝ) = 1 := by
        exact_mod_cast sampleWeight_sum q
      have hrest : ∑ e ∈ (univ : Finset (q → Birth)).erase fatal, (sampleWeight q e : ℝ) =
          1 - (sampleWeight q fatal : ℝ) := by
        have he := sum_erase_add (univ : Finset (q → Birth)) (fun e => (sampleWeight q e : ℝ))
          (mem_univ fatal)
        rw [hnorm] at he
        linarith
      have hcontract : M ≤ (1 - (sampleWeight q fatal : ℝ)) * M := calc
        M = |∑ e : q → Birth, (sampleWeight q e : ℝ) * gap (trace q e)| := by
          rw [← hrec q hqcard, hm]
        _ ≤ ∑ e : q → Birth, (sampleWeight q e : ℝ) * |gap (trace q e)| := by
          have hw (e : q → Birth) : 0 ≤ (sampleWeight q e : ℝ) := by
            exact_mod_cast sampleWeight_nonneg q e
          have h := abs_sum_le_sum_abs
            (fun e : q → Birth => (sampleWeight q e : ℝ) * gap (trace q e)) univ
          simp_rw [abs_mul, abs_of_nonneg (hw _)] at h
          exact h
        _ = ∑ e ∈ (univ : Finset (q → Birth)).erase fatal,
            (sampleWeight q e : ℝ) * |gap (trace q e)| := by
          symm
          simpa only [hkill, hgap_none, abs_zero, mul_zero, add_zero] using
            sum_erase_add (univ : Finset (q → Birth))
              (fun e => (sampleWeight q e : ℝ) * |gap (trace q e)|) (mem_univ fatal)
        _ ≤ ∑ e ∈ (univ : Finset (q → Birth)).erase fatal, (sampleWeight q e : ℝ) * M :=
          sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hbound e)
            (by exact_mod_cast sampleWeight_nonneg q e)
        _ = (1 - (sampleWeight q fatal : ℝ)) * M := by rw [← sum_mul, hrest]
      by_contra hne
      have hp : 0 < (sampleWeight q fatal : ℝ) * M :=
        mul_pos hfatal (lt_of_le_of_ne hM (Ne.symm hne))
      nlinarith [hcontract]
  have hle := hmax s (mem_filter.mpr ⟨mem_univ _, hs⟩)
  change |gap (some s)| ≤ M at hle
  rw [hzero, abs_nonpos_iff] at hle
  exact sub_eq_zero.mp hle


noncomputable def uniformAgreement (π : Roster → ℝ) (size : ℕ) : ℝ :=
  (∑ s ∈ (univ : Sample).powersetCard size, equilibriumAgreement π (some s)) /
    ((univ : Sample).powersetCard size).card

private def uniformCandidate (size : ℕ) : ℚ :=
  (∑ s ∈ (univ : Sample).powersetCard size, agreement s) /
    ((univ : Sample).powersetCard size).card

private theorem uniformAgreement_eq (π : Roster → ℝ) (hπ : π ᵥ* chain.P = π)
    (hsum : ∑ z, π z = 1) (size : ℕ) (hn : size ≤ 3) :
    uniformAgreement π size = (uniformCandidate size : ℝ) := by
  unfold uniformAgreement uniformCandidate
  push_cast
  congr 1
  exact sum_congr rfl (fun s hs =>
    equilibriumAgreement_eq π hπ hsum s ((mem_powersetCard.mp hs).2 ▸ hn))

set_option maxRecDepth 10000 in
theorem uniform_pair (π : Roster → ℝ) (hπ : π ᵥ* chain.P = π) (hsum : ∑ z, π z = 1) :
    uniformAgreement π 2 = 5319 / 13280 := by
  rw [uniformAgreement_eq π hπ hsum 2 (by decide)]
  have h : uniformCandidate 2 = 5319 / 13280 := by decide +kernel
  rw [h]
  norm_num

set_option maxRecDepth 10000 in
theorem uniform_triple (π : Roster → ℝ) (hπ : π ᵥ* chain.P = π) (hsum : ∑ z, π z = 1) :
    uniformAgreement π 3 = 6779278071 / 29424920960 := by
  rw [uniformAgreement_eq π hπ hsum 3 (by decide)]
  have h : uniformCandidate 3 = 6779278071 / 29424920960 := by decide +kernel
  rw [h]
  norm_num

theorem same_split_pair (π : Roster → ℝ) (hπ : π ᵥ* chain.P = π) (hsum : ∑ z, π z = 1) :
    equilibriumAgreement π (some ({0, 1} : Sample)) = 4563 / 10624 ∧
    equilibriumAgreement π (some ({0, 3} : Sample)) = 2025 / 5312 := by
  constructor
  · rw [equilibriumAgreement_eq π hπ hsum _ (by decide)]
    have h : agreement ({0, 1} : Sample) = 4563 / 10624 := by decide +kernel
    rw [h]
    norm_num
  · rw [equilibriumAgreement_eq π hπ hsum _ (by decide)]
    have h : agreement ({0, 3} : Sample) = 2025 / 5312 := by decide +kernel
    rw [h]
    norm_num

/-- Uniform samples from the whole population contradict the one-parameter
Ewens law already at sample sizes two and three. -/
theorem no_common_ewens_parameter (π : Roster → ℝ) (hπ : π ᵥ* chain.P = π)
    (hsum : ∑ z, π z = 1) :
    ¬ ∃ θ : ℝ, 0 ≤ θ ∧ uniformAgreement π 2 = 1 / (1 + θ) ∧
      uniformAgreement π 3 = 1 / (1 + θ) * (2 / (2 + θ)) := by
  rw [uniform_pair π hπ hsum, uniform_triple π hπ hsum]
  rintro ⟨θ, hθ, h₂, h₃⟩
  have h1 : 1 + θ ≠ 0 := by positivity
  have h2 : 2 + θ ≠ 0 := by positivity
  have h3 : 1 + 1 / (1 + θ) ≠ 0 := by positivity
  have hEwens : 1 / (1 + θ) * (2 / (2 + θ)) =
      2 * (1 / (1 + θ)) ^ 2 / (1 + 1 / (1 + θ)) := by
    field_simp
    ring
  rw [hEwens, ← h₂] at h₃
  norm_num at h₃

theorem exists_stationary_counterexample :
    ∃ π : Roster → ℝ, (∀ z, 0 ≤ π z) ∧ (∑ z, π z = 1) ∧ π ᵥ* chain.P = π ∧
      ¬ ∃ θ : ℝ, 0 ≤ θ ∧ uniformAgreement π 2 = 1 / (1 + θ) ∧
        uniformAgreement π 3 = 1 / (1 + θ) * (2 / (2 + θ)) := by
  obtain ⟨π, hnonneg, hsum, hstationary⟩ := chain_exists_stationary
  exact ⟨π, hnonneg, hsum, hstationary, no_common_ewens_parameter π hstationary hsum⟩

end Rhone.Statistics.WrightFisherIslandEwens
