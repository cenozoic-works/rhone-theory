/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.EwensLabelRecursion
public import Rhone.Statistics.EwensLabellingSum
public import Rhone.Statistics.AllelicPartitionEwens
public import Rhone.Statistics.SamplingFormulas.MoranEwensStationary
public import Rhone.MarkovChain.Hitting
public import Rhone.MarkovChain.StationaryLaw

/-! # Actual Moran parent, death, and mutation events for labelled Ewens constraints -/

@[expose] public section
noncomputable section

namespace Rhone.Statistics.MoranEwensGenealogy

open Finset

variable {N : ℕ} {κ : Type*} [DecidableEq κ]

abbrev Constraints (N : ℕ) (κ : Type*) := Fin N → Finset κ

/-- Backward replacement at the death position, with self-parenting a null event. -/
def copyEvent (ℓ : Constraints N κ) (parent death : Fin N) : Constraints N κ :=
  if death = parent then ℓ else mergeLabels ℓ parent death

/-- A fresh allele satisfies the tracked pattern exactly when the occupied labels
at its position can be assigned one new type, disjoint from every other position. -/
def mutationEvent (ℓ : Constraints N κ) (death : Fin N) : Option (Constraints N κ) :=
  if labelFull univ ℓ death then some (Function.update ℓ death ∅) else none

/-- The probability-weighted cost after one physical event. In an unmutated
event, both parent and death are independent uniform draws over all positions.
In a mutation event, the parent draw sums out. -/
def eventExpectation (u : ℝ) (f : Constraints N κ → ℝ) (ℓ : Constraints N κ) : ℝ :=
  (1 - u) / (N : ℝ)^2 * (∑ p : Fin N, ∑ d : Fin N, f (copyEvent ℓ p d)) +
    u / (N : ℝ) * ∑ d : Fin N, (mutationEvent ℓ d).elim 0 f

private theorem sum_copyEvent (f : Constraints N κ → ℝ) (ℓ : Constraints N κ) :
    (∑ p : Fin N, ∑ d : Fin N, f (copyEvent ℓ p d)) =
      (N : ℝ) * f ℓ + ∑ p : Fin N, ∑ d ∈ univ.erase p, f (mergeLabels ℓ p d) := by
  have hrow (p : Fin N) :
      (∑ d : Fin N, f (copyEvent ℓ p d)) =
        f ℓ + ∑ d ∈ univ.erase p, f (mergeLabels ℓ p d) := by
    rw [← Finset.add_sum_erase univ _ (mem_univ p)]
    simp only [copyEvent, ↓reduceIte]
    congr 1
    apply Finset.sum_congr rfl
    intro d hd
    rw [ite_eq_right (mem_erase.mp hd).1]
  simp_rw [hrow, sum_add_distrib]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

private theorem sum_mutationEvent (f : Constraints N κ → ℝ) (ℓ : Constraints N κ) :
    (∑ d : Fin N, (mutationEvent ℓ d).elim 0 f) =
      ∑ d ∈ univ.filter (labelFull univ ℓ), f (Function.update ℓ d ∅) := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d _
  unfold mutationEvent
  split <;> rfl

/-- The Ewens configuration weight is harmonic for the actual finite
Moran event, including self-parenting at every physical population position. -/
theorem cfgWeight_eventExpectation (hN : 0 < N) {u : ℝ} (hu : 0 < u) (hu' : u < 1)
    (ℓ : Constraints N κ) :
    let θ := (N : ℝ) * u / (1 - u)
    eventExpectation u (cfgWeight θ univ) ℓ = cfgWeight θ univ ℓ := by
  dsimp only
  let θ := (N : ℝ) * u / (1 - u)
  have hθ : 0 < θ := div_pos (mul_pos (Nat.cast_pos.mpr hN) hu) (sub_pos.mpr hu')
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hu0 : 1 - u ≠ 0 := (sub_pos.mpr hu').ne'
  have hrec := cfgWeight_recursion hθ (univ : Finset (Fin N)) ℓ
  simp only [card_univ, Fintype.card_fin] at hrec
  change eventExpectation u (cfgWeight θ univ) ℓ = _
  rw [eventExpectation, sum_copyEvent, sum_mutationEvent]
  have hfactor : u / (N : ℝ) = (1 - u) / (N : ℝ)^2 * θ := by
    dsimp [θ]
    field_simp
  rw [hfactor, mul_add, mul_assoc, add_assoc, ← mul_add, ← hrec]
  dsimp [θ]
  field_simp
  ring


/-- An event records either a parent/death pair or a mutation death position.
Parent positions in mutation events have been summed out. -/
abbrev Event (N : ℕ) := (Fin N × Fin N) ⊕ Fin N

def eventState (e : Event N) (s : Option (Constraints N κ)) : Option (Constraints N κ) :=
  s.bind fun ℓ => e.elim (fun q => some (copyEvent ℓ q.1 q.2)) (mutationEvent ℓ)

def eventWeight (u : ℝ) : Event N → ℝ :=
  Sum.elim (fun _ => (1 - u) / (N : ℝ)^2) (fun _ => u / (N : ℝ))

private theorem eventWeight_nonneg {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (e : Event N) :
    0 ≤ eventWeight u e := by
  cases e with
  | inl e => exact div_nonneg (sub_nonneg.mpr hu') (sq_nonneg _)
  | inr d => exact div_nonneg hu (Nat.cast_nonneg _)

private theorem sum_eventWeight (hN : 0 < N) (u : ℝ) :
    ∑ e : Event N, eventWeight u e = 1 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp only [Fintype.sum_sum_type, eventWeight, Sum.elim_inl, Sum.elim_inr,
    sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  field_simp
  ring

def eventChain {S : Type*} [Fintype S] [DecidableEq S] (hN : 0 < N) {u : ℝ}
    (hu : 0 ≤ u) (hu' : u ≤ 1)
    (action : Event N → S → S) : Rhone.MarkovChain.FinChain S where
  P x y := ∑ e : Event N, if action e x = y then eventWeight u e else 0
  nonneg x y := sum_nonneg fun e _ => by
    split
    · exact eventWeight_nonneg hu hu' e
    · exact le_rfl
  row_sum x := by
    rw [Finset.sum_comm]
    simpa only [Finset.sum_ite_eq, mem_univ, ite_true] using sum_eventWeight hN u

private theorem eventChain_expect {S : Type*} [Fintype S] [DecidableEq S]
    (hN : 0 < N) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    (action : Event N → S → S) (f : S → ℝ) (x : S) :
    (eventChain hN hu hu' action).expect f x = ∑ e : Event N, eventWeight u e * f (action e x) := by
  rw [Rhone.MarkovChain.FinChain.expect_apply]
  change (∑ y, (∑ e : Event N, if action e x = y then eventWeight u e else 0) * f y) = _
  simp_rw [sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, mem_univ, ite_true]

section Finite
variable [Fintype κ]

/-- Backward constraint chain driven by the actual finite Moran event weights. -/
def chain (hN : 0 < N) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    Rhone.MarkovChain.FinChain (Option (Constraints N κ)) :=
  eventChain hN hu hu' eventState

private theorem chain_expect_event (hN : 0 < N) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    (f : Option (Constraints N κ) → ℝ) (x : Option (Constraints N κ)) :
    (chain hN hu hu').expect f x = ∑ e : Event N, eventWeight u e * f (eventState e x) :=
  eventChain_expect hN hu hu' eventState f x

omit [Fintype κ] in
private theorem eventState_empty (e : Event N) :
    eventState (κ := κ) e (some (fun _ => ∅)) = some (fun _ => ∅) := by
  cases e with
  | inl pd =>
    rcases pd with ⟨p, d⟩
    change some (copyEvent (fun _ => ∅) p d) = _
    simp [copyEvent, mergeLabels]
  | inr d =>
    change mutationEvent (fun _ => ∅) d = _
    simp [mutationEvent, labelFull]

private theorem chain_terminal (hN : 0 < N) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    (chain (κ := κ) hN hu hu').IsAbsorbingSet {none, some (fun _ => ∅)} := by
  intro state hstate
  simp only [mem_insert, mem_singleton] at hstate
  rcases hstate with rfl | rfl
  · change (∑ e : Event N, if eventState (κ := κ) e none = none then _ else _)=1
    simpa only [eventState, Option.bind, ite_true] using sum_eventWeight hN u
  · change (∑ e : Event N, if eventState (κ := κ) e (some (fun _ => ∅)) =
        some (fun _ => ∅) then _ else _) = 1
    simpa only [eventState_empty, ite_true] using sum_eventWeight hN u

private def rank : Option (Constraints N κ) → ℕ :=
  fun s => s.elim 0 (fun ℓ => ∑ d, (ℓ d).card)

private theorem chain_reaches (hN : 0 < N) {u : ℝ} (hu : 0 < u) (hu' : u < 1) :
    (chain (κ := κ) hN hu.le hu'.le).Reaches {none, some (fun _ => ∅)} := by
  apply Rhone.MarkovChain.FinChain.reaches_of_rank _ _ rank
  intro state hs
  cases state with
  | none => simp at hs
  | some ℓ =>
    have hℓ : ℓ ≠ fun _ => ∅ := by
      intro h
      exact hs (by simp [h])
    obtain ⟨d, hd⟩ : ∃ d, ℓ d ≠ ∅ := by
      by_contra! hall
      exact hℓ (funext hall)
    let e : Event N := Sum.inr d
    let next := mutationEvent ℓ d
    refine ⟨next, ?_, ?_⟩
    · have hp : 0 < eventWeight u e := div_pos hu (Nat.cast_pos.mpr hN)
      apply hp.trans_le
      change eventWeight u e ≤
        ∑ e' : Event N, if eventState e' (some ℓ) = next then eventWeight u e' else 0
      calc
        _ = if eventState e (some ℓ) = next then eventWeight u e else 0 := by
          simp [eventState, e, next]
        _ ≤ _ := single_le_sum
          (f := fun a : Event N => if eventState a (some ℓ) = next then eventWeight u a else 0)
          (fun a _ => by
          split
          · exact eventWeight_nonneg hu.le hu'.le a
          · exact le_rfl) (mem_univ e)
    · have hdpos : 0 < (ℓ d).card := card_pos.mpr (nonempty_iff_ne_empty.mpr hd)
      have hr : 0 < rank (some ℓ) := by
        change 0 < ∑ k, (ℓ k).card
        exact hdpos.trans_le (single_le_sum (f := fun k => (ℓ k).card)
          (fun _ _ => Nat.zero_le _) (mem_univ d))
      dsimp [next]
      unfold mutationEvent
      split
      · simp only [rank, Option.elim]
        rw [← add_sum_erase univ _ (mem_univ d), ← add_sum_erase univ _ (mem_univ d),
          Function.update_self, card_empty, zero_add]
        have he : (∑ k ∈ univ.erase d, (Function.update ℓ d ∅ k).card) =
            ∑ k ∈ univ.erase d, (ℓ k).card :=
          sum_congr rfl fun k hk => by rw [Function.update_of_ne (mem_erase.mp hk).1]
        rw [he]
        omega
      · exact hr


private theorem chain_cfgWeight_harmonic (hN : 0 < N) {u : ℝ} (hu : 0 < u) (hu' : u < 1) :
    let θ := (N : ℝ) * u / (1 - u)
    (chain hN hu.le hu'.le).IsHarmonic
      (fun s : Option (Constraints N κ) => s.elim 0 (cfgWeight θ univ)) := by
  let θ := (N : ℝ) * u / (1 - u)
  let weight : Option (Constraints N κ) → ℝ := fun s => s.elim 0 (cfgWeight θ univ)
  change (chain hN hu.le hu'.le).expect weight = weight
  funext state
  rw [chain_expect_event]
  cases state with
  | none => simp [eventState, weight]
  | some ℓ =>
    have hexpect :
        (∑ e : Event N, eventWeight u e * weight (eventState e (some ℓ))) =
          eventExpectation u (cfgWeight θ univ) ℓ := by
      simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, eventWeight,
        Sum.elim_inl, Sum.elim_inr, eventState, Option.bind_some, weight, Option.elim,
        eventExpectation, mul_sum]
    rw [hexpect]
    exact cfgWeight_eventExpectation hN hu hu' ℓ

local instance : MeasurableSpace (Option (Constraints N κ)) := ⊤
local instance : DiscreteMeasurableSpace (Option (Constraints N κ)) := ⟨fun _ => trivial⟩

/-- In the actual finite backward event chain, the probability of eventually
discharging every required label without contradiction is the Ewens weight. -/
theorem successfulConstraints_probability (hN : 0 < N) {u : ℝ} (hu : 0 < u) (hu' : u < 1)
    (ℓ : Constraints N κ) :
    let C := chain hN hu.le hu'.le
    let θ := (N : ℝ) * u / (1 - u)
    (C.pathLaw (some ℓ)).real {path | ∃ t, path t = some (fun _ => ∅)} =
      cfgWeight θ univ ℓ := by
  let θ := (N : ℝ) * u / (1 - u)
  let C := chain (κ := κ) hN hu.le hu'.le
  let A : Finset (Option (Constraints N κ)) := {none, some (fun _ => ∅)}
  let weight : Option (Constraints N κ) → ℝ := fun s => s.elim 0 (cfgWeight θ univ)
  change (C.pathLaw (some ℓ)).real {path | ∃ t, path t = some (fun _ => ∅)} = weight (some ℓ)
  refine Rhone.MarkovChain.FinChain.pathLaw_hit_eq_of_isHarmonic
    (C := C) (A := A) (a := some (fun _ => ∅))
    (chain_terminal hN hu.le hu'.le) (chain_reaches hN hu hu')
    (by simp [A]) (chain_cfgWeight_harmonic hN hu hu') ?_ ?_ _
  · simp [cfgWeight, labelWeight_zero]
  · intro state hs hne
    simp only [A, mem_insert, mem_singleton] at hs
    rcases hs with rfl | h
    · rfl
    · contradiction

end Finite

/-- A forward allelic roster matches a family of labelled sample constraints
when matching labels are exactly the observers of the same allele. -/
def Matches {α : Type*} (types : Fin N → α) (ℓ : Constraints N κ) : Prop :=
  ∀ i j a b, a ∈ ℓ i → b ∈ ℓ j → (types i = types j ↔ a = b)

private def transportLabels (ancestor : Fin N → Fin N) (ℓ : Constraints N κ) :
    Constraints N κ :=
  fun i => univ.biUnion fun j => if ancestor j = i then ℓ j else ∅

private theorem mem_transportLabels (ancestor : Fin N → Fin N) (ℓ : Constraints N κ)
    (i : Fin N) (a : κ) :
    a ∈ transportLabels ancestor ℓ i ↔ ∃ j, ancestor j = i ∧ a ∈ ℓ j := by
  unfold transportLabels
  simp only [Finset.mem_biUnion, mem_univ, true_and]
  constructor
  · rintro ⟨j, hj⟩
    split at hj
    · exact ⟨j, by assumption, hj⟩
    · simp at hj
  · rintro ⟨j, hj, ha⟩
    exact ⟨j, by rwa [ite_eq_left hj]⟩

private theorem matches_transport {α : Type*} (types : Fin N → α)
    (ancestor : Fin N → Fin N) (ℓ : Constraints N κ) :
    Matches (types ∘ ancestor) ℓ ↔ Matches types (transportLabels ancestor ℓ) := by
  constructor
  · intro h i j a b ha hb
    obtain ⟨i', hi, ha'⟩ := (mem_transportLabels ancestor ℓ i a).mp ha
    obtain ⟨j', hj, hb'⟩ := (mem_transportLabels ancestor ℓ j b).mp hb
    simpa only [Function.comp_apply, hi, hj] using h i' j' a b ha' hb'
  · intro h i j a b ha hb
    exact h (ancestor i) (ancestor j) a b
      ((mem_transportLabels ancestor ℓ (ancestor i) a).mpr ⟨i, rfl, ha⟩)
      ((mem_transportLabels ancestor ℓ (ancestor j) b).mpr ⟨j, rfl, hb⟩)

private theorem transportLabels_moran_copy (ℓ : Constraints N κ) (p d : Fin N) :
    transportLabels (fun j => if j = d then p else j) ℓ = copyEvent ℓ p d := by
  funext i
  ext a
  rw [mem_transportLabels]
  by_cases hp : d = p
  · subst p
    have he (j : Fin N) : (if j = d then d else j) = j := by
      by_cases hj : j = d
      · rw [ite_eq_left hj, hj]
      · exact ite_eq_right hj
    simp only [copyEvent, ↓reduceIte, he]
    exact ⟨fun ⟨j, hj, ha⟩ => hj ▸ ha, fun ha => ⟨i, rfl, ha⟩⟩
  · rw [copyEvent, ite_eq_right hp]
    by_cases hi : i = p
    · subst i
      rw [mergeLabels_left, mem_union]
      constructor
      · rintro ⟨j, hj, ha⟩
        by_cases hd : j = d
        · exact Or.inr (hd ▸ ha)
        · rw [ite_eq_right hd] at hj
          exact Or.inl (hj ▸ ha)
      · rintro (ha | ha)
        · exact ⟨p, ite_eq_right (Ne.symm hp), ha⟩
        · exact ⟨d, ite_eq_left rfl, ha⟩
    · by_cases hd : i = d
      · subst i
        rw [mergeLabels_right hp]
        constructor
        · rintro ⟨j, hj, ha⟩
          by_cases h : j = d
          · rw [ite_eq_left h] at hj
            exact (hp hj.symm).elim
          · rw [ite_eq_right h] at hj
            exact (h hj).elim
        · simp
      · rw [mergeLabels_of_ne hi hd]
        constructor
        · rintro ⟨j, hj, ha⟩
          by_cases h : j = d
          · rw [ite_eq_left h] at hj
            exact (hi hj.symm).elim
          · rw [ite_eq_right h] at hj
            exact hj ▸ ha
        · exact fun ha => ⟨i, ite_eq_right hd, ha⟩

/-- The forward copy and the backward relabelling preserve exactly the same
allele-equality constraints, including the null self-parent event. -/
theorem matches_forward_copy {α : Type*} (types : Fin N → α)
    (ℓ : Constraints N κ) (p d : Fin N) :
    Matches (Function.update types d (types p)) ℓ ↔ Matches types (copyEvent ℓ p d) := by
  classical
  have he : Function.update types d (types p) =
      types ∘ fun j => if j = d then p else j := by
    funext j
    by_cases h : j = d
    · subst j
      simp
    · simp [h]
  rw [he, matches_transport, transportLabels_moran_copy]

/-- Forward mutation to a globally fresh allele is equivalent to clearing a
compatible backward label at the mutation position. -/
theorem matches_forward_mutation {α : Type*} (types : Fin N → α) (fresh : α)
    (hfresh : ∀ i, fresh ≠ types i) (ℓ : Constraints N κ) (d : Fin N) :
    Matches (Function.update types d fresh) ℓ ↔
      (mutationEvent ℓ d).elim False (Matches types) := by
  have hdifferent (k : Fin N) (hk : k ≠ d) :
      Function.update types d fresh d ≠ Function.update types d fresh k := by
    rw [Function.update_self, Function.update_of_ne hk]
    exact hfresh k
  constructor
  · intro h
    have hfull : labelFull univ ℓ d := by
      refine ⟨Finset.card_le_one.mpr fun a ha b hb => (h d d a b ha hb).mp rfl, ?_⟩
      intro k _ hk
      apply Finset.disjoint_left.mpr
      intro a ha ha'
      exact hdifferent k hk ((h d k a a ha ha').mpr rfl)
    rw [mutationEvent, ite_eq_left hfull]
    intro i j a b ha hb
    by_cases hi : i = d
    · subst i
      simp at ha
    · by_cases hj : j = d
      · subst j
        simp at hb
      · rw [Function.update_of_ne hi] at ha
        rw [Function.update_of_ne hj] at hb
        simpa only [Function.update_of_ne hi, Function.update_of_ne hj] using h i j a b ha hb
  · intro h
    unfold mutationEvent at h
    split at h
    next hfull =>
      intro i j a b ha hb
      by_cases hi : i = d
      · subst i
        by_cases hj : j = d
        · subst j
          exact ⟨fun _ => Finset.card_le_one.mp hfull.1 a ha b hb, fun _ => rfl⟩
        · exact ⟨fun he => (hdifferent j hj he).elim,
            fun he =>
              ((Finset.disjoint_left.mp (hfull.2 j (mem_univ j) hj)) ha (he.symm ▸ hb)).elim⟩
      · by_cases hj : j = d
        · subst j
          exact ⟨fun he => (hdifferent i hi he.symm).elim,
            fun he => ((Finset.disjoint_left.mp (hfull.2 i (mem_univ i) hi)) hb (he ▸ ha)).elim⟩
        · simpa only [Function.update_of_ne hi, Function.update_of_ne hj] using
            h i j a b (by rwa [Function.update_of_ne hi]) (by rwa [Function.update_of_ne hj])
    next hfull => exact False.elim h

/-- The forward effect of the same Moran event. A mutation uses the fresh
allele supplied with that event. -/
def forwardEvent {α : Type*} (e : Event N) (fresh : α) (types : Fin N → α) : Fin N → α :=
  e.elim (fun pd => Function.update types pd.2 (types pd.1))
    (fun d => Function.update types d fresh)

def EventFresh {α : Type*} (e : Event N) (fresh : α) (types : Fin N → α) : Prop :=
  e.elim (fun _ => True) (fun _ => ∀ i, fresh ≠ types i)

theorem matches_forwardEvent {α : Type*} (e : Event N) (fresh : α) (types : Fin N → α)
    (h : EventFresh e fresh types) (ℓ : Constraints N κ) :
    Matches (forwardEvent e fresh types) ℓ ↔
      (eventState e (some ℓ)).elim False (Matches types) := by
  cases e with
  | inl pd => exact matches_forward_copy types ℓ pd.1 pd.2
  | inr d => exact matches_forward_mutation types fresh h ℓ d

/-- An event sequence has fresh alleles when every mutation's new allele is
absent immediately before its birth. -/
def FreshEvents {α : Type*} : (Fin N → α) → List (Event N × α) → Prop
  | _, [] => True
  | types, (e, fresh) :: rest =>
      EventFresh e fresh types ∧ FreshEvents (forwardEvent e fresh types) rest

def forwardEvents {α : Type*} : (Fin N → α) → List (Event N × α) → Fin N → α
  | types, [] => types
  | types, (e, fresh) :: rest => forwardEvents (forwardEvent e fresh types) rest

def backwardEvents {α : Type*} : List (Event N × α) →
    Option (Constraints N κ) → Option (Constraints N κ)
  | [], state => state
  | (e, _) :: rest, state => eventState e (backwardEvents rest state)

/-- The labelled pattern in the forward roster after a finite event word is
equivalent to satisfaction of the same word's backward constraints. -/
theorem matches_forwardEvents {α : Type*} (events : List (Event N × α)) (types : Fin N → α)
    (h : FreshEvents types events) (ℓ : Constraints N κ) :
    Matches (forwardEvents types events) ℓ ↔
      (backwardEvents events (some ℓ)).elim False (Matches types) := by
  induction events generalizing types with
  | nil => rfl
  | cons event rest ih =>
    rcases event with ⟨e, fresh⟩
    have hf := h.1
    have hrest := h.2
    change Matches (forwardEvents (forwardEvent e fresh types) rest) ℓ ↔
      (eventState e (backwardEvents rest (some ℓ))).elim False (Matches types)
    rw [ih _ hrest]
    cases he : backwardEvents rest (some ℓ) with
    | none => rfl
    | some active => exact matches_forwardEvent e fresh types hf active


section Samples


/-- Insert a fixed labelled sample into distinct physical census positions. -/
def sampleConstraints {m : ℕ} (sample : Fin m ↪ Fin N) (labels : Fin m → κ) :
    Constraints N κ :=
  fun i => (univ.filter (fun j => sample j = i)).image labels

private theorem sampleConstraints_sample {m : ℕ} (sample : Fin m ↪ Fin N)
    (labels : Fin m → κ) (j : Fin m) :
    sampleConstraints sample labels (sample j) = {labels j} := by
  have h : (univ.filter (fun k => sample k = sample j) : Finset (Fin m)) = {j} := by
    ext k
    simp [sample.injective.eq_iff]
  rw [sampleConstraints, h, image_singleton]

private theorem sampleConstraints_of_notMem {m : ℕ} (sample : Fin m ↪ Fin N)
    (labels : Fin m → κ) {i : Fin N} (hi : i ∉ univ.image sample) :
    sampleConstraints sample labels i = ∅ := by
  have h : (univ.filter (fun k => sample k = i) : Finset (Fin m)) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro k hk
    exact hi (Finset.mem_image.mpr ⟨k, mem_univ k, (mem_filter.mp hk).2⟩)
  rw [sampleConstraints, h, image_empty]

omit [DecidableEq κ] in
private theorem sum_singletons_map {m : ℕ} (labels : Fin m → κ) (s : Finset (Fin m)) :
    (∑ j ∈ s, ({labels j} : Multiset κ)) = s.val.map labels := by
  classical
  induction s using Finset.induction with
  | empty => rfl
  | @insert j s hj ih =>
    rw [sum_insert hj, ih, Finset.insert_val_of_notMem hj, Multiset.map_cons,
      Multiset.singleton_add]

private theorem cfgWeight_sampleConstraints {m : ℕ} (sample : Fin m ↪ Fin N)
    (labels : Fin m → κ) (θ : ℝ) :
    cfgWeight θ univ (sampleConstraints sample labels) = labelWeight θ (univ.val.map labels) := by
  rw [cfgWeight_of_valid]
  · congr 1
    calc
      (∑ i : Fin N, (sampleConstraints sample labels i).val) =
          ∑ i ∈ univ.image sample, (sampleConstraints sample labels i).val := by
        symm
        refine Finset.sum_subset (subset_univ _) fun i _ hi => ?_
        rw [sampleConstraints_of_notMem sample labels hi, Finset.empty_val]
      _ = ∑ j : Fin m, ({labels j} : Multiset κ) := by
        rw [Finset.sum_image (fun _ _ _ _ h => sample.injective h)]
        exact sum_congr rfl fun j _ => by
          rw [sampleConstraints_sample, Finset.singleton_val]
      _ = univ.val.map labels := sum_singletons_map labels univ
  · intro i _
    by_cases hi : i ∈ univ.image sample
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
      rw [sampleConstraints_sample]
      exact card_singleton _ ▸ le_rfl
    · rw [sampleConstraints_of_notMem sample labels hi, card_empty]
      exact Nat.zero_le _

variable [Fintype κ]

local instance : MeasurableSpace (Option (Constraints N κ)) := ⊤
local instance : DiscreteMeasurableSpace (Option (Constraints N κ)) := ⟨fun _ => trivial⟩

/-- Every physical embedding of a sample has the same labelled Ewens mass
under the matched backward Moran genealogy. -/
theorem labelledSampleProbability {m : ℕ} (hN : 0 < N) {u : ℝ} (hu : 0 < u) (hu' : u < 1)
    (sample : Fin m ↪ Fin N) (labels : Fin m → κ) :
    let C := chain hN hu.le hu'.le
    let θ := (N : ℝ) * u / (1 - u)
    (C.pathLaw (some (sampleConstraints sample labels))).real
      {path | ∃ t, path t = some (fun _ => ∅)} = labelWeight θ (univ.val.map labels) := by
  dsimp only
  rw [successfulConstraints_probability hN hu hu', cfgWeight_sampleConstraints]

/-- The exact Ewens size-profile mass multiplied by the number of distinct
assignments of required block labels. The sample embedding is arbitrary. -/
theorem sampleProfileLabelledMass {m : ℕ} (hN : 0 < N) {u : ℝ} (hu : 0 < u) (hu' : u < 1)
    (sample : Fin m ↪ Fin N) (profile : Nat.Partition m) :
    let C := chain hN hu.le hu'.le
    let θ := (N : ℝ) * u / (1 - u)
    (∑ labels : Fin m → κ, if labelType (univ.val.map labels) = profile.parts then
      (C.pathLaw (some (sampleConstraints sample labels))).real
        {path | ∃ t, path t = some (fun _ => ∅)} else 0) =
      ((Fintype.card κ).descFactorial profile.parts.card : ℝ) *
        Rhone.Probability.esf θ profile := by
  dsimp only
  simp_rw [labelledSampleProbability hN hu hu']
  exact labellingSum_eq κ (div_pos (mul_pos (Nat.cast_pos.mpr hN) hu) (sub_pos.mpr hu')) m profile

end Samples


section Stationary

open Rhone.MarkovChain Matrix

/-- One spare allele name is enough to model the equality patterns of the
infinite-alleles process. A mutation always uses a name absent from the whole
pre-event population, even when the parent is the death position. -/
abbrev Roster (N : ℕ) := Fin N → Fin (N + 1)

theorem exists_fresh (z : Roster N) : ∃ a, ∀ i, a ≠ z i := by
  by_contra! h
  have hsurj : Function.Surjective z := fun a => by
    obtain ⟨i, hi⟩ := h a
    exact ⟨i, hi.symm⟩
  have hcard := Fintype.card_le_of_surjective z hsurj
  simp only [Fintype.card_fin] at hcard
  omega

noncomputable def freshName (z : Roster N) : Fin (N + 1) := (exists_fresh z).choose

theorem freshName_ne (z : Roster N) (i : Fin N) : freshName z ≠ z i :=
  (exists_fresh z).choose_spec i

/-- The finite roster chain realizes the exact Moran event on the partition
of occupied allele names. Names absent from a roster may be reused, since they
represent no extant ancestor. -/
def forwardChain (hN : 0 < N) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) : FinChain (Roster N) :=
  eventChain hN hu hu' (fun e z => forwardEvent e (freshName z) z)

theorem forwardChain_exists_stationary (hN : 0 < N) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    ∃ π : Roster N → ℝ, (∀ z, 0 ≤ π z) ∧ (∑ z, π z = 1) ∧
      π ᵥ* (forwardChain hN hu hu').P = π :=
  (forwardChain hN hu hu').exists_stationary_probability

open Classical in
private noncomputable def matchIndicator (z : Roster N) (active : Option (Constraints N κ)) : ℝ :=
  active.elim 0 (fun ℓ => if Matches z ℓ then 1 else 0)

private theorem matchIndicator_event (z : Roster N) (e : Event N) (x : Option (Constraints N κ)) :
    matchIndicator (forwardEvent e (freshName z) z) x = matchIndicator z (eventState e x) := by
  classical
  cases x with
  | none => rfl
  | some ℓ =>
    have hf : EventFresh e (freshName z) z := by
      cases e with
      | inl t => trivial
      | inr d => exact freshName_ne z
    have h := matches_forwardEvent e (freshName z) z hf ℓ
    unfold matchIndicator
    cases hx : eventState e (some ℓ) with
    | none =>
      rw [hx] at h
      change (if Matches (forwardEvent e (freshName z) z) ℓ then 1 else 0) = 0
      exact ite_eq_right h.mp
    | some active =>
      rw [hx] at h
      change Matches (forwardEvent e (freshName z) z) ℓ ↔ Matches z active at h
      change (if Matches (forwardEvent e (freshName z) z) ℓ then 1 else 0) =
        if Matches z active then 1 else 0
      classical
      by_cases ha : Matches z active <;> simp [h, ha]

private theorem stationary_expect (hN : 0 < N) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    (π : Roster N → ℝ) (hπ : π ᵥ* (forwardChain hN hu hu').P = π) (f : Roster N → ℝ) :
    (∑ z, π z * (forwardChain hN hu hu').expect f z) = ∑ z, π z * f z := by
  simp only [FinChain.expect_apply, mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro y _
  rw [← sum_mul]
  change (π ᵥ* (forwardChain hN hu hu').P) y * f y = _
  rw [hπ]

variable [Fintype κ]

private theorem stationaryMatching_harmonic (hN : 0 < N) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    (π : Roster N → ℝ) (hπ : π ᵥ* (forwardChain hN hu hu').P = π) :
    (chain hN hu hu').IsHarmonic
      (fun x : Option (Constraints N κ) => ∑ z, π z * matchIndicator z x) := by
  funext x
  rw [chain_expect_event]
  calc
    _ = ∑ z, π z * ∑ e : Event N, eventWeight u e *
        matchIndicator (forwardEvent e (freshName z) z) x := by
      simp_rw [← matchIndicator_event, mul_sum]
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro z _
      apply sum_congr rfl
      intro e _
      ring
    _ = ∑ z, π z * (forwardChain hN hu hu').expect (fun y => matchIndicator y x) z := by
      apply sum_congr rfl
      intro z _
      rw [forwardChain, eventChain_expect]
    _ = ∑ z, π z * matchIndicator z x :=
      stationary_expect hN hu hu' π hπ _

set_option linter.unusedFintypeInType false in
open Classical in
/-- The sample-label pattern at equilibrium for the actual forward Moran
event has the same mass as eventual success of its checked backward genealogy. -/
theorem stationaryMatching_eq_cfgWeight (hN : 0 < N) {u : ℝ} (hu : 0 < u) (hu' : u < 1)
    (π : Roster N → ℝ) (hπsum : ∑ z, π z = 1)
    (hπ : π ᵥ* (forwardChain hN hu.le hu'.le).P = π) (ℓ : Constraints N κ) :
    (∑ z, π z * (if Matches z ℓ then 1 else 0)) =
      cfgWeight ((N : ℝ) * u / (1 - u)) univ ℓ := by
  let C := chain (κ := κ) hN hu.le hu'.le
  let A : Finset (Option (Constraints N κ)) := {none, some (fun _ => ∅)}
  let X : Option (Constraints N κ) → ℝ := fun x => ∑ z, π z * matchIndicator z x
  let Y : Option (Constraints N κ) → ℝ := fun x =>
    x.elim 0 (cfgWeight ((N : ℝ) * u / (1 - u)) univ)
  have he : X = Y := Rhone.MarkovChain.FinChain.IsHarmonic.eq_of_eqOn
    (C := C) (A := A) (chain_terminal hN hu.le hu'.le) (chain_reaches hN hu hu')
    (stationaryMatching_harmonic hN hu.le hu'.le π hπ)
    (chain_cfgWeight_harmonic hN hu hu') (by
      intro x hx
      simp only [A, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · simp [X, Y, matchIndicator]
      · simp [X, Y, matchIndicator, Matches, cfgWeight, labelWeight_zero, hπsum])
  exact congrFun he (some ℓ)

end Stationary


/-- The finite-name realization has exactly the same allele-equality pattern
as a roster with any distinct fresh alleles, including an infinite supply. -/
theorem forwardEvent_preserves_equalities {α β : Type*} (x : Fin N → α) (y : Fin N → β)
    (heq : ∀ i j, x i = x j ↔ y i = y j) (e : Event N) (a : α) (b : β)
    (ha : EventFresh e a x) (hb : EventFresh e b y) :
    ∀ i j, forwardEvent e a x i = forwardEvent e a x j ↔
      forwardEvent e b y i = forwardEvent e b y j := by
  intro i j
  cases e with
  | inl pd =>
    rcases pd with ⟨p, d⟩
    change Function.update x d (x p) i = Function.update x d (x p) j ↔
      Function.update y d (y p) i = Function.update y d (y p) j
    by_cases hi : i = d
    · subst i
      by_cases hj : j = d
      · subst j
        simp
      · simpa only [Function.update_self, Function.update_of_ne hj] using heq p j
    · by_cases hj : j = d
      · subst j
        simpa only [Function.update_self, Function.update_of_ne hi] using heq i p
      · simpa only [Function.update_of_ne hi, Function.update_of_ne hj] using heq i j
  | inr d =>
    change ∀ i, a ≠ x i at ha
    change ∀ i, b ≠ y i at hb
    change Function.update x d a i = Function.update x d a j ↔
      Function.update y d b i = Function.update y d b j
    by_cases hi : i = d
    · subst i
      by_cases hj : j = d
      · subst j
        simp
      · simp [hj, ha j, hb j]
    · by_cases hj : j = d
      · subst j
        simp [hi, (ha i).symm, (hb i).symm]
      · simpa only [Function.update_of_ne hi, Function.update_of_ne hj] using heq i j


section StationaryProfiles

open Rhone.MarkovChain Matrix

open Classical in
/-- Shape of the actual allelic partition observed at distinct physical positions. -/
def sampleFinpartition {m : ℕ} (z : Roster N) (sample : Fin m ↪ Fin N) :
    Finpartition (univ : Finset (Fin m)) :=
  Finpartition.ofSetoid (Setoid.ker (fun j => z (sample j)))

open Classical in
theorem mem_part_sampleFinpartition {m : ℕ} (z : Roster N) (sample : Fin m ↪ Fin N)
    (i j : Fin m) :
    j ∈ (sampleFinpartition z sample).part i ↔ z (sample i) = z (sample j) :=
  Finpartition.mem_part_ofSetoid_iff_rel

private theorem matches_sampleConstraints_iff {m : ℕ} (z : Roster N)
    (sample : Fin m ↪ Fin N) (labels : Fin m → κ) :
    Matches z (sampleConstraints sample labels) ↔
      labelsMatch (sampleFinpartition z sample) labels := by
  constructor
  · intro h i j
    rw [mem_part_sampleFinpartition]
    have hi : labels i ∈ sampleConstraints sample labels (sample i) := by
      rw [sampleConstraints_sample sample labels i]
      exact Finset.mem_singleton_self _
    have hj : labels j ∈ sampleConstraints sample labels (sample j) := by
      rw [sampleConstraints_sample sample labels j]
      exact Finset.mem_singleton_self _
    exact h _ _ _ _ hi hj
  · intro h i j a b ha hb
    rw [sampleConstraints, Finset.mem_image] at ha hb
    obtain ⟨i', hi, rfl⟩ := ha
    obtain ⟨j', hj, rfl⟩ := hb
    rw [← (mem_filter.mp hi).2, ← (mem_filter.mp hj).2, ← mem_part_sampleFinpartition]
    exact h _ _

private theorem count_sample_profile_labels {m : ℕ} (z : Roster N) (sample : Fin m ↪ Fin N)
    (profile : Nat.Partition m) :
    (∑ labels : Fin m → Fin m,
      if labelType (univ.val.map labels) = profile.parts ∧
        labelsMatch (sampleFinpartition z sample) labels then (1 : ℝ) else 0) =
      if (sampleFinpartition z sample).parts.val.map Finset.card = profile.parts then
        (m.descFactorial profile.parts.card : ℝ) else 0 := by
  by_cases hq : (sampleFinpartition z sample).parts.val.map Finset.card = profile.parts
  · have hcond (labels : Fin m → Fin m) :
        (labelType (univ.val.map labels) = profile.parts ∧
          labelsMatch (sampleFinpartition z sample) labels) ↔
        labelsMatch (sampleFinpartition z sample) labels :=
      ⟨fun h => h.2, fun h => ⟨(labelType_of_labelsMatch h).trans hq, h⟩⟩
    have hc : (sampleFinpartition z sample).parts.card = profile.parts.card :=
      (Multiset.card_map Finset.card _).symm.trans (congrArg Multiset.card hq)
    rw [ite_eq_left hq, Finset.sum_boole, Finset.filter_congr (fun labels _ => hcond labels),
      card_filter_labelsMatch, Fintype.card_fin, hc]
  · rw [ite_eq_right hq]
    apply Finset.sum_eq_zero
    intro labels _
    exact ite_eq_right fun h => hq ((labelType_of_labelsMatch h.2).symm.trans h.1)

/-- At any stationary law of the actual finite Moran roster chain, the
unordered sample size-profile probabilities obey Ewens' sampling formula.
The sample can occupy any fixed injection into the population. -/
theorem stationarySampleProfile_eq_esf {m : ℕ} (hN : 0 < N) {u : ℝ}
    (hu : 0 < u) (hu' : u < 1) (π : Roster N → ℝ) (hπsum : ∑ z, π z = 1)
    (hπ : π ᵥ* (forwardChain hN hu.le hu'.le).P = π)
    (sample : Fin m ↪ Fin N) (profile : Nat.Partition m) :
    (∑ z, π z *
      (if (sampleFinpartition z sample).parts.val.map Finset.card = profile.parts then 1 else 0)) =
      Rhone.Probability.esf ((N : ℝ) * u / (1 - u)) profile := by
  let θ := (N : ℝ) * u / (1 - u)
  have hθ : 0 < θ := div_pos (mul_pos (Nat.cast_pos.mpr hN) hu) (sub_pos.mpr hu')
  have hle : profile.parts.card ≤ m := by
    have h := Multiset.card_nsmul_le_sum (s := profile.parts) (a := 1)
      fun x hx => profile.parts_pos hx
    simpa only [profile.parts_sum, smul_eq_mul, mul_one] using h
  have hc : (m.descFactorial profile.parts.card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hle).ne'
  have hM (labels : Fin m → Fin m) :
      (∑ z, π z * (if labelsMatch (sampleFinpartition z sample) labels then 1 else 0)) =
        labelWeight θ (univ.val.map labels) := by
    classical
    have hcongr : ∀ z : Roster N,
        (if labelsMatch (sampleFinpartition z sample) labels then (1 : ℝ) else 0) =
          if Matches z (sampleConstraints sample labels) then 1 else 0 := fun z => by
      by_cases h : labelsMatch (sampleFinpartition z sample) labels <;>
        simp [matches_sampleConstraints_iff, h]
    simp_rw [hcongr]
    rw [stationaryMatching_eq_cfgWeight hN hu hu' π hπsum hπ, cfgWeight_sampleConstraints]
  have hlab := labellingSum_eq (Fin m) hθ m profile
  rw [Fintype.card_fin] at hlab
  apply mul_left_cancel₀ hc
  change _ = (m.descFactorial profile.parts.card : ℝ) * Rhone.Probability.esf θ profile
  rw [← hlab]
  unfold labellingSum
  calc
    _ = ∑ z, π z * (if (sampleFinpartition z sample).parts.val.map Finset.card = profile.parts
        then (m.descFactorial profile.parts.card : ℝ) else 0) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro z _
      split <;> ring
    _ = ∑ z, π z * ∑ labels : Fin m → Fin m,
        (if labelType (univ.val.map labels) = profile.parts ∧
          labelsMatch (sampleFinpartition z sample) labels then (1 : ℝ) else 0) := by
      exact sum_congr rfl fun z _ => by rw [count_sample_profile_labels]
    _ = ∑ labels : Fin m → Fin m, if labelType (univ.val.map labels) = profile.parts
        then labelWeight θ (univ.val.map labels) else 0 := by
      simp_rw [mul_sum]
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro labels _
      by_cases hp : labelType (univ.val.map labels) = profile.parts
      · simp only [hp, true_and, ite_true]
        exact hM labels
      · simp only [hp, false_and, ite_false, mul_zero, sum_const_zero]

end StationaryProfiles


section KingmanClock

/-- An effective jump records an unordered binary merger or a single mutation
mark. Pair orientation is fixed by the natural order on the active labels. -/
abbrev MarkedKingmanJump (b : ℕ) := {p : Fin b × Fin b // p.1 < p.2} ⊕ Fin b

/-- The physical Moran events producing an effective ancestral jump in a given
embedding of the live lineages. Self-copy, relocation to unoccupied positions,
and mutations away from a live lineage have no effective jump. -/
def physicalJumpEvents {b : ℕ} (live : Fin b ↪ Fin N) :
    MarkedKingmanJump b → Finset (Event N) :=
  Sum.elim (fun p => {Sum.inl (live p.val.1, live p.val.2),
                      Sum.inl (live p.val.2, live p.val.1)})
    (fun i => {Sum.inr (live i)})

/-- Each physical event induces at most one jump in the projection. -/
theorem physicalJumpEvents_unique {b : ℕ} (live : Fin b ↪ Fin N)
    {e : Event N} {a c : MarkedKingmanJump b}
    (ha : e ∈ physicalJumpEvents live a) (hc : e ∈ physicalJumpEvents live c) :
    a = c := by
  cases a with
  | inl p =>
    cases c with
    | inl q =>
      simp only [physicalJumpEvents, Sum.elim_inl, mem_insert, mem_singleton] at ha hc
      rcases ha with ha | ha
      · rcases hc with hc | hc
        · have h := Sum.inl.inj (ha.symm.trans hc)
          exact congrArg Sum.inl (Subtype.ext (Prod.ext
            (live.injective (congrArg Prod.fst h)) (live.injective (congrArg Prod.snd h))))
        · have h := Sum.inl.inj (ha.symm.trans hc)
          have h1 := live.injective (congrArg Prod.fst h)
          have h2 := live.injective (congrArg Prod.snd h)
          have hrev : p.val.2 < p.val.1 := by simpa only [← h1, ← h2] using q.property
          exact (not_lt_of_gt p.property hrev).elim
      · rcases hc with hc | hc
        · have h := Sum.inl.inj (ha.symm.trans hc)
          have h1 := live.injective (congrArg Prod.fst h)
          have h2 := live.injective (congrArg Prod.snd h)
          have hrev : p.val.2 < p.val.1 := by simpa only [← h1, ← h2] using q.property
          exact (not_lt_of_gt p.property hrev).elim
        · have h := Sum.inl.inj (ha.symm.trans hc)
          exact congrArg Sum.inl (Subtype.ext (Prod.ext
            (live.injective (congrArg Prod.snd h)) (live.injective (congrArg Prod.fst h))))
    | inr j =>
      simp only [physicalJumpEvents, Sum.elim_inl, Sum.elim_inr, mem_insert, mem_singleton] at ha hc
      rcases ha with ha | ha
      all_goals
        have he := ha.symm.trans hc
        simp at he
  | inr i =>
    cases c with
    | inl q =>
      simp only [physicalJumpEvents, Sum.elim_inl, Sum.elim_inr, mem_insert, mem_singleton] at ha hc
      rcases hc with hc | hc
      all_goals
        have he := ha.symm.trans hc
        simp at he
    | inr j =>
      simp only [physicalJumpEvents, Sum.elim_inr, mem_singleton] at ha hc
      exact congrArg Sum.inr (live.injective (Sum.inr.inj (ha.symm.trans hc)))

/-- The Kingman clock has unit rate per unordered binary merger and rate
`θ / 2` per active mutation mark. -/
def markedKingmanJumpRate {b : ℕ} (θ : ℝ) : MarkedKingmanJump b → ℝ :=
  Sum.elim (fun _ => 1) (fun _ => θ / 2)

/-- Poissonize the finite Moran events on the clock on which each active
unordered pair merges at rate one. -/
def moranKingmanEventRate (N : ℕ) (u : ℝ) : ℝ :=
  (N : ℝ)^2 / (2 * (1 - u))

theorem moranKingmanEventRate_pos (hN : 0 < N) {u : ℝ} (hu' : u < 1) :
    0 < moranKingmanEventRate N u :=
  div_pos (pow_pos (Nat.cast_pos.mpr hN) 2) (mul_pos (by norm_num) (sub_pos.mpr hu'))

/-- The projected generator's off-diagonal rates, uniformly over placements
of the live lineages. In particular, silent relocations do not affect its
binary merger or mutation-mark rates. -/
theorem poissonizedJumpRate_eq_markedKingman {b : ℕ} (hN : 0 < N)
    {u : ℝ} (hu' : u < 1) (live : Fin b ↪ Fin N) (a : MarkedKingmanJump b) :
    moranKingmanEventRate N u * (∑ e ∈ physicalJumpEvents live a, eventWeight u e) =
      markedKingmanJumpRate ((N : ℝ) * u / (1 - u)) a := by
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hu0 : 1 - u ≠ 0 := (sub_pos.mpr hu').ne'
  cases a with
  | inl p =>
    have hne : (Sum.inl (live p.val.1, live p.val.2) : Event N) ≠
        Sum.inl (live p.val.2, live p.val.1) := by
      intro h
      exact p.property.ne (live.injective (congrArg Prod.fst (Sum.inl.inj h)))
    simp only [physicalJumpEvents, Sum.elim_inl, Finset.sum_pair hne,
      eventWeight, moranKingmanEventRate, markedKingmanJumpRate]
    field_simp
    ring
  | inr i =>
    simp only [physicalJumpEvents, Sum.elim_inr, Finset.sum_singleton,
      eventWeight, moranKingmanEventRate, markedKingmanJumpRate]
    field_simp

/-- A test increment receives a contribution only from actual effective
jumps. The Poissonized physical sum is exactly the marked Kingman generator
sum on the active labels. -/
theorem poissonizedGenerator_eq_markedKingman {b : ℕ} (hN : 0 < N) {u : ℝ}
    (hu' : u < 1) (live : Fin b ↪ Fin N) (increment : MarkedKingmanJump b → ℝ) :
    moranKingmanEventRate N u *
      (∑ e : Event N, eventWeight u e *
        ∑ a : MarkedKingmanJump b, if e ∈ physicalJumpEvents live a then increment a else 0) =
    ∑ a : MarkedKingmanJump b,
      markedKingmanJumpRate ((N : ℝ) * u / (1 - u)) a * increment a := by
  simp_rw [mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  have h :
      (∑ e : Event N, eventWeight u e *
        (if e ∈ physicalJumpEvents live a then increment a else 0)) =
        (∑ e ∈ physicalJumpEvents live a, eventWeight u e) * increment a := by
    rw [Finset.sum_mul]
    simp_rw [mul_ite, mul_zero]
    rw [← Finset.sum_filter]
    simp
  rw [← Finset.mul_sum, h, ← mul_assoc, poissonizedJumpRate_eq_markedKingman hN hu']

open Rhone.Coalescent

/-- The projected physical merger rate is the existing Kingman partition
chain's actual off-diagonal entry for this binary merge. -/
theorem poissonizedMerger_eq_partitionChain {b m : ℕ} (hN : 0 < N)
    {u : ℝ} (hu' : u < 1) (live : Fin b ↪ Fin N)
    (π : Finpartition (univ : Finset (Fin m))) (blocks : Fin b ↪ {B // B ∈ π.parts})
    (p : {q : Fin b × Fin b // q.1 < q.2}) :
    moranKingmanEventRate N u *
      (∑ e ∈ physicalJumpEvents live (Sum.inl p), eventWeight u e) =
      (partitionChain (Fin m)).Q π (mergeBlocks π {((blocks p.val.1) : Finset (Fin m)),
        ((blocks p.val.2) : Finset (Fin m))}) := by
  let s : Finset (Finset (Fin m)) := {((blocks p.val.1) : Finset (Fin m)),
    ((blocks p.val.2) : Finset (Fin m))}
  have hs : s ⊆ π.parts := by
    intro B hB
    simp only [s, mem_insert, mem_singleton] at hB
    rcases hB with rfl | rfl
    · exact (blocks p.val.1).property
    · exact (blocks p.val.2).property
  have hd : ((blocks p.val.1) : Finset (Fin m)) ≠ ((blocks p.val.2) : Finset (Fin m)) :=
    fun h => p.property.ne (blocks.injective (Subtype.ext h))
  have hc : s.card = 2 := card_pair hd
  have hm : mergeBlocks π s ∈ merges π :=
    mem_image.mpr ⟨s, mem_powersetCard.mpr ⟨hs, hc⟩, rfl⟩
  have hne : mergeBlocks π s ≠ π := by
    intro h
    rw [h] at hm
    exact self_notMem_merges π hm
  change _ = (partitionChain (Fin m)).Q π (mergeBlocks π s)
  rw [poissonizedJumpRate_eq_markedKingman hN hu', partitionChain_Q]
  simp only [markedKingmanJumpRate, Sum.elim_inl, partitionQ, ite_eq_left hm, ite_eq_right hne,
    sub_zero]

end KingmanClock

/-- Copying into an unoccupied death position has no effect on the active
backward constraints. -/
theorem copyEvent_of_empty_death (ℓ : Constraints N κ) (parent death : Fin N)
    (h : ℓ death = ∅) : copyEvent ℓ parent death = ℓ := by
  by_cases hd : death = parent
  · simp [copyEvent, hd]
  · funext i
    rw [copyEvent, ite_eq_right hd]
    by_cases hp : i = parent
    · subst i
      rw [mergeLabels_left, h, Finset.union_empty]
    · by_cases hi : i = death
      · subst i
        exact (mergeLabels_right hd).trans h.symm
      · exact mergeLabels_of_ne hp hi

/-- An active death lineage copying from a vacant parent merely relocates.
Swapping the two physical positions leaves the projected lineage blocks
unchanged. -/
theorem copyEvent_vacant_parent_relocates (ℓ : Constraints N κ) (parent death : Fin N)
    (hne : death ≠ parent) (h : ℓ parent = ∅) :
    copyEvent ℓ parent death = ℓ ∘ Equiv.swap parent death := by
  funext i
  rw [copyEvent, ite_eq_right hne]
  by_cases hp : i = parent
  · subst i
    rw [mergeLabels_left, h, Finset.empty_union, Function.comp_apply, Equiv.swap_apply_left]
  · by_cases hd : i = death
    · subst i
      rw [mergeLabels_right hne, Function.comp_apply, Equiv.swap_apply_right, h]
    · rw [mergeLabels_of_ne hp hd, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hp hd]

/-- A mutation away from all live lineages has no effect on their labels. -/
theorem mutationEvent_of_empty (ℓ : Constraints N κ) (death : Fin N) (h : ℓ death = ∅) :
    mutationEvent ℓ death = some ℓ := by
  have hf : labelFull univ ℓ death := by
    refine ⟨?_, ?_⟩
    · simp [h]
    · intro i _ _
      rw [h]
      exact Finset.disjoint_empty_left _
  rw [mutationEvent, ite_eq_left hf, ← h, Function.update_eq_self]

section KingmanMark

open Rhone.Coalescent
open scoped NNReal

/-- The Moran parameter is strictly positive in the per-birth mutation regime.
The zero-mutation and all-mutation endpoints use different boundary laws. -/
theorem moranKingmanTheta_pos (hN : 0 < N) {u : ℝ} (hu : 0 < u) (hu' : u < 1) :
    0 < (N : ℝ) * u / (1 - u) :=
  div_pos (mul_pos (Nat.cast_pos.mpr hN) hu) (sub_pos.mpr hu')

/-- In a nonterminal Kingman partition, the normalized holding time
`partitionChain.rate π` represents one unit of calendar time. The physical
mutation rate agrees with that unit-time Kingman branch mean. -/
theorem poissonizedMutation_eq_kingmanMark {b m : ℕ} (hN : 0 < N) {u : ℝ}
    (hu : 0 < u) (hu' : u < 1) (live : Fin b ↪ Fin N) (i : Fin b)
    (π : Finpartition (univ : Finset (Fin m))) (hπ : 1 < π.parts.card)
    (B : Finset (Fin m)) (hB : B ∈ π.parts) :
    let θ : ℝ≥0 := ⟨(N : ℝ) * u / (1 - u), (moranKingmanTheta_pos hN hu hu').le⟩
    moranKingmanEventRate N u *
      (∑ e ∈ physicalJumpEvents live (Sum.inr i), eventWeight u e) =
      markRate θ π B ((partitionChain (Fin m)).rate π) := by
  dsimp only
  rw [poissonizedJumpRate_eq_markedKingman hN hu']
  unfold markRate
  rw [ite_eq_left ⟨hB, hπ⟩]
  have hr : 0 < (partitionChain (Fin m)).rate π := by
    rw [partitionChain_rate]
    exact_mod_cast coalRate_pos (show 2 ≤ π.parts.card by omega)
  rw [div_self hr.ne', mul_one, max_eq_right]
  · rfl
  · exact div_nonneg (moranKingmanTheta_pos hN hu hu').le (by norm_num)

end KingmanMark

end Rhone.Statistics.MoranEwensGenealogy
