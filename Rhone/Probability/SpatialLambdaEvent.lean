/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Single reproduction events for finite-site spatial Λ-Fleming–Viot

Source: barton_etheridge_veber2010_spatial, §2, Definition 2.2, pp. 169–171. -/

@[expose] public section

open Finset
open scoped BigOperators

namespace Rhone.Probability.SLFV

structure Event (Site : Type*) [Fintype Site] [DecidableEq Site] where
  region : Finset Site
  impact : ℝ
  impact_mem : impact ∈ Set.Icc 0 1
  parentWeight : Site → ℝ
  parentWeight_nonneg : ∀ z, 0 ≤ parentWeight z
  parentWeight_sum : ∑ z, parentWeight z = 1
  parentWeight_off_region : ∀ z ∉ region, parentWeight z = 0

variable {Site Label : Type*} [Fintype Site] [DecidableEq Site]

noncomputable def uniformEvent (region : Finset Site) (hregion : region.Nonempty)
    (u : ℝ) (hu : u ∈ Set.Icc 0 1) : Event Site where
  region := region
  impact := u
  impact_mem := hu
  parentWeight z := if z ∈ region then (region.card : ℝ)⁻¹ else 0
  parentWeight_nonneg z := by split_ifs <;> positivity
  parentWeight_sum := by
    have hc : (region.card : ℝ) ≠ 0 := by exact_mod_cast hregion.card_ne_zero
    rw [← sum_filter, show (univ : Finset Site).filter (· ∈ region) = region by ext; simp]
    simp [hc]
  parentWeight_off_region z hz := by simp [hz]

namespace Event

noncomputable def hit (e : Event Site) (x : Site) : ℝ :=
  if x ∈ e.region then e.impact else 0

theorem hit_mem (e : Event Site) (x : Site) : e.hit x ∈ Set.Icc 0 1 := by
  unfold hit
  split_ifs
  · exact e.impact_mem
  · simp

noncomputable def update (e : Event Site) (p : Site → ℝ) (typeOne : Bool) (x : Site) : ℝ :=
  (1 - e.hit x) * p x + e.hit x * (if typeOne then 1 else 0)

theorem update_off_region (e : Event Site) (p : Site → ℝ) (typeOne : Bool)
    {x : Site} (hx : x ∉ e.region) : e.update p typeOne x = p x := by
  simp [update, hit, hx]

theorem update_mem (e : Event Site) (p : Site → ℝ) (hp : ∀ x, p x ∈ Set.Icc 0 1)
    (typeOne : Bool) (x : Site) : e.update p typeOne x ∈ Set.Icc 0 1 := by
  have hHit := e.hit_mem x
  have ha : 0 ≤ 1 - e.hit x := sub_nonneg.mpr hHit.2
  have hpx := hp x
  unfold update
  cases typeOne <;> simp only [Bool.false_eq_true, ite_false, ite_true, mul_zero, mul_one, add_zero]
  · exact ⟨mul_nonneg ha hpx.1, by
      nlinarith [mul_le_mul_of_nonneg_left hpx.2 ha, hHit.1]⟩
  · exact ⟨add_nonneg (mul_nonneg ha hpx.1) hHit.1, by
      nlinarith [mul_le_mul_of_nonneg_left hpx.2 ha]⟩

noncomputable def forward (e : Event Site) (p : Site → ℝ)
    (F : (Site → ℝ) → ℝ) : ℝ :=
  ∑ z, e.parentWeight z *
    (p z * F (e.update p true) + (1 - p z) * F (e.update p false))

theorem forward_one (e : Event Site) (p : Site → ℝ) :
    e.forward p (fun _ ↦ 1) = 1 := by
  simpa [forward] using e.parentWeight_sum

theorem forward_nonneg (e : Event Site) (p : Site → ℝ) (hp : ∀ x, p x ∈ Set.Icc 0 1)
    (F : (Site → ℝ) → ℝ) (hF : ∀ q, (∀ x, q x ∈ Set.Icc 0 1) → 0 ≤ F q) :
    0 ≤ e.forward p F := by
  unfold forward
  apply sum_nonneg
  intro z _
  exact mul_nonneg (e.parentWeight_nonneg z) (add_nonneg
    (mul_nonneg (hp z).1 (hF _ (e.update_mem p hp true)))
    (mul_nonneg (sub_nonneg.mpr (hp z).2) (hF _ (e.update_mem p hp false))))

variable [Fintype Label] [DecidableEq Label]

noncomputable def markWeight (e : Event Site) (loc : Label → Site) (marked : Finset Label) : ℝ :=
  (∏ i ∈ marked, e.hit (loc i)) * ∏ i ∈ univ \ marked, (1 - e.hit (loc i))

theorem markWeight_nonneg (e : Event Site) (loc : Label → Site) (marked : Finset Label) :
    0 ≤ e.markWeight loc marked :=
  mul_nonneg (prod_nonneg fun i _ ↦ (e.hit_mem (loc i)).1)
    (prod_nonneg fun i _ ↦ sub_nonneg.mpr (e.hit_mem (loc i)).2)

theorem markWeight_of_marked_off_region (e : Event Site) (loc : Label → Site)
    {marked : Finset Label} {i : Label} (hi : i ∈ marked) (hx : loc i ∉ e.region) :
    e.markWeight loc marked = 0 := by
  have hz : (∏ j ∈ marked, e.hit (loc j)) = 0 :=
    prod_eq_zero hi (by simp [hit, hx])
  simp [markWeight, hz]

theorem markWeight_sum (e : Event Site) (loc : Label → Site) :
    (∑ marked ∈ (univ : Finset Label).powerset, e.markWeight loc marked) = 1 := by
  rw [show (∑ marked ∈ (univ : Finset Label).powerset, e.markWeight loc marked) =
      ∏ i : Label, (e.hit (loc i) + (1 - e.hit (loc i))) from (prod_add _ _ _).symm]
  simp

noncomputable def backward (e : Event Site) (loc : Label → Site)
    (G : Site → Finset Label → ℝ) : ℝ :=
  ∑ z, e.parentWeight z * ∑ marked ∈ (univ : Finset Label).powerset,
    e.markWeight loc marked * G z marked

theorem backward_one (e : Event Site) (loc : Label → Site) :
    e.backward loc (fun _ _ ↦ 1) = 1 := by
  simp only [backward, mul_one, e.markWeight_sum loc, e.parentWeight_sum]

theorem backward_nonneg (e : Event Site) (loc : Label → Site)
    (G : Site → Finset Label → ℝ) (hG : ∀ z marked, 0 ≤ G z marked) :
    0 ≤ e.backward loc G := by
  unfold backward
  exact sum_nonneg fun z _ ↦ mul_nonneg (e.parentWeight_nonneg z)
    (sum_nonneg fun marked _ ↦ mul_nonneg (e.markWeight_nonneg loc marked) (hG z marked))

end Event

variable [Fintype Label] [DecidableEq Label]

def ancestorLabels (marked : Finset Label) : Finset (Option Label) :=
  (univ \ marked).image some ∪ if marked = ∅ then ∅ else {none}

def ancestorLabelOf (marked : Finset Label) (i : Label) : Option Label :=
  if i ∈ marked then none else some i

omit [Fintype Label] in
theorem ancestorLabelOf_eq_iff (marked : Finset Label) (i j : Label) :
    ancestorLabelOf marked i = ancestorLabelOf marked j ↔
      i = j ∨ (i ∈ marked ∧ j ∈ marked) := by
  by_cases hi : i ∈ marked <;> by_cases hj : j ∈ marked <;> simp [ancestorLabelOf, hi, hj]
  · intro h
    subst j
    exact hj hi
  · intro h
    subst j
    exact hi hj

def ancestorSite (loc : Label → Site) (parent : Site) : Option Label → Site :=
  fun i ↦ i.elim parent loc

@[simp] theorem some_mem_ancestorLabels (marked : Finset Label) (i : Label) :
    some i ∈ ancestorLabels marked ↔ i ∉ marked := by
  by_cases h : marked = ∅ <;> simp [ancestorLabels, h]

@[simp] theorem none_mem_ancestorLabels (marked : Finset Label) :
    none ∈ ancestorLabels marked ↔ marked ≠ ∅ := by
  by_cases h : marked = ∅ <;> simp [ancestorLabels, h]

theorem ancestorLabelOf_mem (marked : Finset Label) (i : Label) :
    ancestorLabelOf marked i ∈ ancestorLabels marked := by
  by_cases hi : i ∈ marked
  · simp [ancestorLabelOf, hi, ne_empty_of_mem hi]
  · simp [ancestorLabelOf, hi]

noncomputable def sampleMoment (p : Site → ℝ) (loc : Label → Site) : ℝ :=
  ∏ i, p (loc i)

noncomputable def ancestorMoment (p : Site → ℝ) (loc : Label → Site) (parent : Site)
    (marked : Finset Label) : ℝ :=
  ∏ i ∈ ancestorLabels marked, p (ancestorSite loc parent i)

omit [Fintype Site] [DecidableEq Site] in
theorem ancestorMoment_eq (p : Site → ℝ) (loc : Label → Site) (z : Site)
    (marked : Finset Label) :
    ancestorMoment p loc z marked =
      (∏ i ∈ univ \ marked, p (loc i)) * (if marked = ∅ then 1 else p z) := by
  have himage : (∏ i ∈ (univ \ marked).image some, p (ancestorSite loc z i)) =
      ∏ i ∈ univ \ marked, p (loc i) := by
    rw [prod_image (fun _ _ _ _ h ↦ Option.some.inj h)]
    rfl
  unfold ancestorMoment ancestorLabels
  by_cases h : marked = ∅
  · simp only [h, ite_true, union_empty, mul_one]
    simpa only [h] using himage
  · simp only [h, ite_false]
    rw [prod_union (by simp), prod_singleton, himage]
    rfl

private theorem sampleMoment_update_eq (e : Event Site) (p : Site → ℝ)
    (loc : Label → Site) (b : Bool) :
    sampleMoment (e.update p b) loc =
      ∑ marked ∈ (univ : Finset Label).powerset,
        e.markWeight loc marked * (∏ i ∈ univ \ marked, p (loc i)) *
          ((if b then 1 else 0 : ℝ) ^ marked.card) := by
  unfold sampleMoment Event.update
  rw [show (fun i : Label ↦ (1 - e.hit (loc i)) * p (loc i) +
      e.hit (loc i) * (if b then 1 else 0)) =
      (fun i ↦ e.hit (loc i) * (if b then 1 else 0) +
        (1 - e.hit (loc i)) * p (loc i)) from funext fun i ↦ add_comm _ _,
    prod_add]
  apply sum_congr rfl
  intro marked _
  simp only [Event.markWeight, prod_mul_distrib, prod_const]
  ring

omit [Fintype Label] in
private theorem averaged_parent_type (q : ℝ) (marked : Finset Label) :
    q * (1 : ℝ) ^ marked.card + (1 - q) * (0 : ℝ) ^ marked.card =
      if marked = ∅ then 1 else q := by
  by_cases hm : marked = ∅
  · simp [hm]
  · simp [hm, zero_pow (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr hm))]

theorem event_moment_duality (e : Event Site) (p : Site → ℝ) (loc : Label → Site) :
    e.forward p (fun q ↦ sampleMoment q loc) =
      e.backward loc (fun z marked ↦ ancestorMoment p loc z marked) := by
  unfold Event.forward Event.backward
  apply sum_congr rfl
  intro z _
  congr 1
  dsimp only
  rw [sampleMoment_update_eq, sampleMoment_update_eq]
  simp only [ite_true, Bool.false_eq_true, ite_false, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro marked _
  rw [ancestorMoment_eq, ← averaged_parent_type]
  ring

theorem pair_merger_mass (e : Event Site) (loc : Fin 2 → Site) :
    e.backward loc (fun _ marked ↦
      if ancestorLabelOf marked 0 = ancestorLabelOf marked 1 then 1 else 0) =
      e.hit (loc 0) * e.hit (loc 1) := by
  have hBoth (marked : Finset (Fin 2)) :
      ancestorLabelOf marked 0 = ancestorLabelOf marked 1 ↔ marked = univ := by
    rw [ancestorLabelOf_eq_iff, eq_univ_iff_forall, Fin.forall_fin_two]
    simp
  unfold Event.backward
  simp only [hBoth, mul_ite, mul_one, mul_zero]
  rw [show (∑ marked ∈ (univ : Finset (Fin 2)).powerset,
      if marked = univ then e.markWeight loc marked else 0) =
      e.markWeight loc univ by simp]
  rw [← sum_mul, e.parentWeight_sum, one_mul]
  simp [Event.markWeight, Fin.prod_univ_two]

end Rhone.Probability.SLFV
