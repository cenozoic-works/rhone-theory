/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.ARG.SequentialSpine

/-! # Finite variable-census forced ancestral records -/

@[expose] public section
open scoped BigOperators
namespace Rhone.Coalescent.ForcedAncestralRecord
open Rhone.Probability.FiniteDivergence
open Rhone.Coalescent.FiniteAncestralRecord
open Rhone.Coalescent.SequentialSpine

variable {T : ℕ} {N : Fin (T + 1) → ℕ} {A B : Type} [Fintype A] [Fintype B]

abbrev Roster (A : Type) (n : ℕ) := Fin n → A
abbrev Record (A B : Type) (n : ℕ) := B × (Fin n × A)
abbrev Row (N : Fin (T + 1) → ℕ) (A B : Type) (t : Fin T) :=
  Fin (N t.succ) → Record A B (N t.castSucc)

structure Model (N : Fin (T + 1) → ℕ) (A B : Type) [Fintype A] [Fintype B] where
  census_pos : ∀ t, 0 < N t
  founder : FiniteLaw (Roster A (N 0))
  kernel : Fin T → A → A → ℝ
  kernel_nonneg : ∀ t a b, 0 ≤ kernel t a b
  kernel_pos : ∀ t a, 0 < ∑ b, kernel t a b
  rest : (t : Fin T) → Roster A (N t.castSucc) → Fin (N t.castSucc) × A → FiniteLaw B
  potential : Fin (T + 1) → A → ℝ
  potential_pos : ∀ t a, 0 < potential t a
  potential_last : ∀ a, potential (Fin.last T) a = 1
  potential_step : ∀ t a,
    potential t.castSucc a = ∑ b, kernel t a b * potential t.succ b

theorem dependentTail_total {T : ℕ} (X : Fin (T + 1) → Type*)
    [∀ t, Fintype (X t)] (K : (t : Fin T) → X t.castSucc → X t.succ → ℝ)
    (c : Fin T → ℝ) (hc : ∀ t x, ∑ y, K t x y = c t) (x : X 0) :
    (∑ ys : (t : Fin T) → X t.succ, ∏ t, K t (Fin.cons x ys t.castSucc) (ys t)) =
      ∏ t, c t := by
  classical
  induction T with
  | zero => rw [Fintype.sum_unique]; simp
  | succ T ih =>
    rw [← (Fin.consEquiv (fun t : Fin (T + 1) => X t.succ)).sum_comp, Fintype.sum_prod_type]
    have h (y : X (0 : Fin (T + 1)).succ) (ys : (t : Fin T) → X t.succ.succ) :
        (∏ t : Fin (T + 1), K t
          (Fin.cons (α := X) x (Fin.cons (α := fun s => X s.succ) y ys) t.castSucc)
          (Fin.cons (α := fun s => X s.succ) y ys t)) =
        K 0 x y * ∏ t : Fin T,
          K t.succ (Fin.cons (α := fun s : Fin (T + 1) => X s.succ) y ys t.castSucc)
            (ys t) := by
      rw [Fin.prod_univ_succ]
      rfl
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, h, ← Finset.mul_sum]
    simp_rw [ih (fun t => X t.succ) (fun t => K t.succ) (fun t => c t.succ) (fun t => hc t.succ)]
    rw [Fin.prod_univ_succ, ← Finset.sum_mul, hc (0 : Fin (T + 1)) x]

namespace Model
variable (M : Model N A B)

noncomputable def founderMean (x : Roster A (N 0)) : ℝ :=
  (∑ j, M.potential 0 (x j)) / N 0

theorem founderMean_pos (x : Roster A (N 0)) : 0 < M.founderMean x := by
  unfold founderMean
  refine div_pos ?_ (by exact_mod_cast M.census_pos 0)
  let : Nonempty (Fin (N 0)) := ⟨⟨0, M.census_pos 0⟩⟩
  exact Finset.sum_pos (fun j _ => M.potential_pos 0 (x j)) Finset.univ_nonempty

noncomputable def founderLabel (x : Roster A (N 0)) : FiniteLaw (Fin (N 0)) :=
  doobRow (fun _ => 1) (fun j => M.potential 0 (x j)) (∑ j, M.potential 0 (x j))
    (by
      let : Nonempty (Fin (N 0)) := ⟨⟨0, M.census_pos 0⟩⟩
      exact Finset.sum_pos (fun j _ => M.potential_pos 0 (x j)) Finset.univ_nonempty)
    (fun _ => zero_le_one) (fun j => (M.potential_pos 0 (x j)).le) (by simp)

theorem founderLabel_mass (x : Roster A (N 0)) (j : Fin (N 0)) :
    (M.founderLabel x).mass j = M.potential 0 (x j) / ((N 0 : ℝ) * M.founderMean x) := by
  simp only [founderLabel, doobRow, one_mul, founderMean]
  rw [mul_div_cancel₀]
  exact_mod_cast Nat.ne_of_gt (M.census_pos 0)

noncomputable def den (t : Fin T) (x : Roster A (N t.castSucc)) : ℝ :=
  ∑ j : Fin (N t.castSucc), ∑ a, M.kernel t (x j) a

theorem den_pos (t : Fin T) (x : Roster A (N t.castSucc)) : 0 < M.den t x := by
  let : Nonempty (Fin (N t.castSucc)) := ⟨⟨0, M.census_pos _⟩⟩
  exact Finset.sum_pos (fun j _ => M.kernel_pos t (x j)) Finset.univ_nonempty

noncomputable def z (t : Fin T) (x : Roster A (N t.castSucc)) : ℝ :=
  M.den t x / N t.castSucc

noncomputable def ordinaryTrace (t : Fin T) (x : Roster A (N t.castSucc)) :
    FiniteLaw (Fin (N t.castSucc) × A) where
  mass p := M.kernel t (x p.1) p.2 / M.den t x
  nonneg p := div_nonneg (M.kernel_nonneg _ _ _) (M.den_pos _ _).le
  total := by
    rw [← Finset.sum_div, Fintype.sum_prod_type]
    exact div_self (M.den_pos _ _).ne'

noncomputable def ordinarySlot (t : Fin T) (x : Roster A (N t.castSucc)) :
    FiniteLaw (Record A B (N t.castSucc)) :=
  joinK (M.ordinaryTrace t x) (M.rest t x)

noncomputable def forcedSlot (t : Fin T) (x : Roster A (N t.castSucc))
    (j : Fin (N t.castSucc)) : FiniteLaw (Record A B (N t.castSucc)) := by
  classical
  exact joinK
    (forcedTrace j (M.kernel t (x j)) (M.potential t.succ)
      (M.potential t.castSucc (x j)) (M.potential_pos _ _)
      (M.kernel_nonneg _ _) (fun a => (M.potential_pos _ a).le)
      (M.potential_step _ _))
    (M.rest t x)

theorem forcedSlot_rn (t : Fin T) (x : Roster A (N t.castSucc))
    (j : Fin (N t.castSucc)) (r : Record A B (N t.castSucc)) :
    (M.forcedSlot t x j).mass r = (M.ordinarySlot t x).mass r *
      (if r.2.1 = j then M.den t x * M.potential t.succ r.2.2 /
        M.potential t.castSucc (x j) else 0) := by
  classical
  simp only [forcedSlot, ordinarySlot, joinK]
  rw [forcedTrace_rn j (M.ordinaryTrace t x) (fun i => M.kernel t (x i)) _
    (M.den t x) _ (M.den_pos _ _).ne' _ _ _ _ (fun _ => rfl)]
  ring

noncomputable def ordinaryRow (t : Fin T) (x : Roster A (N t.castSucc)) :
    FiniteLaw (Row N A B t) :=
  slotProduct (fun _ => M.ordinarySlot t x)

noncomputable def forcedRow {k : ℕ} (t : Fin T) (x : Roster A (N t.castSucc))
    (old : Fin k → Fin (N t.castSucc)) (new : Fin k → Fin (N t.succ)) :
    FiniteLaw (Row N A B t) := by
  classical
  exact slotProduct (fun j => if h : ∃ i, new i = j then
    M.forcedSlot t x (old (Classical.choose h)) else M.ordinarySlot t x)

noncomputable def keptRow {k : ℕ} (t : Fin T) (x : Roster A (N t.castSucc))
    (old : Fin k → Fin (N t.castSucc)) (out : (Fin k → Fin (N t.succ)) × Row N A B t) : ℝ := by
  classical
  exact retainedRow (uniformEndpoints (M.census_pos t.succ) k)
    (M.forcedRow t x old) Function.Injective out

theorem keptRow_total {k : ℕ} (t : Fin T) (x : Roster A (N t.castSucc))
    (old : Fin k → Fin (N t.castSucc)) :
    (∑ out, M.keptRow t x old out) =
        ((N t.succ).descFactorial k : ℝ) * (1 / (N t.succ : ℝ)) ^ k := by
  classical
  unfold keptRow
  rw [retainedRow_sum]
  exact injectiveLabels_mass _ _

private theorem tag_product {n k : ℕ} (u : Fin k → Fin n)
    (hu : Function.Injective u) (g : Fin n → Fin k → ℝ) :
    (∏ j, if h : ∃ i, u i = j then g j (Classical.choose h) else 1) =
      ∏ i, g (u i) i := by
  classical
  let f : Fin n → ℝ := fun j => if h : ∃ i, u i = j then g j (Classical.choose h) else 1
  change (∏ j, f j) = _
  rw [← Finset.prod_subset (s₁ := Finset.univ.image u) (by simp : _ ⊆ Finset.univ)]
  · rw [Finset.prod_image hu.injOn]
    apply Finset.prod_congr rfl
    intro i _
    have h : ∃ i', u i' = u i := ⟨i, rfl⟩
    change (if h : ∃ i', u i' = u i then g (u i) (Classical.choose h) else 1) = _
    rw [dite_eq_left h, hu (Classical.choose_spec h)]
  · intro j _ hj
    have hn : ¬ ∃ i, u i = j := by simpa using hj
    simp [f, hn]

theorem forcedRow_rn {k : ℕ} (t : Fin T) (x : Roster A (N t.castSucc))
    (u : Fin k → Fin (N t.castSucc)) (v : Fin k → Fin (N t.succ))
    (hv : Function.Injective v) (row : Row N A B t) :
    (M.forcedRow t x u v).mass row = (M.ordinaryRow t x).mass row *
      ∏ i, if (row (v i)).2.1 = u i then
        M.den t x * M.potential t.succ (row (v i)).2.2 / M.potential t.castSucc (x (u i))
        else 0 := by
  classical
  let g : Fin (N t.succ) → Fin k → ℝ := fun j i =>
    if (row j).2.1 = u i then M.den t x * M.potential t.succ (row j).2.2 /
      M.potential t.castSucc (x (u i)) else 0
  have hf (j : Fin (N t.succ)) :
      (if h : ∃ i, v i = j then M.forcedSlot t x (u (Classical.choose h))
        else M.ordinarySlot t x).mass (row j) =
      (M.ordinarySlot t x).mass (row j) *
        (if h : ∃ i, v i = j then g j (Classical.choose h) else 1) := by
    by_cases h : ∃ i, v i = j
    · simp only [dite_eq_left h, forcedSlot_rn, g]
    · simp [h]
  simp only [forcedRow, ordinaryRow, slotProduct, hf, Finset.prod_mul_distrib]
  rw [tag_product v hv g]
abbrev History (N : Fin (T + 1) → ℕ) (A B : Type) :=
  Roster A (N 0) × ((t : Fin T) → Row N A B t)

def roster (ω : History N A B) : (t : Fin (T + 1)) → Roster A (N t) :=
  Fin.cons ω.1 fun t j => (ω.2 t j).2.2

def links (ω : History N A B) : ParentMaps N := fun t j => (ω.2 t j).2.1

noncomputable def historyMass (ω : History N A B) : ℝ :=
  M.founder.mass ω.1 * ∏ t, (M.ordinaryRow t (roster ω t.castSucc)).mass (ω.2 t)

noncomputable def forcedMass {k : ℕ} (ω : History N A B) (w : Word N k) : ℝ :=
  (joinK M.founder fun x => slotProduct fun _ : Fin k => M.founderLabel x).mass (w 0, ω.1) *
    ∏ t : Fin T, M.keptRow t (roster ω t.castSucc) (w t.castSucc) (w t.succ, ω.2 t)

noncomputable def zeta (ω : History N A B) : ℝ :=
  (∏ t : Fin T, M.z t (roster ω t.castSucc)) / M.founderMean ω.1

private theorem keptCell {k : ℕ} (ω : History N A B) (w : Word N k) (t : Fin T) :
    M.keptRow t (roster ω t.castSucc) (w t.castSucc) (w t.succ, ω.2 t) =
      if Function.Injective (w t.succ) ∧
          (∀ i, w t.castSucc i = links ω t (w t.succ i)) then
        (M.ordinaryRow t (roster ω t.castSucc)).mass (ω.2 t) *
          ∏ i, (((N t.castSucc : ℝ) * M.z t (roster ω t.castSucc)) / N t.succ) *
            (M.potential t.succ (roster ω t.succ (w t.succ i)) /
              M.potential t.castSucc (roster ω t.castSucc (w t.castSucc i)))
      else 0 := by
  classical
  unfold keptRow retainedRow
  by_cases h : Function.Injective (w t.succ)
  · simp only [h, ite_true, true_and]
    rw [M.forcedRow_rn _ _ _ _ h]
    by_cases e : ∀ i, w t.castSucc i = links ω t (w t.succ i)
    · rw [ite_eq_left e]
      simp only [uniformEndpoints]
      have hpow : (∏ _ : Fin k, (1 / (N t.succ : ℝ))) =
          (1 / (N t.succ : ℝ)) ^ k := by simp
      rw [← hpow]
      rw [mul_left_comm, ← Finset.prod_mul_distrib]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      have hn : (N t.castSucc : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (M.census_pos _)
      have he : (ω.2 t (w t.succ i)).2.1 = w t.castSucc i := (e i).symm
      rw [ite_eq_left he]
      unfold z
      simp only [roster, Fin.cons_succ]
      field_simp [hn]
    · rw [ite_eq_right e]
      obtain ⟨i, hi⟩ := not_forall.mp e
      have he : (ω.2 t (w t.succ i)).2.1 ≠ w t.castSucc i := Ne.symm hi
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right he), mul_zero, mul_zero]
  · simp [h]

open Classical in
theorem forcedMass_eq {k : ℕ} (ω : History N A B) (w : Word N k) :
    M.forcedMass ω w =
      if laterDistinct w ∧ trace (links ω) (w (Fin.last T)) = w then
        M.zeta ω ^ k * (M.historyMass ω * (1 / (N (Fin.last T) : ℝ)) ^ k)
      else 0 := by
  classical
  have hh : ∀ t i, M.potential t (roster ω t (w t i)) ≠ 0 :=
    fun t i => (M.potential_pos t _).ne'
  have hn (t : Fin (T+1)) : (N t : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (M.census_pos t)
  have ht : (∀ t : Fin T, Function.Injective (w t.succ) ∧
      ∀ i, w t.castSucc i = links ω t (w t.succ i)) ↔
      laterDistinct w ∧ trace (links ω) (w (Fin.last T)) = w := by
    constructor
    · intro h
      exact ⟨fun t => (h t).1, trace_eq_of_links _ _ fun t => (h t).2⟩
    · rintro ⟨hd, ht⟩ t
      refine ⟨hd t, fun i => ?_⟩
      conv_lhs => rw [← ht, trace_castSucc, ht]
  unfold forcedMass zeta historyMass
  have hmass := forcedWord_mass_eq (fun t => N t) (fun t => M.z t (roster ω t.castSucc))
    (fun t i => M.potential t (roster ω t (w t i))) (M.founderMean ω.1) hn hh
    (M.founderMean_pos ω.1).ne' (fun i => M.potential_last _)
    (M.founder.mass ω.1)
    ((joinK M.founder fun x => slotProduct fun _ : Fin k => M.founderLabel x).mass (w 0, ω.1))
    (fun t => (M.ordinaryRow t (roster ω t.castSucc)).mass (ω.2 t))
    (fun t => M.keptRow t (roster ω t.castSucc) (w t.castSucc) (w t.succ, ω.2 t))
    (fun t => Function.Injective (w t.succ) ∧
      ∀ i, w t.castSucc i = links ω t (w t.succ i))
    (by simp only [joinK, slotProduct, founderLabel_mass, roster, Fin.cons_zero])
    (M.keptCell ω w)
  simpa only [ht] using hmass

abbrev State (N : Fin (T + 1) → ℕ) (A B : Type) : Fin (T + 1) → Type _ :=
  Fin.cons (Roster A (N 0)) (Row N A B)

def stateRoster (t : Fin (T + 1)) : State N A B t → Roster A (N t) :=
  Fin.cases (motive := fun t => State N A B t → Roster A (N t))
    id (fun _ r j => (r j).2.2) t

noncomputable instance (t : Fin (T + 1)) : Fintype (State N A B t) :=
  Fin.cases (motive := fun s => Fintype (State N A B s))
    (show Fintype (Roster A (N 0)) from inferInstance)
    (fun (j : Fin T) => show Fintype (Row N A B j) from inferInstance) t

omit [Fintype A] [Fintype B] in
private theorem stateRoster_cons (x : Roster A (N 0)) (rows : (t : Fin T) → Row N A B t)
    (t : Fin (T + 1)) :
    stateRoster t (Fin.cons (α := State N A B) x rows t) = roster (x, rows) t := by
  induction t using Fin.cases <;> rfl

open Classical in
theorem historyMass_total : ∑ ω, M.historyMass ω = 1 := by
  classical
  let K (t : Fin T) (x : State N A B t.castSucc) (y : State N A B t.succ) :=
    (M.ordinaryRow t (stateRoster t.castSucc x)).mass y
  have h (x : Roster A (N 0)) :
      (∑ rows : (t : Fin T) → Row N A B t,
        ∏ t, (M.ordinaryRow t (roster (x, rows) t.castSucc)).mass (rows t)) = 1 := by
    calc
      _ = ∑ rows : (t : Fin T) → Row N A B t,
          ∏ t, K t (Fin.cons (α := State N A B) x rows t.castSucc) (rows t) := by
        apply Finset.sum_congr rfl
        intro rows _
        apply Finset.prod_congr rfl
        intro t _
        exact congrArg (fun r => (M.ordinaryRow t r).mass (rows t))
          (stateRoster_cons x rows t.castSucc).symm
      _ = 1 := by
        have hK := dependentTail_total (State N A B) K (fun _ => 1)
          (fun t x => (M.ordinaryRow t (stateRoster t.castSucc x)).total) x
        rw [Finset.prod_const_one] at hK
        refine Eq.trans ?_ hK
        exact Fintype.sum_equiv (Equiv.refl ((t : Fin T) → Row N A B t)) _ _ (fun _ => rfl)
  rw [Fintype.sum_prod_type]
  simp_rw [historyMass, ← Finset.mul_sum, h, mul_one]
  exact M.founder.total

noncomputable def ordinaryHistory : FiniteLaw (History N A B) where
  mass := M.historyMass
  nonneg _ω := mul_nonneg (M.founder.nonneg _) (Finset.prod_nonneg fun t _ =>
    (M.ordinaryRow t _).nonneg _)
  total := M.historyMass_total

open Classical in
theorem forcedMass_marked {k : ℕ} (ω : History N A B) (w : Word N k) :
    M.forcedMass ω w =
      if laterDistinct w then M.zeta ω ^ k *
        (markedLaw M.ordinaryHistory links (M.census_pos (Fin.last T)) k).mass (ω, w)
      else 0 := by
  classical
  rw [M.forcedMass_eq, markedLaw_mass]
  by_cases hd : laterDistinct w
  · by_cases ht : trace (links ω) (w (Fin.last T)) = w <;> simp [hd, ht, ordinaryHistory]
  · simp [hd]

theorem zeta_pos (ω : History N A B) : 0 < M.zeta ω := by
  unfold zeta
  refine div_pos (Finset.prod_pos fun t _ => ?_) (M.founderMean_pos ω.1)
  exact div_pos (M.den_pos t _) (by exact_mod_cast M.census_pos t.castSucc)

open Classical in
theorem inverseWeight_retained {k : ℕ} (F : History N A B → Word N k → ℝ) :
    (∑ ω, ∑ w, M.forcedMass ω w * (F ω w / M.zeta ω ^ k)) =
      ∑ ω, ∑ w, if laterDistinct w then
        (markedLaw M.ordinaryHistory links (M.census_pos (Fin.last T)) k).mass (ω, w) * F ω w
      else 0 := by
  classical
  apply Finset.sum_congr rfl
  intro ω _
  apply Finset.sum_congr rfl
  intro w _
  by_cases hd : laterDistinct w
  · simp only [M.forcedMass_marked, hd, ite_true]
    have hz : M.zeta ω ^ k ≠ 0 := pow_ne_zero k (M.zeta_pos ω).ne'
    field_simp [hz]
  · simp [M.forcedMass_marked, hd]

abbrev MarkedState (N : Fin (T + 1) → ℕ) (A B : Type) (k : ℕ)
    (t : Fin (T + 1)) := (Fin k → Fin (N t)) × State N A B t

abbrev ForcedStage (N : Fin (T + 1) → ℕ) (A B : Type) (k : ℕ) (t : Fin T) :=
  MarkedState N A B k t.succ

omit [Fintype A] [Fintype B] in
private theorem forcedState_snd {k : ℕ} (i : MarkedState N A B k 0)
    (out : (t : Fin T) → ForcedStage N A B k t) (t : Fin (T + 1)) :
    (Fin.cons (α := MarkedState N A B k) i out t).2 =
      Fin.cons (α := State N A B) i.2 (fun s => (out s).2) t := by
  induction t using Fin.cases <;> rfl

omit [Fintype A] [Fintype B] in
private theorem forcedState_fst {k : ℕ} (i : MarkedState N A B k 0)
    (out : (t : Fin T) → ForcedStage N A B k t) (t : Fin (T + 1)) :
    (Fin.cons (α := MarkedState N A B k) i out t).1 =
      (Fin.cons (α := fun s => Fin k → Fin (N s)) i.1 (fun s => (out s).1)) t := by
  induction t using Fin.cases <;> rfl

noncomputable def survival (k : ℕ) : ℝ :=
  ∏ t : Fin T, ((N t.succ).descFactorial k : ℝ) * (1 / (N t.succ : ℝ)) ^ k

set_option maxHeartbeats 800000 in
theorem forcedMass_initial {k : ℕ} (i : MarkedState N A B k 0) :
    (∑ out : (t : Fin T) → ForcedStage N A B k t,
      M.forcedMass (i.2, fun t => (out t).2) (Fin.cons i.1 fun t => (out t).1)) =
      (joinK M.founder fun x => slotProduct fun _ : Fin k => M.founderLabel x).mass i *
        survival (N := N) k := by
  classical
  let K (t : Fin T) (x : MarkedState N A B k t.castSucc)
      (y : MarkedState N A B k t.succ) := M.keptRow t (stateRoster t.castSucc x.2) x.1 y
  unfold forcedMass survival
  simp only [Fin.cons_zero, Fin.cons_succ, ← Finset.mul_sum]
  congr 1
  calc
    _ = ∑ out : (t : Fin T) → ForcedStage N A B k t,
        ∏ t, K t (Fin.cons (α := MarkedState N A B k) i out t.castSucc) (out t) := by
      apply Finset.sum_congr rfl
      intro out _
      apply Finset.prod_congr rfl
      intro t _
      have hr : stateRoster t.castSucc
          (Fin.cons (α := MarkedState N A B k) i out t.castSucc).2 =
          roster (i.2, fun t => (out t).2) t.castSucc :=
        (congrArg (stateRoster t.castSucc) (forcedState_snd i out t.castSucc)).trans
          (stateRoster_cons i.2 (fun t => (out t).2) t.castSucc)
      have hm := forcedState_fst i out t.castSucc
      exact (congrArg₂ (fun r labels => M.keptRow t r labels (out t)) hr hm).symm
    _ = _ := by
      have hK := dependentTail_total (MarkedState N A B k) K
        (fun t => ((N t.succ).descFactorial k : ℝ) * (1 / (N t.succ : ℝ)) ^ k)
        (fun t x => M.keptRow_total t _ x.1) i
      refine Eq.trans ?_ hK
      exact Fintype.sum_equiv (Equiv.refl ((t : Fin T) → ForcedStage N A B k t)) _ _
        (fun _ => rfl)

theorem forcedMass_total (k : ℕ) :
    (∑ i : MarkedState N A B k 0, ∑ out : (t : Fin T) → ForcedStage N A B k t,
      M.forcedMass (i.2, fun t => (out t).2) (Fin.cons i.1 fun t => (out t).1)) =
      survival (N := N) k := by
  simp_rw [forcedMass_initial]
  change (∑ i : (Fin k → Fin (N 0)) × Roster A (N 0),
    (joinK M.founder fun x => slotProduct fun _ : Fin k => M.founderLabel x).mass i *
      survival (N := N) k) = _
  rw [← Finset.sum_mul, (joinK _ _).total, one_mul]

end Model
end Rhone.Coalescent.ForcedAncestralRecord
