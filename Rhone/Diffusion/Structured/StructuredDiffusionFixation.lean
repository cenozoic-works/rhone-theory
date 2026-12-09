/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.Structured.BlytheMigrationClock
public import Rhone.MarkovChain.JumpProcesses.RateFundamentalReward
public import Rhone.MarkovChain.RateReach
public import Rhone.Diffusion.KimuraOhtaAbsorption

/-!
# Structured neutral Wright–Fisher diffusion fixation probability and absorption time

Source: blythe2007_subdivided, sec. 1.2 eq. (7), sec. 2 eqs. (13)–(15), sec. 3 eqs. (19)–(22). -/

@[expose] public section
noncomputable section

namespace Rhone.Diffusion.StructuredDiffusionFixation

open Finset MeasureTheory Matrix MarkovChain BlytheMigrationClock
open scoped ENNReal

variable {D : Type*} [Fintype D]

/-- Backward migration stationarity for a finite deme graph. -/
def IsBackwardStationary (μ : D → D → ℝ) (π : D → ℝ) : Prop :=
  ∀ j : D, ∑ k : D, π k * μ k j = π j * ∑ k : D, μ j k

/-- Linear drift of the neutral structured Wright–Fisher diffusion generator. -/
def structuredDiffusionLinearDrift (μ : D → D → ℝ) (w x : D → ℝ) : ℝ :=
  ∑ k : D, ∑ j : D, μ k j * (x j - x k) * w k

/-- Source: blythe2007_subdivided, sec. 1.2, eq. (7), p. 4. -/
theorem structuredDiffusionLinearDrift_eq_sum_balance (μ : D → D → ℝ) (w x : D → ℝ) :
    structuredDiffusionLinearDrift μ w x =
      ∑ j : D, (∑ k : D, w k * μ k j - w j * ∑ k : D, μ j k) * x j := by
  unfold structuredDiffusionLinearDrift
  have hsplit : ∀ k : D, ∑ j : D, μ k j * (x j - x k) * w k =
      (∑ j : D, (w k * μ k j) * x j) - (w k * ∑ j : D, μ k j) * x k := by
    intro k
    have h1 : ∀ j : D, μ k j * (x j - x k) * w k =
        (w k * μ k j) * x j - (w k * μ k j) * x k := fun j => by ring
    simp_rw [h1]
    rw [Finset.sum_sub_distrib]
    congr 1
    rw [← Finset.sum_mul, ← Finset.mul_sum]
  simp_rw [hsplit]
  rw [Finset.sum_sub_distrib]
  conv_lhs =>
    arg 1
    rw [Finset.sum_comm]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul, ← sub_mul]

/-- Source: blythe2007_subdivided, sec. 1.2, eq. (7), p. 4. -/
theorem structuredDiffusionLinearDrift_eq_zero_of_stationary {μ : D → D → ℝ} {π : D → ℝ}
    (hπ : IsBackwardStationary μ π) (x : D → ℝ) :
    structuredDiffusionLinearDrift μ π x = 0 := by
  rw [structuredDiffusionLinearDrift_eq_sum_balance]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [hπ j, sub_self, zero_mul]

/-- Source: blythe2007_subdivided, sec. 1.2, eq. (7), p. 4. -/
theorem structuredDiffusionLinearDrift_iff_stationary (μ : D → D → ℝ) (w : D → ℝ) :
    (∀ x : D → ℝ, structuredDiffusionLinearDrift μ w x = 0) ↔ IsBackwardStationary μ w := by
  classical
  constructor
  · intro h j
    have hj := h (fun i => if i = j then 1 else 0)
    rw [structuredDiffusionLinearDrift_eq_sum_balance] at hj
    have hterm : ∀ i : D,
        (∑ k : D, w k * μ k i - w i * ∑ k : D, μ i k) * (if i = j then (1 : ℝ) else 0) =
          if i = j then ∑ k : D, w k * μ k j - w j * ∑ k : D, μ j k else 0 := by
      intro i
      by_cases hij : i = j
      · subst hij
        simp
      · simp [hij]
    simp_rw [hterm] at hj
    rw [Finset.sum_ite_eq', ite_eq_left (mem_univ j)] at hj
    linarith
  · intro h x
    exact structuredDiffusionLinearDrift_eq_zero_of_stationary h x

/-- Source: blythe2007_subdivided, sec. 1.2, eq. (7), p. 4. -/
theorem uniform_isBackwardStationary_of_symmetric {μ : D → D → ℝ}
    (hsym : ∀ i j, μ i j = μ j i) :
    IsBackwardStationary μ (fun _ => (1 : ℝ) / Fintype.card D) := by
  intro j
  rw [← Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => hsym k j

/-- Source: blythe2007_subdivided, sec. 1.2, eq. (7), p. 4. -/
theorem structuredDiffusionLinearDrift_uniform_of_symmetric {μ : D → D → ℝ}
    (hsym : ∀ i j, μ i j = μ j i) (x : D → ℝ) :
    structuredDiffusionLinearDrift μ (fun _ => (1 : ℝ) / Fintype.card D) x = 0 :=
  structuredDiffusionLinearDrift_eq_zero_of_stationary
    (uniform_isBackwardStationary_of_symmetric hsym) x

/-! ### Two-deme and three-deme generator examples and direction witnesses -/

def twoDemeExampleRates : Fin 2 → Fin 2 → ℝ
  | 0, 1 => 1
  | 1, 0 => 2
  | _, _ => 0

def twoDemeExampleStationary : Fin 2 → ℝ := ![2 / 3, 1 / 3]

/-- Source: blythe2007_subdivided, sec. 1.2, eq. (7), p. 4. -/
theorem twoDemeExample_backward_stationary : IsBackwardStationary twoDemeExampleRates twoDemeExampleStationary := by
  intro j
  fin_cases j <;> norm_num [twoDemeExampleRates, twoDemeExampleStationary, Fin.sum_univ_two]

/-- Source: blythe2007_subdivided, sec. 1.2, eq. (7), p. 4. -/
theorem twoDemeExample_drift_zero (x : Fin 2 → ℝ) :
    structuredDiffusionLinearDrift twoDemeExampleRates twoDemeExampleStationary x = 0 :=
  structuredDiffusionLinearDrift_eq_zero_of_stationary twoDemeExample_backward_stationary x

/-- Source: blythe2007_subdivided, sec. 1.2, eq. (7), p. 4. -/
theorem twoDemeExample_transposed_drift (x : Fin 2 → ℝ) :
    structuredDiffusionLinearDrift twoDemeExampleRates (fun _ => (1 / 2 : ℝ)) x =
      x 0 / 2 - x 1 / 2 := by
  unfold structuredDiffusionLinearDrift
  simp only [Fin.sum_univ_two, twoDemeExampleRates]
  ring

def threeDemeExampleRates : Fin 3 → Fin 3 → ℝ
  | 0, 1 => 1
  | 0, 2 => 2
  | 1, 0 => 1 / 2
  | 1, 2 => 1
  | 2, 0 => 3
  | 2, 1 => 1
  | _, _ => 0

def threeDemeExampleStationary : Fin 3 → ℝ := ![1 / 3, 2 / 5, 4 / 15]

/-- Source: blythe2007_subdivided, sec. 1.2, eq. (7), p. 4. -/
theorem threeDemeExample_backward_stationary : IsBackwardStationary threeDemeExampleRates threeDemeExampleStationary := by
  intro j
  fin_cases j <;>
    norm_num [threeDemeExampleRates, threeDemeExampleStationary, Fin.sum_univ_three, Matrix.cons_val_two]

/-- Source: blythe2007_subdivided, sec. 1.2, eq. (7), p. 4. -/
theorem threeDemeExample_drift_zero (x : Fin 3 → ℝ) :
    structuredDiffusionLinearDrift threeDemeExampleRates threeDemeExampleStationary x = 0 :=
  structuredDiffusionLinearDrift_eq_zero_of_stationary threeDemeExample_backward_stationary x

/-- Source: blythe2007_subdivided, sec. 1.2, eq. (7), p. 4. -/
theorem threeDemeExample_transposed_drift (x : Fin 3 → ℝ) :
    structuredDiffusionLinearDrift threeDemeExampleRates (fun _ => (1 / 3 : ℝ)) x =
      x 0 / 6 + x 1 / 6 - x 2 / 3 := by
  unfold structuredDiffusionLinearDrift
  simp only [Fin.sum_univ_three, threeDemeExampleRates]
  ring

/-! ### Continuous-time Blythe slow-migration founder copying chain -/

variable [DecidableEq D]

abbrev Colouring (D : Type*) := D → Bool

def allTrue (D : Type*) : Colouring D := fun _ => true

def allFalse (D : Type*) : Colouring D := fun _ => false

def consensus (D : Type*) [Fintype D] : Finset (Colouring D) := {allTrue D, allFalse D}

def flipColouring (x : Colouring D) : Colouring D := fun i => !x i

def flipEquiv (D : Type*) : Colouring D ≃ Colouring D where
  toFun := flipColouring
  invFun := flipColouring
  left_inv x := funext fun i => Bool.not_not (x i)
  right_inv x := funext fun i => Bool.not_not (x i)

def MigAdj (μ : D → D → ℝ) (i j : D) : Prop := i ≠ j ∧ 0 < μ i j

def MigIrreducible (μ : D → D → ℝ) : Prop :=
  ∀ a b : D, Relation.ReflTransGen (MigAdj μ) a b

def copyEventRate (μ : D → D → ℝ) (x y : Colouring D) : ℝ :=
  ∑ i : D, ∑ j : D, if i ≠ j ∧ copy i j x = y then μ i j else 0

theorem copyEventRate_nonneg {μ : D → D → ℝ} (hμ : ∀ i j, i ≠ j → 0 ≤ μ i j)
    (x y : Colouring D) : 0 ≤ copyEventRate μ x y := by
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  split_ifs with h
  · exact hμ i j h.1
  · exact le_rfl

/-- Continuous-time Blythe founder copying chain on `{0, 1}^D`. -/
def founderChain (μ : D → D → ℝ) (hμ : ∀ i j, i ≠ j → 0 ≤ μ i j) :
    RateChain (Colouring D) where
  Q x y := copyEventRate μ x y - if y = x then ∑ z, copyEventRate μ x z else 0
  off_diag_nonneg x y h := by
    rw [ite_eq_right h.symm, sub_zero]
    exact copyEventRate_nonneg hμ x y
  row_sum x := by simp [Finset.sum_sub_distrib, Finset.sum_ite_eq']

/-- Source: blythe2007_subdivided, sec. 2, eq. (13), p. 5. -/
theorem founderChain_generator_apply {μ : D → D → ℝ} (hμ : ∀ i j, i ≠ j → 0 ≤ μ i j)
    (x : Colouring D) (f : Colouring D → ℝ) :
    ∑ y : Colouring D, (founderChain μ hμ).Q x y * f y =
      ∑ i : D, ∑ j : D, if i ≠ j then μ i j * (f (copy i j x) - f x) else 0 := by
  have h1 : ∀ y : Colouring D, (founderChain μ hμ).Q x y * f y =
      copyEventRate μ x y * f y -
        (if y = x then (∑ z, copyEventRate μ x z) * f x else 0) := by
    intro y
    change (copyEventRate μ x y - if y = x then ∑ z, copyEventRate μ x z else 0) * f y = _
    by_cases h : y = x
    · subst h
      simp [sub_mul]
    · simp [h]
  simp_rw [h1]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', ite_eq_left (mem_univ x),
    Finset.sum_mul, ← Finset.sum_sub_distrib]
  have h2 : ∀ y : Colouring D, copyEventRate μ x y * f y - copyEventRate μ x y * f x =
      ∑ i : D, ∑ j : D, if i ≠ j ∧ copy i j x = y then μ i j * (f y - f x) else 0 := by
    intro y
    rw [← mul_sub, copyEventRate, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  simp_rw [h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i ≠ j
  · rw [ite_eq_left hij]
    have hterm : ∀ y : Colouring D,
        (if i ≠ j ∧ copy i j x = y then μ i j * (f y - f x) else 0) =
          if copy i j x = y then μ i j * (f (copy i j x) - f x) else 0 := by
      intro y
      by_cases hy : copy i j x = y
      · subst hy
        simp [hij]
      · simp [hy]
    simp_rw [hterm]
    rw [Finset.sum_ite_eq, ite_eq_left (mem_univ (copy i j x))]
  · rw [ite_eq_right hij]
    refine Finset.sum_eq_zero fun y _ => ?_
    simp [hij]

omit [Fintype D] in
private theorem copy_allTrue (i j : D) : copy i j (allTrue D) = allTrue D :=
  funext fun k => by simp [copy, allTrue]

omit [Fintype D] in
private theorem copy_allFalse (i j : D) : copy i j (allFalse D) = allFalse D :=
  funext fun k => by simp [copy, allFalse]

/-- Source: blythe2007_subdivided, sec. 2, eq. (13), p. 5. -/
theorem consensus_isAbsorbingSet {μ : D → D → ℝ} (hμ : ∀ i j, i ≠ j → 0 ≤ μ i j) :
    (founderChain μ hμ).jumpChain.IsAbsorbingSet (consensus D) := by
  apply RateChain.jumpChain_isAbsorbingSet
  intro x hx
  have hfix : ∀ i j : D, copy i j x = x := by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact copy_allTrue
    · rw [Finset.mem_singleton.mp hx]
      exact copy_allFalse
  rw [RateChain.rate_eq_sum]
  refine Finset.sum_eq_zero fun y hy => ?_
  have hne : x ≠ y := (Finset.ne_of_mem_erase hy).symm
  change copyEventRate μ x y - (if y = x then ∑ z, copyEventRate μ x z else 0) = 0
  rw [ite_eq_right hne.symm, sub_zero, copyEventRate]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  rw [hfix i j]
  simp [hne]

omit [Fintype D] [DecidableEq D] in
private theorem exists_boundary_edge {μ : D → D → ℝ} {a b : D}
    (hpath : Relation.ReflTransGen (MigAdj μ) a b) {x : Colouring D}
    (ha : x a = false) (hb : x b = true) :
    ∃ u v : D, MigAdj μ u v ∧ x u = false ∧ x v = true := by
  induction hpath with
  | refl =>
    rw [ha] at hb
    cases hb
  | @tail c d _ hcd ih =>
    cases hxc : x c
    · exact ⟨c, d, hcd, hxc, hb⟩
    · exact ih hxc

private theorem adj_copy_of_ne {μ : D → D → ℝ} (hμ : ∀ i j, i ≠ j → 0 ≤ μ i j)
    {x : Colouring D} {u v : D} (huv : MigAdj μ u v) (hdiff : x u ≠ x v) :
    (founderChain μ hμ).Adj x (copy u v x) := by
  have hne : x ≠ copy u v x := by
    intro h
    have hu := congrFun h u
    simp only [copy, Function.comp, parent, ↓reduceIte] at hu
    exact hdiff hu
  refine ⟨hne, ?_⟩
  change 0 < copyEventRate μ x (copy u v x) -
    if copy u v x = x then ∑ z, copyEventRate μ x z else 0
  rw [ite_eq_right hne.symm, sub_zero, copyEventRate]
  have hinner : (if u ≠ v ∧ copy u v x = copy u v x then μ u v else 0) ≤
      ∑ j : D, if u ≠ j ∧ copy u j x = copy u v x then μ u j else 0 :=
    Finset.single_le_sum
      (f := fun j : D => if u ≠ j ∧ copy u j x = copy u v x then μ u j else 0)
      (fun j _ => by
        split_ifs with h
        · exact hμ u j h.1
        · exact le_rfl)
      (mem_univ v)
  have houter : (∑ j : D, if u ≠ j ∧ copy u j x = copy u v x then μ u j else 0) ≤
      ∑ i : D, ∑ j : D, if i ≠ j ∧ copy i j x = copy u v x then μ i j else 0 :=
    Finset.single_le_sum
      (f := fun i : D => ∑ j : D, if i ≠ j ∧ copy i j x = copy u v x then μ i j else 0)
      (fun i _ => Finset.sum_nonneg fun j _ => by
        split_ifs with h
        · exact hμ i j h.1
        · exact le_rfl)
      (mem_univ u)
  rw [ite_eq_left ⟨huv.1, rfl⟩] at hinner
  exact lt_of_lt_of_le huv.2 (hinner.trans houter)

/-- Source: blythe2007_subdivided, sec. 2, eq. (13), p. 5. -/
theorem founderChain_reaches_consensus {μ : D → D → ℝ} (hμ : ∀ i j, i ≠ j → 0 ≤ μ i j)
    (hirr : MigIrreducible μ) :
    (founderChain μ hμ).jumpChain.Reaches (consensus D) := by
  apply RateChain.reaches_of_reflTransGen
  intro x
  by_cases hfalse : x = allFalse D
  · exact ⟨allFalse D, by simp [consensus], hfalse ▸ Relation.ReflTransGen.refl⟩
  · have hex : ∃ r : D, x r = true := by
      by_contra hall
      apply hfalse
      funext i
      cases hxi : x i
      · rfl
      · exact (hall ⟨i, hxi⟩).elim
    obtain ⟨r, hr⟩ := hex
    clear hfalse
    induction hcard : (univ.filter fun i => x i = false).card
        using Nat.strong_induction_on generalizing x with
    | h k ih =>
      by_cases h0 : (univ.filter fun i => x i = false) = ∅
      · have htrue : x = allTrue D := by
          funext i
          cases hxi : x i
          · have hmem : i ∈ univ.filter fun j => x j = false :=
              mem_filter.mpr ⟨mem_univ i, hxi⟩
            rw [h0] at hmem
            exact (Finset.notMem_empty i hmem).elim
          · rfl
        exact ⟨allTrue D, by simp [consensus], htrue ▸ Relation.ReflTransGen.refl⟩
      · obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr h0
        have hxb : x b = false := (mem_filter.mp hb).2
        obtain ⟨u, v, huv, hxu, hxv⟩ := exists_boundary_edge (hirr b r) hxb hr
        let x' : Colouring D := copy u v x
        have hr' : x' r = true := by
          have hru : r ≠ u := by
            intro h
            rw [h, hxu] at hr
            cases hr
          simp only [x', copy, Function.comp, parent, hru, ↓reduceIte, hr]
        have hfilt : (univ.filter fun i => x' i = false) =
            (univ.filter fun i => x i = false).erase u := by
          ext i
          simp only [mem_filter, mem_univ, true_and, mem_erase, x', copy, Function.comp, parent]
          by_cases hiu : i = u
          · subst hiu
            simp [hxv]
          · simp [hiu]
        have hlt : (univ.filter fun i => x' i = false).card <
            (univ.filter fun i => x i = false).card := by
          rw [hfilt]
          exact Finset.card_erase_lt_of_mem (mem_filter.mpr ⟨mem_univ u, hxu⟩)
        obtain ⟨a, ha, hpath⟩ := ih _ (hcard ▸ hlt) x' hr' rfl
        have hadj : (founderChain μ hμ).Adj x x' :=
          adj_copy_of_ne hμ huv (by rw [hxu, hxv]; decide)
        exact ⟨a, ha, (Relation.ReflTransGen.single hadj).trans hpath⟩

/-- Source: blythe2007_subdivided, sec. 2, eq. (13), p. 5. -/
theorem founderChain_rate_pos {μ : D → D → ℝ} (hμ : ∀ i j, i ≠ j → 0 ≤ μ i j)
    (hirr : MigIrreducible μ) {x : Colouring D} (hx : x ∉ consensus D) :
    0 < (founderChain μ hμ).rate x := by
  have hnt : x ≠ allTrue D := fun h => hx (by simp [consensus, h])
  have hnf : x ≠ allFalse D := fun h => hx (by simp [consensus, h])
  have hexF : ∃ b : D, x b = false := by
    by_contra h
    apply hnt
    funext i
    cases hxi : x i
    · exact (h ⟨i, hxi⟩).elim
    · rfl
  have hexT : ∃ r : D, x r = true := by
    by_contra h
    apply hnf
    funext i
    cases hxi : x i
    · rfl
    · exact (h ⟨i, hxi⟩).elim
  obtain ⟨b, hb⟩ := hexF
  obtain ⟨r, hr⟩ := hexT
  obtain ⟨u, v, huv, hxu, hxv⟩ := exists_boundary_edge (hirr b r) hb hr
  exact RateChain.rate_pos_of_adj (adj_copy_of_ne hμ huv (by rw [hxu, hxv]; decide))

/-! ### Reproductive-value neutral fixation probability (Blythe 2007, eqs. 7 and 14) -/

/-- Reproductive-value weighted frequency on a founder colouring. -/
def rvFrequency (π : D → ℝ) (x : Colouring D) : ℝ :=
  ∑ k : D, π k * if x k then 1 else 0

private theorem rvFrequency_copy_sub (π : D → ℝ) (i j : D) (x : Colouring D) :
    rvFrequency π (copy i j x) - rvFrequency π x =
      π i * ((if x j then (1 : ℝ) else 0) - (if x i then 1 else 0)) := by
  unfold rvFrequency
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ k : D,
      (π k * if copy i j x k then (1 : ℝ) else 0) - (π k * if x k then 1 else 0) =
        if k = i then π i * ((if x j then 1 else 0) - (if x i then 1 else 0)) else 0 := by
    intro k
    by_cases hk : k = i
    · subst hk
      simp only [copy, Function.comp, parent, ↓reduceIte]
      ring
    · simp only [copy, Function.comp, parent, hk, ↓reduceIte, sub_self]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq', ite_eq_left (mem_univ i)]

/-- Source: blythe2007_subdivided, sec. 1.2, eq. (7), p. 4. -/
theorem founderChain_generator_rvFrequency {μ : D → D → ℝ} (hμ : ∀ i j, i ≠ j → 0 ≤ μ i j)
    {π : D → ℝ} (hπ : IsBackwardStationary μ π) (x : Colouring D) :
    ∑ y : Colouring D, (founderChain μ hμ).Q x y * rvFrequency π y = 0 := by
  rw [founderChain_generator_apply]
  have hdiag : ∀ i : D,
      (∑ j : D, if i ≠ j then μ i j * (rvFrequency π (copy i j x) - rvFrequency π x) else 0) =
        ∑ j : D, μ i j * ((if x j then (1 : ℝ) else 0) - (if x i then 1 else 0)) * π i := by
    intro i
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i ≠ j
    · rw [ite_eq_left hij, rvFrequency_copy_sub]
      ring
    · have heq : i = j := not_ne_iff.mp hij
      subst heq
      simp
  simp_rw [hdiag]
  exact structuredDiffusionLinearDrift_eq_zero_of_stationary hπ (fun k => if x k then 1 else 0)

/-- Source: blythe2007_subdivided, sec. 1.2, eq. (7), p. 4. -/
theorem founderChain_rvFrequency_isHarmonic {μ : D → D → ℝ} (hμ : ∀ i j, i ≠ j → 0 ≤ μ i j)
    {π : D → ℝ} (hπ : IsBackwardStationary μ π) :
    (founderChain μ hμ).jumpChain.IsHarmonic (rvFrequency π) := by
  funext x
  rw [FinChain.expect_apply, RateChain.jumpChain_P]
  by_cases hr : (founderChain μ hμ).rate x = 0
  · simp [RateChain.jumpMatrix, hr]
  · rw [RateChain.sum_jumpMatrix_mul _ hr, founderChain_generator_rvFrequency hμ hπ x,
      zero_div, add_zero]

/-- Source: blythe2007_subdivided, sec. 1.2, eq. (7), p. 4. -/
theorem founderChain_fixation_prob {μ : D → D → ℝ} (hμ : ∀ i j, i ≠ j → 0 ≤ μ i j)
    (hirr : MigIrreducible μ) {π : D → ℝ} (hπ : IsBackwardStationary μ π)
    (hsum : ∑ k : D, π k = 1) (x : Colouring D) :
    (founderChain μ hμ).jumpChain.absorbProb (allTrue D) x = rvFrequency π x := by
  have heq := FinChain.absorbProb_eq_of_isHarmonic
    (consensus_isAbsorbingSet hμ) (founderChain_reaches_consensus hμ hirr)
    (a := allTrue D) (by simp [consensus])
    (founderChain_rvFrequency_isHarmonic hμ hπ)
    (by simp [rvFrequency, allTrue, hsum])
    (fun b hb hba => by
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact (hba rfl).elim
      · rw [Finset.mem_singleton.mp hb]
        simp [rvFrequency, allFalse])
  exact congrFun heq x

/-- Source: blythe2007_subdivided, sec. 1.2 eq. (7), sec. 2 eq. (14), pp. 4–5. -/
theorem founder_expected_fixation_prob {μ : D → D → ℝ} (hμ : ∀ i j, i ≠ j → 0 ≤ μ i j)
    (hirr : MigIrreducible μ) {π : D → ℝ} (hπ : IsBackwardStationary μ π)
    (hsum : ∑ k : D, π k = 1) (χ : D → ℝ) :
    ∑ x : Colouring D, founderWeight χ x *
        (founderChain μ hμ).jumpChain.absorbProb (allTrue D) x =
      ∑ k : D, π k * χ k := by
  simp_rw [founderChain_fixation_prob hμ hirr hπ hsum, rvFrequency, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hterm : ∀ x : Colouring D,
      founderWeight χ x * (π k * if x k then (1 : ℝ) else 0) =
        π k * (founderWeight χ x * allMutant x {k}) := by
    intro x
    have hmut : allMutant x {k} = if x k then 1 else 0 := by
      simp [allMutant]
    rw [hmut]
    ring
  simp_rw [hterm, ← Finset.mul_sum, founder_polynomial]
  simp [polynomial]

/-- Source: blythe2007_subdivided, sec. 1.2, eq. (7), p. 4. -/
theorem founder_expected_fixation_prob_symmetric [Nonempty D] {μ : D → D → ℝ}
    (hμ : ∀ i j, i ≠ j → 0 ≤ μ i j) (hirr : MigIrreducible μ)
    (hsym : ∀ i j, μ i j = μ j i) (χ : D → ℝ) :
    ∑ x : Colouring D, founderWeight χ x *
        (founderChain μ hμ).jumpChain.absorbProb (allTrue D) x =
      (∑ k : D, χ k) / Fintype.card D := by
  have hcard : (Fintype.card D : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hsum : ∑ _ : D, (1 : ℝ) / Fintype.card D = 1 := by
    simp [Finset.sum_const, nsmul_eq_mul, hcard]
  rw [founder_expected_fixation_prob hμ hirr (uniform_isBackwardStationary_of_symmetric hsym) hsum,
    ← Finset.mul_sum]
  ring

/-! ### Mean absorption time, label-flip symmetry, and conditional decomposition -/

omit [Fintype D] in
private theorem copy_flipColouring (i j : D) (x : Colouring D) :
    copy i j (flipColouring x) = flipColouring (copy i j x) :=
  funext fun k => by simp [copy, flipColouring, parent]

private theorem copyEventRate_flip (μ : D → D → ℝ) (x y : Colouring D) :
    copyEventRate μ (flipColouring x) (flipColouring y) = copyEventRate μ x y := by
  unfold copyEventRate
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have heq : (copy i j (flipColouring x) = flipColouring y) ↔ copy i j x = y := by
    rw [copy_flipColouring]
    exact (flipEquiv D).injective.eq_iff
  simp [heq]

private theorem founderChain_Q_flip {μ : D → D → ℝ} (hμ : ∀ i j, i ≠ j → 0 ≤ μ i j)
    (x y : Colouring D) :
    (founderChain μ hμ).Q (flipColouring x) (flipColouring y) = (founderChain μ hμ).Q x y := by
  change copyEventRate μ (flipColouring x) (flipColouring y) -
      (if flipColouring y = flipColouring x then ∑ z, copyEventRate μ (flipColouring x) z else 0) =
    copyEventRate μ x y - if y = x then ∑ z, copyEventRate μ x z else 0
  rw [copyEventRate_flip]
  have hsum : ∑ z : Colouring D, copyEventRate μ (flipColouring x) z =
      ∑ z : Colouring D, copyEventRate μ x z := by
    rw [← (flipEquiv D).sum_comp]
    refine Finset.sum_congr rfl fun z _ => copyEventRate_flip μ x z
  have heq : (flipColouring y = flipColouring x) ↔ y = x := (flipEquiv D).injective.eq_iff
  simp [heq, hsum]

omit [DecidableEq D] in
private theorem rvFrequency_flip {π : D → ℝ} (hsum : ∑ k : D, π k = 1) (x : Colouring D) :
    rvFrequency π (flipColouring x) = 1 - rvFrequency π x := by
  have hadd : rvFrequency π (flipColouring x) + rvFrequency π x = 1 := by
    unfold rvFrequency
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ k : D,
        (π k * if flipColouring x k then (1 : ℝ) else 0) + (π k * if x k then 1 else 0) =
          π k := fun k => by
      cases hxk : x k <;> simp [flipColouring, hxk]
    simp_rw [hterm, hsum]
  linarith

omit [DecidableEq D] in
private theorem founderWeight_one_sub (χ : D → ℝ) (x : Colouring D) :
    founderWeight (fun i => 1 - χ i) x = founderWeight χ (flipColouring x) := by
  unfold founderWeight
  refine Finset.prod_congr rfl fun i _ => ?_
  cases hxi : x i <;> simp [colourMass, flipColouring, hxi]

/-- Source: blythe2007_subdivided, sec. 3, eqs. (19)–(22), pp. 8–9. -/
theorem founderChain_mean_time_unique {μ : D → D → ℝ} (hμ : ∀ i j, i ≠ j → 0 ≤ μ i j)
    (hirr : MigIrreducible μ) :
    let R := founderChain μ hμ
    let A := consensus D
    ∃! t : Colouring D → ℝ, (∀ a ∈ A, t a = 0) ∧
      (∀ x, x ∉ A → ∑ y, R.Q x y * t y = -1) ∧
      (fun x : FinChain.Transient A => t x.1) =
        (-R.transientGenerator A)⁻¹ *ᵥ fun _ : FinChain.Transient A => (1 : ℝ) := by
  let R := founderChain μ hμ
  let A := consensus D
  have ha := consensus_isAbsorbingSet hμ
  have hr := founderChain_reaches_consensus hμ hirr
  have hpos : ∀ x, x ∉ A → R.rate x ≠ 0 := fun _ hx => (founderChain_rate_pos hμ hirr hx).ne'
  refine ⟨R.expectedTime A, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro a ha'
    exact R.expectedCost_of_mem ha ha' _
  · intro x hx
    exact R.expectedCost_generator ha hr _ hx (hpos x hx)
  · exact R.expectedCost_eq_inverse_transientGenerator ha hr hpos (fun _ => 1)
  · rintro t ⟨ht0, hgen, -⟩
    exact R.eq_expectedCost_of_generator ha hr hpos ht0 hgen

/-- Source: blythe2007_subdivided, sec. 3, eqs. (19)–(22), pp. 8–9. -/
theorem founderChain_lintegral_timeBefore [MeasurableSpace (Colouring D)]
    [DiscreteMeasurableSpace (Colouring D)] {μ : D → D → ℝ} (hμ : ∀ i j, i ≠ j → 0 ≤ μ i j)
    (hirr : MigIrreducible μ) (x : FinChain.Transient (consensus D)) :
    let R := founderChain μ hμ
    let A := consensus D
    ∫⁻ p, R.timeBefore A p ∂R.jumpHoldLaw x.1 =
      ENNReal.ofReal (((-R.transientGenerator A)⁻¹ *ᵥ
        fun _ : FinChain.Transient A => (1 : ℝ)) x) :=
  RateChain.lintegral_costBefore_eq_inverse_transientGenerator
    (consensus_isAbsorbingSet hμ) (founderChain_reaches_consensus hμ hirr)
    (fun _ hx => (founderChain_rate_pos hμ hirr hx).ne') (fun _ => zero_le_one) x

/-- Fixation-weighted absorption time on the Blythe slow-migration clock. -/
def fixWeightedTime {μ : D → D → ℝ} (hμ : ∀ i j, i ≠ j → 0 ≤ μ i j) (x : Colouring D) : ℝ :=
  (founderChain μ hμ).expectedCost (consensus D)
    ((founderChain μ hμ).jumpChain.absorbProb (allTrue D)) x

/-- Loss-weighted absorption time on the Blythe slow-migration clock. -/
def lossWeightedTime {μ : D → D → ℝ} (hμ : ∀ i j, i ≠ j → 0 ≤ μ i j) (x : Colouring D) : ℝ :=
  (founderChain μ hμ).expectedCost (consensus D)
    (fun y => 1 - (founderChain μ hμ).jumpChain.absorbProb (allTrue D) y) x

/-- Source: blythe2007_subdivided, sec. 3, eqs. (20)–(22), pp. 8–9. -/
theorem founderChain_mean_time_decomposition {μ : D → D → ℝ} (hμ : ∀ i j, i ≠ j → 0 ≤ μ i j)
    (hirr : MigIrreducible μ) (x : Colouring D) :
    (founderChain μ hμ).expectedTime (consensus D) x =
      fixWeightedTime hμ x + lossWeightedTime hμ x := by
  let R := founderChain μ hμ
  let A := consensus D
  have ha := consensus_isAbsorbingSet hμ
  have hr := founderChain_reaches_consensus hμ hirr
  have hpos : ∀ z, z ∉ A → R.rate z ≠ 0 := fun _ hz => (founderChain_rate_pos hμ hirr hz).ne'
  have heq : (fun z => fixWeightedTime hμ z + lossWeightedTime hμ z) = R.expectedTime A := by
    refine R.eq_expectedCost_of_generator ha hr hpos ?_ ?_
    · intro a ha'
      simp only [fixWeightedTime, lossWeightedTime]
      rw [RateChain.expectedCost_of_mem ha ha', RateChain.expectedCost_of_mem ha ha', add_zero]
    · intro z hz
      have h1 := R.expectedCost_generator ha hr (R.jumpChain.absorbProb (allTrue D)) hz (hpos z hz)
      have h2 := R.expectedCost_generator ha hr
        (fun y => 1 - R.jumpChain.absorbProb (allTrue D) y) hz (hpos z hz)
      have hsum : ∑ y, R.Q z y * (fixWeightedTime hμ y + lossWeightedTime hμ y) =
          (∑ y, R.Q z y * fixWeightedTime hμ y) + ∑ y, R.Q z y * lossWeightedTime hμ y := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ => by ring
      rw [hsum]
      change (∑ y, R.Q z y * R.expectedCost A (R.jumpChain.absorbProb (allTrue D)) y) +
        (∑ y, R.Q z y * R.expectedCost A (fun y => 1 - R.jumpChain.absorbProb (allTrue D) y) y) =
        -1
      rw [h1, h2]
      ring
  exact (congrFun heq x).symm

omit [DecidableEq D] in
private theorem flipColouring_mem_consensus (x : Colouring D) :
    flipColouring x ∈ consensus D ↔ x ∈ consensus D := by
  have ht : flipColouring (allTrue D) = allFalse D := funext fun _ => rfl
  have hf : flipColouring (allFalse D) = allTrue D := funext fun _ => rfl
  have hinv : flipColouring (flipColouring x) = x := (flipEquiv D).left_inv x
  constructor
  · intro h
    rcases Finset.mem_insert.mp h with h1 | h2
    · have hx : x = allFalse D := hinv.symm.trans ((congrArg flipColouring h1).trans ht)
      simp [consensus, hx]
    · have hx : x = allTrue D :=
        hinv.symm.trans ((congrArg flipColouring (Finset.mem_singleton.mp h2)).trans hf)
      simp [consensus, hx]
  · intro h
    rcases Finset.mem_insert.mp h with rfl | h2
    · simp [consensus, ht]
    · rw [Finset.mem_singleton.mp h2]
      simp [consensus, hf]

/-- Source: blythe2007_subdivided, sec. 3, eqs. (20)–(22), pp. 8–9. -/
theorem founderChain_loss_is_complement {μ : D → D → ℝ} (hμ : ∀ i j, i ≠ j → 0 ≤ μ i j)
    (hirr : MigIrreducible μ) {π : D → ℝ} (hπ : IsBackwardStationary μ π)
    (hsum : ∑ k : D, π k = 1) (x : Colouring D) :
    lossWeightedTime hμ x = fixWeightedTime hμ (flipColouring x) := by
  let R := founderChain μ hμ
  let A := consensus D
  have ha := consensus_isAbsorbingSet hμ
  have hr := founderChain_reaches_consensus hμ hirr
  have hpos : ∀ z, z ∉ A → R.rate z ≠ 0 := fun _ hz => (founderChain_rate_pos hμ hirr hz).ne'
  have heq : (fun z => fixWeightedTime hμ (flipColouring z)) = lossWeightedTime hμ := by
    refine R.eq_expectedCost_of_generator ha hr hpos ?_ ?_
    · intro a ha'
      exact R.expectedCost_of_mem ha ((flipColouring_mem_consensus a).mpr ha') _
    · intro z hz
      have hfz : flipColouring z ∉ A := fun h => hz ((flipColouring_mem_consensus z).mp h)
      have hsum' : ∑ y, R.Q z y * fixWeightedTime hμ (flipColouring y) =
          ∑ y, R.Q (flipColouring z) y * fixWeightedTime hμ y := by
        rw [← (flipEquiv D).sum_comp (fun y => R.Q (flipColouring z) y * fixWeightedTime hμ y)]
        refine Finset.sum_congr rfl fun y _ => ?_
        dsimp only [flipEquiv, Equiv.coe_fn_mk, R]
        rw [founderChain_Q_flip]
      rw [hsum']
      have hgen := R.expectedCost_generator ha hr (R.jumpChain.absorbProb (allTrue D))
        hfz (hpos _ hfz)
      change ∑ y, R.Q (flipColouring z) y *
          R.expectedCost A (R.jumpChain.absorbProb (allTrue D)) y =
        -(1 - R.jumpChain.absorbProb (allTrue D) z)
      rw [hgen, founderChain_fixation_prob hμ hirr hπ hsum,
        founderChain_fixation_prob hμ hirr hπ hsum, rvFrequency_flip hsum]
  exact (congrFun heq x).symm

/-- Source: blythe2007_subdivided, sec. 3, eqs. (20)–(22), pp. 8–9. -/
theorem founder_mean_time_decomposition {μ : D → D → ℝ} (hμ : ∀ i j, i ≠ j → 0 ≤ μ i j)
    (hirr : MigIrreducible μ) (χ : D → ℝ) :
    ∑ x : Colouring D, founderWeight χ x * (founderChain μ hμ).expectedTime (consensus D) x =
      (∑ x : Colouring D, founderWeight χ x * fixWeightedTime hμ x) +
      (∑ x : Colouring D, founderWeight χ x * lossWeightedTime hμ x) := by
  simp_rw [founderChain_mean_time_decomposition hμ hirr, mul_add, Finset.sum_add_distrib]

/-- Source: blythe2007_subdivided, sec. 3, eqs. (20)–(22), pp. 8–9. -/
theorem founder_loss_time_is_complement {μ : D → D → ℝ} (hμ : ∀ i j, i ≠ j → 0 ≤ μ i j)
    (hirr : MigIrreducible μ) {π : D → ℝ} (hπ : IsBackwardStationary μ π)
    (hsum : ∑ k : D, π k = 1) (χ : D → ℝ) :
    ∑ x : Colouring D, founderWeight χ x * lossWeightedTime hμ x =
      ∑ x : Colouring D, founderWeight (fun i => 1 - χ i) x * fixWeightedTime hμ x := by
  simp_rw [founderChain_loss_is_complement hμ hirr hπ hsum]
  rw [← (flipEquiv D).sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  dsimp [flipEquiv]
  rw [founderWeight_one_sub]
  have hinv : flipColouring (flipColouring x) = x := (flipEquiv D).left_inv x
  rw [hinv]

/-! ### Exact two-deme Blythe slow-migration closed forms -/

def twoDemeRates (a b : ℝ) : Fin 2 → Fin 2 → ℝ
  | 0, 1 => a
  | 1, 0 => b
  | _, _ => 0

def twoDemeStationary (a b : ℝ) : Fin 2 → ℝ := ![b / (a + b), a / (a + b)]

theorem twoDemeRates_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∀ i j : Fin 2, i ≠ j → 0 ≤ twoDemeRates a b i j := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact ha
  · exact hb
  · exact (hij rfl).elim

private theorem twoDeme_irreducible {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    MigIrreducible (twoDemeRates a b) := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact .refl
  · exact .single ⟨by decide, ha⟩
  · exact .single ⟨by decide, hb⟩
  · exact .refl

private theorem twoDeme_stationary {a b : ℝ} (hab : a + b ≠ 0) :
    IsBackwardStationary (twoDemeRates a b) (twoDemeStationary a b) ∧
    ∑ k : Fin 2, twoDemeStationary a b k = 1 := by
  refine ⟨?_, ?_⟩
  · rw [IsBackwardStationary, Fin.forall_fin_two]
    constructor
    · simp only [twoDemeRates, twoDemeStationary, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hab]
    · simp only [twoDemeRates, twoDemeStationary, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hab]
  · simp only [twoDemeStationary, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    field_simp [hab]
    ring

private def equivFin2Bool : Colouring (Fin 2) ≃ Bool × Bool where
  toFun x := (x 0, x 1)
  invFun p := ![p.1, p.2]
  left_inv x := funext fun i => by fin_cases i <;> rfl
  right_inv p := by cases p; rfl

private theorem twoDeme_copy_mem_consensus (x : Colouring (Fin 2)) :
    copy (0 : Fin 2) 1 x ∈ consensus (Fin 2) ∧ copy (1 : Fin 2) 0 x ∈ consensus (Fin 2) := by
  have h1 : copy (0 : Fin 2) 1 x = if x 1 then allTrue (Fin 2) else allFalse (Fin 2) := by
    funext i
    fin_cases i <;> cases h : x 1 <;> simp [copy, parent, allTrue, allFalse, h]
  have h2 : copy (1 : Fin 2) 0 x = if x 0 then allTrue (Fin 2) else allFalse (Fin 2) := by
    funext i
    fin_cases i <;> cases h : x 0 <;> simp [copy, parent, allTrue, allFalse, h]
  constructor
  · rw [h1]
    cases x 1 <;> simp [consensus]
  · rw [h2]
    cases x 0 <;> simp [consensus]

/-- Source: blythe2007_subdivided, sec. 1.2 eq. (7), sec. 2 eq. (14), pp. 4–5. -/
theorem twoDeme_founder_fixation_prob {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (u v : ℝ) :
    ∑ x : Colouring (Fin 2), founderWeight ![u, v] x *
        (founderChain (twoDemeRates a b) (twoDemeRates_nonneg ha.le hb.le)).jumpChain.absorbProb
          (allTrue (Fin 2)) x =
      (b * u + a * v) / (a + b) := by
  have hab : a + b ≠ 0 := by linarith
  have hst := twoDeme_stationary hab
  rw [founder_expected_fixation_prob (twoDemeRates_nonneg ha.le hb.le)
    (twoDeme_irreducible ha hb) hst.1 hst.2]
  simp only [twoDemeStationary, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hab]

/-- Source: blythe2007_subdivided, sec. 3, eqs. (19)–(22), pp. 8–9. -/
theorem twoDeme_expectedTime {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : Colouring (Fin 2)) :
    (founderChain (twoDemeRates a b) (twoDemeRates_nonneg ha.le hb.le)).expectedTime
        (consensus (Fin 2)) x =
      if x ∈ consensus (Fin 2) then 0 else 1 / (a + b) := by
  let R := founderChain (twoDemeRates a b) (twoDemeRates_nonneg ha.le hb.le)
  have hab : a + b ≠ 0 := by linarith
  have heq : (fun y : Colouring (Fin 2) => if y ∈ consensus (Fin 2) then 0 else 1 / (a + b)) =
      R.expectedTime (consensus (Fin 2)) := by
    refine R.eq_expectedCost_of_generator (consensus_isAbsorbingSet _)
      (founderChain_reaches_consensus _ (twoDeme_irreducible ha hb))
      (fun _ hz => (founderChain_rate_pos _ (twoDeme_irreducible ha hb) hz).ne')
      (fun a' ha' => by rw [ite_eq_left ha']) ?_
    intro z hz
    rw [founderChain_generator_apply]
    have hmem := twoDeme_copy_mem_consensus z
    simp only [Fin.sum_univ_two, twoDemeRates, Fin.isValue]
    rw [ite_eq_right (by decide : ¬ (0 : Fin 2) ≠ 0),
      ite_eq_left (by decide : (0 : Fin 2) ≠ 1),
      ite_eq_left (by decide : (1 : Fin 2) ≠ 0),
      ite_eq_right (by decide : ¬ (1 : Fin 2) ≠ 1),
      ite_eq_left hmem.1, ite_eq_left hmem.2, ite_eq_right hz]
    field_simp [hab]
    ring
  exact (congrFun heq x).symm

/-- Source: blythe2007_subdivided, sec. 3, eqs. (19)–(22), pp. 8–9. -/
theorem twoDeme_fixWeightedTime {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : Colouring (Fin 2)) :
    fixWeightedTime (twoDemeRates_nonneg ha.le hb.le) x =
      if x ∈ consensus (Fin 2) then 0 else rvFrequency (twoDemeStationary a b) x / (a + b) := by
  let R := founderChain (twoDemeRates a b) (twoDemeRates_nonneg ha.le hb.le)
  have hab : a + b ≠ 0 := by linarith
  have hst := twoDeme_stationary hab
  have heq : (fun y : Colouring (Fin 2) =>
      if y ∈ consensus (Fin 2) then 0 else rvFrequency (twoDemeStationary a b) y / (a + b)) =
      fixWeightedTime (twoDemeRates_nonneg ha.le hb.le) := by
    refine R.eq_expectedCost_of_generator (consensus_isAbsorbingSet _)
      (founderChain_reaches_consensus _ (twoDeme_irreducible ha hb))
      (fun _ hz => (founderChain_rate_pos _ (twoDeme_irreducible ha hb) hz).ne')
      (fun a' ha' => by rw [ite_eq_left ha']) ?_
    intro z hz
    rw [founderChain_generator_apply,
      founderChain_fixation_prob _ (twoDeme_irreducible ha hb) hst.1 hst.2]
    have hmem := twoDeme_copy_mem_consensus z
    simp only [Fin.sum_univ_two, twoDemeRates, Fin.isValue]
    rw [ite_eq_right (by decide : ¬ (0 : Fin 2) ≠ 0),
      ite_eq_left (by decide : (0 : Fin 2) ≠ 1),
      ite_eq_left (by decide : (1 : Fin 2) ≠ 0),
      ite_eq_right (by decide : ¬ (1 : Fin 2) ≠ 1),
      ite_eq_left hmem.1, ite_eq_left hmem.2, ite_eq_right hz]
    field_simp [hab]
    ring
  exact (congrFun heq x).symm

/-- Source: blythe2007_subdivided, sec. 3, eqs. (19)–(22), pp. 8–9. -/
theorem twoDeme_founder_mean_time {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (u v : ℝ) :
    ∑ x : Colouring (Fin 2), founderWeight ![u, v] x *
        (founderChain (twoDemeRates a b) (twoDemeRates_nonneg ha.le hb.le)).expectedTime
          (consensus (Fin 2)) x =
      (u * (1 - v) + (1 - u) * v) / (a + b) := by
  simp_rw [twoDeme_expectedTime ha hb]
  rw [← equivFin2Bool.symm.sum_comp, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  have hTT : equivFin2Bool.symm (true, true) ∈ consensus (Fin 2) := by
    have : equivFin2Bool.symm (true, true) = allTrue (Fin 2) :=
      funext fun i => by fin_cases i <;> rfl
    simp [consensus, this]
  have hFF : equivFin2Bool.symm (false, false) ∈ consensus (Fin 2) := by
    have : equivFin2Bool.symm (false, false) = allFalse (Fin 2) :=
      funext fun i => by fin_cases i <;> rfl
    simp [consensus, this]
  have hTF : equivFin2Bool.symm (true, false) ∉ consensus (Fin 2) := by
    intro h
    rcases Finset.mem_insert.mp h with h1 | h2
    · have := congrFun h1 1
      simp [equivFin2Bool, allTrue] at this
    · have := congrFun (Finset.mem_singleton.mp h2) 0
      simp [equivFin2Bool, allFalse] at this
  have hFT : equivFin2Bool.symm (false, true) ∉ consensus (Fin 2) := by
    intro h
    rcases Finset.mem_insert.mp h with h1 | h2
    · have := congrFun h1 0
      simp [equivFin2Bool, allTrue] at this
    · have := congrFun (Finset.mem_singleton.mp h2) 1
      simp [equivFin2Bool, allFalse] at this
  rw [ite_eq_left hTT, ite_eq_left hFF, ite_eq_right hTF, ite_eq_right hFT]
  simp only [founderWeight, Fin.prod_univ_two, colourMass, equivFin2Bool,
    Equiv.coe_fn_symm_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
    ↓reduceIte, Bool.false_eq_true]
  ring

/-- Source: blythe2007_subdivided, sec. 3, eqs. (19)–(22), pp. 8–9. -/
theorem twoDeme_founder_fixWeightedTime {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (u v : ℝ) :
    ∑ x : Colouring (Fin 2), founderWeight ![u, v] x *
        fixWeightedTime (twoDemeRates_nonneg ha.le hb.le) x =
      ((b * u + a * v) / (a + b) - u * v) / (a + b) := by
  have hab : a + b ≠ 0 := by linarith
  simp_rw [twoDeme_fixWeightedTime ha hb]
  rw [← equivFin2Bool.symm.sum_comp, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  have hTT : equivFin2Bool.symm (true, true) ∈ consensus (Fin 2) := by
    have : equivFin2Bool.symm (true, true) = allTrue (Fin 2) :=
      funext fun i => by fin_cases i <;> rfl
    simp [consensus, this]
  have hFF : equivFin2Bool.symm (false, false) ∈ consensus (Fin 2) := by
    have : equivFin2Bool.symm (false, false) = allFalse (Fin 2) :=
      funext fun i => by fin_cases i <;> rfl
    simp [consensus, this]
  have hTF : equivFin2Bool.symm (true, false) ∉ consensus (Fin 2) := by
    intro h
    rcases Finset.mem_insert.mp h with h1 | h2
    · have := congrFun h1 1
      simp [equivFin2Bool, allTrue] at this
    · have := congrFun (Finset.mem_singleton.mp h2) 0
      simp [equivFin2Bool, allFalse] at this
  have hFT : equivFin2Bool.symm (false, true) ∉ consensus (Fin 2) := by
    intro h
    rcases Finset.mem_insert.mp h with h1 | h2
    · have := congrFun h1 0
      simp [equivFin2Bool, allTrue] at this
    · have := congrFun (Finset.mem_singleton.mp h2) 1
      simp [equivFin2Bool, allFalse] at this
  rw [ite_eq_left hTT, ite_eq_left hFF, ite_eq_right hTF, ite_eq_right hFT]
  simp only [founderWeight, rvFrequency, twoDemeStationary, Fin.prod_univ_two, Fin.sum_univ_two,
    colourMass, equivFin2Bool, Equiv.coe_fn_symm_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
    ↓reduceIte, Bool.false_eq_true]
  field_simp [hab]
  ring

/-- Source: blythe2007_subdivided, sec. 3, eqs. (19)–(22), pp. 8–9. -/
theorem twoDeme_founder_example_values :
    let hnn := twoDemeRates_nonneg (a := 1) (b := 2) (by norm_num) (by norm_num)
    let R := founderChain (twoDemeRates 1 2) hnn
    let h := ∑ x : Colouring (Fin 2),
      founderWeight ![1 / 4, 3 / 5] x * R.jumpChain.absorbProb (allTrue (Fin 2)) x
    let t := ∑ x : Colouring (Fin 2),
      founderWeight ![1 / 4, 3 / 5] x * R.expectedTime (consensus (Fin 2)) x
    let tf := ∑ x : Colouring (Fin 2),
      founderWeight ![1 / 4, 3 / 5] x * fixWeightedTime hnn x
    h = 11 / 30 ∧ t = 11 / 60 ∧ tf / h = 13 / 66 := by
  dsimp only
  rw [twoDeme_founder_fixation_prob (by norm_num) (by norm_num),
    twoDeme_founder_mean_time (by norm_num) (by norm_num),
    twoDeme_founder_fixWeightedTime (by norm_num) (by norm_num)]
  norm_num

/-! ### Effective-size diffusion-clock absorption time comparison -/

/-- Effective-size scaled neutral absorption time on the diffusion clock. -/
def effectiveNeutralAbsorptionTime (Neff p : ℝ) : ℝ :=
  Neff * neutralAbsorptionTime p

/-- Effective-size scaled neutral conditional fixation time on the diffusion clock. -/
def effectiveNeutralConditionalFixationTime (Neff p : ℝ) : ℝ :=
  -2 * Neff * (1 - p) * Real.log (1 - p) / p

theorem wfGenerator_scale (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    wfGenerator (fun y => c * f y) x = c * wfGenerator f x := by
  have h1 : deriv (fun y => c * f y) = fun y => c * deriv f y :=
    funext fun _ => deriv_const_mul_field c
  rw [wfGenerator, h1, deriv_const_mul_field, wfGenerator]
  ring

/-- Source: kimura_ohta1969, p. 765, eq. (14); blythe2007_subdivided, sec. 3, p. 8. -/
theorem effective_wfGenerator_absorptionTime {Neff x : ℝ} (hN : Neff ≠ 0)
    (hx0 : 0 < x) (hx1 : x < 1) :
    (1 / Neff) * wfGenerator (effectiveNeutralAbsorptionTime Neff) x = -1 := by
  unfold effectiveNeutralAbsorptionTime
  rw [wfGenerator_scale, wfGenerator_neutralAbsorptionTime hx0 hx1]
  field_simp [hN]

/-- Source: kimura_ohta1969, pp. 764–765; blythe2007_subdivided, sec. 3, p. 8. -/
theorem effective_absorptionTime_unique {Neff : ℝ} (hN : Neff ≠ 0) {f : ℝ → ℝ}
    (hc : ContinuousOn f (Set.Icc 0 1)) (hd : ContDiffOn ℝ 2 f (Set.Ioo 0 1))
    (hL : ∀ x ∈ Set.Ioo (0 : ℝ) 1, (1 / Neff) * wfGenerator f x = -1)
    (h0 : f 0 = 0) (h1 : f 1 = 0) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, f x = effectiveNeutralAbsorptionTime Neff x := by
  have hscaled := neutralAbsorptionTime_unique
    (f := fun y => Neff⁻¹ * f y)
    (continuousOn_const.mul hc)
    (contDiffOn_const.mul hd)
    (fun x hx => by
      rw [wfGenerator_scale]
      have hLx := hL x hx
      rw [one_div] at hLx
      exact hLx)
    (by simp [h0])
    (by simp [h1])
  intro x hx
  have h := hscaled x hx
  unfold effectiveNeutralAbsorptionTime
  have hmul := congrArg (fun z => Neff * z) h
  rw [← mul_assoc, mul_inv_cancel₀ hN, one_mul] at hmul
  exact hmul

/-- Source: kimura_ohta1969, p. 765, eq. (14); blythe2007_subdivided, sec. 3, eqs. (20)–(22). -/
theorem effective_conditional_decomposition (Neff : ℝ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    p * effectiveNeutralConditionalFixationTime Neff p +
      (1 - p) * effectiveNeutralConditionalFixationTime Neff (1 - p) =
      effectiveNeutralAbsorptionTime Neff p := by
  have h1p : 1 - p ≠ 0 := by linarith
  have hsub : 1 - (1 - p) = p := by ring
  unfold effectiveNeutralConditionalFixationTime effectiveNeutralAbsorptionTime
    neutralAbsorptionTime
  rw [hsub]
  field_simp [hp0.ne', h1p]
  ring

end Rhone.Diffusion.StructuredDiffusionFixation
