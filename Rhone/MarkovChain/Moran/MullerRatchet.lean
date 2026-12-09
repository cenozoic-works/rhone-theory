/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.MullerRatchet
public import Rhone.MarkovChain.ClosedHitting

/-!
# Moran's ratchet with a finite load cap

One reproduction attempt chooses a fitness-weighted parent and independently a uniform
victim from the old population. Only that victim is replaced. Mutation adds load, and the
cap folds overflow into its last class. The clock counts attempts including self-loops.
This is the event rule of Metzger and Eule with an explicit finite cap [metzger_eule2013].
-/

@[expose] public section

namespace Rhone.MarkovChain.MoranMullerRatchet

open Finset MeasureTheory ProbabilityTheory
open scoped NNReal

abbrev State (N K : ℕ) := Fin N → Fin (K + 1)

/-- Mutation increments, with all increments at least K folded into atom K. -/
structure Increments (K : ℕ) where
  mass : Fin (K + 1) → ℝ
  nonneg : ∀ m, 0 ≤ mass m
  total : ∑ m, mass m = 1

variable {N K : ℕ}

def topLoad (K : ℕ) : Fin (K + 1) := ⟨K, Nat.lt_succ_self K⟩

/-- Retain the other N-1 individuals, capping the offspring load. -/
def replace (x : State N K) (parent victim : Fin N) (m : Fin (K + 1)) : State N K :=
  Function.update x victim ⟨min (x parent + m : ℕ) K, by omega⟩

noncomputable def least (x : State N K) : ℕ := MullerRatchet.minLoad (fun i => x i)

noncomputable def eventWeight (s : ℝ) (q : Increments K) (x : State N K)
    (parent : Fin N) (m : Fin (K + 1)) : ℝ :=
  (MullerRatchet.parentProb s (fun i => x i) parent * q.mass m) * (N : ℝ)⁻¹

noncomputable def transition (s : ℝ) (q : Increments K) (x y : State N K) : ℝ :=
  ∑ parent, ∑ victim, ∑ m, if replace x parent victim m = y then eventWeight s q x parent m else 0

private theorem weight_nonneg {s : ℝ} (hs : s < 1) (q : Increments K)
    (x : State N K) (p : Fin N) (m : Fin (K + 1)) : 0 ≤ eventWeight s q x p m :=
  mul_nonneg (mul_nonneg (MullerRatchet.parentProb_nonneg hs _ _) (q.nonneg m))
    (inv_nonneg.mpr (Nat.cast_nonneg N))

private theorem total_event [NeZero N] {s : ℝ} (hs : s < 1) (q : Increments K)
    (x : State N K) : ∑ p : Fin N, ∑ _ : Fin N, ∑ m, eventWeight s q x p m = 1 := by
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hm (p : Fin N) :
      ∑ m, eventWeight s q x p m =
        MullerRatchet.parentProb s (fun i => ↑(x i)) p * (N : ℝ)⁻¹ := by
    simp only [eventWeight, ← Finset.sum_mul, ← Finset.mul_sum, q.total, mul_one]
  simp only [hm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine Eq.trans (Finset.sum_congr rfl fun p _ => ?_) (MullerRatchet.sum_parentProb hs (fun i => (x i : ℕ)))
  rw [mul_left_comm, mul_inv_cancel₀ hn, mul_one]

/-- Transition matrix for the population labelled by replacement slots. -/
noncomputable def chain [NeZero N] {s : ℝ} (hs : s < 1) (q : Increments K) :
    FinChain (State N K) where
  P := transition s q
  nonneg x y := sum_nonneg fun p _ => sum_nonneg fun v _ => sum_nonneg fun m _ =>
    by split_ifs <;> first | exact weight_nonneg hs q x p m | exact le_rfl
  row_sum x := by
    classical
    let contribution (p v : Fin N) (m : Fin (K + 1)) (y : State N K) :=
      if replace x p v m = y then eventWeight s q x p m else 0
    change (∑ y, ∑ p, ∑ v, ∑ m, contribution p v m y) = 1
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun p _ => ?_).trans (total_event hs q x)
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro m _
    simp [contribution, Finset.sum_ite_eq]

/-- Each named event contributes its probability to the transition it generates. -/
theorem eventWeight_le_transition {s : ℝ} (hs : s < 1) (q : Increments K)
    (x : State N K) (p v : Fin N) (m : Fin (K + 1)) :
    eventWeight s q x p m ≤ transition s q x (replace x p v m) := by
  classical
  unfold transition
  refine le_trans ?_ (Finset.single_le_sum (f := fun a =>
    ∑ b, ∑ c, if replace x a b c = replace x p v m then eventWeight s q x a c else 0)
    (fun a _ => sum_nonneg fun b _ => sum_nonneg fun c _ => ?_) (mem_univ p))
  · refine le_trans ?_ (Finset.single_le_sum (f := fun b =>
      ∑ c, if replace x p b c = replace x p v m then eventWeight s q x p c else 0)
      (fun b _ => sum_nonneg fun c _ => ?_) (mem_univ v))
    · exact le_trans (le_of_eq (ite_eq_left rfl).symm)
        (Finset.single_le_sum (f := fun c =>
          if replace x p v c = replace x p v m then eventWeight s q x p c else 0)
          (fun c _ => by split_ifs <;> first | exact weight_nonneg hs q x p c | exact le_rfl)
          (mem_univ m))
    · split_ifs <;> first | exact weight_nonneg hs q x p c | exact le_rfl
  · split_ifs <;> first | exact weight_nonneg hs q x a c | exact le_rfl

/-- Every replacement, including a folded mutation, preserves or raises the least load. -/
theorem least_le_replace [NeZero N] (x : State N K) (p v : Fin N) (m : Fin (K + 1)) :
    least x ≤ least (replace x p v m) := by
  apply MullerRatchet.le_minLoad_iff.mpr
  intro i
  by_cases h : i = v
  · subst i
    have hp : least x ≤ (x p : ℕ) := MullerRatchet.minLoad_le _ p
    have hv : (x p : ℕ) ≤ K := Nat.lt_succ_iff.mp (x p).isLt
    change least x ≤ ((replace x p v m v : Fin (K+1)) : ℕ)
    simp only [replace, Function.update_self]
    exact le_min (by omega) (hp.trans hv)
  · simp [replace, Function.update_of_ne h, least, MullerRatchet.minLoad_le]

theorem transition_zero_of_least_lt [NeZero N] (s : ℝ) (q : Increments K)
    {x y : State N K} (h : least y < least x) : transition s q x y = 0 := by
  apply sum_eq_zero
  intro p _
  apply sum_eq_zero
  intro v _
  apply sum_eq_zero
  intro m _
  by_cases he : replace x p v m = y
  · subst y
    exact False.elim ((not_le_of_gt h) (least_le_replace x p v m))
  · simp [he]

/-- Threshold attainment is irreversible on the attempt clock. -/
noncomputable def above (N K b : ℕ) : Finset (State N K) := univ.filter fun x => b ≤ least x

theorem isClosedSet_above [NeZero N] {s : ℝ} (hs : s < 1) (q : Increments K) (b : ℕ) :
    (chain hs q : FinChain (State N K)).IsClosedSet (above N K b) := by
  intro x hx y hy
  have hx' : b ≤ least x := (mem_filter.mp hx).2
  have hy' : least y < b := Nat.lt_of_not_ge fun h => hy (mem_filter.mpr ⟨mem_univ _, h⟩)
  exact transition_zero_of_least_lt s q (hy'.trans_le hx')


/-- The least load is nondecreasing along almost every attempt path. -/
theorem ae_monotone_least [NeZero N] {s : ℝ} (hs : s < 1) (q : Increments K)
    (x : State N K) : ∀ᵐ ω ∂(chain hs q).pathLaw x, Monotone (fun n => least (ω n)) := by
  have h : ∀ᵐ ω ∂(chain hs q).pathLaw x, ∀ b n, ω n ∈ above N K b → ω (n + 1) ∈ above N K b :=
    ae_all_iff.mpr fun b => (isClosedSet_above hs q b).ae_stays_mem x
  filter_upwards [h] with ω hω
  apply monotone_nat_of_le_succ
  intro n
  exact (mem_filter.mp (hω (least (ω n)) n (mem_filter.mpr ⟨mem_univ _, le_rfl⟩))).2

/-- Capping a mutation increment before addition gives the same offspring class as capping
after adding the full increment to the parental load. -/
theorem fold_increment_then_cap (K parent increment : ℕ) :
    min (parent + min increment K) K = min (parent + increment) K := by
  by_cases h : increment ≤ K
  · rw [min_eq_left h]
  · rw [min_eq_right (by omega : K ≤ increment), min_eq_right (by omega : K ≤ parent + K),
      min_eq_right (by omega : K ≤ parent + increment)]

/-- Poisson mutation folded at K before the resulting offspring load is capped. -/
noncomputable def poissonIncrements (K : ℕ) (U : ℝ≥0) : Increments K where
  mass m := (poissonMeasure U).real ((fun n : ℕ => (⟨min n K, by omega⟩ : Fin (K + 1))) ⁻¹' {m})
  nonneg _ := measureReal_nonneg
  total := by
    rw [MeasureTheory.sum_measureReal_preimage_singleton univ (fun _ _ => MeasurableSet.of_discrete)]
    simp

theorem poissonIncrements_top_pos (K : ℕ) {U : ℝ≥0} (hU : 0 < U) :
    0 < (poissonIncrements K U).mass (topLoad K) := by
  refine (poissonMeasure_real_singleton_pos K hU).trans_le (measureReal_mono ?_)
  intro n hn
  have hn' : n = K := hn
  subst n
  change (⟨min K K, _⟩ : Fin (K + 1)) = topLoad K
  exact Fin.ext (min_self K)

private theorem weight_pos [NeZero N] {s : ℝ} (hs : s < 1)
    (q : Increments K) (x : State N K) (p : Fin N) {m : Fin (K + 1)}
    (hm : 0 < q.mass m) : 0 < eventWeight s q x p m := by
  have hfitness : ∀ i : Fin N, 0 < (1 - s) ^ ((x i : Fin (K + 1)) : ℕ) :=
    fun i => pow_pos (sub_pos.mpr hs) _
  have hsum : 0 < ∑ i : Fin N, (1 - s) ^ ((x i : Fin (K + 1)) : ℕ) :=
    lt_of_lt_of_le (hfitness p) (single_le_sum (fun i _ => (hfitness i).le) (mem_univ p))
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  exact mul_pos (mul_pos (div_pos (hfitness p) hsum) hm) (inv_pos.mpr hn)

private theorem below_update_top (x : State N K) (v : Fin N) {b : ℕ}
    (hv : (x v : ℕ) < b) (hb : b ≤ K) :
    (∑ i : Fin N, if ((Function.update x v (topLoad K) i : Fin (K + 1)) : ℕ) < b then 1 else 0) <
      ∑ i : Fin N, if (x i : ℕ) < b then 1 else 0 := by
  classical
  conv_lhs => rw [← Finset.add_sum_erase _ _ (mem_univ v)]
  conv_rhs => rw [← Finset.add_sum_erase _ _ (mem_univ v)]
  have ht : ¬ ((topLoad K : Fin (K + 1)) : ℕ) < b := not_lt_of_ge hb
  simp only [Function.update_self, ht, hv, ite_true, ite_false, zero_add]
  have he : (∑ i ∈ (univ : Finset (Fin N)).erase v,
      if ((Function.update x v (topLoad K) i : Fin (K + 1)) : ℕ) < b then 1 else 0) =
        ∑ i ∈ (univ : Finset (Fin N)).erase v, if (x i : ℕ) < b then 1 else 0 := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  rw [he]
  omega

/-- A positive capped-tail atom supplies a finite positive-probability path to each threshold
at or below the cap. Replacing one subthreshold individual by a load-K offspring decreases
the number of individuals below the threshold. -/
theorem reaches_above [NeZero N] {s : ℝ} (hs : s < 1) (q : Increments K)
    (hq : 0 < q.mass (topLoad K)) {b : ℕ} (hb : b ≤ K) :
    (chain hs q : FinChain (State N K)).Reaches (above N K b) := by
  classical
  apply FinChain.reaches_of_rank _ _ (fun x => ∑ i : Fin N, if (x i : ℕ) < b then 1 else 0)
  intro x hx
  have hnot : ¬ ∀ i : Fin N, b ≤ (x i : ℕ) := fun hh =>
    hx (mem_filter.mpr ⟨mem_univ _, MullerRatchet.le_minLoad_iff.mpr hh⟩)
  obtain ⟨v, hv⟩ := not_forall.mp hnot
  have he : replace x v v (topLoad K) = Function.update x v (topLoad K) := by
    unfold replace
    congr 1
    apply Fin.ext
    change min ((x v : ℕ) + K) K = K
    exact min_eq_right (by omega)
  refine ⟨replace x v v (topLoad K), ?_, ?_⟩
  · exact (weight_pos hs q x v hq).trans_le (eventWeight_le_transition hs q x v v _)
  · rw [he]
    exact below_update_top x v (Nat.lt_of_not_ge hv) hb

/-- A capped threshold is hit in finitely many Moran attempts almost surely under the
actual finite-chain path measure. In particular take b = least(x) + 1 below the cap. -/
theorem ae_hitTime_ne_top [NeZero N] {s : ℝ} (hs : s < 1) (q : Increments K)
    (hq : 0 < q.mass (topLoad K)) {b : ℕ} (hb : b ≤ K) (x : State N K) :
    ∀ᵐ ω ∂(chain hs q).pathLaw x, Rhone.MarkovChain.hitTime (above N K b) ω ≠ ⊤ :=
  (isClosedSet_above hs q b).ae_hitTime_ne_top (reaches_above hs q hq hb) x

/-- With positive Poisson mutation and a cap strictly above the initial least load, the
first click is almost surely finite on the attempt clock [metzger_eule2013]. -/
theorem ae_first_click [NeZero N] {s : ℝ} (hs : s < 1) {U : ℝ≥0} (hU : 0 < U)
    (x : State N K) (hx : least x < K) :
    ∀ᵐ ω ∂(chain hs (poissonIncrements K U)).pathLaw x,
      Rhone.MarkovChain.hitTime (above N K (least x + 1)) ω ≠ ⊤ :=
  ae_hitTime_ne_top hs _ (poissonIncrements_top_pos K hU) hx x

theorem least_le_cap [NeZero N] (x : State N K) : least x ≤ K := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  exact (MullerRatchet.minLoad_le _ ⟨0, hN⟩).trans
    (Nat.lt_succ_iff.mp (x ⟨0, hN⟩).isLt)

/-- At the folded top there is no higher occupied-load state. -/
theorem above_cap_eq_empty [NeZero N] : above N K (K + 1) = ∅ := by
  ext x
  simp only [above, mem_filter, mem_univ, true_and, notMem_empty, iff_false]
  exact fun h => Nat.not_succ_le_self K (h.trans (least_le_cap x))

/-- The first-click time is infinite on every path when the initial least load is the cap. -/
theorem no_click_at_cap [NeZero N] {x : State N K} (hx : least x = K)
    (ω : ℕ → State N K) :
    Rhone.MarkovChain.hitTime (above N K (least x + 1)) ω = ⊤ := by
  rw [hx, above_cap_eq_empty]
  exact hitTime_eq_top_iff.mpr (fun n => notMem_empty (ω n))

end Rhone.MarkovChain.MoranMullerRatchet
