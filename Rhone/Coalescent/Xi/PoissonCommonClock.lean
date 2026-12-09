/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.PoissonPaintboxGenealogy
public import Rhone.Coalescent.Lambda.InfiniteLambdaRepeatedTimes

/-! # A common Poisson clock reconstructed from finite capped birth chains -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent.ExchangeablePartition

open Finset MeasureTheory ProbabilityTheory Rhone.MarkovChain
open scoped ENNReal NNReal

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), pp. 10–11. -/
def poissonCountCap (n m : ℕ) : Fin (n + 1) :=
  ⟨min m n, Nat.lt_succ_of_le (min_le_right _ _)⟩

private theorem poissonCountCap_add (n m k : ℕ) :
    poissonCountCap n ((poissonCountCap n m).val + k) = poissonCountCap n (m + k) := by
  apply Fin.ext
  change min (min m n + k) n = min (m + k) n
  by_cases h : m ≤ n
  · rw [min_eq_left h]
  · have h' : n ≤ m := by omega
    rw [min_eq_right h', min_eq_right (by omega), min_eq_right (by omega)]

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), pp. 10–11. -/
def cappedPoissonJumpChain (n : ℕ) : FinChain (Fin (n + 1)) where
  P x y := if y = poissonCountCap n (x.val + 1) then 1 else 0
  nonneg x y := by split_ifs <;> norm_num
  row_sum x := by simp

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), pp. 10–11. -/
def cappedPoissonGenerator (r : ℝ≥0) (n : ℕ) : RateChain (Fin (n + 1)) where
  Q := (r : ℝ) • ((cappedPoissonJumpChain n).P - 1)
  off_diag_nonneg x y hxy := by
    rw [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_ne hxy, sub_zero, smul_eq_mul]
    exact mul_nonneg r.property ((cappedPoissonJumpChain n).nonneg x y)
  row_sum x := by
    simp [Matrix.sub_apply, smul_eq_mul, ← mul_sum, sum_sub_distrib,
      (cappedPoissonJumpChain n).row_sum, Matrix.one_apply]

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), pp. 10–11. -/
theorem cappedPoissonJumpChain_stepN (n k : ℕ) (x y : Fin (n + 1)) :
    (cappedPoissonJumpChain n).stepN k x y =
      if y = poissonCountCap n (x.val + k) then 1 else 0 := by
  induction k generalizing y with
  | zero =>
    have he : poissonCountCap n (x.val + 0) = x := by
      apply Fin.ext
      exact min_eq_left (Nat.lt_succ_iff.mp x.isLt)
    rw [FinChain.stepN_zero, Matrix.one_apply, he]
    by_cases h : x = y
    · subst y; rfl
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  | succ k ih =>
    rw [FinChain.stepN_succ', Matrix.mul_apply]
    simp only [ih, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
    change (if y = poissonCountCap n ((poissonCountCap n (x.val + k)).val + 1)
      then (1 : ℝ) else 0) = _
    rw [poissonCountCap_add]
    rfl

private theorem cappedPoissonJumpChain_affine (r : ℝ≥0) (hr : 0 < r) (n : ℕ) :
    (cappedPoissonJumpChain n).P = 1 + (r : ℝ)⁻¹ • (cappedPoissonGenerator r n).Q := by
  change _ = 1 + (r : ℝ)⁻¹ • ((r : ℝ) • ((cappedPoissonJumpChain n).P - 1))
  rw [smul_smul, inv_mul_cancel₀ (NNReal.coe_pos.mpr hr).ne', one_smul]
  abel

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), pp. 10–11. -/
theorem cappedPoisson_semigroup_singleton (r : ℝ≥0) (hr : 0 < r) (n : ℕ)
    (t : ℝ≥0) (x y : Fin (n + 1)) :
    ((poissonMeasure (r * t)).map (fun j => poissonCountCap n (x.val + j))) {y} =
      ENNReal.ofReal ((cappedPoissonGenerator r n).semigroup t x y) := by
  let F := fun j => poissonCountCap n (x.val + j)
  let A := F ⁻¹' {y}
  have hA : MeasurableSet A := MeasurableSet.of_discrete
  change ((poissonMeasure (r * t)).map F) {y} = _
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton y)]
  change poissonMeasure (r * t) A = _
  rw [← lintegral_indicator_one hA, ← RateChain.lintegral_ofReal_stepN_poisson_eq_semigroup _
    (cappedPoissonJumpChain n) r hr (cappedPoissonJumpChain_affine r hr n)]
  apply lintegral_congr
  intro j
  rw [cappedPoissonJumpChain_stepN]
  by_cases h : j ∈ A
  · have hj : F j = y := h
    simp [Set.indicator_of_mem h, ← hj, F]
  · have hj : F j ≠ y := h
    rw [Set.indicator_of_notMem h, ite_eq_right (Ne.symm hj)]
    exact ENNReal.ofReal_zero.symm

private theorem poissonCountCap_comp {m n : ℕ} (h : m ≤ n) (k : ℕ) :
    poissonCountCap m (poissonCountCap n k).val = poissonCountCap m k := by
  apply Fin.ext
  change min (min k n) m = min k m
  rw [min_assoc, min_eq_right h]

private theorem poissonCountCap_zero (m : ℕ) : poissonCountCap m 0 = 0 := by
  apply Fin.ext
  simp [poissonCountCap]

private theorem cappedClock_sum_filter_dirac {S T : Type*} [Fintype S] [DecidableEq S]
    [DecidableEq T] (f : S → T) (x : S) (y : T) :
    (∑ z with f z = y, if z = x then (1 : ℝ) else 0) = if f x = y then 1 else 0 := by
  classical
  by_cases hx : f x = y
  · rw [ite_eq_left hx, sum_eq_single_of_mem x (mem_filter.mpr ⟨mem_univ _, hx⟩)]
    · simp
    · intro z _ hz
      rw [ite_eq_right hz]
  · rw [ite_eq_right hx]
    apply sum_eq_zero
    intro z hz
    have hzx : z ≠ x := fun h => hx (h ▸ (mem_filter.mp hz).2)
    rw [ite_eq_right hzx]

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), pp. 10–11. -/
theorem cappedPoissonGenerator_lumps (r : ℝ≥0) {m n : ℕ} (h : m ≤ n) :
    (cappedPoissonGenerator r n).Lumps (fun x => poissonCountCap m x.val)
      (cappedPoissonGenerator r m) := by
  classical
  let f (x : Fin (n + 1)) := poissonCountCap m x.val
  intro x y
  have hs : f (poissonCountCap n (x.val + 1)) = poissonCountCap m ((f x).val + 1) := by
    rw [poissonCountCap_add]
    exact poissonCountCap_comp h _
  have hP : (∑ z with f z = y, (cappedPoissonJumpChain n).P x z) =
      (cappedPoissonJumpChain m).P (f x) y := by
    change (∑ z with f z = y, if z = poissonCountCap n (x.val + 1) then (1 : ℝ) else 0) =
      if y = poissonCountCap m ((f x).val + 1) then 1 else 0
    rw [cappedClock_sum_filter_dirac, hs]
    by_cases h : y = poissonCountCap m ((f x).val + 1)
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  have hI : (∑ z with f z = y, (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) x z) =
      (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (f x) y := by
    simp_rw [Matrix.one_apply]
    have he (z : Fin (n + 1)) : (if x = z then (1 : ℝ) else 0) = if z = x then 1 else 0 := by
      by_cases h : x = z
      · rw [ite_eq_left h, ite_eq_left h.symm]
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
    simp_rw [he]
    exact cappedClock_sum_filter_dirac f x y
  change (∑ z with f z = y, (r : ℝ) * ((cappedPoissonJumpChain n).P x z -
    (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) x z)) = _
  rw [← mul_sum, sum_sub_distrib, hP, hI]
  rfl

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), pp. 10–11. -/
def cappedPoissonPathLaw (r : ℝ≥0) (n : ℕ) : Measure (ℝ≥0 → Fin (n + 1)) :=
  Classical.choose (finiteChain_pathLaw_existsUnique (cappedPoissonGenerator r n) 0).exists

instance (r : ℝ≥0) (n : ℕ) : IsProbabilityMeasure (cappedPoissonPathLaw r n) :=
  (Classical.choose_spec
    (finiteChain_pathLaw_existsUnique (cappedPoissonGenerator r n) 0).exists).1

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), pp. 10–11. -/
theorem cappedPoissonPathLaw_hasFDD (r : ℝ≥0) (n : ℕ) :
    (cappedPoissonGenerator r n).HasFDD 0 (cappedPoissonPathLaw r n) (fun t w => w t) := by
  apply finiteChain_hasFDD_of_fddFinset
  · exact measurable_pi_apply
  · intro I
    rw [show (fun (w : ℝ≥0 → Fin (n + 1)) (t : I) => w t) = I.restrict from rfl]
    exact (Classical.choose_spec
      (finiteChain_pathLaw_existsUnique (cappedPoissonGenerator r n) 0).exists).2 I

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), pp. 10–11. -/
theorem cappedPoissonPathLaw_map_cap (r : ℝ≥0) {m n : ℕ} (h : m ≤ n) :
    (cappedPoissonPathLaw r n).map (fun w t => poissonCountCap m (w t).val) =
      cappedPoissonPathLaw r m := by
  have hF := (cappedPoissonGenerator_lumps r h).hasFDD_comp (cappedPoissonPathLaw_hasFDD r n)
  have he : poissonCountCap m (0 : Fin (n + 1)).val = 0 := poissonCountCap_zero _
  rw [he] at hF
  have hh := hF.map_eq (cappedPoissonPathLaw_hasFDD r m)
  simpa only [← Function.id_def, Measure.map_id] using hh

private theorem clockCountThrough_add {k : ℕ} (u : Fin k → ℕ) (i : Fin k) :
    clockCountThrough u i =
      (Fin.cons 0 (clockCountThrough u) : Fin (k + 1) → ℕ) i.castSucc + u i := by
  unfold clockCountThrough
  rw [sum_range_succ, dite_eq_left i.isLt]
  congr 1
  cases k with
  | zero => exact i.elim0
  | succ k =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · rw [← Fin.succ_castSucc, Fin.cons_succ]
      rfl

private theorem cappedClockCount_recur {k : ℕ} (u : Fin k → ℕ) (n : ℕ) (i : Fin k) :
    poissonCountCap n (clockCountThrough u i) =
      poissonCountCap n
        (((Fin.cons 0 (fun j => poissonCountCap n (clockCountThrough u j)) :
          Fin (k + 1) → Fin (n + 1)) i.castSucc).val + u i) := by
  rw [clockCountThrough_add u i]
  have he :
      (Fin.cons 0 (fun j => poissonCountCap n (clockCountThrough u j)) :
        Fin (k + 1) → Fin (n + 1)) i.castSucc =
      poissonCountCap n ((Fin.cons 0 (clockCountThrough u) : Fin (k + 1) → ℕ) i.castSucc) := by
    cases k with
    | zero => exact i.elim0
    | succ k =>
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [poissonCountCap_zero]
      · rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ]
  rw [he, poissonCountCap_add]

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), pp. 10–11. -/
theorem poissonCountFDD_map_cap (r : ℝ≥0) (hr : 0 < r) {k : ℕ}
    (t : Fin k → ℝ≥0) (ht : Monotone t) (n : ℕ) :
    (poissonCountFDD r t ht).map (fun p i => poissonCountCap n (p i)) =
      (cappedPoissonGenerator r n).fdd 0 (fun i => (t i : ℝ)) := by
  classical
  let Δ := xiPoissonObservationIntervals t ht
  let μ (i : Fin k) := poissonMeasure (r * Δ i)
  let F (u : Fin k → ℕ) (i : Fin k) := poissonCountCap n (clockCountThrough u i)
  have hf : Measurable F := measurable_of_countable _
  rw [poissonCountFDD, Measure.map_map Measurable.of_discrete (measurable_of_countable _)]
  change (Measure.infinitePi μ).map F = _
  apply Measure.ext_of_singleton
  intro q
  let B (i : Fin k) : Set ℕ := {j |
    poissonCountCap n (((Fin.cons 0 q : Fin (k + 1) → Fin (n + 1)) i.castSucc).val + j) = q i}
  have he : F ⁻¹' {q} = Set.pi (Set.univ : Set (Fin k)) B := by
    ext u
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro hu i
      have hrec := cappedClockCount_recur u n i
      change F u i = _ at hrec
      change poissonCountCap n
        (((Fin.cons 0 q : Fin (k + 1) → Fin (n + 1)) i.castSucc).val + u i) = q i
      rw [← hu]
      exact hrec.symm
    · intro h
      funext i
      cases k with
      | zero => exact i.elim0
      | succ k =>
        induction i using Fin.induction with
        | zero =>
          have h₀ := h 0
          change poissonCountCap n
            (((Fin.cons 0 q : Fin (k + 2) → Fin (n + 1)) (0 : Fin (k+1)).castSucc).val +
              u 0) = q 0 at h₀
          exact (cappedClockCount_recur u n 0).trans h₀
        | succ i ih =>
          have hi := h i.succ
          change poissonCountCap n
            (((Fin.cons 0 q : Fin (k + 2) → Fin (n + 1)) i.succ.castSucc).val +
              u i.succ) = q i.succ at hi
          have hrec := cappedClockCount_recur u n i.succ
          change F u i.succ = poissonCountCap n
            (((Fin.cons 0 (F u) : Fin (k + 2) → Fin (n + 1)) i.succ.castSucc).val +
              u i.succ) at hrec
          simp only [← Fin.succ_castSucc, Fin.cons_succ] at hi hrec
          rw [hrec, ih, hi]
  rw [Measure.map_apply hf (measurableSet_singleton q), he,
    ← Finset.coe_univ, Measure.infinitePi_pi μ (fun _ _ => MeasurableSet.of_discrete),
    RateChain.fdd_apply_singleton, RateChain.fddMass_eq_chainProd, chainProd]
  let z := fun i : Fin k => (Fin.cons 0 q : Fin (k + 1) → Fin (n + 1)) i.castSucc
  change _ = ENNReal.ofReal (∏ i, (cappedPoissonGenerator r n).semigroup (Δ i) (z i) (q i))
  rw [ENNReal.ofReal_prod_of_nonneg (f := fun i =>
    (cappedPoissonGenerator r n).semigroup (Δ i) (z i) (q i))
      (fun i _ => (cappedPoissonGenerator r n).semigroup_nonneg (Δ i).property _ _)]
  apply prod_congr rfl
  intro i _
  exact ((Measure.map_apply Measurable.of_discrete (measurableSet_singleton (q i))).symm.trans
    (cappedPoisson_semigroup_singleton r hr n (Δ i) (z i) (q i)))

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), pp. 10–11. -/
abbrev CappedPoissonClockSpace := ∀ i : ℕ × ℝ≥0, Fin (i.1 + 1)

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), pp. 10–11. -/
def cappedClockObservation (I : Finset (ℕ × ℝ≥0)) {n : ℕ}
    (_hn : I.sup Prod.fst ≤ n) (w : ℝ≥0 → Fin (n + 1)) (i : I) : Fin (i.val.1 + 1) :=
  poissonCountCap i.val.1 (w i.val.2).val

private theorem measurable_cappedClockObservation (I : Finset (ℕ × ℝ≥0)) {n : ℕ}
    (hn : I.sup Prod.fst ≤ n) : Measurable (cappedClockObservation I hn) :=
  Measurable.of_eval fun i =>
    (Measurable.of_discrete (f := fun x : Fin (n + 1) => poissonCountCap i.val.1 x.val)).comp
      (measurable_pi_apply i.val.2)

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), pp. 10–11. -/
def cappedClockMarginal (r : ℝ≥0) (I : Finset (ℕ × ℝ≥0)) :
    Measure (∀ i : I, Fin (i.val.1 + 1)) :=
  (cappedPoissonPathLaw r (I.sup Prod.fst)).map (cappedClockObservation I le_rfl)

instance (r : ℝ≥0) (I : Finset (ℕ × ℝ≥0)) :
    IsProbabilityMeasure (cappedClockMarginal r I) := by
  unfold cappedClockMarginal
  infer_instance

private theorem cappedClockMarginal_eq_for_bound (r : ℝ≥0)
    (I : Finset (ℕ × ℝ≥0)) {n : ℕ} (hn : I.sup Prod.fst ≤ n) :
    (cappedPoissonPathLaw r n).map (cappedClockObservation I hn) = cappedClockMarginal r I := by
  let f (w : ℝ≥0 → Fin (n + 1)) (t : ℝ≥0) := poissonCountCap (I.sup Prod.fst) (w t).val
  have hf : Measurable f := Measurable.of_eval fun t =>
    (Measurable.of_discrete (f := fun x : Fin (n + 1) =>
      poissonCountCap (I.sup Prod.fst) x.val)).comp (measurable_pi_apply t)
  have he : cappedClockObservation I le_rfl ∘ f = cappedClockObservation I hn := by
    funext w i
    exact poissonCountCap_comp (le_sup (f := Prod.fst) i.property) _
  have hl : (cappedPoissonPathLaw r n).map f = cappedPoissonPathLaw r (I.sup Prod.fst) :=
    cappedPoissonPathLaw_map_cap r hn
  rw [← he, ← Measure.map_map (measurable_cappedClockObservation I le_rfl) hf, hl]
  rfl

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), pp. 10–11. -/
theorem cappedClockMarginal_projective (r : ℝ≥0) :
    IsProjectiveMeasureFamily (α := fun i : ℕ × ℝ≥0 => Fin (i.1 + 1))
      (cappedClockMarginal r) := by
  intro I J hJI
  have hb : J.sup Prod.fst ≤ I.sup Prod.fst := Finset.sup_mono hJI
  change cappedClockMarginal r J =
    ((cappedPoissonPathLaw r (I.sup Prod.fst)).map (cappedClockObservation I le_rfl)).map
      (Finset.restrict₂ (π := fun i : ℕ × ℝ≥0 => Fin (i.1 + 1)) hJI)
  have hR : Measurable (Finset.restrict₂
      (π := fun i : ℕ × ℝ≥0 => Fin (i.1 + 1)) hJI) := Finset.measurable_restrict₂ hJI
  rw [Measure.map_map hR (measurable_cappedClockObservation I le_rfl)]
  exact (cappedClockMarginal_eq_for_bound r J hb).symm

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), pp. 10–11. -/
def jointCappedPoissonClockLaw (r : ℝ≥0) : Measure CappedPoissonClockSpace :=
  Classical.choose (finite_projectiveLimit_existsUnique
    (X := fun i : ℕ × ℝ≥0 => Fin (i.1 + 1))
    (cappedClockMarginal r) (cappedClockMarginal_projective r)).exists

instance (r : ℝ≥0) : IsProbabilityMeasure (jointCappedPoissonClockLaw r) :=
  (Classical.choose_spec (finite_projectiveLimit_existsUnique
    (X := fun i : ℕ × ℝ≥0 => Fin (i.1 + 1))
    (cappedClockMarginal r) (cappedClockMarginal_projective r)).exists).1

private theorem jointCappedPoissonClockLaw_projective (r : ℝ≥0) :
    IsProjectiveLimit (jointCappedPoissonClockLaw r) (cappedClockMarginal r) :=
  (Classical.choose_spec (finite_projectiveLimit_existsUnique
    (X := fun i : ℕ × ℝ≥0 => Fin (i.1 + 1))
    (cappedClockMarginal r) (cappedClockMarginal_projective r)).exists).2

private theorem poissonCountCap_val {n : ℕ} (x : Fin (n + 1)) :
    poissonCountCap n x.val = x := by
  apply Fin.ext
  exact min_eq_left (Nat.lt_succ_iff.mp x.isLt)

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), pp. 10–11. -/
theorem jointCappedPoissonClockLaw_map_schedule (r : ℝ≥0) (n : ℕ) {k : ℕ}
    (t : Fin k → ℝ≥0) :
    (jointCappedPoissonClockLaw r).map (fun p i => p (n,t i)) =
      (cappedPoissonPathLaw r n).map (fun w i => w (t i)) := by
  let I : Finset (ℕ × ℝ≥0) := univ.image (fun i : Fin k => (n,t i))
  have hti (i : Fin k) : (n,t i) ∈ I := mem_image.mpr ⟨i, mem_univ _, rfl⟩
  have hb : I.sup Prod.fst ≤ n := by
    apply Finset.sup_le
    intro j hj
    obtain ⟨_, _, rfl⟩ := mem_image.mp hj
    exact le_rfl
  let f (p : ∀ i : I, Fin (i.val.1 + 1)) (i : Fin k) := p ⟨(n,t i), hti i⟩
  have hf : Measurable f := Measurable.of_eval fun i => measurable_pi_apply (⟨(n,t i), hti i⟩ : I)
  change (jointCappedPoissonClockLaw r).map (f ∘ I.restrict) = _
  rw [← Measure.map_map hf (Finset.measurable_restrict I), jointCappedPoissonClockLaw_projective,
    ← cappedClockMarginal_eq_for_bound r I hb,
    Measure.map_map hf (measurable_cappedClockObservation I hb)]
  congr 1
  funext w i
  exact poissonCountCap_val (w (t i))

private theorem jointCappedPoissonClockLaw_ae_compatible (r t : ℝ≥0) :
    ∀ᵐ p ∂jointCappedPoissonClockLaw r, ∀ m n : ℕ, m ≤ n →
      poissonCountCap m (p (n,t)).val = p (m,t) := by
  simp only [ae_all_iff]
  intro m n h
  let I : Finset (ℕ × ℝ≥0) := {(m,t), (n,t)}
  let im : I := ⟨(m,t), mem_insert_self _ _⟩
  let jn : I := ⟨(n,t), mem_insert_of_mem (mem_singleton_self _)⟩
  let A : Set (∀ i : I, Fin (i.val.1 + 1)) :=
    {z | poissonCountCap m (z jn).val = z im}
  have hA : MeasurableSet A := MeasurableSet.of_discrete
  have hπ : Measurable (I.restrict : CappedPoissonClockSpace → _) := measurable_restrict I
  have hb : I.sup Prod.fst ≤ n := by
    apply Finset.sup_le
    intro j hj
    simp only [I, mem_insert, mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact h
    · exact le_rfl
  change ∀ᵐ p ∂jointCappedPoissonClockLaw r,
    I.restrict (π := fun i : ℕ × ℝ≥0 => Fin (i.1 + 1)) p ∈ A
  apply (ae_map_iff hπ.aemeasurable hA).mp
  rw [jointCappedPoissonClockLaw_projective, ← cappedClockMarginal_eq_for_bound r I hb]
  apply (ae_map_iff (measurable_cappedClockObservation I hb).aemeasurable hA).mpr
  exact Filter.Eventually.of_forall fun w => poissonCountCap_comp h (w t).val

private theorem jointCappedPoissonClockLaw_map_eval (r : ℝ≥0) (hr : 0 < r)
    (n : ℕ) (t : ℝ≥0) :
    (jointCappedPoissonClockLaw r).map (fun p => p (n,t)) =
      (poissonMeasure (r * t)).map (poissonCountCap n) := by
  let T : Fin 1 → ℝ≥0 := fun _ => t
  let e (q : Fin 1 → Fin (n + 1)) := q 0
  have he : Measurable e := measurable_pi_apply 0
  have hj := congrArg (Measure.map e) (jointCappedPoissonClockLaw_map_schedule r n T)
  rw [Measure.map_map he (Measurable.of_eval fun i => measurable_pi_apply (n,T i)),
    Measure.map_map he (Measurable.of_eval fun i => measurable_pi_apply (T i))] at hj
  change (jointCappedPoissonClockLaw r).map (fun p => p (n,t)) =
    (cappedPoissonPathLaw r n).map (fun p => p t) at hj
  rw [hj, finiteChain_hasFDD_map_eval (cappedPoissonPathLaw_hasFDD r n) t]
  apply Measure.ext_of_singleton
  intro y
  rw [FinChain.kernel_apply_singleton]
  simpa only [RateChain.semigroupChain, Fin.val_zero, zero_add] using
    (cappedPoisson_semigroup_singleton r hr n t 0 y).symm

private theorem jointCappedPoissonClockLaw_ae_unsaturated (r : ℝ≥0) (hr : 0 < r)
    (t : ℝ≥0) : ∀ᵐ p ∂jointCappedPoissonClockLaw r, ∃ n : ℕ, (p (n,t)).val < n := by
  let μ := poissonMeasure (r * t)
  let A (n : ℕ) : Set ℕ := Set.Ici n
  have hA : Antitone A := fun _ _ h => Set.Ici_subset_Ici.mpr h
  have he : (⋂ n, A n) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact (Nat.not_succ_le_self x) (Set.mem_iInter.mp hx (x + 1))
  have hinf : (⨅ n, μ (A n)) = 0 := by
    rw [← hA.measure_iInter (μ := μ) (fun _ => MeasurableSet.of_discrete.nullMeasurableSet)
      ⟨0, measure_ne_top _ _⟩, he, measure_empty]
  have hcap (n : ℕ) :
      jointCappedPoissonClockLaw r {p | n ≤ (p (n,t)).val} = μ (A n) := by
    let B : Set (Fin (n + 1)) := {x | n ≤ x.val}
    have hB : MeasurableSet B := MeasurableSet.of_discrete
    change jointCappedPoissonClockLaw r ((fun p => p (n,t)) ⁻¹' B) = _
    rw [← Measure.map_apply (measurable_pi_apply (n,t)) hB,
      jointCappedPoissonClockLaw_map_eval r hr, Measure.map_apply Measurable.of_discrete hB]
    congr 1
    ext j
    change n ≤ min j n ↔ n ≤ j
    simp
  rw [ae_iff]
  apply nonpos_iff_eq_zero.mp
  rw [← hinf]
  apply le_iInf
  intro n
  rw [← hcap]
  apply measure_mono
  intro p hp
  exact Nat.le_of_not_gt (fun hn => hp ⟨n, hn⟩)

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), pp. 10–11. -/
def poissonClockWitness (t : ℝ≥0) (n : ℕ) (p : CappedPoissonClockSpace) : Prop :=
  (p (n,t)).val < n ∨ (n = 0 ∧ ¬ ∃ m : ℕ, (p (m,t)).val < m)

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), pp. 10–11. -/
theorem poissonClockWitness_exists (t : ℝ≥0) (p : CappedPoissonClockSpace) :
    ∃ n, poissonClockWitness t n p := by
  by_cases h : ∃ m : ℕ, (p (m,t)).val < m
  · obtain ⟨m, hm⟩ := h
    exact ⟨m, Or.inl hm⟩
  · exact ⟨0, Or.inr ⟨rfl, h⟩⟩

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), pp. 10–11. -/
def decodeCappedPoissonClock (p : CappedPoissonClockSpace) (t : ℝ≥0) : ℕ := by
  classical
  exact (p (Nat.find (poissonClockWitness_exists t p), t)).val

private theorem measurable_decodeCappedPoissonClock : Measurable decodeCappedPoissonClock := by
  apply Measurable.of_eval
  intro t
  have hp (m : ℕ) : MeasurableSet {p : CappedPoissonClockSpace | (p (m,t)).val < m} := by
    let B : Set (Fin (m + 1)) := {x | x.val < m}
    change MeasurableSet ((fun p : CappedPoissonClockSpace => p (m,t)) ⁻¹' B)
    exact measurable_pi_apply (m,t) (MeasurableSet.of_discrete (s := B))
  have hfail : MeasurableSet {p : CappedPoissonClockSpace | ¬ ∃ m : ℕ, (p (m,t)).val < m} := by
    have he : {p : CappedPoissonClockSpace | ∃ m : ℕ, (p (m,t)).val < m} =
        ⋃ m : ℕ, {p | (p (m,t)).val < m} := by
      ext p
      simp
    exact (he ▸ MeasurableSet.iUnion hp).compl
  classical
  exact Measurable.find (p := poissonClockWitness t)
    (fun m => (Measurable.of_discrete (f := Fin.val)).comp (measurable_pi_apply (m,t)))
    (fun m => by
      by_cases hm : m = 0
      · subst m
        simpa [poissonClockWitness] using hfail
      · simpa [poissonClockWitness, hm] using hp m)
    (poissonClockWitness_exists t)

private theorem jointCappedPoissonClockLaw_ae_decode (r : ℝ≥0) (hr : 0 < r) (t : ℝ≥0) :
    ∀ᵐ p ∂jointCappedPoissonClockLaw r, ∀ m : ℕ,
      poissonCountCap m (decodeCappedPoissonClock p t) = p (m,t) := by
  classical
  filter_upwards [jointCappedPoissonClockLaw_ae_compatible r t,
    jointCappedPoissonClockLaw_ae_unsaturated r hr t] with p hcompat hP
  intro m
  let j := Nat.find (poissonClockWitness_exists t p)
  have hj : (p (j,t)).val < j :=
    (Nat.find_spec (poissonClockWitness_exists t p)).resolve_right fun h => h.2 hP
  change poissonCountCap m (p (j,t)).val = p (m,t)
  rcases le_total m j with hm | hm
  · exact hcompat m j hm
  · have h := congrArg Fin.val (hcompat j m hm)
    change min (p (m,t)).val j = (p (j,t)).val at h
    have he : (p (m,t)).val = (p (j,t)).val := by
      by_cases hb : (p (m,t)).val ≤ j
      · rwa [min_eq_left hb] at h
      · rw [min_eq_right (by omega)] at h
        omega
    rw [← he, poissonCountCap_val]

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), pp. 10–11. -/
def poissonCommonClockLaw (r : ℝ≥0) : Measure (ℝ≥0 → ℕ) :=
  (jointCappedPoissonClockLaw r).map decodeCappedPoissonClock

instance (r : ℝ≥0) : IsProbabilityMeasure (poissonCommonClockLaw r) :=
  (Measure.isProbabilityMeasure_map_iff measurable_decodeCappedPoissonClock.aemeasurable).mpr
    inferInstance

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), pp. 10–11. -/
theorem poissonCommonClockLaw_fdd (r : ℝ≥0) (hr : 0 < r) {k : ℕ}
    (t : Fin k → ℝ≥0) (ht : Monotone t) :
    (poissonCommonClockLaw r).map (fun z i => z (t i)) = poissonCountFDD r t ht := by
  let e (z : ℝ≥0 → ℕ) (i : Fin k) := z (t i)
  have he : Measurable e := Measurable.of_eval fun i => measurable_pi_apply (t i)
  let μ := (poissonCommonClockLaw r).map e
  let ν := poissonCountFDD r t ht
  change μ = ν
  apply Measure.ext_of_singleton
  intro q
  let n := univ.sup q + 1
  let f (u : Fin k → ℕ) (i : Fin k) := poissonCountCap n (u i)
  have hf : Measurable f := measurable_of_countable _
  have hfq : f ⁻¹' {f q} = {q} := by
    ext u
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hu
      funext i
      have hq : q i < n := Nat.lt_succ_of_le (le_sup (f := q) (mem_univ i))
      have hi := congrArg Fin.val (congrFun hu i)
      change min (u i) n = min (q i) n at hi
      rw [min_eq_left hq.le] at hi
      by_cases hb : u i ≤ n
      · rwa [min_eq_left hb] at hi
      · rw [min_eq_right (by omega)] at hi
        omega
    · exact congrArg f
  have hcap : μ.map f = ν.map f := by
    have hdecode : (fun p : CappedPoissonClockSpace => f (e (decodeCappedPoissonClock p))) =ᵐ[
        jointCappedPoissonClockLaw r] (fun p i => p (n,t i)) := by
      have hcoord (i : Fin k) : ∀ᵐ p ∂jointCappedPoissonClockLaw r,
          poissonCountCap n (decodeCappedPoissonClock p (t i)) = p (n,t i) :=
        (jointCappedPoissonClockLaw_ae_decode r hr (t i)).mono fun _ h => h n
      exact (ae_all_iff.mpr hcoord).mono fun _ h => funext h
    calc
      μ.map f = (jointCappedPoissonClockLaw r).map
          (fun p => f (e (decodeCappedPoissonClock p))) := by
        dsimp only [μ, poissonCommonClockLaw]
        rw [Measure.map_map he measurable_decodeCappedPoissonClock,
          Measure.map_map hf (he.comp measurable_decodeCappedPoissonClock)]
        rfl
      _ = (jointCappedPoissonClockLaw r).map (fun p i => p (n,t i)) := Measure.map_congr hdecode
      _ = (cappedPoissonPathLaw r n).map (fun p i => p (t i)) :=
        jointCappedPoissonClockLaw_map_schedule r n t
      _ = ν.map f := ((cappedPoissonPathLaw_hasFDD r n).map_fdd k t ht).trans
        (poissonCountFDD_map_cap r hr t ht n).symm
  have h := congrArg (fun ρ : Measure (Fin k → Fin (n + 1)) => ρ {f q}) hcap
  simpa only [Measure.map_apply hf (measurableSet_singleton _), hfq] using h

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), pp. 10–11. -/
theorem xiCommonPoissonPaintboxPathLaw_eq (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (h₀ : xiEventIntensityMeasure Ξ Set.univ ≠ 0) (hfin : xiEventIntensityMeasure Ξ Set.univ ≠ ∞) :
    ((poissonCommonClockLaw (xiPaintboxEventRate Ξ)).prod
      (xiGenerationColourStream Ξ (xiPaintboxEventRate Ξ)⁻¹)).map xiPoissonPaintboxPath =
      xiProcessLaw Ξ :=
  xiPoissonPaintboxPathLaw_eq Ξ h₀ hfin _ fun t ht =>
    poissonCommonClockLaw_fdd _ (xiPaintboxEventRate_pos Ξ h₀ hfin) t ht

end Rhone.Coalescent.ExchangeablePartition
