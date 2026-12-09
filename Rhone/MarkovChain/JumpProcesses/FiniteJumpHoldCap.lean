/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.JumpProcesses.CoarseningJumpBound
public import Rhone.MarkovChain.JumpProcesses.FiniteArrivalEvaluation
public import Rhone.MarkovChain.JumpProcesses.FiniteJumpHoldPath

/-! # Sufficient finite caps for strictly coarsening jump-and-hold paths -/

@[expose] public section

namespace Rhone.MarkovChain

open Filter MeasureTheory MeasureTheory.Measure ProbabilityTheory
open External.RandomTrees.Skorokhod

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
theorem ae_clockLaw_pos : ∀ᵐ e ∂clockLaw, ∀ j, 0 < e j := by
  have hzero : expMeasure 1 (Set.Iic 0) = 0 := by
    apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
    rw [← cdf_eq_real, cdf_expMeasure_eq one_pos]
    simp
  have h : ∀ᵐ e ∂expMeasure 1, 0 < e := by
    rw [ae_iff]
    simp only [not_lt]
    change expMeasure 1 (Set.Iic 0) = 0
    exact hzero
  refine ae_all_iff.mpr fun j => ?_
  rw [← Measure.infinitePi_map_eval (fun _ : ℕ => expMeasure 1) j] at h
  exact (ae_map_iff (measurable_pi_apply j).aemeasurable measurableSet_Ioi).mp h

private theorem exists_reached_arrival_prefix {k : ℕ} {a : Fin k → WithTop ℝ}
    (ha : Monotone a) (t : ℝ) :
    ∃ j ≤ k, ∀ i : Fin k, a i ≤ (t : WithTop ℝ) ↔ i.val < j := by
  let b (i : Fin k) : ℕ := if a i ≤ (t : WithTop ℝ) then 0 else 1
  have hb : Monotone b := by
    intro i j hij
    by_cases hj : a j ≤ (t : WithTop ℝ)
    · simp [b, hj, (ha hij).trans hj]
    · by_cases hi : a i ≤ (t : WithTop ℝ) <;> simp [b, hi, hj]
  obtain ⟨r, hr, h⟩ := exists_arrival_prefix (T := 1) hb
  refine ⟨r, hr, fun i => ?_⟩
  have hi : b i < 1 ↔ a i ≤ (t : WithTop ℝ) := by
    by_cases h' : a i ≤ (t : WithTop ℝ) <;> simp [b, h']
  exact hi.symm.trans (h i)

namespace RateChain

variable {A : Type*} [Fintype A] (R : RateChain A)

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
theorem finiteJumpHoldPath_eq_of_top_tail {S : Type*} [TopologicalSpace S]
    {k l : ℕ} (hkl : k ≤ l) {T : ℝ} (hT : 0 < T) (label : A → S)
    (p : (ℕ → A) × (ℕ → ℝ)) (he : ∀ j, 0 < p.2 j)
    (hTop : ∀ j, k ≤ j →
      clockArrival (fun i => exponentialHold (R.rate (p.1 i)) (p.2 i)) (j + 1) = ⊤) :
    R.finiteJumpHoldPath (k := l) hT label p = R.finiteJumpHoldPath (k := k) hT label p := by
  let hold (j : ℕ) := exponentialHold (R.rate (p.1 j)) (p.2 j)
  let arrival (j : ℕ) := clockArrival hold (j + 1)
  have hpos (j : ℕ) : 0 < hold j := exponentialHold_pos (R.rate_nonneg _) (he j)
  have hmono : Monotone arrival :=
    fun _ _ h => clockArrival_mono (fun j => (hpos j).le) (Nat.succ_le_succ h)
  apply External.RandomTrees.Skorokhod.ext
  intro t
  obtain ⟨r, hr, hp⟩ := exists_reached_arrival_prefix
    (a := fun i : Fin k => arrival i.val) (fun _ _ h => hmono h) (t : ℝ)
  have hEval (m : ℕ) (hm : k ≤ m)
      (hq : ∀ i : Fin m, arrival i.val ≤ ((t : ℝ) : WithTop ℝ) ↔ i.val < r) :
      R.finiteJumpHoldPath (k := m) hT label p t = label (p.1 r) := by
    exact finiteArrivalPath_apply_of_latest hT _ (fun _ _ h => hmono h)
      (fun i => clockArrival_succ_pos hpos i.val)
      (fun _ _ h htop => clockArrival_strict_before_top hpos (Nat.succ_lt_succ h) htop)
      t ⟨r, Nat.lt_succ_of_le (hr.trans hm)⟩ hq
  rw [hEval k le_rfl hp]
  apply hEval l hkl
  intro i
  by_cases hi : i.val < k
  · exact hp ⟨i.val, hi⟩
  · change clockArrival hold (i.val + 1) ≤ ((t : ℝ) : WithTop ℝ) ↔ i.val < r
    rw [hTop i.val (Nat.le_of_not_lt hi)]
    exact iff_of_false (WithTop.coe_lt_top _).not_ge (fun h => hi (h.trans_le hr))

variable [DecidableEq A] [MeasurableSpace A] [DiscreteMeasurableSpace A]

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
theorem ae_jumpHoldLaw_arrival_top_of_card {B : Type*} [PartialOrder B] (rank : A → B)
    (hQ : ∀ a b, a ≠ b → R.Q a b ≠ 0 → rank a < rank b) (x : A) :
    ∀ᵐ p ∂R.jumpHoldLaw x, ∀ j, Fintype.card A ≤ j →
      clockArrival (fun i => exponentialHold (R.rate (p.1 i)) (p.2 i)) j = ⊤ := by
  unfold jumpHoldLaw
  filter_upwards [quasiMeasurePreserving_fst.ae (R.jumpChain.ae_pathLaw_step_ne_zero x)]
    with p hp j hj
  obtain ⟨n, hn, hz⟩ := R.exists_zero_rate_of_strict_jump_labels rank hQ p.1 hp
  let hold (i : ℕ) := exponentialHold (R.rate (p.1 i)) (p.2 i)
  have hfirst : clockArrival hold (n + 1) = ⊤ := by
    simp [clockArrival, hold, exponentialHold, hz]
  have hLater (m : ℕ) (hm : n + 1 ≤ m) : clockArrival hold m = ⊤ := by
    induction m, hm using Nat.le_induction with
    | base => exact hfirst
    | succ m _ ih => rw [clockArrival, ih, WithTop.top_add]
  exact hLater j (hn.trans_le hj)

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
theorem ae_finiteJumpHoldPath_eq_card {B S : Type*} [PartialOrder B] [TopologicalSpace S]
    (rank : A → B) (hQ : ∀ a b, a ≠ b → R.Q a b ≠ 0 → rank a < rank b)
    (x : A) {T : ℝ} (hT : 0 < T) (label : A → S) :
    ∀ᵐ p ∂R.jumpHoldLaw x, ∀ k, Fintype.card A ≤ k →
      R.finiteJumpHoldPath (k := k) hT label p =
        R.finiteJumpHoldPath (k := Fintype.card A) hT label p := by
  have he : ∀ᵐ p ∂R.jumpHoldLaw x, ∀ i, 0 < p.2 i := by
    unfold jumpHoldLaw
    exact quasiMeasurePreserving_snd.ae ae_clockLaw_pos
  filter_upwards [he, R.ae_jumpHoldLaw_arrival_top_of_card rank hQ x] with p he ht k hk
  exact R.finiteJumpHoldPath_eq_of_top_tail hk hT label p he
    (fun j hj => ht (j + 1) (Nat.le_succ_of_le hj))

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
theorem map_finiteJumpHoldPath_eq_card {B S : Type*} [PartialOrder B] [TopologicalSpace S]
    (rank : A → B) (hQ : ∀ a b, a ≠ b → R.Q a b ≠ 0 → rank a < rank b)
    (x : A) {T : ℝ} (hT : 0 < T) (label : A → S) [MeasurableSpace (D T S)]
    {k : ℕ} (hk : Fintype.card A ≤ k) :
    (R.jumpHoldLaw x).map (R.finiteJumpHoldPath (k := k) hT label) =
      (R.jumpHoldLaw x).map (R.finiteJumpHoldPath (k := Fintype.card A) hT label) :=
  Measure.map_congr ((R.ae_finiteJumpHoldPath_eq_card rank hQ x hT label).mono fun _ h => h k hk)

end RateChain

end Rhone.MarkovChain
