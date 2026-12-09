/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.JumpProcesses.TimeChangedReward
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Strict separation between accelerated two-epoch calendar and operational rewards

For a finite continuous-time rate chain absorbed in a closed set `B`, this module
identifies the identity-clock time-changed cost with `costBefore` almost surely,
splits a piecewise-constant two-epoch clock integral over its two epochs, and proves
that an accelerated recent epoch (`a > 1`, `τ > 0`) strictly reduces any positive-start
expected occupation reward relative to the time-homogeneous fundamental-matrix value.

Source: hobolth_siri_jegousse_bladt2018, sec. 3, eq. (8), pp. 15–16;
spence_kamm_song2016, Thm. 2.1, p. 3. -/

@[expose] public section

namespace Rhone.MarkovChain.RateChain

open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped NNReal ENNReal Matrix Topology

noncomputable def twoEpochMap (a τ t : ℝ) : ℝ≥0 :=
  Real.toNNReal (t + (a - 1) * min t τ)

theorem twoEpochMap_measurable (a τ : ℝ) : Measurable (twoEpochMap a τ) := by
  apply continuous_real_toNNReal.measurable.comp
  exact (continuous_id.add (continuous_const.mul (continuous_id.min continuous_const))).measurable

theorem twoEpochMap_lower {a τ : ℝ} (ha : 0 < a) (hτ : 0 ≤ τ) (t : ℝ) (ht : 0 < t) :
    min 1 a * t ≤ (twoEpochMap a τ t : ℝ) := by
  have h : min 1 a * t ≤ t + (a - 1) * min t τ := by
    by_cases hA : a ≤ 1
    · rw [min_eq_right hA]
      have hM := mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr (min_le_left t τ))
      nlinarith only [hM]
    · rw [min_eq_left (le_of_not_ge hA), one_mul]
      have hM := mul_nonneg (sub_nonneg.mpr (le_of_not_ge hA)) (le_min ht.le hτ)
      linarith
  have hp : 0 ≤ t + (a - 1) * min t τ :=
    (mul_nonneg (le_min zero_le_one ha.le) ht.le).trans h
  unfold twoEpochMap
  rwa [Real.toNNReal_of_nonneg hp]

theorem lintegral_twoEpoch_split {f : ℝ → ℝ≥0∞} (hf : Measurable f)
    {a τ : ℝ} (ha : 0 < a) (hτ : 0 ≤ τ) :
    (∫⁻ t in Ioi (0 : ℝ), f (twoEpochMap a τ t : ℝ)) =
      ENNReal.ofReal a⁻¹ * (∫⁻ u in Ioc (0 : ℝ) (a * τ), f u) +
        ∫⁻ u in Ioi (a * τ), f u := by
  have hUnion : Set.Ioc (0 : ℝ) τ ∪ Set.Ioi τ = Set.Ioi 0 := Set.Ioc_union_Ioi_eq_Ioi hτ
  rw [← hUnion, lintegral_union measurableSet_Ioi Set.Ioc_disjoint_Ioi_same]
  have hEarly :
      (∫⁻ t in Ioc (0 : ℝ) τ, f (twoEpochMap a τ t : ℝ)) =
        ENNReal.ofReal a⁻¹ * ∫⁻ u in Ioc (0 : ℝ) (a * τ), f u := by
    have hEq : ∀ t ∈ Ioc (0 : ℝ) τ, f (twoEpochMap a τ t : ℝ) = f (a * t) := by
      intro t ht
      have hval : t + (a - 1) * min t τ = a * t := by
        rw [min_eq_left ht.2]
        ring
      have hnn : 0 ≤ a * t := mul_nonneg ha.le ht.1.le
      simp [twoEpochMap, hval, Real.coe_toNNReal _ hnn]
    rw [setLIntegral_congr_fun measurableSet_Ioc hEq, ← lintegral_indicator measurableSet_Ioc]
    let g : ℝ → ℝ≥0∞ := (Ioc (0 : ℝ) (a * τ)).indicator f
    have hg : Measurable g := hf.indicator measurableSet_Ioc
    have hind : (Ioc (0 : ℝ) τ).indicator (fun t => f (a * t)) = fun t => g (a * t) := by
      funext t
      have hmem : t ∈ Ioc (0 : ℝ) τ ↔ a * t ∈ Ioc (0 : ℝ) (a * τ) := by
        constructor
        · intro ht
          exact ⟨mul_pos ha ht.1, mul_le_mul_of_nonneg_left ht.2 ha.le⟩
        · intro ht
          exact ⟨(mul_pos_iff_of_pos_left ha).mp ht.1,
            le_of_mul_le_mul_left ht.2 ha⟩
      by_cases ht : t ∈ Ioc (0 : ℝ) τ
      · dsimp only [g]
        rw [Set.indicator_of_mem ht, Set.indicator_of_mem (hmem.mp ht)]
      · dsimp only [g]
        rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem (mt hmem.mpr ht)]
    rw [hind, ← lintegral_map hg (measurable_const_mul a), Real.map_volume_mul_left ha.ne',
      lintegral_smul_measure, abs_of_pos (inv_pos.mpr ha), lintegral_indicator measurableSet_Ioc,
      smul_eq_mul]
  have hLate :
      (∫⁻ t in Ioi τ, f (twoEpochMap a τ t : ℝ)) = ∫⁻ u in Ioi (a * τ), f u := by
    have hEq : ∀ t ∈ Ioi τ, f (twoEpochMap a τ t : ℝ) = f (t + (a - 1) * τ) := by
      intro t ht
      have hmin : min t τ = τ := min_eq_right (Set.mem_Ioi.mp ht).le
      have hnn : 0 ≤ t + (a - 1) * τ := by
        have h1 : a * τ < t + (a - 1) * τ := by linarith [Set.mem_Ioi.mp ht]
        exact (mul_nonneg ha.le hτ).trans h1.le
      simp [twoEpochMap, hmin, Real.coe_toNNReal _ hnn]
    rw [setLIntegral_congr_fun measurableSet_Ioi hEq, ← lintegral_indicator measurableSet_Ioi]
    let g : ℝ → ℝ≥0∞ := (Ioi (a * τ)).indicator f
    have hind : (Ioi τ).indicator (fun t => f (t + (a - 1) * τ)) =
        fun t => g (t + (a - 1) * τ) := by
      funext t
      have hmem : t ∈ Ioi τ ↔ t + (a - 1) * τ ∈ Ioi (a * τ) := by
        simp only [Set.mem_Ioi]
        constructor <;> intro h <;> linarith
      by_cases ht : t ∈ Ioi τ
      · dsimp only [g]
        rw [Set.indicator_of_mem ht, Set.indicator_of_mem (hmem.mp ht)]
      · dsimp only [g]
        rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem (mt hmem.mpr ht)]
    rw [hind, lintegral_add_right_eq_self g ((a - 1) * τ), lintegral_indicator measurableSet_Ioi]
  rw [hEarly, hLate]

variable {S : Type} [Fintype S] [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S]

theorem timeChangedCost_toNNReal_ae_eq_costBefore (R : RateChain S) {B : Finset S}
    (hB : R.jumpChain.IsClosedSet B) (hReach : R.jumpChain.Reaches B)
    (hRate : ∀ y, y ∉ B → R.rate y ≠ 0) (x : S) {c : S → ℝ} (hc : ∀ y, 0 ≤ c y) :
    ∀ᵐ p ∂R.jumpHoldLaw x,
      R.timeChangedCost Real.toNNReal
        (fun y => if y ∈ B then 0 else ENNReal.ofReal (c y)) p =
        R.costBefore B c p := by
  classical
  have hpos : ∀ᵐ p ∂R.jumpHoldLaw x, ∀ i, 0 < p.2 i := by
    unfold jumpHoldLaw
    exact Measure.quasiMeasurePreserving_snd.ae ae_clockLaw_pos
  have hHit : ∀ᵐ p ∂R.jumpHoldLaw x, ∃ k, p.1 k ∈ B := by
    unfold jumpHoldLaw
    exact Measure.quasiMeasurePreserving_fst.ae (hB.ae_exists_mem hReach x)
  have hStay : ∀ᵐ p ∂R.jumpHoldLaw x, ∀ k, p.1 k ∈ B → p.1 (k + 1) ∈ B := by
    unfold jumpHoldLaw
    exact Measure.quasiMeasurePreserving_fst.ae (hB.ae_stays_mem x)
  filter_upwards [hpos, hHit, hStay, R.ae_jumpHoldLaw_tendsto_holdArrival x]
    with p hP hH hS hPast
  obtain ⟨k, _, hk, hEarly⟩ := hitTime_eq_natCast hH
  have hAfter (j : ℕ) (hj : k ≤ j) : p.1 j ∈ B := by
    induction j, hj using Nat.le_induction with
    | base => exact hk
    | succ l _ h => exact hS l h
  have hF (j : ℕ) (hj : j ≤ k) : R.holdArrival p j = (R.jumpTime p j : WithTop ℝ) := by
    induction j with
    | zero => simp [holdArrival, clockArrival, jumpTime]
    | succ j ih =>
        have hne := hRate (p.1 j) (hEarly j (Nat.lt_of_succ_le hj))
        change R.holdArrival p j + exponentialHold (R.rate (p.1 j)) (p.2 j) =
          (R.jumpTime p (j + 1) : WithTop ℝ)
        rw [ih (Nat.le_of_succ_le hj), exponentialHold, ite_eq_right hne]
        unfold jumpTime holdTime
        rw [sum_range_succ, WithTop.coe_add]
  have hNonneg (j : ℕ) : 0 ≤ R.holdTime p j := div_nonneg (hP j).le (R.rate_nonneg _)
  have hJumpMono : Monotone (R.jumpTime p) := fun a b hab =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) fun j _ _ => hNonneg j
  have hJumpNonneg (j : ℕ) : 0 ≤ R.jumpTime p j := Finset.sum_nonneg fun j _ => hNonneg j
  have hJumpStep (j : ℕ) : R.jumpTime p (j + 1) = R.jumpTime p j + R.holdTime p j :=
    Finset.sum_range_succ _ j
  let r : S → ℝ≥0∞ := fun y => if y ∈ B then 0 else ENNReal.ofReal (c y)
  let g : ℝ → ℝ≥0∞ := fun t =>
    ∑ j ∈ Finset.range k,
      (Ico (R.jumpTime p j) (R.jumpTime p (j + 1))).indicator
        (fun _ => ENNReal.ofReal (c (p.1 j))) t
  have hPoint : ∀ t ∈ Ioi (0 : ℝ), r (R.observedState (Real.toNNReal t : ℝ) p) = g t := by
    intro t ht
    have ht0 : 0 < t := Set.mem_Ioi.mp ht
    rw [Real.coe_toNNReal t ht0.le]
    by_cases htk : R.jumpTime p k ≤ t
    · have hpast : ∃ j : ℕ, (t : WithTop ℝ) < R.holdArrival p (j + 1) := by
        obtain ⟨j, hj⟩ := eventually_atTop.1 ((WithTop.tendsto_nhds_top_iff _).1 hPast t)
        exact ⟨j, hj (j + 1) (Nat.le_succ j)⟩
      have hi : k ≤ R.horizonJumpCap t p := by
        by_contra! hh
        have hUpper := R.horizonJumpCap_past t p hpast
        have hLower := (R.monotone_holdArrival p hP (Nat.succ_le_of_lt hh)).trans
          (hF k le_rfl ▸ WithTop.coe_le_coe.2 htk)
        exact (not_lt_of_ge hLower) hUpper
      have hLHS : r (R.observedState t p) = 0 := by
        change r (p.1 (R.horizonJumpCap t p)) = 0
        simp [r, hAfter _ hi]
      have hRHS : g t = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hj1 : j + 1 ≤ k := Nat.succ_le_of_lt (Finset.mem_range.mp hj)
        have hnot : t ∉ Ico (R.jumpTime p j) (R.jumpTime p (j + 1)) := fun h =>
          not_lt_of_ge ((hJumpMono hj1).trans htk) h.2
        exact Set.indicator_of_notMem hnot _
      rw [hLHS, hRHS]
    · have htlt : t < R.jumpTime p k := lt_of_not_ge htk
      have hkpos : 0 < k := by
        by_contra hk0
        have hk' : k = 0 := by omega
        subst hk'
        simp [jumpTime] at htlt
        linarith
      have hEx : ∃ m : ℕ, t < R.jumpTime p (m + 1) :=
        ⟨k - 1, by rw [Nat.sub_add_cancel hkpos]; exact htlt⟩
      let m : ℕ := Nat.find hEx
      have hm_spec : t < R.jumpTime p (m + 1) := Nat.find_spec hEx
      have hm_le : m ≤ k - 1 :=
        Nat.find_min' hEx (by rw [Nat.sub_add_cancel hkpos]; exact htlt)
      have hm_lt : m < k := by omega
      have hm_low : R.jumpTime p m ≤ t := by
        cases hm : m with
        | zero =>
            simpa [jumpTime] using ht0.le
        | succ m' =>
            have hmin := Nat.find_min hEx (show m' < Nat.find hEx by omega)
            exact le_of_not_gt hmin
      have hL : R.holdArrival p m ≤ (t : WithTop ℝ) := by
        rw [hF m hm_lt.le]
        exact WithTop.coe_le_coe.2 hm_low
      have hU : (t : WithTop ℝ) < R.holdArrival p (m + 1) := by
        rw [hF (m + 1) hm_lt]
        exact WithTop.coe_lt_coe.2 hm_spec
      have hIdx : R.arrivalIndex (t, p) = m := R.arrivalIndex_eq_of_interval t p hP m hL hU
      have hLHS : r (R.observedState t p) = ENNReal.ofReal (c (p.1 m)) := by
        unfold observedState
        rw [hIdx]
        simp [r, hEarly m hm_lt]
      have hRHS : g t = ENNReal.ofReal (c (p.1 m)) := by
        dsimp only [g]
        rw [Finset.sum_eq_single m]
        · exact Set.indicator_of_mem (Set.mem_Ico.mpr ⟨hm_low, hm_spec⟩) _
        · intro j _ hjm
          have hnot : t ∉ Ico (R.jumpTime p j) (R.jumpTime p (j + 1)) := by
            intro hmem
            rcases lt_or_gt_of_ne hjm with hlt | hgt
            · exact not_lt_of_ge ((hJumpMono (Nat.succ_le_of_lt hlt)).trans hm_low) hmem.2
            · exact not_lt_of_ge hmem.1 (hm_spec.trans_le (hJumpMono (Nat.succ_le_of_lt hgt)))
          exact Set.indicator_of_notMem hnot _
        · intro hm_not
          exact (hm_not (Finset.mem_range.mpr hm_lt)).elim
      rw [hLHS, hRHS]
  have hLHS_int :
      R.timeChangedCost Real.toNNReal r p =
        ∑ j ∈ Finset.range k, ENNReal.ofReal (c (p.1 j) * R.holdTime p j) := by
    unfold timeChangedCost
    rw [setLIntegral_congr_fun measurableSet_Ioi hPoint]
    dsimp only [g]
    rw [lintegral_finsetSum (Finset.range k) fun j _ =>
      measurable_const.indicator measurableSet_Ico]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [lintegral_indicator measurableSet_Ico, setLIntegral_const,
      Measure.restrict_apply measurableSet_Ico]
    have hvol : volume (Ico (R.jumpTime p j) (R.jumpTime p (j + 1)) ∩ Ioi 0) =
        ENNReal.ofReal (R.holdTime p j) := by
      have hsub1 : Ioo (R.jumpTime p j) (R.jumpTime p (j + 1)) ⊆
          Ico (R.jumpTime p j) (R.jumpTime p (j + 1)) ∩ Ioi 0 := fun u hu =>
        ⟨⟨hu.1.le, hu.2⟩, (hJumpNonneg j).trans_lt hu.1⟩
      have hsub2 : Ico (R.jumpTime p j) (R.jumpTime p (j + 1)) ∩ Ioi 0 ⊆
          Ico (R.jumpTime p j) (R.jumpTime p (j + 1)) := Set.inter_subset_left
      have hle1 : ENNReal.ofReal (R.jumpTime p (j + 1) - R.jumpTime p j) ≤
          volume (Ico (R.jumpTime p j) (R.jumpTime p (j + 1)) ∩ Ioi 0) := by
        rw [← Real.volume_Ioo]
        exact measure_mono hsub1
      have hle2 : volume (Ico (R.jumpTime p j) (R.jumpTime p (j + 1)) ∩ Ioi 0) ≤
          ENNReal.ofReal (R.jumpTime p (j + 1) - R.jumpTime p j) := by
        rw [← Real.volume_Ico]
        exact measure_mono hsub2
      calc
        volume (Ico (R.jumpTime p j) (R.jumpTime p (j + 1)) ∩ Ioi 0) =
            ENNReal.ofReal (R.jumpTime p (j + 1) - R.jumpTime p j) := le_antisymm hle2 hle1
        _ = ENNReal.ofReal (R.holdTime p j) := by rw [hJumpStep j, add_sub_cancel_left]
    rw [hvol, ← ENNReal.ofReal_mul (hc (p.1 j))]
  have hRHS_cost :
      R.costBefore B c p =
        ∑ j ∈ Finset.range k, ENNReal.ofReal (c (p.1 j) * R.holdTime p j) := by
    unfold costBefore
    rw [tsum_eq_sum (s := Finset.range k)]
    · exact Finset.sum_congr rfl fun j hj => by simp [hEarly j (Finset.mem_range.mp hj)]
    · intro j hj
      have hjk : k ≤ j := Nat.le_of_not_lt (mt Finset.mem_range.mpr hj)
      simp [hAfter j hjk]
  exact hLHS_int.trans hRHS_cost.symm

theorem lintegral_timeChangedCost_toNNReal_eq_inverse (R : RateChain S) {B : Finset S}
    (hB : R.jumpChain.IsClosedSet B) (hReach : R.jumpChain.Reaches B)
    (hRate : ∀ y, y ∉ B → R.rate y ≠ 0) {c : S → ℝ} (hc : ∀ y, 0 ≤ c y)
    (x : FinChain.Transient B) :
    (∫⁻ p, R.timeChangedCost Real.toNNReal
        (fun y => if y ∈ B then 0 else ENNReal.ofReal (c y)) p ∂R.jumpHoldLaw x.val) =
      ENNReal.ofReal (((-R.transientGenerator B)⁻¹ *ᵥ
        fun y : FinChain.Transient B => c y.val) x) := by
  rw [lintegral_congr_ae (R.timeChangedCost_toNNReal_ae_eq_costBefore hB hReach hRate x.val hc),
    R.lintegral_costBefore_of_closed hB hReach hc x.val,
    ← congrFun (R.expectedCost_eq_inverse_transientGenerator_of_closed hB hReach hRate c) x]

/-- Source: hobolth_siri_jegousse_bladt2018, sec. 3, eq. (8), pp. 15–16;
spence_kamm_song2016, Thm. 2.1, p. 3. -/
theorem lintegral_timeChangedCost_twoEpoch_lt_inverse (R : RateChain S) {B : Finset S}
    (hB : R.jumpChain.IsClosedSet B) (hReach : R.jumpChain.Reaches B)
    (hRate : ∀ y, y ∉ B → R.rate y ≠ 0) {c : S → ℝ} (hc : ∀ y, 0 ≤ c y)
    {a τ : ℝ} (ha : 1 < a) (hτ : 0 < τ)
    (x : FinChain.Transient B) (hcx : 0 < c x.val) :
    (∫⁻ p, R.timeChangedCost (twoEpochMap a τ)
        (fun y => if y ∈ B then 0 else ENNReal.ofReal (c y)) p ∂R.jumpHoldLaw x.val) <
      ENNReal.ofReal (((-R.transientGenerator B)⁻¹ *ᵥ
        fun y : FinChain.Transient B => c y.val) x) := by
  let : TopologicalSpace S := ⊥
  let : DiscreteTopology S := ⟨rfl⟩
  have ha0 : 0 < a := zero_lt_one.trans ha
  let r : S → ℝ≥0∞ := fun y => if y ∈ B then 0 else ENNReal.ofReal (c y)
  let F : ℝ → ℝ≥0∞ := fun u =>
    ∑ y : FinChain.Transient B,
      ENNReal.ofReal (c y.val) *
        ENNReal.ofReal (NormedSpace.exp (u • R.transientGenerator B) x y)
  have hF_meas : Measurable F := by
    apply Finset.measurable_sum
    intro y _
    refine measurable_const.mul (ENNReal.measurable_ofReal.comp ?_)
    have hEq : (fun u : ℝ => NormedSpace.exp (u • R.transientGenerator B) x y) =
        fun u : ℝ => R.semigroup u x.val y.val :=
      funext fun u => (R.semigroup_active_entries hB u x y).symm
    rw [hEq]
    exact (continuous_iff_continuousAt.mpr fun t =>
      (R.hasDerivAt_semigroup t x.val y.val).continuousAt).measurable
  have hr_active (y : FinChain.Transient B) : r y.val = ENNReal.ofReal (c y.val) := by
    simp [r, y.property]
  have hr_zero : ∀ y ∈ B, r y = 0 := fun y hy => by simp [r, hy]
  have hCal :
      (∫⁻ p, R.timeChangedCost (twoEpochMap a τ) r p ∂R.jumpHoldLaw x.val) =
        ENNReal.ofReal a⁻¹ * (∫⁻ u in Ioc (0 : ℝ) (a * τ), F u) +
          ∫⁻ u in Ioi (a * τ), F u := by
    rw [R.lintegral_timeChangedCost_active hB x (twoEpochMap a τ) (twoEpochMap_measurable a τ)
      r hr_zero]
    have hIntegrand :
        (∫⁻ t in Ioi (0 : ℝ), ∑ y : FinChain.Transient B,
            r y.val * ENNReal.ofReal (NormedSpace.exp
              ((twoEpochMap a τ t : ℝ) • R.transientGenerator B) x y)) =
          ∫⁻ t in Ioi (0 : ℝ), F (twoEpochMap a τ t : ℝ) := by
      refine lintegral_congr fun t => Finset.sum_congr rfl fun y _ => ?_
      rw [hr_active y]
    rw [hIntegrand]
    exact lintegral_twoEpoch_split hF_meas ha0 hτ.le
  have hOp :
      ENNReal.ofReal (((-R.transientGenerator B)⁻¹ *ᵥ
          fun y : FinChain.Transient B => c y.val) x) =
        (∫⁻ u in Ioc (0 : ℝ) (a * τ), F u) + ∫⁻ u in Ioi (a * τ), F u := by
    rw [← R.lintegral_timeChangedCost_toNNReal_eq_inverse hB hReach hRate hc x,
      R.lintegral_timeChangedCost_active hB x Real.toNNReal continuous_real_toNNReal.measurable
        r hr_zero]
    have hId :
        (∫⁻ t in Ioi (0 : ℝ), ∑ y : FinChain.Transient B,
            r y.val * ENNReal.ofReal (NormedSpace.exp
              ((Real.toNNReal t : ℝ) • R.transientGenerator B) x y)) =
          ∫⁻ u in Ioi (0 : ℝ), F u := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      rw [Real.coe_toNNReal t (Set.mem_Ioi.mp ht).le]
      exact Finset.sum_congr rfl fun y _ => by rw [hr_active y]
    rw [hId, ← Set.Ioc_union_Ioi_eq_Ioi (mul_nonneg ha0.le hτ.le),
      lintegral_union measurableSet_Ioi Set.Ioc_disjoint_Ioi_same]
  let I₁ : ℝ≥0∞ := ∫⁻ u in Ioc (0 : ℝ) (a * τ), F u
  let I₂ : ℝ≥0∞ := ∫⁻ u in Ioi (a * τ), F u
  have hSum_ne_top : I₁ + I₂ ≠ ⊤ := by
    rw [← hOp]
    exact ENNReal.ofReal_ne_top
  have hI1_ne_top : I₁ ≠ ⊤ := (ENNReal.add_ne_top.mp hSum_ne_top).1
  have hI2_ne_top : I₂ ≠ ⊤ := (ENNReal.add_ne_top.mp hSum_ne_top).2
  have hcont : Continuous (fun u : ℝ => R.semigroup u x.val x.val) :=
    continuous_iff_continuousAt.mpr fun t => (R.hasDerivAt_semigroup t x.val x.val).continuousAt
  have hzero : R.semigroup 0 x.val x.val = 1 := by
    rw [R.semigroup_zero, Matrix.one_apply_eq]
  obtain ⟨δ₀, hδ₀, hball⟩ :=
    Metric.continuousAt_iff.mp (hcont.continuousAt (x := 0)) (1 / 2) (by norm_num)
  let δ : ℝ := min δ₀ (a * τ)
  have hδ_pos : 0 < δ := lt_min hδ₀ (mul_pos ha0 hτ)
  have hF_lower : ∀ u ∈ Ioo (0 : ℝ) δ,
      ENNReal.ofReal (c x.val) * ENNReal.ofReal (1 / 2) ≤ F u := by
    intro u hu
    have hdist : dist u 0 < δ₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hu.1]
      exact hu.2.trans_le (min_le_left _ _)
    have hval := hball hdist
    rw [Real.dist_eq, hzero, abs_lt] at hval
    have hhalf : (1 / 2 : ℝ) ≤ R.semigroup u x.val x.val := by linarith [hval.1]
    calc
      ENNReal.ofReal (c x.val) * ENNReal.ofReal (1 / 2)
          ≤ ENNReal.ofReal (c x.val) * ENNReal.ofReal (R.semigroup u x.val x.val) := by
            gcongr
      _ = ENNReal.ofReal (c x.val) *
            ENNReal.ofReal (NormedSpace.exp (u • R.transientGenerator B) x x) := by
            rw [R.semigroup_active_entries hB]
      _ ≤ F u := by
            dsimp only [F]
            exact Finset.single_le_sum
              (f := fun y => ENNReal.ofReal (c y.val) *
                ENNReal.ofReal (NormedSpace.exp (u • R.transientGenerator B) x y))
              (fun _ _ => zero_le) (Finset.mem_univ x)
  have hsub : Ioo (0 : ℝ) δ ⊆ Ioc (0 : ℝ) (a * τ) := fun u hu =>
    ⟨hu.1, hu.2.le.trans (min_le_right _ _)⟩
  have hI1_ge : ENNReal.ofReal (c x.val) * ENNReal.ofReal (1 / 2) * ENNReal.ofReal δ ≤ I₁ := by
    calc
      ENNReal.ofReal (c x.val) * ENNReal.ofReal (1 / 2) * ENNReal.ofReal δ
          = ∫⁻ _ in Ioo (0 : ℝ) δ, ENNReal.ofReal (c x.val) * ENNReal.ofReal (1 / 2) := by
            rw [setLIntegral_const, Real.volume_Ioo, sub_zero]
      _ ≤ ∫⁻ u in Ioo (0 : ℝ) δ, F u := by
            apply lintegral_mono_ae
            filter_upwards [ae_restrict_mem measurableSet_Ioo] using hF_lower
      _ ≤ I₁ := lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl
  have hI1_pos : 0 < I₁ := by
    have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
    have hprod : 0 < ENNReal.ofReal (c x.val) * ENNReal.ofReal (1 / 2) * ENNReal.ofReal δ :=
      ENNReal.mul_pos
        (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hcx).ne'
          (ENNReal.ofReal_pos.mpr hhalf).ne').ne'
        (ENNReal.ofReal_pos.mpr hδ_pos).ne'
    exact hprod.trans_le hI1_ge
  have hLHS_ne_top : ENNReal.ofReal a⁻¹ * I₁ + I₂ ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI1_ne_top, hI2_ne_top⟩
  rw [hCal, hOp]
  apply (ENNReal.toReal_lt_toReal hLHS_ne_top hSum_ne_top).mp
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI1_ne_top) hI2_ne_top,
    ENNReal.toReal_add hI1_ne_top hI2_ne_top,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr ha0.le)]
  have hI1_real_pos : 0 < I₁.toReal := ENNReal.toReal_pos hI1_pos.ne' hI1_ne_top
  have hinv_mul : a⁻¹ * a = 1 := inv_mul_cancel₀ ha0.ne'
  have hinv_lt : a⁻¹ < 1 := by nlinarith
  nlinarith

end Rhone.MarkovChain.RateChain
