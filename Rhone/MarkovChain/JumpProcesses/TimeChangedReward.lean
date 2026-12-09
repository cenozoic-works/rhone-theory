/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.JumpProcesses.RateChainGlobalPath
public import Rhone.MarkovChain.PathConvergence.HalfLineRateChain
public import Rhone.MarkovChain.JumpProcesses.ClosedRateReward
public import Rhone.MarkovChain.Duality
public import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop

/-! # Chronological occupation rewards on jump-hold paths -/

@[expose] public section

namespace Rhone.MarkovChain.RateChain

open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped NNReal ENNReal Topology

variable {S : Type} [Fintype S] [DecidableEq S] [MeasurableSpace S]
  [DiscreteMeasurableSpace S]

noncomputable def arrivalIndex (R : RateChain S) (z : ℝ × HoldInput S) : ℕ :=
  R.horizonJumpCap z.1 z.2

noncomputable def observedState (R : RateChain S) (t : ℝ) (p : HoldInput S) : S :=
  p.1 (R.arrivalIndex (t,p))

omit [DecidableEq S] in
theorem measurable_arrivalIndex (R : RateChain S) : Measurable R.arrivalIndex := by
  classical
  unfold arrivalIndex horizonJumpCap
  apply measurable_find (fun z : ℝ × HoldInput S => R.exists_horizonCap_guard z.1 z.2)
  intro k
  have hj (j : ℕ) : MeasurableSet {z : ℝ × HoldInput S | (z.1 : WithTop ℝ) < R.holdArrival z.2 (j + 1)} :=
    measurableSet_lt (WithTop.measurable_coe.comp measurable_fst)
      ((R.measurable_holdArrival (j + 1)).comp measurable_snd)
  have he : MeasurableSet {z : ℝ × HoldInput S | ∃ j : ℕ,
      (z.1 : WithTop ℝ) < R.holdArrival z.2 (j + 1)} := by
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion hj
  by_cases hk : k = 0
  · subst k
    have hneg : MeasurableSet {z : ℝ × HoldInput S | ¬ ∃ j : ℕ,
        (z.1 : WithTop ℝ) < R.holdArrival z.2 (j + 1)} := he.compl
    simpa only [true_and, Set.ofPred_or] using (hj 0).union hneg
  · simpa only [hk, false_and, or_false] using hj k

omit [DecidableEq S] in
theorem measurable_observedState (R : RateChain S) :
    Measurable (fun z : ℝ × HoldInput S => R.observedState z.1 z.2) := by
  have h : Measurable (fun z : ℕ × HoldInput S => z.2.1 z.1) :=
    measurable_from_prod_countable_right fun i => (measurable_pi_apply i).comp measurable_fst
  exact h.comp (R.measurable_arrivalIndex.prodMk measurable_snd)

omit [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S] in
theorem arrivalIndex_eq_of_interval (R : RateChain S) (t : ℝ) (p : HoldInput S)
    (hp : ∀ i, 0 < p.2 i) (j : ℕ) (hL : R.holdArrival p j ≤ (t : WithTop ℝ))
    (hU : (t : WithTop ℝ) < R.holdArrival p (j + 1)) :
    R.arrivalIndex (t,p) = j := by
  classical
  have hle : R.horizonJumpCap t p ≤ j := by
    unfold horizonJumpCap
    exact Nat.find_min' (R.exists_horizonCap_guard t p) (Or.inl hU)
  have hge : j ≤ R.horizonJumpCap t p := by
    by_contra! hlt
    have hUpper := R.horizonJumpCap_past t p ⟨j,hU⟩
    have hLower := (R.monotone_holdArrival p hp (Nat.succ_le_of_lt hlt)).trans hL
    exact (not_lt_of_ge hLower) hUpper
  exact le_antisymm hle hge

variable [TopologicalSpace S] [DiscreteTopology S]

omit [DiscreteTopology S] in
theorem ae_observedState_eq_global (R : RateChain S) (x : S) (t : ℝ≥0) :
    (fun p => R.observedState (t : ℝ) p) =ᵐ[R.jumpHoldLaw x] R.globalPath t := by
  let T : ℝ := (t : ℝ) + 1
  have hT : 0 < T := by dsimp [T]; positivity
  let t' := timeIn T t (by dsimp [T]; linarith)
  have hpos : ∀ᵐ p ∂R.jumpHoldLaw x, ∀ i, 0 < p.2 i := by
    unfold jumpHoldLaw
    exact Measure.quasiMeasurePreserving_snd.ae ae_clockLaw_pos
  filter_upwards [R.ae_uncappedJumpHoldPath_observation x hT id, hpos] with p hobs hp
  obtain ⟨a, ha, hpath⟩ := hobs t'
  have he := hpath a ha
  obtain ⟨j, hL, hU, hLabel⟩ := ha
  have hj := R.arrivalIndex_eq_of_interval (t : ℝ) p hp j hL hU
  rw [observedState, hj, hLabel]
  exact he.symm

theorem observed_time_mass (R : RateChain S) (x y : S) (t : ℝ≥0) :
    ((R.jumpHoldLaw x).map (R.observedState (t : ℝ))) {y} =
      ENNReal.ofReal (R.semigroup (t : ℝ) x y) := by
  let μ := R.jumpHoldLaw x
  let e := fun f : Fin 1 → S => f 0
  let X := fun p : HoldInput S => fun _ : Fin 1 => R.globalPath t p
  have he : Measurable e := measurable_pi_apply 0
  have hX : Measurable X := measurable_pi_iff.2 fun _ => R.measurable_globalPath t
  have hF : μ.map X = R.fdd x (fun _ : Fin 1 => (t : ℝ)) :=
    (R.hasFDD_globalPath x).map_fdd 1 (fun _ => t) monotone_const
  have hSet : e ⁻¹' {y} = {fun _ : Fin 1 => y} := by
    ext f
    change f 0 = y ↔ f = (fun _ => y)
    refine ⟨fun h => funext fun i => ?_, fun h => congrFun h 0⟩
    have hi : i = 0 := Subsingleton.elim _ _
    simpa [hi] using h
  rw [Measure.map_congr (R.ae_observedState_eq_global x t)]
  change μ.map (e ∘ X) {y} = _
  rw [← Measure.map_map he hX, hF, Measure.map_apply he (measurableSet_singleton _),
    hSet, fdd_apply_singleton]
  congr 1
  rw [fddMass_succ]
  simp [fddMass]

theorem lintegral_observed_reward (R : RateChain S) (x : S) (t : ℝ≥0) (r : S → ℝ≥0∞) :
    (∫⁻ p, r (R.observedState (t : ℝ) p) ∂R.jumpHoldLaw x) =
      ∑ y, r y * ENNReal.ofReal (R.semigroup (t : ℝ) x y) := by
  have hr : Measurable r := Measurable.of_discrete
  have ht : Measurable (R.observedState (t : ℝ)) :=
    R.measurable_observedState.comp (measurable_const.prodMk measurable_id)
  rw [← lintegral_map hr ht, lintegral_fintype]
  simp_rw [observed_time_mass]

noncomputable def timeChangedCost (R : RateChain S) (clock : ℝ → ℝ≥0) (r : S → ℝ≥0∞)
    (p : HoldInput S) : ℝ≥0∞ :=
  ∫⁻ t in Ioi 0, r (R.observedState (clock t : ℝ) p)

theorem lintegral_timeChangedCost (R : RateChain S) (x : S) (clock : ℝ → ℝ≥0)
    (hc : Measurable clock) (r : S → ℝ≥0∞) :
    (∫⁻ p, R.timeChangedCost clock r p ∂R.jumpHoldLaw x) =
      ∫⁻ t in Ioi 0, ∑ y, r y * ENNReal.ofReal (R.semigroup (clock t : ℝ) x y) := by
  have hm : Measurable (fun z : HoldInput S × ℝ => r (R.observedState (clock z.2 : ℝ) z.1)) :=
    (Measurable.of_discrete : Measurable r).comp (R.measurable_observedState.comp
      ((NNReal.continuous_coe.measurable.comp (hc.comp measurable_snd)).prodMk measurable_fst))
  unfold timeChangedCost
  rw [lintegral_lintegral_swap hm.aemeasurable]
  simp_rw [lintegral_observed_reward]

noncomputable def activeColumns (B : Finset S) : Matrix S (FinChain.Transient B) ℝ :=
  fun x y => if x = y.val then 1 else 0

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] [TopologicalSpace S] [DiscreteTopology S] in
theorem generator_zero_outside_closed (R : RateChain S) {B : Finset S}
    (hB : R.jumpChain.IsClosedSet B) {x y : S} (hx : x ∈ B) (hy : y ∉ B) :
    R.Q x y = 0 := by
  have hxy : x ≠ y := fun h => hy (h ▸ hx)
  by_cases hrate : R.rate x = 0
  · have h_le : R.Q x y ≤ R.rate x := by
      rw [R.rate_eq_sum]
      exact single_le_sum (fun z hz => R.off_diag_nonneg _ _ (ne_of_mem_erase hz).symm)
        (mem_erase.2 ⟨hxy.symm, mem_univ _⟩)
    exact le_antisymm (h_le.trans_eq hrate) (R.off_diag_nonneg x y hxy)
  · have h := hB x hx y hy
    rw [R.jumpChain_P_of_ne hrate hxy] at h
    exact (div_eq_zero_iff.mp h).resolve_right hrate

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] [TopologicalSpace S] [DiscreteTopology S] in
private theorem mul_activeColumns (B : Finset S) (M : Matrix S S ℝ) (x : S)
    (y : FinChain.Transient B) : (M * activeColumns B) x y = M x y.val := by
  simp [Matrix.mul_apply, activeColumns, mul_ite]

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] [TopologicalSpace S] [DiscreteTopology S] in
private theorem activeColumns_mul (B : Finset S)
    (M : Matrix (FinChain.Transient B) (FinChain.Transient B) ℝ)
    (x y : FinChain.Transient B) : (activeColumns B * M) x.val y = M x y := by
  simp [Matrix.mul_apply, activeColumns, ite_mul, Subtype.val_inj]

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] [TopologicalSpace S] [DiscreteTopology S] in
theorem generator_active_columns (R : RateChain S) {B : Finset S}
    (hB : R.jumpChain.IsClosedSet B) :
    R.Q * activeColumns B = activeColumns B * R.transientGenerator B := by
  ext x y
  rw [mul_activeColumns]
  by_cases hx : x ∈ B
  · rw [R.generator_zero_outside_closed hB hx y.property]
    symm
    rw [Matrix.mul_apply]
    apply sum_eq_zero
    intro z _
    have hz : x ≠ z.val := fun h => z.property (h ▸ hx)
    simp [activeColumns, hz]
  · exact (activeColumns_mul B (R.transientGenerator B) ⟨x,hx⟩ y).symm

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] [TopologicalSpace S] [DiscreteTopology S] in
theorem semigroup_active_entries (R : RateChain S) {B : Finset S}
    (hB : R.jumpChain.IsClosedSet B) (t : ℝ) (x y : FinChain.Transient B) :
    R.semigroup t x y = NormedSpace.exp (t • R.transientGenerator B) x y := by
  have h : (t • R.Q) * activeColumns B = activeColumns B * (t • R.transientGenerator B) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, R.generator_active_columns hB]
  have he := exp_mul_eq_mul_exp h
  have hij := congrArg (fun (M : Matrix S (FinChain.Transient B) ℝ) => M x.val y) he
  change (R.semigroup t * activeColumns B) x.val y =
    (activeColumns B * NormedSpace.exp (t • R.transientGenerator B)) x.val y at hij
  rwa [mul_activeColumns, activeColumns_mul] at hij

theorem lintegral_timeChangedCost_active (R : RateChain S) {B : Finset S}
    (hB : R.jumpChain.IsClosedSet B) (x : FinChain.Transient B) (clock : ℝ → ℝ≥0)
    (hc : Measurable clock) (r : S → ℝ≥0∞) (hr : ∀ y ∈ B, r y = 0) :
    (∫⁻ p, R.timeChangedCost clock r p ∂R.jumpHoldLaw x) =
      ∫⁻ t in Ioi 0, ∑ y : FinChain.Transient B,
        r y * ENNReal.ofReal (NormedSpace.exp ((clock t : ℝ) • R.transientGenerator B) x y) := by
  rw [R.lintegral_timeChangedCost x clock hc r]
  apply lintegral_congr
  intro t
  rw [← sum_add_sum_compl B]
  have hz : (∑ y ∈ B, r y * ENNReal.ofReal (R.semigroup (clock t : ℝ) x y)) = 0 :=
    sum_eq_zero fun y hy => by simp [hr y hy]
  rw [hz, zero_add]
  rw [← Finset.sum_coe_sort]
  let e : {y : S // y ∈ Bᶜ} ≃ FinChain.Transient B := Equiv.subtypeEquivRight fun _ => mem_compl
  refine Fintype.sum_equiv e _ _ fun y => ?_
  rw [← R.semigroup_active_entries hB]
  rfl

omit [TopologicalSpace S] [DiscreteTopology S] in
theorem timeChangedCost_bound_ae (R : RateChain S) {B : Finset S}
    (hB : R.jumpChain.IsClosedSet B) (hReach : R.jumpChain.Reaches B)
    (hRate : ∀ y, y ∉ B → R.rate y ≠ 0) (x : S) (clock : ℝ → ℝ≥0)
    {δ : ℝ} (hδ : 0 < δ) (hclock : ∀ t > 0, δ * t ≤ (clock t : ℝ))
    (r : S → ℝ≥0∞) (hr : ∀ y ∈ B, r y = 0) (C : ℝ≥0∞) (hC : ∀ y, r y ≤ C) :
    ∀ᵐ p ∂R.jumpHoldLaw x, R.timeChangedCost clock r p ≤
      C * ENNReal.ofReal (δ⁻¹) * R.timeBefore B p := by
  have hpos : ∀ᵐ p ∂R.jumpHoldLaw x, ∀ i, 0 < p.2 i := by
    unfold jumpHoldLaw
    exact Measure.quasiMeasurePreserving_snd.ae ae_clockLaw_pos
  have hHit : ∀ᵐ p ∂R.jumpHoldLaw x, ∃ k, p.1 k ∈ B := by
    unfold jumpHoldLaw
    exact Measure.quasiMeasurePreserving_fst.ae (hB.ae_exists_mem hReach x)
  have hStay : ∀ᵐ p ∂R.jumpHoldLaw x, ∀ k, p.1 k ∈ B → p.1 (k + 1) ∈ B := by
    unfold jumpHoldLaw
    exact Measure.quasiMeasurePreserving_fst.ae (hB.ae_stays_mem x)
  filter_upwards [hpos, hHit, hStay, R.ae_jumpHoldLaw_tendsto_holdArrival x] with p hP hH hS hPast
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
  have hEq := hF k le_rfl
  have hNonneg (j : ℕ) : 0 ≤ R.holdTime p j := div_nonneg (hP j).le (R.rate_nonneg _)
  have hTime : ENNReal.ofReal (R.jumpTime p k) ≤ R.timeBefore B p := by
    unfold jumpTime timeBefore costBefore
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => hNonneg j)]
    let f := fun j : ℕ => if p.1 j ∈ B then (0 : ℝ≥0∞) else ENNReal.ofReal (1 * R.holdTime p j)
    have hsum : (∑ j ∈ range k, ENNReal.ofReal (R.holdTime p j)) = ∑ j ∈ range k, f j :=
      sum_congr rfl fun j hj => by simp [f, hEarly j (mem_range.mp hj)]
    rw [hsum]
    exact ENNReal.sum_le_tsum _
  let T := R.jumpTime p k / δ
  have hPoint (t : ℝ) (ht : t ∈ Set.Ioi 0) :
      r (R.observedState (clock t : ℝ) p) ≤ Set.indicator (Iio T) (fun _ => C) t := by
    by_cases h : t < T
    · simpa [Set.indicator, h] using hC (R.observedState (clock t : ℝ) p)
    · have htK : R.jumpTime p k ≤ (clock t : ℝ) := by
        have hh := (div_le_iff₀ hδ).1 (le_of_not_gt h)
        exact (by simpa [mul_comm] using hh : R.jumpTime p k ≤ δ * t).trans (hclock t ht)
      have hpast : ∃ j : ℕ, ((clock t : ℝ) : WithTop ℝ) < R.holdArrival p (j + 1) := by
        obtain ⟨j,hj⟩ := eventually_atTop.1 ((WithTop.tendsto_nhds_top_iff _).1 hPast (clock t : ℝ))
        exact ⟨j, hj (j+1) (Nat.le_succ j)⟩
      have hi : k ≤ R.horizonJumpCap (clock t : ℝ) p := by
        by_contra! hh
        have hUpper := R.horizonJumpCap_past (clock t : ℝ) p hpast
        have hLower := (R.monotone_holdArrival p hP (Nat.succ_le_of_lt hh)).trans
          (hEq ▸ WithTop.coe_le_coe.2 htK)
        exact (not_lt_of_ge hLower) hUpper
      change r (p.1 (R.horizonJumpCap (clock t : ℝ) p)) ≤ _
      rw [hr _ (hAfter _ hi)]
      positivity
  have hb : (∫⁻ t in Ioi 0, r (R.observedState (clock t : ℝ) p)) ≤
      ∫⁻ t in Ioi 0, Set.indicator (Iio T) (fun _ => C) t := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] using hPoint
  unfold timeChangedCost
  apply hb.trans
  rw [lintegral_indicator measurableSet_Iio, lintegral_const, Measure.restrict_restrict measurableSet_Iio,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Set.inter_comm, Set.Ioi_inter_Iio,
    Real.volume_Ioo, sub_zero]
  have he : T = δ⁻¹ * R.jumpTime p k := by simp [T, div_eq_mul_inv, mul_comm]
  rw [he, ENNReal.ofReal_mul (inv_nonneg.mpr hδ.le), ← mul_assoc]
  gcongr

omit [TopologicalSpace S] [DiscreteTopology S] in
theorem lintegral_timeChangedCost_lt_top (R : RateChain S) {B : Finset S}
    (hB : R.jumpChain.IsClosedSet B) (hReach : R.jumpChain.Reaches B)
    (hRate : ∀ y, y ∉ B → R.rate y ≠ 0) (x : S) (clock : ℝ → ℝ≥0)
    {δ : ℝ} (hδ : 0 < δ) (hclock : ∀ t > 0, δ * t ≤ (clock t : ℝ))
    (r : S → ℝ≥0∞) (hr : ∀ y ∈ B, r y = 0) (C : ℝ≥0∞) (hC : ∀ y, r y ≤ C) (hfin : C ≠ ⊤) :
    (∫⁻ p, R.timeChangedCost clock r p ∂R.jumpHoldLaw x) < ⊤ := by
  have hf : C * ENNReal.ofReal (δ⁻¹) ≠ ⊤ := ENNReal.mul_ne_top hfin ENNReal.ofReal_ne_top
  apply lt_of_le_of_lt (lintegral_mono_ae (R.timeChangedCost_bound_ae hB hReach hRate x clock
    hδ hclock r hr C hC))
  rw [lintegral_const_mul' _ _ hf]
  change C * ENNReal.ofReal δ⁻¹ * (∫⁻ p, R.costBefore B (fun _ => 1) p ∂R.jumpHoldLaw x) < ⊤
  rw [R.lintegral_costBefore_of_closed hB hReach (fun _ => zero_le_one) x]
  exact ENNReal.mul_lt_top hf.lt_top ENNReal.ofReal_lt_top

end Rhone.MarkovChain.RateChain
