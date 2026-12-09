/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Statistics.ARG.KingmanMarkedSfs
public import Rhone.MarkovChain.JumpProcesses.TwoEpochClockComparison

/-!
# Calendar-time marked spectrum and Hobolth refutation for a varying-size two-locus ARG

Constructs calendar-clocked Poisson infinite-sites marking on the finite-sample two-locus
ARG rate chain `ARGSfsFundamental.stoppedChain`, proves the calendar expectation formula
`(θ_l / 2) * ∫_0^∞ ∑_y r_{l,i}(y) exp(Λ(t) S)_{x,y} dt`, and proves that any accelerated
recent epoch (`a > 1`, `τ > 0`) strictly reduces the expected singleton count below the
time-homogeneous Hobolth fundamental-matrix value `(θ_l / 2) * ((-S)⁻¹ *ᵥ r_{l,1})(x)`
(which at locus 0 equals `θ_0`). This refutes the calendar-time form of the infinite-sites
spectrum for the ARG of varying size, with witnesses at `ρ = 1`, `n = 2`, and `n = 3`.

Source: hobolth_siri_jegousse_bladt2018, sec. 3, eq. (8), pp. 15–16;
spence_kamm_song2016, Thm. 2.1, p. 3; hudson1983, pp. 188–189. -/

@[expose] public section

namespace Rhone.Statistics.ARGCalendarSfsRefutation

open Coalescent Coalescent.TwoLocusGenealogy Coalescent.IntervalCounts
  Coalescent.TypedAncestralChain
open MarkovChain MarkovChain.RateChain ARGSfsFundamental Finset MeasureTheory
  ProbabilityTheory Rhone.Probability
open scoped ENNReal NNReal Matrix

noncomputable def clockCladeRate {n : ℕ} (s : MarkerClade n) (L : States n) : ℝ≥0∞ :=
  if L ∈ stopped n then 0 else ENNReal.ofReal (cladeReward s L)

noncomputable def clockBinRate {n : ℕ} (l : Fin 2) (i : ℕ) (L : States n) : ℝ≥0∞ :=
  if L ∈ stopped n then 0 else ENNReal.ofReal (binReward l i L)

theorem cladeRates_sum {n : ℕ} (l : Fin 2) (i : ℕ) (L : States n) :
    (∑ s : MarkerClade n, ENNReal.ofReal (binWeight l i s) * clockCladeRate s L) =
      clockBinRate l i L := by
  by_cases hL : L ∈ stopped n
  · simp [clockCladeRate, hL, clockBinRate]
  · simp only [clockCladeRate, hL, ite_false, clockBinRate]
    simp_rw [← ENNReal.ofReal_mul (binWeight_nonneg l i _)]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ =>
      mul_nonneg (binWeight_nonneg l i s) (cladeReward_nonneg s L))]
    rfl

noncomputable def calendarExposure {n : ℕ} (ρ : ℝ) (hρ : 0 ≤ ρ) (clock : ℝ → ℝ≥0)
    (p : Path n) (s : MarkerClade n) : ℝ≥0∞ :=
  (stoppedChain n ρ hρ).timeChangedCost clock (clockCladeRate s) p

noncomputable def calendarBinExposure {n : ℕ} (ρ : ℝ) (hρ : 0 ≤ ρ) (clock : ℝ → ℝ≥0)
    (p : Path n) (l : Fin 2) (i : ℕ) : ℝ≥0∞ :=
  (stoppedChain n ρ hρ).timeChangedCost clock (clockBinRate l i) p

private theorem measurable_clocked_reward {n : ℕ} (ρ : ℝ) (hρ : 0 ≤ ρ)
    (clock : ℝ → ℝ≥0) (hclock : Measurable clock) (r : States n → ℝ≥0∞) :
    Measurable (fun z : Path n × ℝ =>
      r ((stoppedChain n ρ hρ).observedState (clock z.2 : ℝ) z.1)) :=
  (Measurable.of_discrete : Measurable r).comp
    ((stoppedChain n ρ hρ).measurable_observedState.comp
      ((NNReal.continuous_coe.measurable.comp (hclock.comp measurable_snd)).prodMk
        measurable_fst))

theorem measurable_calendarExposure {n : ℕ} (ρ : ℝ) (hρ : 0 ≤ ρ)
    (clock : ℝ → ℝ≥0) (hclock : Measurable clock) (s : MarkerClade n) :
    Measurable (fun p : Path n => calendarExposure ρ hρ clock p s) :=
  (measurable_clocked_reward ρ hρ clock hclock (clockCladeRate s)).lintegral_prod_right'

theorem measurable_calendarBinExposure {n : ℕ} (ρ : ℝ) (hρ : 0 ≤ ρ)
    (clock : ℝ → ℝ≥0) (hclock : Measurable clock) (l : Fin 2) (i : ℕ) :
    Measurable (fun p : Path n => calendarBinExposure ρ hρ clock p l i) :=
  (measurable_clocked_reward ρ hρ clock hclock (clockBinRate l i)).lintegral_prod_right'

noncomputable def calendarMarkKernel (n : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (clock : ℝ → ℝ≥0) (hclock : Measurable clock) (θ : Fin 2 → ℝ≥0) :
    Kernel (Path n) (MarkerClade n → ℕ) :=
  (finitePoissonCountKernel (ι := MarkerClade n) 1).comap
    (fun p s => (θ s.1 : ℝ) / 2 * (calendarExposure ρ hρ clock p s).toReal)
    (measurable_pi_iff.mpr fun s =>
      (measurable_calendarExposure ρ hρ clock hclock s).ennreal_toReal.const_mul _)

instance (n : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ) (clock : ℝ → ℝ≥0) (hclock : Measurable clock)
    (θ : Fin 2 → ℝ≥0) : IsMarkovKernel (calendarMarkKernel n ρ hρ clock hclock θ) := by
  unfold calendarMarkKernel
  infer_instance

noncomputable def calendarMarkedLaw {n : ℕ} (ρ : ℝ) (hρ : 0 ≤ ρ)
    (clock : ℝ → ℝ≥0) (hclock : Measurable clock) (θ : Fin 2 → ℝ≥0) (x : States n) :
    Measure (Path n × (MarkerClade n → ℕ)) :=
  (stoppedChain n ρ hρ).jumpHoldLaw x ⊗ₘ calendarMarkKernel n ρ hρ clock hclock θ

theorem calendarExposure_finite {n : ℕ} (ρ : ℝ) (hρ : 0 ≤ ρ) (x : States n)
    (clock : ℝ → ℝ≥0) {δ : ℝ} (hδ : 0 < δ) (hLower : ∀ t > 0, δ * t ≤ (clock t : ℝ))
    (s : MarkerClade n) :
    (∫⁻ p, calendarExposure ρ hρ clock p s ∂(stoppedChain n ρ hρ).jumpHoldLaw x) < ⊤ := by
  apply (stoppedChain n ρ hρ).lintegral_timeChangedCost_lt_top
    (stoppedChain_absorbs n ρ hρ).isClosedSet (stoppedChain_reaches n ρ hρ)
    (fun L hL => (stoppedChain_rate_pos ρ hρ hL).ne') x clock hδ hLower
    (clockCladeRate s) (fun L hL => by simp [clockCladeRate, hL]) 1
  · intro L
    unfold clockCladeRate cladeReward
    split_ifs <;> simp
  · simp

theorem calendar_binExposure_sum {n : ℕ} (ρ : ℝ) (hρ : 0 ≤ ρ)
    (clock : ℝ → ℝ≥0) (hclock : Measurable clock) (l : Fin 2) (i : ℕ) (p : Path n) :
    (∑ s : MarkerClade n,
      ENNReal.ofReal (binWeight l i s) * calendarExposure ρ hρ clock p s) =
      calendarBinExposure ρ hρ clock p l i := by
  have hm (s : MarkerClade n) : Measurable (fun t : ℝ =>
      clockCladeRate s ((stoppedChain n ρ hρ).observedState (clock t : ℝ) p)) :=
    (measurable_clocked_reward ρ hρ clock hclock (clockCladeRate s)).comp
      (measurable_const.prodMk measurable_id)
  unfold calendarExposure calendarBinExposure RateChain.timeChangedCost
  simp_rw [← lintegral_const_mul _ (hm _)]
  rw [← lintegral_finsetSum]
  · exact lintegral_congr fun t => cladeRates_sum l i _
  · exact fun s _ => measurable_const.mul (hm s)

theorem calendarBinExposure_finite {n : ℕ} (ρ : ℝ) (hρ : 0 ≤ ρ) (x : States n)
    (clock : ℝ → ℝ≥0) (hclock : Measurable clock) {δ : ℝ} (hδ : 0 < δ)
    (hLower : ∀ t > 0, δ * t ≤ (clock t : ℝ)) (l : Fin 2) (i : ℕ) :
    (∫⁻ p, calendarBinExposure ρ hρ clock p l i ∂(stoppedChain n ρ hρ).jumpHoldLaw x) < ⊤ := by
  simp_rw [← calendar_binExposure_sum ρ hρ clock hclock l i]
  rw [lintegral_finsetSum]
  · simp_rw [lintegral_const_mul _ (measurable_calendarExposure ρ hρ clock hclock _)]
    apply ENNReal.sum_lt_top.2
    intro s _
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (calendarExposure_finite ρ hρ x clock hδ hLower s)
  · intro s _
    exact measurable_const.mul (measurable_calendarExposure ρ hρ clock hclock s)

theorem calendarBinExposure_mean {n : ℕ} (hn : 2 ≤ n) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (clock : ℝ → ℝ≥0) (hclock : Measurable clock) (l : Fin 2) (i : ℕ) :
    let R := stoppedChain n ρ hρ
    let A := stopped n
    let x : FinChain.Transient A := ⟨startState n, startState_transient hn⟩
    (∫⁻ p, calendarBinExposure ρ hρ clock p l i ∂(R.jumpHoldLaw x.val)) =
      ∫⁻ t in Set.Ioi (0 : ℝ), ∑ y : FinChain.Transient A,
        ENNReal.ofReal (binReward l i y.val) *
          ENNReal.ofReal (NormedSpace.exp ((clock t : ℝ) • R.transientGenerator A) x y) := by
  let : TopologicalSpace (States n) := ⊥
  let : DiscreteTopology (States n) := ⟨rfl⟩
  have hr (y : FinChain.Transient (stopped n)) :
      clockBinRate l i y.val = ENNReal.ofReal (binReward l i y.val) := by
    simp [clockBinRate, y.property]
  have h := (stoppedChain n ρ hρ).lintegral_timeChangedCost_active
    (stoppedChain_absorbs n ρ hρ).isClosedSet ⟨startState n, startState_transient hn⟩
    clock hclock (clockBinRate l i) (fun y hy => by simp [clockBinRate, hy])
  simpa only [calendarBinExposure, hr] using h

theorem calendar_marked_mean {n : ℕ} (ρ : ℝ) (hρ : 0 ≤ ρ) (x : States n)
    (clock : ℝ → ℝ≥0) (hclock : Measurable clock) {δ : ℝ} (hδ : 0 < δ)
    (hLower : ∀ t > 0, δ * t ≤ (clock t : ℝ)) (θ : Fin 2 → ℝ≥0) (l : Fin 2) (i : ℕ) :
    (∫ z : Path n × (MarkerClade n → ℕ), binCount l i z.2
      ∂calendarMarkedLaw ρ hρ clock hclock θ x) =
      (θ l : ℝ) / 2 *
        (∫⁻ p, calendarBinExposure ρ hρ clock p l i
          ∂(stoppedChain n ρ hρ).jumpHoldLaw x).toReal := by
  classical
  let R := stoppedChain n ρ hρ
  let μ := R.jumpHoldLaw x
  let K := calendarMarkKernel n ρ hρ clock hclock θ
  let T := fun p : Path n => calendarBinExposure ρ hρ clock p l i
  have hT : Measurable T := measurable_calendarBinExposure ρ hρ clock hclock l i
  have hfinT : (∫⁻ p, T p ∂μ) ≠ ⊤ :=
    (calendarBinExposure_finite ρ hρ x clock hclock hδ hLower l i).ne
  have hiT : Integrable (fun p => (T p).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top hT.aemeasurable hfinT
  have hfin : ∀ᵐ p ∂μ, ∀ s : MarkerClade n, calendarExposure ρ hρ clock p s < ⊤ := by
    rw [ae_all_iff]
    intro s
    exact ae_lt_top (measurable_calendarExposure ρ hρ clock hclock s)
      (calendarExposure_finite ρ hρ x clock hδ hLower s).ne
  let rates (p : Path n) (s : MarkerClade n) :=
    Real.toNNReal ((θ s.1 : ℝ) / 2 * (calendarExposure ρ hρ clock p s).toReal)
  have hk (p : Path n) : K p = Measure.pi (fun s => poissonMeasure (1 * rates p s)) := rfl
  have hmean : (fun p => ∫ counts, binCount l i counts ∂K p) =ᵐ[μ]
      (fun p => ((θ l : ℝ) / 2) * (T p).toReal) := by
    filter_upwards [hfin] with p hp
    rw [hk]
    unfold binCount
    rw [pi_poisson_integral_weighted_count]
    simp only [one_mul]
    have hr (s : MarkerClade n) : (rates p s : ℝ) =
        ((θ s.1 : ℝ) / 2) * (calendarExposure ρ hρ clock p s).toReal :=
      Real.coe_toNNReal _ (by positivity)
    simp_rw [hr]
    have hs (s : MarkerClade n) :
        binWeight l i s * ((θ s.1 : ℝ) / 2 * (calendarExposure ρ hρ clock p s).toReal) =
          ((θ l : ℝ) / 2) * (binWeight l i s * (calendarExposure ρ hρ clock p s).toReal) := by
      by_cases hh : s.1 = l ∧ s.2.val.card = i
      · simp [binWeight, hh]
      · simp [binWeight, hh]
    simp_rw [hs]
    rw [← mul_sum]
    congr 1
    have h := congrArg ENNReal.toReal (calendar_binExposure_sum ρ hρ clock hclock l i p)
    rw [ENNReal.toReal_sum (fun s _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hp s).ne)] at h
    simp_rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (binWeight_nonneg l i _)] at h
    exact h
  have hobs : Measurable (fun z : Path n × (MarkerClade n → ℕ) => binCount l i z.2) :=
    (Measurable.of_discrete (f := binCount l i)).comp measurable_snd
  have hi : Integrable (fun z => binCount l i z.2) (μ ⊗ₘ K) := by
    apply (Measure.integrable_compProd_iff hobs.aestronglyMeasurable).mpr
    refine ⟨Filter.Eventually.of_forall fun p => ?_, ?_⟩
    · rw [hk]
      exact pi_poisson_integrable_weighted_count (fun s => 1 * rates p s) (binWeight l i)
    · have hn' (counts : MarkerClade n → ℕ) : 0 ≤ binCount l i counts :=
        sum_nonneg fun s _ => mul_nonneg (binWeight_nonneg l i s) (Nat.cast_nonneg _)
      simp_rw [Real.norm_of_nonneg (hn' _)]
      exact (hiT.const_mul ((θ l : ℝ) / 2)).congr hmean.symm
  change (∫ z, binCount l i z.2 ∂(μ ⊗ₘ K)) = _
  rw [Measure.integral_compProd hi, integral_congr_ae hmean, integral_const_mul,
    integral_toReal hT.aemeasurable (ae_lt_top hT hfinT)]

theorem mean_calendar_binCount {n : ℕ} (hn : 2 ≤ n) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (clock : ℝ → ℝ≥0) (hclock : Measurable clock) {δ : ℝ} (hδ : 0 < δ)
    (hLower : ∀ t > 0, δ * t ≤ (clock t : ℝ)) (θ : Fin 2 → ℝ≥0) (l : Fin 2) (i : ℕ) :
    let R := stoppedChain n ρ hρ
    let A := stopped n
    let x : FinChain.Transient A := ⟨startState n, startState_transient hn⟩
    (∫ z : Path n × (MarkerClade n → ℕ), binCount l i z.2
      ∂calendarMarkedLaw ρ hρ clock hclock θ (startState n)) =
      (θ l : ℝ) / 2 *
        (∫⁻ t in Set.Ioi (0 : ℝ), ∑ y : FinChain.Transient A,
          ENNReal.ofReal (binReward l i y.val) *
            ENNReal.ofReal
              (NormedSpace.exp ((clock t : ℝ) • R.transientGenerator A) x y)).toReal := by
  dsimp only
  rw [calendar_marked_mean ρ hρ (startState n) clock hclock hδ hLower,
    calendarBinExposure_mean hn ρ hρ clock hclock]

theorem binReward_one_startState_pos {n : ℕ} (hn : 2 ≤ n) (l : Fin 2) :
    0 < binReward l 1 (startState n) := by
  let j₀ : Fin n := ⟨0, by omega⟩
  have hproper : ({j₀} : Finset (Fin n)) ∈
      (univ.filter fun c : Finset (Fin n) => c.Nonempty ∧ c ≠ univ) := by
    refine mem_filter.mpr ⟨mem_univ _, singleton_nonempty j₀, ?_⟩
    intro h
    have hc := congrArg Finset.card h
    simp at hc
    omega
  let s₀ : MarkerClade n := (l, ⟨{j₀}, hproper⟩)
  have hp₀ : (({j₀} : Finset (Fin n)), ({j₀} : Finset (Fin n))) ∈ startState n :=
    mem_image.mpr ⟨j₀, mem_univ j₀, rfl⟩
  have hmem : ({j₀} : Finset (Fin n)) ∈ localParts l (startState n) := by
    unfold localParts
    split_ifs
    · exact TypedAncestralChain.mem_partA.mpr
        ⟨({j₀}, {j₀}), mem_carA.mpr ⟨hp₀, singleton_nonempty j₀⟩, rfl⟩
    · exact MarginalLumping.mem_partB.mpr
        ⟨({j₀}, {j₀}), mem_carB.mpr ⟨hp₀, singleton_nonempty j₀⟩, rfl⟩
  have hterm : binWeight l 1 s₀ * cladeReward s₀ (startState n) = 1 := by
    have hw : binWeight l 1 s₀ = 1 := by simp [binWeight, s₀]
    have hc : cladeReward s₀ (startState n) = 1 := by
      unfold cladeReward
      simp [s₀, hmem]
    rw [hw, hc, mul_one]
  have hle : (1 : ℝ) ≤ binReward l 1 (startState n) := by
    rw [← hterm]
    exact single_le_sum
      (fun s _ => mul_nonneg (binWeight_nonneg l 1 s) (cladeReward_nonneg s _))
      (mem_univ s₀)
  linarith

/-- Source: hobolth_siri_jegousse_bladt2018, sec. 3, eq. (8), pp. 15–16;
spence_kamm_song2016, Thm. 2.1, p. 3. -/
theorem calendar_singleton_mean_lt_operational {n : ℕ} (hn : 2 ≤ n)
    (ρ : ℝ) (hρ : 0 ≤ ρ) {a τ : ℝ} (ha : 1 < a) (hτ : 0 < τ)
    (θ : Fin 2 → ℝ≥0) (l : Fin 2) (hθ : 0 < θ l) :
    let R := stoppedChain n ρ hρ
    let A := stopped n
    let x : FinChain.Transient A := ⟨startState n, startState_transient hn⟩
    (∫ z : Path n × (MarkerClade n → ℕ), binCount l 1 z.2
      ∂calendarMarkedLaw ρ hρ (twoEpochMap a τ) (twoEpochMap_measurable a τ) θ
        (startState n)) <
      (θ l : ℝ) / 2 *
        ((-R.transientGenerator A)⁻¹ *ᵥ
          fun y : FinChain.Transient A => binReward l 1 y.val) x := by
  dsimp only
  let R := stoppedChain n ρ hρ
  let A := stopped n
  let x : FinChain.Transient A := ⟨startState n, startState_transient hn⟩
  have ha0 : 0 < a := zero_lt_one.trans ha
  rw [calendar_marked_mean ρ hρ (startState n) (twoEpochMap a τ)
    (twoEpochMap_measurable a τ) (lt_min one_pos ha0)
    (twoEpochMap_lower ha0 hτ.le) θ l 1]
  have hlt :
      (∫⁻ p, calendarBinExposure ρ hρ (twoEpochMap a τ) p l 1 ∂(R.jumpHoldLaw x.val)) <
        ENNReal.ofReal
          (((-R.transientGenerator A)⁻¹ *ᵥ
            fun y : FinChain.Transient A => binReward l 1 y.val) x) :=
    R.lintegral_timeChangedCost_twoEpoch_lt_inverse
      (stoppedChain_absorbs n ρ hρ).isClosedSet (stoppedChain_reaches n ρ hρ)
      (fun L hL => (stoppedChain_rate_pos ρ hρ hL).ne')
      (binReward_nonneg l 1) ha hτ x (binReward_one_startState_pos hn l)
  have hnonneg :
      0 ≤ ((-R.transientGenerator A)⁻¹ *ᵥ
        fun y : FinChain.Transient A => binReward l 1 y.val) x := by
    rw [← congrFun
      (R.expectedCost_eq_inverse_transientGenerator_of_closed
        (stoppedChain_absorbs n ρ hρ).isClosedSet (stoppedChain_reaches n ρ hρ)
        (fun L hL => (stoppedChain_rate_pos ρ hρ hL).ne')
        (binReward l 1)) x]
    exact R.expectedCost_nonneg A (binReward_nonneg l 1) x.val
  have hlt_real :
      (∫⁻ p, calendarBinExposure ρ hρ (twoEpochMap a τ) p l 1
        ∂(R.jumpHoldLaw x.val)).toReal <
        ((-R.transientGenerator A)⁻¹ *ᵥ
          fun y : FinChain.Transient A => binReward l 1 y.val) x := by
    rw [← ENNReal.toReal_ofReal hnonneg]
    exact (ENNReal.toReal_lt_toReal
      (hlt.trans ENNReal.ofReal_lt_top).ne ENNReal.ofReal_ne_top).mpr hlt
  have hθ2 : 0 < (θ l : ℝ) / 2 := div_pos hθ two_pos
  exact mul_lt_mul_of_pos_left hlt_real hθ2

/-- Source: hobolth_siri_jegousse_bladt2018, sec. 3, eq. (8), pp. 15–16. -/
theorem calendar_singleton_mean_ne_operational {n : ℕ} (hn : 2 ≤ n)
    (ρ : ℝ) (hρ : 0 ≤ ρ) {a τ : ℝ} (ha : 1 < a) (hτ : 0 < τ)
    (θ : Fin 2 → ℝ≥0) (l : Fin 2) (hθ : 0 < θ l) :
    let R := stoppedChain n ρ hρ
    let A := stopped n
    let x : FinChain.Transient A := ⟨startState n, startState_transient hn⟩
    (∫ z : Path n × (MarkerClade n → ℕ), binCount l 1 z.2
      ∂calendarMarkedLaw ρ hρ (twoEpochMap a τ) (twoEpochMap_measurable a τ) θ
        (startState n)) ≠
      (θ l : ℝ) / 2 *
        ((-R.transientGenerator A)⁻¹ *ᵥ
          fun y : FinChain.Transient A => binReward l 1 y.val) x :=
  (calendar_singleton_mean_lt_operational hn ρ hρ ha hτ θ l hθ).ne

/-- Source: hobolth_siri_jegousse_bladt2018, sec. 3, eq. (8), pp. 15–16;
hudson1983, pp. 188–189. -/
theorem calendar_first_locus_singleton_lt_theta {n : ℕ} (hn : 2 ≤ n)
    (ρ : ℝ) (hρ : 0 ≤ ρ) {a τ : ℝ} (ha : 1 < a) (hτ : 0 < τ)
    (θ : Fin 2 → ℝ≥0) (hθ : 0 < θ 0) :
    (∫ z : Path n × (MarkerClade n → ℕ), binCount 0 1 z.2
      ∂calendarMarkedLaw ρ hρ (twoEpochMap a τ) (twoEpochMap_measurable a τ) θ
        (startState n)) < (θ 0 : ℝ) := by
  have hlt := calendar_singleton_mean_lt_operational hn ρ hρ ha hτ θ 0 hθ
  have hOp :
      (θ 0 : ℝ) / 2 *
        (((-(stoppedChain n ρ hρ).transientGenerator (stopped n))⁻¹ *ᵥ
          fun y : FinChain.Transient (stopped n) => binReward 0 1 y.val)
            ⟨startState n, startState_transient hn⟩) = (θ 0 : ℝ) := by
    rw [← mean_startState_binCount hn ρ hρ θ 0 1]
    exact ARGKingmanMarkedSfs.mean_first_locus_singletons hn ρ hρ θ
  exact hlt.trans_eq hOp

/-- Counterexample witness: neutral two-locus ARG (`ρ = 1`), `n = 2`, locus 1,
Schedule A (`a = 2` on `[0, 1/2)`, then `1`), `i = 1`.

Source: hobolth_siri_jegousse_bladt2018, sec. 3, eq. (8), pp. 15–16;
spence_kamm_song2016, Thm. 2.1, p. 3. -/
theorem arg_scheduleA_rho1_n2_refutation (θ : Fin 2 → ℝ≥0) (hθ : 0 < θ 0) :
    let R := stoppedChain 2 1 zero_le_one
    let A := stopped 2
    let x : FinChain.Transient A := ⟨startState 2, startState_transient (by decide)⟩
    (∫ z : Path 2 × (MarkerClade 2 → ℕ), binCount 0 1 z.2
      ∂calendarMarkedLaw 1 zero_le_one (twoEpochMap 2 (1 / 2))
        (twoEpochMap_measurable 2 (1 / 2)) θ (startState 2)) ≠
      (θ 0 : ℝ) / 2 *
        ((-R.transientGenerator A)⁻¹ *ᵥ
          fun y : FinChain.Transient A => binReward 0 1 y.val) x :=
  calendar_singleton_mean_ne_operational (by decide) 1 zero_le_one
    (by norm_num) (by norm_num) θ 0 hθ

/-- Counterexample witness: neutral two-locus ARG (`ρ = 1`), `n = 3`, locus 1,
Schedule A (`a = 2` on `[0, 1/2)`, then `1`), `i = 1`.

Source: hobolth_siri_jegousse_bladt2018, sec. 3, eq. (8), pp. 15–16;
spence_kamm_song2016, Thm. 2.1, p. 3. -/
theorem arg_scheduleA_rho1_n3_refutation (θ : Fin 2 → ℝ≥0) (hθ : 0 < θ 0) :
    let R := stoppedChain 3 1 zero_le_one
    let A := stopped 3
    let x : FinChain.Transient A := ⟨startState 3, startState_transient (by decide)⟩
    (∫ z : Path 3 × (MarkerClade 3 → ℕ), binCount 0 1 z.2
      ∂calendarMarkedLaw 1 zero_le_one (twoEpochMap 2 (1 / 2))
        (twoEpochMap_measurable 2 (1 / 2)) θ (startState 3)) ≠
      (θ 0 : ℝ) / 2 *
        ((-R.transientGenerator A)⁻¹ *ᵥ
          fun y : FinChain.Transient A => binReward 0 1 y.val) x :=
  calendar_singleton_mean_ne_operational (by decide) 1 zero_le_one
    (by norm_num) (by norm_num) θ 0 hθ

end Rhone.Statistics.ARGCalendarSfsRefutation
