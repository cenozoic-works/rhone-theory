/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.Structured.StructuredMoranNaturalMartingale
public import Rhone.MarkovChain.Moran
public import Rhone.MarkovChain.PathConvergence.HalfLineJ1FlexibleModulus
public import Rhone.MarkovChain.PathConvergence.HalfLineJ1BorelEquality
public import Rhone.MarkovChain.JumpProcesses.UncappedHorizonConsistency

/-! # Accelerated neutral Moran jump-hold path limit -/

@[expose] public section
noncomputable section

open MeasureTheory Filter Topology Finset
open scoped NNReal
open Set
open Rhone.Probability.StructuredMoranContinuousProcess
open Rhone.MarkovChain.External.RandomTrees.Skorokhod

namespace Rhone.MarkovChain.NeutralMoranPoissonLimit

open Rhone.Probability
open StructuredMoranGrid
open StructuredMoranSkorokhodLimit
open StructuredMoranNaturalMartingale
open StructuredMoranProductProcess StructuredMoranCompactFDD
open StructuredFlemingViotHorizon (Counts)

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- An event process of rate N at every deme, observed N/2 times faster. -/
def attemptRate (N : ℕ) : ℝ := (N : ℝ) * ((N : ℝ) / 2)

/-- The literal total attempt rate is a factor 1/N of the accelerated clock. -/
theorem literalRate_eq_attemptRate_div {N : ℕ} (hN : 0 < N) :
    (N : ℝ) / 2 = attemptRate N / N := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [eq_div_iff hN']
  unfold attemptRate
  ring

/-- Excluding the death from the parent candidates gives the same off-diagonal rate
when its physical rate N is accelerated by (N-1)/2. -/
theorem excludeDeath_accelerated_rate {N : ℕ} (hN : 1 < N) (i : Fin (N + 1)) :
    (N : ℝ) * (((N : ℝ) - 1) / 2) *
        ((i.val : ℝ) * ((N : ℝ) - i.val) / ((N : ℝ) * ((N : ℝ) - 1))) =
      attemptRate N * moranUp N 1 i.val := by
  have h : (1 : ℝ) < N := by exact_mod_cast hN
  have hN' : (N : ℝ) ≠ 0 := by linarith
  have hsub : (N : ℝ) - 1 ≠ 0 := by linarith
  rw [moranUp_one]
  unfold attemptRate
  field_simp

/-- Event generator of independent uniform-parent Moran updates at the accelerated attempt rate.
The per-event row retains the diagonal probability of null updates. -/
def attemptGenerator {N : ℕ} (F : Grid S N → ℝ) (k : Grid S N) : ℝ :=
  ∑ i : S, attemptRate N *
    (∑ j : Fin (N + 1), moran N 1 (k i) j * F (Function.update k i j) - F k)

omit [Fintype S] in
private theorem event_difference {N : ℕ} (F : Grid S N → ℝ) (k : Grid S N) (i : S) :
    (∑ j : Fin (N + 1), moran N 1 (k i) j * F (Function.update k i j)) - F k =
      moranUp N 1 (k i).val * (F (rise k i) - F k) +
      moranDown N 1 (k i).val * (F (fall k i) - F k) := by
  let f (j : ℕ) : ℝ := F (Function.update k i ⟨min j N, Nat.lt_succ_of_le (min_le_right _ _)⟩)
  have he (j : Fin (N + 1)) : f j.val = F (Function.update k i j) := by
    simp [f, min_eq_left (Nat.le_of_lt_succ j.isLt)]
  have hi := Nat.le_of_lt_succ (k i).isLt
  have hsum : (∑ j : Fin (N + 1), moran N 1 (k i) j * F (Function.update k i j)) =
      ∑ j ∈ range (N + 1), moranRow N 1 (k i).val j * f j := by
    simp_rw [← he, moran_apply]
    exact Fin.sum_univ_eq_sum_range (fun j => moranRow N 1 (k i).val j * f j) _
  have hdown : f ((k i).val - 1) = F (fall k i) := by
    simp [f, fall, stepDown]
  rw [hsum, sum_moranRow_mul f hi, he, hdown]
  simp only [Function.update_eq_self]
  change (1 - moranUp N 1 (k i).val - moranDown N 1 (k i).val) * F k +
    moranUp N 1 (k i).val * F (rise k i) +
    moranDown N 1 (k i).val * F (fall k i) - F k = _
  ring

/-- Exact generator identification including both absorbing boundaries and null attempts. -/
theorem attemptGenerator_eq {N : ℕ} (hN : 0 < N) (F : Grid S N → ℝ) (k : Grid S N) :
    attemptGenerator F k = generator (fun _ _ => 0) F k := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold attemptGenerator generator
  apply sum_congr rfl
  intro i _
  rw [event_difference, moranUp_one, moranDown_one]
  simp only [riseRate, fallRate, mul_zero, zero_mul, sum_const_zero, add_zero]
  unfold attemptRate freq
  field_simp

/-- The jump-hold law used below is constructed from the same finite Q-matrix as the
Poissonized attempt process, since the generator agrees on every state indicator. -/
theorem jumpHoldQ_eq_attempt {N : ℕ} (hN : 0 < N) (k z : Grid S N) :
    (chain hN (fun _ _ => 0) (fun _ _ => le_rfl)).Q k z =
      attemptGenerator (fun y => if y = z then 1 else 0) k := by
  rw [attemptGenerator_eq hN]
  rw [← chain_action hN (fun _ _ => 0) (fun _ _ => le_rfl)]
  simp [mul_ite]

/-- The limiting product polynomial problem has zero drift, no mixed derivatives,
and the canonical neutral Wright–Fisher coefficient in each deme. -/
theorem neutral_generatorOn {d : ℕ} (x : Cube S) (n : Counts S d) :
    StructuredMoranDiffusionProblem.generatorOn (fun _ _ => 0) (fun _ _ => le_rfl) n x =
      ∑ i, (x i : ℝ) * (1 - x i) / 2 *
        StructuredFlemingViotCylinder.coordDeriv₂ (fun j => (x j : ℝ)) n.val i := by
  rw [StructuredMoranDiffusionProblem.generatorOn_eq]
  have hfreq : (StructuredMoranDiffusionProblem.cubeState x).freq =
      (fun j => (x j : ℝ)) := by
    funext j
    rfl
  simp [StructuredFlemingViotCylinder.generator, StructuredFlemingViotCylinder.sampleVariance_eq,
    hfreq]

/-- J1 convergence of the accelerated continuous-time Moran frequency vector on every finite window.
The continuous limit starts at x and solves the zero-migration Wright–Fisher polynomial problem. -/
theorem poisson_moran_tendsto_neutral_wrightFisher {T : ℝ} (hT : 0 < T)
    [MeasurableSpace (D T (Cube S))] [BorelSpace (D T (Cube S))]
    (x : Cube S) :
    ∃ (P : ProbabilityMeasure (Path S)) (Y : ℝ≥0 → Path S → Cube S)
      (hY : ∀ t, Measurable (Y t)) (hC : ∀ p, Continuous (fun t => Y t p)),
      Y 0 =ᵐ[(P : Measure _)] (fun _ => x) ∧
      SolvesPolynomialProblem P (fun _ _ => 0) (fun _ _ => le_rfl) Y hY ∧
      ∀ (census : ℕ → ℕ) (hN : ∀ n, 0 < census n)
        (_hbig : Tendsto census atTop atTop) (k : ∀ n, Grid S (census n))
        (_hx : Tendsto (fun n => gridCube (hN n) (k n)) atTop (𝓝 x)),
        Tendsto (fun n => (gridSourceLaw (hN n) (fun _ _ => 0) (fun _ _ => le_rfl) (k n)).map
          (gridTrajectory (hN n) (fun _ _ => 0) (fun _ _ => le_rfl) hT))
          atTop (𝓝 (P.map (continuousTrajectory (T := T) Y hC))) := by
  obtain ⟨P, Y, hY, hC, h0, hM, hR⟩ :=
    exists_polynomial_problem (fun _ _ : S => 0) (fun _ _ => le_rfl) x
  exact ⟨P, Y, hY, hC, h0, hM, fun census hN hbig k hx =>
    moran_tendsto_skorokhod hT _ _ census hN hbig k x hx P Y hY hC hR⟩

noncomputable local instance {E : Type*} [MetricSpace E] : MetricSpace (HalfLineCadlag E) :=
  averagedHalfLineMetric E
noncomputable local instance {E : Type*} [MetricSpace E] : TopologicalSpace (HalfLineCadlag E) :=
  (averagedHalfLineMetric E).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
noncomputable local instance {E : Type*} [MetricSpace E] : MeasurableSpace (HalfLineCadlag E) :=
  @borel _ (averagedHalfLineTopology E)
local instance {E : Type*} [MetricSpace E] : BorelSpace (HalfLineCadlag E) :=
  ⟨congrArg (@borel (HalfLineCadlag E)) (averagedHalfLineMetric_topology E).symm⟩

noncomputable local instance {T : ℝ} {E : Type*} [MetricSpace E] :
    MeasurableSpace (D T E) := borel _
local instance {T : ℝ} {E : Type*} [MetricSpace E] : BorelSpace (D T E) := ⟨rfl⟩

/-- Compact J1 convergence of every integer-window law implies weak convergence in the
half-line J1 topology. Constant-tail extension is continuous and agrees with the
original path on the selected measuring horizon. -/
theorem halfLine_weak_of_integerWindows {E Ω : Type*} [MetricSpace E] [MeasurableSpace Ω]
    (Ωs : ℕ → Type*) [∀ n, MeasurableSpace (Ωs n)]
    (P : ProbabilityMeasure Ω) (Ps : ∀ n, ProbabilityMeasure (Ωs n))
    (X : Ω → HalfLineCadlag E) (Xs : ∀ n, Ωs n → HalfLineCadlag E)
    (hX : @Measurable _ _ _ (@borel _ (averagedHalfLineTopology E)) X)
    (hXs : ∀ n, @Measurable _ _ _ (@borel _ (averagedHalfLineTopology E)) (Xs n))
    (hR : ∀ m : ℕ, Measurable (fun p => (X p).restrict (windowEnd m)))
    (hRs : ∀ (m n : ℕ), Measurable (fun p => (Xs n p).restrict (windowEnd m)))
    (hWeak : ∀ m : ℕ, Tendsto (fun n => (Ps n).map
      (fun p => (Xs n p).restrict (windowEnd m))) atTop
      (𝓝 (P.map (fun p => (X p).restrict (windowEnd m))))) :
    Tendsto (fun n => (Ps n).map (Xs n)) atTop (𝓝 (P.map X)) := by
  let cut (m : ℕ) := HalfLineCadlag.ofCompactConstTail (windowEnd_pos m).le (E := E)
  have hc (m : ℕ) : Continuous (cut m) := by
    change @Continuous _ _ _
      (averagedHalfLineMetric E).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace _
    rw [averagedHalfLineMetric_topology]
    exact continuous_averagedHalfLine_ofCompactConstTail (windowEnd_pos m).le
  have limitCut (m : ℕ) : Measurable (fun p => cut m ((X p).restrict (windowEnd m))) :=
    (hc m).measurable.comp (hR m)
  have sourceCut (m n : ℕ) : Measurable (fun p => cut m ((Xs n p).restrict (windowEnd m))) :=
    (hc m).measurable.comp (hRs m n)
  apply weak_of_coupled_approximations Ωs P Ps X Xs hX hXs
    (fun m p => cut m ((X p).restrict (windowEnd m)))
    (fun m n p => cut m ((Xs n p).restrict (windowEnd m))) limitCut sourceCut
  · intro m
    have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ (hWeak m) (hc m)
    have hLimit : (P.map (fun p => (X p).restrict (windowEnd m))).map (cut m) =
        P.map (fun p => cut m ((X p).restrict (windowEnd m))) := by
      apply Subtype.ext
      exact Measure.map_map (hc m).measurable (hR m)
    rw [hLimit] at h
    apply h.congr
    intro n
    apply Subtype.ext
    exact Measure.map_map (hc m).measurable (hRs m n)
  · intro ε hε η hη
    obtain ⟨H, _, δ, hδ, hnear⟩ := exists_horizon_for_averagedHalfLineMetric (E := E) hε
    obtain ⟨m, hm⟩ := exists_nat_gt (H : ℝ)
    have hClose (p : HalfLineCadlag E) : dist p (cut m (p.restrict (windowEnd m))) < ε := by
      apply hnear
      intro t ht
      have ht' : (t : ℝ) ≤ windowEnd m := by
        have : (t : ℝ) ≤ H := ht
        unfold windowEnd
        linarith
      rw [HalfLineCadlag.ofCompactConstTail_apply_le (windowEnd_pos m).le _ _ ht',
        HalfLineCadlag.restrict_apply]
      change dist (p.val t) (p.val t) ≤ δ
      simpa only [dist_self] using hδ.le
    refine ⟨m, Eventually.of_forall (fun n => ?_), ?_⟩
    · have he : {p | ε < dist (Xs n p) (cut m ((Xs n p).restrict (windowEnd m)))} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr (fun p hp => (not_lt_of_ge (hClose (Xs n p)).le) hp)
      rw [he]
      simp [hη.le]
    · have he : {p | ε < dist (X p) (cut m ((X p).restrict (windowEnd m)))} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr (fun p hp => (not_lt_of_ge (hClose (X p)).le) hp)
      rw [he]
      simp [hη.le]

open Set in
private theorem exists_gridHalfLineTrajectory {N : ℕ} (hN : 0 < N) (k : Grid S N) :
    ∃ X : GridSource S N → HalfLineCadlag (Cube S),
      @Measurable _ _ _ (@borel _ (averagedHalfLineTopology (Cube S))) X ∧
      (∀ m : ℕ, Measurable (fun p => (X p).restrict (windowEnd m))) ∧
      ∀ m : ℕ, (fun p => (X p).restrict (windowEnd m)) =ᵐ[
        (gridSourceLaw hN (fun _ _ => 0) (fun _ _ => le_rfl) k : Measure _)]
          gridTrajectory hN (fun _ _ => 0) (fun _ _ => le_rfl) (windowEnd_pos m) := by
  let R : RateChain (Grid S N) := chain hN (fun _ _ => 0) (fun _ _ => le_rfl)
  let W (p : GridSource S N) : IntegerWindowFamily (Cube S) :=
    fun m => gridTrajectory hN (fun _ _ => 0) (fun _ _ => le_rfl) (windowEnd_pos m) p
  have hW (m : ℕ) : Measurable (fun p => W p m) := measurable_gridTrajectory _ _ _ _
  have hCoherent : ∀ᵐ p ∂R.jumpHoldLaw k, CoherentIntegerWindows (W p) := by
    filter_upwards [R.ae_uncappedJumpHoldPath_apply_eq_on_overlap k (gridCube hN)] with p hp
    intro j m t hj hm
    exact hp (windowEnd_pos j) (windowEnd_pos m)
      ⟨t, t.property, hj⟩ ⟨t, t.property, hm⟩ rfl
  obtain ⟨bad, hbSub, hbMeas, hbNull⟩ := exists_measurable_superset_of_null (ae_iff.mp hCoherent)
  let base : HalfLineCadlag (Cube S) :=
    HalfLineCadlag.ofContinuous (ContinuousMap.const _ (gridCube hN k))
  have hg (p : GridSource S N) (hp : p ∉ bad) : CoherentIntegerWindows (W p) :=
    not_not.mp (fun hn => hp (hbSub hn))
  classical
  let X (p : GridSource S N) : HalfLineCadlag (Cube S) :=
    if hp : p ∈ bad then base else HalfLineCadlag.ofCoherentWindows (W p) (hg p hp)
  have hR (m : ℕ) :
      (fun p => (X p).restrict (windowEnd m)) =
        bad.piecewise (fun _ => base.restrict (windowEnd m)) (fun p => W p m) := by
    funext p
    by_cases hp : p ∈ bad
    · simp [X, hp]
    · have he : X p = reconstructWindows ⟨W p, hg p hp⟩ := dite_eq_right hp
      rw [he, Set.piecewise_eq_of_notMem _ _ _ hp]
      exact reconstructWindows_restrict ⟨W p, hg p hp⟩ m
  have hRm (m : ℕ) : Measurable (fun p => (X p).restrict (windowEnd m)) := by
    rw [hR]
    exact measurable_const.piecewise hbMeas (hW m)
  refine ⟨X, ?_, hRm, ?_⟩
  · let Z (m : ℕ) (p : GridSource S N) :=
      HalfLineCadlag.ofCompactConstTail (windowEnd_pos m).le ((X p).restrict (windowEnd m))
    apply measurable_of_tendsto_metrizable (f := Z)
    · intro m
      have hm :
          Continuous (HalfLineCadlag.ofCompactConstTail (windowEnd_pos m).le (E := Cube S)) := by
        change @Continuous _ _ _
          (averagedHalfLineMetric (Cube S)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace _
        rw [averagedHalfLineMetric_topology]
        exact continuous_averagedHalfLine_ofCompactConstTail _
      exact hm.measurable.comp (hRm m)
    · apply tendsto_pi_nhds.mpr
      intro p
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      obtain ⟨H, _, δ, hδ, hnear⟩ := exists_horizon_for_averagedHalfLineMetric (E := Cube S) hε
      obtain ⟨m, hm⟩ := exists_nat_gt (H : ℝ)
      filter_upwards [eventually_ge_atTop m] with n hn
      apply hnear
      intro t ht
      have ht' : (t : ℝ) ≤ windowEnd n := by
        have htH : (t : ℝ) ≤ H := ht
        have hmn : (m : ℝ) ≤ n := by exact_mod_cast hn
        unfold windowEnd
        linarith
      dsimp [Z]
      rw [HalfLineCadlag.ofCompactConstTail_apply_le (windowEnd_pos n).le _ _ ht',
        HalfLineCadlag.restrict_apply]
      change dist ((X p).val t) ((X p).val t) ≤ δ
      simpa only [dist_self] using hδ.le
  · intro m
    have hGood : ∀ᵐ p ∂R.jumpHoldLaw k, p ∉ bad := ae_iff.mpr (by simpa using hbNull)
    change ∀ᵐ p ∂R.jumpHoldLaw k, (X p).restrict (windowEnd m) = W p m
    filter_upwards [hGood] with p hp
    exact (congrFun (hR m) p).trans (Set.piecewise_eq_of_notMem _ _ _ hp)

/-- The global raw jump-hold observation has the prescribed compact-window laws and
converges weakly in the half-line J1 topology. -/
theorem poisson_moran_tendsto_neutral_wrightFisher_halfLine
    (x : Cube S) (census : ℕ → ℕ) (hN : ∀ n, 0 < census n)
    (hbig : Tendsto census atTop atTop) (k : ∀ n, Grid S (census n))
    (hx : Tendsto (fun n => gridCube (hN n) (k n)) atTop (𝓝 x)) :
    ∃ (P : ProbabilityMeasure (Path S)) (Y : ℝ≥0 → Path S → Cube S)
      (hY : ∀ t, Measurable (Y t)) (hC : ∀ p, Continuous (fun t => Y t p))
      (Xs : ∀ n, GridSource S (census n) → HalfLineCadlag (Cube S)),
      Y 0 =ᵐ[(P : Measure _)] (fun _ => x) ∧
      SolvesPolynomialProblem P (fun _ _ => 0) (fun _ _ => le_rfl) Y hY ∧
      (∀ n m, (fun p => (Xs n p).restrict (windowEnd m)) =ᵐ[
        (gridSourceLaw (hN n) (fun _ _ => 0) (fun _ _ => le_rfl) (k n) : Measure _)]
          gridTrajectory (hN n) (fun _ _ => 0) (fun _ _ => le_rfl) (windowEnd_pos m)) ∧
      Tendsto (fun n => (gridSourceLaw (hN n) (fun _ _ => 0) (fun _ _ => le_rfl) (k n)).map
        (Xs n)) atTop
          (𝓝 (P.map (fun p => HalfLineCadlag.ofContinuous ⟨fun t => Y t p, hC p⟩))) := by
  let Q n := gridSourceLaw (hN n) (fun _ _ => 0) (fun _ _ => le_rfl) (k n)
  obtain ⟨P, Y, hY, hC, h0, hM, hObs⟩ :=
    exists_polynomial_problem (fun _ _ : S => 0) (fun _ _ => le_rfl) x
  choose Xs hXs hRs hAe using fun n => exists_gridHalfLineTrajectory (hN n) (k n)
  let X (p : Path S) : HalfLineCadlag (Cube S) :=
    HalfLineCadlag.ofContinuous ⟨fun t => Y t p, hC p⟩
  have hX : @Measurable _ _ _ (@borel _ (averagedHalfLineTopology (Cube S))) X :=
    measurable_into_averagedHalfLineBorel_iff_eval.mpr hY
  have hEq (m : ℕ) : (fun p => (X p).restrict (windowEnd m)) =
      continuousTrajectory (T := windowEnd m) Y hC := by
    funext p
    ext t
    rfl
  have hR (m : ℕ) : Measurable (fun p => (X p).restrict (windowEnd m)) := by
    rw [hEq]
    exact measurable_continuousTrajectory Y hY hC (windowEnd_pos m)
  refine ⟨P, Y, hY, hC, Xs, h0, hM, hAe, ?_⟩
  apply halfLine_weak_of_integerWindows (fun n => GridSource S (census n)) P Q X Xs
    hX hXs hR (fun m n => hRs n m)
  intro m
  rw [hEq]
  have h := moran_tendsto_skorokhod (windowEnd_pos m) _ _ census hN hbig k x hx
    P Y hY hC hObs
  apply h.congr
  intro n
  apply Subtype.ext
  exact Measure.map_congr ((hAe n m).symm)

/-- Observe one deme as a real-valued càdlàg frequency path. -/
def scalarFrequencyPath (i : S) (p : HalfLineCadlag (Cube S)) : HalfLineCadlag ℝ :=
  ⟨fun t => (p.val t i : ℝ), p.property.continuous_comp
    (continuous_subtype_val.comp (continuous_apply i))⟩

omit [DecidableEq S] in
theorem continuous_scalarFrequencyPath (i : S) : Continuous (scalarFrequencyPath i) := by
  have hCube := averagedHalfLineMetric_topology (Cube S)
  have hReal := averagedHalfLineMetric_topology ℝ
  apply continuous_iff_seqContinuous.mpr
  intro f g h
  change Tendsto f atTop (@nhds _
    (averagedHalfLineMetric (Cube S)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace g) at h
  rw [hCube] at h
  obtain ⟨σ, hσ⟩ := exists_globalAlignment_of_tendsto_averagedHalfLine h
  change Tendsto (fun n => scalarFrequencyPath i (f n)) atTop (@nhds _
    (averagedHalfLineMetric ℝ).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      (scalarFrequencyPath i g))
  rw [hReal]
  apply tendsto_averagedHalfLine_of_globalAlignment (σ := σ)
  intro H ε hε
  filter_upwards [hσ H ε hε] with n hn t ht
  have hnt := hn t ht
  exact ⟨hnt.1, (dist_le_pi_dist ((f n).val (σ n t)) (g.val t) i).trans_lt hnt.2⟩

/-- Scalar path-law convergence for a single neutral deme, with the same accelerated
continuous-time event clock as the count Q-matrix. -/
theorem poisson_moran_tendsto_scalar_neutral_wrightFisher
    (x : Cube Unit) (census : ℕ → ℕ) (hN : ∀ n, 0 < census n)
    (hbig : Tendsto census atTop atTop) (k : ∀ n, Grid Unit (census n))
    (hx : Tendsto (fun n => gridCube (hN n) (k n)) atTop (𝓝 x)) :
    ∃ (P : ProbabilityMeasure (Path Unit)) (Y : ℝ≥0 → Path Unit → Cube Unit)
      (hY : ∀ t, Measurable (Y t)) (hC : ∀ p, Continuous (fun t => Y t p))
      (Xs : ∀ n, GridSource Unit (census n) → HalfLineCadlag (Cube Unit)),
      Y 0 =ᵐ[(P : Measure _)] (fun _ => x) ∧
      SolvesPolynomialProblem P (fun _ _ => 0) (fun _ _ => le_rfl) Y hY ∧
      (∀ n m, (fun p => (Xs n p).restrict (windowEnd m)) =ᵐ[
        (gridSourceLaw (hN n) (fun _ _ => 0) (fun _ _ => le_rfl) (k n) : Measure _)]
          gridTrajectory (hN n) (fun _ _ => 0) (fun _ _ => le_rfl) (windowEnd_pos m)) ∧
      Tendsto (fun n => ((gridSourceLaw (hN n) (fun _ _ => 0) (fun _ _ => le_rfl) (k n)).map
        (Xs n)).map (scalarFrequencyPath ()))
        atTop (𝓝 ((P.map (fun p => HalfLineCadlag.ofContinuous ⟨fun t => Y t p, hC p⟩)).map
          (scalarFrequencyPath ()))) := by
  obtain ⟨P, Y, hY, hC, Xs, h0, hM, hGrid, ht⟩ :=
    poisson_moran_tendsto_neutral_wrightFisher_halfLine x census hN hbig k hx
  exact ⟨P, Y, hY, hC, Xs, h0, hM, hGrid,
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ ht
      (continuous_scalarFrequencyPath ())⟩

end Rhone.MarkovChain.NeutralMoranPoissonLimit
