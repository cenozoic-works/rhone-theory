/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Computation.Ball.ModelVerdicts
public import Rhone.Computation.Ball.Proof
public import Rhone.Computation.Ball.SqrtProof
public import Rhone.Computation.Ball.PowProof
public import Rhone.Computation.Ball.ExpProof
public import Rhone.Computation.Ball.LogProof
public import Rhone.Computation.Ball.EValueCertifierProof
public import Rhone.Statistics.ARG.SequentiallyMarkovApproximationBounds
public import Rhone.Dynamics.EcoEvolutionaryFeedback
public import Rhone.Statistics.EvolutionaryRescue
public import Rhone.Dynamics.FitnessWave
public import Rhone.Statistics.StochasticFisherKppWaveSpeed
public import Rhone.Statistics.EvolutionaryForecasting
public import Mathlib.Analysis.Real.Pi.Bounds

/-! # Analytic soundness of the pure dyadic-ball model-verdict certifier -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
open Rhone.Statistics.ObservationChannel
open Rhone.Statistics.DependenceBudget
open Rhone.Statistics.DependentPairedTest
open Rhone.Statistics.EValues
open Rhone.Statistics.InformationLimits
open Rhone.Statistics.ARG.SequentiallyMarkovBounds
open Rhone.Dynamics.EcoEvolutionaryFeedback
open Rhone.Statistics.EvolutionaryRescue
open Rhone.Dynamics.FitnessWave

namespace Rhone.Computation.Ball.ModelVerdicts

section Helpers

theorem absRat_cast_real (q : Rat) : ((absRat q : Rat) : ℝ) = |(q : ℝ)| := by
  unfold absRat
  split_ifs with h
  · have hr : (q : ℝ) < 0 := Rat.cast_lt_zero.mpr h
    rw [Rat.cast_neg, abs_of_neg hr]
  · have hr : (0 : ℝ) ≤ (q : ℝ) := Rat.cast_nonneg.mpr (not_lt.mp h)
    rw [abs_of_nonneg hr]

theorem piBall_mem (e : Int) :
    ((piBall e).lower : ℝ) ≤ Real.pi ∧ Real.pi ≤ ((piBall e).upper : ℝ) := by
  unfold piBall
  apply Ball.roundBounds_contains_real e
  constructor
  · have h : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
    norm_num at h ⊢
    linarith
  · have h : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
    norm_num at h ⊢
    linarith

end Helpers

section ArgMixingSoundness

theorem argBetaAlgebraicBall_mem {C ρ Δx : Rat} {m : Nat} {e : Int} {b : Ball.Dyadic}
    (h : argBetaAlgebraicBall C ρ Δx m e = some b) :
    (b.lower : ℝ) ≤ argBetaAlgebraic (C : ℝ) (ρ : ℝ) (Δx : ℝ) m ∧
      argBetaAlgebraic (C : ℝ) (ρ : ℝ) (Δx : ℝ) m ≤ (b.upper : ℝ) := by
  unfold argBetaAlgebraicBall at h
  dsimp only at h
  split_ifs at h with h1 h2
  have hb :
      Ball.roundBounds (C / (1 + ρ * (m : Rat) * Δx))
        (C / (1 + ρ * (m : Rat) * Δx)) e = b :=
    Option.some.inj h
  subst b
  have hcast :
      ((C / (1 + ρ * (m : Rat) * Δx) : Rat) : ℝ) =
        argBetaAlgebraic (C : ℝ) (ρ : ℝ) (Δx : ℝ) m := by
    unfold argBetaAlgebraic
    push_cast
    rfl
  rw [← hcast]
  exact Ball.roundBounds_contains_real e ⟨le_rfl, le_rfl⟩

theorem argDeltaMixingBall_mem {C ρ Δx : Rat} {m K_eff : Nat} {e : Int} {b : Ball.Dyadic}
    (h : argDeltaMixingBall C ρ Δx m K_eff e = some b) :
    (b.lower : ℝ) ≤ argDeltaMixing (C : ℝ) (ρ : ℝ) (Δx : ℝ) m K_eff ∧
      argDeltaMixing (C : ℝ) (ρ : ℝ) (Δx : ℝ) m K_eff ≤ (b.upper : ℝ) := by
  unfold argDeltaMixingBall at h
  dsimp only at h
  split_ifs at h with h1 h2
  have hb :
      Ball.roundBounds (((K_eff - 1 : Nat) : Rat) * C / (1 + ρ * (m : Rat) * Δx))
        (((K_eff - 1 : Nat) : Rat) * C / (1 + ρ * (m : Rat) * Δx)) e = b :=
    Option.some.inj h
  subst b
  have hcast :
      ((((K_eff - 1 : Nat) : Rat) * C / (1 + ρ * (m : Rat) * Δx) : Rat) : ℝ) =
        argDeltaMixing (C : ℝ) (ρ : ℝ) (Δx : ℝ) m K_eff := by
    unfold argDeltaMixing
    push_cast
    rfl
  rw [← hcast]
  exact Ball.roundBounds_contains_real e ⟨le_rfl, le_rfl⟩

theorem argStrideCertifiedBall_sound {C ρ Δx εTarget : Rat} {m K_eff : Nat} {e : Int}
    (h : argStrideCertifiedBall C ρ Δx εTarget m K_eff e = true) :
    argDeltaMixing (C : ℝ) (ρ : ℝ) (Δx : ℝ) m K_eff ≤ (εTarget : ℝ) := by
  unfold argStrideCertifiedBall at h
  cases hball : argDeltaMixingBall C ρ Δx m K_eff e with
  | none => simp [hball] at h
  | some b =>
    simp only [hball, decide_eq_true_eq] at h
    have hmem := argDeltaMixingBall_mem hball
    have hup : (b.upper : ℝ) ≤ (εTarget : ℝ) := Rat.cast_le.mpr h.2
    exact hmem.2.trans hup

theorem argStrideCertifiedBall_tv_control {S : Type*} [Fintype S] {m K_eff : Nat}
    (P : Law (Fin (m * K_eff) → S)) (π : Law S) {C ρ Δx εTarget : Rat} {e : Int}
    (hcert : argStrideCertifiedBall C ρ Δx εTarget m K_eff e = true)
    (hMix : HasAlgebraicSeqMixing P (C : ℝ) (ρ : ℝ) (Δx : ℝ))
    (hMarg : ∀ i : Fin (m * K_eff), coordMarginal P i = π) (r : Fin m) :
    totalVariation (subchainLaw P r) (iid π K_eff) ≤ (εTarget : ℝ) :=
  (algebraic_mixing_subchain_tv_iid_le P π hMix hMarg r).trans
    (argStrideCertifiedBall_sound hcert)

end ArgMixingSoundness

section EcoEvoSoundness

theorem kCritBall_params_pos {rMax VG VS : Rat} {e : Int} {b : Ball.Dyadic}
    (h : kCritBall rMax VG VS e = some b) :
    0 < (rMax : ℝ) ∧ 0 < (VG : ℝ) ∧ 0 < (VS : ℝ) := by
  unfold kCritBall at h
  split_ifs at h with hcond
  rw [Bool.and_eq_true, decide_eq_true_eq] at hcond
  exact ⟨Rat.cast_pos.mpr hcond.2.1, Rat.cast_pos.mpr hcond.2.2.1,
    Rat.cast_pos.mpr hcond.2.2.2⟩

theorem kCritBall_mem {rMax VG VS : Rat} {e : Int} {b : Ball.Dyadic}
    (h : kCritBall rMax VG VS e = some b) :
    (b.lower : ℝ) ≤ kCrit (rMax : ℝ) (VG : ℝ) (VS : ℝ) ∧
      kCrit (rMax : ℝ) (VG : ℝ) (VS : ℝ) ≤ (b.upper : ℝ) := by
  unfold kCritBall at h
  split_ifs at h with hcond
  cases hs : BallSqrt.sqrtPoint (2 * rMax / VS) e with
  | none => simp [hs] at h
  | some s =>
    simp only [hs, Option.map_some, Option.some.injEq] at h
    subst b
    have hvg : ((Ball.roundBounds VG VG e).lower : ℝ) ≤ (VG : ℝ) ∧
        (VG : ℝ) ≤ ((Ball.roundBounds VG VG e).upper : ℝ) :=
      Ball.roundBounds_contains_real e ⟨le_rfl, le_rfl⟩
    have hsq := BallSqrt.mem_sqrtPoint hs
    have hcast : ((2 * rMax / VS : Rat) : ℝ) = 2 * (rMax : ℝ) / (VS : ℝ) := by
      push_cast
      rfl
    rw [hcast] at hsq
    unfold kCrit
    exact Ball.mul_contains_real e hvg hsq

theorem certifyEcoEvoPersistence_sound {rMax VG VS k : Rat} {e : Int}
    (h : certifyEcoEvoPersistence rMax VG VS k e = true) :
    |(k : ℝ)| < kCrit (rMax : ℝ) (VG : ℝ) (VS : ℝ) := by
  unfold certifyEcoEvoPersistence certifyEcoEvoVerdict at h
  dsimp only at h
  cases hk : kCritBall rMax VG VS e with
  | none =>
    simp only [hk] at h
    exact absurd h (by decide)
  | some kc =>
    simp only [hk] at h
    split_ifs at h with h1 h2
    · have hkc := kCritBall_mem hk
      have hlt : ((absRat k : Rat) : ℝ) < (kc.lower : ℝ) := Rat.cast_lt.mpr h1
      rw [absRat_cast_real] at hlt
      exact lt_of_lt_of_le hlt hkc.1
    · exact absurd h (by decide)
    · exact absurd h (by decide)

theorem certifyEcoEvoPersistence_dynamics {rMax VG VS k : Rat} {e : Int}
    (p : EcoEvoParams) (hr : p.rMax = (rMax : ℝ)) (hVG : p.VG = (VG : ℝ))
    (hVS : p.VS = (VS : ℝ)) {z N : ℝ → ℝ}
    (hsol : IsCoupledEcoEvoSolution p (movingOptimum (k : ℝ)) z N)
    (hcert : certifyEcoEvoPersistence rMax VG VS k e = true) :
    0 < asymptoticGrowthRate p (k : ℝ) ∧ Filter.Tendsto N Filter.atTop Filter.atTop := by
  have hk := certifyEcoEvoPersistence_sound hcert
  rw [← hr, ← hVG, ← hVS] at hk
  exact evo_persistence_below_kCrit p (k : ℝ) hsol hk

theorem certifyEcoEvoExtinction_sound {rMax VG VS k : Rat} {e : Int}
    (h : certifyEcoEvoExtinction rMax VG VS k e = true) :
    kCrit (rMax : ℝ) (VG : ℝ) (VS : ℝ) < |(k : ℝ)| := by
  unfold certifyEcoEvoExtinction certifyEcoEvoVerdict at h
  dsimp only at h
  cases hk : kCritBall rMax VG VS e with
  | none =>
    simp only [hk] at h
    exact absurd h (by decide)
  | some kc =>
    simp only [hk] at h
    split_ifs at h with h1 h2
    · exact absurd h (by decide)
    · have hkc := kCritBall_mem hk
      have hlt : (kc.upper : ℝ) < ((absRat k : Rat) : ℝ) := Rat.cast_lt.mpr h2
      rw [absRat_cast_real] at hlt
      exact lt_of_le_of_lt hkc.2 hlt
    · exact absurd h (by decide)

theorem certifyEcoEvoExtinction_dynamics {rMax VG VS k : Rat} {e : Int}
    (p : EcoEvoParams) (hr : p.rMax = (rMax : ℝ)) (hVG : p.VG = (VG : ℝ))
    (hVS : p.VS = (VS : ℝ)) {z N : ℝ → ℝ}
    (hsol : IsCoupledEcoEvoSolution p (movingOptimum (k : ℝ)) z N)
    (hcert : certifyEcoEvoExtinction rMax VG VS k e = true) :
    asymptoticGrowthRate p (k : ℝ) < 0 ∧ Filter.Tendsto N Filter.atTop (nhds 0) := by
  have hk := certifyEcoEvoExtinction_sound hcert
  rw [← hr, ← hVG, ← hVS] at hk
  exact evo_extinction_above_kCrit p (k : ℝ) hsol hk

end EcoEvoSoundness

section EvolutionaryRescueSoundness

theorem rescueSupplyRat_cast_real (N0 d Ub pest f0 : Rat) :
    (rescueSupplyRat N0 d Ub pest f0 : ℝ) =
      (N0 : ℝ) * ((f0 : ℝ) * (pest : ℝ) + (Ub : ℝ) * (pest : ℝ) / (d : ℝ)) := by
  unfold rescueSupplyRat
  push_cast
  rfl

theorem rescueProbBall_mem {N0 d Ub pest f0 : Rat} {n : Nat} {e : Int}
    {steps : List Int} {b : Ball.Dyadic}
    (h : rescueProbBall N0 d Ub pest f0 n e steps = some b) :
    (b.lower : ℝ) ≤ rescueProb (N0 : ℝ) (d : ℝ) (Ub : ℝ) (pest : ℝ) (f0 : ℝ) ∧
      rescueProb (N0 : ℝ) (d : ℝ) (Ub : ℝ) (pest : ℝ) (f0 : ℝ) ≤ (b.upper : ℝ) := by
  unfold rescueProbBall at h
  split_ifs at h with hcond
  cases hex : BallExp.enclosePoint (-(rescueSupplyRat N0 d Ub pest f0)) n e steps with
  | none => simp [hex] at h
  | some ex =>
    simp only [hex, Option.map_some, Option.some.injEq] at h
    subst b
    have hex_mem := BallExp.enclosePoint_sound hex
    have harg : ((-(rescueSupplyRat N0 d Ub pest f0) : Rat) : ℝ) =
        -(N0 : ℝ) * ((f0 : ℝ) * (pest : ℝ) + (Ub : ℝ) * (pest : ℝ) / (d : ℝ)) := by
      rw [Rat.cast_neg, rescueSupplyRat_cast_real]
      ring
    rw [harg] at hex_mem
    unfold rescueProb
    exact Ball.sub_contains_real e BallPow.oneBall_contains_one hex_mem

theorem certifyRescueThreshold_above_sound {N0 d Ub pest f0 target : Rat} {n : Nat} {e : Int}
    {steps : List Int}
    (h : certifyRescueThreshold N0 d Ub pest f0 target n e steps = .ABOVE_THRESHOLD) :
    (target : ℝ) ≤ rescueProb (N0 : ℝ) (d : ℝ) (Ub : ℝ) (pest : ℝ) (f0 : ℝ) := by
  unfold certifyRescueThreshold at h
  cases hb : rescueProbBall N0 d Ub pest f0 n e steps with
  | none => simp [hb] at h
  | some b =>
    simp only [hb] at h
    split_ifs at h with h1 h2
    exact (Rat.cast_le.mpr h1).trans (rescueProbBall_mem hb).1

theorem certifyRescueThreshold_below_sound {N0 d Ub pest f0 target : Rat} {n : Nat} {e : Int}
    {steps : List Int}
    (h : certifyRescueThreshold N0 d Ub pest f0 target n e steps = .BELOW_THRESHOLD) :
    rescueProb (N0 : ℝ) (d : ℝ) (Ub : ℝ) (pest : ℝ) (f0 : ℝ) < (target : ℝ) := by
  unfold certifyRescueThreshold at h
  cases hb : rescueProbBall N0 d Ub pest f0 n e steps with
  | none => simp [hb] at h
  | some b =>
    simp only [hb] at h
    split_ifs at h with h1 h2
    exact lt_of_le_of_lt (rescueProbBall_mem hb).2 (Rat.cast_lt.mpr h2)

end EvolutionaryRescueSoundness

section MmqWaveSpeedSoundness

theorem mmqWaveSpeedBall_mem {D s eps : Rat} {kLog : Int} {nLog : Nat} {e : Int}
    {b : Ball.Dyadic} (h : mmqWaveSpeedBall D s eps kLog nLog e = some b) :
    (b.lower : ℝ) ≤ Rhone.Statistics.StochasticFisherKpp.mmqWaveSpeed (D : ℝ) (s : ℝ) (eps : ℝ) ∧
      Rhone.Statistics.StochasticFisherKpp.mmqWaveSpeed (D : ℝ) (s : ℝ) (eps : ℝ) ≤ (b.upper : ℝ) := by
  unfold mmqWaveSpeedBall at h
  split_ifs at h with hcond
  cases hsq : BallSqrt.sqrtPoint (D * s) e with
  | none => simp [hsq] at h
  | some sq =>
    cases hlog : BallLog.enclosePoint (1 / eps) kLog nLog e with
    | none => simp only [hsq, hlog, Option.bind_some, Option.bind_none, reduceCtorEq] at h
    | some logInv =>
      simp only [hsq, hlog, Option.bind_some] at h
      cases hdiv :
          Ball.div (Ball.mul (BallPow.powNat (piBall e) 2 e) sq e)
            (BallPow.powNat logInv 2 e) e with
      | none => simp [hdiv] at h
      | some corr =>
        simp only [hdiv, Option.map_some, Option.some.injEq] at h
        subst b
        have hsq_mem := BallSqrt.mem_sqrtPoint hsq
        have hds : ((D * s : Rat) : ℝ) = (D : ℝ) * (s : ℝ) := by push_cast; rfl
        rw [hds] at hsq_mem
        have hlog_mem := BallLog.enclosePoint_sound hlog
        have hinv : ((1 / eps : Rat) : ℝ) = 1 / (eps : ℝ) := by push_cast; rfl
        rw [hinv] at hlog_mem
        have htwo :
            (((⟨2, 0, 0⟩ : Ball.Dyadic).lower : Rat) : ℝ) ≤ 2 ∧
              2 ≤ (((⟨2, 0, 0⟩ : Ball.Dyadic).upper : Rat) : ℝ) := by
          simp [Ball.Dyadic.lower, Ball.Dyadic.upper, Ball.unit]
        have htwoSq := Ball.mul_contains_real e htwo hsq_mem
        have hpiSq := BallPow.mem_powNat 2 e (piBall_mem e)
        have hnum := Ball.mul_contains_real e hpiSq hsq_mem
        have hlogSq := BallPow.mem_powNat 2 e hlog_mem
        have hcorr := Ball.div_contains_real e hdiv hnum hlogSq
        unfold Rhone.Statistics.StochasticFisherKpp.mmqWaveSpeed
        exact Ball.sub_contains_real e htwoSq hcorr

theorem certifyMmqSpeedBounds_sound {D s eps lo hi : Rat} {kLog : Int} {nLog : Nat} {e : Int}
    (h : certifyMmqSpeedBounds D s eps lo hi kLog nLog e = true) :
    (lo : ℝ) ≤ Rhone.Statistics.StochasticFisherKpp.mmqWaveSpeed (D : ℝ) (s : ℝ) (eps : ℝ) ∧
      Rhone.Statistics.StochasticFisherKpp.mmqWaveSpeed (D : ℝ) (s : ℝ) (eps : ℝ) ≤ (hi : ℝ) := by
  unfold certifyMmqSpeedBounds at h
  cases hb : mmqWaveSpeedBall D s eps kLog nLog e with
  | none => simp [hb] at h
  | some b =>
    simp only [hb, decide_eq_true_eq] at h
    have hmem := mmqWaveSpeedBall_mem hb
    exact ⟨(Rat.cast_le.mpr h.1).trans hmem.1, hmem.2.trans (Rat.cast_le.mpr h.2)⟩

end MmqWaveSpeedSoundness

section AnytimeBettingSoundness

theorem decideCompositeBettingVerdict_reject_sound {α Δ_arg Δ_ped ε_cal : Rat}
    {b : Ball.Dyadic} {E : ℝ}
    (h : decideCompositeBettingVerdict α Δ_arg Δ_ped ε_cal b = .REJECT)
    (hE : (b.lower : ℝ) ≤ E ∧ E ≤ (b.upper : ℝ)) :
    0 ≤ (Δ_arg : ℝ) ∧ 0 ≤ (Δ_ped : ℝ) ∧ 0 ≤ (ε_cal : ℝ) ∧
      (Δ_arg : ℝ) + (Δ_ped : ℝ) + (ε_cal : ℝ) < (α : ℝ) ∧
      1 / ((α : ℝ) - ((Δ_arg : ℝ) + (Δ_ped : ℝ) + (ε_cal : ℝ))) < E := by
  unfold decideCompositeBettingVerdict compositeBudget at h
  dsimp only at h
  split_ifs at h with hcond hlt hle
  have harg : (0 : ℝ) ≤ (Δ_arg : ℝ) := Rat.cast_nonneg.mpr hcond.1
  have hped : (0 : ℝ) ≤ (Δ_ped : ℝ) := Rat.cast_nonneg.mpr hcond.2.1
  have hcal : (0 : ℝ) ≤ (ε_cal : ℝ) := Rat.cast_nonneg.mpr hcond.2.2.1
  have hsum : (Δ_arg : ℝ) + (Δ_ped : ℝ) + (ε_cal : ℝ) < (α : ℝ) := by
    exact_mod_cast hcond.2.2.2
  have hlow : 1 / ((α : ℝ) - ((Δ_arg : ℝ) + (Δ_ped : ℝ) + (ε_cal : ℝ))) < (b.lower : ℝ) := by
    exact_mod_cast hlt
  exact ⟨harg, hped, hcal, hsum, lt_of_lt_of_le hlow hE.1⟩

theorem decideCompositeBettingVerdict_safeContinue_sound {α Δ_arg Δ_ped ε_cal : Rat}
    {b : Ball.Dyadic} {E : ℝ}
    (h : decideCompositeBettingVerdict α Δ_arg Δ_ped ε_cal b = .SAFE_CONTINUE)
    (hE : (b.lower : ℝ) ≤ E ∧ E ≤ (b.upper : ℝ)) :
    (Δ_arg : ℝ) + (Δ_ped : ℝ) + (ε_cal : ℝ) < (α : ℝ) ∧
      E ≤ 1 / ((α : ℝ) - ((Δ_arg : ℝ) + (Δ_ped : ℝ) + (ε_cal : ℝ))) := by
  unfold decideCompositeBettingVerdict compositeBudget at h
  dsimp only at h
  split_ifs at h with hcond hlt hle
  have hsum : (Δ_arg : ℝ) + (Δ_ped : ℝ) + (ε_cal : ℝ) < (α : ℝ) := by
    exact_mod_cast hcond.2.2.2
  have hup : (b.upper : ℝ) ≤ 1 / ((α : ℝ) - ((Δ_arg : ℝ) + (Δ_ped : ℝ) + (ε_cal : ℝ))) := by
    exact_mod_cast hle
  exact ⟨hsum, hE.2.trans hup⟩

theorem anytimeBettingCertifyBall_sound {α Δ_arg Δ_ped ε_cal : Rat} {e : Int}
    {steps : Array (Rat × Ball.Dyadic)} {zs : List ℝ}
    (h : anytimeBettingCertifyBall α Δ_arg Δ_ped ε_cal e steps = .REJECT)
    (hz : List.Forall₂ (fun p v => (p.2.lower : ℝ) ≤ v ∧ v ≤ (p.2.upper : ℝ)) steps.toList zs) :
    (Δ_arg : ℝ) + (Δ_ped : ℝ) + (ε_cal : ℝ) < (α : ℝ) ∧
      1 / ((α : ℝ) - ((Δ_arg : ℝ) + (Δ_ped : ℝ) + (ε_cal : ℝ))) <
        (List.zipWith (fun p v => 1 + (p.1 : ℝ) * v) steps.toList zs).prod := by
  unfold anytimeBettingCertifyBall at h
  split_ifs at h with hguard
  have hres := decideCompositeBettingVerdict_reject_sound h
    (Rhone.Computation.Ball.EValueCertifier.evalBettingWealthBall_contains_real e hz)
  exact ⟨hres.2.2.2.1, hres.2.2.2.2⟩

theorem anytimeBettingCertifyBall_safeContinue_sound {α Δ_arg Δ_ped ε_cal : Rat} {e : Int}
    {steps : Array (Rat × Ball.Dyadic)} {zs : List ℝ}
    (h : anytimeBettingCertifyBall α Δ_arg Δ_ped ε_cal e steps = .SAFE_CONTINUE)
    (hz : List.Forall₂ (fun p v => (p.2.lower : ℝ) ≤ v ∧ v ≤ (p.2.upper : ℝ)) steps.toList zs) :
    (Δ_arg : ℝ) + (Δ_ped : ℝ) + (ε_cal : ℝ) < (α : ℝ) ∧
      (List.zipWith (fun p v => 1 + (p.1 : ℝ) * v) steps.toList zs).prod ≤
        1 / ((α : ℝ) - ((Δ_arg : ℝ) + (Δ_ped : ℝ) + (ε_cal : ℝ))) := by
  unfold anytimeBettingCertifyBall at h
  split_ifs at h with hguard
  exact decideCompositeBettingVerdict_safeContinue_sound h
    (Rhone.Computation.Ball.EValueCertifier.evalBettingWealthBall_contains_real e hz)

theorem anytimeBettingCertify_sound {α Δ_arg Δ_ped ε_cal lam : Rat} {e : Int}
    {scores : Array Rat}
    (h : anytimeBettingCertify α Δ_arg Δ_ped ε_cal lam e scores = .REJECT) :
    (Δ_arg : ℝ) + (Δ_ped : ℝ) + (ε_cal : ℝ) < (α : ℝ) ∧
      1 / ((α : ℝ) - ((Δ_arg : ℝ) + (Δ_ped : ℝ) + (ε_cal : ℝ))) <
        (scores.toList.map fun (z : Rat) => 1 + (lam : ℝ) * (z : ℝ)).prod := by
  unfold anytimeBettingCertify at h
  split_ifs at h with hguard
  have hres := decideCompositeBettingVerdict_reject_sound h
    (Rhone.Computation.Ball.EValueCertifier.evalScoreBettingBall_contains_real lam scores e)
  exact ⟨hres.2.2.2.1, hres.2.2.2.2⟩

theorem anytimeBettingCertify_safeContinue_sound {α Δ_arg Δ_ped ε_cal lam : Rat} {e : Int}
    {scores : Array Rat}
    (h : anytimeBettingCertify α Δ_arg Δ_ped ε_cal lam e scores = .SAFE_CONTINUE) :
    (Δ_arg : ℝ) + (Δ_ped : ℝ) + (ε_cal : ℝ) < (α : ℝ) ∧
      (scores.toList.map fun (z : Rat) => 1 + (lam : ℝ) * (z : ℝ)).prod ≤
        1 / ((α : ℝ) - ((Δ_arg : ℝ) + (Δ_ped : ℝ) + (ε_cal : ℝ))) := by
  unfold anytimeBettingCertify at h
  split_ifs at h with hguard
  exact decideCompositeBettingVerdict_safeContinue_sound h
    (Rhone.Computation.Ball.EValueCertifier.evalScoreBettingBall_contains_real lam scores e)

noncomputable def bettingRunningMaxReal (lam : ℝ) (scores : List Rat) : ℝ :=
  (scores.foldl (fun st z => let w := st.1 * (1 + lam * (z : ℝ)); (w, max st.2 w)) (1, 1)).2

private theorem foldl_runningMax_contains_real (lam : Rat) (e : Int) :
    ∀ (scores : List Rat) {accW accM : Ball.Dyadic} {w m : ℝ},
      ((accW.lower : ℝ) ≤ w ∧ w ≤ (accW.upper : ℝ)) →
      ((accM.lower : ℝ) ≤ m ∧ m ≤ (accM.upper : ℝ)) →
      let resB := scores.foldl (fun st z =>
        let step := Ball.roundBounds (1 + lam * z) (1 + lam * z) e
        let w' := Ball.mul st.1 step e
        let mx := Ball.roundBounds (max st.2.lower w'.lower) (max st.2.upper w'.upper) e
        (w', mx)) (accW, accM)
      let resR := scores.foldl (fun st z =>
        let w' := st.1 * (1 + (lam : ℝ) * (z : ℝ))
        (w', max st.2 w')) (w, m)
      ((resB.1.lower : ℝ) ≤ resR.1 ∧ resR.1 ≤ (resB.1.upper : ℝ)) ∧
        ((resB.2.lower : ℝ) ≤ resR.2 ∧ resR.2 ≤ (resB.2.upper : ℝ))
  | [], _, _, _, _, hw, hm => ⟨hw, hm⟩
  | z :: rest, accW, accM, w, m, hw, hm => by
    have hcast : ((1 + lam * z : Rat) : ℝ) = 1 + (lam : ℝ) * (z : ℝ) := by
      push_cast
      rfl
    have hstep :
        ((Ball.roundBounds (1 + lam * z) (1 + lam * z) e).lower : ℝ) ≤
          1 + (lam : ℝ) * (z : ℝ) ∧
        1 + (lam : ℝ) * (z : ℝ) ≤
          ((Ball.roundBounds (1 + lam * z) (1 + lam * z) e).upper : ℝ) := by
      rw [← hcast]
      exact Ball.roundBounds_contains_real e ⟨le_rfl, le_rfl⟩
    let wB := Ball.mul accW (Ball.roundBounds (1 + lam * z) (1 + lam * z) e) e
    have hw' : (wB.lower : ℝ) ≤ w * (1 + (lam : ℝ) * (z : ℝ)) ∧
        w * (1 + (lam : ℝ) * (z : ℝ)) ≤ (wB.upper : ℝ) :=
      Ball.mul_contains_real e hw hstep
    have hm' :
        ((Ball.roundBounds (max accM.lower wB.lower) (max accM.upper wB.upper) e).lower : ℝ) ≤
          max m (w * (1 + (lam : ℝ) * (z : ℝ))) ∧
        max m (w * (1 + (lam : ℝ) * (z : ℝ))) ≤
          ((Ball.roundBounds (max accM.lower wB.lower) (max accM.upper wB.upper) e).upper : ℝ) := by
      apply Ball.roundBounds_contains_real e
      push_cast
      exact ⟨max_le_max hm.1 hw'.1, max_le_max hm.2 hw'.2⟩
    exact foldl_runningMax_contains_real lam e rest hw' hm'

theorem evalBettingRunningMaxBall_mem (lam : Rat) (scores : Array Rat) (e : Int) :
    ((evalBettingRunningMaxBall lam scores e).lower : ℝ) ≤
      bettingRunningMaxReal (lam : ℝ) scores.toList ∧
      bettingRunningMaxReal (lam : ℝ) scores.toList ≤
        ((evalBettingRunningMaxBall lam scores e).upper : ℝ) := by
  unfold evalBettingRunningMaxBall bettingRunningMaxReal
  rw [← Array.foldl_toList]
  exact (foldl_runningMax_contains_real lam e scores.toList
    BallPow.oneBall_contains_one BallPow.oneBall_contains_one).2

theorem anytimeRunningMaxCertify_sound {α Δ_arg Δ_ped ε_cal lam : Rat} {e : Int}
    {scores : Array Rat}
    (h : anytimeRunningMaxCertify α Δ_arg Δ_ped ε_cal lam e scores = .REJECT) :
    (Δ_arg : ℝ) + (Δ_ped : ℝ) + (ε_cal : ℝ) < (α : ℝ) ∧
      1 / ((α : ℝ) - ((Δ_arg : ℝ) + (Δ_ped : ℝ) + (ε_cal : ℝ))) <
        bettingRunningMaxReal (lam : ℝ) scores.toList := by
  unfold anytimeRunningMaxCertify at h
  split_ifs at h with hguard
  have hres := decideCompositeBettingVerdict_reject_sound h
    (evalBettingRunningMaxBall_mem lam scores e)
  exact ⟨hres.2.2.2.1, hres.2.2.2.2⟩

theorem anytimeRunningMaxCertify_safeContinue_sound {α Δ_arg Δ_ped ε_cal lam : Rat} {e : Int}
    {scores : Array Rat}
    (h : anytimeRunningMaxCertify α Δ_arg Δ_ped ε_cal lam e scores = .SAFE_CONTINUE) :
    (Δ_arg : ℝ) + (Δ_ped : ℝ) + (ε_cal : ℝ) < (α : ℝ) ∧
      bettingRunningMaxReal (lam : ℝ) scores.toList ≤
        1 / ((α : ℝ) - ((Δ_arg : ℝ) + (Δ_ped : ℝ) + (ε_cal : ℝ))) := by
  unfold anytimeRunningMaxCertify at h
  split_ifs at h with hguard
  exact decideCompositeBettingVerdict_safeContinue_sound h
    (evalBettingRunningMaxBall_mem lam scores e)

private lemma foldl_runningMax_ge_iff (lam : ℝ) :
    ∀ (scores : List Rat) (w m thresh : ℝ),
      thresh ≤ (scores.foldl (fun st z =>
        let w' := st.1 * (1 + lam * (z : ℝ))
        (w', max st.2 w')) (w, m)).2 ↔
      thresh ≤ m ∨ ∃ t, 1 ≤ t ∧ t ≤ scores.length ∧
        thresh ≤ w * ((scores.take t).map fun (z : Rat) => 1 + lam * (z : ℝ)).prod
  | [], w, m, thresh => by
    simp
  | z :: rest, w, m, thresh => by
    set f : ℝ := 1 + lam * (z : ℝ)
    change thresh ≤ (rest.foldl (fun st z' =>
        let w' := st.1 * (1 + lam * (z' : ℝ))
        (w', max st.2 w')) (w * f, max m (w * f))).2 ↔ _
    rw [foldl_runningMax_ge_iff lam rest (w * f) (max m (w * f)) thresh, le_max_iff]
    constructor
    · rintro ((hm | hf) | ⟨t', ht1, htl, ht⟩)
      · exact Or.inl hm
      · refine Or.inr ⟨1, le_rfl, Nat.succ_le_succ (Nat.zero_le _), ?_⟩
        simpa [f] using hf
      · refine Or.inr ⟨t' + 1, Nat.succ_le_succ (Nat.zero_le _), Nat.succ_le_succ htl, ?_⟩
        simpa [f, mul_assoc] using ht
    · rintro (hm | ⟨t, ht1, htl, ht⟩)
      · exact Or.inl (Or.inl hm)
      · cases t with
        | zero => exact absurd ht1 (by decide)
        | succ t' =>
          cases t' with
          | zero =>
            refine Or.inl (Or.inr ?_)
            simpa [f] using ht
          | succ t'' =>
            refine Or.inr ⟨t'' + 1, Nat.succ_le_succ (Nat.zero_le _),
              Nat.le_of_succ_le_succ htl, ?_⟩
            simpa [f, mul_assoc] using ht

theorem bettingRunningMaxReal_ge_iff_exists_prefix (lam : ℝ) (scores : List Rat) (thresh : ℝ) :
    thresh ≤ bettingRunningMaxReal lam scores ↔
      ∃ t ≤ scores.length,
        thresh ≤ ((scores.take t).map fun (z : Rat) => 1 + lam * (z : ℝ)).prod := by
  unfold bettingRunningMaxReal
  rw [foldl_runningMax_ge_iff lam scores 1 1 thresh]
  constructor
  · rintro (h1 | ⟨t, _, htl, ht⟩)
    · refine ⟨0, Nat.zero_le _, ?_⟩
      simpa using h1
    · refine ⟨t, htl, ?_⟩
      simpa using ht
  · rintro ⟨t, htl, ht⟩
    cases t with
    | zero =>
      left
      simpa using ht
    | succ t' =>
      right
      refine ⟨t' + 1, Nat.succ_le_succ (Nat.zero_le _), htl, ?_⟩
      simpa using ht

private lemma list_prod_map_range (f : ℕ → ℝ) :
    ∀ t : ℕ, ((List.range t).map f).prod = ∏ k ∈ Finset.range t, f k
  | 0 => by simp
  | t + 1 => by
    rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, list_prod_map_range f t, Finset.prod_range_succ]

private lemma prefix_prod_ofFn_eq_bettingProcess {S : Type*} (zScore : S → Rat) (lam : Rat)
    (K_eff : ℕ) (ω : ℕ → S) {t : ℕ} (ht : t ≤ K_eff) :
    (((Array.ofFn (fun i : Fin K_eff => zScore (ω i.val))).toList.take t).map
      fun (z : Rat) => 1 + (lam : ℝ) * (z : ℝ)).prod =
    bettingProcess (fun s => (zScore s : ℝ)) (lam : ℝ) t ω := by
  have hlist :
      ((Array.ofFn (fun i : Fin K_eff => zScore (ω i.val))).toList.take t).map
        (fun (z : Rat) => 1 + (lam : ℝ) * (z : ℝ)) =
      (List.range t).map (fun k => 1 + (lam : ℝ) * (zScore (ω k) : ℝ)) := by
    apply List.ext_getElem
    · simp [Array.toList_ofFn, Nat.min_eq_left ht]
    · intro k hk1 hk2
      simp only [List.getElem_map, List.getElem_take, Array.toList_ofFn, List.getElem_ofFn,
        List.getElem_range]
  rw [hlist, list_prod_map_range]
  rfl

theorem probability_iid_eq_iidStreamMeasure_prefix {S : Type*} [Fintype S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (Q : Law S) (K_eff : ℕ) (A : (Fin K_eff → S) → Prop) :
    probability (iid Q K_eff) A =
      (iidStreamMeasure Q).real {ω : ℕ → S | A (fun i : Fin K_eff => ω i.val)} := by
  classical
  let proj : (ℕ → S) → (Fin K_eff → S) := fun ω i => ω i.val
  have hsingle : ∀ x : Fin K_eff → S,
      iidStreamMeasure Q (proj ⁻¹' {x}) = ENNReal.ofReal ((iid Q K_eff).mass x) := by
    intro x
    let t : ℕ → Set S := fun k => if h : k < K_eff then {x ⟨k, h⟩} else Set.univ
    have hpre : proj ⁻¹' {x} = Set.pi (Finset.range K_eff : Set ℕ) t := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Finset.mem_coe,
        Finset.mem_range, proj, t]
      constructor
      · intro hω k hk
        rw [dite_eq_left hk]
        exact congrFun hω ⟨k, hk⟩
      · intro hω
        funext i
        have hi := hω i.val i.isLt
        simpa only [dite_eq_left i.isLt, Set.mem_singleton_iff] using hi
    rw [hpre]
    unfold iidStreamMeasure
    rw [Measure.infinitePi_pi (fun _ : ℕ => lawToMeasure Q)
      (fun k _ => DiscreteMeasurableSpace.forall_measurableSet _)]
    have hprod :
        ∏ k ∈ Finset.range K_eff, lawToMeasure Q (t k) =
          ∏ i : Fin K_eff, ENNReal.ofReal (Q.mass (x i)) := by
      rw [← Fin.prod_univ_eq_prod_range (fun k => lawToMeasure Q (t k)) K_eff]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [t, dite_eq_left i.isLt]
      exact lawToMeasure_apply_singleton Q (x i)
    rw [hprod, ← ENNReal.ofReal_prod_of_nonneg (fun i _ => Q.nonneg (x i))]
    rfl
  let F : Finset (Fin K_eff → S) := Finset.univ.filter A
  have hunion : {ω : ℕ → S | A (proj ω)} = ⋃ x ∈ F, proj ⁻¹' {x} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_preimage, Set.mem_singleton_iff, F]
    exact ⟨fun hA => ⟨proj ω, hA, rfl⟩, fun ⟨_, hA, hx⟩ => hx ▸ hA⟩
  have hdisj : Set.PairwiseDisjoint (F : Set (Fin K_eff → S)) (fun x => proj ⁻¹' {x}) := by
    intro x _ y _ hxy
    exact (Set.disjoint_singleton.mpr hxy).preimage proj
  have hmeas_proj : Measurable proj := measurable_pi_iff.mpr fun i => measurable_pi_apply i.val
  have hmeas_set : ∀ x ∈ F, MeasurableSet (proj ⁻¹' {x}) :=
    fun _ _ => hmeas_proj (DiscreteMeasurableSpace.forall_measurableSet _)
  have hmeas : iidStreamMeasure Q {ω : ℕ → S | A (proj ω)} =
      ENNReal.ofReal (probability (iid Q K_eff) A) := by
    rw [hunion, measure_biUnion_finset hdisj hmeas_set]
    simp_rw [hsingle]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => (iid Q K_eff).nonneg x)]
    congr 1
    unfold probability
    rw [Finset.sum_filter]
  have hnn : 0 ≤ probability (iid Q K_eff) A := by
    unfold probability
    refine Finset.sum_nonneg fun x _ => ?_
    split_ifs
    · exact (iid Q K_eff).nonneg x
    · exact le_rfl
  change probability (iid Q K_eff) A = (iidStreamMeasure Q).real {ω : ℕ → S | A (proj ω)}
  rw [Measure.real, hmeas, ENNReal.toReal_ofReal hnn]

theorem finite_horizon_runningMax_ville {S : Type*} [Fintype S]
    (Q : Law S) (K_eff : ℕ) (zScore : S → Rat) (lam : Rat)
    (hnonneg : ∀ s, 0 ≤ 1 + (lam : ℝ) * (zScore s : ℝ))
    (hdrift : (lam : ℝ) * rejection Q (fun s => (zScore s : ℝ)) ≤ 0)
    {β : ℝ} (hβ : 0 < β) :
    probability (iid Q K_eff)
      (fun x => 1 / β ≤ bettingRunningMaxReal (lam : ℝ)
        (Array.ofFn (fun i : Fin K_eff => zScore (x i))).toList) ≤ β := by
  let _ : MeasurableSpace S := ⊤
  have _ : DiscreteMeasurableSpace S := ⟨fun _ => trivial⟩
  rw [probability_iid_eq_iidStreamMeasure_prefix Q K_eff]
  let M := bettingProcess_testSupermartingale Q (fun s => (zScore s : ℝ)) (lam : ℝ)
    hnonneg hdrift
  have hset :
      {ω : ℕ → S | 1 / β ≤ bettingRunningMaxReal (lam : ℝ)
        (Array.ofFn (fun i : Fin K_eff => zScore (ω i.val))).toList} =
      {ω : ℕ → S | ∃ t ≤ K_eff, 1 / β ≤ M.process t ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [bettingRunningMaxReal_ge_iff_exists_prefix]
    have hlen : (Array.ofFn (fun i : Fin K_eff => zScore (ω i.val))).toList.length = K_eff := by
      simp [Array.toList_ofFn]
    rw [hlen]
    constructor
    · rintro ⟨t, ht, hge⟩
      refine ⟨t, ht, ?_⟩
      simpa only [M, bettingProcess_testSupermartingale,
        prefix_prod_ofFn_eq_bettingProcess zScore lam K_eff ω ht] using hge
    · rintro ⟨t, ht, hge⟩
      refine ⟨t, ht, ?_⟩
      simpa only [M, bettingProcess_testSupermartingale,
        prefix_prod_ofFn_eq_bettingProcess zScore lam K_eff ω ht] using hge
  rw [hset]
  exact M.finite_horizon_ville K_eff hβ

theorem anytimeBettingCertify_composite_typeI_le_alpha {X : Type*} [Fintype X]
    (P Q : Law X) (α Δ_arg Δ_ped ε_cal lam : Rat) (e : Int) (scores : X → Array Rat)
    (hnonneg : ∀ x, 0 ≤ ((scores x).toList.map fun (z : Rat) => 1 + (lam : ℝ) * (z : ℝ)).prod)
    (hQ : rejection Q
      (fun x => ((scores x).toList.map fun (z : Rat) => 1 + (lam : ℝ) * (z : ℝ)).prod) ≤ 1)
    (hα : 0 ≤ α)
    (hTV : totalVariation P Q ≤ (Δ_arg : ℝ) + (Δ_ped : ℝ) + (ε_cal : ℝ)) :
    probability P
      (fun x => anytimeBettingCertify α Δ_arg Δ_ped ε_cal lam e (scores x) = .REJECT) ≤
      (α : ℝ) := by
  by_cases hδα : (Δ_arg : ℝ) + (Δ_ped : ℝ) + (ε_cal : ℝ) < (α : ℝ)
  · have hsub :
        ∀ x, anytimeBettingCertify α Δ_arg Δ_ped ε_cal lam e (scores x) = .REJECT →
          1 / ((α : ℝ) - ((Δ_arg : ℝ) + (Δ_ped : ℝ) + (ε_cal : ℝ))) ≤
            ((scores x).toList.map fun (z : Rat) => 1 + (lam : ℝ) * (z : ℝ)).prod := by
      intro x hx
      exact le_of_lt (anytimeBettingCertify_sound hx).2
    exact (probability_mono P hsub).trans
      (dependence_inflated_evalue_soundness P Q
        (fun x => ((scores x).toList.map fun (z : Rat) => 1 + (lam : ℝ) * (z : ℝ)).prod)
        hnonneg hQ hδα hTV)
  · have hzero :
        probability P
          (fun x => anytimeBettingCertify α Δ_arg Δ_ped ε_cal lam e (scores x) = .REJECT) = 0 := by
      classical
      unfold probability
      apply Finset.sum_eq_zero
      intro x _
      have hfalse : anytimeBettingCertify α Δ_arg Δ_ped ε_cal lam e (scores x) ≠ .REJECT :=
        fun hx => hδα (anytimeBettingCertify_sound hx).1
      simp [hfalse]
    rw [hzero]
    exact Rat.cast_nonneg.mpr hα

theorem anytimeRunningMaxCertify_composite_typeI_le_alpha {S : Type*} [Fintype S] {K_eff : ℕ}
    (P : Law (Fin K_eff → S)) (Q : Law S) (zScore : S → Rat)
    (α Δ_arg Δ_ped ε_cal lam : Rat) (e : Int)
    (hnonneg : ∀ s, 0 ≤ 1 + (lam : ℝ) * (zScore s : ℝ))
    (hdrift : (lam : ℝ) * rejection Q (fun s => (zScore s : ℝ)) ≤ 0)
    (hα : 0 ≤ α)
    (hTV : totalVariation P (iid Q K_eff) ≤ (Δ_arg : ℝ) + (Δ_ped : ℝ) + (ε_cal : ℝ)) :
    probability P
      (fun x => anytimeRunningMaxCertify α Δ_arg Δ_ped ε_cal lam e
        (Array.ofFn (fun i : Fin K_eff => zScore (x i))) = .REJECT) ≤ (α : ℝ) := by
  by_cases hδα : (Δ_arg : ℝ) + (Δ_ped : ℝ) + (ε_cal : ℝ) < (α : ℝ)
  · set Δ : ℝ := (Δ_arg : ℝ) + (Δ_ped : ℝ) + (ε_cal : ℝ)
    set β : ℝ := (α : ℝ) - Δ
    have hβ : 0 < β := sub_pos.mpr hδα
    let A : (Fin K_eff → S) → Prop :=
      fun x => 1 / β ≤ bettingRunningMaxReal (lam : ℝ)
        (Array.ofFn (fun i : Fin K_eff => zScore (x i))).toList
    have hsub :
        ∀ x, anytimeRunningMaxCertify α Δ_arg Δ_ped ε_cal lam e
            (Array.ofFn (fun i : Fin K_eff => zScore (x i))) = .REJECT → A x := by
      intro x hx
      exact le_of_lt (anytimeRunningMaxCertify_sound hx).2
    have hville : probability (iid Q K_eff) A ≤ β :=
      finite_horizon_runningMax_ville Q K_eff zScore lam hnonneg hdrift hβ
    classical
    let φ : (Fin K_eff → S) → ℝ := fun x => if A x then 1 else 0
    have hprob_eq : ∀ (R : Law (Fin K_eff → S)), probability R A = rejection R φ := by
      intro R
      unfold probability rejection
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [φ]
      by_cases hA : A x <;> simp [hA]
    have hind : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1 := by
      intro x
      dsimp only [φ]
      split_ifs <;> norm_num
    have htr : probability P A ≤ β + Δ := by
      rw [hprob_eq P]
      rw [hprob_eq (iid Q K_eff)] at hville
      exact size_transfer P (iid Q K_eff) φ hind hville hTV
    have hle : probability P A ≤ (α : ℝ) := by
      dsimp only [β] at htr
      linarith
    exact (probability_mono P hsub).trans hle
  · have hzero :
        probability P
          (fun x => anytimeRunningMaxCertify α Δ_arg Δ_ped ε_cal lam e
            (Array.ofFn (fun i : Fin K_eff => zScore (x i))) = .REJECT) = 0 := by
      classical
      unfold probability
      apply Finset.sum_eq_zero
      intro x _
      have hfalse : anytimeRunningMaxCertify α Δ_arg Δ_ped ε_cal lam e
          (Array.ofFn (fun i : Fin K_eff => zScore (x i))) ≠ .REJECT :=
        fun hx => hδα (anytimeRunningMaxCertify_sound hx).1
      simp [hfalse]
    rw [hzero]
    exact Rat.cast_nonneg.mpr hα

private theorem tv_triangle {X : Type*} [Fintype X] (P Q R : Law X) :
    totalVariation P R ≤ totalVariation P Q + totalVariation Q R := by
  unfold totalVariation
  have hsum : ∑ x : X, |P.mass x - R.mass x| ≤
      (∑ x : X, |P.mass x - Q.mass x|) + ∑ x : X, |Q.mass x - R.mass x| := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun x _ => abs_sub_le (P.mass x) (Q.mass x) (R.mass x)
  linarith

theorem totalVariation_iid_le_mul {S : Type*} [Fintype S] (P Q : Law S) (K : ℕ) :
    totalVariation (iid P K) (iid Q K) ≤ (K : ℝ) * totalVariation P Q := by
  induction K with
  | zero =>
    unfold totalVariation iid
    simp
  | succ K ih =>
    have hsplit :
        ∑ x : Fin (K + 1) → S, |(iid P (K + 1)).mass x - (iid Q (K + 1)).mass x| =
          ∑ p : S × (Fin K → S),
            |P.mass p.1 * (iid P K).mass p.2 - Q.mass p.1 * (iid Q K).mass p.2| := by
      refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (K + 1) => S)).symm _ _ fun x => ?_
      change |∏ i : Fin (K + 1), P.mass (x i) - ∏ i : Fin (K + 1), Q.mass (x i)| =
        |P.mass (x 0) * (∏ i : Fin K, P.mass (x i.succ)) -
          Q.mass (x 0) * (∏ i : Fin K, Q.mass (x i.succ))|
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have hbound :
        ∑ p : S × (Fin K → S),
            |P.mass p.1 * (iid P K).mass p.2 - Q.mass p.1 * (iid Q K).mass p.2| ≤
          (∑ s : S, |P.mass s - Q.mass s|) +
            ∑ y : Fin K → S, |(iid P K).mass y - (iid Q K).mass y| := by
      calc
        ∑ p : S × (Fin K → S),
            |P.mass p.1 * (iid P K).mass p.2 - Q.mass p.1 * (iid Q K).mass p.2|
          ≤ ∑ p : S × (Fin K → S),
              (|P.mass p.1 - Q.mass p.1| * (iid P K).mass p.2 +
                Q.mass p.1 * |(iid P K).mass p.2 - (iid Q K).mass p.2|) := by
            refine Finset.sum_le_sum fun p _ => ?_
            have hid : P.mass p.1 * (iid P K).mass p.2 - Q.mass p.1 * (iid Q K).mass p.2 =
                (P.mass p.1 - Q.mass p.1) * (iid P K).mass p.2 +
                  Q.mass p.1 * ((iid P K).mass p.2 - (iid Q K).mass p.2) := by ring
            rw [hid]
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_mul, abs_of_nonneg ((iid P K).nonneg p.2),
              abs_of_nonneg (Q.nonneg p.1)]
        _ = (∑ p : S × (Fin K → S), |P.mass p.1 - Q.mass p.1| * (iid P K).mass p.2) +
              ∑ p : S × (Fin K → S), Q.mass p.1 * |(iid P K).mass p.2 - (iid Q K).mass p.2| :=
            Finset.sum_add_distrib
        _ = (∑ s : S, |P.mass s - Q.mass s|) * (∑ y : Fin K → S, (iid P K).mass y) +
              (∑ s : S, Q.mass s) * (∑ y : Fin K → S, |(iid P K).mass y - (iid Q K).mass y|) := by
            rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
            congr 1
            · simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
            · simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        _ = (∑ s : S, |P.mass s - Q.mass s|) +
              ∑ y : Fin K → S, |(iid P K).mass y - (iid Q K).mass y| := by
            rw [(iid P K).total, Q.total, mul_one, one_mul]
    have hstep : totalVariation (iid P (K + 1)) (iid Q (K + 1)) ≤
        totalVariation P Q + totalVariation (iid P K) (iid Q K) := by
      unfold totalVariation
      rw [hsplit]
      linarith
    push_cast
    linarith

theorem anytimeBettingCertify_arg_composite_sound {S : Type*} [Fintype S] {m K_eff : Nat}
    (P : Law (Fin (m * K_eff) → S)) (π_ped : Law S) (P_ref : Law (Fin K_eff → S)) (r : Fin m)
    {C ρ Δx Δ_arg Δ_ped ε_cal α lam : Rat} {eArg eBet : Int}
    (scores : (Fin K_eff → S) → Array Rat)
    (hStride : argStrideCertifiedBall C ρ Δx Δ_arg m K_eff eArg = true)
    (hMix : HasAlgebraicSeqMixing P (C : ℝ) (ρ : ℝ) (Δx : ℝ))
    (hMarg : ∀ i : Fin (m * K_eff), coordMarginal P i = π_ped)
    (hPedCal : totalVariation (iid π_ped K_eff) P_ref ≤ (Δ_ped : ℝ) + (ε_cal : ℝ))
    (hnonneg : ∀ x, 0 ≤ ((scores x).toList.map fun (z : Rat) => 1 + (lam : ℝ) * (z : ℝ)).prod)
    (hQ : rejection P_ref
      (fun x => ((scores x).toList.map fun (z : Rat) => 1 + (lam : ℝ) * (z : ℝ)).prod) ≤ 1)
    (hα : 0 ≤ α) :
    probability (subchainLaw P r)
      (fun x => anytimeBettingCertify α Δ_arg Δ_ped ε_cal lam eBet (scores x) = .REJECT) ≤
      (α : ℝ) := by
  have hArg : totalVariation (subchainLaw P r) (iid π_ped K_eff) ≤ (Δ_arg : ℝ) :=
    argStrideCertifiedBall_tv_control P π_ped hStride hMix hMarg r
  have hTV : totalVariation (subchainLaw P r) P_ref ≤
      (Δ_arg : ℝ) + (Δ_ped : ℝ) + (ε_cal : ℝ) := by
    have htri := tv_triangle (subchainLaw P r) (iid π_ped K_eff) P_ref
    linarith
  exact anytimeBettingCertify_composite_typeI_le_alpha (subchainLaw P r) P_ref
    α Δ_arg Δ_ped ε_cal lam eBet scores hnonneg hQ hα hTV

theorem anytimeRunningMaxCertify_arg_composite_sound {S : Type*} [Fintype S] {m K_eff : Nat}
    (P : Law (Fin (m * K_eff) → S)) (π_ped Q_null : Law S) (r : Fin m)
    {C ρ Δx Δ_arg Δ_ped ε_cal α lam : Rat} {eArg eBet : Int}
    (zScore : S → Rat)
    (hStride : argStrideCertifiedBall C ρ Δx Δ_arg m K_eff eArg = true)
    (hMix : HasAlgebraicSeqMixing P (C : ℝ) (ρ : ℝ) (Δx : ℝ))
    (hMarg : ∀ i : Fin (m * K_eff), coordMarginal P i = π_ped)
    (hPedCal : totalVariation (iid π_ped K_eff) (iid Q_null K_eff) ≤ (Δ_ped : ℝ) + (ε_cal : ℝ))
    (hnonneg : ∀ s, 0 ≤ 1 + (lam : ℝ) * (zScore s : ℝ))
    (hdrift : (lam : ℝ) * rejection Q_null (fun s => (zScore s : ℝ)) ≤ 0)
    (hα : 0 ≤ α) :
    probability (subchainLaw P r)
      (fun x => anytimeRunningMaxCertify α Δ_arg Δ_ped ε_cal lam eBet
        (Array.ofFn (fun i : Fin K_eff => zScore (x i))) = .REJECT) ≤ (α : ℝ) := by
  have hArg : totalVariation (subchainLaw P r) (iid π_ped K_eff) ≤ (Δ_arg : ℝ) :=
    argStrideCertifiedBall_tv_control P π_ped hStride hMix hMarg r
  have hTV : totalVariation (subchainLaw P r) (iid Q_null K_eff) ≤
      (Δ_arg : ℝ) + (Δ_ped : ℝ) + (ε_cal : ℝ) := by
    have htri := tv_triangle (subchainLaw P r) (iid π_ped K_eff) (iid Q_null K_eff)
    linarith
  exact anytimeRunningMaxCertify_composite_typeI_le_alpha (subchainLaw P r) Q_null zScore
    α Δ_arg Δ_ped ε_cal lam eBet hnonneg hdrift hα hTV

theorem anytimeRunningMaxCertify_forecast_calibrated_sound {K m K_eff : Nat}
    (P : Law (Fin (m * K_eff) → Fin K)) (π_ped : Law (Fin K)) (r : Fin m)
    (x : Fin K → ℝ) (hx0 : ∀ k, 0 ≤ x k) (hx1 : ∑ k, x k = 1)
    (f fHat : Fin K → ℝ) {dt epsF : ℝ}
    {C ρ Δx Δ_arg Δ_ped ε_cal α lam : Rat} {eArg eBet : Int}
    (zScore : Fin K → Rat)
    (hStride : argStrideCertifiedBall C ρ Δx Δ_arg m K_eff eArg = true)
    (hMix : HasAlgebraicSeqMixing P (C : ℝ) (ρ : ℝ) (Δx : ℝ))
    (hMarg : ∀ i : Fin (m * K_eff), coordMarginal P i = π_ped)
    (hPed : totalVariation (iid π_ped K_eff)
      (iid (Rhone.Statistics.EvolutionaryForecasting.forecastLaw x hx0 hx1 f dt) K_eff) ≤ (Δ_ped : ℝ))
    (hdt : 0 ≤ dt) (heps : 0 ≤ epsF)
    (herr : ∀ k, |f k - fHat k| ≤ epsF)
    (hCal : (K_eff : ℝ) * (epsF * dt / 2) ≤ (ε_cal : ℝ))
    (hnonneg : ∀ k, 0 ≤ 1 + (lam : ℝ) * (zScore k : ℝ))
    (hdrift : (lam : ℝ) *
      rejection (Rhone.Statistics.EvolutionaryForecasting.forecastLaw x hx0 hx1 fHat dt)
        (fun k => (zScore k : ℝ)) ≤ 0)
    (hα : 0 ≤ α) :
    probability (subchainLaw P r)
      (fun obs => anytimeRunningMaxCertify α Δ_arg Δ_ped ε_cal lam eBet
        (Array.ofFn (fun i : Fin K_eff => zScore (obs i))) = .REJECT) ≤ (α : ℝ) := by
  have htv_step :
      totalVariation (Rhone.Statistics.EvolutionaryForecasting.forecastLaw x hx0 hx1 f dt)
        (Rhone.Statistics.EvolutionaryForecasting.forecastLaw x hx0 hx1 fHat dt) ≤ epsF * dt / 2 :=
    Rhone.Statistics.EvolutionaryForecasting.tv_forecastFreq_le_half_of_fitness_err hx0 hx1 f fHat hdt heps herr
  have htv_iid :
      totalVariation (iid (Rhone.Statistics.EvolutionaryForecasting.forecastLaw x hx0 hx1 f dt) K_eff)
        (iid (Rhone.Statistics.EvolutionaryForecasting.forecastLaw x hx0 hx1 fHat dt) K_eff) ≤ (ε_cal : ℝ) := by
    refine (totalVariation_iid_le_mul _ _ K_eff).trans ?_
    exact (mul_le_mul_of_nonneg_left htv_step (Nat.cast_nonneg K_eff)).trans hCal
  have hPedCal :
      totalVariation (iid π_ped K_eff)
        (iid (Rhone.Statistics.EvolutionaryForecasting.forecastLaw x hx0 hx1 fHat dt) K_eff) ≤
        (Δ_ped : ℝ) + (ε_cal : ℝ) := by
    have htri := tv_triangle (iid π_ped K_eff)
      (iid (Rhone.Statistics.EvolutionaryForecasting.forecastLaw x hx0 hx1 f dt) K_eff)
      (iid (Rhone.Statistics.EvolutionaryForecasting.forecastLaw x hx0 hx1 fHat dt) K_eff)
    linarith
  exact anytimeRunningMaxCertify_arg_composite_sound P π_ped
    (Rhone.Statistics.EvolutionaryForecasting.forecastLaw x hx0 hx1 fHat dt) r zScore
    hStride hMix hMarg hPedCal hnonneg hdrift hα

end AnytimeBettingSoundness

end Rhone.Computation.Ball.ModelVerdicts
