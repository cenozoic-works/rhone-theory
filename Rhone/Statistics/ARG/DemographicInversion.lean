/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Statistics.InformationLimits.KingmanEpochs

/-! # Multi-locus ARG coalescence-hazard demographic inversion and recombination-limited horizons -/

@[expose] public section

noncomputable section

open scoped BigOperators
open MeasureTheory Filter Topology
open Rhone.Statistics.InformationLimits Rhone.Statistics.DependenceBudget

namespace Rhone.Statistics.ARG.DemographicInversion

section SufficientStatistics

def pairRate (k : ℕ) : ℝ :=
  (k : ℝ) * ((k : ℝ) - 1) / 2

theorem pairRate_nonneg (k : ℕ) : 0 ≤ pairRate k := by
  cases k with
  | zero => simp [pairRate]
  | succ n =>
    unfold pairRate
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) n]

theorem pairRate_pos {k : ℕ} (hk : 2 ≤ k) : 0 < pairRate k := by
  unfold pairRate
  have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  nlinarith

def treeEpochExposure (k : ℝ → ℕ) (a b : ℝ) : ℝ :=
  ∫ t in a..b, pairRate (k t)

theorem treeEpochExposure_nonneg (k : ℝ → ℕ) {a b : ℝ} (hab : a ≤ b) :
    0 ≤ treeEpochExposure k a b :=
  intervalIntegral.integral_nonneg hab fun t _ => pairRate_nonneg (k t)

theorem treeEpochExposure_const (k : ℕ) (a b : ℝ) :
    treeEpochExposure (fun _ => k) a b = pairRate k * (b - a) := by
  unfold treeEpochExposure
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]

def argEpochCount {M E : ℕ} (C : Fin M → Fin E → ℝ) (e : Fin E) : ℝ :=
  ∑ m : Fin M, C m e

def argEpochExposure {M E : ℕ} (Emat : Fin M → Fin E → ℝ) (e : Fin E) : ℝ :=
  ∑ m : Fin M, Emat m e

def argIntegralExposure {M E : ℕ} (k : Fin M → ℝ → ℕ) (a b : Fin E → ℝ) (e : Fin E) : ℝ :=
  ∑ m : Fin M, treeEpochExposure (k m) (a e) (b e)

theorem argIntegralExposure_nonneg {M E : ℕ} (k : Fin M → ℝ → ℕ) (a b : Fin E → ℝ)
    (e : Fin E) (hab : a e ≤ b e) :
    0 ≤ argIntegralExposure k a b e :=
  Finset.sum_nonneg fun m _ => treeEpochExposure_nonneg (k m) hab

def treeEpochLogLik (c expVal η : ℝ) : ℝ :=
  c * Real.log η - η * expVal

def argTreeSumLogLik {M E : ℕ} (C Emat : Fin M → Fin E → ℝ) (η : Fin E → ℝ) : ℝ :=
  ∑ m : Fin M, ∑ e : Fin E, treeEpochLogLik (C m e) (Emat m e) (η e)

def argEpochLogLik {M E : ℕ} (C Emat : Fin M → Fin E → ℝ) (η : Fin E → ℝ) : ℝ :=
  ∑ e : Fin E, treeEpochLogLik (argEpochCount C e) (argEpochExposure Emat e) (η e)

theorem argTreeSumLogLik_eq_argEpochLogLik {M E : ℕ}
    (C Emat : Fin M → Fin E → ℝ) (η : Fin E → ℝ) :
    argTreeSumLogLik C Emat η = argEpochLogLik C Emat η := by
  unfold argTreeSumLogLik argEpochLogLik argEpochCount argEpochExposure treeEpochLogLik
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]

end SufficientStatistics

section HazardInversionMLE

def argEpochMle {M E : ℕ} (C Emat : Fin M → Fin E → ℝ) (e : Fin E) : ℝ :=
  argEpochCount C e / argEpochExposure Emat e

def argEpochNeMle {M E : ℕ} (C Emat : Fin M → Fin E → ℝ) (e : Fin E) : ℝ :=
  argEpochExposure Emat e / argEpochCount C e

def argEpochScore {M E : ℕ} (C Emat : Fin M → Fin E → ℝ) (η : Fin E → ℝ) (e : Fin E) : ℝ :=
  argEpochCount C e / η e - argEpochExposure Emat e

theorem hasDerivAt_treeEpochLogLik (c expVal : ℝ) {η : ℝ} (hη : 0 < η) :
    HasDerivAt (treeEpochLogLik c expVal) (c / η - expVal) η := by
  have h1 : HasDerivAt (fun u => c * Real.log u) (c * η⁻¹) η :=
    (Real.hasDerivAt_log hη.ne').const_mul c
  have h2 : HasDerivAt (fun u => u * expVal) (1 * expVal) η :=
    (hasDerivAt_id η).mul_const expVal
  have h : HasDerivAt (fun u => c * Real.log u - u * expVal) (c * η⁻¹ - 1 * expVal) η :=
    h1.sub h2
  unfold treeEpochLogLik
  convert h using 1
  rw [div_eq_mul_inv, one_mul]

theorem hasDerivAt_argEpochLogLik_coord {M E : ℕ} (C Emat : Fin M → Fin E → ℝ)
    (η : Fin E → ℝ) (e : Fin E) (hη : 0 < η e) :
    HasDerivAt (fun u => argEpochLogLik C Emat (Function.update η e u))
      (argEpochScore C Emat η e) (η e) := by
  unfold argEpochLogLik argEpochScore
  have hsum : HasDerivAt
      (fun u => ∑ e' : Fin E,
        treeEpochLogLik (argEpochCount C e') (argEpochExposure Emat e')
          (Function.update η e u e'))
      (∑ e' : Fin E,
        if e' = e then argEpochCount C e / η e - argEpochExposure Emat e else 0) (η e) := by
    refine HasDerivAt.fun_sum fun e' _ => ?_
    by_cases h : e' = e
    · subst h
      simp only [Function.update_self, ↓reduceIte]
      exact hasDerivAt_treeEpochLogLik (argEpochCount C e') (argEpochExposure Emat e') hη
    · simp only [Function.update_of_ne h, h, ↓reduceIte]
      exact hasDerivAt_const (η e) _
  convert hsum using 1
  simp

theorem hasDerivAt_argEpochScore_coord {M E : ℕ} (C Emat : Fin M → Fin E → ℝ)
    (η : Fin E → ℝ) (e : Fin E) (hη : 0 < η e) :
    HasDerivAt (fun u => argEpochScore C Emat (Function.update η e u) e)
      (-argEpochCount C e / (η e) ^ 2) (η e) := by
  have heq : (fun u => argEpochScore C Emat (Function.update η e u) e) =
      fun u => argEpochCount C e * u⁻¹ - argEpochExposure Emat e := by
    funext u
    unfold argEpochScore
    simp [div_eq_mul_inv]
  rw [heq]
  have h1 := ((hasDerivAt_inv hη.ne').const_mul (argEpochCount C e)).sub
    (hasDerivAt_const (η e) (argEpochExposure Emat e))
  convert h1 using 1
  ring

theorem argEpochMle_eq_count_div_exposure {M E : ℕ} (C Emat : Fin M → Fin E → ℝ)
    (e : Fin E) {η : ℝ}
    (hC : 0 < argEpochCount C e) (hE : 0 < argEpochExposure Emat e) (hη : 0 < η) :
    argEpochMle C Emat e = argEpochCount C e / argEpochExposure Emat e ∧
    0 < argEpochMle C Emat e ∧
    (argEpochCount C e / η - argEpochExposure Emat e = 0 ↔ η = argEpochMle C Emat e) ∧
    treeEpochLogLik (argEpochCount C e) (argEpochExposure Emat e) η ≤
      treeEpochLogLik (argEpochCount C e) (argEpochExposure Emat e) (argEpochMle C Emat e) ∧
    (treeEpochLogLik (argEpochCount C e) (argEpochExposure Emat e) η =
      treeEpochLogLik (argEpochCount C e) (argEpochExposure Emat e) (argEpochMle C Emat e) ↔
      η = argEpochMle C Emat e) := by
  set c := argEpochCount C e
  set v := argEpochExposure Emat e
  set ηhat := argEpochMle C Emat e
  have hηhat_def : ηhat = c / v := rfl
  have hηhat_pos : 0 < ηhat := div_pos hC hE
  have hdiff : treeEpochLogLik c v η - treeEpochLogLik c v ηhat =
      c * (Real.log (η / ηhat) - (η / ηhat - 1)) := by
    unfold treeEpochLogLik
    rw [Real.log_div hη.ne' hηhat_pos.ne']
    have hv : v * ηhat = c := by
      rw [hηhat_def]
      field_simp [hE.ne']
    have hmul : c * (η / ηhat - 1) = η * v - ηhat * v := by
      have : c / ηhat = v := by
        rw [hηhat_def]
        field_simp [hC.ne', hE.ne']
      calc c * (η / ηhat - 1) = η * (c / ηhat) - c := by ring
        _ = η * v - ηhat * v := by rw [this, ← hv]; ring
    linarith
  have hratio_pos : 0 < η / ηhat := div_pos hη hηhat_pos
  have hlog_le : Real.log (η / ηhat) ≤ η / ηhat - 1 :=
    Real.log_le_sub_one_of_pos hratio_pos
  have hle : treeEpochLogLik c v η ≤ treeEpochLogLik c v ηhat := by
    have : c * (Real.log (η / ηhat) - (η / ηhat - 1)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hC.le (sub_nonpos.mpr hlog_le)
    linarith
  refine ⟨rfl, hηhat_pos, ?_, hle, ?_⟩
  · constructor
    · intro h0
      have h1 : c / η = v := sub_eq_zero.mp h0
      rw [div_eq_iff hη.ne'] at h1
      rw [hηhat_def, eq_div_iff hE.ne']
      linarith
    · intro hEq
      rw [hEq, hηhat_def]
      field_simp [hC.ne', hE.ne']
      ring
  · constructor
    · intro hEq
      by_contra hne
      have hr_ne : η / ηhat ≠ 1 := by
        intro h1
        apply hne
        exact (div_eq_one_iff_eq hηhat_pos.ne').mp h1
      have hlog_ne : Real.log (η / ηhat) ≠ 0 := by
        intro h0
        apply hr_ne
        have := congrArg Real.exp h0
        rwa [Real.exp_log hratio_pos, Real.exp_zero] at this
      have hlt : Real.log (η / ηhat) + 1 < η / ηhat := by
        have h := Real.add_one_lt_exp hlog_ne
        rwa [Real.exp_log hratio_pos] at h
      have hneg : c * (Real.log (η / ηhat) - (η / ηhat - 1)) < 0 :=
        mul_neg_of_pos_of_neg hC (by linarith)
      linarith
    · intro hEq
      rw [hEq]

theorem argEpochLogLik_le_at_mle {M E : ℕ} (C Emat : Fin M → Fin E → ℝ) (η : Fin E → ℝ)
    (hC : ∀ e : Fin E, 0 < argEpochCount C e)
    (hE : ∀ e : Fin E, 0 < argEpochExposure Emat e)
    (hη : ∀ e : Fin E, 0 < η e) :
    argEpochLogLik C Emat η ≤ argEpochLogLik C Emat (argEpochMle C Emat) ∧
    (argEpochLogLik C Emat η = argEpochLogLik C Emat (argEpochMle C Emat) ↔
      η = argEpochMle C Emat) := by
  have hterm : ∀ e : Fin E,
      treeEpochLogLik (argEpochCount C e) (argEpochExposure Emat e) (η e) ≤
      treeEpochLogLik (argEpochCount C e) (argEpochExposure Emat e) (argEpochMle C Emat e) :=
    fun e => (argEpochMle_eq_count_div_exposure C Emat e (hC e) (hE e) (hη e)).2.2.2.1
  constructor
  · exact Finset.sum_le_sum fun e _ => hterm e
  · constructor
    · intro hEq
      unfold argEpochLogLik at hEq
      have hall := (Finset.sum_eq_sum_iff_of_le fun e _ => hterm e).mp hEq
      funext e
      exact (argEpochMle_eq_count_div_exposure C Emat e (hC e) (hE e) (hη e)).2.2.2.2.mp
        (hall e (Finset.mem_univ e))
    · intro hEq
      rw [hEq]

theorem argEpochNeMle_mul_hazardMle {M E : ℕ} (C Emat : Fin M → Fin E → ℝ) (e : Fin E)
    (hC : argEpochCount C e ≠ 0) (hE : argEpochExposure Emat e ≠ 0) :
    argEpochNeMle C Emat e * argEpochMle C Emat e = 1 := by
  unfold argEpochNeMle argEpochMle
  field_simp [hC, hE]

end HazardInversionMLE

section MultiTreeFisherInformation

def argObservedFisherInfo {M E : ℕ} (C : Fin M → Fin E → ℝ) (η : Fin E → ℝ) (e : Fin E) : ℝ :=
  argEpochCount C e / (η e) ^ 2

theorem argObservedFisherInfo_eq_sum {M E : ℕ}
    (C : Fin M → Fin E → ℝ) (η : Fin E → ℝ) (e : Fin E) :
    argObservedFisherInfo C η e = ∑ m : Fin M, C m e / (η e) ^ 2 := by
  unfold argObservedFisherInfo argEpochCount
  rw [Finset.sum_div]

def multiTreeExpect {E : ℕ} {S : Type*} [MeasurableSpace S]
    (θ : Fin E → ℝ) (K : ℕ) :
    ∀ (M : ℕ), (Fin M → EpochClockKernel E S) → (Fin M → S) →
      ((Fin M → Fin K → ℝ) → ℝ) → ℝ
  | 0, _, _, F => F Fin.elim0
  | M + 1, P, x, F =>
      (P 0).seqExpect θ K (x 0) fun t0 =>
        multiTreeExpect θ K M (Fin.tail P) (Fin.tail x) fun ts => F (Fin.cons t0 ts)

def multiTreeTotalScore {E : ℕ} {S : Type*} [MeasurableSpace S]
    (θ : Fin E → ℝ) (K M : ℕ)
    (P : Fin M → EpochClockKernel E S) (x : Fin M → S)
    (ts : Fin M → Fin K → ℝ) (w : Fin E) : ℝ :=
  ∑ m : Fin M, (P m).totalScore θ K (x m) (ts m) w

def multiTreeTotalCoal {E : ℕ} {S : Type*} [MeasurableSpace S]
    (K M : ℕ) (P : Fin M → EpochClockKernel E S) (x : Fin M → S)
    (ts : Fin M → Fin K → ℝ) (w : Fin E) : ℝ :=
  ∑ m : Fin M, (P m).totalCoal K (x m) (ts m) w

private def SeqInt {E : ℕ} {S : Type*} [MeasurableSpace S]
    (P : EpochClockKernel E S) (θ : Fin E → ℝ) :
    ∀ K : ℕ, S → ((Fin K → ℝ) → ℝ) → Prop
  | 0, _, _ => True
  | K + 1, x, F =>
      (∀ t : ℝ, SeqInt P θ K (P.next x t) (fun ts => F (Fin.cons t ts))) ∧
      (P.active x = true →
        IntegrableOn
          (fun t =>
            P.seqExpect θ K (P.next x t) (fun ts => F (Fin.cons t ts)) *
              expDensity (P.rateCoeff x * Real.exp (-θ (P.ep x))) t)
          (Set.Ioi 0))

private lemma stepExpect_const' {E : ℕ} {S : Type*} [MeasurableSpace S]
    (P : EpochClockKernel E S) (θ : Fin E → ℝ) (x : S) (c : ℝ) :
    P.stepExpect θ x (fun _ => c) = c := by
  unfold EpochClockKernel.stepExpect
  split_ifs with hact
  · have hlam : 0 < P.rateCoeff x * Real.exp (-θ (P.ep x)) :=
      mul_pos (P.rateCoeff_pos x) (Real.exp_pos _)
    rw [integral_const_mul, integral_Ioi_zero_expDensity hlam, mul_one]
  · rfl

private lemma seqInt_const {E : ℕ} {S : Type*} [MeasurableSpace S]
    (P : EpochClockKernel E S) (θ : Fin E → ℝ) :
    ∀ K x (c : ℝ),
      SeqInt P θ K x (fun _ => c) ∧ P.seqExpect θ K x (fun _ => c) = c
  | 0, _, _ => ⟨trivial, rfl⟩
  | K + 1, x, c => by
    have ih := fun t => seqInt_const P θ K (P.next x t) c
    refine ⟨⟨fun t => (ih t).1, fun _ => ?_⟩, ?_⟩
    · simp only [fun t => (ih t).2]
      have hlam : 0 < P.rateCoeff x * Real.exp (-θ (P.ep x)) :=
        mul_pos (P.rateCoeff_pos x) (Real.exp_pos _)
      exact (integrableOn_expDensity hlam le_rfl).const_mul c
    · dsimp only [EpochClockKernel.seqExpect]
      simp only [fun t => (ih t).2]
      exact stepExpect_const' P θ x c

private lemma seqInt_const_mul {E : ℕ} {S : Type*} [MeasurableSpace S]
    (P : EpochClockKernel E S) (θ : Fin E → ℝ) :
    ∀ K x (c : ℝ) {F : (Fin K → ℝ) → ℝ},
      SeqInt P θ K x F →
      SeqInt P θ K x (fun ts => c * F ts) ∧
        P.seqExpect θ K x (fun ts => c * F ts) = c * P.seqExpect θ K x F
  | 0, _, _, _, _ => ⟨trivial, rfl⟩
  | K + 1, x, c, F, ⟨h1, h2⟩ => by
    have ih := fun t => seqInt_const_mul P θ K (P.next x t) c (h1 t)
    refine ⟨⟨fun t => (ih t).1, fun hact => ?_⟩, ?_⟩
    · have hmul : IntegrableOn
          (fun t => c * (P.seqExpect θ K (P.next x t) (fun ts => F (Fin.cons t ts)) *
            expDensity (P.rateCoeff x * Real.exp (-θ (P.ep x))) t))
          (Set.Ioi 0) := (h2 hact).const_mul c
      refine hmul.congr_fun (fun t _ => ?_) measurableSet_Ioi
      dsimp only
      rw [(ih t).2, mul_assoc]
    · dsimp only [EpochClockKernel.seqExpect]
      unfold EpochClockKernel.stepExpect
      split_ifs with hact
      · rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by
          dsimp only
          rw [(ih t).2, mul_assoc]
      · exact (ih 0).2

private lemma seqInt_add {E : ℕ} {S : Type*} [MeasurableSpace S]
    (P : EpochClockKernel E S) (θ : Fin E → ℝ) :
    ∀ K x {F₁ F₂ : (Fin K → ℝ) → ℝ},
      SeqInt P θ K x F₁ → SeqInt P θ K x F₂ →
      SeqInt P θ K x (fun ts => F₁ ts + F₂ ts) ∧
        P.seqExpect θ K x (fun ts => F₁ ts + F₂ ts) =
          P.seqExpect θ K x F₁ + P.seqExpect θ K x F₂
  | 0, _, _, _, _, _ => ⟨trivial, rfl⟩
  | K + 1, x, F₁, F₂, ⟨h1a, h1b⟩, ⟨h2a, h2b⟩ => by
    have ih := fun t => seqInt_add P θ K (P.next x t) (h1a t) (h2a t)
    refine ⟨⟨fun t => (ih t).1, fun hact => ?_⟩, ?_⟩
    · have hsum : IntegrableOn
          (fun t =>
            P.seqExpect θ K (P.next x t) (fun ts => F₁ (Fin.cons t ts)) *
              expDensity (P.rateCoeff x * Real.exp (-θ (P.ep x))) t +
            P.seqExpect θ K (P.next x t) (fun ts => F₂ (Fin.cons t ts)) *
              expDensity (P.rateCoeff x * Real.exp (-θ (P.ep x))) t)
          (Set.Ioi 0) := (h1b hact).add (h2b hact)
      refine hsum.congr_fun (fun t _ => ?_) measurableSet_Ioi
      dsimp only
      rw [(ih t).2, add_mul]
    · dsimp only [EpochClockKernel.seqExpect]
      unfold EpochClockKernel.stepExpect
      split_ifs with hact
      · rw [← integral_add (h1b hact) (h2b hact)]
        exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by
          dsimp only
          rw [(ih t).2, add_mul]
      · exact (ih 0).2

private lemma stageCoal_bounds' {E : ℕ} {S : Type*} [MeasurableSpace S]
    (P : EpochClockKernel E S) (x : S) (t : ℝ) (w : Fin E) :
    0 ≤ P.stageCoal x t w ∧ P.stageCoal x t w ≤ 1 := by
  unfold EpochClockKernel.stageCoal censoredCoalInd
  split_ifs <;> norm_num

private lemma measurable_stageCoal' {E : ℕ} {S : Type*} [MeasurableSpace S]
    (P : EpochClockKernel E S) (w : Fin E) :
    Measurable (fun p : S × ℝ => P.stageCoal p.1 p.2 w) := by
  unfold EpochClockKernel.stageCoal censoredCoalInd
  have h1 : MeasurableSet {p : S × ℝ | P.active p.1 = true ∧ P.ep p.1 = w} :=
    (P.measurable_active.comp measurable_fst (measurableSet_singleton true)).inter
      (P.measurable_ep.comp measurable_fst (measurableSet_singleton w))
  have h2 : MeasurableSet {p : S × ℝ | P.censored p.1 = true} :=
    P.measurable_censored.comp measurable_fst (measurableSet_singleton true)
  have h3 : MeasurableSet {p : S × ℝ | p.2 < P.horizon p.1} :=
    measurableSet_lt measurable_snd (P.measurable_horizon.comp measurable_fst)
  exact Measurable.ite h1
    (Measurable.ite h2 (Measurable.ite h3 measurable_const measurable_const) measurable_const)
    measurable_const

private lemma totalCoal_meas_bdd_int {E : ℕ} {S : Type*} [MeasurableSpace S]
    (P : EpochClockKernel E S) (θ : Fin E → ℝ) (w : Fin E) :
    ∀ K : ℕ,
      Measurable (fun x : S => P.seqExpect θ K x (fun ts => P.totalCoal K x ts w)) ∧
      (∀ x : S, 0 ≤ P.seqExpect θ K x (fun ts => P.totalCoal K x ts w) ∧
        P.seqExpect θ K x (fun ts => P.totalCoal K x ts w) ≤ (K : ℝ)) ∧
      (∀ x : S, SeqInt P θ K x (fun ts => P.totalCoal K x ts w)) := by
  intro K
  induction K with
  | zero =>
    refine ⟨measurable_const, fun _ => ?_, fun _ => trivial⟩
    simp [EpochClockKernel.seqExpect, EpochClockKernel.totalCoal]
  | succ K ih =>
    rcases ih with ⟨hmeasK, hbddK, hintK⟩
    set fK : S → ℝ := fun x => P.seqExpect θ K x (fun ts => P.totalCoal K x ts w)
    have hstep_int : ∀ x : S, ∀ t : ℝ,
        SeqInt P θ K (P.next x t)
          (fun ts => P.totalCoal (K + 1) x (Fin.cons t ts) w) ∧
        P.seqExpect θ K (P.next x t)
          (fun ts => P.totalCoal (K + 1) x (Fin.cons t ts) w) =
          P.stageCoal x t w + fK (P.next x t) := by
      intro x t
      have heq : (fun ts : Fin K → ℝ => P.totalCoal (K + 1) x (Fin.cons t ts) w) =
          fun ts => P.stageCoal x t w + P.totalCoal K (P.next x t) ts w := by
        funext ts
        simp [EpochClockKernel.totalCoal]
      rw [heq]
      have hconst := seqInt_const P θ K (P.next x t) (P.stageCoal x t w)
      have hadd := seqInt_add P θ K (P.next x t) hconst.1 (hintK (P.next x t))
      exact ⟨hadd.1, by rw [hadd.2, hconst.2]⟩
    have hprod_meas : Measurable (fun p : S × ℝ =>
        (P.stageCoal p.1 p.2 w + fK (P.next p.1 p.2)) *
          expDensity (P.rateCoeff p.1 * Real.exp (-θ (P.ep p.1))) p.2) := by
      have hm1 := measurable_stageCoal' P w
      have hm2 := hmeasK.comp P.measurable_next
      have hm_lam : Measurable (fun p : S × ℝ => P.rateCoeff p.1 * Real.exp (-θ (P.ep p.1))) := by
        have hθ : Measurable (fun e : Fin E => Real.exp (-θ e)) := measurable_of_finite _
        exact (P.measurable_rateCoeff.comp measurable_fst).mul
          (hθ.comp (P.measurable_ep.comp measurable_fst))
      have hm_exp : Measurable (fun p : S × ℝ =>
          expDensity (P.rateCoeff p.1 * Real.exp (-θ (P.ep p.1))) p.2) := by
        unfold expDensity
        exact hm_lam.mul (Real.measurable_exp.comp (hm_lam.neg.mul measurable_snd))
      exact (hm1.add hm2).mul hm_exp
    have hint_outer : ∀ x : S,
        IntegrableOn
          (fun t => (P.stageCoal x t w + fK (P.next x t)) *
            expDensity (P.rateCoeff x * Real.exp (-θ (P.ep x))) t)
          (Set.Ioi 0) := by
      intro x
      have hlam : 0 < P.rateCoeff x * Real.exp (-θ (P.ep x)) :=
        mul_pos (P.rateCoeff_pos x) (Real.exp_pos _)
      have hdom : IntegrableOn
          (fun t => ((K : ℝ) + 1) * expDensity (P.rateCoeff x * Real.exp (-θ (P.ep x))) t)
          (Set.Ioi 0) :=
        (integrableOn_expDensity hlam le_rfl).const_mul ((K : ℝ) + 1)
      have hmeas_x : Measurable (fun t : ℝ =>
          (P.stageCoal x t w + fK (P.next x t)) *
            expDensity (P.rateCoeff x * Real.exp (-θ (P.ep x))) t) :=
        hprod_meas.comp (measurable_const.prodMk measurable_id)
      refine hdom.mono' hmeas_x.aestronglyMeasurable ?_
      filter_upwards with t
      have hsc := stageCoal_bounds' P x t w
      have hfk := hbddK (P.next x t)
      have hexp_nn : 0 ≤ expDensity (P.rateCoeff x * Real.exp (-θ (P.ep x))) t := by
        unfold expDensity
        exact mul_nonneg hlam.le (Real.exp_pos _).le
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith) hexp_nn)]
      exact mul_le_mul_of_nonneg_right (by linarith) hexp_nn
    have hseq_eq : ∀ x : S,
        P.seqExpect θ (K + 1) x (fun ts => P.totalCoal (K + 1) x ts w) =
          if P.active x = true then
            ∫ t in Set.Ioi (0 : ℝ), (P.stageCoal x t w + fK (P.next x t)) *
              expDensity (P.rateCoeff x * Real.exp (-θ (P.ep x))) t
          else P.stageCoal x 0 w + fK (P.next x 0) := by
      intro x
      dsimp only [EpochClockKernel.seqExpect, EpochClockKernel.stepExpect]
      simp only [fun t => (hstep_int x t).2]
    refine ⟨?_, ?_, ?_⟩
    · have hf_eq : (fun x : S => P.seqExpect θ (K + 1) x (fun ts => P.totalCoal (K + 1) x ts w)) =
          fun x => if P.active x = true then
            ∫ t in Set.Ioi (0 : ℝ), (P.stageCoal x t w + fK (P.next x t)) *
              expDensity (P.rateCoeff x * Real.exp (-θ (P.ep x))) t
          else P.stageCoal x 0 w + fK (P.next x 0) := funext hseq_eq
      rw [hf_eq]
      have hmeas_int : Measurable (fun x : S =>
          ∫ t in Set.Ioi (0 : ℝ), (P.stageCoal x t w + fK (P.next x t)) *
            expDensity (P.rateCoeff x * Real.exp (-θ (P.ep x))) t) :=
        hprod_meas.stronglyMeasurable.integral_prod_right'.measurable
      have hmeas_else : Measurable (fun x : S => P.stageCoal x 0 w + fK (P.next x 0)) :=
        ((measurable_stageCoal' P w).comp (measurable_id.prodMk measurable_const)).add
          (hmeasK.comp (P.measurable_next.comp (measurable_id.prodMk measurable_const)))
      exact Measurable.ite (P.measurable_active (measurableSet_singleton true))
        hmeas_int hmeas_else
    · intro x
      rw [hseq_eq x]
      split_ifs with hact
      · have hlam : 0 < P.rateCoeff x * Real.exp (-θ (P.ep x)) :=
          mul_pos (P.rateCoeff_pos x) (Real.exp_pos _)
        constructor
        · refine setIntegral_nonneg measurableSet_Ioi fun t _ => ?_
          have hsc := stageCoal_bounds' P x t w
          have hfk := hbddK (P.next x t)
          unfold expDensity
          exact mul_nonneg (by linarith) (mul_nonneg hlam.le (Real.exp_pos _).le)
        · have hdom : IntegrableOn
              (fun t => ((K : ℝ) + 1) * expDensity (P.rateCoeff x * Real.exp (-θ (P.ep x))) t)
              (Set.Ioi 0) :=
            (integrableOn_expDensity hlam le_rfl).const_mul ((K : ℝ) + 1)
          have hle := setIntegral_mono_on (hint_outer x) hdom measurableSet_Ioi fun t _ => by
            have hsc := stageCoal_bounds' P x t w
            have hfk := hbddK (P.next x t)
            have hexp_nn : 0 ≤ expDensity (P.rateCoeff x * Real.exp (-θ (P.ep x))) t := by
              unfold expDensity
              exact mul_nonneg hlam.le (Real.exp_pos _).le
            exact mul_le_mul_of_nonneg_right (by linarith) hexp_nn
          rw [integral_const_mul, integral_Ioi_zero_expDensity hlam, mul_one] at hle
          push_cast
          exact hle
      · have hsc := stageCoal_bounds' P x 0 w
        have hfk := hbddK (P.next x 0)
        push_cast
        exact ⟨by linarith, by linarith⟩
    · intro x
      refine ⟨fun t => (hstep_int x t).1, fun _ => ?_⟩
      simp only [fun t => (hstep_int x t).2]
      exact hint_outer x

private lemma stageScore_int {E : ℕ} {S : Type*} [MeasurableSpace S]
    (P : EpochClockKernel E S) (θ : Fin E → ℝ) (x : S) (w : Fin E)
    (hact : P.active x = true) :
    IntegrableOn
      (fun t => P.stageScore θ x t w * expDensity (P.rateCoeff x * Real.exp (-θ (P.ep x))) t)
      (Set.Ioi 0) := by
  unfold EpochClockKernel.stageScore
  by_cases hew : P.ep x = w
  · by_cases hcen : P.censored x = true
    · simp only [hact, hew, hcen, and_self, ↓reduceIte]
      exact integrableOn_censoredExpScore_mul_expDensity (P.rateCoeff_pos x) (P.horizon_pos x)
    · have hlam : 0 < P.rateCoeff x * Real.exp (-θ w) :=
        mul_pos (P.rateCoeff_pos x) (Real.exp_pos _)
      simp only [hact, hew, hcen, and_self, ↓reduceIte, Bool.false_eq_true]
      have h0 := integrableOn_pow_mul_exp_neg 0 hlam le_rfl
      have h1 := integrableOn_pow_mul_exp_neg 1 hlam le_rfl
      have heq : (fun t : ℝ => -(1 - P.rateCoeff x * Real.exp (-θ w) * t) *
          expDensity (P.rateCoeff x * Real.exp (-θ w)) t) =
          fun t => (P.rateCoeff x * Real.exp (-θ w)) ^ 2 *
            (t ^ 1 * Real.exp (-(P.rateCoeff x * Real.exp (-θ w)) * t)) -
            (P.rateCoeff x * Real.exp (-θ w)) *
            (t ^ 0 * Real.exp (-(P.rateCoeff x * Real.exp (-θ w)) * t)) := by
        funext t
        unfold expDensity
        ring
      rw [heq]
      exact (h1.const_mul _).sub (h0.const_mul _)
  · simp [hact, hew]

private lemma stageScore_mul_int {E : ℕ} {S : Type*} [MeasurableSpace S]
    (P : EpochClockKernel E S) (θ : Fin E → ℝ) (x : S) (w w' : Fin E)
    (hact : P.active x = true) :
    IntegrableOn
      (fun t => (P.stageScore θ x t w * P.stageScore θ x t w') *
        expDensity (P.rateCoeff x * Real.exp (-θ (P.ep x))) t)
      (Set.Ioi 0) := by
  unfold EpochClockKernel.stageScore
  by_cases hww' : w = w'
  · subst hww'
    by_cases hew : P.ep x = w
    · by_cases hcen : P.censored x = true
      · simp only [hact, hew, hcen, and_self, ↓reduceIte, ← sq]
        exact integrableOn_censoredExpScore_sq_mul_expDensity (P.rateCoeff_pos x) (P.horizon_pos x)
      · have hlam : 0 < P.rateCoeff x * Real.exp (-θ w) :=
          mul_pos (P.rateCoeff_pos x) (Real.exp_pos _)
        simp only [hact, hew, hcen, and_self, ↓reduceIte, Bool.false_eq_true, ← sq]
        have h0 := integrableOn_pow_mul_exp_neg 0 hlam le_rfl
        have h1 := integrableOn_pow_mul_exp_neg 1 hlam le_rfl
        have h2 := integrableOn_pow_mul_exp_neg 2 hlam le_rfl
        have heq : (fun t : ℝ => (-(1 - P.rateCoeff x * Real.exp (-θ w) * t)) ^ 2 *
            expDensity (P.rateCoeff x * Real.exp (-θ w)) t) =
            fun t => ((P.rateCoeff x * Real.exp (-θ w)) *
                (t ^ 0 * Real.exp (-(P.rateCoeff x * Real.exp (-θ w)) * t)) -
              2 * (P.rateCoeff x * Real.exp (-θ w)) ^ 2 *
                (t ^ 1 * Real.exp (-(P.rateCoeff x * Real.exp (-θ w)) * t))) +
              (P.rateCoeff x * Real.exp (-θ w)) ^ 3 *
                (t ^ 2 * Real.exp (-(P.rateCoeff x * Real.exp (-θ w)) * t)) := by
          funext t
          unfold expDensity
          ring
        rw [heq]
        exact ((h0.const_mul _).sub (h1.const_mul _)).add (h2.const_mul _)
    · simp [hact, hew]
  · have hzero : ∀ t : ℝ,
        (if P.active x = true ∧ P.ep x = w then
          if P.censored x = true then
            censoredExpScore (P.rateCoeff x) (θ (P.ep x)) (P.horizon x) t
          else -(1 - P.rateCoeff x * Real.exp (-θ (P.ep x)) * t)
        else 0) *
        (if P.active x = true ∧ P.ep x = w' then
          if P.censored x = true then
            censoredExpScore (P.rateCoeff x) (θ (P.ep x)) (P.horizon x) t
          else -(1 - P.rateCoeff x * Real.exp (-θ (P.ep x)) * t)
        else 0) = 0 := by
      intro t
      by_cases hew : P.ep x = w
      · have hew' : ¬ P.ep x = w' := fun h => hww' (hew.symm.trans h)
        simp [hew']
      · simp [hew]
    simp only [hzero, zero_mul, integrableOn_zero]

private lemma seqInt_totalScore_and_mul {E : ℕ} {S : Type*} [MeasurableSpace S]
    (P : EpochClockKernel E S) (θ : Fin E → ℝ) :
    ∀ K : ℕ, ∀ x : S, ∀ w w' : Fin E,
      SeqInt P θ K x (fun ts => P.totalScore θ K x ts w) ∧
      SeqInt P θ K x (fun ts => P.totalScore θ K x ts w * P.totalScore θ K x ts w') := by
  intro K
  induction K with
  | zero =>
    intro _ _ _
    exact ⟨trivial, trivial⟩
  | succ K ih =>
    intro x w w'
    have hmean_int : ∀ u : Fin E,
        SeqInt P θ (K + 1) x (fun ts => P.totalScore θ (K + 1) x ts u) := by
      intro u
      have hinner : ∀ t : ℝ,
          SeqInt P θ K (P.next x t)
            (fun ts => P.totalScore θ (K + 1) x (Fin.cons t ts) u) ∧
          P.seqExpect θ K (P.next x t)
            (fun ts => P.totalScore θ (K + 1) x (Fin.cons t ts) u) = P.stageScore θ x t u := by
        intro t
        have heq : (fun ts : Fin K → ℝ => P.totalScore θ (K + 1) x (Fin.cons t ts) u) =
            fun ts => P.stageScore θ x t u + P.totalScore θ K (P.next x t) ts u := by
          funext ts
          simp [EpochClockKernel.totalScore]
        rw [heq]
        have hc := seqInt_const P θ K (P.next x t) (P.stageScore θ x t u)
        have hadd := seqInt_add P θ K (P.next x t) hc.1 (ih (P.next x t) u u).1
        have h0 := (kingman_epoch_fisher_info_diagonal P θ K (P.next x t) u u).1
        exact ⟨hadd.1, by rw [hadd.2, hc.2, h0, add_zero]⟩
      refine ⟨fun t => (hinner t).1, fun hact => ?_⟩
      simp only [fun t => (hinner t).2]
      exact stageScore_int P θ x u hact
    have hprod_inner : ∀ t : ℝ,
        SeqInt P θ K (P.next x t)
          (fun ts => P.totalScore θ (K + 1) x (Fin.cons t ts) w *
            P.totalScore θ (K + 1) x (Fin.cons t ts) w') ∧
        P.seqExpect θ K (P.next x t)
          (fun ts => P.totalScore θ (K + 1) x (Fin.cons t ts) w *
            P.totalScore θ (K + 1) x (Fin.cons t ts) w') =
          P.stageScore θ x t w * P.stageScore θ x t w' +
            if w = w' then P.seqExpect θ K (P.next x t) (fun ts => P.totalCoal K (P.next x t) ts w)
            else 0 := by
      intro t
      have heq : (fun ts : Fin K → ℝ =>
            P.totalScore θ (K + 1) x (Fin.cons t ts) w *
              P.totalScore θ (K + 1) x (Fin.cons t ts) w') =
          fun ts =>
            ((P.stageScore θ x t w * P.stageScore θ x t w' +
              P.stageScore θ x t w * P.totalScore θ K (P.next x t) ts w') +
              P.stageScore θ x t w' * P.totalScore θ K (P.next x t) ts w) +
              P.totalScore θ K (P.next x t) ts w * P.totalScore θ K (P.next x t) ts w' := by
        funext ts
        simp only [EpochClockKernel.totalScore, Fin.cons_zero, Fin.tail_cons]
        ring
      rw [heq]
      have h1 := seqInt_const P θ K (P.next x t) (P.stageScore θ x t w * P.stageScore θ x t w')
      have h2 := seqInt_const_mul P θ K (P.next x t) (P.stageScore θ x t w)
        (ih (P.next x t) w' w').1
      have h3 := seqInt_const_mul P θ K (P.next x t) (P.stageScore θ x t w')
        (ih (P.next x t) w w').1
      have h12 := seqInt_add P θ K (P.next x t) h1.1 h2.1
      have h123 := seqInt_add P θ K (P.next x t) h12.1 h3.1
      have h1234 := seqInt_add P θ K (P.next x t) h123.1 (ih (P.next x t) w w').2
      have hf_w' := (kingman_epoch_fisher_info_diagonal P θ K (P.next x t) w' w').1
      have hf_w := kingman_epoch_fisher_info_diagonal P θ K (P.next x t) w w'
      refine ⟨h1234.1, ?_⟩
      rw [h1234.2, h123.2, h12.2, h1.2, h2.2, h3.2, hf_w', hf_w.1, hf_w.2]
      ring
    have hcoal_prop := totalCoal_meas_bdd_int P θ w K
    have hcoal_step_int : P.active x = true →
        IntegrableOn
          (fun t =>
            (if w = w' then
              P.seqExpect θ K (P.next x t) (fun ts => P.totalCoal K (P.next x t) ts w)
            else 0) * expDensity (P.rateCoeff x * Real.exp (-θ (P.ep x))) t)
          (Set.Ioi 0) := by
      intro _
      split_ifs
      · have hlam : 0 < P.rateCoeff x * Real.exp (-θ (P.ep x)) :=
          mul_pos (P.rateCoeff_pos x) (Real.exp_pos _)
        have hdom : IntegrableOn
            (fun t => (K : ℝ) * expDensity (P.rateCoeff x * Real.exp (-θ (P.ep x))) t)
            (Set.Ioi 0) :=
          (integrableOn_expDensity hlam le_rfl).const_mul (K : ℝ)
        have hmeas_t : Measurable (fun t : ℝ =>
            P.seqExpect θ K (P.next x t) (fun ts => P.totalCoal K (P.next x t) ts w) *
              expDensity (P.rateCoeff x * Real.exp (-θ (P.ep x))) t) := by
          have hm1 : Measurable (fun t : ℝ =>
              P.seqExpect θ K (P.next x t) (fun ts => P.totalCoal K (P.next x t) ts w)) :=
            hcoal_prop.1.comp (P.measurable_next.comp (measurable_const.prodMk measurable_id))
          have hm2 : Measurable (expDensity (P.rateCoeff x * Real.exp (-θ (P.ep x)))) := by
            unfold expDensity
            fun_prop
          exact hm1.mul hm2
        refine hdom.mono' hmeas_t.aestronglyMeasurable ?_
        filter_upwards with t
        have hb := hcoal_prop.2.1 (P.next x t)
        have hexp_nn : 0 ≤ expDensity (P.rateCoeff x * Real.exp (-θ (P.ep x))) t := by
          unfold expDensity
          exact mul_nonneg hlam.le (Real.exp_pos _).le
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hb.1 hexp_nn)]
        exact mul_le_mul_of_nonneg_right hb.2 hexp_nn
      · simp
    refine ⟨hmean_int w, ⟨fun t => (hprod_inner t).1, fun hact => ?_⟩⟩
    simp only [fun t => (hprod_inner t).2, add_mul]
    exact (stageScore_mul_int P θ x w w' hact).add (hcoal_step_int hact)

private def MultiTreeInt {E : ℕ} {S : Type*} [MeasurableSpace S]
    (θ : Fin E → ℝ) (K : ℕ) :
    ∀ (M : ℕ), (Fin M → EpochClockKernel E S) → (Fin M → S) →
      ((Fin M → Fin K → ℝ) → ℝ) → Prop
  | 0, _, _, _ => True
  | M + 1, P, x, F =>
      (∀ t0 : Fin K → ℝ,
        MultiTreeInt θ K M (Fin.tail P) (Fin.tail x) (fun ts => F (Fin.cons t0 ts))) ∧
      SeqInt (P 0) θ K (x 0)
        (fun t0 => multiTreeExpect θ K M (Fin.tail P) (Fin.tail x)
          (fun ts => F (Fin.cons t0 ts)))

private lemma multiTreeInt_const {E : ℕ} {S : Type*} [MeasurableSpace S]
    (θ : Fin E → ℝ) (K : ℕ) :
    ∀ (M : ℕ) (P : Fin M → EpochClockKernel E S) (x : Fin M → S) (c : ℝ),
      MultiTreeInt θ K M P x (fun _ => c) ∧ multiTreeExpect θ K M P x (fun _ => c) = c
  | 0, _, _, _ => ⟨trivial, rfl⟩
  | M + 1, P, x, c => by
    have ih := multiTreeInt_const θ K M (Fin.tail P) (Fin.tail x) c
    have h0 := seqInt_const (P 0) θ K (x 0) c
    refine ⟨⟨fun _ => ih.1, ?_⟩, ?_⟩
    · simp only [ih.2]
      exact h0.1
    · dsimp only [multiTreeExpect]
      simp only [ih.2]
      exact h0.2

private lemma multiTreeInt_const_mul {E : ℕ} {S : Type*} [MeasurableSpace S]
    (θ : Fin E → ℝ) (K : ℕ) :
    ∀ (M : ℕ) (P : Fin M → EpochClockKernel E S) (x : Fin M → S) (c : ℝ)
      {F : (Fin M → Fin K → ℝ) → ℝ},
      MultiTreeInt θ K M P x F →
      MultiTreeInt θ K M P x (fun ts => c * F ts) ∧
        multiTreeExpect θ K M P x (fun ts => c * F ts) = c * multiTreeExpect θ K M P x F
  | 0, _, _, _, _, _ => ⟨trivial, rfl⟩
  | M + 1, P, x, c, F, ⟨h1, h2⟩ => by
    have ih := fun t0 => multiTreeInt_const_mul θ K M (Fin.tail P) (Fin.tail x) c (h1 t0)
    have h0 := seqInt_const_mul (P 0) θ K (x 0) c h2
    refine ⟨⟨fun t0 => (ih t0).1, ?_⟩, ?_⟩
    · simp only [fun t0 => (ih t0).2]
      exact h0.1
    · dsimp only [multiTreeExpect]
      simp only [fun t0 => (ih t0).2]
      exact h0.2

private lemma multiTreeInt_add {E : ℕ} {S : Type*} [MeasurableSpace S]
    (θ : Fin E → ℝ) (K : ℕ) :
    ∀ (M : ℕ) (P : Fin M → EpochClockKernel E S) (x : Fin M → S)
      {F₁ F₂ : (Fin M → Fin K → ℝ) → ℝ},
      MultiTreeInt θ K M P x F₁ → MultiTreeInt θ K M P x F₂ →
      MultiTreeInt θ K M P x (fun ts => F₁ ts + F₂ ts) ∧
        multiTreeExpect θ K M P x (fun ts => F₁ ts + F₂ ts) =
          multiTreeExpect θ K M P x F₁ + multiTreeExpect θ K M P x F₂
  | 0, _, _, _, _, _, _ => ⟨trivial, rfl⟩
  | M + 1, P, x, F₁, F₂, ⟨h1a, h1b⟩, ⟨h2a, h2b⟩ => by
    have ih := fun t0 => multiTreeInt_add θ K M (Fin.tail P) (Fin.tail x) (h1a t0) (h2a t0)
    have h0 := seqInt_add (P 0) θ K (x 0) h1b h2b
    refine ⟨⟨fun t0 => (ih t0).1, ?_⟩, ?_⟩
    · simp only [fun t0 => (ih t0).2]
      exact h0.1
    · dsimp only [multiTreeExpect]
      simp only [fun t0 => (ih t0).2]
      exact h0.2

private lemma argMultiTree_fisherInfo_aux {E : ℕ} {S : Type*} [MeasurableSpace S]
    (θ : Fin E → ℝ) (K : ℕ) :
    ∀ (M : ℕ) (P : Fin M → EpochClockKernel E S) (x : Fin M → S) (w w' : Fin E),
      MultiTreeInt θ K M P x (fun ts => multiTreeTotalScore θ K M P x ts w) ∧
      multiTreeExpect θ K M P x (fun ts => multiTreeTotalScore θ K M P x ts w) = 0 ∧
      MultiTreeInt θ K M P x
        (fun ts => multiTreeTotalScore θ K M P x ts w * multiTreeTotalScore θ K M P x ts w') ∧
      multiTreeExpect θ K M P x
        (fun ts => multiTreeTotalScore θ K M P x ts w * multiTreeTotalScore θ K M P x ts w') =
        if w = w' then
          ∑ m : Fin M, (P m).seqExpect θ K (x m) (fun t => (P m).totalCoal K (x m) t w)
        else 0 := by
  intro M
  induction M with
  | zero =>
    intro P x w w'
    refine ⟨trivial, ?_, trivial, ?_⟩
    · simp [multiTreeExpect, multiTreeTotalScore]
    · simp [multiTreeExpect, multiTreeTotalScore]
  | succ M ih =>
    intro P x w w'
    have hsplit : ∀ (u : Fin E) (t0 : Fin K → ℝ) (ts : Fin M → Fin K → ℝ),
        multiTreeTotalScore θ K (M + 1) P x (Fin.cons t0 ts) u =
          (P 0).totalScore θ K (x 0) t0 u +
          multiTreeTotalScore θ K M (Fin.tail P) (Fin.tail x) ts u := by
      intro u t0 ts
      unfold multiTreeTotalScore
      rw [Fin.sum_univ_succ]
      simp [Fin.tail]
    have hmean_step : ∀ u : Fin E,
        MultiTreeInt θ K (M + 1) P x (fun ts => multiTreeTotalScore θ K (M + 1) P x ts u) ∧
        multiTreeExpect θ K (M + 1) P x
          (fun ts => multiTreeTotalScore θ K (M + 1) P x ts u) = 0 := by
      intro u
      have hinner : ∀ t0 : Fin K → ℝ,
          MultiTreeInt θ K M (Fin.tail P) (Fin.tail x)
            (fun ts => multiTreeTotalScore θ K (M + 1) P x (Fin.cons t0 ts) u) ∧
          multiTreeExpect θ K M (Fin.tail P) (Fin.tail x)
            (fun ts => multiTreeTotalScore θ K (M + 1) P x (Fin.cons t0 ts) u) =
            (P 0).totalScore θ K (x 0) t0 u := by
        intro t0
        have heq : (fun ts => multiTreeTotalScore θ K (M + 1) P x (Fin.cons t0 ts) u) =
            fun ts => (P 0).totalScore θ K (x 0) t0 u +
              multiTreeTotalScore θ K M (Fin.tail P) (Fin.tail x) ts u :=
          funext fun ts => hsplit u t0 ts
        rw [heq]
        have hc := multiTreeInt_const θ K M (Fin.tail P) (Fin.tail x)
          ((P 0).totalScore θ K (x 0) t0 u)
        have hih := ih (Fin.tail P) (Fin.tail x) u u
        have hadd := multiTreeInt_add θ K M (Fin.tail P) (Fin.tail x) hc.1 hih.1
        exact ⟨hadd.1, by rw [hadd.2, hc.2, hih.2.1, add_zero]⟩
      refine ⟨⟨fun t0 => (hinner t0).1, ?_⟩, ?_⟩
      · simp only [fun t0 => (hinner t0).2]
        exact (seqInt_totalScore_and_mul (P 0) θ K (x 0) u u).1
      · dsimp only [multiTreeExpect]
        simp only [fun t0 => (hinner t0).2]
        exact (kingman_epoch_fisher_info_diagonal (P 0) θ K (x 0) u u).1
    set tailVal : ℝ :=
      if w = w' then
        ∑ m : Fin M,
          (Fin.tail P m).seqExpect θ K (Fin.tail x m)
            (fun t => (Fin.tail P m).totalCoal K (Fin.tail x m) t w)
      else 0
    have hprod_inner : ∀ t0 : Fin K → ℝ,
        MultiTreeInt θ K M (Fin.tail P) (Fin.tail x)
          (fun ts => multiTreeTotalScore θ K (M + 1) P x (Fin.cons t0 ts) w *
            multiTreeTotalScore θ K (M + 1) P x (Fin.cons t0 ts) w') ∧
        multiTreeExpect θ K M (Fin.tail P) (Fin.tail x)
          (fun ts => multiTreeTotalScore θ K (M + 1) P x (Fin.cons t0 ts) w *
            multiTreeTotalScore θ K (M + 1) P x (Fin.cons t0 ts) w') =
          (P 0).totalScore θ K (x 0) t0 w * (P 0).totalScore θ K (x 0) t0 w' + tailVal := by
      intro t0
      have heq : (fun ts =>
            multiTreeTotalScore θ K (M + 1) P x (Fin.cons t0 ts) w *
              multiTreeTotalScore θ K (M + 1) P x (Fin.cons t0 ts) w') =
          fun ts =>
            (((P 0).totalScore θ K (x 0) t0 w * (P 0).totalScore θ K (x 0) t0 w' +
              (P 0).totalScore θ K (x 0) t0 w *
                multiTreeTotalScore θ K M (Fin.tail P) (Fin.tail x) ts w') +
              (P 0).totalScore θ K (x 0) t0 w' *
                multiTreeTotalScore θ K M (Fin.tail P) (Fin.tail x) ts w) +
              multiTreeTotalScore θ K M (Fin.tail P) (Fin.tail x) ts w *
                multiTreeTotalScore θ K M (Fin.tail P) (Fin.tail x) ts w' := by
        funext ts
        rw [hsplit w t0 ts, hsplit w' t0 ts]
        ring
      rw [heq]
      have h1 := multiTreeInt_const θ K M (Fin.tail P) (Fin.tail x)
        ((P 0).totalScore θ K (x 0) t0 w * (P 0).totalScore θ K (x 0) t0 w')
      have hih_w' := ih (Fin.tail P) (Fin.tail x) w' w'
      have hih_w := ih (Fin.tail P) (Fin.tail x) w w'
      have h2 := multiTreeInt_const_mul θ K M (Fin.tail P) (Fin.tail x)
        ((P 0).totalScore θ K (x 0) t0 w) hih_w'.1
      have h3 := multiTreeInt_const_mul θ K M (Fin.tail P) (Fin.tail x)
        ((P 0).totalScore θ K (x 0) t0 w') hih_w.1
      have h12 := multiTreeInt_add θ K M (Fin.tail P) (Fin.tail x) h1.1 h2.1
      have h123 := multiTreeInt_add θ K M (Fin.tail P) (Fin.tail x) h12.1 h3.1
      have h1234 := multiTreeInt_add θ K M (Fin.tail P) (Fin.tail x) h123.1 hih_w.2.2.1
      refine ⟨h1234.1, ?_⟩
      rw [h1234.2, h123.2, h12.2, h1.2, h2.2, h3.2, hih_w'.2.1, hih_w.2.1, hih_w.2.2.2]
      dsimp only [tailVal]
      ring
    have houter_add := seqInt_add (P 0) θ K (x 0)
      (seqInt_totalScore_and_mul (P 0) θ K (x 0) w w').2
      (seqInt_const (P 0) θ K (x 0) tailVal).1
    refine ⟨(hmean_step w).1, (hmean_step w).2, ⟨fun t0 => (hprod_inner t0).1, ?_⟩, ?_⟩
    · simp only [fun t0 => (hprod_inner t0).2]
      exact houter_add.1
    · dsimp only [multiTreeExpect]
      simp only [fun t0 => (hprod_inner t0).2]
      rw [houter_add.2, (seqInt_const (P 0) θ K (x 0) tailVal).2,
        (kingman_epoch_fisher_info_diagonal (P 0) θ K (x 0) w w').2]
      dsimp only [tailVal]
      by_cases hww' : w = w'
      · simp only [hww', ↓reduceIte]
        rw [Fin.sum_univ_succ]
        rfl
      · simp [hww']

theorem argMultiTree_fisherInfo_eq_sum {E : ℕ} {S : Type*} [MeasurableSpace S]
    (θ : Fin E → ℝ) (K M : ℕ)
    (P : Fin M → EpochClockKernel E S) (x : Fin M → S) (w w' : Fin E) :
    multiTreeExpect θ K M P x (fun ts => multiTreeTotalScore θ K M P x ts w) = 0 ∧
    multiTreeExpect θ K M P x
      (fun ts => multiTreeTotalScore θ K M P x ts w * multiTreeTotalScore θ K M P x ts w') =
      if w = w' then
        ∑ m : Fin M, (P m).seqExpect θ K (x m) (fun t => (P m).totalCoal K (x m) t w)
      else 0 :=
  ⟨(argMultiTree_fisherInfo_aux θ K M P x w w').2.1,
    (argMultiTree_fisherInfo_aux θ K M P x w w').2.2.2⟩

theorem argIdenticalMultiTree_fisherInfo_eq_mul {E : ℕ} {S : Type*} [MeasurableSpace S]
    (θ : Fin E → ℝ) (K M : ℕ) (P₀ : EpochClockKernel E S) (x₀ : S) (w : Fin E) :
    multiTreeExpect θ K M (fun _ => P₀) (fun _ => x₀)
      (fun ts =>
        multiTreeTotalScore θ K M (fun _ => P₀) (fun _ => x₀) ts w *
          multiTreeTotalScore θ K M (fun _ => P₀) (fun _ => x₀) ts w) =
      (M : ℝ) * P₀.seqExpect θ K x₀ (fun t => P₀.totalCoal K x₀ t w) := by
  have h := (argMultiTree_fisherInfo_eq_sum θ K M (fun _ => P₀) (fun _ => x₀) w w).2
  simpa [Finset.sum_const, nsmul_eq_mul] using h

private lemma argMultiTree_expectedTotalCoal_aux {E : ℕ} {S : Type*} [MeasurableSpace S]
    (θ : Fin E → ℝ) (K : ℕ) :
    ∀ (M : ℕ) (P : Fin M → EpochClockKernel E S) (x : Fin M → S) (w : Fin E),
      MultiTreeInt θ K M P x (fun ts => multiTreeTotalCoal K M P x ts w) ∧
      multiTreeExpect θ K M P x (fun ts => multiTreeTotalCoal K M P x ts w) =
        ∑ m : Fin M, (P m).seqExpect θ K (x m) (fun t => (P m).totalCoal K (x m) t w) := by
  intro M
  induction M with
  | zero =>
    intro P x w
    exact ⟨trivial, by simp [multiTreeExpect, multiTreeTotalCoal]⟩
  | succ M ih =>
    intro P x w
    have hsplit : ∀ (t0 : Fin K → ℝ) (ts : Fin M → Fin K → ℝ),
        multiTreeTotalCoal K (M + 1) P x (Fin.cons t0 ts) w =
          (P 0).totalCoal K (x 0) t0 w +
          multiTreeTotalCoal K M (Fin.tail P) (Fin.tail x) ts w := by
      intro t0 ts
      unfold multiTreeTotalCoal
      rw [Fin.sum_univ_succ]
      simp [Fin.tail]
    set tailCoal : ℝ :=
      ∑ m : Fin M,
        (Fin.tail P m).seqExpect θ K (Fin.tail x m)
          (fun t => (Fin.tail P m).totalCoal K (Fin.tail x m) t w)
    have hinner : ∀ t0 : Fin K → ℝ,
        MultiTreeInt θ K M (Fin.tail P) (Fin.tail x)
          (fun ts => multiTreeTotalCoal K (M + 1) P x (Fin.cons t0 ts) w) ∧
        multiTreeExpect θ K M (Fin.tail P) (Fin.tail x)
          (fun ts => multiTreeTotalCoal K (M + 1) P x (Fin.cons t0 ts) w) =
          (P 0).totalCoal K (x 0) t0 w + tailCoal := by
      intro t0
      have heq : (fun ts => multiTreeTotalCoal K (M + 1) P x (Fin.cons t0 ts) w) =
          fun ts => (P 0).totalCoal K (x 0) t0 w +
            multiTreeTotalCoal K M (Fin.tail P) (Fin.tail x) ts w :=
        funext fun ts => hsplit t0 ts
      rw [heq]
      have hc := multiTreeInt_const θ K M (Fin.tail P) (Fin.tail x) ((P 0).totalCoal K (x 0) t0 w)
      have hih := ih (Fin.tail P) (Fin.tail x) w
      have hadd := multiTreeInt_add θ K M (Fin.tail P) (Fin.tail x) hc.1 hih.1
      exact ⟨hadd.1, by rw [hadd.2, hc.2, hih.2]⟩
    have houter := seqInt_add (P 0) θ K (x 0)
      ((totalCoal_meas_bdd_int (P 0) θ w K).2.2 (x 0))
      (seqInt_const (P 0) θ K (x 0) tailCoal).1
    refine ⟨⟨fun t0 => (hinner t0).1, ?_⟩, ?_⟩
    · simp only [fun t0 => (hinner t0).2]
      exact houter.1
    · dsimp only [multiTreeExpect]
      simp only [fun t0 => (hinner t0).2]
      rw [houter.2, (seqInt_const (P 0) θ K (x 0) tailCoal).2, Fin.sum_univ_succ]
      rfl

theorem argMultiTree_expectedTotalCoal_eq_sum {E : ℕ} {S : Type*} [MeasurableSpace S]
    (θ : Fin E → ℝ) (K M : ℕ)
    (P : Fin M → EpochClockKernel E S) (x : Fin M → S) (w : Fin E) :
    multiTreeExpect θ K M P x (fun ts => multiTreeTotalCoal K M P x ts w) =
      ∑ m : Fin M, (P m).seqExpect θ K (x m) (fun t => (P m).totalCoal K (x m) t w) :=
  (argMultiTree_expectedTotalCoal_aux θ K M P x w).2

end MultiTreeFisherInformation

section RecombinationLimitedHorizon

def recombAvgCorr (u : ℝ) : ℝ :=
  if u = 0 then 1 else 2 * (u - 1 + Real.exp (-u)) / u ^ 2

theorem recomb_double_integral_eq {a L : ℝ} (ha : 0 < a) (hL : 0 < L) :
    (1 / L ^ 2) * ∫ x in (0 : ℝ)..L, (∫ y in (0 : ℝ)..L, Real.exp (-a * |x - y|)) =
      recombAvgCorr (a * L) := by
  have hinner : ∀ x ∈ Set.uIcc (0 : ℝ) L,
      ∫ y in (0 : ℝ)..L, Real.exp (-a * |x - y|) =
        (1 / a) * (2 - Real.exp (-a * x) - Real.exp (-a * (L - x))) := by
    intro x hx
    rw [Set.uIcc_of_le hL.le] at hx
    have hcont : Continuous (fun y : ℝ => Real.exp (-a * |x - y|)) := by fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (b := x) (hcont.intervalIntegrable 0 x) (hcont.intervalIntegrable x L)]
    have hleft : ∫ y in (0 : ℝ)..x, Real.exp (-a * |x - y|) =
        (1 / a) * (1 - Real.exp (-a * x)) := by
      have hcongr : ∫ y in (0 : ℝ)..x, Real.exp (-a * |x - y|) =
          ∫ y in (0 : ℝ)..x, Real.exp (-a * (x - y)) := by
        refine intervalIntegral.integral_congr fun y hy => ?_
        rw [Set.uIcc_of_le hx.1] at hy
        rw [abs_of_nonneg (sub_nonneg.mpr hy.2)]
      rw [hcongr]
      have hd : ∀ y ∈ Set.uIcc (0 : ℝ) x,
          HasDerivAt (fun s => (1 / a) * Real.exp (-a * (x - s)))
            (Real.exp (-a * (x - y))) y := by
        intro y _
        have hlin : HasDerivAt (fun s => -a * (x - s)) a y := by
          have h1 : HasDerivAt (fun s => x - s) (-1) y := by
            simpa using (hasDerivAt_id y).const_sub x
          convert h1.const_mul (-a) using 1
          ring
        convert (hlin.exp).const_mul (1 / a) using 1
        field_simp [ha.ne']
      have hint : IntervalIntegrable (fun y => Real.exp (-a * (x - y))) volume 0 x :=
        (by fun_prop : Continuous fun y => Real.exp (-a * (x - y))).intervalIntegrable 0 x
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
      simp
      ring
    have hright : ∫ y in x..L, Real.exp (-a * |x - y|) =
        (1 / a) * (1 - Real.exp (-a * (L - x))) := by
      have hcongr : ∫ y in x..L, Real.exp (-a * |x - y|) =
          ∫ y in x..L, Real.exp (-a * (y - x)) := by
        refine intervalIntegral.integral_congr fun y hy => ?_
        rw [Set.uIcc_of_le hx.2] at hy
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hy.1)]
      rw [hcongr]
      have hd : ∀ y ∈ Set.uIcc x L,
          HasDerivAt (fun s => -(1 / a) * Real.exp (-a * (s - x)))
            (Real.exp (-a * (y - x))) y := by
        intro y _
        have hlin : HasDerivAt (fun s => -a * (s - x)) (-a) y := by
          have h1 : HasDerivAt (fun s => s - x) 1 y := by
            simpa using (hasDerivAt_id y).sub_const x
          convert h1.const_mul (-a) using 1
          ring
        convert (hlin.exp).const_mul (-(1 / a)) using 1
        field_simp [ha.ne']
      have hint : IntervalIntegrable (fun y => Real.exp (-a * (y - x))) volume x L :=
        (by fun_prop : Continuous fun y => Real.exp (-a * (y - x))).intervalIntegrable x L
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
      simp
      ring
    rw [hleft, hright]
    ring
  rw [intervalIntegral.integral_congr hinner]
  have hd_outer : ∀ x ∈ Set.uIcc (0 : ℝ) L,
      HasDerivAt
        (fun s => (1 / a) * (2 * s + (1 / a) * Real.exp (-a * s) -
          (1 / a) * Real.exp (-a * (L - s))))
        ((1 / a) * (2 - Real.exp (-a * x) - Real.exp (-a * (L - x)))) x := by
    intro x _
    have h1 : HasDerivAt (fun s => 2 * s) 2 x := by
      simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
    have h2 : HasDerivAt (fun s => (1 / a) * Real.exp (-a * s)) (-Real.exp (-a * x)) x := by
      have hl : HasDerivAt (fun s => -a * s) (-a) x := by
        simpa using (hasDerivAt_id x).const_mul (-a)
      convert (hl.exp).const_mul (1 / a) using 1
      field_simp [ha.ne']
    have h3 : HasDerivAt (fun s => (1 / a) * Real.exp (-a * (L - s)))
        (Real.exp (-a * (L - x))) x := by
      have hl : HasDerivAt (fun s => -a * (L - s)) a x := by
        have hs : HasDerivAt (fun s => L - s) (-1) x := by
          simpa using (hasDerivAt_id x).const_sub L
        convert hs.const_mul (-a) using 1
        ring
      convert (hl.exp).const_mul (1 / a) using 1
      field_simp [ha.ne']
    convert ((h1.add h2).sub h3).const_mul (1 / a) using 1
  have hint_outer : IntervalIntegrable
      (fun x => (1 / a) * (2 - Real.exp (-a * x) - Real.exp (-a * (L - x)))) volume 0 L :=
    (by fun_prop : Continuous fun x =>
      (1 / a) * (2 - Real.exp (-a * x) - Real.exp (-a * (L - x)))).intervalIntegrable 0 L
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_outer hint_outer]
  have haL : a * L ≠ 0 := (mul_pos ha hL).ne'
  unfold recombAvgCorr
  rw [ite_eq_right haL]
  simp only [mul_zero, sub_zero, sub_self, Real.exp_zero, zero_add]
  have hneg : -(a * L) = -a * L := by ring
  rw [hneg]
  field_simp [ha.ne', hL.ne']
  ring

theorem recombAvgCorr_ge_inv_one_add_half {u : ℝ} (hu : 0 ≤ u) :
    1 / (1 + u / 2) ≤ recombAvgCorr u := by
  by_cases hu0 : u = 0
  · subst hu0
    unfold recombAvgCorr
    norm_num
  · have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
    unfold recombAvgCorr
    rw [ite_eq_right hu0]
    let g : ℝ → ℝ := fun x => (2 + x) - (2 - x) * Real.exp x
    have hdg : ∀ x : ℝ, HasDerivAt g (1 + (x - 1) * Real.exp x) x := by
      intro x
      have h1 : HasDerivAt (fun s => 2 + s) 1 x := by
        simpa using (hasDerivAt_id x).const_add (2 : ℝ)
      have h2 : HasDerivAt (fun s => 2 - s) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub (2 : ℝ)
      have h3 : HasDerivAt Real.exp (Real.exp x) x := Real.hasDerivAt_exp x
      convert h1.sub (h2.mul h3) using 1
      ring
    have hmono : MonotoneOn g (Set.Ici (0 : ℝ)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x _ => (hdg x).differentiableAt.continuousAt.continuousWithinAt)
        (fun x _ => (hdg x).differentiableAt.differentiableWithinAt) ?_
      intro x _
      rw [(hdg x).deriv]
      have hexp := Real.add_one_le_exp (-x)
      have hmul := mul_le_mul_of_nonneg_right hexp (Real.exp_pos x).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
      linarith
    have hg0 : g 0 = 0 := by
      dsimp [g]
      norm_num
    have hgu : 0 ≤ g u := by
      rw [← hg0]
      exact hmono le_rfl hu hu
    have hnum : 0 ≤ (2 + u) * Real.exp (-u) - (2 - u) := by
      have hmul := mul_le_mul_of_nonneg_right hgu (Real.exp_pos (-u)).le
      dsimp [g] at hmul
      have hcancel : ((2 + u) - (2 - u) * Real.exp u) * Real.exp (-u) =
          (2 + u) * Real.exp (-u) - (2 - u) := by
        calc ((2 + u) - (2 - u) * Real.exp u) * Real.exp (-u)
            = (2 + u) * Real.exp (-u) - (2 - u) * (Real.exp u * Real.exp (-u)) := by ring
          _ = (2 + u) * Real.exp (-u) - (2 - u) * 1 := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          _ = (2 + u) * Real.exp (-u) - (2 - u) := by ring
      linarith
    have hden1 : 0 < 1 + u / 2 := by linarith
    have hden2 : 0 < u ^ 2 := sq_pos_of_pos hu_pos
    rw [div_le_div_iff₀ hden1 hden2]
    nlinarith

theorem recombAvgCorr_ge_inv_one_add {u : ℝ} (hu : 0 ≤ u) :
    1 / (1 + u) ≤ recombAvgCorr u := by
  calc 1 / (1 + u) ≤ 1 / (1 + u / 2) :=
        div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
    _ ≤ recombAvgCorr u := recombAvgCorr_ge_inv_one_add_half hu

def argEffectiveTrees (σ_sq V_L : ℝ) : ℝ :=
  σ_sq / V_L

theorem argEffectiveTrees_le_one_add_recomb {σ_sq V_L c0 ρ L : ℝ}
    (hσ : 0 < σ_sq) (hV : 0 < V_L) (hc0 : 0 ≤ c0) (hρ : 0 ≤ ρ) (hL : 0 ≤ L)
    (hbound : σ_sq * recombAvgCorr (c0 * (ρ * L)) ≤ V_L) :
    argEffectiveTrees σ_sq V_L ≤ 1 + (c0 / 2) * (ρ * L) ∧
    argEffectiveTrees σ_sq V_L ≤ 1 + c0 * (ρ * L) := by
  have hu : 0 ≤ c0 * (ρ * L) := mul_nonneg hc0 (mul_nonneg hρ hL)
  have hcorr := recombAvgCorr_ge_inv_one_add_half hu
  have hden : 0 < 1 + c0 * (ρ * L) / 2 := by linarith
  have h1 : σ_sq / (1 + c0 * (ρ * L) / 2) ≤ V_L := by
    calc σ_sq / (1 + c0 * (ρ * L) / 2)
        = σ_sq * (1 / (1 + c0 * (ρ * L) / 2)) := by ring
      _ ≤ σ_sq * recombAvgCorr (c0 * (ρ * L)) := mul_le_mul_of_nonneg_left hcorr hσ.le
      _ ≤ V_L := hbound
  have hhalf : argEffectiveTrees σ_sq V_L ≤ 1 + (c0 / 2) * (ρ * L) := by
    unfold argEffectiveTrees
    rw [div_le_iff₀ hV]
    rw [div_le_iff₀ hden] at h1
    linarith
  exact ⟨hhalf, by linarith⟩

theorem kingmanHorizonConst_lt_three (n : ℕ) : kingmanHorizonConst n < 3 := by
  unfold kingmanHorizonConst
  have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [div_lt_iff₀ hden]
  linarith

theorem arg_recomb_limited_horizon {n : ℕ} (hn : 2 ≤ n)
    {M_eff c0 ρ L c : ℝ} (hc0 : 0 < c0) (hρ : 0 ≤ ρ) (hL : 0 ≤ L) (hc : 0 < c)
    (hMeff_lo : 5 * c ≤ M_eff) (hMeff_hi : M_eff ≤ 1 + c0 * (ρ * L)) :
    ∃! t_plus : ℝ, 1 ≤ t_plus ∧ M_eff * kingmanDoublingCoal n t_plus = c ∧
      |t_plus - Real.log (kingmanHorizonConst n * M_eff / c)| ≤ 55 / 100 ∧
      t_plus ≤ Real.log (kingmanHorizonConst n * (1 + c0 * (ρ * L)) / c) + 55 / 100 := by
  have hMeff_pos : 0 < M_eff := by linarith
  have han_pos : 0 < kingmanHorizonConst n := by
    unfold kingmanHorizonConst
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact div_pos (by linarith) (by linarith)
  have hlog_le : Real.log (kingmanHorizonConst n * M_eff / c) ≤
      Real.log (kingmanHorizonConst n * (1 + c0 * (ρ * L)) / c) := by
    refine Real.log_le_log (div_pos (mul_pos han_pos hMeff_pos) hc) ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hMeff_hi han_pos.le) hc.le
  have _ : 0 ≤ c0 * (ρ * L) := mul_nonneg hc0.le (mul_nonneg hρ hL)
  rcases unconditional_kingman_logarithmic_horizon hn hMeff_pos hc hMeff_lo with
    ⟨t_plus, ⟨ht1, hteq, htband⟩, huniq⟩
  have ht_ub : t_plus ≤ Real.log (kingmanHorizonConst n * (1 + c0 * (ρ * L)) / c) + 55 / 100 := by
    linarith [(abs_le.mp htband).2, hlog_le]
  refine ⟨t_plus, ⟨ht1, hteq, htband, ht_ub⟩, ?_⟩
  intro y ⟨hy1, hyeq, hyband, _⟩
  exact huniq y ⟨hy1, hyeq, hyband⟩

theorem arg_recomb_horizon_le_saturated {n : ℕ} (hn : 2 ≤ n)
    {M_eff c0 ρ L c t_plus : ℝ} (hc0 : 0 < c0) (hρ : 0 ≤ ρ) (hL : 0 ≤ L) (hc : 0 < c)
    (hMeff_lo : 5 * c ≤ M_eff) (hMeff_hi : M_eff ≤ 1 + c0 * (ρ * L))
    (ht1 : 1 ≤ t_plus) (hteq : M_eff * kingmanDoublingCoal n t_plus = c) :
    ∃! t_max : ℝ, 1 ≤ t_max ∧
      (1 + c0 * (ρ * L)) * kingmanDoublingCoal n t_max = c ∧
      |t_max - Real.log (kingmanHorizonConst n * (1 + c0 * (ρ * L)) / c)| ≤ 55 / 100 ∧
      t_plus ≤ t_max := by
  have hMeff_pos : 0 < M_eff := by linarith
  have hMmax_lo : 5 * c ≤ 1 + c0 * (ρ * L) := hMeff_lo.trans hMeff_hi
  have hMmax_pos : 0 < 1 + c0 * (ρ * L) := by linarith
  have _ : 0 ≤ c0 * (ρ * L) := mul_nonneg hc0.le (mul_nonneg hρ hL)
  rcases unconditional_kingman_logarithmic_horizon hn hMmax_pos hc hMmax_lo with
    ⟨t_max, ⟨hm1, hmeq, hmband⟩, huniq⟩
  have hle : t_plus ≤ t_max := by
    by_contra hlt
    push Not at hlt
    have hanti := kingmanDoublingCoal_strictAntiOn hn hm1 ht1 hlt
    have hkd_pos : 0 < kingmanDoublingCoal n t_plus := by
      by_contra hnp
      push Not at hnp
      have : M_eff * kingmanDoublingCoal n t_plus ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hMeff_pos.le hnp
      linarith
    have hstep1 : c ≤ (1 + c0 * (ρ * L)) * kingmanDoublingCoal n t_plus := by
      rw [← hteq]
      exact mul_le_mul_of_nonneg_right hMeff_hi hkd_pos.le
    have hstep2 : (1 + c0 * (ρ * L)) * kingmanDoublingCoal n t_plus < c := by
      rw [← hmeq]
      exact mul_lt_mul_of_pos_left hanti hMmax_pos
    linarith
  refine ⟨t_max, ⟨hm1, hmeq, hmband, hle⟩, ?_⟩
  intro y ⟨hy1, hyeq, hyband, _⟩
  exact huniq y ⟨hy1, hyeq, hyband⟩

theorem arg_horizon_uniform_bound_all_sample_sizes {n : ℕ} (hn : 2 ≤ n)
    {M_eff c0 ρ L c t_plus : ℝ} (hc0 : 0 < c0) (hρ : 0 ≤ ρ) (hL : 0 ≤ L) (hc : 0 < c)
    (hMeff_lo : 5 * c ≤ M_eff) (hMeff_hi : M_eff ≤ 1 + c0 * (ρ * L))
    (ht1 : 1 ≤ t_plus) (hteq : M_eff * kingmanDoublingCoal n t_plus = c) :
    t_plus ≤ Real.log (3 * (1 + c0 * (ρ * L)) / c) + 55 / 100 := by
  rcases arg_recomb_limited_horizon hn hc0 hρ hL hc hMeff_lo hMeff_hi with
    ⟨t₀, ⟨ht0_1, ht0_eq, _, ht0_ub⟩, huniq⟩
  have hMeff_pos : 0 < M_eff := by linarith
  have hsame : t_plus = t₀ := by
    by_contra hne
    have hanti := kingmanDoublingCoal_strictAntiOn hn
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hanti ht1 ht0_1 hlt
      nlinarith [mul_lt_mul_of_pos_left this hMeff_pos]
    · have := hanti ht0_1 ht1 hgt
      nlinarith [mul_lt_mul_of_pos_left this hMeff_pos]
  rw [hsame]
  have han_pos : 0 < kingmanHorizonConst n := by
    unfold kingmanHorizonConst
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact div_pos (by linarith) (by linarith)
  have hMmax_pos : 0 < 1 + c0 * (ρ * L) := by linarith
  have hlog_le : Real.log (kingmanHorizonConst n * (1 + c0 * (ρ * L)) / c) ≤
      Real.log (3 * (1 + c0 * (ρ * L)) / c) := by
    refine Real.log_le_log (div_pos (mul_pos han_pos hMmax_pos) hc) ?_
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (kingmanHorizonConst_lt_three n).le hMmax_pos.le) hc.le
  linarith

theorem arg_beyond_horizon_impossibility {M n : ℕ} (hn : 2 ≤ n) (π : Law (Fin (M + 1)))
    {c0 ρ L t N₀ ε : ℝ} (hc0 : 0 ≤ c0) (hρ : 0 ≤ ρ) (hL : 0 ≤ L) (ht : 1 ≤ t)
    (hN₀ : 0 < N₀) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hmean : ∑ c : Fin (M + 1), π.mass c * (c.val : ℝ) ≤
      (1 + c0 * (ρ * L)) * kingmanDoublingCoal n t)
    (ht_deep : Real.log (kingmanHorizonConst n * (1 + c0 * (ρ * L)) * ε ^ 2 /
      ((1 - ε) * Real.log (9 / 8))) + 55 / 100 < t)
    (N_hat : Fin (M + 1) → ℝ → ℝ) (hmeas : ∀ c, Measurable (N_hat c)) :
    let N₁ := N₀ / (1 - ε) ^ 2
    (1 / 3 : ℝ) <
      max (epochFailureProb π N₀ ε N_hat) (epochFailureProb π N₁ ε N_hat) := by
  have han_pos : 0 < kingmanHorizonConst n := by
    unfold kingmanHorizonConst
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact div_pos (by linarith) (by linarith)
  have hMmax_pos : 0 < 1 + c0 * (ρ * L) := by
    have : 0 ≤ c0 * (ρ * L) := mul_nonneg hc0 (mul_nonneg hρ hL)
    linarith
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε.2
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε.1
  have hlog98 : 0 < Real.log (9 / 8 : ℝ) := Real.log_pos (by norm_num)
  set A : ℝ := kingmanHorizonConst n * (1 + c0 * (ρ * L)) * ε ^ 2 /
    ((1 - ε) * Real.log (9 / 8))
  have hA_pos : 0 < A := div_pos (mul_pos (mul_pos han_pos hMmax_pos) hε2) (mul_pos h1ε hlog98)
  have hexp_lt : Real.exp (-t + 55 / 100) < A⁻¹ := by
    have hlt : -t + 55 / 100 < -Real.log A := by linarith
    have hexp := Real.exp_lt_exp.mpr hlt
    rwa [Real.exp_neg, Real.exp_log hA_pos] at hexp
  have hsmall : (∑ c : Fin (M + 1), π.mass c * (c.val : ℝ)) * ε ^ 2 <
      (1 - ε) * Real.log (9 / 8) := by
    have hkd_le := (kingmanDoublingCoal_envelope_055 hn ht).2
    have hstep1 : (∑ c : Fin (M + 1), π.mass c * (c.val : ℝ)) * ε ^ 2 ≤
        (1 + c0 * (ρ * L)) * (Real.exp (-t + 55 / 100) * kingmanHorizonConst n) * ε ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_right hmean hε2.le
      have h2 := mul_le_mul_of_nonneg_left hkd_le hMmax_pos.le
      exact h1.trans (mul_le_mul_of_nonneg_right h2 hε2.le)
    have hstep2 : (1 + c0 * (ρ * L)) * (Real.exp (-t + 55 / 100) * kingmanHorizonConst n) * ε ^ 2 <
        (1 + c0 * (ρ * L)) * (A⁻¹ * kingmanHorizonConst n) * ε ^ 2 := by
      have h1 := mul_lt_mul_of_pos_right hexp_lt han_pos
      have h2 := mul_lt_mul_of_pos_left h1 hMmax_pos
      exact mul_lt_mul_of_pos_right h2 hε2
    have heq : (1 + c0 * (ρ * L)) * (A⁻¹ * kingmanHorizonConst n) * ε ^ 2 =
        (1 - ε) * Real.log (9 / 8) := by
      dsimp only [A]
      field_simp [han_pos.ne', hMmax_pos.ne', hε.1.ne', hε2.ne', h1ε.ne', hlog98.ne']
    linarith
  exact unconditional_epoch_size_impossibility π hN₀ hε hsmall N_hat hmeas

theorem arg_beyond_uniform_horizon_impossibility {M n : ℕ} (hn : 2 ≤ n) (π : Law (Fin (M + 1)))
    {c0 ρ L t N₀ ε : ℝ} (hc0 : 0 ≤ c0) (hρ : 0 ≤ ρ) (hL : 0 ≤ L) (ht : 1 ≤ t)
    (hN₀ : 0 < N₀) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hmean : ∑ c : Fin (M + 1), π.mass c * (c.val : ℝ) ≤
      (1 + c0 * (ρ * L)) * kingmanDoublingCoal n t)
    (ht_deep : Real.log (3 * (1 + c0 * (ρ * L)) * ε ^ 2 /
      ((1 - ε) * Real.log (9 / 8))) + 55 / 100 < t)
    (N_hat : Fin (M + 1) → ℝ → ℝ) (hmeas : ∀ c, Measurable (N_hat c)) :
    let N₁ := N₀ / (1 - ε) ^ 2
    (1 / 3 : ℝ) <
      max (epochFailureProb π N₀ ε N_hat) (epochFailureProb π N₁ ε N_hat) := by
  have han_pos : 0 < kingmanHorizonConst n := by
    unfold kingmanHorizonConst
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact div_pos (by linarith) (by linarith)
  have hMmax_pos : 0 < 1 + c0 * (ρ * L) := by
    have : 0 ≤ c0 * (ρ * L) := mul_nonneg hc0 (mul_nonneg hρ hL)
    linarith
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε.2
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε.1
  have hlog98 : 0 < Real.log (9 / 8 : ℝ) := Real.log_pos (by norm_num)
  have hlog_le : Real.log (kingmanHorizonConst n * (1 + c0 * (ρ * L)) * ε ^ 2 /
        ((1 - ε) * Real.log (9 / 8))) ≤
      Real.log (3 * (1 + c0 * (ρ * L)) * ε ^ 2 / ((1 - ε) * Real.log (9 / 8))) := by
    refine Real.log_le_log
      (div_pos (mul_pos (mul_pos han_pos hMmax_pos) hε2) (mul_pos h1ε hlog98)) ?_
    refine div_le_div_of_nonneg_right ?_ (mul_pos h1ε hlog98).le
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (kingmanHorizonConst_lt_three n).le hMmax_pos.le) hε2.le
  exact arg_beyond_horizon_impossibility hn π hc0 hρ hL ht hN₀ hε hmean
    (by linarith) N_hat hmeas

end RecombinationLimitedHorizon

end Rhone.Statistics.ARG.DemographicInversion
