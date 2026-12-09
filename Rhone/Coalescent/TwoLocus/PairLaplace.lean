/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.TwoLocusArgBridge
public import Rhone.Coalescent.TypedSampling.SelectedPairClockSystem
public import Rhone.MarkovChain.BilinearForm.Block22

/-! # The three first-event equations for two sampled chromosomes -/

@[expose] public section

namespace Rhone.Coalescent.IntervalCounts

open Rhone.MarkovChain.ClosedForms Finset

private theorem pair_countPsi_step (ρ : ℝ) (hρ : 0 ≤ ρ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) {i j k : ℕ} (hi : i + k ≤ 2) (hj : j + k ≤ 2) :
    countCost a b (i,j,k) * boxExt (countPsi ρ hρ 2 a b) (i,j,k) =
      countGen ρ (boxExt (countPsi ρ hρ 2 a b)) (i,j,k) := by
  let z : CountBox 2 := (⟨i, by omega⟩, ⟨j, by omega⟩, ⟨k, by omega⟩)
  have hz : boxVal z = (i,j,k) := rfl
  have h := countCost_mul_laplace_eq_countGen (k := z) ρ hρ ha hb
    (by rwa [hz]) (by rwa [hz])
  change countCost a b (boxVal z) * countPsi ρ hρ 2 a b z = _ at h
  rw [← boxExt_boxVal (countPsi ρ hρ 2 a b) z, hz] at h
  exact h

private theorem pair_countPsi_complete (ρ : ℝ) (hρ : 0 ≤ ρ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) {i j k : ℕ} (hi : i + k ≤ 1) (hj : j + k ≤ 1) :
    boxExt (countPsi ρ hρ 2 a b) (i,j,k) = 1 := by
  let z : CountBox 2 := (⟨i, by omega⟩, ⟨j, by omega⟩, ⟨k, by omega⟩)
  have hz : boxVal z = (i,j,k) := rfl
  have hc : countCost a b (boxVal z) = 0 := by
    rw [hz]
    simp [countCost, show ¬2 ≤ i + k by omega, show ¬2 ≤ j + k by omega]
  rw [← hz, boxExt_boxVal]
  exact countChain_laplace_eq_one ρ hρ ha hb hc

private theorem one_active_pair_solve {θ ρ X Y : ℝ} (hθ : 0 ≤ θ) (hρ : 0 ≤ ρ)
    (hX : θ * X = (1 - X) + 2 * (Y - X))
    (hY : θ * Y = (1 - Y) + ρ / 2 * (X - Y)) :
    X = (1 + θ)⁻¹ ∧ Y = (1 + θ)⁻¹ := by
  have h0 : (3 + θ + ρ / 2) * ((1 + θ) * X - 1) = 0 := by
    linear_combination (1 + θ + ρ / 2) * hX + 2 * hY
  have hx := (mul_eq_zero.mp h0).resolve_left (by positivity)
  have hx' : X = (1 + θ)⁻¹ := by
    field_simp
    linarith
  refine ⟨hx', ?_⟩
  have he : (1 + θ + ρ / 2) * (Y - X) = 0 := by
    linear_combination hY - hx
  have hy := (mul_eq_zero.mp he).resolve_left (by positivity)
  linarith

theorem twoLocus_pair_countPsi_same_and_crossed (ρ : ℝ) (hρ : 0 ≤ ρ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    boxExt (countPsi ρ hρ 2 a b) (0,0,2) =
      (1 + a)⁻¹ * (1 + b)⁻¹ + kappa a b ρ 2 ∧
    boxExt (countPsi ρ hρ 2 a b) (1,1,1) =
      (1 + a)⁻¹ * (1 + b)⁻¹ +
        2 * (a + b + 6) * a * b / ((1 + a) * (1 + b) * Eblock a b ρ) ∧
    SelectedPairClockSystem a b ρ
      (boxExt (countPsi ρ hρ 2 a b) (2,2,0))
      (boxExt (countPsi ρ hρ 2 a b) (1,1,1))
      (boxExt (countPsi ρ hρ 2 a b) (0,0,2)) := by
  let ψ := boxExt (countPsi ρ hρ 2 a b)
  have hstep (i j k : ℕ) (hi : i + k ≤ 2) (hj : j + k ≤ 2) :
      countCost a b (i,j,k) * ψ (i,j,k) = countGen ρ ψ (i,j,k) :=
    pair_countPsi_step ρ hρ ha hb hi hj
  have hcomplete (i j k : ℕ) (hi : i + k ≤ 1) (hj : j + k ≤ 1) :
      ψ (i,j,k) = 1 :=
    pair_countPsi_complete ρ hρ ha hb hi hj
  have hc11 := hcomplete 1 1 0 (by decide) (by decide)
  have hc001 := hcomplete 0 0 1 (by decide) (by decide)
  have ha10 : a * ψ (2,1,0) = (1 - ψ (2,1,0)) + 2 * (ψ (1,0,1) - ψ (2,1,0)) := by
    have h := hstep 2 1 0 (by decide) (by decide)
    norm_num [countCost, countGen, recCounts, hc11] at h
    exact h
  have ha01 : a * ψ (1,0,1) = (1 - ψ (1,0,1)) + ρ / 2 * (ψ (2,1,0) - ψ (1,0,1)) := by
    simpa [countCost, countGen, recCounts, hc001] using hstep 1 0 1 (by decide) (by decide)
  have hb10 : b * ψ (1,2,0) = (1 - ψ (1,2,0)) + 2 * (ψ (0,1,1) - ψ (1,2,0)) := by
    have h := hstep 1 2 0 (by decide) (by decide)
    norm_num [countCost, countGen, recCounts, hc11] at h
    exact h
  have hb01 : b * ψ (0,1,1) = (1 - ψ (0,1,1)) + ρ / 2 * (ψ (1,2,0) - ψ (0,1,1)) := by
    simpa [countCost, countGen, recCounts, hc001] using hstep 0 1 1 (by decide) (by decide)
  obtain ⟨hA0,hA1⟩ := one_active_pair_solve ha hρ ha10 ha01
  obtain ⟨hB0,hB1⟩ := one_active_pair_solve hb hρ hb10 hb01
  let u := a + b
  let p := (1 + a)⁻¹ * (1 + b)⁻¹
  have hp : (1 + a)⁻¹ + (1 + b)⁻¹ = (u + 2) * p := by
    dsimp [u, p]
    field_simp
    ring
  have hcomp : 1 - (1 + u) * p = a * b * p := by
    dsimp [u, p]
    field_simp
    ring
  have h0 : (u + 6) * (ψ (2,2,0) - p) - 4 * (ψ (1,1,1) - p) = 0 := by
    have h := hstep 2 2 0 (by decide) (by decide)
    dsimp only [countCost, countGen, recCounts] at h
    norm_num [hA0, hB0] at h
    dsimp [u] at hp ⊢
    linear_combination h + hp
  have h1 : -(ρ/2) * (ψ (2,2,0) - p) + (u + 3 + ρ/2) * (ψ (1,1,1) - p) -
      (ψ (0,0,2) - p) = 0 := by
    have h := hstep 1 1 1 (by decide) (by decide)
    dsimp only [countCost, countGen, recCounts] at h
    norm_num [hA1, hB1] at h
    dsimp [u] at hp ⊢
    linear_combination h + hp
  have h2 : -ρ * (ψ (1,1,1) - p) + (u + 1 + ρ) * (ψ (0,0,2) - p) =
      a * b * p := by
    have h := hstep 0 0 2 (by decide) (by decide)
    dsimp only [countCost, countGen, recCounts] at h
    norm_num [hc001] at h
    dsimp [u] at hcomp ⊢
    linear_combination h + hcomp
  have he : 0 < Eblock a b ρ := by unfold Eblock; positivity
  have hsolve : Eblock a b ρ / 2 * (ψ (0,0,2) - p) =
      ((u + 6) * (u + 3 + ρ/2) - 2*ρ) * (a * b * p) := by
    dsimp only [u, Eblock]
    linear_combination (ρ^2/2) * h0 + (ρ*(a+b+6)) * h1 +
      ((a+b+6) * (a+b+3+ρ/2) - 2*ρ) * h2
  have hcross : Eblock a b ρ / 2 * (ψ (1,1,1) - p) =
      (u + 6) * (a * b * p) := by
    dsimp only [u, Eblock]
    linear_combination (ρ / 2 * (a + b + 1 + ρ)) * h0 +
      ((a + b + 6) * (a + b + 1 + ρ)) * h1 + (a + b + 6) * h2
  constructor
  · change ψ (0,0,2) = p + _
    have hk : kappa a b ρ 2 = a * b *
        ((a + b + 2) * ρ + 2 * (a + b + 3) * (a + b + 6)) /
        ((a + 1) * (b + 1) * Eblock a b ρ) := by
      unfold kappa wn
      field_simp
      ring
    rw [hk]
    dsimp [p, u] at hsolve ⊢
    field_simp
    field_simp at hsolve
    linear_combination ((1 + a) * (1 + b)) * hsolve
  · constructor
    · change ψ (1,1,1) = p + _
      dsimp [p, u] at hcross ⊢
      field_simp
      field_simp at hcross
      linear_combination hcross
    · change SelectedPairClockSystem a b ρ (ψ (2,2,0)) (ψ (1,1,1)) (ψ (0,0,2))
      refine ⟨?_, ?_, ?_⟩
      · dsimp [u] at h0 hp
        linear_combination h0 - hp
      · dsimp [u] at h1 hp
        linear_combination h1 - hp
      · dsimp [u] at h2 hcomp
        linear_combination h2 - hcomp

theorem twoLocus_pair_countPsi (ρ : ℝ) (hρ : 0 ≤ ρ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    boxExt (countPsi ρ hρ 2 a b) (0,0,2) =
      (1 + a)⁻¹ * (1 + b)⁻¹ + kappa a b ρ 2 :=
  (twoLocus_pair_countPsi_same_and_crossed ρ hρ ha hb).1

theorem twoLocus_crossed_pair_countPsi (ρ : ℝ) (hρ : 0 ≤ ρ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    boxExt (countPsi ρ hρ 2 a b) (1,1,1) =
      (1 + a)⁻¹ * (1 + b)⁻¹ + kappa a b ρ 1 := by
  rw [(twoLocus_pair_countPsi_same_and_crossed ρ hρ ha hb).2.1]
  unfold kappa wn
  congr 1
  field_simp
  ring

theorem twoLocus_disjoint_pair_countPsi (ρ : ℝ) (hρ : 0 ≤ ρ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    boxExt (countPsi ρ hρ 2 a b) (2,2,0) =
      (1 + a)⁻¹ * (1 + b)⁻¹ + kappa a b ρ 0 := by
  have h₀ := (twoLocus_pair_countPsi_same_and_crossed ρ hρ ha hb).2.2.1
  rw [twoLocus_crossed_pair_countPsi ρ hρ ha hb] at h₀
  have hp : (1 + a)⁻¹ + (1 + b)⁻¹ = (a + b + 2) * ((1 + a)⁻¹ * (1 + b)⁻¹) := by
    field_simp
    ring
  have hk : 4 * kappa a b ρ 1 = (a + b + 6) * kappa a b ρ 0 := by
    unfold kappa wn
    ring
  apply mul_left_cancel₀ (show a + b + 6 ≠ 0 by positivity)
  linear_combination h₀ + hp + hk

end Rhone.Coalescent.IntervalCounts
namespace Rhone.Coalescent.IntervalCounts

open Rhone.MarkovChain MeasureTheory Analysis.ExpNegMoment TwoLocusGenealogy
open Filter Topology Finset IntervalProcess
open scoped ENNReal

private theorem laplaceCost_eq_scaled_pairTimes {N : ℕ} (C : RateChain (ASt N))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (p : (ℕ → ASt N) × (ℕ → ℝ))
    (hp : ∀ k, 0 ≤ p.2 k) :
    C.laplaceCost (labCost a b) p =
      expNeg (ENNReal.ofReal a * C.timeBefore (lowA N) p +
        ENNReal.ofReal b * C.timeBefore (lowB N) p) := by
  let A : ℕ → ℝ≥0∞ := fun k =>
    if p.1 k ∈ lowA N then 0 else ENNReal.ofReal (1 * C.holdTime p k)
  let B : ℕ → ℝ≥0∞ := fun k =>
    if p.1 k ∈ lowB N then 0 else ENNReal.ofReal (1 * C.holdTime p k)
  let d : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal a * A k + ENNReal.ofReal b * B k
  have hdisc (k : ℕ) : C.discount (labCost a b) p k = expNeg (d k) := by
    have ht : 0 ≤ C.holdTime p k := div_nonneg (hp k) (C.rate_nonneg _)
    have hc : 0 ≤ labCost a b (p.1 k) :=
      countCost_nonneg ha hb _
    rw [RateChain.discount, max_eq_right (mul_nonneg hc ht)]
    have hd : d k = ENNReal.ofReal (labCost a b (p.1 k) * C.holdTime p k) := by
      rw [labCost_eq, add_mul, ENNReal.ofReal_add]
      · by_cases hA : p.1 k ∈ lowA N <;> by_cases hB : p.1 k ∈ lowB N <;>
          simp [d, A, B, hA, hB, ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb]
      · split_ifs <;> positivity
      · split_ifs <;> positivity
    rw [hd, expNeg_ofReal (mul_nonneg hc ht)]
  have hfin (n : ℕ) : C.discountUpTo (labCost a b) p n = expNeg (∑ k ∈ range n, d k) := by
    induction n with
    | zero => simp [RateChain.discountUpTo, expNeg_zero]
    | succ n ih =>
      have he : C.discountUpTo (labCost a b) p (n + 1) =
          C.discountUpTo (labCost a b) p n * C.discount (labCost a b) p n :=
        prod_range_succ _ _
      rw [he, ih, hdisc, sum_range_succ, expNeg_add (∑ k ∈ range n, d k) (d n)]
  have hs : ∑' k, d k = ENNReal.ofReal a * C.timeBefore (lowA N) p +
      ENNReal.ofReal b * C.timeBefore (lowB N) p := by
    simp only [d, ENNReal.tsum_add, ENNReal.tsum_mul_left]
    rfl
  have hL := tendsto_atTop_iInf (C.discountUpTo_antitone (labCost a b) p)
  have hR := (continuous_expNeg.tendsto _).comp (ENNReal.tendsto_nat_tsum d)
  rw [hs] at hR
  exact tendsto_nhds_unique hL (hR.congr fun n => (hfin n).symm)

theorem lintegral_scaled_timeBefore_startState (ρ : ℝ) (hρ : 0 ≤ ρ) (N : ℕ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∫⁻ p, expNeg (ENNReal.ofReal a *
          (argRateChain 0 0 ρ le_rfl le_rfl hρ).timeBefore (lowA N) p +
        ENNReal.ofReal b * (argRateChain 0 0 ρ le_rfl le_rfl hρ).timeBefore (lowB N) p)
      ∂((argRateChain 0 0 ρ le_rfl le_rfl hρ).jumpHoldLaw (startState N)) =
        ENNReal.ofReal (boxExt (countPsi ρ hρ N a b) (0,0,N)) := by
  set C := argRateChain (n := N) 0 0 ρ le_rfl le_rfl hρ
  calc
    _ = ∫⁻ p, C.laplaceCost (labCost a b) p ∂C.jumpHoldLaw (startState N) :=
      lintegral_congr_ae ((ae_clock_nonneg_of_jumpHoldLaw C (startState N)).mono fun p hp =>
        (laplaceCost_eq_scaled_pairTimes C ha hb p hp).symm)
    _ = _ := by
      have hle : ∫⁻ p, C.laplaceCost (labCost a b) p ∂C.jumpHoldLaw (startState N) ≤ 1 :=
        (lintegral_mono fun p => iInf_le _ 0).trans (C.lintegral_discountUpTo_le_one _ _ 0)
      rw [← astCounts_startState N,
        ← argRateChain_laplace_eq_countPsi ρ hρ ha hb (startState_wf N)]
      change _ = ENNReal.ofReal (∫⁻ p, C.laplaceCost (labCost a b) p
        ∂C.jumpHoldLaw (startState N)).toReal
      rw [ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hle)]

end Rhone.Coalescent.IntervalCounts

namespace Rhone.Coalescent.IntervalProcess

open Rhone.MarkovChain TwoLocusGenealogy MeasureTheory IntervalCounts Analysis.ExpNegMoment
open scoped ENNReal

private theorem arg_observed_pair_eq_iSup (ω : EventPath)
    (hω : ω 0 = (initialState 2, (0, .inl ()))) (q : GenomicProbe) :
    (⨆ i, ⨆ j, genealogyObservation 2 ω q i j) = genealogyObservation 2 ω q 0 1 := by
  have hdiag (i : Fin 2) : genealogyObservation 2 ω q i i = 0 := by
    apply le_antisymm _ zero_le
    unfold genealogyObservation
    refine iInf_le_of_le (0 : ℕ) ?_
    rw [ite_eq_left rfl, hω]
    change ENNReal.ofReal (0 : ℝ) ≤ 0
    simp
  have hsymm : genealogyObservation 2 ω q 1 0 = genealogyObservation 2 ω q 0 1 := by
    unfold genealogyObservation
    congr 1
    funext k
    by_cases h : ancestorLabel 2 ω q 1 k = ancestorLabel 2 ω q 0 k
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  refine le_antisymm (iSup_le fun i => iSup_le fun j => ?_)
    (le_iSup_of_le 0 (le_iSup_of_le 1 le_rfl))
  fin_cases i <;> fin_cases j
  · rw [hdiag]; exact zero_le
  · exact le_rfl
  · change genealogyObservation 2 ω q 1 0 ≤ genealogyObservation 2 ω q 0 1
    rw [hsymm]
  · rw [hdiag]; exact zero_le

theorem fullARG_two_probe_pair_laplace (R : ℝ) (hR : 0 ≤ R)
    (x y : GenomicProbe) (hxy : x < y) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∫⁻ g, expNeg (ENNReal.ofReal a * g x 0 1 + ENNReal.ofReal b * g y 0 1)
      ∂fullARGGenealogyLaw 2 R =
      ENNReal.ofReal
        ((1 + a)⁻¹ * (1 + b)⁻¹ +
          Rhone.MarkovChain.ClosedForms.kappa a b (R * ((y.val : ℝ) - (x.val : ℝ))) 2) := by
  let ρ := R * ((y.val : ℝ) - (x.val : ℝ))
  have hρ : 0 ≤ ρ := mul_nonneg hR (sub_nonneg.2 (by exact_mod_cast hxy.le))
  let Φ : ℝ≥0∞ × ℝ≥0∞ → ℝ≥0∞ :=
    fun p => expNeg (ENNReal.ofReal a * p.1 + ENNReal.ofReal b * p.2)
  have hΦ : Measurable Φ :=
    measurable_expNeg.comp ((measurable_fst.const_mul _).add (measurable_snd.const_mul _))
  let X : Genealogy 2 → ℝ≥0∞ × ℝ≥0∞ := fun g => (g x 0 1, g y 0 1)
  let Y : Genealogy 2 → ℝ≥0∞ × ℝ≥0∞ := fun g => (⨆ i, ⨆ j, g x i j, ⨆ i, ⨆ j, g y i j)
  have hev (q : GenomicProbe) (i j : Fin 2) : Measurable (fun g : Genealogy 2 => g q i j) :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp (measurable_pi_apply q))
  have hX : Measurable X := (hev x 0 1).prodMk (hev y 0 1)
  have hY : Measurable Y := (Measurable.iSup fun i => Measurable.iSup (hev x i)).prodMk
    (Measurable.iSup fun i => Measurable.iSup (hev y i))
  have hm : (fullARGGenealogyLaw 2 R).map X = (fullARGGenealogyLaw 2 R).map Y := by
    unfold fullARGGenealogyLaw
    rw [Measure.map_map hX (genealogyObservation_measurable 2),
      Measure.map_map hY (genealogyObservation_measurable 2)]
    apply Measure.map_congr
    filter_upwards [eventProcess_chronologicalAncestryPath 2 false R] with ω hω
    exact Prod.ext (arg_observed_pair_eq_iSup ω hω.1 x).symm
      (arg_observed_pair_eq_iSup ω hω.1 y).symm
  change ∫⁻ g, Φ (X g) ∂fullARGGenealogyLaw 2 R = _
  rw [← lintegral_map hΦ hX, hm]
  unfold Y
  rw [fullARG_mrcaTimes_law_eq_argRateChain 2 R hR x y hxy]
  change (∫⁻ p, Φ p ∂((argRateChain 0 0 ρ le_rfl le_rfl hρ).jumpHoldLaw
      (startState 2)).map (fun ω =>
        ((argRateChain 0 0 ρ le_rfl le_rfl hρ).timeBefore (lowA 2) ω,
          (argRateChain 0 0 ρ le_rfl le_rfl hρ).timeBefore (lowB 2) ω))) = _
  rw [lintegral_map hΦ ((measurable_timeBefore _ _).prodMk (measurable_timeBefore _ _))]
  change (∫⁻ p, expNeg (ENNReal.ofReal a *
      (argRateChain 0 0 ρ le_rfl le_rfl hρ).timeBefore (lowA 2) p +
      ENNReal.ofReal b * (argRateChain 0 0 ρ le_rfl le_rfl hρ).timeBefore (lowB 2) p)
      ∂((argRateChain 0 0 ρ le_rfl le_rfl hρ).jumpHoldLaw (startState 2))) = _
  rw [lintegral_scaled_timeBefore_startState ρ hρ 2 ha hb, twoLocus_pair_countPsi ρ hρ ha hb]

end Rhone.Coalescent.IntervalProcess
