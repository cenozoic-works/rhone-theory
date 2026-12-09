/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.ARG.SegregatingSfsAbsorption
public import Rhone.Probability.ExponentialMomentFromTail

/-! # Exponential moment bounds for terminal segregating lengths -/

@[expose] public section

namespace Rhone.Coalescent

open Filter Finset MeasureTheory Rhone.Probability
open Rhone.MarkovChain.External.RandomTrees.Skorokhod
open scoped ENNReal

variable {α Ω : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace Ω]
local notation "Parts" => Finpartition (univ : Finset α)

private theorem truncatedSegregatingLengths_nonneg [TopologicalSpace Parts] {T : ℝ}
    (p : D T Parts) (i : SegregatingBins α) : 0 ≤ truncatedSegregatingLengths p i :=
  integral_nonneg fun _ => branchBinCount_nonneg _ _

private theorem truncatedSegregatingLengths_le [TopologicalSpace Parts] {T : ℝ} (hT : 0 ≤ T)
    (p : D T Parts) (i : SegregatingBins α) :
    truncatedSegregatingLengths p i ≤ Fintype.card α * T := by
  let κ := compactTimeVolume T
  have hv : κ Set.univ = ENNReal.ofReal T := by
    change compactTimeVolume T Set.univ = _
    rw [compactTimeVolume, comap_subtype_coe_apply measurableSet_Icc,
      Set.image_univ, Subtype.range_coe, Real.volume_Icc, sub_zero]
  let : IsFiniteMeasure κ := ⟨hv ▸ ENNReal.ofReal_lt_top⟩
  have hu : κ.real Set.univ = T := by
    rw [measureReal_def, hv, ENNReal.toReal_ofReal hT]
  have h := norm_integral_le_of_norm_le_const (μ := κ)
    (Eventually.of_forall (fun t : Set.Icc (0 : ℝ) T =>
        norm_branchBinCount_le ⟨i.val + 1, by have := i.isLt; omega⟩ (p t)))
  rw [hu] at h
  exact (le_abs_self _).trans h

private theorem clippedTotal_truncated_le [TopologicalSpace Parts] {T : ℝ} (hT : 0 ≤ T)
    (p : D T Parts) :
    (∑ i : SegregatingBins α, max (truncatedSegregatingLengths p i) 0) ≤
      ((Fintype.card (SegregatingBins α) : ℝ) * Fintype.card α + 1) * T := by
  calc
    _ ≤ ∑ _ : SegregatingBins α, (Fintype.card α : ℝ) * T := by
      apply sum_le_sum
      intro i _
      rw [max_eq_left (truncatedSegregatingLengths_nonneg p i)]
      exact truncatedSegregatingLengths_le hT p i
    _ ≤ _ := by
      simp only [sum_const, card_univ, nsmul_eq_mul, add_mul]
      linarith only [hT]

variable [MetricSpace (Finpartition (univ : Finset α))]
  [BorelSpace (Finpartition (univ : Finset α))]
  [∀ m : ℕ, MeasurableSpace (D (sfsHorizon m) (Finpartition (univ : Finset α)))]
  [∀ m : ℕ, BorelSpace (D (sfsHorizon m) (Finpartition (univ : Finset α)))]

omit [MeasurableSpace Ω] [BorelSpace (Finpartition (univ : Finset α))]
  [∀ m : ℕ, MeasurableSpace (D (sfsHorizon m) (Finpartition (univ : Finset α)))]
  [∀ m : ℕ, BorelSpace (D (sfsHorizon m) (Finpartition (univ : Finset α)))] in
theorem terminalSegregatingLengths_nonneg
    (path : (m : ℕ) → Ω → D (sfsHorizon m) Parts) (x : Ω) (i : SegregatingBins α) :
    0 ≤ terminalSegregatingLengths path x i := by
  classical
  unfold terminalSegregatingLengths firstSuccessfulTruncation
  split
  · exact truncatedSegregatingLengths_nonneg _ _
  · exact le_rfl

theorem terminalSegregatingLengthLaw_exponential_bound (μ : ProbabilityMeasure Ω)
    (path : (m : ℕ) → Ω → D (sfsHorizon m) Parts) (hp : ∀ m, Measurable (path m))
    (hc : ∀ᵐ x ∂μ.toMeasure, CoherentCoarsening path x) {D₀ a : ℝ} (hD : 0 < D₀) (ha : 0 < a)
    (htail : ∀ m, μ.toMeasure.real (sfsNotAbsorbed path m) ≤ D₀ * Real.exp (-(a * sfsHorizon m)))
    {s : ℝ} (hs : 0 < s)
    (hsa : s < a / ((Fintype.card (SegregatingBins α) : ℝ) * Fintype.card α + 1)) :
    let ν := μ.map (terminalSegregatingLengths path)
    let g (v : SegregatingBins α → ℝ) := ∑ i, max (v i) 0
    Integrable (fun x => Real.exp (s * g x)) ν.toMeasure ∧
      (∫ x, Real.exp (s * g x) ∂ν.toMeasure) ≤
        1 + ((D₀ + 1) * Real.exp a) * s /
          (a / ((Fintype.card (SegregatingBins α) : ℝ) * Fintype.card α + 1) - s) := by
  intro ν g
  let C := (Fintype.card (SegregatingBins α) : ℝ) * Fintype.card α + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hg : Measurable g := by dsimp [g]; fun_prop
  refine integrable_exp_mul_of_tail ν.toMeasure hg
    (Eventually.of_forall fun x => sum_nonneg fun j _ => le_max_right _ _) hs hsa
    (by positivity) ?_
  intro t ht
  by_cases htC : t < C
  · calc
      _ ≤ 1 := measureReal_le_one
      _ ≤ ((D₀ + 1) * Real.exp a) * Real.exp (-(a / C * t)) := by
        rw [mul_assoc, ← Real.exp_add]
        have ht' := mul_le_mul_of_nonneg_left ((div_lt_one hC).mpr htC).le ha.le
        have he : 0 ≤ a + -(a / C * t) := by
          rw [show a / C * t = a * (t / C) by ring]
          linarith only [ht']
        exact one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_exp he)
  · let n := ⌊t / C⌋₊
    let m := n - 1
    have hn : 1 ≤ n := (Nat.le_floor_iff' (by decide : (1 : ℕ) ≠ 0)).mpr
      (by simpa using (one_le_div hC).2 (le_of_not_gt htC))
    have hH : (n : ℝ) = sfsHorizon m := by
      rw [sfsHorizon, ← Nat.cast_one, ← Nat.cast_add]
      exact_mod_cast (Nat.sub_add_cancel hn).symm
    have hf : sfsHorizon m ≤ t / C := by
      rw [← hH]
      exact Nat.floor_le (div_nonneg ht.le hC.le)
    have hbound : C * sfsHorizon m ≤ t := by
      rw [mul_comm]
      exact (le_div_iff₀ hC).mp hf
    have hlow : t / C ≤ sfsHorizon m + 1 := by
      rw [← hH]
      exact (Nat.lt_floor_add_one _).le
    have hme := measurable_terminalSegregatingLengths path hp
    have hset : MeasurableSet {x | t < g x} := measurableSet_lt measurable_const hg
    change (Measure.map (terminalSegregatingLengths path) μ.toMeasure).real
      {x | t < g x} ≤ _
    rw [map_measureReal_apply hme hset]
    have hsub : ∀ᵐ p ∂μ.toMeasure, p ∈ (terminalSegregatingLengths path) ⁻¹' {x | t < g x} →
        p ∈ sfsNotAbsorbed path m := by
      filter_upwards [hc] with p hcoh hmem
      by_contra hn
      have he := terminalSegregatingLengths_eq_of_absorbed path p m hcoh hn
      change t < g (terminalSegregatingLengths path p) at hmem
      rw [he] at hmem
      exact (not_lt_of_ge ((clippedTotal_truncated_le (sfsHorizon_pos m).le _).trans hbound)) hmem
    calc
      _ ≤ μ.toMeasure.real (sfsNotAbsorbed path m) :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
      _ ≤ D₀ * Real.exp (-(a * sfsHorizon m)) := htail m
      _ ≤ ((D₀ + 1) * Real.exp a) * Real.exp (-(a / C * t)) := by
        rw [mul_assoc, ← Real.exp_add]
        apply mul_le_mul (by linarith : D₀ ≤ D₀ + 1) _ (Real.exp_pos _).le (by linarith)
        apply Real.exp_le_exp.mpr
        have h := mul_le_mul_of_nonneg_left hlow ha.le
        rw [show a / C * t = a * (t / C) by ring]
        linarith only [h]

end Rhone.Coalescent
