/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.HouseOfCards.PersistenceTrap
public import Mathlib.Probability.Moments.SubGaussian

/-! # Hoeffding bounds for finite house-of-cards roster sampling -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain.HouseOfCards

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

private theorem iid_score_pop_tail {T : Type*} [MeasurableSpace T]
    (μ : Measure T) [IsProbabilityMeasure μ] {N : ℕ} (hN : 0 < N)
    (f : T → ℝ) (hf : Measurable f) (lo hi η : ℝ)
    (hle : lo < hi) (hη : 0 ≤ η) (hbound : ∀ x, f x ∈ Set.Icc lo hi)
    (hmean : (∫ x, f x ∂μ) ≤ -η) :
    (Measure.pi (fun _ : Fin N => μ)).real {y | 0 < ∑ i, f (y i)} ≤
      Real.exp (-2 * (N : ℝ) * (η / (hi - lo)) ^ 2) := by
  let P := Measure.pi (fun _ : Fin N => μ)
  let m := ∫ x, f x ∂μ
  let g (x : T) := f x - m
  let X (i : Fin N) (y : Fin N → T) := g (y i)
  let c : ℝ≥0 := (‖hi - lo‖₊ / 2) ^ 2
  have hind : iIndepFun X P :=
    iIndepFun_pi (X := fun _ : Fin N => g) (fun _ => (hf.sub_const _).aemeasurable)
  have hsub (i : Fin N) : HasSubgaussianMGF (X i) c P := by
    have he : (∫ y : Fin N → T, f (y i) ∂P) = m := by
      unfold m
      rw [← (measurePreserving_eval (fun _ : Fin N => μ) i).map_eq]
      exact (integral_map (measurable_pi_apply i).aemeasurable hf.aestronglyMeasurable).symm
    have h := hasSubgaussianMGF_of_mem_Icc (μ := P)
      (hf.comp (measurable_pi_apply i)).aemeasurable (ae_of_all P fun y => hbound (y i))
    simp only [Function.comp_apply] at h
    rw [he] at h
    exact h
  have hsum := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind
    (c := fun _ => c) (s := univ) (fun i _ => hsub i)
    (mul_nonneg (Nat.cast_nonneg N) hη)
  have hm : (N : ℝ) * η ≤ -(N : ℝ) * m := by
    linarith [mul_le_mul_of_nonneg_left hmean (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  refine (measureReal_mono (μ := P) (s₂ := {y | (N : ℝ) * η ≤ ∑ i, X i y}) ?_).trans ?_
  · intro y hy
    change 0 < ∑ i, f (y i) at hy
    change (N : ℝ) * η ≤ ∑ i, (f (y i) - m)
    rw [sum_sub_distrib]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  · apply hsum.trans_eq
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, NNReal.coe_mul,
      NNReal.coe_natCast, c, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnnorm,
      Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hle)]
    congr 1
    field_simp [ne_of_gt (sub_pos.mpr hle), Nat.cast_ne_zero.mpr hN.ne']

variable {A : Type*} [Fintype A] [DecidableEq A] {N : ℕ}

def effectRatioScore (i : A) (R : ℝ) (x : Option A) : ℝ :=
  (if x = some i then 1 else 0) - R * (if x = none then 1 else 0)

omit [Fintype A] in
private theorem effectRatioScore_mem (i : A) (R : ℝ) (hR : 0 ≤ R) (x : Option A) :
    effectRatioScore i R x ∈ Set.Icc (-R) 1 := by
  cases x with
  | none =>
    simp only [effectRatioScore, reduceCtorEq, ite_false, ite_true, mul_one, zero_sub,
      Set.mem_Icc, le_refl, true_and]
    linarith
  | some j =>
    by_cases h : j = i
    · simp [effectRatioScore, h, show -R ≤ 1 by linarith]
    · simp [effectRatioScore, h, hR]

omit [Fintype A] in
private theorem score_sum (i : A) (R : ℝ) (y : CensusRoster N A) :
    (∑ j, effectRatioScore i R (y j)) =
      (N : ℝ) * (censusFrequency y (some i) - R * censusFrequency y none) := by
  simp only [effectRatioScore, sum_sub_distrib, ← mul_sum, censusFrequency]
  by_cases hN : N = 0
  · subst N
    simp
  · field_simp [Nat.cast_ne_zero.mpr hN]

variable (ν a : A → ℝ) (S u : ℝ) (hN : 0 < N)
  (hν₀ : ∀ i, 0 ≤ ν i) (hν : ∑ i, ν i = 1) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)

local notation "C" => censusChain ν a S u hN hν₀ hν hu₀ hu₁
local notation "q" x => mutationSelection ν a S u (censusFrequency x)

theorem census_ratio_violation_row_le (x : CensusRoster N A) (i : A) (R η : ℝ)
    (hR : 0 ≤ R) (hη : 0 ≤ η) (hgap : (q x) (some i) - R * (q x) none ≤ -η) :
    ∑ y with R * censusFrequency y none < censusFrequency y (some i), (C).P x y ≤
      Real.exp (-2 * (N : ℝ) * (η / (1 + R)) ^ 2) := by
  let _ : MeasurableSpace (Option A) := ⊤
  let _ : DiscreteMeasurableSpace (Option A) := ⟨fun _ => trivial⟩
  have hq := mutationSelection_prob ν a S u (censusFrequency x) hν₀ hν hu₀ hu₁
    (censusFrequency_nonneg x) (censusFrequency_sum hN x)
  let p := PMF.ofFintype (fun j => ENNReal.ofReal ((q x) j))
    (by rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => hq.1 j), hq.2, ENNReal.ofReal_one])
  let μ := p.toMeasure
  have : IsProbabilityMeasure μ := PMF.toMeasure.isProbabilityMeasure p
  let P := Measure.pi (fun _ : Fin N => μ)
  have hμ (j : Option A) : μ.real {j} = (q x) j := by
    rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete]
    exact ENNReal.toReal_ofReal (hq.1 j)
  have hP (y : CensusRoster N A) : P.real {y} = (C).P x y := by
    rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
    exact prod_congr rfl fun j _ => hμ (y j)
  have hmean : (∫ z, effectRatioScore i R z ∂μ) ≤ -η := by
    rw [integral_fintype Integrable.of_finite]
    simp_rw [hμ, smul_eq_mul, effectRatioScore, mul_sub, sum_sub_distrib, mul_ite,
      mul_one, mul_zero]
    simp only [sum_ite_eq', mem_univ, ite_true]
    simpa only [mul_comm ((q x) none) R] using hgap
  have hset :
      (↑(univ.filter (fun y : CensusRoster N A =>
        R * censusFrequency y none < censusFrequency y (some i))) : Set (CensusRoster N A)) =
      {y | 0 < ∑ j, effectRatioScore i R (y j)} := by
    ext y
    simp only [mem_coe, mem_filter, Set.mem_ofPred_eq, mem_univ, true_and, score_sum]
    rw [mul_pos_iff_of_pos_left (by exact_mod_cast hN : (0 : ℝ) < N), sub_pos]
  simp_rw [← hP]
  rw [sum_measureReal_singleton, hset]
  have hb : -R < 1 := by linarith
  simpa only [sub_neg_eq_add] using iid_score_pop_tail μ hN (effectRatioScore i R)
    (measurable_of_countable _) (-R) 1 η hb hη (effectRatioScore_mem i R hR) hmean

end Rhone.MarkovChain.HouseOfCards
