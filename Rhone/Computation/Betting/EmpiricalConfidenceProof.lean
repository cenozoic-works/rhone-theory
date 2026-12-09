/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Computation.Betting.EmpiricalProof
public import Rhone.Computation.Betting.PolicyProof

/-! # Actual uniform-mixture inversion gives simultaneous empirical-variance radii -/

@[expose] public section
open MeasureTheory Finset
open scoped NNReal ENNReal

namespace Rhone.Computation.Betting

theorem uniform_component_bound {K : ℕ} (hK : 0 < K)
    (values : Fin K → ℝ) (hvalues : ∀ i, 0 ≤ values i) (i : Fin K) :
    values i ≤ (K : ℝ) * ∑ j, (1 / (K : ℝ)) * values j := by
  have hKne : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  have he : (K : ℝ) * ∑ j, (1 / (K : ℝ)) * values j = ∑ j, values j := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    field_simp [hKne]
  rw [he]
  exact single_le_sum (fun j _ => hvalues j) (mem_univ i)

end Rhone.Computation.Betting

namespace Rhone.Computation.BettingTranscript

theorem family_component_le {Ω : Type*} (stakes : List ℚ)
    (hs : ∀ stake ∈ stakes, 0 ≤ stake ∧ stake ≤ 1)
    (observations : ℕ → Ω → ℝ) (direction : ℚ) (hd : |(direction : ℝ)| ≤ 1)
    {mean : ℝ} (hm : 0 ≤ mean ∧ mean ≤ 1)
    (hx : ∀ n ω, 0 ≤ observations n ω ∧ observations n ω ≤ 1)
    (i : Fin stakes.length) (n : ℕ) (ω : Ω) :
    Betting.wealth observations ((direction * stakes[i.val] : ℚ) : ℝ) mean n ω ≤
      (stakes.length : ℝ) * family stakes observations direction mean n ω := by
  have hK : 0 < stakes.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
  have hc := Betting.uniform_component_bound hK
    (fun j : Fin stakes.length =>
      Betting.wealth observations ((direction * stakes[j.val] : ℚ) : ℝ) mean n ω)
    (fun j => (Betting.wealth_bounds observations
      (family_stake_bound stakes hs direction hd j) hm hx n ω).1) i
  simpa only [family, Betting.mixture, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hc

theorem confidence_empirical_bound {Ω : Type*} (stakes : List ℚ)
    (hs : ∀ stake ∈ stakes, 0 < stake ∧ stake ≤ 1 / 4)
    (observations : ℕ → Ω → ℝ)
    {mean : ℝ} (hm : 0 ≤ mean ∧ mean ≤ 1)
    (hx : ∀ n ω, 0 ≤ observations n ω ∧ observations n ω ≤ 1)
    (alpha : ℝ≥0) (_ha : 0 < alpha) {n : ℕ} (hn : 0 < n) (ω : Ω)
    (hc : mean ∈ Betting.confidenceAt (family stakes observations 1)
      (family stakes observations (-1)) (2 / alpha : ℝ≥0) n ω)
    (i : Fin stakes.length) :
    |Betting.empiricalMean (fun j => observations j ω) n - mean| <
      Betting.empiricalRadius ((stakes.length : ℝ) * (2 / alpha : ℝ≥0))
        (stakes[i.val] : ℝ) (fun j => observations j ω) n := by
  have hsunit : ∀ stake ∈ stakes, 0 ≤ stake ∧ stake ≤ 1 := by
    intro stake hmem
    have h := hs stake hmem
    exact ⟨h.1.le, by linarith [h.2]⟩
  have hK : (0 : ℝ) < stakes.length := by
    exact_mod_cast (Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)
  have hstakeQ := hs stakes[i.val] (List.getElem_mem _)
  have hstake : (0 : ℝ) < stakes[i.val] ∧ (stakes[i.val] : ℝ) ≤ 1 / 4 := by
    constructor
    · exact_mod_cast hstakeQ.1
    · have hscaled : (4 : ℚ) * stakes[i.val] ≤ 1 := by linarith [hstakeQ.2]
      have hscaledR : (4 : ℝ) * (stakes[i.val] : ℝ) ≤ 1 := by exact_mod_cast hscaled
      linarith
  have hp := (family_component_le stakes hsunit observations 1 (by norm_num) hm hx i n ω).trans_lt
    (mul_lt_mul_of_pos_left (hc.2.2 n le_rfl).1 hK)
  have hm' :=
    (family_component_le stakes hsunit observations (-1) (by norm_num) hm hx i n ω).trans_lt
    (mul_lt_mul_of_pos_left (hc.2.2 n le_rfl).2 hK)
  apply Betting.abs_empirical_deviation_from_wealth observations hstake hm hn ω
    (fun j _ => hx j ω)
  · simpa only [one_mul] using hp
  · simpa only [neg_one_mul, Rat.cast_neg] using hm'

theorem empirical_error_subset {Ω : Type*} (stakes : List ℚ)
    (hs : ∀ stake ∈ stakes, 0 < stake ∧ stake ≤ 1 / 4)
    (observations : ℕ → Ω → ℝ)
    {mean : ℝ} (hm : 0 ≤ mean ∧ mean ≤ 1)
    (hx : ∀ n ω, 0 ≤ observations n ω ∧ observations n ω ≤ 1)
    (alpha : ℝ≥0) (ha : 0 < alpha) :
    {ω | ∃ n, 0 < n ∧ ∃ i : Fin stakes.length,
      Betting.empiricalRadius ((stakes.length : ℝ) * (2 / alpha : ℝ≥0))
        (stakes[i.val] : ℝ) (fun j => observations j ω) n ≤
          |Betting.empiricalMean (fun j => observations j ω) n - mean|} ⊆
    {ω | ∃ n, mean ∉ Betting.confidenceAt (family stakes observations 1)
      (family stakes observations (-1)) (2 / alpha : ℝ≥0) n ω} := by
  rintro ω ⟨n, hn, i, hfailure⟩
  refine ⟨n, ?_⟩
  intro hmember
  exact (not_lt_of_ge hfailure)
    (confidence_empirical_bound stakes hs observations hm hx alpha ha hn ω hmember i)

theorem empirical_confidence_error {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (filtration : Filtration ℕ ‹MeasurableSpace Ω›)
    (stakes : List ℚ) (hne : stakes ≠ [])
    (hs : ∀ stake ∈ stakes, 0 < stake ∧ stake ≤ 1 / 4)
    (observations : ℕ → Ω → ℝ)
    (hobs : ∀ n, StronglyMeasurable[filtration (n + 1)] (observations n))
    {mean : ℝ} (hm : 0 ≤ mean ∧ mean ≤ 1)
    (hx : ∀ n ω, 0 ≤ observations n ω ∧ observations n ω ≤ 1)
    (hnull : ∀ n, μ[observations n | filtration n] =ᵐ[μ] fun _ => mean)
    (alpha : ℝ≥0) (ha : 0 < alpha) :
    μ {ω | ∃ n, 0 < n ∧ ∃ i : Fin stakes.length,
      Betting.empiricalRadius ((stakes.length : ℝ) * (2 / alpha : ℝ≥0))
        (stakes[i.val] : ℝ) (fun j => observations j ω) n ≤
          |Betting.empiricalMean (fun j => observations j ω) n - mean|} ≤ alpha := by
  have hsunit : ∀ stake ∈ stakes, 0 ≤ stake ∧ stake ≤ 1 := by
    intro stake hmem
    have h := hs stake hmem
    exact ⟨h.1.le, by linarith [h.2]⟩
  exact (measure_mono (empirical_error_subset stakes hs observations hm hx alpha ha)).trans
    (family_confidence_error filtration stakes hne hsunit observations hobs hm hx hnull alpha ha)

end Rhone.Computation.BettingTranscript
