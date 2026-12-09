/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.TajimaD.StructuredTajimaExpectation

/-! # Centered site sectors of the structured Kingman generating function

The derivative of the joint spectrum PGF in the centered pair-weight direction
generates the numerator contributions indexed by the number of segregating sites.
The random normalization is applied separately to every site sector. -/

@[expose] public section
noncomputable section
namespace Rhone.Statistics.IslandKingmanTajimaSectors

open Finset MeasureTheory ProbabilityTheory
open Rhone.Probability Rhone.Coalescent StructuredMarkedSpectrum StructuredTajimaExpectation
open scoped ENNReal NNReal

variable {n : ℕ}

/-- Contribution of one site of frequency k to the centered numerator. -/
def weight (n k : ℕ) : ℝ :=
  2 * (k : ℝ) * (n - k) / ((n : ℝ) * (n - 1)) - (tajimaA1 n : ℝ)⁻¹

def total (r : Finset (Fin n) → ℝ≥0) : ℝ := ∑ B, (retainRates r B : ℝ)

def score (r : Finset (Fin n) → ℝ≥0) : ℝ :=
  ∑ B, weight n B.card * (retainRates r B : ℝ)

/-- The centered directional derivative of the conditional joint spectrum PGF. -/
theorem pgf_derivative (r : Finset (Fin n) → ℝ≥0) (x : ℝ) :
    HasDerivAt (fun t : ℝ => pgfConditional (fun k => x + t * weight n k) r)
      (Real.exp (-(total r * (1 - x))) * score r) 0 := by
  have hfun : (fun t : ℝ => pgfConditional (fun k => x + t * weight n k) r) =
      fun t : ℝ => Real.exp (-(total r * (1 - x)) + t * score r) := by
    funext t
    unfold pgfConditional total score
    congr 1
    rw [sum_mul, mul_sum, ← sum_neg_distrib, ← sum_neg_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro B _
    ring
  rw [hfun]
  have h := (((hasDerivAt_id (0 : ℝ)).mul_const (score r)).const_add
    (-(total r * (1 - x)))).exp
  simpa [mul_comm] using h

/-- Expected centered numerator on records with exactly k+1 segregating sites,
conditional on the labelled genealogy. -/
def sector (r : Finset (Fin n) → ℝ≥0) (k : ℕ) : ℝ :=
  score r * (Real.exp (-total r) * (total r)^k / k.factorial)

theorem conditional_sector (r : Finset (Fin n) → ℝ≥0) (k : ℕ) :
    (∫ v : Marks n, (∑ B, weight n B.card * ((retainMarks v B : ℕ) : ℝ)) *
      (if segregating (retainMarks v) = k+1 then 1 else 0)
      ∂Measure.pi (fun B => poissonMeasure (r B))) = sector r k := by
  let g (s : ℕ) : ℝ := if s = k+1 then 1 else 0
  let f (v : Marks n) : ℝ := (∑ B, weight n B.card * (v B : ℝ)) * g (∑ B, v B)
  change (∫ v, f (retainMarks v) ∂Measure.pi (fun B => poissonMeasure (r B))) = _
  rw [← integral_map (Measurable.of_discrete : Measurable (@retainMarks n)).aemeasurable
    (Measurable.of_discrete : Measurable f).aestronglyMeasurable, retained_poisson_law]
  have hg (s : ℕ) : ‖g s‖ ≤ 1 := by by_cases hs : s = k+1 <;> simp [g, hs]
  change (∫ v, (∑ B, weight n B.card * (v B : ℝ)) * g (∑ B, v B)
    ∂Measure.pi (fun B => poissonMeasure (retainRates r B))) = _
  rw [pi_poisson_weighted_total_sizeBias _ _ _ 1 hg]
  have indicator : (fun s => g (s+1)) = ({k} : Set ℕ).indicator (1 : ℕ → ℝ) := by
    funext s
    by_cases h : s = k <;> simp [g, h]
  rw [indicator, integral_indicator_one (measurableSet_singleton k),
    poissonMeasure_real_singleton]
  simp only [sector, total, score, NNReal.coe_sum]

theorem conditional_standardized_series (hn : 4 ≤ n) (r : Finset (Fin n) → ℝ≥0) :
    conditionalExpectation r =
      ∑' k : ℕ, sector r k * inverseDenominator n (k+1) := by
  rw [conditional_expectation_series hn, ← tsum_mul_left]
  unfold sector score total
  simp only [mul_assoc]
  rfl

/-- Symmetric two-island binary genealogy, with unit local pair coalescence,
per-lineage migration gamma/2, any assignment of n tips, and Poisson marks. -/
theorem island_standardized_mean (hn : 4 ≤ n) (gamma : ℝ) (hgamma : 0 < gamma)
    (deme : Fin n → Fin 2) (θ : ℝ≥0) :
    let M : Fin 2 → Fin 2 → ℝ := fun _ _ => gamma / 2
    let c : Fin 2 → ℝ := fun _ => 1
    let hM : ∀ a b, a ≠ b → 0 < M a b := fun _ _ _ => half_pos hgamma
    let hc : ∀ a, 0 < c a := fun _ => one_pos
    (∫ z : Observation n 2, statistic z.2 ∂markedLaw M c hM hc deme θ) =
      ∫ p, ∑' k : ℕ, sector (operationalRates M c hM hc θ p) k * inverseDenominator n (k+1)
        ∂(genealogy M c hM hc n).jumpHoldLaw (sampleStart deme) := by
  dsimp only
  rw [symmetric_two_deme_exact hn (gamma/2) (half_pos hgamma) deme θ]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun p => conditional_standardized_series hn _

end Rhone.Statistics.IslandKingmanTajimaSectors
