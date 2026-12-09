/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.JumpProcesses.NoJumpLaw
public import Rhone.Probability.ProbabilityTotalVariation
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Quantitative recovery of a generator row from a compact path law -/

@[expose] public section

namespace Rhone.MarkovChain.RateChain

open MeasureTheory Finset Rhone.Probability External.RandomTrees.Skorokhod
open scoped ENNReal

private theorem abs_exp_neg_rate_sub_le {r s u : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hu : 0 ≤ u) :
    |Real.exp (-(r * u)) - Real.exp (-(s * u))| ≤ u * |r - s| := by
  wlog h : r ≤ s generalizing r s
  · rw [abs_sub_comm (Real.exp (-(r * u))), abs_sub_comm r]
    exact this hs hr (le_of_not_ge h)
  have h₁ := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right h hu))
  have h₂ : (r - s) * u ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hu
  have h₃ : 0 ≤ 1 - Real.exp ((r - s) * u) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr h₂)
  rw [abs_of_nonneg (sub_nonneg.mpr h₁), abs_of_nonpos (sub_nonpos.mpr h)]
  calc
    _ = Real.exp (-(r * u)) * (1 - Real.exp ((r - s) * u)) := by
      rw [mul_sub, mul_one, ← Real.exp_add]
      congr 2
      ring
    _ ≤ 1 * (1 - Real.exp ((r - s) * u)) :=
      mul_le_mul_of_nonneg_right
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hr hu))) h₃
    _ ≤ _ := by
      have hE := Real.one_sub_le_exp_neg ((s - r) * u)
      rw [show -((s - r) * u) = (r - s) * u by ring] at hE
      rw [one_mul]
      linarith

private theorem scaled_abs_rate_sub_le_abs_exp_neg_sub {r s R T : ℝ}
    (hr : r ≤ R) (hs : s ≤ R) (hT : 0 ≤ T) :
    (T * Real.exp (-(R * T))) * |r - s| ≤
      |Real.exp (-(r * T)) - Real.exp (-(s * T))| := by
  wlog h : r ≤ s generalizing r s
  · rw [abs_sub_comm r, abs_sub_comm (Real.exp (-(r * T)))]
    exact this hs hr (le_of_not_ge h)
  have hexp := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right h hT))
  have hdelta : 0 ≤ (s - r) * T := mul_nonneg (sub_nonneg.mpr h) hT
  rw [abs_of_nonpos (sub_nonpos.mpr h), abs_of_nonneg (sub_nonneg.mpr hexp)]
  calc
    _ = Real.exp (-(R * T)) * ((s - r) * T) := by ring
    _ ≤ Real.exp (-(s * T)) * ((s - r) * T) :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (neg_le_neg (mul_le_mul_of_nonneg_right hs hT))) hdelta
    _ ≤ Real.exp (-(s * T)) * (Real.exp ((s - r) * T) - 1) :=
      mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp ((s - r) * T)])
        (Real.exp_nonneg _)
    _ = _ := by
      rw [mul_sub, mul_one, ← Real.exp_add]
      congr 2
      ring

private theorem exp_integral_lower {r R T : ℝ}
    (hR : 0 ≤ R) (hr : r ≤ R) (hT : 0 ≤ T) :
    T * Real.exp (-(R * T)) ≤ ∫ u in (0 : ℝ)..T, Real.exp (-(r * u)) := by
  have he : (∫ _u in (0 : ℝ)..T, Real.exp (-(R * T))) = T * Real.exp (-(R * T)) := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rw [← he]
  apply intervalIntegral.integral_mono_on hT intervalIntegrable_const
    ((by fun_prop : Continuous (fun u : ℝ => Real.exp (-(r * u)))).intervalIntegrable _ _)
  intro u hu
  apply Real.exp_le_exp.mpr
  exact neg_le_neg ((mul_le_mul_of_nonneg_right hr hu.1).trans
    (mul_le_mul_of_nonneg_left hu.2 hR))

private theorem abs_exp_integrals_sub_le {r s T : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hT : 0 ≤ T) :
    |(∫ u in (0 : ℝ)..T, Real.exp (-(r * u))) - (∫ u in (0 : ℝ)..T, Real.exp (-(s * u)))| ≤
      T ^ 2 / 2 * |r - s| := by
  have h₁ : Continuous (fun u : ℝ => Real.exp (-(r * u))) := by fun_prop
  have h₂ : Continuous (fun u : ℝ => Real.exp (-(s * u))) := by fun_prop
  rw [← intervalIntegral.integral_sub (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _)]
  apply (intervalIntegral.abs_integral_le_integral_abs hT).trans
  have he : (∫ u in (0 : ℝ)..T, u * |r - s|) = T ^ 2 / 2 * |r - s| := by
    rw [intervalIntegral.integral_mul_const, integral_id]
    ring
  rw [← he]
  apply intervalIntegral.integral_mono_on hT
    ((h₁.sub h₂).abs.intervalIntegrable _ _)
    ((by fun_prop : Continuous (fun u : ℝ => u * |r - s|)).intervalIntegrable _ _)
  exact fun u hu => abs_exp_neg_rate_sub_le hr hs hu.1

variable {S : Type*} [Fintype S] [DecidableEq S] [MetricSpace S]
  [MeasurableSpace S] [DiscreteMeasurableSpace S]
  {T : ℝ} [MeasurableSpace (D T S)] [BorelSpace (D T S)]

omit [Fintype S] [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
  [BorelSpace (D T S)] in
private theorem abs_event_prob_sub_le_eventTV_toReal
    (M N : ProbabilityMeasure (D T S)) {E : Set (D T S)} (hE : MeasurableSet E) :
    |(M : Measure (D T S)).real E - (N : Measure (D T S)).real E| ≤
      (eventTV (M : Measure (D T S)) (N : Measure (D T S))).toReal := by
  have htop : eventTV (M : Measure (D T S)) (N : Measure (D T S)) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (eventTV_le_one _ _)
  have h := ENNReal.toReal_mono htop ((eventTV_le_iff _ _ _).1
    (le_refl (eventTV (M : Measure (D T S)) (N : Measure (D T S)))) E hE)
  simpa only [ENNReal.toReal_ofReal (abs_nonneg _)] using h

theorem scaled_rate_abs_sub_le_path_eventTV (A B : RateChain S)
    (x : S) (hT : 0 < T) {R : ℝ} (hA : A.rate x ≤ R) (hB : B.rate x ≤ R) :
    (T * Real.exp (-(R * T))) * |A.rate x - B.rate x| ≤
      (eventTV (A.pathProbabilityMeasure x hT : Measure (D T S))
        (B.pathProbabilityMeasure x hT : Measure (D T S))).toReal := by
  have h := abs_event_prob_sub_le_eventTV_toReal
    (A.pathProbabilityMeasure x hT) (B.pathProbabilityMeasure x hT)
    (measurableSet_noDepartureEvent hT x)
  rw [A.pathProbabilityMeasure_real_noDeparture,
    B.pathProbabilityMeasure_real_noDeparture] at h
  exact (scaled_abs_rate_sub_le_abs_exp_neg_sub hA hB hT.le).trans h

theorem scaled_offdiag_abs_sub_le_path_eventTV (A B : RateChain S)
    (x y : S) (hxy : x ≠ y) (hT : 0 < T) {R : ℝ} (hA : A.rate x ≤ R) (hB : B.rate x ≤ R) :
    (T * Real.exp (-(R * T))) ^ 2 * |A.Q x y - B.Q x y| ≤
      (T * Real.exp (-(R * T)) + R * (T ^ 2 / 2)) *
        (eventTV (A.pathProbabilityMeasure x hT : Measure (D T S))
          (B.pathProbabilityMeasure x hT : Measure (D T S))).toReal := by
  let c := T * Real.exp (-(R * T))
  let ε := (eventTV (A.pathProbabilityMeasure x hT : Measure (D T S))
    (B.pathProbabilityMeasure x hT : Measure (D T S))).toReal
  let a := ∫ u in (0 : ℝ)..T, Real.exp (-(A.rate x * u))
  let b := ∫ u in (0 : ℝ)..T, Real.exp (-(B.rate x * u))
  have hR := (A.rate_nonneg x).trans hA
  have hc : 0 ≤ c := mul_nonneg hT.le (Real.exp_nonneg _)
  have hca : c ≤ a := exp_integral_lower hR hA hT.le
  have hProb := abs_event_prob_sub_le_eventTV_toReal
    (A.pathProbabilityMeasure x hT) (B.pathProbabilityMeasure x hT)
    (measurableSet_firstDestinationEvent hT x y)
  rw [A.pathProbabilityMeasure_real_firstDestination x y hxy hT,
    B.pathProbabilityMeasure_real_firstDestination x y hxy hT] at hProb
  have hab : |a - b| ≤ T ^ 2 / 2 * |A.rate x - B.rate x| :=
    abs_exp_integrals_sub_le (A.rate_nonneg x) (B.rate_nonneg x) hT.le
  have hQ : B.Q x y ≤ R := by
    apply le_trans _ hB
    rw [B.rate_eq_sum]
    exact single_le_sum (fun z hz => B.off_diag_nonneg _ _ (ne_of_mem_erase hz).symm)
      (mem_erase.2 ⟨hxy.symm, mem_univ _⟩)
  have hQ₀ := B.off_diag_nonneg x y hxy
  have hMark : c * |A.Q x y - B.Q x y| ≤ ε + R * (T ^ 2 / 2) * |A.rate x - B.rate x| := by
    calc
      _ ≤ a * |A.Q x y - B.Q x y| := mul_le_mul_of_nonneg_right hca (abs_nonneg _)
      _ = |(A.Q x y * a - B.Q x y * b) - B.Q x y * (a - b)| := by
        rw [show (A.Q x y * a - B.Q x y * b) - B.Q x y * (a - b) =
          a * (A.Q x y - B.Q x y) by ring, abs_mul, abs_of_nonneg (hc.trans hca)]
      _ ≤ |A.Q x y * a - B.Q x y * b| + B.Q x y * |a - b| := by
        exact (abs_sub _ _).trans_eq (by rw [abs_mul, abs_of_nonneg hQ₀])
      _ ≤ _ := by
        apply add_le_add hProb
        rw [mul_assoc]
        exact mul_le_mul hQ hab (abs_nonneg _) hR
  have hRate : c * |A.rate x - B.rate x| ≤ ε :=
    scaled_rate_abs_sub_le_path_eventTV A B x hT hA hB
  change c ^ 2 * |A.Q x y - B.Q x y| ≤ (c + R * (T ^ 2 / 2)) * ε
  calc
    _ = c * (c * |A.Q x y - B.Q x y|) := by ring
    _ ≤ c * (ε + R * (T ^ 2 / 2) * |A.rate x - B.rate x|) :=
      mul_le_mul_of_nonneg_left hMark hc
    _ = c * ε + R * (T ^ 2 / 2) * (c * |A.rate x - B.rate x|) := by ring
    _ ≤ c * ε + R * (T ^ 2 / 2) * ε :=
      add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hRate (by positivity))
    _ = _ := by ring

end Rhone.MarkovChain.RateChain
