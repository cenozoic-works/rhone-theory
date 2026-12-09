/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Analysis.Complex.Exponential

/-! # Weak convergence of moments under a uniform square bound -/

@[expose] public section

namespace Rhone.Probability

open MeasureTheory Filter Topology

variable {X I : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

theorem tendsto_integral_of_weak_of_square_bound {F : Filter I}
    {μ : I → ProbabilityMeasure X} {ν : ProbabilityMeasure X}
    (h : Tendsto μ F (𝓝 ν)) {f : X → ℝ} (hf : Continuous f) (hf₀ : ∀ x, 0 ≤ f x)
    {C : ℝ} (hν : Integrable (fun x => f x ^ 2) ν.toMeasure)
    (hνC : (∫ x, f x ^ 2 ∂ν.toMeasure) ≤ C)
    (hμ : ∀ᶠ i in F, Integrable (fun x => f x ^ 2) (μ i).toMeasure ∧
      (∫ x, f x ^ 2 ∂(μ i).toMeasure) ≤ C) :
    Tendsto (fun i => ∫ x, f x ∂(μ i).toMeasure) F (𝓝 (∫ x, f x ∂ν.toMeasure)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨R, hR⟩ := exists_gt (max 1 (8 * C / ε))
  have hR₀ : 0 < R := zero_lt_one.trans (lt_of_le_of_lt (le_max_left _ _) hR)
  have hsmall : C / R < ε / 8 := by
    have hh := lt_of_le_of_lt (le_max_right 1 (8 * C / ε)) hR
    rw [div_lt_iff₀ hε] at hh
    rw [div_lt_iff₀ hR₀]
    nlinarith
  let g : BoundedContinuousFunction X ℝ :=
    BoundedContinuousFunction.mkOfBound ⟨fun x => min (f x) R, hf.min continuous_const⟩ R
      (fun x y => by
        rw [Real.dist_eq, abs_le]
        change -R ≤ min (f x) R - min (f y) R ∧ min (f x) R - min (f y) R ≤ R
        exact ⟨by linarith [le_min (hf₀ x) hR₀.le, min_le_right (f y) R],
          by linarith [le_min (hf₀ y) hR₀.le, min_le_right (f x) R]⟩)
  have herror (M : ProbabilityMeasure X)
      (hM : Integrable (fun x => f x ^ 2) M.toMeasure)
      (hMC : (∫ x, f x ^ 2 ∂M.toMeasure) ≤ C) :
      |(∫ x, f x ∂M.toMeasure) - ∫ x, g x ∂M.toMeasure| < ε / 8 := by
    have hIntF : Integrable f M.toMeasure := by
      apply ((integrable_const (1 : ℝ)).add hM).mono' hf.measurable.aestronglyMeasurable
      exact Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hf₀ x)]
        change f x ≤ 1 + f x ^ 2
        nlinarith [sq_nonneg (f x - 1)]
    have hIntG : Integrable g M.toMeasure := by
      apply (integrable_const R).mono' g.continuous.measurable.aestronglyMeasurable
      exact Eventually.of_forall fun x => by
        change ‖min (f x) R‖ ≤ R
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hf₀ x) hR₀.le)]
        exact min_le_right _ _
    have hle (x : X) : f x - g x ≤ f x ^ 2 / R := by
      change f x - min (f x) R ≤ f x ^ 2 / R
      rcases le_total (f x) R with hlow | hhigh
      · rw [min_eq_left hlow, sub_self]
        exact div_nonneg (sq_nonneg _) hR₀.le
      · rw [min_eq_right hhigh, le_div_iff₀ hR₀]
        nlinarith [mul_nonneg (sub_nonneg.mpr hhigh) (hf₀ x)]
    rw [abs_of_nonneg (sub_nonneg.mpr (integral_mono hIntG hIntF
      (fun x => min_le_left (f x) R))), ← integral_sub hIntF hIntG]
    calc
      _ ≤ ∫ x, f x ^ 2 / R ∂M.toMeasure :=
        integral_mono (hIntF.sub hIntG) (hM.div_const R) hle
      _ ≤ C / R := by rw [integral_div]; exact div_le_div_of_nonneg_right hMC hR₀.le
      _ < ε / 8 := hsmall
  have hg := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h g
  have hg' := Metric.tendsto_nhds.1 hg (ε / 2) (by linarith)
  filter_upwards [hμ, hg'] with i hi hgi
  rw [Real.dist_eq] at hgi ⊢
  let A := ∫ x, f x ∂(μ i).toMeasure
  let B := ∫ x, g x ∂(μ i).toMeasure
  let D := ∫ x, g x ∂ν.toMeasure
  let E := ∫ x, f x ∂ν.toMeasure
  change |A - E| < ε
  have hleft : |A - B| < ε / 8 := herror (μ i) hi.1 hi.2
  have hright : |D - E| < ε / 8 := by rw [abs_sub_comm]; exact herror ν hν hνC
  change |B - D| < ε / 2 at hgi
  have htriangle : |A - E| ≤ |A - B| + |B - D| + |D - E| := by
    rw [show A - E = (A - B) + (B - D) + (D - E) by ring]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  linarith

theorem integral_bound_of_weak_of_nonnegative [HasOuterApproxClosed X]
    {μ : ℕ → ProbabilityMeasure X} {ν : ProbabilityMeasure X} (h : Tendsto μ atTop (𝓝 ν))
    {f : X → ℝ} (hf : Continuous f) (hf₀ : ∀ x, 0 ≤ f x) {C : ℝ}
    (hμ : ∀ᶠ n in atTop, Integrable f (μ n).toMeasure ∧
      (∫ x, f x ∂(μ n).toMeasure) ≤ C) :
    Integrable f ν.toMeasure ∧ (∫ x, f x ∂ν.toMeasure) ≤ C := by
  have hC : 0 ≤ C := by
    obtain ⟨i, hi⟩ := hμ.exists
    exact (integral_nonneg hf₀).trans hi.2
  have hlim := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    (μ := ν.toMeasure) (μs := fun n => (μ n).toMeasure) hf hf₀
    (fun _ hs => ProbabilityMeasure.le_liminf_measure_open_of_tendsto h hs)
  have hle : (∫⁻ x, ENNReal.ofReal (f x) ∂ν.toMeasure) ≤ ENNReal.ofReal C := by
    refine hlim.trans (Filter.liminf_le_of_frequently_le' ?_)
    exact (hμ.mono fun n hn => by
      rw [← ofReal_integral_eq_lintegral_ofReal hn.1 (ae_of_all _ hf₀)]
      exact ENNReal.ofReal_le_ofReal hn.2).frequently
  have hInt : Integrable f ν.toMeasure :=
    (lintegral_ofReal_ne_top_iff_integrable hf.measurable.aestronglyMeasurable
      (ae_of_all _ hf₀)).1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle)
  refine ⟨hInt, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ hf₀)] at hle
  exact (ENNReal.ofReal_le_ofReal_iff hC).1 hle

theorem tendsto_integral_of_weak_of_eventually_square_bound [HasOuterApproxClosed X]
    {μ : ℕ → ProbabilityMeasure X} {ν : ProbabilityMeasure X} (h : Tendsto μ atTop (𝓝 ν))
    {f : X → ℝ} (hf : Continuous f) (hf₀ : ∀ x, 0 ≤ f x)
    {C : ℝ} (hμ : ∀ᶠ n in atTop, Integrable (fun x => f x ^ 2) (μ n).toMeasure ∧
      (∫ x, f x ^ 2 ∂(μ n).toMeasure) ≤ C) :
    Tendsto (fun n => ∫ x, f x ∂(μ n).toMeasure) atTop (𝓝 (∫ x, f x ∂ν.toMeasure)) := by
  obtain ⟨hν, hνC⟩ :=
    integral_bound_of_weak_of_nonnegative h (hf.pow 2) (fun x => sq_nonneg (f x)) hμ
  exact tendsto_integral_of_weak_of_square_bound h hf hf₀ hν hνC hμ

theorem tendsto_integral_of_weak_of_eventually_exponential_bound [HasOuterApproxClosed X]
    {μ : ℕ → ProbabilityMeasure X} {ν : ProbabilityMeasure X} (h : Tendsto μ atTop (𝓝 ν))
    {f g : X → ℝ} (hf : Continuous f) (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ x, 0 ≤ g x)
    {A : ℝ} (d : ℕ) (hfg : ∀ x, f x ≤ A * g x ^ d)
    {s C : ℝ} (hs : 0 < s)
    (hμ : ∀ᶠ n in atTop, Integrable (fun x => Real.exp (s * g x)) (μ n).toMeasure ∧
      (∫ x, Real.exp (s * g x) ∂(μ n).toMeasure) ≤ C) :
    Tendsto (fun n => ∫ x, f x ∂(μ n).toMeasure) atTop (𝓝 (∫ x, f x ∂ν.toMeasure)) := by
  let m := d * 2
  let B := A ^ 2 * ((m.factorial : ℝ) / s ^ m)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hb (x : X) : f x ^ 2 ≤ B * Real.exp (s * g x) := by
    have he := Real.pow_div_factorial_le_exp (s * g x) (mul_nonneg hs.le (hg₀ x)) m
    have hfac : 0 < (m.factorial : ℝ) := by positivity
    rw [div_le_iff₀ hfac, mul_pow] at he
    have hp : g x ^ m ≤ (m.factorial : ℝ) / s ^ m * Real.exp (s * g x) := by
      rw [div_mul_eq_mul_div, mul_comm (m.factorial : ℝ)]
      exact (le_div_iff₀ (pow_pos hs m)).2 ((mul_comm _ _).le.trans he)
    calc
      f x ^ 2 ≤ (A * g x ^ d) ^ 2 := pow_le_pow_left₀ (hf₀ x) (hfg x) _
      _ = A ^ 2 * g x ^ m := by rw [mul_pow, ← pow_mul]
      _ ≤ B * Real.exp (s * g x) := by
        change A ^ 2 * g x ^ m ≤
          (A ^ 2 * ((m.factorial : ℝ) / s ^ m)) * Real.exp (s * g x)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hp (sq_nonneg A)
  apply tendsto_integral_of_weak_of_eventually_square_bound h hf hf₀ (C := B * C)
  filter_upwards [hμ] with n hn
  have hInt := hn.1.const_mul B
  have hSq : Integrable (fun x => f x ^ 2) (μ n).toMeasure :=
    hInt.mono' (hf.pow 2).measurable.aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hb x)
  refine ⟨hSq, (integral_mono hSq hInt hb).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hn.2 hB

end Rhone.Probability
