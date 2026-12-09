/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.Structured.IslandEffectiveSize
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! # Effective size for a common periodic island clock -/

@[expose] public section

namespace Rhone.Statistics.IslandPeriodicEffectiveSize

open Filter MeasureTheory Set Function
open Rhone.MarkovChain.Identifiability Rhone.Statistics.Identifiability IslandEffectiveSize
open scoped Matrix Matrix.Norms.Operator Topology

noncomputable def accumulated (a : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in 0..t, a s

noncomputable def periodicAverage (a : ℝ → ℝ) (period : ℝ) : ℝ :=
  accumulated a period / period

theorem accumulated_derivative {a : ℝ → ℝ} (ha : Continuous a) (t : ℝ) :
    HasDerivAt (accumulated a) (a t) t :=
  intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable _ _)
    ha.stronglyMeasurable.stronglyMeasurableAtFilter ha.continuousAt

theorem accumulated_positive {a : ℝ → ℝ} (ha : Continuous a) (hp : ∀ t, 0 < a t)
    {t : ℝ} (ht : 0 < t) : 0 < accumulated a t :=
  intervalIntegral.integral_pos ht ha.continuousOn (fun x _ => (hp x).le) ⟨t / 2, ⟨by linarith, by linarith⟩, hp _⟩

theorem accumulated_period_add {a : ℝ → ℝ} (ha : Continuous a) {period : ℝ}
    (h : Periodic a period) (t : ℝ) :
    accumulated a (t + period) = accumulated a t + accumulated a period := by
  unfold accumulated
  simpa using h.intervalIntegral_add_eq_add 0 t (fun x y => ha.intervalIntegrable x y)

theorem accumulated_average_limit {a : ℝ → ℝ} (ha : Continuous a) {period : ℝ}
    (hp : 0 < period) (h : Periodic a period) :
    Tendsto (fun t => accumulated a t / t) atTop (𝓝 (periodicAverage a period)) := by
  let r := periodicAverage a period
  let B := fun t : ℝ => accumulated a t - r * t
  have hr : r * period = accumulated a period := div_mul_cancel₀ _ hp.ne'
  have hB : Periodic B period := by
    intro t
    dsimp [B]
    rw [accumulated_period_add ha h t, mul_add, hr]
    ring
  have hC : Continuous B := by
    have hA : Continuous (accumulated a) :=
      continuous_iff_continuousAt.mpr fun t => (accumulated_derivative ha t).continuousAt
    exact hA.sub (continuous_const.mul continuous_id)
  have hbdd : Bornology.IsBounded (range B) := by
    rw [← hB.image_Icc hp 0]
    exact (isCompact_Icc.image hC).isBounded
  obtain ⟨C, hCbound⟩ := Metric.isBounded_range_iff.mp hbdd
  have hB0 : B 0 = 0 := by simp [B, accumulated]
  have hbound (t : ℝ) : -C ≤ B t ∧ B t ≤ C := by
    apply abs_le.mp
    simpa [Real.dist_eq, hB0] using hCbound t 0
  have hdiv : Tendsto (fun t => B t / t) atTop (𝓝 0) :=
    tendsto_bdd_div_atTop_nhds_zero (Filter.Eventually.of_forall fun t => (hbound t).1)
      (Filter.Eventually.of_forall fun t => (hbound t).2) tendsto_id
  have hEq : (fun t => r + B t / t) =ᶠ[atTop] fun t => accumulated a t / t := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    dsimp [B]
    field_simp
    ring
  have hf : Tendsto (fun t => r + B t / t) atTop (𝓝 r) := by
    simpa only [add_zero] using tendsto_const_nhds.add hdiv
  exact hf.congr' hEq

noncomputable def periodicSurvival (k : ℕ) (g : ℝ) (a : ℝ → ℝ) (t : ℝ) : ℝ :=
  uniformlySampledSurvival k g (accumulated a t)

noncomputable def periodicSurvivalFrom (k : ℕ) (g : ℝ) (a : ℝ → ℝ) (s t : ℝ) : ℝ :=
  uniformlySampledSurvival k g (accumulated a t - accumulated a s)

theorem periodic_initial_effective_ratio (k : ℕ) (g : ℝ) {a : ℝ → ℝ}
    (ha : Continuous a) (s : ℝ) :
    (-(deriv (periodicSurvivalFrom k g a s) s) / periodicSurvivalFrom k g a s s)⁻¹ =
      ((k : ℝ) + 2) / a s := by
  let A := accumulated a
  have hz : A s - A s = 0 := sub_self _
  have hd := uniformly_sampled_derivative k g
  rw [← hz] at hd
  have hh : HasDerivAt (periodicSurvivalFrom k g a s) ((-1 / ((k : ℝ) + 2)) * a s) s :=
    hd.comp s ((accumulated_derivative ha s).sub_const (A s))
  rw [hh.deriv, periodicSurvivalFrom]
  change (-((-1 / ((k : ℝ) + 2)) * a s) / uniformlySampledSurvival k g (A s - A s))⁻¹ = _
  rw [hz, uniformly_sampled_initial]
  simp [div_eq_mul_inv, mul_comm]

theorem periodic_log_rate (k : ℕ) {g : ℝ} (hg : 0 < g) {a : ℝ → ℝ}
    (ha : Continuous a) (hpos : ∀ t, 0 < a t) {period : ℝ} (hp : 0 < period)
    (hperiod : Periodic a period) :
    Tendsto (fun t => -Real.log (periodicSurvival k g a t) / t)
      atTop (𝓝 (slowRate k g * periodicAverage a period)) := by
  have havg := accumulated_average_limit ha hp hperiod
  have hpositive : 0 < periodicAverage a period :=
    div_pos (accumulated_positive ha hpos hp) hp
  have hA : Tendsto (accumulated a) atTop atTop := by
    have hh := (tendsto_const_nhds (x := periodicAverage a period / 2)).eventually_lt havg
      (by linarith)
    apply tendsto_atTop_mono' _ (f₁ := fun t : ℝ => (periodicAverage a period / 2) * t)
    · filter_upwards [hh, eventually_gt_atTop (0 : ℝ)] with t hlt ht
      exact ((lt_div_iff₀ ht).1 hlt).le
    · exact Filter.Tendsto.const_mul_atTop (by linarith) tendsto_id
  have hL := (uniform_survival_log_rate k hg).comp hA
  have hEq : (fun t => (-Real.log (uniformlySampledSurvival k g (accumulated a t)) /
      accumulated a t) * (accumulated a t / t)) =ᶠ[atTop]
      fun t => -Real.log (periodicSurvival k g a t) / t := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hAt := accumulated_positive ha hpos ht
    unfold periodicSurvival
    field_simp
  exact (hL.mul havg).congr' hEq

noncomputable def chronologicalTransition (k : ℕ) (g : ℝ) (a : ℝ → ℝ) (s t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  NormedSpace.exp ((accumulated a t - accumulated a s) • pairGenerator k 1 (g / 2))

theorem chronological_transition_derivative (k : ℕ) (g : ℝ) {a : ℝ → ℝ}
    (ha : Continuous a) (s t : ℝ) (i j : Fin 2) :
    HasDerivAt (fun u => chronologicalTransition k g a s u i j)
      ((chronologicalTransition k g a s t * (a t • pairGenerator k 1 (g / 2))) i j) t := by
  let Q := pairGenerator k 1 (g / 2)
  have h := (accumulated_derivative ha t).sub_const (accumulated a s)
  have he := (flowOutput_hasDerivAt_right Q i (Pi.single j (1 : ℝ))
    (accumulated a t - accumulated a s)).comp t h
  have hcol (E : Matrix (Fin 2) (Fin 2) ℝ) : (E *ᵥ Q.col j) i = (E * Q) i j := by
    rfl
  simp only [Function.comp_def, flowOutput, pow_zero, Matrix.one_mul, Matrix.mulVec_single_one,
    Matrix.col_apply] at he
  rw [hcol] at he
  simpa [chronologicalTransition, Q, Matrix.mul_smul, Matrix.smul_apply, mul_comm] using he

theorem periodic_survival_eq_row_mixture (k : ℕ) (g : ℝ) (a : ℝ → ℝ) (s t : ℝ) :
    periodicSurvivalFrom k g a s t =
      (chronologicalTransition k g a s t *ᵥ (fun _ => 1)) 0 / ((k : ℝ) + 2) +
        (1 - 1 / ((k : ℝ) + 2)) * (chronologicalTransition k g a s t *ᵥ (fun _ => 1)) 1 := by
  simp [periodicSurvivalFrom, uniformlySampledSurvival, survival, flowOutput, chronologicalTransition]

theorem chronological_transition_initial (k : ℕ) (g : ℝ) (a : ℝ → ℝ) (s : ℝ) :
    chronologicalTransition k g a s s = 1 := by
  simp [chronologicalTransition]

noncomputable def cycleTransition (k : ℕ) (g : ℝ) (a : ℝ → ℝ) (period : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  NormedSpace.exp (accumulated a period • pairGenerator k 1 (g / 2))

theorem cycle_is_chronological (k : ℕ) (g : ℝ) (a : ℝ → ℝ) (period : ℝ) :
    cycleTransition k g a period = chronologicalTransition k g a 0 period := by
  simp [cycleTransition, chronologicalTransition, accumulated]

noncomputable def cycleRoot (k : ℕ) (g : ℝ) (a : ℝ → ℝ) (period : ℝ) : ℝ :=
  Real.exp (-slowRate k g * accumulated a period)

theorem cycle_root_eigenvector (k : ℕ) {g : ℝ} (hg : 0 < g) {a : ℝ → ℝ}
    (ha : Continuous a) (hpos : ∀ t, 0 < a t) {period : ℝ} (hp : 0 < period) :
    cycleTransition k g a period *ᵥ slowVector k g = cycleRoot k g a period • slowVector k g := by
  ext j
  have h := flowOutput_eigenvector (pairGenerator k 1 (g / 2)) j (slowVector k g)
    (-slowRate k g) (slowVector_eigen k hg) (accumulated_positive ha hpos hp).le
  simpa [flowOutput, cycleTransition, cycleRoot, mul_comm] using h

private theorem complex_eigenvalue_norm_le (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (w : Fin 2 → ℝ) (hw : ∀ i, 0 < w i)
    (rate : ℝ) (hwrate : A *ᵥ w = rate • w) (z : Fin 2 → ℂ) (hz : z ≠ 0) (ζ : ℂ)
    (he : A.map Complex.ofReal *ᵥ z = ζ • z) :
    ‖ζ‖ ≤ rate := by
  let M := max (‖z 0‖ / w 0) (‖z 1‖ / w 1)
  obtain ⟨j, hj⟩ : ∃ j : Fin 2, ‖z j‖ / w j = M := by
    rcases le_total (‖z 0‖ / w 0) (‖z 1‖ / w 1) with h | h
    · exact ⟨1, (max_eq_right h).symm⟩
    · exact ⟨0, (max_eq_left h).symm⟩
  have hj_eq : ‖z j‖ = M * w j := (div_eq_iff (hw j).ne').1 hj
  have hbound (i : Fin 2) : ‖z i‖ ≤ M * w i := by
    apply (div_le_iff₀ (hw i)).1
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hM : 0 < M := by
    by_contra! hh
    apply hz
    ext i
    have hi : ‖z i‖ ≤ 0 := (hbound i).trans (mul_nonpos_of_nonpos_of_nonneg hh (hw i).le)
    exact norm_eq_zero.mp (le_antisymm hi (norm_nonneg _))
  have hcut : ‖ζ‖ * (M * w j) ≤ rate * (M * w j) := by
    calc
      _ = ‖ζ * z j‖ := by rw [norm_mul, hj_eq]
      _ = ‖∑ i, (A j i : ℂ) * z i‖ := by
        congr 1
        have h := congrFun he j
        simpa [Matrix.mulVec, dotProduct, Matrix.map_apply] using h.symm
      _ ≤ ∑ i, ‖(A j i : ℂ) * z i‖ := norm_sum_le _ _
      _ ≤ ∑ i, A j i * (M * w i) := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hA j i)]
        exact mul_le_mul_of_nonneg_left (hbound i) (hA j i)
      _ = M * (A *ᵥ w) j := by
        rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by rw [hwrate]; simp; ring
  exact le_of_mul_le_mul_right hcut (mul_pos hM (hw j))

theorem cycle_root_dominates (k : ℕ) {g : ℝ} (hg : 0 < g) {a : ℝ → ℝ}
    (ha : Continuous a) (hpos : ∀ t, 0 < a t) {period : ℝ} (hp : 0 < period)
    (z : Fin 2 → ℂ) (hz : z ≠ 0) (ζ : ℂ)
    (he : (cycleTransition k g a period).map Complex.ofReal *ᵥ z = ζ • z) :
    ‖ζ‖ ≤ cycleRoot k g a period := by
  refine complex_eigenvalue_norm_le _ ?_ _ ?_ _ (cycle_root_eigenvector k hg ha hpos hp) z hz ζ he
  · exact exp_generator_nonneg _ (pairGenerator_metzler k (by positivity))
      (accumulated_positive ha hpos hp).le
  · intro i
    exact (slowVector_bounds k hg i).1.trans_le (slowVector_bounds k hg i).2.1

theorem periodic_inverse_rate (k : ℕ) (g : ℝ) (a : ℝ → ℝ) (period : ℝ) :
    (slowRate k g * periodicAverage a period)⁻¹ =
      period / (slowRate k g * accumulated a period) := by
  simp [periodicAverage, div_eq_mul_inv, mul_assoc]

end Rhone.Statistics.IslandPeriodicEffectiveSize
