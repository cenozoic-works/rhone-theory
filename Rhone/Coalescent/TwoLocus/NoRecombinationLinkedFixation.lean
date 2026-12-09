/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.TwoLocus.LinkedFixationScale
public import Rhone.Coalescent.TwoLocus.NonfavoredFixationScale

/-! # Exact zero-recombination marker fixation at every selection strength -/

@[expose] public section

namespace Rhone.Coalescent

open MeasureTheory MvPolynomial Diffusion Set Finset
open scoped NNReal

variable {KA KB : ℕ} {σ : ℝ} {πA : Fin KA → ℝ} {πB : Fin KB → ℝ}
variable {i₀ : Fin KA} {ν : Measure (gameteSimplex KA KB)}
variable {P : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ)}

noncomputable def twoLocusFavoredScaleFactor (σ : ℝ) : ℝ → ℝ :=
  (kimuraFixationFn_exists_contDiff_factor (σ / 2)).choose

theorem contDiff_twoLocusFavoredScaleFactor (σ : ℝ) :
    ContDiff ℝ 2 (twoLocusFavoredScaleFactor σ) :=
  (kimuraFixationFn_exists_contDiff_factor (σ / 2)).choose_spec.1

theorem mul_twoLocusFavoredScaleFactor (σ y : ℝ) :
    y * twoLocusFavoredScaleFactor σ y = kimuraFixationFn (σ / 2) y :=
  (kimuraFixationFn_exists_contDiff_factor (σ / 2)).choose_spec.2 y

noncomputable def twoLocusNoRecombinationLinkedCorrection (σ : ℝ) : ℝ → ℝ :=
  twoLocusFavoredScaleFactor σ - twoLocusNonfavoredScaleFactor σ

theorem contDiff_twoLocusNoRecombinationLinkedCorrection (σ : ℝ) :
    ContDiff ℝ 2 (twoLocusNoRecombinationLinkedCorrection σ) :=
  (contDiff_twoLocusFavoredScaleFactor σ).sub (contDiff_twoLocusNonfavoredScaleFactor σ)

theorem kimuraFixationFn_eq_linear_add_linked_correction (σ y : ℝ) :
    kimuraFixationFn (σ / 2) y =
      y + y * (1 - y) * twoLocusNoRecombinationLinkedCorrection σ y := by
  have hF := mul_twoLocusFavoredScaleFactor σ y
  have hG := one_sub_mul_twoLocusNonfavoredScaleFactor σ y
  change _ = y + y * (1 - y) *
    (twoLocusFavoredScaleFactor σ y - twoLocusNonfavoredScaleFactor σ y)
  linear_combination (y - 1) * hF + y * hG

theorem twoLocusNoRecombinationLinkedCorrection_eq_ratio (σ y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) :
    twoLocusNoRecombinationLinkedCorrection σ y =
      (kimuraFixationFn (σ / 2) y - y) / (y * (1 - y)) := by
  apply (eq_div_iff (mul_pos hy.1 (sub_pos.mpr hy.2)).ne').2
  linarith only [kimuraFixationFn_eq_linear_add_linked_correction σ y]

theorem twoLocusNoRecombinationLinkedCorrection_ode (σ y : ℝ)
    (hy : y ∈ Icc (0 : ℝ) 1) :
    twoLocusLinkedFixationOperator 0 σ (twoLocusNoRecombinationLinkedCorrection σ) y + σ = 0 := by
  let f := twoLocusNoRecombinationLinkedCorrection σ
  let u := kimuraFixationFn (σ / 2)
  let a (z : ℝ) := z * (1 - z)
  let b (z : ℝ) := 1 - 2 * z
  have hf : ContDiff ℝ 2 f := contDiff_twoLocusNoRecombinationLinkedCorrection σ
  have hf1 : ContDiff ℝ 1 (deriv f) :=
    (contDiff_succ_iff_deriv (n := 1)).mp (show ContDiff ℝ (1 + 1) f from hf) |>.2.2
  have hD (z : ℝ) : HasDerivAt f (deriv f z) z :=
    ((hf.differentiable (by norm_num)) z).hasDerivAt
  have hD' (z : ℝ) : HasDerivAt (deriv f) (deriv (deriv f) z) z :=
    ((hf1.differentiable (by norm_num)) z).hasDerivAt
  have ha (z : ℝ) : HasDerivAt a (b z) z := by
    have h := (hasDerivAt_id z).mul ((hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_id z))
    change HasDerivAt a (1 * (1 - z) + z * (0 - 1)) z at h
    convert h using 1
    dsimp only [b]
    ring
  have hb (z : ℝ) : HasDerivAt b (-2) z := by
    have h := (hasDerivAt_const z (1 : ℝ)).sub ((hasDerivAt_id z).const_mul 2)
    change HasDerivAt b (0 - 2 * 1) z at h
    simpa only [mul_one, zero_sub] using h
  have hU : u = fun z => z + a z * f z :=
    funext (kimuraFixationFn_eq_linear_add_linked_correction σ)
  have h₁ (z : ℝ) : deriv u z = 1 + (b z * f z + a z * deriv f z) := by
    rw [hU]
    exact ((hasDerivAt_id z).add ((ha z).mul (hD z))).deriv
  have h₂ (z : ℝ) : deriv (deriv u) z = a z * deriv (deriv f) z +
      2 * b z * deriv f z - 2 * f z := by
    rw [show deriv u = _ from funext h₁]
    have h := ((hasDerivAt_const z (1 : ℝ)).add
      (((hb z).mul (hD z)).add ((ha z).mul (hD' z)))).deriv
    change deriv (fun z => 1 + (b z * f z + a z * deriv f z)) z =
      0 + ((-2 * f z + b z * deriv f z) + (b z * deriv f z + a z * deriv (deriv f) z)) at h
    linarith only [h]
  have hInt (z : ℝ) (hz : z ∈ Ioo (0 : ℝ) 1) :
      twoLocusLinkedFixationOperator 0 σ f z + σ = 0 := by
    have h := wfGeneratorSel_kimuraFixationFn (σ / 2) z
    change wfGeneratorSel (σ / 2) u z = 0 at h
    rw [wfGeneratorSel, wfGenerator, h₁, h₂] at h
    change a z / 2 * (a z * deriv (deriv f) z + 2 * b z * deriv f z - 2 * f z) +
      (σ / 2) * a z * (1 + (b z * f z + a z * deriv f z)) = 0 at h
    apply (mul_eq_zero.mp ?_).resolve_left (mul_pos hz.1 (sub_pos.mpr hz.2)).ne'
    change a z * (a z * deriv (deriv f) z + (σ * a z + 2 * b z) * deriv f z +
      (σ * b z - (2 + 0)) * f z + σ) = 0
    linear_combination 2 * h
  have hC₁ : Continuous (deriv f) := hf.continuous_deriv (by norm_num)
  have hC₂ : Continuous (deriv (deriv f)) := continuous_deriv_deriv_of_contDiff_two hf
  have hA : Continuous a := continuous_id.mul (continuous_const.sub continuous_id)
  have hB : Continuous b := continuous_const.sub (continuous_const.mul continuous_id)
  have hC : Continuous (fun z => twoLocusLinkedFixationOperator 0 σ f z + σ) :=
    (((hA.mul hC₂).add (((continuous_const.mul hA).add (continuous_const.mul hB)).mul
      hC₁)).add (((continuous_const.mul hB).sub continuous_const).mul hf.continuous)).add
      continuous_const
  have h := closure_minimal hInt (isClosed_eq hC continuous_const)
  rw [closure_Ioo zero_ne_one] at h
  exact h hy

theorem IsTwoLocusProcessLaw.fixedBFace_weight_eq_no_recombination_linked_scale
    (hP : IsTwoLocusProcessLaw 0 0 0 πA πB i₀ σ ν P) (b : Fin KB)
    (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1) :
    P.real (twoLocusEventuallyInAlleleFace (twoLocusFixedBFace b)) =
      ∫ x : gameteSimplex KA KB,
        twoLocusLinkedFixationObservable i₀ b
          (twoLocusNoRecombinationLinkedCorrection σ) x.val ∂ν :=
  hP.fixedBFace_weight_eq_linked_scale b (le_refl 0) hπA0 hπB0 hπA hπB
    (contDiff_twoLocusNoRecombinationLinkedCorrection σ)
    (twoLocusNoRecombinationLinkedCorrection_ode σ)

theorem IsTwoLocusProcessLaw.fixedBFace_weight_eq_no_recombination_linked_scale_of_point
    (x : gameteSimplex KA KB)
    (hP : IsTwoLocusProcessLaw 0 0 0 πA πB i₀ σ (Measure.dirac x) P) (b : Fin KB)
    (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1) :
    P.real (twoLocusEventuallyInAlleleFace (twoLocusFixedBFace b)) =
      twoLocusLinkedFixationObservable i₀ b (twoLocusNoRecombinationLinkedCorrection σ) x.val := by
  rw [hP.fixedBFace_weight_eq_no_recombination_linked_scale b hπA0 hπB0 hπA hπB, integral_dirac]

theorem twoLocusLinkedFixationObservable_no_recombination_eq_mixture
    (i : Fin KA) (b : Fin KB) (σ : ℝ) (x : Fin KA × Fin KB → ℝ) :
    let y := eval x (margA i)
    let q := eval x (margB b)
    let r := x (i, b)
    twoLocusLinkedFixationObservable i b (twoLocusNoRecombinationLinkedCorrection σ) x =
      r * twoLocusFavoredScaleFactor σ y + (q - r) * twoLocusNonfavoredScaleFactor σ y := by
  intro y q r
  have hF := mul_twoLocusFavoredScaleFactor σ y
  have hG := one_sub_mul_twoLocusNonfavoredScaleFactor σ y
  rw [twoLocusLinkedFixationObservable, eval_twoLocusMarkerLDPolynomial]
  change q + (r - y * q) *
    (twoLocusFavoredScaleFactor σ y - twoLocusNonfavoredScaleFactor σ y) = _
  linear_combination -q * hF - q * hG

theorem IsTwoLocusProcessLaw.fixedBFace_weight_eq_no_recombination_ratio_of_point
    (x : gameteSimplex KA KB)
    (hP : IsTwoLocusProcessLaw 0 0 0 πA πB i₀ σ (Measure.dirac x) P) (b : Fin KB)
    (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1)
    (hy : eval x.val (margA i₀) ∈ Ioo (0 : ℝ) 1) :
    let y := eval x.val (margA i₀)
    let q := eval x.val (margB b)
    let r := x.val (i₀, b)
    P.real (twoLocusEventuallyInAlleleFace (twoLocusFixedBFace b)) =
      r * (kimuraFixationFn (σ / 2) y / y) +
        (q - r) * ((1 - kimuraFixationFn (σ / 2) y) / (1 - y)) := by
  intro y q r
  rw [hP.fixedBFace_weight_eq_no_recombination_linked_scale_of_point x b hπA0 hπB0 hπA hπB,
    twoLocusLinkedFixationObservable_no_recombination_eq_mixture]
  change r * twoLocusFavoredScaleFactor σ y + (q - r) * twoLocusNonfavoredScaleFactor σ y = _
  have hF : twoLocusFavoredScaleFactor σ y = kimuraFixationFn (σ / 2) y / y :=
    (eq_div_iff hy.1.ne').2 ((mul_comm _ _).trans (mul_twoLocusFavoredScaleFactor σ y))
  rw [hF, twoLocusNonfavoredScaleFactor_eq_ratio σ y hy.2.ne]

private theorem eval_no_recombination_observable_at_boundary (x : gameteSimplex KA KB)
    (i : Fin KA) (b : Fin KB) (σ : ℝ)
    (hy : eval x.val (margA i) = 0 ∨ eval x.val (margA i) = 1) :
    twoLocusLinkedFixationObservable i b (twoLocusNoRecombinationLinkedCorrection σ) x.val =
      eval x.val (margB b) := by
  classical
  let v (j : Fin KA) := eval x.val (margA (KB := KB) j)
  have hx (j : Fin KA) : x.val (j, b) ≤ v j := by
    simpa only [v, margA, map_sum, eval_X] using
      single_le_sum (f := fun k => x.val (j, k)) (fun k _ => x.property.1 _) (mem_univ b)
  rw [twoLocusLinkedFixationObservable, eval_twoLocusMarkerLDPolynomial]
  change v i = 0 ∨ v i = 1 at hy
  change eval x.val (margB b) + (x.val (i, b) - v i * eval x.val (margB b)) *
    twoLocusNoRecombinationLinkedCorrection σ (v i) = _
  rcases hy with h | h
  · have hr : x.val (i, b) = 0 := le_antisymm (h ▸ hx i) (x.property.1 _)
    simp only [h, hr, zero_mul, sub_self, add_zero]
  · have hsum : ∑ j, v j = 1 := sum_eval_margA x.property.2
    have he := sum_erase_add (s := (univ : Finset (Fin KA))) v (mem_univ i)
    rw [h, hsum] at he
    have hz : ∑ j ∈ (univ : Finset (Fin KA)).erase i, v j = 0 := by linarith only [he]
    have hZero (j : Fin KA) (hj : j ≠ i) : x.val (j, b) = 0 := by
      have hle := single_le_sum (s := (univ : Finset (Fin KA)).erase i) (f := v)
        (fun k _ => (eval_margA_mem_unitInterval x k).1) (mem_erase.mpr ⟨hj, mem_univ j⟩)
      exact le_antisymm ((hx j).trans (hz ▸ hle)) (x.property.1 _)
    have hq : eval x.val (margB b) = x.val (i, b) := by
      simp only [margB, map_sum, eval_X]
      exact sum_eq_single i (fun j _ hj => hZero j hj) (fun hn => (hn (mem_univ i)).elim)
    rw [h, one_mul, hq, sub_self, zero_mul, add_zero]

theorem IsTwoLocusProcessLaw.fixedBFace_weight_eq_no_recombination_of_boundary_point
    (x : gameteSimplex KA KB)
    (hP : IsTwoLocusProcessLaw 0 0 0 πA πB i₀ σ (Measure.dirac x) P) (b : Fin KB)
    (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1)
    (hy : eval x.val (margA i₀) = 0 ∨ eval x.val (margA i₀) = 1) :
    P.real (twoLocusEventuallyInAlleleFace (twoLocusFixedBFace b)) = eval x.val (margB b) := by
  rw [hP.fixedBFace_weight_eq_no_recombination_linked_scale_of_point x b hπA0 hπB0 hπA hπB,
    eval_no_recombination_observable_at_boundary x i₀ b σ hy]

end Rhone.Coalescent
