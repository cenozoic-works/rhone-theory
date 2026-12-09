/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.TwoLocus.FavoredFixationScale
public import Rhone.Diffusion.TwoLocus.NonfavoredFixationGenerator
public import Rhone.Diffusion.WrightFisher.EntropyProduction
public import Rhone.Diffusion.KimuraScaleFactor

/-! # Exact scale formula for a nonfavored allele -/

@[expose] public section

namespace Rhone.Coalescent

open MeasureTheory ProbabilityTheory MvPolynomial Diffusion Set Filter Topology Finset
open scoped NNReal

variable {KA KB : ℕ} {θB ρ σ : ℝ} {πA : Fin KA → ℝ} {πB : Fin KB → ℝ}
variable {i₀ : Fin KA} {ν : Measure (gameteSimplex KA KB)}
variable {P : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ)}

local notation "Gamete" => Fin KA × Fin KB
local notation "Path" => C(ℝ≥0, Gamete → ℝ)
local notation "MPoly" => MvPolynomial Gamete ℝ
local notation "fav" => (margA (KB := KB) i₀)

private theorem kimuraFixationFn_reflection (s y : ℝ) :
    kimuraFixationFn (-s) (1 - y) = 1 - kimuraFixationFn s y := by
  by_cases hs : s = 0
  · subst s
    simp only [neg_zero, kimuraFixationFn_zero_left]
  rw [kimuraFixationFn_of_ne (neg_ne_zero.mpr hs), kimuraFixationFn_of_ne hs]
  unfold kimuraFixation
  have hpos : Real.exp (-(2 * s)) ≠ 0 := Real.exp_ne_zero _
  have hden : 1 - Real.exp (-(2 * s)) ≠ 0 := by
    intro h
    have he : Real.exp (-(2 * s)) = 1 := by linarith
    exact hs (by linarith [(Real.exp_eq_one_iff _).1 he])
  have hden' : 1 - Real.exp (-(2 * -s)) ≠ 0 := by
    intro h
    have he : Real.exp (-(2 * -s)) = 1 := by linarith
    exact hs (by linarith [(Real.exp_eq_one_iff _).1 he])
  have hnum : Real.exp (-(2 * -s * (1 - y))) =
      Real.exp (-(2 * s * y)) / Real.exp (-(2 * s)) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  have hdenEq : Real.exp (-(2 * -s)) = (Real.exp (-(2 * s)))⁻¹ := by
    rw [← Real.exp_neg]
    congr 1
    ring
  rw [hnum, hdenEq]
  rw [hdenEq] at hden'
  let A := Real.exp (-(2 * s))
  let B := Real.exp (-(2 * s * y))
  change (1 - B / A) / (1 - A⁻¹) = 1 - (1 - B) / (1 - A)
  have hAz : A ≠ 0 := hpos
  have hA₁ : 1 - A ≠ 0 := hden
  have hAi : 1 - A⁻¹ ≠ 0 := hden'
  have hA₁' : A - 1 ≠ 0 := by
    rw [← neg_sub]
    exact neg_ne_zero.mpr hA₁
  field_simp [hAz, hA₁, hAi, hA₁']
  ring

noncomputable def twoLocusNonfavoredScaleFactor (σ : ℝ) (y : ℝ) : ℝ :=
  (kimuraFixationFn_exists_contDiff_factor (-(σ / 2))).choose (1 - y)

theorem contDiff_twoLocusNonfavoredScaleFactor (σ : ℝ) :
    ContDiff ℝ 2 (twoLocusNonfavoredScaleFactor σ) :=
  (kimuraFixationFn_exists_contDiff_factor (-(σ / 2))).choose_spec.1.comp
    (contDiff_const.sub contDiff_id)

theorem one_sub_mul_twoLocusNonfavoredScaleFactor (σ y : ℝ) :
    (1 - y) * twoLocusNonfavoredScaleFactor σ y = 1 - kimuraFixationFn (σ / 2) y :=
  ((kimuraFixationFn_exists_contDiff_factor (-(σ / 2))).choose_spec.2 (1 - y)).trans
    (kimuraFixationFn_reflection (σ / 2) y)

theorem twoLocusNonfavoredScaleFactor_eq_ratio (σ y : ℝ) (hy : y ≠ 1) :
    twoLocusNonfavoredScaleFactor σ y =
      (1 - kimuraFixationFn (σ / 2) y) / (1 - y) := by
  apply (eq_div_iff (sub_ne_zero.mpr (Ne.symm hy))).2
  rw [mul_comm, one_sub_mul_twoLocusNonfavoredScaleFactor]

theorem tendsto_twoLocusNonfavoredScaleFactor_ratio_at_one (σ : ℝ) :
    Tendsto (fun y => (1 - kimuraFixationFn (σ / 2) y) / (1 - y)) (𝓝[≠] (1 : ℝ))
      (𝓝 (twoLocusNonfavoredScaleFactor σ 1)) := by
  apply ((contDiff_twoLocusNonfavoredScaleFactor σ).continuous.continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact twoLocusNonfavoredScaleFactor_eq_ratio σ y hy

private theorem nonfavoredScaleFactor_deriv_identities (σ y : ℝ) :
    let f := twoLocusNonfavoredScaleFactor σ
    let u := kimuraFixationFn (σ / 2)
    deriv u y = -((1 - y) * deriv f y - f y) ∧
    deriv (deriv u) y = -((1 - y) * deriv (deriv f) y - 2 * deriv f y) := by
  intro f u
  have hf : ContDiff ℝ 2 f := contDiff_twoLocusNonfavoredScaleFactor σ
  have hf1 : ContDiff ℝ 1 (deriv f) :=
    (contDiff_succ_iff_deriv (n := 1)).mp (show ContDiff ℝ (1 + 1) f from hf) |>.2.2
  have hfD (x : ℝ) : HasDerivAt f (deriv f x) x :=
    ((hf.differentiable (by norm_num)) x).hasDerivAt
  have hfD' (x : ℝ) : HasDerivAt (deriv f) (deriv (deriv f) x) x :=
    ((hf1.differentiable (by norm_num)) x).hasDerivAt
  have hsub (x : ℝ) : HasDerivAt (fun z : ℝ => 1 - z) (-1) x := by
    have h := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
    change HasDerivAt (fun z : ℝ => 1 - z) (0 - 1) x at h
    simpa only [zero_sub] using h
  have hU : u = fun x => 1 - (1 - x) * f x := by
    funext x
    rw [one_sub_mul_twoLocusNonfavoredScaleFactor]
    ring
  have hD (x : ℝ) : deriv u x = -((1 - x) * deriv f x - f x) := by
    rw [hU]
    have h := ((hasDerivAt_const x (1 : ℝ)).sub ((hsub x).mul (hfD x))).deriv
    change deriv (fun z => 1 - (1 - z) * f z) x =
      0 - (-1 * f x + (1 - x) * deriv f x) at h
    linarith only [h]
  refine ⟨hD y, ?_⟩
  rw [show deriv u = fun x => -((1 - x) * deriv f x - f x) from funext hD]
  have h := (((hsub y).mul (hfD' y)).sub (hfD y)).neg.deriv
  change deriv (fun x => -((1 - x) * deriv f x - f x)) y =
    -(-1 * deriv f y + (1 - y) * deriv (deriv f) y - deriv f y) at h
  linarith only [h]

theorem twoLocusNonfavoredScaleFactor_ode (σ y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) :
    let f := twoLocusNonfavoredScaleFactor σ
    (1 - y) * deriv (deriv f) y + (σ * (1 - y) - 2) * deriv f y - σ * f y = 0 := by
  intro f
  obtain ⟨h₁, h₂⟩ := nonfavoredScaleFactor_deriv_identities σ y
  have h := wfGeneratorSel_kimuraFixationFn (σ / 2) y
  rw [wfGeneratorSel, wfGenerator, h₁, h₂] at h
  change y * (1 - y) / 2 * -((1 - y) * deriv (deriv f) y - 2 * deriv f y) +
    (σ / 2) * (y * (1 - y)) * -((1 - y) * deriv f y - f y) = 0 at h
  have hprod : (y * (1 - y)) * ((1 - y) * deriv (deriv f) y +
      (σ * (1 - y) - 2) * deriv f y - σ * f y) = 0 := by
    linear_combination -2 * h
  exact (mul_eq_zero.mp hprod).resolve_left (mul_pos hy.1 (sub_pos.mpr hy.2)).ne'

theorem twoLocusNonfavoredScaleFactor_one (σ : ℝ) :
    twoLocusNonfavoredScaleFactor σ 1 = deriv (kimuraFixationFn (σ / 2)) 1 := by
  simpa only [sub_self, zero_mul, zero_sub, neg_neg] using
    (nonfavoredScaleFactor_deriv_identities σ 1).1.symm

private theorem twoLocusNonfavoredScaleFactor_ode_closed (σ y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
    let f := twoLocusNonfavoredScaleFactor σ
    (1 - y) * deriv (deriv f) y + (σ * (1 - y) - 2) * deriv f y - σ * f y = 0 := by
  intro f
  let H (x : ℝ) :=
    (1 - x) * deriv (deriv f) x + (σ * (1 - x) - 2) * deriv f x - σ * f x
  have hf : ContDiff ℝ 2 f := contDiff_twoLocusNonfavoredScaleFactor σ
  have h₁ : Continuous (deriv f) := hf.continuous_deriv (by norm_num)
  have h₂ : Continuous (deriv (deriv f)) := continuous_deriv_deriv_of_contDiff_two hf
  have hH : Continuous H :=
    (((continuous_const.sub continuous_id).mul h₂).add
      (((continuous_const.mul (continuous_const.sub continuous_id)).sub continuous_const).mul
        h₁)).sub
      (continuous_const.mul hf.continuous)
  have hClosed : IsClosed {x | H x = 0} := isClosed_eq hH continuous_const
  have hSub : Ioo (0 : ℝ) 1 ⊆ {x | H x = 0} :=
    fun x hx => twoLocusNonfavoredScaleFactor_ode σ x hx
  have hh := closure_minimal hSub hClosed
  rw [closure_Ioo zero_ne_one] at hh
  exact hh hy

noncomputable def twoLocusNonfavoredFixationObservable (σ : ℝ) (i₀ a : Fin KA)
    (x : Gamete → ℝ) : ℝ :=
  eval x (margA a) * twoLocusNonfavoredScaleFactor σ (eval x (margA i₀))

theorem continuous_twoLocusNonfavoredFixationObservable (σ : ℝ) (i₀ a : Fin KA) :
    Continuous (twoLocusNonfavoredFixationObservable (KB := KB) σ i₀ a) :=
  (MvPolynomial.continuous_eval _).mul
    ((contDiff_twoLocusNonfavoredScaleFactor σ).continuous.comp (MvPolynomial.continuous_eval _))

private theorem eval_polynomial_at_margA (x : Gamete → ℝ) (i : Fin KA) (p : Polynomial ℝ) :
    eval x (p.eval₂ C (margA i)) = p.eval (eval x (margA i)) := by
  induction p using Polynomial.induction_on with
  | C r => simp
  | add r s hr hs => simp [Polynomial.eval₂_add, hr, hs]
  | monomial n r ih => simp

private theorem abs_nonfavoredOperator_approx_le (σ y ε : ℝ) (hy : y ∈ Icc (0 : ℝ) 1)
    (p : Polynomial ℝ)
    (hp : ‖p.eval y - twoLocusNonfavoredScaleFactor σ y‖ ≤ ε ∧
      ‖p.derivative.eval y - deriv (twoLocusNonfavoredScaleFactor σ) y‖ ≤ ε ∧
      ‖p.derivative.derivative.eval y - deriv (deriv (twoLocusNonfavoredScaleFactor σ)) y‖ ≤ ε) :
    |(1 - y) * p.derivative.derivative.eval y +
      (σ * (1 - y) - 2) * p.derivative.eval y - σ * p.eval y| ≤ (3 + 2 * |σ|) * ε := by
  let f := twoLocusNonfavoredScaleFactor σ
  let A := (1 - y) * (p.derivative.derivative.eval y - deriv (deriv f) y)
  let B := (σ * (1 - y) - 2) * (p.derivative.eval y - deriv f y)
  let C₀ := σ * (p.eval y - f y)
  have he := twoLocusNonfavoredScaleFactor_ode_closed σ y hy
  change (1 - y) * deriv (deriv f) y + (σ * (1 - y) - 2) * deriv f y - σ * f y = 0 at he
  have hdecomp : (1 - y) * p.derivative.derivative.eval y +
      (σ * (1 - y) - 2) * p.derivative.eval y - σ * p.eval y = A + B - C₀ := by
    dsimp only [A, B, C₀]
    linarith only [he]
  have hcoef : |1 - y| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hy.2)]
    exact sub_le_self 1 hy.1
  have hcoef' : |σ * (1 - y) - 2| ≤ |σ| + 2 := by
    calc
      _ ≤ |σ * (1 - y)| + |(2 : ℝ)| := abs_sub _ _
      _ = |σ| * |1 - y| + 2 := by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      _ ≤ _ := by
        simpa only [mul_one] using add_le_add_left
          (mul_le_mul_of_nonneg_left hcoef (abs_nonneg σ)) 2
  simp only [Real.norm_eq_abs] at hp
  have hA : |A| ≤ ε := by
    dsimp only [A]
    rw [abs_mul]
    simpa only [one_mul] using (mul_le_mul hcoef hp.2.2 (abs_nonneg _) zero_le_one)
  have hB : |B| ≤ (|σ| + 2) * ε := by
    dsimp only [B]
    rw [abs_mul]
    exact mul_le_mul hcoef' hp.2.1 (abs_nonneg _) (by positivity)
  have hC : |C₀| ≤ |σ| * ε := by
    dsimp only [C₀]
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hp.1 (abs_nonneg _)
  rw [hdecomp]
  calc
    _ ≤ |A + B| + |C₀| := abs_sub (A + B) C₀
    _ ≤ |A| + |B| + |C₀| := add_le_add_left (abs_add_le A B) _
    _ ≤ ε + (|σ| + 2) * ε + |σ| * ε := add_le_add (add_le_add hA hB) hC
    _ = _ := by ring

private theorem IsTwoLocusProcessLaw.integrable_continuous_state_eval
    (hP : IsTwoLocusProcessLaw 0 θB ρ πA πB i₀ σ ν P)
    (f : (Gamete → ℝ) → ℝ) (hf : Continuous f) (s : ℝ≥0) :
    Integrable (fun w => f (w s)) P := by
  let : IsProbabilityMeasure P := hP.isProbabilityMeasure
  obtain ⟨B, hB⟩ := isCompact_gameteSimplex.exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound (hf.comp (continuous_eval_const s)).aestronglyMeasurable B
    (hP.mem.mono fun w hw => hB (w s) (hw s))

theorem IsTwoLocusProcessLaw.nonfavored_scale_mean_eq_initial
    (hP : IsTwoLocusProcessLaw 0 θB ρ πA πB i₀ σ ν P) {a : Fin KA} (ha : a ≠ i₀)
    (hπB : ∑ j, πB j = 1) (t : ℝ≥0) :
    (∫ w, twoLocusNonfavoredFixationObservable σ i₀ a (w t) ∂P) =
      ∫ x : gameteSimplex KA KB, twoLocusNonfavoredFixationObservable σ i₀ a x.val ∂ν := by
  let : IsProbabilityMeasure P := hP.isProbabilityMeasure
  let F := twoLocusNonfavoredFixationObservable (KB := KB) σ i₀ a
  have hF : Continuous F := continuous_twoLocusNonfavoredFixationObservable σ i₀ a
  let U (s : ℝ≥0) := ∫ w, F (w s) ∂P
  have hzero : U 0 = ∫ x : gameteSimplex KA KB, F x.val ∂ν := by
    rw [show U 0 = ∫ w, F (w 0) ∂P from rfl,
      ← integral_map (ContinuousMap.measurable_eval 0).aemeasurable hF.aestronglyMeasurable,
      hP.initial, integral_map measurable_subtype_coe.aemeasurable hF.aestronglyMeasurable]
  change U t = _
  rw [← hzero]
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  apply le_antisymm _ (abs_nonneg _)
  apply le_of_forall_pos_le_add
  intro δ hδ
  rw [zero_add]
  let B := 3 + 2 * |σ|
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  let ε := δ / (2 + B * (t : ℝ))
  have hden : 0 < 2 + B * (t : ℝ) := by positivity
  have hε : 0 < ε := div_pos hδ hden
  obtain ⟨p, hp⟩ := exists_polynomial_approx_contDiff_two_on_unit
    (contDiff_twoLocusNonfavoredScaleFactor σ) hε
  let K := margA a * p.eval₂ C fav
  let A := twoLocusGenerator 0 θB ρ πA πB i₀ σ K
  have hPoint (x : gameteSimplex KA KB) : |F x.val - eval x.val K| ≤ ε := by
    dsimp only [F, twoLocusNonfavoredFixationObservable, K]
    rw [map_mul, eval_polynomial_at_margA, ← mul_sub, abs_mul,
      abs_of_nonneg (eval_margA_mem_unitInterval x a).1, abs_sub_comm]
    have hApp := (hp _ (eval_margA_mem_unitInterval x i₀)).1
    rw [Real.norm_eq_abs] at hApp
    simpa only [one_mul] using mul_le_mul (eval_margA_mem_unitInterval x a).2
      hApp (abs_nonneg _) zero_le_one
  have hGen (x : gameteSimplex KA KB) : |eval x.val A| ≤ B * ε := by
    dsimp only [A, K]
    rw [eval_twoLocusGenerator_nonfavored_weight_polynomial hπB ha p x]
    rw [abs_mul, abs_of_nonneg (mul_nonneg (eval_margA_mem_unitInterval x a).1
      (eval_margA_mem_unitInterval x i₀).1)]
    have hProd : eval x.val (margA a) * eval x.val fav ≤ 1 :=
      (mul_le_mul (eval_margA_mem_unitInterval x a).2 (eval_margA_mem_unitInterval x i₀).2
        (eval_margA_mem_unitInterval x i₀).1 zero_le_one).trans_eq (one_mul _)
    have hErr := abs_nonfavoredOperator_approx_le σ _ ε (eval_margA_mem_unitInterval x i₀)
      p (hp _ (eval_margA_mem_unitInterval x i₀))
    exact (mul_le_mul hProd hErr (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hMean (s : ℝ≥0) : |U s - twoLocusPolynomialMean P K (s : ℝ)| ≤ ε := by
    change |(∫ w, F (w s) ∂P) - ∫ w, eval (w (s : ℝ).toNNReal) K ∂P| ≤ ε
    rw [Real.toNNReal_coe,
      ← integral_sub (hP.integrable_continuous_state_eval F hF s)
        (hP.integrable_continuous_state_eval _ (MvPolynomial.continuous_eval K) s),
      ← Real.norm_eq_abs]
    simpa only [Measure.real, measure_univ, ENNReal.toReal_one, mul_one] using
      (norm_integral_le_of_norm_le_const (μ := P) (C := ε)
        (f := fun w => F (w s) - eval (w s) K) (hP.mem.mono fun w hw => by
          simpa only [Real.norm_eq_abs] using hPoint ⟨w s, hw s⟩))
  have hDyn : twoLocusPolynomialMean P K (t : ℝ) - twoLocusPolynomialMean P K 0 =
      ∫ u in (0 : ℝ)..(t : ℝ), twoLocusPolynomialMean P A u := by
    have hh := hP.polynomialMean_eq_initial_add_integral K t.coe_nonneg
    dsimp only [A]
    rw [hh, add_sub_cancel_left]
  have hTime : |twoLocusPolynomialMean P K (t : ℝ) - twoLocusPolynomialMean P K 0| ≤
      B * ε * (t : ℝ) := by
    rw [hDyn, ← Real.norm_eq_abs]
    have hl := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (t : ℝ))
      (C := B * ε) (f := twoLocusPolynomialMean P A)
      (fun u _ => by
        simpa only [twoLocusPolynomialMean, Measure.real, measure_univ, ENNReal.toReal_one,
          mul_one] using
          (norm_integral_le_of_norm_le_const (μ := P) (C := B * ε)
            (f := fun w => eval (w u.toNNReal) A) (hP.mem.mono fun w hw => by
              simpa only [Real.norm_eq_abs] using hGen ⟨w u.toNNReal, hw u.toNNReal⟩)))
    simpa only [sub_zero, abs_of_nonneg t.coe_nonneg] using hl
  have h₀ : |twoLocusPolynomialMean P K 0 - U 0| ≤ ε := by
    rw [abs_sub_comm]
    simpa only [NNReal.coe_zero] using hMean (0 : ℝ≥0)
  let U₁ := U t - twoLocusPolynomialMean P K (t : ℝ)
  let U₂ := twoLocusPolynomialMean P K (t : ℝ) - twoLocusPolynomialMean P K 0
  let U₃ := twoLocusPolynomialMean P K 0 - U 0
  have hsum : U t - U 0 = U₁ + U₂ + U₃ := by dsimp only [U₁, U₂, U₃]; ring
  rw [hsum]
  calc
    _ ≤ |U₁ + U₂| + |U₃| := abs_add_le _ _
    _ ≤ |U₁| + |U₂| + |U₃| := add_le_add_left (abs_add_le _ _) _
    _ ≤ ε + B * ε * (t : ℝ) + ε := add_le_add (add_le_add (hMean t) hTime) h₀
    _ = δ := by
      calc
        _ = ε * (2 + B * (t : ℝ)) := by ring
        _ = δ := div_mul_cancel₀ _ hden.ne'

private theorem eval_margA_on_fixedAFace
    (x : gameteSimplex KA KB) (b i : Fin KA) (hx : x ∈ twoLocusFixedAFace b) :
    eval x.val (margA (KB := KB) i) = if i = b then 1 else 0 := by
  have hZero (j : Fin KA) (hj : j ≠ b) : eval x.val (margA (KB := KB) j) = 0 := by
    simp [margA, show ∀ k, x.val (j, k) = 0 from hx j hj]
  by_cases hi : i = b
  · subst i
    have hSum := sum_eval_margA x.property.2
    rw [sum_eq_single b (fun j _ hj => hZero j hj)
      (fun h => (h (Finset.mem_univ b)).elim)] at hSum
    rw [hSum, ite_eq_left rfl]
  · rw [hZero i hi, ite_eq_right hi]

theorem nonfavoredFixationObservable_eq_ratio (x : gameteSimplex KA KB) {a : Fin KA} (ha : a ≠ i₀) :
    twoLocusNonfavoredFixationObservable σ i₀ a x.val =
      eval x.val (margA a) *
        ((1 - kimuraFixationFn (σ / 2) (eval x.val fav)) / (1 - eval x.val fav)) := by
  unfold twoLocusNonfavoredFixationObservable
  by_cases hy : eval x.val fav = 1
  · classical
    let v (i : Fin KA) := eval x.val (margA (KB := KB) i)
    have hsum : ∑ i, v i = 1 := sum_eval_margA x.property.2
    have hv : v i₀ = 1 := hy
    have he := sum_erase_add (s := (univ : Finset (Fin KA))) v (Finset.mem_univ i₀)
    rw [hv, hsum] at he
    have hZ : ∑ k ∈ (univ : Finset (Fin KA)).erase i₀, v k = 0 := by linarith only [he]
    have hle := single_le_sum (s := (univ : Finset (Fin KA)).erase i₀) (f := v)
      (fun k _ => (eval_margA_mem_unitInterval x k).1) (mem_erase.mpr ⟨ha, mem_univ a⟩)
    have h0 : eval x.val (margA (KB := KB) a) = 0 :=
      le_antisymm (hZ ▸ hle) (eval_margA_mem_unitInterval x a).1
    simp only [h0, zero_mul]
  · rw [twoLocusNonfavoredScaleFactor_eq_ratio σ _ hy]

private theorem nonfavoredFixationObservable_on_fixedAFace
    (x : gameteSimplex KA KB) {a : Fin KA} (ha : a ≠ i₀)
    (b : Fin KA) (hx : x ∈ twoLocusFixedAFace b) :
    twoLocusNonfavoredFixationObservable σ i₀ a x.val = if a = b then 1 else 0 := by
  unfold twoLocusNonfavoredFixationObservable
  rw [eval_margA_on_fixedAFace x b a hx]
  by_cases hab : a = b
  · subst b
    rw [ite_eq_left rfl, one_mul, eval_margA_on_fixedAFace x a i₀ hx,
      ite_eq_right (Ne.symm ha)]
    have h := one_sub_mul_twoLocusNonfavoredScaleFactor σ 0
    simpa only [sub_zero, one_mul, kimuraFixationFn_zero] using h
  · rw [ite_eq_right hab, zero_mul]

private theorem IsTwoLocusProcessLaw.eventually_nonfavored_scale_indicator
    (hP : IsTwoLocusProcessLaw 0 θB ρ πA πB i₀ σ ν P) {a : Fin KA} (ha : a ≠ i₀)
    (hθB : 0 ≤ θB) (hρ : 0 ≤ ρ)
    (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1) :
    ∀ᵐ w ∂P, ∀ᶠ n : ℕ in atTop,
      twoLocusNonfavoredFixationObservable σ i₀ a (w (n : ℝ≥0)) =
        (twoLocusEventuallyInAlleleFace (twoLocusFixedAFace a)).indicator (fun _ => (1 : ℝ)) w := by
  filter_upwards [hP.eventually_forever_fixedA_of_zero_mutation hθB hρ hπA0 hπB0 hπA hπB] with w hw
  obtain ⟨m, b, hb⟩ := hw
  filter_upwards [eventually_ge_atTop m] with n hn
  have hmn : (m : ℝ≥0) ≤ (n : ℝ≥0) := by exact_mod_cast hn
  obtain ⟨x, hx, he⟩ := hb ((n : ℝ≥0) - m)
  rw [add_tsub_cancel_of_le hmn] at he
  rw [← he, nonfavoredFixationObservable_on_fixedAFace x ha b hx]
  by_cases h : a = b
  · subst b
    rw [ite_eq_left rfl, indicator_of_mem
      (show w ∈ twoLocusEventuallyInAlleleFace (twoLocusFixedAFace a) from ⟨m, hb⟩)]
  · have hnot : w ∉ twoLocusEventuallyInAlleleFace (twoLocusFixedAFace a) := by
      rintro ⟨k, hk⟩
      obtain ⟨u, hu, huEq⟩ := hk (m : ℝ≥0)
      obtain ⟨v, hv, hvEq⟩ := hb (k : ℝ≥0)
      rw [add_comm] at huEq
      have huEqV : u = v := Subtype.ext (huEq.trans hvEq.symm)
      exact (Set.disjoint_left.1 (disjoint_twoLocusFixedAFace h)) hu (huEqV.symm ▸ hv)
    rw [ite_eq_right h, indicator_of_notMem hnot]

theorem IsTwoLocusProcessLaw.nonfavored_fixedAFace_weight_eq_scale
    (hP : IsTwoLocusProcessLaw 0 θB ρ πA πB i₀ σ ν P) {a : Fin KA} (ha : a ≠ i₀)
    (hθB : 0 ≤ θB) (hρ : 0 ≤ ρ)
    (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1) :
    P.real (twoLocusEventuallyInAlleleFace (twoLocusFixedAFace a)) =
      ∫ x : gameteSimplex KA KB, twoLocusNonfavoredFixationObservable σ i₀ a x.val ∂ν := by
  let : IsProbabilityMeasure P := hP.isProbabilityMeasure
  let E := twoLocusEventuallyInAlleleFace (twoLocusFixedAFace (KB := KB) a)
  have hE : MeasurableSet E :=
    measurableSet_twoLocusEventuallyInAlleleFace (isClosed_twoLocusFixedAFace a)
  let F := twoLocusNonfavoredFixationObservable (KB := KB) σ i₀ a
  have hF : Continuous F := continuous_twoLocusNonfavoredFixationObservable σ i₀ a
  obtain ⟨B, hB⟩ := isCompact_gameteSimplex.exists_bound_of_continuousOn hF.continuousOn
  have h := hP.eventually_nonfavored_scale_indicator ha hθB hρ hπA0 hπB0 hπA hπB
  have hc (n : ℕ) : Continuous (fun w : Path => F (w (n : ℝ≥0))) :=
    hF.comp (continuous_eval_const (n : ℝ≥0))
  have hLim := tendsto_integral_of_dominated_convergence (μ := P)
    (F := fun (n : ℕ) (w : Path) => F (w (n : ℝ≥0))) (fun _ => B)
    (fun n => (hc n).aestronglyMeasurable) (integrable_const _)
    (fun n => hP.mem.mono fun w hw => hB _ (hw (n : ℝ≥0)))
    (h.mono fun _ hw => (tendsto_congr' hw).2 tendsto_const_nhds)
  change Tendsto (fun n : ℕ => ∫ w, F (w (n : ℝ≥0)) ∂P) atTop
    (𝓝 (∫ w, E.indicator (fun _ => (1 : ℝ)) w ∂P)) at hLim
  simp_rw [show F = twoLocusNonfavoredFixationObservable σ i₀ a from rfl,
    hP.nonfavored_scale_mean_eq_initial ha hπB] at hLim
  rw [integral_indicator_const _ hE, smul_eq_mul, mul_one] at hLim
  exact tendsto_nhds_unique hLim tendsto_const_nhds

theorem IsTwoLocusProcessLaw.nonfavored_fixedAFace_weight_eq_ratio
    (hP : IsTwoLocusProcessLaw 0 θB ρ πA πB i₀ σ ν P) {a : Fin KA} (ha : a ≠ i₀)
    (hθB : 0 ≤ θB) (hρ : 0 ≤ ρ)
    (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1) :
    P.real (twoLocusEventuallyInAlleleFace (twoLocusFixedAFace a)) =
      ∫ x : gameteSimplex KA KB, eval x.val (margA a) *
        ((1 - kimuraFixationFn (σ / 2) (eval x.val fav)) / (1 - eval x.val fav)) ∂ν := by
  rw [hP.nonfavored_fixedAFace_weight_eq_scale ha hθB hρ hπA0 hπB0 hπA hπB]
  exact integral_congr_ae (Eventually.of_forall fun x => nonfavoredFixationObservable_eq_ratio x ha)

theorem IsTwoLocusProcessLaw.nonfavored_fixedAFace_weight_eq_ratio_of_point
    (x : gameteSimplex KA KB) (hP : IsTwoLocusProcessLaw 0 θB ρ πA πB i₀ σ (Measure.dirac x) P)
    {a : Fin KA} (ha : a ≠ i₀) (hθB : 0 ≤ θB) (hρ : 0 ≤ ρ)
    (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1) :
    P.real (twoLocusEventuallyInAlleleFace (twoLocusFixedAFace a)) =
      eval x.val (margA a) *
        ((1 - kimuraFixationFn (σ / 2) (eval x.val fav)) / (1 - eval x.val fav)) := by
  rw [hP.nonfavored_fixedAFace_weight_eq_ratio ha hθB hρ hπA0 hπB0 hπA hπB, integral_dirac]

end Rhone.Coalescent
